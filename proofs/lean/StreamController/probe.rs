//! Offline differential test over synthetic, in-memory sessions. Only the
//! grantless chunk computation runs in the tool host. Nothing opens an OS
//! stream on the guest's behalf.
use sigil_runtime::{IoGrants, ToolError, execute_ephemeral_with_memory_budget};
use std::io::{Cursor, Read, Write};

fn bytes(out: &mut Vec<u64>, xs: &[u8]) {
    out.push(xs.len() as u64);
    out.extend(xs.iter().copied().map(u64::from));
}

#[derive(Default)]
struct Journal {
    requests: u64,
    events: u64,
    trace: Vec<u64>,
    received: Vec<u8>,
    written: Vec<u8>,
    calls: Vec<u64>,
    count: u64,
    left: u64,
}
impl Journal {
    fn delay(&mut self, n: u64) {
        self.events += 1;
        self.trace.extend([1, n]);
    }
    fn cancel(&mut self) {
        self.events += 1;
        self.trace.push(4);
    }
    fn ask(&mut self, op: &[u64]) {
        self.trace.extend([0, self.requests]);
        self.trace.extend(op);
        self.events += 1;
        self.requests += 1;
    }
    fn commit(&mut self, n: u64, op: &[u64], actual: &[u8]) {
        self.events += 1;
        self.trace.extend([2, n]);
        self.trace.extend(op);
        bytes(&mut self.trace, actual);
        match op[0] {
            1 => self.received.extend(actual),
            2 => self.written.extend(actual),
            _ => assert!(actual.is_empty()),
        }
    }
    fn reply(&mut self, n: u64, ok: bool) {
        self.events += 1;
        self.trace.extend([3, n, u64::from(ok)]);
    }
    fn invoke(&mut self, wasm: &[u8], chunk: &[u8], ticket: u64) -> Option<Vec<u8>> {
        let before = self.left;
        let outcome =
            execute_ephemeral_with_memory_budget(wasm, chunk, before, 65536, &IoGrants::default());
        let (answer, paid) = match outcome {
            Ok(t) => (Some(t.output), t.fuel_consumed),
            Err(ToolError::FuelExhausted { consumed }) => {
                assert_eq!(consumed, before);
                (None, consumed)
            }
            err => panic!("unexpected guest result {err:?}"),
        };
        self.left = before.checked_sub(paid).unwrap();
        self.count += 1;
        self.calls
            .extend([ticket, before, u64::from(answer.is_none()), paid]);
        bytes(&mut self.calls, chunk);
        bytes(&mut self.calls, answer.as_deref().unwrap_or(&[]));
        answer
    }
    fn finish(self, id: u64, tag: u64) -> Vec<u64> {
        let mut row = vec![id, tag, self.left, self.requests];
        bytes(&mut row, &self.received);
        bytes(&mut row, &self.written);
        row.push(self.count);
        row.extend(self.calls);
        row.push(self.events);
        row.extend(self.trace);
        row
    }
}

struct Policy {
    input: u64,
    output: u64,
    read_grant: u64,
    write_grant: u64,
    cap: u64,
}
impl Policy {
    fn granted(&self) -> bool {
        self.input != 0
            && self.output != 0
            && self.input != self.output
            && self.input == self.read_grant
            && self.output == self.write_grant
            && (1..=4096).contains(&self.cap)
    }
}

#[derive(Clone)]
enum Task {
    Start,
    Read,
    Write(Vec<u8>, bool),
    CloseIn,
    CloseOut,
    Done,
}
impl Task {
    fn op(&self, p: &Policy) -> Vec<u64> {
        match self {
            Self::Start => vec![0, p.input, p.output],
            Self::Read => vec![1, p.input, p.cap],
            Self::Write(buf, _) => {
                let mut op = vec![2, p.output];
                bytes(&mut op, buf);
                op
            }
            Self::CloseIn => vec![3, p.input],
            Self::CloseOut => vec![3, p.output],
            Self::Done => unreachable!(),
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Phase {
    Ready,
    Pending,
    Held,
    Ok,
    Denied,
    Cancelled,
    Failed,
    Exhausted,
}

// The two endpoints are owned by one run. The schedule supplies timing,
// transfer limits and reply outcomes. It cannot supply payloads or handles.
fn session(wasm: &[u8], id: u64, p: Policy, b: u64, src: &[u8], steps: &[[u64; 3]]) -> Vec<u64> {
    use Phase::*;
    let mut j = Journal {
        left: b,
        ..Default::default()
    };
    let mut input = Cursor::new(src);
    let mut output = Cursor::new(Vec::<u8>::new());
    let mut phase = if p.granted() { Ready } else { Denied };
    let mut cancelled = false;
    let mut task = Task::Start;
    let mut ticket = 0;
    for &[op, k, amount] in steps {
        if !matches!(phase, Ready | Pending | Held) || (op != 2 && amount != 0) {
            break;
        }
        if op == 5 {
            if k != 0 || cancelled {
                break;
            }
            cancelled = true;
            j.cancel();
            if phase == Ready {
                phase = Cancelled
            }
            continue;
        }
        if k != ticket {
            break;
        }
        match (op, phase) {
            (0, Ready) => {
                if !p.granted() || cancelled {
                    break;
                }
                j.ask(&task.op(&p));
                phase = Pending;
            }
            (1, Pending | Held) => j.delay(k),
            (2, Pending) if amount != 0 => {
                if !p.granted() {
                    break;
                }
                let request = task.op(&p);
                phase = Held;
                task = match task {
                    Task::Start => {
                        j.commit(k, &request, &[]);
                        Task::Read
                    }
                    Task::Read => {
                        let mut buf = vec![0; amount.min(p.cap) as usize];
                        let n = input.read(&mut buf).expect("memory source");
                        buf.truncate(n);
                        j.commit(k, &request, &buf);
                        if cancelled {
                            Task::Done
                        } else if let Some(answer) = j.invoke(wasm, &buf, k) {
                            if answer.is_empty() {
                                Task::CloseIn
                            } else {
                                let found = answer.contains(&10);
                                Task::Write(answer, found)
                            }
                        } else {
                            phase = Exhausted;
                            Task::Done
                        }
                    }
                    Task::Write(buf, found) => {
                        let size = amount.min(buf.len() as u64) as usize;
                        let wrote = output.write(&buf[..size]).expect("memory sink");
                        assert_eq!(wrote, size);
                        assert!(wrote > 0);
                        j.commit(k, &request, &buf[..wrote]);
                        if wrote < buf.len() {
                            Task::Write(buf[wrote..].to_vec(), found)
                        } else if found {
                            Task::CloseIn
                        } else {
                            Task::Read
                        }
                    }
                    Task::CloseIn => {
                        j.commit(k, &request, &[]);
                        Task::CloseOut
                    }
                    Task::CloseOut => {
                        j.commit(k, &request, &[]);
                        Task::Done
                    }
                    Task::Done => unreachable!(),
                }
            }
            (3 | 4, Held) | (4, Pending) => {
                j.reply(k, op == 3);
                phase = if cancelled {
                    Cancelled
                } else if op == 4 {
                    Failed
                } else if matches!(task, Task::Done) {
                    Ok
                } else {
                    ticket += 1;
                    Ready
                };
            }
            _ => break,
        }
    }
    let (status, tag, local) = match phase {
        Ok => (0, 0, 0),
        Exhausted => (1, 1, 0),
        Cancelled => (2, 2, 0),
        Failed => (3, 3, ticket),
        Denied => (4, 5, 0),
        Ready => (5, 4, ticket),
        Pending => (6 + u64::from(cancelled), 4, ticket),
        Held => (8 + u64::from(cancelled), 4, ticket),
    };
    let pos = usize::try_from(input.position()).unwrap();
    assert_eq!(j.received, &src[..pos]);
    assert_eq!(&j.written, output.get_ref());
    let unused = steps.len() as u64 - j.events;
    let mut result = j.finish(id, tag);
    result.extend([status, local, unused]);
    bytes(&mut result, &src[pos..]);
    bytes(&mut result, output.get_ref());
    result
}

fn main() {
    let data = std::fs::read_to_string("plans.tsv").unwrap();
    for name in ["line.wasm", "advance.wasm"] {
        let wasm = std::fs::read(name).unwrap();
        for (index, line) in data.lines().enumerate() {
            let mut nums = line
                .split_ascii_whitespace()
                .map(|x| x.parse::<u64>().unwrap());
            let p = Policy {
                input: nums.next().unwrap(),
                output: nums.next().unwrap(),
                read_grant: nums.next().unwrap(),
                write_grant: nums.next().unwrap(),
                cap: nums.next().unwrap(),
            };
            let left = nums.next().unwrap();
            let len = usize::try_from(nums.next().unwrap()).unwrap();
            let src = nums
                .by_ref()
                .take(len)
                .map(|x| u8::try_from(x).unwrap())
                .collect::<Vec<_>>();
            assert_eq!(src.len(), len);
            let mut steps = Vec::new();
            while let Some(op) = nums.next() {
                steps.push([op, nums.next().unwrap(), nums.next().unwrap()]);
            }
            let id = index as u64;
            if cfg!(host_solver) {
                println!("{:?}", session(&wasm, id, p, left, &src, &steps));
            } else {
                // Direct negative profile fixtures, separate from the stream.
                let err = execute_ephemeral_with_memory_budget(
                    &wasm,
                    &src,
                    left,
                    65536,
                    &IoGrants::default(),
                )
                .unwrap_err();
                assert!(
                    matches!(err,ToolError::Trapped{message} if message=="required host profile differs from installed profile")
                );
                println!("[{id}, {left}, 1]");
            }
        }
    }
}
