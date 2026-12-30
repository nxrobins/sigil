//! Offline differential test over synthetic, in-memory sessions. Only the
//! grantless chunk computation runs in the tool host. Nothing opens an OS
//! stream on the guest's behalf.
use sigil_runtime::{IoGrants, ToolError, execute_ephemeral_with_memory_budget};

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
    style: u64,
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
    fn ask(&mut self, op: &[u64]) -> u64 {
        let n = self.requests;
        self.requests += 1;
        self.events += 1;
        self.trace.extend([0, n]);
        self.trace.extend(op);
        if self.style == 1 {
            for _ in 0..n % 2 {
                self.delay(n);
            }
        }
        n
    }
    fn quota(&self, n: u64) -> usize {
        match self.style {
            0 => 1,
            1 => 1 + (n % 4) as usize,
            2 => 4096,
            _ => unreachable!(),
        }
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
        if self.style == 1 {
            for _ in 0..n % 3 {
                self.delay(n);
            }
        }
        self.events += 1;
        self.trace.extend([3, n, u64::from(ok)]);
    }
    fn simple(&mut self, op: &[u64]) {
        let k = self.ask(op);
        self.commit(k, op, &[]);
        self.reply(k, true);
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
    fn run(&mut self, wasm: &[u8], mut src: &[u8], mode: u64) -> u64 {
        if mode == 9 {
            return 5;
        }
        self.simple(&[0, 7, 11]);
        let read = [1, 7, if self.style == 2 { 4096 } else { 4 }];
        loop {
            let n = self.ask(&read);
            if mode == 6 {
                return 4;
            }
            if mode == 7 {
                self.reply(n, false);
                return 3;
            }
            let width = if mode == 0 { self.quota(n) } else { 4 };
            let (chunk, rest) = src.split_at(src.len().min(width));
            src = rest;
            if mode == 1 {
                self.cancel();
                self.delay(n);
            }
            self.commit(n, &read, chunk);
            if mode == 1 {
                self.reply(n, true);
                return 2;
            }
            let Some(out) = self.invoke(wasm, chunk, n) else {
                return 1;
            };
            if mode == 2 {
                self.cancel();
                self.reply(n, true);
                return 2;
            }
            self.reply(n, mode != 3);
            if mode == 3 {
                return 3;
            }
            if chunk.is_empty() {
                assert!(out.is_empty());
                break;
            }
            assert!(!out.is_empty());
            let mut pending = out.as_slice();
            while !pending.is_empty() {
                let mut op = vec![2, 11];
                bytes(&mut op, pending);
                let m = self.ask(&op);
                if mode == 8 {
                    return 4;
                }
                if mode == 5 {
                    self.cancel();
                }
                let k = if mode == 4 || mode == 5 {
                    1
                } else {
                    pending.len().min(self.quota(m))
                };
                self.commit(m, &op, &pending[..k]);
                if mode == 4 {
                    self.delay(m);
                    self.reply(m, false);
                    return 3;
                }
                self.reply(m, true);
                if mode == 5 {
                    return 2;
                }
                pending = &pending[k..];
            }
            if out.contains(&10) {
                break;
            }
        }
        self.simple(&[3, 7]);
        self.simple(&[3, 11]);
        0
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

fn main() {
    let data = std::fs::read_to_string("plans.tsv").unwrap();
    for name in ["line.wasm", "advance.wasm"] {
        let wasm = std::fs::read(name).unwrap();
        for (index, line) in data.lines().enumerate() {
            let mut nums = line
                .split_ascii_whitespace()
                .map(|x| x.parse::<u64>().unwrap());
            let style = nums.next().unwrap();
            let mode = nums.next().unwrap();
            let left = nums.next().unwrap();
            let src = nums.map(|x| u8::try_from(x).unwrap()).collect::<Vec<_>>();
            let id = index as u64;
            if cfg!(host_solver) {
                let mut host = Journal {
                    style,
                    left,
                    ..Default::default()
                };
                let tag = host.run(&wasm, &src, mode);
                println!("{:?}", host.finish(id, tag));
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
