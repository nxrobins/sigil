// Test adapter inserted into the pinned StreamController loop. Fixture
// files are created only on a granted start commit in a private workspace.
use std::fs::{File, OpenOptions, remove_file};
use std::io::Seek;
use std::os::unix::fs::{MetadataExt, OpenOptionsExt};

type Object = (u64, u64);
fn identity(f: &File) -> Object {
    let stat = f.metadata().expect("fixture metadata");
    assert!(stat.is_file());
    (stat.dev(), stat.ino())
}

fn create(path: &str) -> (File, File) {
    let writer = OpenOptions::new()
        .create_new(true)
        .write(true)
        .mode(0o600)
        .open(path)
        .expect("fresh file");
    let reader = File::open(path).expect("fixture reader");
    assert_eq!(identity(&reader), identity(&writer));
    remove_file(path).expect("detach private fixture");
    assert_eq!(reader.metadata().unwrap().nlink(), 0);
    (writer, reader)
}

struct Handle {
    id: u64,
    object: Object,
    file: File,
    position: u64,
}
impl Handle {
    fn new(id: u64, file: File) -> Self {
        Self {
            id,
            object: identity(&file),
            file,
            position: 0,
        }
    }
    fn check(&mut self, grant: u64) {
        assert_eq!(grant, self.id);
        assert_eq!(identity(&self.file), self.object);
        assert_eq!(self.file.stream_position().unwrap(), self.position);
    }
    fn moved(&mut self, n: usize, grant: u64) {
        self.position = self.position.checked_add(n as u64).unwrap();
        self.check(grant);
    }
}

#[derive(Default)]
struct Pair {
    input: Option<Handle>,
    output: Option<Handle>,
    audit: Option<(Object, File)>,
    // Retained in private differential evidence only.
    effects: Vec<u64>,
}
impl Pair {
    fn record(&mut self, ticket: u64, kind: u64, start: u64, limit: u64, data: &[u8]) {
        self.effects.extend([ticket, kind, start, limit]);
        bytes(&mut self.effects, data);
    }
    fn start(&mut self, p: &Policy, k: u64, source: &[u8]) {
        assert!(p.granted() && self.audit.is_none());
        let (mut fill, src) = create("source.fixture");
        fill.write_all(source).expect("fixture setup");
        drop(fill);
        let (dst, audit) = create("sink.fixture");
        let mut rd = Handle::new(p.input, src);
        let mut wr = Handle::new(p.output, dst);
        rd.check(p.read_grant);
        wr.check(p.write_grant);
        assert_ne!(rd.object, wr.object);
        self.audit = Some((wr.object, audit));
        self.input = Some(rd);
        self.output = Some(wr);
        self.record(k, 0, 0, 0, &[]);
    }
    fn read(&mut self, p: &Policy, k: u64, buf: &mut [u8]) -> usize {
        assert!(
            p.granted() && self.output.is_some() && !buf.is_empty() && buf.len() as u64 <= p.cap
        );
        let rd = self.input.as_mut().expect("live input");
        rd.check(p.read_grant);
        let pos = rd.position;
        let n = rd.file.read(buf).expect("fixture read");
        rd.moved(n, p.read_grant);
        self.record(k, 1, pos, p.cap, &buf[..n]);
        n
    }
    fn write(&mut self, p: &Policy, k: u64, buf: &[u8]) -> usize {
        assert!(
            p.granted() && self.input.is_some() && !buf.is_empty() && buf.len() as u64 <= p.cap
        );
        let wr = self.output.as_mut().expect("live sink");
        wr.check(p.write_grant);
        let pos = wr.position;
        let n = wr.file.write(buf).expect("fixture write");
        wr.moved(n, p.write_grant);
        self.record(k, 2, pos, 0, &buf[..n]);
        n
    }
    fn close(&mut self, p: &Policy, k: u64, input: bool) {
        assert!(p.granted() && self.input.is_some() == input && self.output.is_some());
        let mut handle = if input {
            self.input.take()
        } else {
            self.output.take()
        }
        .unwrap();
        handle.check(if input { p.read_grant } else { p.write_grant });
        self.record(k, if input { 3 } else { 4 }, handle.position, 0, &[]);
        drop(handle);
    }
    fn verify(&mut self, j: &Journal, src: &[u8], p: &Policy) {
        if let Some((expected, reader)) = &mut self.audit {
            assert!(p.granted() && identity(reader) == *expected);
            let mut actual = Vec::new();
            reader.read_to_end(&mut actual).unwrap();
            assert!(actual == j.written);
            assert!(src.starts_with(&j.received));
        } else {
            assert!(self.effects.is_empty() && j.received.is_empty() && j.written.is_empty());
        }
    }
}

#[derive(Default)]
struct Projection {
    points: Vec<[u64; 4]>,
}
impl Projection {
    fn sample(&mut self, j: &Journal, state: (Phase, bool, u64)) {
        use Phase::*;
        let (phase, cancelled, k) = state;
        let (code, ticket) = match phase {
            Ok => (0, 0),
            Exhausted => (1, 0),
            Cancelled => (2, 0),
            Failed => (3, k),
            Denied => (4, 0),
            Ready => (5, k),
            Pending => (6 + u64::from(cancelled), k),
            Held => (8 + u64::from(cancelled), k),
        };
        let value = [j.written.len() as u64, j.left, code, ticket];
        if self.points.len() as u64 == j.events {
            self.points.push(value);
        } else {
            assert_eq!(self.points.len() as u64, j.events + 1);
            assert_eq!(self.points.last(), Some(&value));
        }
    }
    fn project(
        &self,
        j: &Journal,
        unused: u64,
        granted: bool,
        progress: bool,
        permitted: bool,
    ) -> Vec<u64> {
        if !granted || !permitted {
            return vec![0];
        }
        let success = unused == 0 && self.points.last().unwrap()[2] == 0;
        let mut answer = vec![if progress { 2 } else { 1 }, u64::from(success)];
        bytes(&mut answer, if success { &j.written } else { &[] });
        if progress {
            answer.extend([unused, self.points.len() as u64]);
            answer.extend(self.points.iter().flatten());
        }
        answer
    }
}
fn finish_fixture(
    mut pair: Pair,
    report: Projection,
    j: Journal,
    steps: usize,
    src: &[u8],
    p: &Policy,
) -> Vec<Vec<u64>> {
    pair.verify(&j, src, p);
    let unused = steps as u64 - j.events;
    // Three possible decisions and a separate private audit stream.
    vec![
        report.project(&j, unused, p.granted(), false, false),
        report.project(&j, unused, p.granted(), false, true),
        report.project(&j, unused, p.granted(), true, true),
        pair.effects,
    ]
}
