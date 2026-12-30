// Inserted into the pinned StreamController test probe by replay.py.
// Read only. The journal, cursors and phase remain owned by session().
fn observe(
    points: &mut Vec<[u64; 5]>,
    input: &Cursor<&[u8]>,
    output: &Cursor<Vec<u8>>,
    journal: &Journal,
    state: (Phase, bool, u64),
) {
    use Phase::*;
    let (phase, cancelled, ticket) = state;
    let (code, local) = match phase {
        Ok => (0, 0),
        Exhausted => (1, 0),
        Cancelled => (2, 0),
        Failed => (3, ticket),
        Denied => (4, 0),
        Ready => (5, ticket),
        Pending => (6 + u64::from(cancelled), ticket),
        Held => (8 + u64::from(cancelled), ticket),
    };
    let rd = input.position();
    let wr = output.position();
    assert_eq!(rd, journal.received.len() as u64);
    assert_eq!(wr, journal.written.len() as u64);
    assert_eq!(journal.received, &input.get_ref()[..rd as usize]);
    assert_eq!(&journal.written, output.get_ref());
    let value = [rd, wr, journal.left, code, local];
    if points.len() as u64 == journal.events {
        points.push(value);
    } else {
        // A refused instruction must not change either cursor or the state.
        assert_eq!(points.len() as u64, journal.events + 1);
        assert_eq!(points.last(), Some(&value));
    }
}
