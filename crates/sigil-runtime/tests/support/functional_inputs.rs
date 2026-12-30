//! Shared request corpus for the instrumented and isolated pilot runs.
const MAX: usize = 4096;

pub fn inputs() -> Vec<Vec<u8>> {
    let mut inputs = vec![vec![]];
    for n in 1..=4 {
        for bits in 0..4usize.pow(n) {
            inputs.push(
                (0..n)
                    .map(|i| [0, 10, 13, 255][(bits >> (2 * i)) & 3])
                    .collect(),
            );
        }
    }
    inputs.extend([
        vec![97; 136],
        vec![97; MAX],
        [vec![255; MAX - 1], vec![10]].concat(),
    ]);
    assert_eq!(inputs.len(), 344);

    inputs
}

pub fn budgets(bytes: &[u8], echo: bool) -> Vec<u64> {
    let cost = bytes.iter().position(|b| *b == 10).unwrap_or(bytes.len()) as u64 + 1;
    if echo {
        vec![0, u64::MAX]
    } else {
        vec![cost, cost - 1, u64::MAX]
    }
}
