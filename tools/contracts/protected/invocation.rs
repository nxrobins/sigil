//! One bounded, non-retryable request per verified process.
use crate::{Failure, Result, ToolResult, hash, process};
use serde::{Deserialize, Serialize};
use std::time::Instant;

#[path = "worker.rs"]
pub(crate) mod worker;

#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct Signed {
    pub descriptor: Vec<u8>,
    pub signature: Vec<u8>,
    pub source: String,
    pub spec: String,
}

#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Frame<T> {
    nonce: [u8; 32],
    signed: T,
    call: Option<(Vec<u8>, u64)>,
}

pub(crate) fn same(expected: &ToolResult, actual: &ToolResult) -> Result<()> {
    if expected.output != actual.output || expected.fuel_consumed != actual.fuel_consumed {
        return Err(Failure::Result);
    }
    Ok(())
}

const VERSION: &[u8; 8] = b"SIGIL-Q\x01";
fn header(frame: &[u8]) -> Vec<u8> {
    let mut bytes = VERSION.to_vec();
    bytes.extend(hash(frame));
    bytes
}

fn decode(frame: &[u8], reply: &[u8], call: bool) -> Result<Option<ToolResult>> {
    let rest = reply
        .strip_prefix(header(frame).as_slice())
        .ok_or(Failure::Worker)?;
    if !call {
        return if rest.is_empty() {
            Ok(None)
        } else {
            Err(Failure::Worker)
        };
    }
    let (fuel, rest) = rest.split_first_chunk().ok_or(Failure::Worker)?;
    let (size, out) = rest.split_first_chunk().ok_or(Failure::Worker)?;
    if out.len() != u32::from_be_bytes(*size) as usize || out.len() > 4096 {
        return Err(Failure::Worker);
    }
    Ok(Some(ToolResult {
        output: out.to_vec(),
        fuel_consumed: u64::from_be_bytes(*fuel),
    }))
}

impl Signed {
    pub fn dispatch(
        &self,
        worker: &process::Worker,
        start: Instant,
        call: Option<(&[u8], u64)>,
    ) -> Result<Option<ToolResult>> {
        let mut nonce = [0; 32];
        getrandom::getrandom(&mut nonce).map_err(|_| Failure::Worker)?;
        let request = Frame {
            nonce,
            signed: self,
            call: call.map(|(b, n)| (b.to_vec(), n)),
        };
        let mut raw = VERSION.to_vec();
        serde_json::to_writer(&mut raw, &request).map_err(|_| Failure::Worker)?;
        let reply = worker.exchange(start, &raw)?;
        decode(&raw, &reply, call.is_some())
    }
}
