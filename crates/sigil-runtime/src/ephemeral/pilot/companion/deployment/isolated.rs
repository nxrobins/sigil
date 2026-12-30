//! Revalidate and execute a Public tool in a disposable process. A request
//! supplies no executable, environment, policy, certificate or proof hint.
mod process;

use super::super::{Contract, MAGIC, MAX_INPUT, MAX_NAME_BYTES, Policy, SIZE};
use super::durable::Approval;
use super::{
    Candidate, CertificateJson, Endpoint, Execution, Failure, IoGrants, Reload, Result, ToolResult,
    certificate, checked_image, invoke, stable,
};
use crate::ephemeral::pilot::preflight;
use sha2::{Digest, Sha256};
use std::io::{Read, Write};
use std::time::Instant;

pub use process::{MemoryBound, Worker};

const SOURCE: usize = 65536;
const RECORD: usize = 4 << 20;
const CERT: usize = 65536;
const VERSION: &[u8; 8] = b"SIGIL-W\x01";
const MAX_FRAME: usize =
    VERSION.len() + 32 + 1 + SIZE + 5 * 4 + MAX_NAME_BYTES + SOURCE + RECORD + CERT + 8 + MAX_INPUT;
const MAX_REPLY: usize = VERSION.len() + 32 + 8 + 4 + MAX_INPUT;

pub(super) struct Isolated {
    approval: Option<Box<Approval>>,
    worker: Worker,
    policy: Policy,
    name: String,
    source: String,
    companion: [u8; SIZE],
    record: Vec<u8>,
}

pub(super) struct Checks<'a> {
    pub current: &'a dyn Fn() -> Result<()>,
    pub approval: Option<Box<Approval>>,
}

// The wire certificate is compared with our *encoding* of freshly generated
// stable typed fields. There is no parser for supplied certificate bytes.
fn encode(cert: &CertificateJson) -> Result<Vec<u8>> {
    let mut bytes = vec![0; CERT];
    let mut space = &mut bytes[..];
    serde_json::to_writer(&mut space, cert).map_err(|_| Failure::Certificate)?;
    let length = CERT - space.len();
    bytes.truncate(length);
    Ok(bytes)
}

fn check_subject(policy: Policy, frozen: Candidate<'_>, record: &[u8]) -> Result<()> {
    policy.check()?;
    if frozen.name.is_empty()
        || frozen.name.len() > MAX_NAME_BYTES
        || frozen.name.contains('\0')
        || frozen.source.len() > SOURCE
        || record.is_empty()
        || record.len() > RECORD
    {
        return Err(Failure::Subject);
    }
    if policy.companion(record)? != frozen.companion {
        return Err(Failure::Companion);
    }
    Ok(())
}

impl Reload<'_> {
    /// Operator-only. All compilation, including initial verification, runs
    /// under the external deadline. Never issue a local review on failure.
    pub fn install_isolated(
        self,
        worker: &Worker,
        policy: Policy,
        chosen: Candidate<'_>,
        record: &[u8],
        supplied: CertificateJson,
    ) -> Result<Endpoint> {
        self.install_checked(
            worker,
            policy,
            chosen,
            record,
            supplied,
            Checks {
                current: &|| Ok(()),
                approval: None,
            },
        )
    }

    pub(super) fn install_checked(
        self,
        worker: &Worker,
        policy: Policy,
        chosen: Candidate<'_>,
        record: &[u8],
        supplied: CertificateJson,
        checks: Checks<'_>,
    ) -> Result<Endpoint> {
        let start = Instant::now();
        (checks.current)()?;
        if self.0.last != policy.generation {
            return Err(Failure::Generation);
        }
        let _permit = process::Permit::acquire()?;
        check_subject(policy, chosen, record)?;
        let tool = Isolated {
            approval: checks.approval,
            worker: worker.clone(),
            policy,
            name: chosen.name.into(),
            source: chosen.source.into(),
            companion: chosen
                .companion
                .try_into()
                .map_err(|_| Failure::Companion)?,
            record: record.to_vec(),
        };
        let cert = stable(supplied);
        let verified = tool.dispatch(start, &cert, None);
        (checks.current)()?;
        verified?;
        process::time_left(start)?;
        Ok(self.publish(Execution::Isolated(tool), cert))
    }
}

impl Isolated {
    pub(super) fn run(
        &self,
        candidate: Candidate<'_>,
        input: &[u8],
        budget: u64,
        grants: &IoGrants,
        cert: &CertificateJson,
        check: impl Fn() -> Result<()>,
    ) -> Result<ToolResult> {
        let start = Instant::now();
        check()?;
        preflight(input, grants)?;
        let frozen = Candidate {
            name: &self.name,
            source: &self.source,
            companion: &self.companion,
        };
        self.policy
            .check_call(frozen, candidate, input.len(), budget)?;
        let _permit = process::Permit::acquire()?;
        let result = self.dispatch(start, cert, Some((input, budget)));
        check()?;
        let actual = result?.ok_or(Failure::Worker)?;
        // Independently check the exact Public result and charge at the
        // process boundary. This does not replace any verification step.
        check_output(self.policy.contract, input, &actual)?;
        process::time_left(start)?;
        Ok(actual)
    }
}

fn check_output(contract: Contract, input: &[u8], actual: &ToolResult) -> Result<()> {
    let (expected, cost) = match contract {
        Contract::Echo => (input, 0),
        Contract::FirstLine => {
            let index = input
                .iter()
                .position(|&b| b == b'\n')
                .unwrap_or(input.len());
            (&input[..(index + 1).min(input.len())], index as u64 + 1)
        }
    };
    if actual.output != expected || actual.fuel_consumed != cost {
        return Err(Failure::Result);
    }
    Ok(())
}

impl Isolated {
    fn dispatch(
        &self,
        start: Instant,
        cert: &CertificateJson,
        call: Option<(&[u8], u64)>,
    ) -> Result<Option<ToolResult>> {
        let certificate = encode(cert)?;
        let authorize = || {
            if let Some(approval) = &self.approval {
                check_subject(
                    self.policy,
                    Candidate {
                        name: &self.name,
                        source: &self.source,
                        companion: &self.companion,
                    },
                    &self.record,
                )?;
                approval.verify(
                    self.worker.digest(),
                    &self.name,
                    &self.source,
                    &certificate,
                    &self.companion,
                )?;
            }
            Ok(())
        };
        authorize()?;
        let mut nonce = [0; 32];
        getrandom::getrandom(&mut nonce).map_err(|_| Failure::Worker)?;
        let mut frame = VERSION.to_vec();
        frame.extend(nonce);
        frame.push(u8::from(call.is_some()));
        frame.extend(self.companion);
        field(&mut frame, self.name.as_bytes());
        field(&mut frame, self.source.as_bytes());
        field(&mut frame, &self.record);
        field(&mut frame, &certificate);
        if let Some((input, budget)) = call {
            frame.extend(budget.to_be_bytes());
            field(&mut frame, input);
        }
        let response = self.worker.exchange(start, &frame)?;
        authorize()?;
        decode(&frame, &response, call.is_some())
    }
}

fn decode(frame: &[u8], response: &[u8], is_call: bool) -> Result<Option<ToolResult>> {
    let mut data = response
        .strip_prefix(&reply_header(frame)[..])
        .ok_or(Failure::Worker)?;
    let result = if is_call {
        let fuel_consumed = u64::from_be_bytes(take(&mut data)?);
        let output = read_field(&mut data, MAX_INPUT)?.to_vec();
        Some(ToolResult {
            output,
            fuel_consumed,
        })
    } else {
        None
    };
    if !data.is_empty() {
        return Err(Failure::Worker);
    }
    Ok(result)
}

fn reply_header(frame: &[u8]) -> Vec<u8> {
    let mut header = VERSION.to_vec();
    header.extend(Sha256::digest(frame));
    header
}

fn field(out: &mut Vec<u8>, bytes: &[u8]) {
    out.extend((bytes.len() as u32).to_be_bytes());
    out.extend_from_slice(bytes);
}

fn take<const N: usize>(buf: &mut &[u8]) -> Result<[u8; N]> {
    let (front, tail) = buf.split_first_chunk().ok_or(Failure::Worker)?;
    *buf = tail;
    Ok(*front)
}

fn read_field<'a>(buf: &mut &'a [u8], limit: usize) -> Result<&'a [u8]> {
    let len = u32::from_be_bytes(take(buf)?) as usize;
    if len > limit {
        return Err(Failure::Worker);
    }
    let (front, tail) = buf.split_at_checked(len).ok_or(Failure::Worker)?;
    *buf = tail;
    Ok(front)
}

fn handle(frame: &[u8]) -> Result<Vec<u8>> {
    let mut buf = frame.strip_prefix(VERSION).ok_or(Failure::Worker)?;
    let _nonce = take::<32>(&mut buf)?;
    let [op] = take(&mut buf)?;
    let companion = take::<SIZE>(&mut buf)?;
    let mut h = companion.strip_prefix(MAGIC).ok_or(Failure::Companion)?;
    let contract = match take(&mut h)? {
        [1] => Contract::Echo,
        [2] => Contract::FirstLine,
        _ => return Err(Failure::Policy),
    };
    let policy = Policy {
        contract,
        generation: u64::from_be_bytes(take(&mut h)?),
        max_public_bytes: u16::from_be_bytes(take(&mut h)?),
        max_budget: u64::from_be_bytes(take(&mut h)?),
    };
    let frozen = Candidate {
        name: str::from_utf8(read_field(&mut buf, MAX_NAME_BYTES)?)
            .map_err(|_| Failure::Subject)?,
        source: str::from_utf8(read_field(&mut buf, SOURCE)?).map_err(|_| Failure::Subject)?,
        companion: &companion,
    };
    let record = read_field(&mut buf, RECORD)?;
    let cert = read_field(&mut buf, CERT)?;
    let call = match op {
        0 => None,
        1 => {
            let budget = u64::from_be_bytes(take(&mut buf)?);
            let input = read_field(&mut buf, MAX_INPUT)?;
            policy.check_call(frozen, frozen, input.len(), budget)?;
            Some((input, budget))
        }
        _ => return Err(Failure::Worker),
    };
    if !buf.is_empty() || cert.is_empty() {
        return Err(Failure::Worker);
    }
    check_subject(policy, frozen, record)?;
    let subject = policy.fresh(frozen, record)?;
    if encode(&certificate(&subject.1))? != cert {
        return Err(Failure::Certificate);
    }
    let mut response = reply_header(frame);
    if let Some((input, budget)) = call {
        let result = invoke(input, budget, &IoGrants::none(), || Ok(subject))?;
        response.extend(result.fuel_consumed.to_be_bytes());
        field(&mut response, &result.output);
    } else {
        checked_image(subject.0, &subject.1, &subject.2)?;
    }
    Ok(response)
}

/// Internal entry point of the single-use binary only. Permanently lowers
/// this process's resource limits before reading standard input.
#[doc(hidden)]
pub fn worker_request() -> bool {
    if process::restrict().is_err() {
        return false;
    }
    let mut data = Vec::new();
    if std::io::stdin()
        .take(MAX_FRAME as u64 + 1)
        .read_to_end(&mut data)
        .is_err()
        || data.len() > MAX_FRAME
    {
        return false;
    }
    let Ok(response) = handle(&data) else {
        return false;
    };
    let mut stdout = std::io::stdout().lock();
    stdout
        .write_all(&response)
        .and_then(|()| stdout.flush())
        .is_ok()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn response_is_bound_to_the_exact_request_and_operation() {
        let frame = b"one frozen invocation";
        let header = reply_header(frame);
        assert!(
            decode(frame, &header, false)
                .expect("an installation reply carries only a header")
                .is_none()
        );
        let mut reply = header.clone();
        reply.extend(2u64.to_be_bytes());
        field(&mut reply, b"x\n");
        let valid = decode(frame, &reply, true)
            .expect("reply matches the call")
            .expect("a call reply contains an answer");
        check_output(Contract::FirstLine, b"x\ny", &valid)
            .expect("worker returned the correct prefix and charge");
        for length in 0..reply.len() {
            assert!(decode(frame, &reply[..length], true).is_err());
        }
        assert!(decode(frame, &reply, false).is_err());
        for i in 0..frame.len() {
            let mut other = frame.to_vec();
            other[i] ^= 1;
            assert!(decode(&other, &reply, true).is_err());
        }
        for i in 0..reply.len() {
            let mut other = reply.clone();
            other[i] ^= 1;
            if let Ok(Some(actual)) = decode(frame, &other, true) {
                assert_eq!(
                    check_output(Contract::FirstLine, b"x\ny", &actual),
                    Err(Failure::Result)
                );
            }
        }
        reply.push(0);
        assert!(decode(frame, &reply, true).is_err());
        assert_eq!(
            check_output(Contract::Echo, b"x\n", &valid),
            Err(Failure::Result)
        );
    }
}
