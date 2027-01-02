//! Standalone protected launcher. Only the operator chooses the route,
//! profile and deployment. There is no path to an ordinary tool runner.

mod http;
mod mcp;

use serde::Deserialize;
use serde_json::{Value, json};
use sigil_protected::{Refusal, Required, Route};
use sigil_runtime::{IoGrants, ephemeral::ToolResult};
use std::{
    fs::File,
    io::{self, BufRead, Read, Write},
    os::unix::fs::OpenOptionsExt,
    path::Path,
    process::ExitCode,
};

use Refusal::{AssumptionsUnmet, Rejected, Unsupported};
type Result<T> = std::result::Result<T, Refusal>;
const INPUT: usize = 4096;
const SOURCE: usize = 65536;
const FRAME: usize = 512 << 10;

fn number(text: &str) -> Result<u64> {
    let value: u64 = text.parse().map_err(|_| Rejected)?;
    if text != value.to_string() {
        return Err(Rejected);
    }
    Ok(value)
}

fn input(mode: &str, data: &str) -> Result<Vec<u8>> {
    match mode {
        "--input" if data.len() <= INPUT => Ok(data.as_bytes().to_vec()),
        "--input-hex" if data.len() <= INPUT * 2 && data.len() % 2 == 0 && data.is_ascii() => data
            .as_bytes()
            .chunks_exact(2)
            .map(|pair| {
                let h = (pair[0] as char).to_digit(16).ok_or(Rejected)?;
                let l = (pair[1] as char).to_digit(16).ok_or(Rejected)?;
                Ok((h * 16 + l) as u8)
            })
            .collect(),
        _ => Err(Rejected),
    }
}

// Keep the refusal vocabulary closed. No compiler or guest errors on the wire.
fn error(reason: Refusal) -> Value {
    json!({"status":"error","reason":reason.code()})
}

fn output(result: ToolResult) -> Value {
    let hex: String = result.output.iter().map(|b| format!("{b:02x}")).collect();
    json!({"schema_version":2, "command":"forge", "status":"ok",
        "data":{"output_hex":hex, "output_bytes":result.output.len(),
        "fuel_consumed":result.fuel_consumed}})
}

fn emit(response: &Value) -> Result<()> {
    let mut out = io::stdout().lock();
    writeln!(out, "{response}")
        .and_then(|_| out.flush())
        .map_err(|_| AssumptionsUnmet)
}

enum Frame {
    Line(Vec<u8>),
    TooLarge,
    Eof,
}

fn frame(reader: &mut impl BufRead) -> io::Result<Frame> {
    let mut bytes = Vec::new();
    if reader
        .by_ref()
        .take(FRAME as u64 + 1)
        .read_until(b'\n', &mut bytes)?
        == 0
    {
        return Ok(Frame::Eof);
    }
    if bytes.last() == Some(&b'\n') {
        bytes.pop();
    }
    if bytes.len() > FRAME {
        reader.skip_until(b'\n')?;
        return Ok(Frame::TooLarge);
    }
    Ok(Frame::Line(bytes))
}

fn source(path: &Path) -> Result<String> {
    let file = File::options()
        .read(true)
        .custom_flags(libc::O_NOFOLLOW | libc::O_NONBLOCK)
        .open(path)
        .map_err(|_| Rejected)?;
    let meta = file.metadata().map_err(|_| Rejected)?;
    if !meta.is_file() || !(1..=SOURCE as u64).contains(&meta.len()) {
        return Err(Rejected);
    }
    let mut text = String::new();
    file.take(SOURCE as u64 + 1)
        .read_to_string(&mut text)
        .map_err(|_| Rejected)?;
    if text.len() as u64 != meta.len() {
        return Err(Rejected);
    }
    Ok(text)
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Invocation {
    input_hex: String,
    fuel: u64,
}

// Serde also allows tuple-shaped arrays for structs. Require objects and
// deserialize from the original bytes to retain duplicate key checks.
fn invocation(raw: &[u8]) -> Result<(Vec<u8>, u64)> {
    if !serde_json::from_slice::<Value>(raw).is_ok_and(|v| v.is_object()) {
        return Err(Rejected);
    }
    let call: Invocation = serde_json::from_slice(raw).map_err(|_| Rejected)?;
    Ok((input("--input-hex", &call.input_hex)?, call.fuel))
}

// Diagnostic client of the public library. Each line is one invocation.
// No deployment settings can be supplied on stdin.
fn library(config: &Path, path: &Path) -> Result<()> {
    let supplied = source(path)?;
    let owner = Required::open(config, Route::Library)?;
    let mut reader = io::stdin().lock();
    loop {
        let request = match frame(&mut reader).map_err(|_| AssumptionsUnmet)? {
            Frame::Eof => return Ok(()),
            Frame::TooLarge => Err(Rejected),
            Frame::Line(data) => invocation(&data),
        };
        let result = request.and_then(|(bytes, fuel)| {
            owner
                .calls()
                .execute(Some(&supplied), &bytes, fuel, &IoGrants::none())
        });
        emit(&result.map(output).unwrap_or_else(error))?;
    }
}

fn run(args: &[String]) -> Result<()> {
    let [mode, config, rest @ ..] = args else {
        return Err(Unsupported);
    };
    let path = Path::new(config);
    if mode == "--provision-functional-contract" && rest.is_empty() {
        Required::provision(path)?;
        return emit(&json!({"status":"provisioned"}));
    }
    if mode != "--require-functional-contract" {
        return Err(Unsupported);
    }
    match rest {
        [verb, flag, fuel, encoding, data, format]
            if verb == "forge" && flag == "--fuel" && format == "--json" =>
        {
            let budget = number(fuel)?;
            let bytes = input(encoding, data)?;
            let owner = Required::open(path, Route::Forge)?;
            let result = owner
                .calls()
                .execute(None, &bytes, budget, &IoGrants::none())?;
            emit(&output(result))
        }
        [verb] if verb == "mcp" => mcp::serve(path),
        [verb, address, fuel] if verb == "serve" => http::serve(
            path,
            address.parse().map_err(|_| Unsupported)?,
            number(fuel)?,
        ),
        [verb, source] if verb == "library" => library(path, Path::new(source)),
        _ => Err(Unsupported),
    }
}

fn main() -> ExitCode {
    // Keep panics fail-stop and opaque to the client.
    std::panic::set_hook(Box::new(|_| {}));
    let args = std::env::args_os()
        .skip(1)
        .map(|s| s.into_string().map_err(|_| Unsupported))
        .collect::<Result<Vec<String>>>();
    match args.and_then(|v| run(&v)) {
        Ok(()) => ExitCode::SUCCESS,
        Err(reason) => {
            let _ = emit(&error(reason));
            ExitCode::FAILURE
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn closed_launch_and_input_shapes() {
        for args in [
            "--require-functional-pilot missing mcp",
            "--provision-functional-contract missing forge",
            "--require-functional-contract missing mcp --ordinary",
            "--require-functional-contract missing forge --fuel 2 --input abc --json --net",
            "--require-functional-contract missing serve 0.0.0.0:0 4",
            "--require-functional-contract missing serve 127.0.0.1:0 0",
        ] {
            let args: Vec<_> = args.split_whitespace().map(str::to_owned).collect();
            assert!(matches!(run(&args), Err(Unsupported)));
        }
        assert_eq!(input("--input-hex", "fF00").unwrap(), [255, 0]);
        assert!(input("--input-hex", "é").is_err());
        assert!(input("--input-hex", "1").is_err());
        assert!(input("--input", &"A".repeat(INPUT + 1)).is_err());
        assert!(number("+2").is_err());
        assert!(number("02").is_err());
    }

    #[test]
    fn bounded_library_frames() {
        let call = br#"{"input_hex":"01","fuel":2}"#;
        let mut data = vec![b'a'; FRAME + 1];
        data.push(b'\n');
        data.extend_from_slice(call);
        let mut reader = &data[..];
        assert!(matches!(frame(&mut reader).unwrap(), Frame::TooLarge));
        let Frame::Line(raw) = frame(&mut reader).unwrap() else {
            panic!()
        };
        assert_eq!(invocation(&raw).unwrap(), (vec![1], 2));
        assert!(matches!(frame(&mut reader).unwrap(), Frame::Eof));
        for malformed in [
            r#"["01",2]"#,
            r#"{"input_hex":"01","fuel":2,"fuel":1}"#,
            r#"{"input_hex":"01","fuel":2,"generation":1}"#,
            r#"{"input_hex":"01","fuel":-2}"#,
        ] {
            assert!(invocation(malformed.as_bytes()).is_err());
        }
    }
}
