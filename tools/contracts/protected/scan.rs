//! Independent, bounded interpreter of the reviewed scan *specification*.
//! Program-side expressions are checked by the translation verifier.
use crate::{Failure, Result};
use serde::Deserialize;
use serde_json::Value;
use sigil_runtime::ToolResult;

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Fold {
    stop: Value,
    next: Value,
    hit: String,
    finish: String,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Spec {
    version: u8,
    revision: u64,
    entry: String,
    kind: String,
    input: String,
    output: String,
    fold: Fold,
}

enum Term {
    Number(i64),
    Read(usize),
    Binary(bool, Box<Term>, Box<Term>),
}

impl Term {
    fn parse(value: &Value, depth: u8) -> Result<Self> {
        if depth == 0 {
            return Err(Failure::Policy);
        }
        if let Some(n) = value.as_i64() {
            return Ok(Self::Number(n));
        }
        if let Some(s) = value.as_str() {
            let i = ["i", "n", "a", "b", "key"]
                .iter()
                .position(|&v| v == s)
                .ok_or(Failure::Policy)?;
            return Ok(Self::Read(i));
        }
        let Some([Value::String(op), a, b]) = value.as_array().map(Vec::as_slice) else {
            return Err(Failure::Policy);
        };
        if !matches!(op.as_str(), "+" | "-") {
            return Err(Failure::Policy);
        }
        Ok(Self::Binary(
            op == "+",
            Box::new(Self::parse(a, depth - 1)?),
            Box::new(Self::parse(b, depth - 1)?),
        ))
    }

    fn eval(&self, env: &[i64; 5]) -> Result<i64> {
        match self {
            Self::Number(n) => Ok(*n),
            Self::Read(i) => Ok(env[*i]),
            Self::Binary(add, x, y) => {
                let (a, b) = (x.eval(env)?, y.eval(env)?);
                if *add {
                    a.checked_add(b)
                } else {
                    a.checked_sub(b)
                }
                .ok_or(Failure::Policy)
            }
        }
    }
}

pub(crate) struct Scan {
    pub keyed: bool,
    pub suffix: bool,
    cmp: String,
    left: Term,
    right: Term,
    update: Term,
}

impl Scan {
    pub fn parse(raw: &str) -> Result<Self> {
        if raw.len() > 4096 || !raw.trim_start().starts_with('{') {
            return Err(Failure::Policy);
        }
        let spec: Spec = serde_json::from_str(raw).map_err(|_| Failure::Policy)?;
        if spec.version != 1
            || spec.revision == 0
            || spec.kind != "scan"
            || spec.entry != "tool_main"
            || !matches!(spec.input.as_str(), "plain" | "keyed")
            || !matches!(spec.output.as_str(), "prefix" | "suffix")
            || spec.fold.hit != "i"
            || spec.fold.finish != "n"
        {
            return Err(Failure::Policy);
        }
        let shape: Value = serde_json::from_str(raw).map_err(|_| Failure::Policy)?;
        if !shape["fold"].is_object() {
            return Err(Failure::Policy);
        }
        let Some([Value::String(op), x, y]) = spec.fold.stop.as_array().map(Vec::as_slice) else {
            return Err(Failure::Policy);
        };
        if !matches!(op.as_str(), "==" | "!=" | "<" | ">" | "<=" | ">=") {
            return Err(Failure::Policy);
        }
        Ok(Self {
            keyed: spec.input == "keyed",
            suffix: spec.output == "suffix",
            cmp: op.clone(),
            left: Term::parse(x, 8)?,
            right: Term::parse(y, 8)?,
            update: Term::parse(&spec.fold.next, 8)?,
        })
    }

    // Every branch below must succeed before the guest can start. The
    // parent computes the same obligation on its immutable request bytes.
    pub fn expected(&self, input: &[u8], budget: u64, cfg: &crate::Config) -> Result<ToolResult> {
        if input.len() > usize::from(cfg.limit)
            || budget == 0
            || budget > cfg.budget
            || !input.iter().all(|b| (cfg.low..=cfg.high).contains(b))
        {
            return Err(Failure::Policy);
        }
        let (key, data) = if self.keyed {
            let (&k, rest) = input.split_first().ok_or(Failure::InputSize)?;
            (k, rest)
        } else {
            (0, input)
        };
        let mut acc = 0;
        let mut cut = data.len();
        for (i, &byte) in data.iter().enumerate() {
            let env = [
                i as i64,
                data.len() as i64,
                acc,
                i64::from(byte),
                i64::from(key),
            ];
            let (x, y) = (self.left.eval(&env)?, self.right.eval(&env)?);
            if match self.cmp.as_str() {
                "==" => x == y,
                "!=" => x != y,
                "<" => x < y,
                ">" => x > y,
                "<=" => x <= y,
                ">=" => x >= y,
                _ => return Err(Failure::Policy),
            } {
                cut = i;
                break;
            }
            acc = self.update.eval(&env)?;
        }
        let cost = cut as u64 + 1;
        if cost > budget {
            return Err(Failure::Policy);
        }
        let output = if self.suffix {
            &data[cut..]
        } else {
            &data[..cut]
        };
        // MCP returns text. A valid UTF-8 input can have a non-text slice.
        if cfg.route == "mcp"
            && (std::str::from_utf8(input).is_err() || std::str::from_utf8(output).is_err())
        {
            return Err(Failure::InputSize);
        }
        Ok(ToolResult {
            output: output.to_vec(),
            fuel_consumed: cost,
        })
    }
}
