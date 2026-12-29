//! Relate the small functional program to the actual v9 semantic prefix.
//! This checker works backwards through predecessors, independently of
//! the forward fixed point used by formal.rs. Reconstruct every reaching
//! value, phi, immediate, branch target and policy mask in the fragment.
use super::{CaptureError::SecuritySubject, EXPORT, Result, air::Image};
use crate::formal_v9;
use sigil_abi::host_contract::{HostContractProfile, SecurityLabel};
use std::collections::{BTreeMap, BTreeSet};

type Values = BTreeMap<u64, u64>;
type Operand = (u8, u64);

fn ensure(ok: bool) -> Result<()> {
    if ok { Ok(()) } else { Err(SecuritySubject) }
}

struct Plan {
    pred: Vec<Vec<usize>>,
    last: Vec<Values>,
    entry: Vec<Values>,
    phi: Vec<Values>,
    types: Vec<u64>,
}

impl Plan {
    fn build(image: &Image) -> Result<Self> {
        let n = image.blocks.len();
        let mut p = Self {
            pred: vec![vec![]; n],
            last: vec![Values::new(); n],
            entry: vec![Values::new(); n],
            phi: vec![Values::new(); n],
            types: image.types.clone(),
        };
        for (i, block) in image.blocks.iter().enumerate() {
            for &[op, x, y, z, _] in block {
                match op {
                    0..=6 => {
                        p.types.push(image.types[x as usize]);
                        p.last[i].insert(x, p.types.len() as u64);
                    }
                    7 => (),
                    8 => p.pred[x as usize].push(i),
                    9 | 10 => {
                        p.pred[y as usize].push(i);
                        p.pred[z as usize].push(i);
                    }
                    _ => return Err(SecuritySubject),
                }
            }
        }
        for i in 0..n {
            for (x, ty) in image.types.iter().enumerate() {
                let x = x as u64;
                let mut seen = BTreeSet::new();
                let mut work = vec![i];
                let mut defs = BTreeSet::new();
                while let Some(b) = work.pop() {
                    if !seen.insert(b) {
                        continue;
                    }
                    if b == 0 {
                        defs.insert(x + 1);
                    }
                    for &parent in &p.pred[b] {
                        if let Some(&v) = p.last[parent].get(&x) {
                            defs.insert(v);
                        } else {
                            work.push(parent);
                        }
                    }
                }
                // A path without a definition cannot contribute an
                // initialized local. Omit it, so a later use fails closed.
                if defs.is_empty() || (x >= 2 && defs.contains(&(x + 1))) {
                    continue;
                }
                let value = if defs.len() == 1 {
                    *defs.first().ok_or(SecuritySubject)?
                } else {
                    p.types.push(*ty);
                    let fresh = p.types.len() as u64;
                    p.phi[i].insert(x, fresh);
                    fresh
                };
                p.entry[i].insert(x, value);
            }
        }
        Ok(p)
    }

    fn incoming(&self, i: usize, x: u64) -> Result<Vec<Operand>> {
        let mut values = BTreeSet::new();
        if i == 0 {
            values.insert((0, x + 1));
        }
        for &parent in &self.pred[i] {
            let v = self.last[parent]
                .get(&x)
                .or_else(|| self.entry[parent].get(&x))
                .ok_or(SecuritySubject)?;
            values.insert((0, *v));
        }
        Ok(values.into_iter().collect())
    }
}

fn word(node: &[u8], i: usize) -> u64 {
    u32::from_le_bytes(
        node[i..i + 4]
            .try_into()
            .expect("v9 rows use fixed four-byte fields"),
    )
    .into()
}

struct Records<'a> {
    code: std::vec::IntoIter<&'a [u8]>,
    policy: Vec<(u64, u64)>,
}

impl Records<'_> {
    fn instruction(&mut self, block: usize, op: u64, dst: u64, args: &[Operand]) -> Result<()> {
        let row = self.code.next().ok_or(SecuritySubject)?;
        ensure(
            row[0] == 37
                && word(row, 4) == 1
                && word(row, 8) == block as u64 + 1
                && word(row, 12) == dst
                && word(row, 16) == args.len() as u64
                && word(row, 20) == op,
        )?;
        let id = word(row, 24);
        match op {
            3 => self.policy.push((id, 0)),  // if
            5 => self.policy.push((id, 1)),  // loop
            17 => self.policy.push((id, 5)), // byte address
            _ => {}
        }
        for (pos, &(kind, value)) in args.iter().enumerate() {
            let r = self.code.next().ok_or(SecuritySubject)?;
            ensure(
                r[0] == 38
                    && r[3] == kind
                    && word(r, 4) == id
                    && word(r, 8) == pos as u64
                    && word(r, 12) + (word(r, 16) << 32) == value,
            )?;
        }
        Ok(())
    }
}

pub(super) fn check(image: &Image, bytes: &[u8], host: &HostContractProfile) -> Result<()> {
    let decl = formal_v9::decode(bytes).map_err(|_| SecuritySubject)?;
    let [root] = decl.roots.as_slice() else {
        return Err(SecuritySubject);
    };
    ensure(
        decl.host_profile.as_ref() == Some(host)
            && decl.actor_bindings.is_empty()
            && decl.ffi_bindings.is_empty()
            && root.function_id == 1
            && root.role == 2
            && !root.is_entry
            && root.export_name == EXPORT
            && root.entry_occurrence == SecurityLabel::Public
            && root.return_occurrence == SecurityLabel::Public,
    )?;
    let plan = Plan::build(image)?;
    let rows = decl.legacy_v8[12..]
        .as_chunks::<32>()
        .0
        .iter()
        .map(|r| r.as_slice());
    let mut functions = rows.clone().filter(|r| r[0] == 34);
    let f = functions.next().ok_or(SecuritySubject)?;
    ensure(
        functions.next().is_none()
            && f[3] == 1
            && word(f, 4) == 1
            && word(f, 8) == 1
            && word(f, 12) == image.blocks.len() as u64
            && word(f, 16) == plan.types.len() as u64
            && word(f, 20) == 0,
    )?;
    // The role-2 result has an Internal payload ceiling even though the
    // occurrence of returning is Public. Slots 1 and 2 are Public inputs.
    let labels = rows.clone().filter(|r| r[0] == 39);
    ensure(labels.clone().count() == plan.types.len() + 1)?;
    for (i, r) in labels.enumerate() {
        let (label, flags, role) = match i {
            0 => (1, 1, 2),
            1 | 2 => (0, 1, 0),
            _ => (0, 0, 1),
        };
        ensure(
            r[1..4] == [label, label, flags]
                && word(r, 4) == 1
                && word(r, 8) == i as u64
                && word(r, 12) == role
                && word(r, 16) == 0
                && word(r, 20) == role,
        )?;
    }
    let values = rows.clone().filter(|r| r[0] == 35);
    ensure(values.clone().count() == plan.types.len())?;
    for (i, (r, &ty)) in values.zip(&plan.types).enumerate() {
        ensure(
            word(r, 4) == 1
                && word(r, 8) == i as u64 + 1
                && word(r, 12) == if ty == 0 { 4 } else { 1 }
                && word(r, 16) == 0
                && word(r, 20) == 0,
        )?;
    }
    let mut records = Records {
        code: rows
            .clone()
            .filter(|r| matches!(r[0], 36..=38))
            .collect::<Vec<_>>()
            .into_iter(),
        policy: vec![],
    };
    let mut next = image.types.len() as u64;
    for (i, block) in image.blocks.iter().enumerate() {
        let header = records.code.next().ok_or(SecuritySubject)?;
        ensure(
            header[0] == 36
                && word(header, 4) == 1
                && word(header, 8) == i as u64 + 1
                && word(header, 12) == (block.len() + plan.phi[i].len()) as u64,
        )?;
        let mut current = plan.entry[i].clone();
        for (&x, &dst) in &plan.phi[i] {
            records.instruction(i, 2, dst, &plan.incoming(i, x)?)?;
        }
        for &[tag, x, y, z, m] in block {
            let val = |slot| current.get(&slot).map(|&id| (0, id)).ok_or(SecuritySubject);
            let target = |id| (1, id + 1);
            let (op, args) = match tag {
                0 => (0, vec![(3, 0), (3, y)]),
                1 => (2, vec![val(y)?]),
                2..=5 => (
                    0,
                    vec![
                        val(y)?,
                        val(z)?,
                        (3, 5),
                        (3, [0, 2, 11, 15][tag as usize - 2]),
                    ],
                ),
                6 => (17, vec![val(y)?]),
                7 => (28, vec![val(x)?]),
                8 => (4, vec![target(x)]),
                9 => (5, vec![val(x)?, target(y), target(z)]),
                10 => {
                    let mut args = vec![val(x)?, target(y), target(z)];
                    if m > 0 {
                        args.push((1, m));
                    }
                    (3, args)
                }
                _ => return Err(SecuritySubject),
            };
            let dst = if tag <= 6 {
                next += 1;
                current.insert(x, next);
                next
            } else {
                0
            };
            records.instruction(i, op, dst, &args)?;
        }
    }
    ensure(records.code.next().is_none())?;
    let policies = rows.filter(|r| r[0] == 41);
    ensure(policies.clone().count() == records.policy.len())?;
    for (r, (owner, class)) in policies.zip(records.policy) {
        ensure(
            word(r, 4) == owner
                && word(r, 8) == 1
                && word(r, 12) == class + 20
                && word(r, 16) == 0
                && word(r, 20) == class,
        )?;
    }
    Ok(())
}

#[cfg(all(test, feature = "solver"))]
mod tests {
    use super::super::profile;
    use super::*;
    use crate::functional::observe;

    #[test]
    fn independent_associations_reject_projection_drift() {
        for src in [profile::ECHO, profile::LINE, profile::OMIT] {
            let ctx = profile::profile();
            let host = ctx.host_profile().expect("the fixture pins a host");
            let obs = observe("case.sigil", src, &ctx)
                .expect("the original fixture passes ordinary checks");
            let image =
                Image::new(obs.before_memory(), false).expect("the fixture uses supported AIR");
            let csir = obs
                .project()
                .expect("the verified subject can be projected");
            check(&image, &csir, host).expect("the original associations match");
            let mut count = 0;
            for (i, row) in csir[12..]
                .as_chunks::<32>()
                .0
                .iter()
                .map(|r| r.as_slice())
                .enumerate()
            {
                let offset = match row[0] {
                    34 => 8,
                    35 => 12,
                    36 => 12,
                    37 => 20,
                    38 => 12,
                    39 => 1,
                    41 => 8,
                    _ => continue,
                };
                let mut changed = csir.clone();
                changed[12 + i * 32 + offset] ^= 1;
                // Ordinary framing alone still accepts the data.
                formal_v9::decode(&changed).expect("mutation preserves row framing");
                assert_eq!(check(&image, &changed, host), Err(SecuritySubject));
                count += 1;
            }
            assert!(count >= 30);
        }
    }
}
