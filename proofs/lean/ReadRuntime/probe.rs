//! Run only inside the replay driver's private working directory.
use sigil_runtime::{
    FsGrant, IoGrants, ToolError, ToolResult, execute_ephemeral,
    execute_ephemeral_with_memory_budget,
};
use std::fs;

fn grants(path: &str) -> IoGrants {
    IoGrants {
        fs: vec![FsGrant {
            root: fs::canonicalize(path).unwrap(),
        }],
        ..Default::default()
    }
}

// Host errors carry a status but no fuel field in the public API.
// Zero in that column is a placeholder, not a measured charge.
fn emit(result: Result<ToolResult, ToolError>) {
    let row = match result {
        Ok(value) => {
            let mut row = vec![0, i64::try_from(value.fuel_consumed).unwrap()];
            row.extend(value.output.into_iter().map(i64::from));
            row
        }
        Err(ToolError::FuelExhausted { consumed }) => vec![801, i64::try_from(consumed).unwrap()],
        Err(ToolError::Trapped { message }) => {
            let code = [400, 403, 404, 413, 500]
                .into_iter()
                .find(|n| message == format!("tool returned error ({n})"))
                .unwrap_or_else(|| panic!("unexpected trap {message}"));
            vec![-code, 0]
        }
        Err(ToolError::NoEntryPoint) => panic!("missing guest"),
        Err(ToolError::EntryArity { .. }) => panic!("unexpected guest entry arity"),
        Err(ToolError::EntryCapsUngranted { .. }) => panic!("unexpected guest capability request"),
    };
    println!("{row:?}");
}

const INPUT: &[u8] = b"data/in";
const FILE: &str = "data/in";
const PAGE: usize = 65_536;
const CAP: usize = 5 * 1024 * 1024;

fn main() {
    let images = fs::read("images.bin").unwrap();
    assert_eq!(images.len(), 1546);
    fs::create_dir("data").unwrap();
    fs::create_dir("other").unwrap();
    let grant = grants("data");
    for guest in [&images[297..773], &images[1070..]] {
        let alphabet = [0u8, 10, 13, 44, 255];
        for size in 0..=3 {
            for mut i in 0..alphabet.len().pow(size) {
                let mut word = vec![0; size as usize];
                for b in word.iter_mut().rev() {
                    *b = alphabet[i % alphabet.len()];
                    i /= alphabet.len();
                }
                fs::write(FILE, word).unwrap();
                let n = u64::from(size).max(1);
                for fuel in [0, n, n + 1] {
                    emit(execute_ephemeral(guest, INPUT, fuel, &grant));
                }
            }
        }

        let fit = PAGE - 1024 - INPUT.len();
        for n in [
            fit - 1,
            fit,
            fit + 1,
            fit + PAGE,
            fit + PAGE + 1,
            CAP - 1,
            CAP,
            CAP + 1,
        ] {
            let mut payload = vec![b'z'; n];
            payload[..2].copy_from_slice(b"A\r");
            fs::write(FILE, payload).unwrap();
            let fuel = u64::try_from(n).unwrap();
            for budget in [fuel, fuel + 1] {
                emit(execute_ephemeral(guest, INPUT, budget, &grant));
            }
            emit(execute_ephemeral_with_memory_budget(
                guest,
                INPUT,
                fuel + 1,
                PAGE,
                &grant,
            ));
        }
        fs::write(FILE, b"x").unwrap();
        for path in [
            &[255u8][..],
            &vec![97; PAGE],
            &vec![97; PAGE + 1],
            b"data/missing",
            b"data",
        ] {
            emit(execute_ephemeral(guest, path, 10, &grant));
        }
        emit(execute_ephemeral(guest, INPUT, 10, &grants("other")));
    }
}
