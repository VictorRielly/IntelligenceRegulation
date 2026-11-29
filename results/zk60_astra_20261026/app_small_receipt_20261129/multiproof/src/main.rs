use astra_column_multiproof::{expand, pack, Columns};
use std::io::{Read, Write};
use zkp_core::hashtag::HashTag;

fn number<T: std::str::FromStr>(text: &str) -> Result<T, &'static str> {
    text.parse().map_err(|_| "invalid geometry")
}

fn run() -> Result<(), &'static str> {
    let args: Vec<_> = std::env::args().skip(1).collect();
    let [mode, profile, root_hex, count, rows, depth] = args.as_slice() else {
        return Err("expected pack|expand PROFILE ROOT COUNT ROWS DEPTH");
    };
    if !root_hex.is_ascii() || root_hex.len() != 64 {
        return Err("expected a 32-byte commitment root");
    }
    let mut root = [0; 32];
    for (i, byte) in root.iter_mut().enumerate() {
        *byte = u8::from_str_radix(&root_hex[2 * i..2 * i + 2], 16).map_err(|_| "invalid root")?;
    }
    let geometry = Columns {
        count: number(count)?,
        rows: number(rows)?,
        depth: number(depth)?,
    };
    let bound = geometry.native_len()?;
    let tag = HashTag::for_profile(profile);
    let mut bytes = Vec::new();
    std::io::stdin()
        .lock()
        .take(bound as u64 + 1)
        .read_to_end(&mut bytes)
        .map_err(|_| "stdin")?;
    if bytes.len() > bound {
        return Err("opening exceeds geometry");
    }
    let output = match mode.as_str() {
        "pack" => pack(geometry, &bytes, &root, &tag)?,
        "expand" => expand(geometry, &bytes, &root, &tag)?,
        _ => return Err("unknown mode"),
    };
    std::io::stdout()
        .lock()
        .write_all(&output)
        .map_err(|_| "stdout")
}

fn main() -> std::process::ExitCode {
    if let Err(error) = run() {
        eprintln!("{error}");
        return std::process::ExitCode::FAILURE;
    }
    std::process::ExitCode::SUCCESS
}
