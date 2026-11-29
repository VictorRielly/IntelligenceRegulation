//! Scratch-only classifier entry point for the D84 equality gate.

use sha2::{Digest, Sha256};
use std::path::Path;

const IDS: &str = "cf37c7a269936c015c568effa5d3058a9951be34822438ef05adb80fd5144136";
const EXPORT: &str = "9464388091d8095f8491f2990fde54e3b1f2b06f2a5c6ad1e72eff09cd4ce20a";
const POLICY: &str = "shieldstral-1.0-3b-moderate-sexual/1";

fn sha(path: &Path) -> String {
    format!("{:x}", Sha256::digest(std::fs::read(path).expect("read pinned public fixture")))
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let [export, fixture, out, label] = args.as_slice() else {
        eprintln!("usage: d84_first_block_fixture EXPORT PUBLIC_FIXTURE SCRATCH CONTEXT");
        std::process::exit(2);
    };
    assert_eq!(std::env::var("HL_GPU").as_deref(), Ok("0"));
    assert_eq!(std::env::var("HL_CLASSIFY_HOST_FAST").as_deref(), Ok("0"));
    assert_eq!(sha(&Path::new(export).join("profile.json")), EXPORT);
    let ids = Path::new(fixture).join("content.ids");
    assert_eq!(sha(&ids), IDS);
    let path = |v: &Path| v.to_str().expect("UTF-8 fixture path").to_owned();
    let flags = vec![
        "--export".into(), export.clone(), "--tables".into(), path(&Path::new(export).join("token_io")),
        "--policy".into(), POLICY.into(), "--label".into(), label.clone(),
        "--dev-w16b6b-public-content-only".into(), "--content-file".into(), path(&ids),
        "--chunk".into(), "0".into(), "--seq-dir".into(), path(&Path::new(fixture).join("activations/chunk")),
        "--out".into(), path(&Path::new(out).join("public/receipt")),
        "--owner-dir".into(), path(&Path::new(out).join("owner")),
    ];
    std::process::exit(hashline::private_block::classify_prove_command(&flags));
}
