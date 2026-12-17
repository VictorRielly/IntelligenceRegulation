//! BLAKE3 of standard input, printed as 64 lowercase hex digits.
//!
//! The only job of this example is to give `scripts/zk60_check_j_prod_cert.py` the BLAKE3
//! primitive (the Python on the build machine has no `blake3` module). It knows nothing of
//! the prover's framing: the checker builds every framed byte string itself and pipes it in.
//! Usage: `zk60_b3sum < framed-bytes`. Reads stdin in 1 MiB pieces, so any length works.

use std::io::Read;

fn main() {
    let mut hasher = blake3::Hasher::new();
    let mut buf = vec![0u8; 1 << 20];
    let mut stdin = std::io::stdin().lock();
    let mut total: u64 = 0;
    loop {
        let n = match stdin.read(&mut buf) {
            Ok(0) => break,
            Ok(n) => n,
            Err(e) if e.kind() == std::io::ErrorKind::Interrupted => continue,
            Err(e) => {
                eprintln!("zk60_b3sum: read error: {e}");
                std::process::exit(2);
            }
        };
        hasher.update(&buf[..n]);
        total += n as u64;
    }
    let digest = hasher.finalize();
    println!("{} {}", digest.to_hex(), total);
}
