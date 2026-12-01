//! A bounded standard BLAKE3 primitive for the independent Python gate.
//! Fixed binary stdin/stdout protocol; no files, network, shell or commands.
use std::io::{self, Read, Write};

fn serve() -> io::Result<()> {
    let mut input = io::stdin().lock();
    let mut output = io::stdout().lock();
    loop {
        let mut mode = [0u8; 1];
        if input.read(&mut mode)? == 0 { return Ok(()); }
        let mut header = [0u8; 12];
        input.read_exact(&mut header)?;
        let parameter_len = u16::from_le_bytes(header[..2].try_into().unwrap()) as usize;
        let mut remaining = u64::from_le_bytes(header[2..10].try_into().unwrap());
        let output_len = u16::from_le_bytes(header[10..12].try_into().unwrap()) as usize;
        if parameter_len > 256 || remaining > 256*1024*1024 || !(1..=1024).contains(&output_len) {
            return Err(io::Error::new(io::ErrorKind::InvalidData,"hash request limits"));
        }
        let mut parameter = vec![0u8; parameter_len];
        input.read_exact(&mut parameter)?;
        let mut hash = match (mode[0], parameter_len) {
            (0, 0) => blake3::Hasher::new(),
            (1, 32) => blake3::Hasher::new_keyed(parameter.as_slice().try_into().unwrap()),
            (2, 1..=256) => blake3::Hasher::new_derive_key(std::str::from_utf8(&parameter)
                .map_err(|_| io::Error::new(io::ErrorKind::InvalidData,"context UTF-8"))?),
            _ => return Err(io::Error::new(io::ErrorKind::InvalidData,"hash mode/parameter")),
        };
        let mut buffer = [0u8; 65536];
        while remaining > 0 {
            let n = remaining.min(buffer.len() as u64) as usize;
            input.read_exact(&mut buffer[..n])?;
            hash.update(&buffer[..n]);
            remaining -= n as u64;
        }
        let mut answer = vec![0u8; output_len];
        hash.finalize_xof().fill(&mut answer);
        output.write_all(&answer)?;
        output.flush()?;
    }
}

fn main() {
    if let Err(error) = serve() {
        eprintln!("bounded BLAKE3 primitive: {error}");
        std::process::exit(2);
    }
}
