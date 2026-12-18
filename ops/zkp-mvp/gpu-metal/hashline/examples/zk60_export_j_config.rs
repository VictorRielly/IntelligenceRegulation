//! CPU-only deterministic exporter for the deployed Profile J (v1 / v2)
//! statement and configuration JSON.
//!
//! Usage:
//!   zk60_export_j_config --profile v2|v1|prod-jv2 --export DIR [--tables DIR]
//!     [--policy ID] [--label L] [--content-len N] [--whole-len N]
//!     [--chunk IDX] [--min-bits N] [--extended] [--out FILE|-]

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    std::process::exit(hashline::private_block::classify_export_j_config_command(&args));
}
