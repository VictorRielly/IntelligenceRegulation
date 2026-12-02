//! D97 part 1 driver: `probe` (64-bit integers through CubeCL on Metal),
//! `identity` (word-for-word equality against zkp-core's CPU NTT and hashline's
//! Metal NTT), `bench` (CubeCL vs hashline's Metal NTT, warm, resident data).

mod cube_blake3;
mod cube_field;
mod cube_ntt;
mod hl_metal;

use cube_ntt::{as_bytes, to_u64s, CubeNtt, MODE_COPY};
use cubecl::prelude::*;
use hl_metal::HlMetal;
use zkp_core::field::{Fp, P};
use zkp_core::ntt::NttTables;

/// The prover's NTT tables size (block_compact profiles: `ntt_log_at` = 21).
const MAX_LOG: u32 = 21;

struct SplitMix(u64);
impl SplitMix {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }
    /// a canonical field element (rejection keeps it uniform)
    fn fp(&mut self) -> u64 {
        loop {
            let v = self.next();
            if v < P {
                return v;
            }
        }
    }
}

fn random_fp(seed: u64, len: usize) -> Vec<u64> {
    let mut r = SplitMix(seed);
    (0..len).map(|_| r.fp()).collect()
}

/// The CubeCL device: `SPIKE_BACKEND=wgpu` selects wgpu's Metal backend with
/// CubeCL's MSL compiler (feature `wgpu-msl`); otherwise the native Metal
/// runtime (feature `native`).
fn client() -> (Client, &'static str) {
    let want_wgpu = std::env::var("SPIKE_BACKEND").map(|v| v == "wgpu").unwrap_or(false);
    if want_wgpu {
        #[cfg(feature = "wgpu-msl")]
        {
            let d = cubecl::Device::metal_msl(cubecl::device::WgpuDeviceKind::DefaultDevice).expect("wgpu Metal device");
            return (d.client(), "cubecl-wgpu (wgpu on Metal, CubeCL's MSL compiler)");
        }
        #[cfg(not(feature = "wgpu-msl"))]
        panic!("built without the wgpu-msl feature");
    }
    #[cfg(feature = "native")]
    {
        let d = cubecl::Device::metal(cubecl::device::MetalDevice::DefaultDevice).expect("Metal device");
        (d.client(), "cubecl-metal (native Metal runtime, CubeCL's MSL compiler)")
    }
    #[cfg(not(feature = "native"))]
    panic!("built without the native feature");
}

fn digest(v: &[u64]) -> String {
    blake3::hash(as_bytes(v)).to_hex()[..16].to_string()
}

fn first_diff(a: &[u64], b: &[u64]) -> Option<usize> {
    if a.len() != b.len() {
        return Some(usize::MAX);
    }
    a.iter().zip(b).position(|(x, y)| x != y)
}

fn probe() -> bool {
    let (client, label) = client();
    println!("backend: {label}");
    let mut r = SplitMix(0xD97_0001);
    let mut a: Vec<u64> = vec![0, 1, P - 1, P, u64::MAX, 0xFFFF_FFFF, 1 << 32, 1 << 63];
    let mut b: Vec<u64> = vec![P - 1, P - 1, P - 1, 1, u64::MAX, 0xFFFF_FFFF, 1 << 32, 2];
    for _ in 0..(1 << 16) {
        a.push(r.next());
        b.push(r.next());
    }
    // the field ops are defined on canonical inputs; the raw ops on any word
    let n = a.len();
    let ha = client.create_from_slice(as_bytes(&a));
    let hb = client.create_from_slice(as_bytes(&b));
    let ho = client.empty(n * 8 * 8);
    unsafe {
        cube_field::k_probe::launch_unchecked(
            &client,
            CubeCount::Static((n as u32).div_ceil(256), 1, 1),
            CubeDim::new_1d(256),
            BufferArg::from_raw_parts(ha, n),
            BufferArg::from_raw_parts(hb, n),
            BufferArg::from_raw_parts(ho.clone(), n * 8),
        );
    }
    let out = to_u64s(&client.read_one_unchecked(ho));
    let names = [
        "a+b (wrapping)", "a-b (wrapping)", "a*b low 64", "mul_hi(a,b) (u64)", "gl_add", "gl_sub",
        "gl_mul (32-bit limbs)", "gl_mul (mul_hi)",
    ];
    let mut bad = [0usize; 8];
    let mut field_n = 0usize;
    for i in 0..n {
        let (x, y) = (a[i], b[i]);
        let full = (x as u128) * (y as u128);
        let want_raw = [x.wrapping_add(y), x.wrapping_sub(y), full as u64, (full >> 64) as u64];
        for j in 0..4 {
            if out[8 * i + j] != want_raw[j] {
                bad[j] += 1;
            }
        }
        if x < P && y < P {
            field_n += 1;
            let (fx, fy) = (Fp(x), Fp(y));
            let want = [fx.add(fy).0, fx.sub(fy).0, fx.mul(fy).0, fx.mul(fy).0];
            for j in 0..4 {
                if out[8 * i + 4 + j] != want[j] {
                    bad[4 + j] += 1;
                }
            }
        }
    }
    let mut ok = true;
    for j in 0..8 {
        let total = if j < 4 { n } else { field_n };
        println!("  {:<24} {:>6} / {:>6} equal to the CPU", names[j], total - bad[j], total);
        ok &= bad[j] == 0;
    }
    println!("probe: {}", if ok { "PASS" } else { "FAIL" });
    ok
}

fn identity() -> bool {
    let (client, label) = client();
    println!("backend: {label}");
    let ntt = NttTables::new(MAX_LOG);
    let cube = CubeNtt::new(client.clone(), &ntt, false);
    let cube_mh = CubeNtt::new(client, &ntt, true);
    let hl = HlMetal::new(&ntt).expect("hashline metal kernels");
    let mut ok = true;
    println!("-- forward NTT, 1 row, tables 2^{MAX_LOG} (seed = 0xD97 + log_n)");
    for log_n in [12u32, 16, 20, 21] {
        let n = 1usize << log_n;
        let data = random_fp(0xD97 + log_n as u64, n);
        let mut cpu: Vec<Fp> = data.iter().map(|&v| Fp(v)).collect();
        ntt.forward(&mut cpu);
        let cpu: Vec<u64> = cpu.iter().map(|x| x.0).collect();
        let cc = cube.forward_host(&data, 1, log_n);
        let cm = cube_mh.forward_host(&data, 1, log_n);
        let src = hl.buffer(&data);
        let dst = hl.empty(n);
        hl.forward(&src, &dst, 1, log_n);
        let hm = HlMetal::read(&dst, n);
        let r = [first_diff(&cc, &cpu), first_diff(&cm, &cpu), first_diff(&hm, &cpu)];
        let pass = r.iter().all(|d| d.is_none());
        ok &= pass;
        println!(
            "  2^{log_n:<2}  cpu {}  cubecl(limbs) {}  cubecl(mul_hi) {}  hashline-kernels {}  -> {}",
            digest(&cpu),
            digest(&cc),
            digest(&cm),
            digest(&hm),
            if pass { "EQUAL".to_string() } else { format!("DIFFER at {r:?}") }
        );
    }
    println!("-- the commitment's row encoding through hashline's public API (gpu::metal_commit + columns),");
    println!("   plain form, inv_rate 2, 2 rows: rows of 2^(k-1) -> inverse NTT x 1/n -> zero-padded forward NTT of 2^k");
    for log_nn in [12u32, 16, 20, 21] {
        let log_n = log_nn - 1;
        let (n, nn, rows) = (1usize << log_n, 1usize << log_nn, 2usize);
        let data = random_fp(0xD97_C000 + log_nn as u64, rows * n);
        // CPU: zkp-core inverse + rs_encode, row by row
        let mut cpu = vec![0u64; rows * nn];
        for r in 0..rows {
            let mut c: Vec<Fp> = data[r * n..(r + 1) * n].iter().map(|&v| Fp(v)).collect();
            ntt.inverse(&mut c);
            let mut out = vec![Fp::ZERO; nn];
            ntt.rs_encode(&c, &mut out);
            for (j, v) in out.iter().enumerate() {
                cpu[r * nn + j] = v.0;
            }
        }
        // hashline's Metal path through its public API
        let params = hashline::pcs::PcsParams { log_cols: log_n, inv_rate: 2, num_col_checks: 1 };
        let fdata: Vec<Fp> = data.iter().map(|&v| Fp(v)).collect();
        let (mc, _leaves) = hashline::gpu::metal_commit(&params, &fdata, &ntt).expect("metal_commit");
        let idx: Vec<usize> = (0..nn).collect();
        let cols = mc.columns(&idx).expect("columns");
        let mut hm = vec![0u64; rows * nn];
        for (j, col) in cols.iter().enumerate() {
            for r in 0..rows {
                hm[r * nn + j] = col[r].0;
            }
        }
        let cc = cube.commit_encode_host(&data, rows as u32, log_n, log_nn);
        let r = [first_diff(&cc, &cpu), first_diff(&hm, &cpu)];
        let pass = r.iter().all(|d| d.is_none());
        ok &= pass;
        println!(
            "  2^{log_nn:<2}  cpu {}  cubecl {}  hashline metal_commit {}  -> {}",
            digest(&cpu),
            digest(&cc),
            digest(&hm),
            if pass { "EQUAL".to_string() } else { format!("DIFFER at {r:?}") }
        );
    }
    println!("identity: {}", if ok { "PASS" } else { "FAIL" });
    ok
}

fn stats(v: &mut [f64]) -> (f64, f64, f64) {
    v.sort_by(|a, b| a.partial_cmp(b).unwrap());
    let med = if v.len() % 2 == 1 { v[v.len() / 2] } else { 0.5 * (v[v.len() / 2 - 1] + v[v.len() / 2]) };
    (v[0], med, v[(v.len() * 9) / 10])
}

fn bench(runs: usize, rows: u32) {
    let (client, label) = client();
    println!("backend: {label}");
    let ntt = NttTables::new(MAX_LOG);
    let hl = HlMetal::new(&ntt).expect("hashline metal kernels");
    for mulhi in [false, true] {
        let cube = CubeNtt::new(client.clone(), &ntt, mulhi);
        println!(
            "-- CubeCL field multiply: {}",
            if mulhi { "u64 mul_hi + wrapping mul" } else { "four 32x32 limb products (hashline's mul_64x64)" }
        );
        for log_n in [20u32, 21] {
            let n = (rows as usize) << log_n;
            let data = random_fp(0xD97_B000 + log_n as u64, n);
            let hsrc = hl.buffer(&data);
            let hdst = hl.empty(n);
            let csrc = client.create_from_slice(as_bytes(&data));
            let cdst = client.empty(n * 8);
            // warm-up: pipelines compiled, buffers resident
            for _ in 0..5 {
                hl.forward(&hsrc, &hdst, rows as u64, log_n);
                cube.enqueue(&csrc, n, &cdst, rows, log_n, log_n, MODE_COPY, false, None);
                cubecl::future::block_on(client.sync()).unwrap();
            }
            // the two outputs agree on the timed input too
            assert_eq!(HlMetal::read(&hdst, n), to_u64s(&client.read_one_unchecked(cdst.clone())), "bench outputs differ");
            let (mut hg, mut hw, mut cg, mut cw) = (vec![], vec![], vec![], vec![]);
            for _ in 0..runs {
                // alternate the two so drift hits both
                let t = hl.forward(&hsrc, &hdst, rows as u64, log_n);
                hg.push(t.gpu_s);
                hw.push(t.wall_s);
                // CubeCL wall: enqueue + sync, data resident
                let t0 = std::time::Instant::now();
                cube.enqueue(&csrc, n, &cdst, rows, log_n, log_n, MODE_COPY, false, None);
                cubecl::future::block_on(client.sync()).unwrap();
                cw.push(t0.elapsed().as_secs_f64());
                // CubeCL device time: the runtime's profile window (TimingMethod::Device)
                let c2 = &cube;
                let (s, d) = (&csrc, &cdst);
                match client.profile(move || c2.enqueue(s, n, d, rows, log_n, log_n, MODE_COPY, false, None), "ntt") {
                    Ok((_, p)) => {
                        if let Some(ticks) = cubecl::future::block_on(p.resolve()) {
                            cg.push(ticks.duration().as_secs_f64());
                        }
                    }
                    Err(e) => eprintln!("profile error: {e}"),
                }
            }
            let (hg0, hgm, hg9) = stats(&mut hg);
            let (hw0, hwm, hw9) = stats(&mut hw);
            let (cw0, cwm, cw9) = stats(&mut cw);
            println!("  2^{log_n} x {rows} row(s)  runs {runs} (min / median / p90, ms)");
            println!(
                "    hashline Metal  GPU  {:8.3} {:8.3} {:8.3}   wall {:8.3} {:8.3} {:8.3}",
                hg0 * 1e3, hgm * 1e3, hg9 * 1e3, hw0 * 1e3, hwm * 1e3, hw9 * 1e3
            );
            if !cg.is_empty() {
                let k = cg.len();
                let (cg0, cgm, cg9) = stats(&mut cg);
                println!(
                    "    CubeCL          GPU  {:8.3} {:8.3} {:8.3}   wall {:8.3} {:8.3} {:8.3}  ({k} GPU samples)",
                    cg0 * 1e3, cgm * 1e3, cg9 * 1e3, cw0 * 1e3, cwm * 1e3, cw9 * 1e3
                );
                println!("    ratio CubeCL / hashline (median): GPU x{:.3}, wall x{:.3}", cgm / hgm, cwm / hwm);
            } else {
                println!("    CubeCL          GPU  (not measured)   wall {:8.3} {:8.3} {:8.3}", cw0 * 1e3, cwm * 1e3, cw9 * 1e3);
                println!("    ratio CubeCL / hashline (median): wall x{:.3}", cwm / hwm);
            }
        }
    }
}

fn leaves_words(d: &[[u8; 32]]) -> Vec<u32> {
    d.iter().flat_map(|x| x.chunks_exact(4).map(|c| u32::from_le_bytes(c.try_into().unwrap()))).collect()
}

/// BLAKE3 column leaves of a rows x 2^16 matrix: CubeCL against zkp-core's
/// `pcs::hash_columns` (the `blake3` crate) and hashline's Metal leaf kernels;
/// then the timing of the two GPU versions.
fn leaves(runs: usize) -> bool {
    let (client, label) = client();
    println!("backend: {label}");
    let ntt = NttTables::new(MAX_LOG);
    let hl = HlMetal::new(&ntt).expect("hashline metal kernels");
    let nn: u32 = 1 << 16;
    let mut ok = true;
    for rows in [64u32, 512] {
        let words = (rows * nn) as usize;
        let chunks = (rows * 8).div_ceil(1024);
        let data = random_fp(0xD97_B3 + rows as u64, words);
        let fdata: Vec<Fp> = data.iter().map(|&v| Fp(v)).collect();
        let cpu = leaves_words(&zkp_core::pcs::hash_columns(&fdata, rows as usize, nn as usize));
        // spot check the CPU reference against the blake3 crate directly
        for j in [0usize, 1, (nn - 1) as usize] {
            let mut bytes = Vec::new();
            for r in 0..rows as usize {
                bytes.extend_from_slice(&data[r * nn as usize + j].to_le_bytes());
            }
            let h = blake3::hash(&bytes);
            assert_eq!(leaves_words(&[*h.as_bytes()]), cpu[j * 8..j * 8 + 8].to_vec());
        }
        let cenc = client.create_from_slice(as_bytes(&data));
        let ccvs = client.empty((chunks.max(2) * nn * 8) as usize * 4);
        let cleaves = client.empty((nn * 8) as usize * 4);
        cube_blake3::enqueue_leaves(&client, &cenc, &ccvs, &cleaves, rows, nn);
        let cc: Vec<u32> = client.read_one_unchecked(cleaves.clone()).chunks_exact(4).map(|c| u32::from_le_bytes(c.try_into().unwrap())).collect();
        let henc = hl.buffer(&data);
        let hcvs = hl.empty((chunks.max(2) * nn * 4) as usize);
        let hleaves = hl.empty((nn * 4) as usize);
        hl.leaves(&henc, &hcvs, &hleaves, rows as u64, nn as u64);
        let hm = HlMetal::read_u32(&hleaves, (nn * 8) as usize);
        let pass = cc == cpu && hm == cpu;
        ok &= pass;
        println!(
            "  {rows} rows x 2^16 columns ({chunks} chunk(s) a column): cubecl {}  hashline-kernels {}  -> {}",
            if cc == cpu { "EQUAL" } else { "DIFFER" },
            if hm == cpu { "EQUAL" } else { "DIFFER" },
            if pass { "PASS" } else { "FAIL" }
        );
        if !pass || runs == 0 {
            continue;
        }
        for _ in 0..5 {
            hl.leaves(&henc, &hcvs, &hleaves, rows as u64, nn as u64);
            cube_blake3::enqueue_leaves(&client, &cenc, &ccvs, &cleaves, rows, nn);
            cubecl::future::block_on(client.sync()).unwrap();
        }
        let (mut hg, mut hw, mut cg, mut cw) = (vec![], vec![], vec![], vec![]);
        for _ in 0..runs {
            let t = hl.leaves(&henc, &hcvs, &hleaves, rows as u64, nn as u64);
            hg.push(t.gpu_s);
            hw.push(t.wall_s);
            let t0 = std::time::Instant::now();
            cube_blake3::enqueue_leaves(&client, &cenc, &ccvs, &cleaves, rows, nn);
            cubecl::future::block_on(client.sync()).unwrap();
            cw.push(t0.elapsed().as_secs_f64());
            let c2 = &client;
            let (a, b, d) = (&cenc, &ccvs, &cleaves);
            if let Ok((_, p)) = client.profile(move || cube_blake3::enqueue_leaves(c2, a, b, d, rows, nn), "b3") {
                if let Some(ticks) = cubecl::future::block_on(p.resolve()) {
                    cg.push(ticks.duration().as_secs_f64());
                }
            }
        }
        let (_, hgm, _) = stats(&mut hg);
        let (_, hwm, _) = stats(&mut hw);
        let (_, cwm, _) = stats(&mut cw);
        let cgm = if cg.is_empty() { f64::NAN } else { stats(&mut cg).1 };
        println!(
            "    runs {runs}, median ms: hashline GPU {:.3} wall {:.3} | CubeCL GPU {:.3} wall {:.3} | ratio GPU x{:.3} wall x{:.3}",
            hgm * 1e3, hwm * 1e3, cgm * 1e3, cwm * 1e3, cgm / hgm, cwm / hwm
        );
    }
    println!("blake3 leaves: {}", if ok { "PASS" } else { "FAIL" });
    ok
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let cmd = args.get(1).map(String::as_str).unwrap_or("all");
    let ok = match cmd {
        "probe" => probe(),
        "identity" => identity(),
        "blake3" => leaves(args.get(2).and_then(|s| s.parse().ok()).unwrap_or(30)),
        "bench" => {
            let runs = args.get(2).and_then(|s| s.parse().ok()).unwrap_or(30);
            let rows = args.get(3).and_then(|s| s.parse().ok()).unwrap_or(1);
            bench(runs, rows);
            true
        }
        _ => {
            let a = probe();
            let b = identity();
            a && b
        }
    };
    std::process::exit(if ok { 0 } else { 1 });
}
