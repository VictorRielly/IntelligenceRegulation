//! D97 driver (part 1 and its hardening). TEST-ONLY: every random coin here is
//! seeded (SplitMix64, `ZkRng::new`), which is right for byte-identity fixtures
//! and wrong for a prover; nothing in this crate may ship.
//!
//!   probe             64-bit integers through CubeCL on Metal
//!   identity          plain NTT and plain commitment encoding: CPU, CubeCL (32- and
//!                     64-bit addressing), hashline's Metal kernels / `metal_commit`
//!   zk                the hiding encoding (`MODE_ZK`), its column leaves unkeyed and
//!                     keyed, the salted Merkle root: CPU `commit_zk_owned_with_tag`,
//!                     CubeCL, hashline's `metal_commit_zk`
//!   blake3 [runs]     column leaves unkeyed and keyed (multi-chunk, and zero rows)
//!                     against the CPU and hashline's kernels; timed when runs > 0
//!   addr              the kernels' offset functions at offsets beyond 2^32, and the
//!                     host's checked sizes
//!   large             a real matrix of more than 2^32 words (about 70 GB of device
//!                     memory): NTT and leaves, sparse rows and columns against the CPU
//!   bench [runs] [rows]   CubeCL vs hashline's Metal NTT
//!   bench-addr [runs]     32- vs 64-bit addressing, GPU time
//!   all [--large]     probe, identity, zk, blake3 (no timing), addr (and large);
//!                     exits non-zero on any mismatch

mod cube_addr;
mod cube_blake3;
mod cube_field;
mod cube_ntt;
mod hl_metal;

use cube_ntt::{as_bytes, mul_checked, pick_address, to_u32s, to_u64s, u32_bytes, CubeNtt, ZkInputs, MODE_COPY};
use cubecl::prelude::*;
use cubecl::server::Handle;
use hl_metal::HlMetal;
use zkp_core::field::{Fp, P};
use zkp_core::hashtag::HashTag;
use zkp_core::ntt::NttTables;
use zkp_core::pcs::{PcsParams, ZkOpts};
use zkp_core::rng::ZkRng;

/// The prover's NTT tables size (block_compact profiles: `ntt_log_at` = 21).
const MAX_LOG: u32 = 21;

/// The profile whose D19 keys the keyed checks use (`HashTag::for_profile`):
/// a test profile string; the keys come from the prover's own derivation.
const TEST_PROFILE: &str = "cubecl-spike/d97-hardening/keyed-test/1";

/// The ZK checks' pad count: the prover's q (= its opened columns) at the
/// classifier shape (A8: q = 280).
const ZK_Q: u32 = 280;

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
fn digest32(v: &[u32]) -> String {
    blake3::hash(u32_bytes(v)).to_hex()[..16].to_string()
}

fn first_diff<T: PartialEq>(a: &[T], b: &[T]) -> Option<usize> {
    if a.len() != b.len() {
        return Some(usize::MAX);
    }
    a.iter().zip(b).position(|(x, y)| x != y)
}

fn verdict(pass: bool) -> &'static str {
    if pass {
        "EQUAL"
    } else {
        "DIFFER"
    }
}

fn leaves_words(d: &[[u8; 32]]) -> Vec<u32> {
    d.iter().flat_map(|x| x.chunks_exact(4).map(|c| u32::from_le_bytes(c.try_into().unwrap()))).collect()
}

fn fp_vec(v: &[u64]) -> Vec<Fp> {
    v.iter().map(|&x| Fp(x)).collect()
}
fn u64_vec(v: &[Fp]) -> Vec<u64> {
    v.iter().map(|x| x.0).collect()
}

/// GPU time of whatever `f` enqueues: the runtime's profile window
/// (`TimingMethod::Device` on cubecl-metal).
fn gpu_time<R>(client: &Client, f: impl FnOnce() -> R) -> Option<f64> {
    let w = client.profile_start().ok()?;
    let _ = f();
    let d = client.profile_end(w).ok()?;
    cubecl::future::block_on(d.resolve()).map(|t| t.duration().as_secs_f64())
}

fn stats(v: &mut [f64]) -> (f64, f64, f64) {
    v.sort_by(|a, b| a.partial_cmp(b).unwrap());
    let med = if v.len() % 2 == 1 { v[v.len() / 2] } else { 0.5 * (v[v.len() / 2 - 1] + v[v.len() / 2]) };
    (v[0], med, v[(v.len() * 9) / 10])
}

// ------------------------------------------------------------------ probe

fn probe() -> bool {
    let (client, label) = client();
    println!("== probe  backend: {label}");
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
            AddressType::from_len(n * 8),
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

// ------------------------------------------------------------------ identity (plain)

fn identity() -> Result<bool, String> {
    let (client, label) = client();
    println!("== identity  backend: {label}");
    let ntt = NttTables::new(MAX_LOG);
    let cube = CubeNtt::new(client.clone(), &ntt, false);
    let cube_mh = CubeNtt::new(client.clone(), &ntt, true);
    let cube64 = CubeNtt::new(client, &ntt, false).with_addr(Some(AddressType::U64));
    let hl = HlMetal::new(&ntt)?;
    let mut ok = true;
    println!("-- forward NTT, 1 row, tables 2^{MAX_LOG} (seed = 0xD97 + log_n)");
    for log_n in [12u32, 16, 20, 21] {
        let n = 1usize << log_n;
        let data = random_fp(0xD97 + log_n as u64, n);
        let mut cpu = fp_vec(&data);
        ntt.forward(&mut cpu);
        let cpu = u64_vec(&cpu);
        let cc = cube.forward_host(&data, 1, log_n)?;
        let cm = cube_mh.forward_host(&data, 1, log_n)?;
        let c64 = cube64.forward_host(&data, 1, log_n)?;
        let src = hl.buffer(&data);
        let dst = hl.empty(n);
        hl.forward(&src, &dst, 1, log_n);
        let hm = HlMetal::read(&dst, n);
        let r = [first_diff(&cc, &cpu), first_diff(&cm, &cpu), first_diff(&c64, &cpu), first_diff(&hm, &cpu)];
        let pass = r.iter().all(|d| d.is_none());
        ok &= pass;
        println!(
            "  2^{log_n:<2}  cpu {}  cubecl(limbs) {}  cubecl(mul_hi) {}  cubecl(64-bit addr) {}  hashline-kernels {}  -> {}",
            digest(&cpu),
            digest(&cc),
            digest(&cm),
            digest(&c64),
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
        let mut cpu = vec![0u64; rows * nn];
        for r in 0..rows {
            let mut c = fp_vec(&data[r * n..(r + 1) * n]);
            ntt.inverse(&mut c);
            let mut out = vec![Fp::ZERO; nn];
            ntt.rs_encode(&c, &mut out);
            for (j, v) in out.iter().enumerate() {
                cpu[r * nn + j] = v.0;
            }
        }
        let params = PcsParams { log_cols: log_n, inv_rate: 2, num_col_checks: 1 };
        let (mc, _leaves) = hashline::gpu::metal_commit(&params, &fp_vec(&data), &ntt)?;
        let hm = columns_row_major(&mc, rows, nn)?;
        let cc = cube.commit_encode_host(&data, rows as u32, log_n, log_nn)?;
        let c64 = cube64.commit_encode_host(&data, rows as u32, log_n, log_nn)?;
        let r = [first_diff(&cc, &cpu), first_diff(&c64, &cpu), first_diff(&hm, &cpu)];
        let pass = r.iter().all(|d| d.is_none());
        ok &= pass;
        println!(
            "  2^{log_nn:<2}  cpu {}  cubecl {}  cubecl(64-bit addr) {}  hashline metal_commit {}  -> {}",
            digest(&cpu),
            digest(&cc),
            digest(&c64),
            digest(&hm),
            if pass { "EQUAL".to_string() } else { format!("DIFFER at {r:?}") }
        );
    }
    println!("identity: {}", if ok { "PASS" } else { "FAIL" });
    Ok(ok)
}

/// hashline's encoding read back through its public `columns`, row-major.
fn columns_row_major(mc: &hashline::gpu::MetalCommit, rows: usize, nn: usize) -> Result<Vec<u64>, String> {
    let idx: Vec<usize> = (0..nn).collect();
    let cols = mc.columns(&idx)?;
    let mut hm = vec![0u64; rows * nn];
    for (j, col) in cols.iter().enumerate() {
        for r in 0..rows {
            hm[r * nn + j] = col[r].0;
        }
    }
    Ok(hm)
}

// ------------------------------------------------------------------ zk (MODE_ZK, keyed, salted)

/// The device leaves (unkeyed or under `key`) of the rows x nn matrix `e`.
#[allow(clippy::too_many_arguments)]
fn cube_leaves(
    client: &Client, e: &Handle, e_len: usize, rows: u32, nn: u32, key: Option<&[u8; 32]>, addr: Option<AddressType>,
) -> Result<(Handle, Vec<u32>), String> {
    let chunks = (rows as usize).div_ceil(128).max(1);
    let cvs = if chunks > 1 { Some(client.empty(mul_checked(mul_checked(chunks, nn as usize, "cvs")?, 32, "cvs bytes")?)) } else { None };
    let leaves = client.empty(mul_checked(nn as usize, 32, "leaves bytes")?);
    let kh = key.map(|k| cube_blake3::key_handle(client, k));
    cube_blake3::enqueue_leaves(client, e, e_len, cvs.as_ref(), &leaves, kh.as_ref(), rows, nn, addr)?;
    let words = to_u32s(&client.read_one_unchecked(leaves.clone()));
    Ok((leaves, words))
}

/// One ZK commitment shape, under the legacy tag and the keyed test profile:
/// the encoding, the column leaves and the salted root, CubeCL against the CPU
/// commitment (`commit_zk_owned_with_tag` on zkp-core's `Cpu` backend, the
/// prover's own function) and hashline's `metal_commit_zk`.
fn zk_case(client: &Client, ntt: &NttTables, cube: &CubeNtt, cube64: &CubeNtt, log_nn: u32, rate_log: u32, rows: usize, q: u32) -> Result<bool, String> {
    let log_n = log_nn - rate_log;
    let (n, nn) = (1usize << log_n, 1usize << log_nn);
    let params = PcsParams { log_cols: log_n, inv_rate: 1 << rate_log, num_col_checks: q as usize };
    let zk = ZkOpts { q_pad: q as usize, coset: Fp::new(7) };
    let seed = 0xD97_2C00 + log_nn as u64 * 1000 + rows as u64;
    let data = random_fp(seed, rows * n);
    let fdata = fp_vec(&data);
    let domain: &[u8] = b"cubecl-spike/zk-identity (seeded test coins)";
    // the coins the prover draws (pads first, then the salts), seeded here
    let mut rng = ZkRng::new(seed, domain);
    let pads = rng.fp_vec(rows * q as usize);
    let salts: Vec<[u8; 32]> = (0..nn).map(|_| rng.bytes32()).collect();
    let pows = zkp_core::pcs::coset_powers(zk.coset, nn);
    // device inputs (shared by both tags)
    let d_src = client.create_from_slice(as_bytes(&data));
    let pads_u = u64_vec(&pads);
    let pows_u = u64_vec(&pows);
    let d_pads = client.create_from_slice(as_bytes(&pads_u));
    let d_pows = client.create_from_slice(as_bytes(&pows_u));
    let salt_bytes: Vec<u8> = salts.iter().flatten().copied().collect();
    let d_salts = client.create_from_slice(&salt_bytes);
    let zin = ZkInputs { pads: &d_pads, pads_len: pads_u.len(), pows: &d_pows, pows_len: pows_u.len(), q };
    let (e, e_len) = cube.commit_encode(&d_src, rows as u32, log_n, log_nn, Some(&zin))?;
    let cc_enc = to_u64s(&client.read_one_unchecked(e.clone()));
    let (e64, e64_len) = cube64.commit_encode(&d_src, rows as u32, log_n, log_nn, Some(&zin))?;
    let c64_enc = to_u64s(&client.read_one_unchecked(e64.clone()));
    let mut ok = true;
    let mut hl_enc: Option<Vec<u64>> = None;
    for tag in [HashTag::legacy(), HashTag::for_profile(TEST_PROFILE)] {
        let mut rng = ZkRng::new(seed, domain);
        let cpu = zkp_core::pcs::commit_zk_owned_with_tag(&zkp_core::pcs::Cpu, &params, fdata.clone(), ntt, &zk, &mut rng, &tag);
        if cpu.pads != pads || cpu.salts != salts {
            return Err("zk: the CPU commitment drew different coins".into());
        }
        let cpu_enc = match &cpu.cm.store {
            zkp_core::pcs::Store::Host { encoded } => u64_vec(encoded),
            _ => return Err("zk: CPU commitment not host-resident".into()),
        };
        let cpu_root = cpu.cm.commitment().root;
        let ck = tag.column_key();
        let cpu_leaves = leaves_words(&zkp_core::pcs::hash_columns_keyed(&fdata_enc(&cpu_enc), rows, nn, ck));
        let (mc, hl_leaves) = hashline::gpu::metal_commit_zk(&params, &fdata, &pads, &pows, ntt, ck)?;
        if hl_enc.is_none() {
            hl_enc = Some(columns_row_major(&mc, rows, nn)?);
        }
        drop(mc);
        let hl_leaves = leaves_words(&hl_leaves);
        let (cl_h, cc_leaves) = cube_leaves(client, &e, e_len, rows as u32, nn as u32, ck, None)?;
        let (_, c64_leaves) = cube_leaves(client, &e64, e64_len, rows as u32, nn as u32, ck, Some(AddressType::U64))?;
        let lk = tag.leaf_key().map(|k| cube_blake3::key_handle(client, k));
        let nk = tag.node_key().map(|k| cube_blake3::key_handle(client, k));
        let cc_root = cube_blake3::salted_root(client, &cl_h, &d_salts, nn as u32, lk.as_ref(), nk.as_ref())?;
        let hm = hl_enc.as_ref().unwrap();
        let enc_ok = [first_diff(&cc_enc, &cpu_enc), first_diff(&c64_enc, &cpu_enc), first_diff(hm, &cpu_enc)];
        let leaf_ok = [first_diff(&cc_leaves, &cpu_leaves), first_diff(&c64_leaves, &cpu_leaves), first_diff(&hl_leaves, &cpu_leaves)];
        let root_ok = cc_root == cpu_root;
        let pass = enc_ok.iter().chain(leaf_ok.iter()).all(|d| d.is_none()) && root_ok;
        ok &= pass;
        println!(
            "  2^{log_nn:<2} rows {rows:<3} n 2^{log_n} q {q:<3} {:<6}  enc: cpu {} cubecl {} (64-bit {}) hashline {} | leaves: cpu {} cubecl {} (64-bit {}) hashline {} | salted root: cpu {} cubecl {} -> {}",
            if tag.is_legacy() { "legacy" } else { "keyed" },
            digest(&cpu_enc),
            verdict(enc_ok[0].is_none()),
            verdict(enc_ok[1].is_none()),
            verdict(enc_ok[2].is_none()),
            digest32(&cpu_leaves),
            verdict(leaf_ok[0].is_none()),
            verdict(leaf_ok[1].is_none()),
            verdict(leaf_ok[2].is_none()),
            hex16(&cpu_root),
            verdict(root_ok),
            if pass { "PASS".to_string() } else { format!("FAIL enc {enc_ok:?} leaves {leaf_ok:?}") }
        );
    }
    Ok(ok)
}

fn fdata_enc(v: &[u64]) -> Vec<Fp> {
    fp_vec(v)
}

fn hex16(d: &[u8; 32]) -> String {
    d.iter().take(8).map(|b| format!("{b:02x}")).collect()
}

fn zk_identity() -> Result<bool, String> {
    let (client, label) = client();
    println!("== zk  backend: {label}");
    println!("   MODE_ZK hiding encoding (pads + coset 7), column leaves unkeyed (legacy) and keyed (D19 column key of");
    println!("   profile {TEST_PROFILE:?}), salted leaves (leaf key) and Merkle root (node key); seeded test coins");
    let ntt = NttTables::new(MAX_LOG);
    let cube = CubeNtt::new(client.clone(), &ntt, false);
    let cube64 = CubeNtt::new(client.clone(), &ntt, false).with_addr(Some(AddressType::U64));
    let mut ok = true;
    for log_nn in [12u32, 13, 14, 15, 16, 17, 18, 19, 20, 21] {
        ok &= zk_case(&client, &ntt, &cube, &cube64, log_nn, 1, 3, ZK_Q)?;
    }
    // more than one 1024-byte chunk a column (the keyed merge), and q > n (the pad-difference branch)
    ok &= zk_case(&client, &ntt, &cube, &cube64, 12, 1, 300, ZK_Q)?;
    ok &= zk_case(&client, &ntt, &cube, &cube64, 12, 3, 3, 600)?;
    println!("zk: {}", if ok { "PASS" } else { "FAIL" });
    Ok(ok)
}

// ------------------------------------------------------------------ blake3 leaves

/// BLAKE3 column leaves of a rows x 2^16 matrix, unkeyed and keyed: CubeCL against
/// zkp-core's `hash_columns_keyed` (the `blake3` crate) and hashline's Metal
/// leaf kernels; zero rows against the CPU; then (runs > 0) the timing.
fn leaves(runs: usize) -> Result<bool, String> {
    let (client, label) = client();
    println!("== blake3  backend: {label}");
    let ntt = NttTables::new(MAX_LOG);
    let hl = HlMetal::new(&ntt)?;
    let nn: u32 = 1 << 16;
    let key = *HashTag::for_profile(TEST_PROFILE).column_key().expect("keyed profile");
    let mut ok = true;
    for rows in [64u32, 512] {
        let words = rows as usize * nn as usize;
        let chunks = (rows as usize).div_ceil(128);
        let data = random_fp(0xD97_B3 + rows as u64, words);
        let fdata = fp_vec(&data);
        let cenc = client.create_from_slice(as_bytes(&data));
        let henc = hl.buffer(&data);
        let hcvs = hl.empty(chunks.max(2) * nn as usize * 4);
        let hleaves = hl.empty(nn as usize * 4);
        for k in [None, Some(&key)] {
            let cpu = leaves_words(&zkp_core::pcs::hash_columns_keyed(&fdata, rows as usize, nn as usize, k));
            if k.is_none() {
                // the CPU reference itself against the blake3 crate, unkeyed and keyed
                for j in [0usize, 1, (nn - 1) as usize] {
                    let bytes: Vec<u8> = (0..rows as usize).flat_map(|r| data[r * nn as usize + j].to_le_bytes()).collect();
                    assert_eq!(leaves_words(&[*blake3::hash(&bytes).as_bytes()]), cpu[j * 8..j * 8 + 8].to_vec());
                    let kc = leaves_words(&zkp_core::pcs::hash_columns_keyed(&fdata, rows as usize, nn as usize, Some(&key)));
                    assert_eq!(leaves_words(&[*blake3::keyed_hash(&key, &bytes).as_bytes()]), kc[j * 8..j * 8 + 8].to_vec());
                }
            }
            let (_, cc) = cube_leaves(&client, &cenc, words, rows, nn, k, None)?;
            let (_, c64) = cube_leaves(&client, &cenc, words, rows, nn, k, Some(AddressType::U64))?;
            hl.leaves(&henc, &hcvs, &hleaves, rows as u64, nn as u64, k);
            let hm = HlMetal::read_u32(&hleaves, nn as usize * 8);
            let pass = cc == cpu && c64 == cpu && hm == cpu;
            ok &= pass;
            println!(
                "  {rows} rows x 2^16 columns ({chunks} chunk(s) a column) {:<6}: cpu {}  cubecl {}  cubecl(64-bit addr) {}  hashline-kernels {}  -> {}",
                if k.is_some() { "keyed" } else { "plain" },
                digest32(&cpu),
                verdict(cc == cpu),
                verdict(c64 == cpu),
                verdict(hm == cpu),
                if pass { "PASS" } else { "FAIL" }
            );
        }
        if runs == 0 {
            continue;
        }
        let ccvs = client.empty(chunks.max(1) * nn as usize * 32);
        let cleaves = client.empty(nn as usize * 32);
        let ckey = cube_blake3::key_handle(&client, &key);
        for k in [None, Some(&key)] {
            let kh = k.map(|_| &ckey);
            let cv = if chunks > 1 { Some(&ccvs) } else { None };
            for _ in 0..5 {
                hl.leaves(&henc, &hcvs, &hleaves, rows as u64, nn as u64, k);
                cube_blake3::enqueue_leaves(&client, &cenc, words, cv, &cleaves, kh, rows, nn, None)?;
                cubecl::future::block_on(client.sync()).unwrap();
            }
            let (mut hg, mut cg) = (vec![], vec![]);
            for _ in 0..runs {
                hg.push(hl.leaves(&henc, &hcvs, &hleaves, rows as u64, nn as u64, k).gpu_s);
                if let Some(t) = gpu_time(&client, || cube_blake3::enqueue_leaves(&client, &cenc, words, cv, &cleaves, kh, rows, nn, None)) {
                    cg.push(t);
                }
            }
            let (_, hgm, _) = stats(&mut hg);
            let cgm = if cg.is_empty() { f64::NAN } else { stats(&mut cg).1 };
            println!(
                "    {} runs {runs}, median GPU ms: hashline {:.3} | CubeCL {:.3} | ratio x{:.3}",
                if k.is_some() { "keyed" } else { "plain" },
                hgm * 1e3,
                cgm * 1e3,
                cgm / hgm
            );
        }
    }
    // zero rows: every leaf is the hash of the empty input (the CPU's rule); hashline's
    // commit rejects empty data, so the reference is the CPU alone
    for k in [None, Some(&key)] {
        let nn0 = 256u32;
        let cpu = leaves_words(&zkp_core::pcs::hash_columns_keyed(&[], 0, nn0 as usize, k));
        let empty = client.create_from_slice(&[0u8; 8]);
        let (_, cc) = cube_leaves(&client, &empty, 0, 0, nn0, k, None)?;
        let want_empty = match k {
            None => *blake3::hash(&[]).as_bytes(),
            Some(kk) => *blake3::keyed_hash(kk, &[]).as_bytes(),
        };
        let pass = cc == cpu && cpu[..8] == leaves_words(&[want_empty])[..];
        ok &= pass;
        println!("  0 rows x {nn0} columns {:<6}: cubecl {} the CPU (BLAKE3 of the empty input) -> {}", if k.is_some() { "keyed" } else { "plain" }, verdict(cc == cpu), if pass { "PASS" } else { "FAIL" });
    }
    println!("blake3 leaves: {}", if ok { "PASS" } else { "FAIL" });
    Ok(ok)
}

// ------------------------------------------------------------------ addressing

/// The offset functions at logical sizes beyond 2^32 (64-bit: exact; 32-bit:
/// reduced mod 2^32, which shows the probe sees a wrap), and the host's checks.
fn addr() -> Result<bool, String> {
    let (client, label) = client();
    println!("== addr  backend: {label}");
    let nn21 = 1u32 << 21;
    // [r, log_n, i, q, e, nn, j, c]
    let cases: Vec<[u32; 8]> = vec![
        [0, 12, 5, 280, 3, 4096, 7, 0],                                     // small
        [2047, 21, nn21 - 1, 280, 2047, nn21, nn21 - 1, 15],                // 2^32 - 1 (last word of 2048 x 2^21)
        [2048, 21, 0, 280, 2048, nn21, 0, 16],                              // 2^32 exactly
        [2048, 21, nn21 - 1, 280, 2048, nn21, nn21 - 1, 255],               // the large run's last word; cv offset ~ 2^32
        [65535, 21, 12345, 1 << 20, 65535, nn21, 12345, 4095],              // ~ 2^37
        [u32::MAX >> 11, 31, (1 << 31) - 1, u32::MAX, 3_000_000, 1 << 31, (1 << 31) - 1, 1 << 20], // ~ 2^51
    ];
    let host = |c: &[u32; 8]| -> [u64; 6] {
        let (r, log_n, i, q, e, nn, j, cc) = (c[0] as u64, c[1], c[2] as u64, c[3] as u64, c[4] as u64, c[5] as u64, c[6] as u64, c[7] as u64);
        [(r << log_n) + i, r * q + i, e * nn + j, (cc * nn + j) * 8 + 7, j * 8 + 7, r << log_n]
    };
    let par: Vec<u32> = cases.iter().flatten().copied().collect();
    let names = ["row_off + i (NTT)", "pad_off + i (ZK pads)", "enc_off (BLAKE3 words)", "cv_off + 7 (BLAKE3 cvs)", "leaf_off + 7", "row_off"];
    let mut ok = true;
    for at in [AddressType::U64, AddressType::U32] {
        let dp = client.create_from_slice(u32_bytes(&par));
        let dout = client.empty(cases.len() * 6 * 8);
        unsafe {
            cube_addr::k_addr_probe::launch_unchecked(
                &client,
                CubeCount::Static(1, 1, 1),
                CubeDim::new_1d(64),
                at,
                BufferArg::from_raw_parts(dp, par.len()),
                BufferArg::from_raw_parts(dout.clone(), cases.len() * 6),
                cases.len() as u32,
            );
        }
        let out = to_u64s(&client.read_one_unchecked(dout));
        let mut bad = 0usize;
        let mut beyond = 0usize;
        for (t, c) in cases.iter().enumerate() {
            let want = host(c);
            for k in 0..6 {
                let w = if at == AddressType::U64 { want[k] } else { want[k] & 0xFFFF_FFFF };
                if want[k] > u32::MAX as u64 {
                    beyond += 1;
                }
                if out[t * 6 + k] != w {
                    bad += 1;
                    println!("    {at:?} case {t} {}: device {} want {}", names[k], out[t * 6 + k], w);
                }
            }
        }
        let pass = bad == 0;
        ok &= pass;
        println!(
            "  {} addressing: {} offsets ({} of them > u32::MAX) {} -> {}",
            if at == AddressType::U64 { "64-bit" } else { "32-bit" },
            cases.len() * 6,
            beyond,
            if at == AddressType::U64 { "equal to exact u64 arithmetic" } else { "equal to the exact value mod 2^32 (the wrap the probe must see)" },
            if pass { "PASS" } else { "FAIL" }
        );
    }
    // the host's checks: an overflow or an unaddressable size is an error, never a wrap
    let checks = [
        ("rows x 2^31 x 2^33 overflows", mul_checked(1usize << 31, 1usize << 33, "t").is_err()),
        ("forced 32-bit on 2^32 elements refused", pick_address(Some(AddressType::U32), 1usize << 32).is_err()),
        ("u32::MAX elements stay 32-bit", pick_address(None, u32::MAX as usize) == Ok(AddressType::U32)),
        ("u32::MAX + 1 elements pick 64-bit", pick_address(None, u32::MAX as usize + 1) == Ok(AddressType::U64)),
    ];
    for (what, pass) in checks {
        ok &= pass;
        println!("  host: {what}: {}", if pass { "PASS" } else { "FAIL" });
    }
    // too-short buffers are refused before any launch (here: 1 word claimed for 4 rows of 2^12)
    let ntt = NttTables::new(MAX_LOG);
    let cube = CubeNtt::new(client.clone(), &ntt, false);
    let h = client.create_from_slice(&[0u8; 8]);
    let refused = cube.enqueue(&h, 1, &h, 1, 4, 12, 12, MODE_COPY, false, None, None).is_err();
    let zero_rows = cube.enqueue(&h, 1, &h, 1, 0, 12, 12, MODE_COPY, false, None, None).is_ok();
    let no_zk_inputs = cube.enqueue(&h, 1, &h, 1, 0, 12, 11, cube_ntt::MODE_ZK, false, None, None).is_err();
    for (what, pass) in [("short buffers refused", refused), ("zero rows launch nothing", zero_rows), ("MODE_ZK without pads refused", no_zk_inputs)] {
        ok &= pass;
        println!("  host: {what}: {}", if pass { "PASS" } else { "FAIL" });
    }
    println!("addr: {}", if ok { "PASS" } else { "FAIL" });
    Ok(ok)
}

/// A real matrix of 2049 x 2^21 words (4,297,064,448 > 2^32; 34.4 GB, twice):
/// generated on the device, forward NTT of every row, column leaves unkeyed and
/// keyed; the device must pick 64-bit addressing. Checked against the CPU on
/// rows 0, 1, 2047, 2048 (2048 starts at word 2^32), on 64 columns across all
/// rows, and on those columns' leaves.
fn large() -> Result<bool, String> {
    let (client, label) = client();
    println!("== large  backend: {label}");
    let log_n = 21u32;
    let n = 1usize << log_n;
    let rows = 2049u32;
    let total = mul_checked(rows as usize, n, "large: words")?;
    let bytes = mul_checked(total, 8, "large: bytes")?;
    let max_page = client.properties().memory.max_page_size;
    println!("  {rows} x 2^{log_n} = {total} words (u32::MAX = {}), {bytes} bytes a buffer; device max allocation {max_page} bytes", u32::MAX);
    if bytes as u64 > max_page {
        println!("large: SKIP (the device cannot allocate one buffer of this size)");
        return Ok(false);
    }
    let addr = pick_address(None, total)?;
    if addr != AddressType::U64 {
        return Err("large: expected 64-bit addressing".into());
    }
    let ntt = NttTables::new(MAX_LOG);
    let cube = CubeNtt::new(client.clone(), &ntt, false);
    let seed = 0xD97_1A26_u64;
    let t0 = std::time::Instant::now();
    let src = client.empty(bytes);
    let dst = client.empty(bytes);
    unsafe {
        cube_addr::k_fill::launch_unchecked(
            &client,
            CubeCount::Static((n as u32) / 256, rows, 1),
            CubeDim::new_1d(256),
            addr,
            BufferArg::from_raw_parts(src.clone(), total),
            log_n,
            seed,
        );
    }
    let used = cube.enqueue(&src, total, &dst, total, rows, log_n, log_n, MODE_COPY, false, None, None)?;
    cubecl::future::block_on(client.sync()).map_err(|e| format!("{e:?}"))?;
    println!("  fill + NTT on the device ({used:?} addressing): {:.2} s", t0.elapsed().as_secs_f64());
    drop(src);
    // sparse reads
    let sel_rows: Vec<u32> = vec![0, 1, 2047, 2048];
    let mut sm = SplitMix(seed);
    let mut sel_cols: Vec<u32> = vec![0, 1, 2047, 2048, (n - 2) as u32, (n - 1) as u32];
    while sel_cols.len() < 64 {
        sel_cols.push((sm.next() % n as u64) as u32);
    }
    let d_sel = client.create_from_slice(u32_bytes(&sel_rows));
    let d_rows = client.empty(sel_rows.len() * n * 8);
    let d_cols_idx = client.create_from_slice(u32_bytes(&sel_cols));
    let ncols = sel_cols.len();
    let d_cols = client.empty(rows as usize * ncols * 8);
    unsafe {
        cube_addr::k_gather_rows::launch_unchecked(
            &client,
            CubeCount::Static((n as u32) / 256, sel_rows.len() as u32, 1),
            CubeDim::new_1d(256),
            addr,
            BufferArg::from_raw_parts(dst.clone(), total),
            BufferArg::from_raw_parts(d_sel, sel_rows.len()),
            BufferArg::from_raw_parts(d_rows.clone(), sel_rows.len() * n),
            log_n,
        );
        cube_addr::k_gather_cols::launch_unchecked(
            &client,
            CubeCount::Static(1, rows, 1),
            CubeDim::new_1d(64),
            addr,
            BufferArg::from_raw_parts(dst.clone(), total),
            BufferArg::from_raw_parts(d_cols_idx, ncols),
            BufferArg::from_raw_parts(d_cols.clone(), rows as usize * ncols),
            n as u32,
            ncols as u32,
        );
    }
    let g_rows = to_u64s(&client.read_one_unchecked(d_rows));
    let g_cols = to_u64s(&client.read_one_unchecked(d_cols));
    // leaves on the device, unkeyed and keyed
    let key = *HashTag::for_profile(TEST_PROFILE).column_key().expect("keyed profile");
    let mut g_leaves = Vec::new();
    for k in [None, Some(&key)] {
        let t1 = std::time::Instant::now();
        let (_, lw) = cube_leaves(&client, &dst, total, rows, n as u32, k, None)?;
        println!("  leaves ({}) on the device: {:.2} s", if k.is_some() { "keyed" } else { "plain" }, t1.elapsed().as_secs_f64());
        g_leaves.push(lw);
    }
    drop(dst);
    // the CPU: every row regenerated and transformed (all cores), keeping the
    // selected rows whole and the selected columns
    let t2 = std::time::Instant::now();
    let threads = std::thread::available_parallelism().map(|v| v.get()).unwrap_or(8);
    let mut cpu_cols = vec![0u64; rows as usize * ncols];
    let mut cpu_rows = vec![Vec::new(); sel_rows.len()];
    std::thread::scope(|s| {
        let per = (rows as usize).div_ceil(threads);
        let handles: Vec<_> = (0..threads)
            .map(|t| {
                let (ntt, sel_cols, sel_rows) = (&ntt, &sel_cols, &sel_rows);
                s.spawn(move || {
                    let mut cols = Vec::new();
                    let mut whole = Vec::new();
                    for r in (t * per)..((t + 1) * per).min(rows as usize) {
                        let mut row = fp_vec(&cube_addr::fill_row_host(seed, r as u32, n));
                        ntt.forward(&mut row);
                        cols.push((r, sel_cols.iter().map(|&c| row[c as usize].0).collect::<Vec<u64>>()));
                        if let Some(p) = sel_rows.iter().position(|&x| x as usize == r) {
                            whole.push((p, u64_vec(&row)));
                        }
                    }
                    (cols, whole)
                })
            })
            .collect();
        for h in handles {
            let (cols, whole) = h.join().expect("cpu thread");
            for (r, v) in cols {
                cpu_cols[r * ncols..(r + 1) * ncols].copy_from_slice(&v);
            }
            for (p, v) in whole {
                cpu_rows[p] = v;
            }
        }
    });
    println!("  CPU reference ({threads} threads, {rows} rows): {:.2} s", t2.elapsed().as_secs_f64());
    let mut ok = true;
    for (p, &r) in sel_rows.iter().enumerate() {
        let g = &g_rows[p * n..(p + 1) * n];
        let d = first_diff(g, &cpu_rows[p]);
        ok &= d.is_none();
        println!(
            "  row {r:<4} (words {} .. {}): cpu {} cubecl {} -> {}",
            r as u64 * n as u64,
            (r as u64 + 1) * n as u64 - 1,
            digest(&cpu_rows[p]),
            digest(g),
            if d.is_none() { "EQUAL".to_string() } else { format!("DIFFER at {d:?}") }
        );
    }
    let d = first_diff(&g_cols, &cpu_cols);
    ok &= d.is_none();
    println!("  {ncols} columns x {rows} rows: cpu {} cubecl {} -> {}", digest(&cpu_cols), digest(&g_cols), verdict(d.is_none()));
    let fcols = fp_vec(&cpu_cols);
    for (li, k) in [None, Some(&key)].into_iter().enumerate() {
        let cpu_l = leaves_words(&zkp_core::pcs::hash_columns_keyed(&fcols, rows as usize, ncols, k));
        let g: Vec<u32> = sel_cols.iter().flat_map(|&c| g_leaves[li][c as usize * 8..c as usize * 8 + 8].to_vec()).collect();
        let pass = g == cpu_l;
        ok &= pass;
        println!("  leaves of those {ncols} columns ({}): cpu {} cubecl {} -> {}", if k.is_some() { "keyed" } else { "plain" }, digest32(&cpu_l), digest32(&g), verdict(pass));
    }
    println!("large: {}", if ok { "PASS" } else { "FAIL" });
    Ok(ok)
}

// ------------------------------------------------------------------ benches

fn bench(runs: usize, rows: u32) -> Result<(), String> {
    let (client, label) = client();
    println!("backend: {label}");
    let ntt = NttTables::new(MAX_LOG);
    let hl = HlMetal::new(&ntt)?;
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
            for _ in 0..5 {
                hl.forward(&hsrc, &hdst, rows as u64, log_n);
                cube.enqueue(&csrc, n, &cdst, n, rows, log_n, log_n, MODE_COPY, false, None, None)?;
                cubecl::future::block_on(client.sync()).unwrap();
            }
            assert_eq!(HlMetal::read(&hdst, n), to_u64s(&client.read_one_unchecked(cdst.clone())), "bench outputs differ");
            let (mut hg, mut cg) = (vec![], vec![]);
            for _ in 0..runs {
                hg.push(hl.forward(&hsrc, &hdst, rows as u64, log_n).gpu_s);
                if let Some(t) = gpu_time(&client, || cube.enqueue(&csrc, n, &cdst, n, rows, log_n, log_n, MODE_COPY, false, None, None)) {
                    cg.push(t);
                }
            }
            let (hg0, hgm, hg9) = stats(&mut hg);
            let (cg0, cgm, cg9) = stats(&mut cg);
            println!("  2^{log_n} x {rows} row(s)  runs {runs} (GPU min / median / p90, ms)");
            println!("    hashline Metal  {:8.3} {:8.3} {:8.3}", hg0 * 1e3, hgm * 1e3, hg9 * 1e3);
            println!("    CubeCL          {:8.3} {:8.3} {:8.3}", cg0 * 1e3, cgm * 1e3, cg9 * 1e3);
            println!("    ratio CubeCL / hashline (median): GPU x{:.3}", cgm / hgm);
        }
    }
    Ok(())
}

/// The cost of 64-bit addressing: the same kernels launched with U32 and U64,
/// alternating run by run, GPU time (and hashline's kernel as the reference).
fn bench_addr(runs: usize) -> Result<(), String> {
    let (client, label) = client();
    println!("== bench-addr  backend: {label}");
    let ntt = NttTables::new(MAX_LOG);
    let hl = HlMetal::new(&ntt)?;
    let c32 = CubeNtt::new(client.clone(), &ntt, false).with_addr(Some(AddressType::U32));
    let c64 = CubeNtt::new(client.clone(), &ntt, false).with_addr(Some(AddressType::U64));
    for rows in [1u32, 16] {
        for log_n in [20u32, 21] {
            let n = (rows as usize) << log_n;
            let data = random_fp(0xD97_A000 + log_n as u64, n);
            let hsrc = hl.buffer(&data);
            let hdst = hl.empty(n);
            let csrc = client.create_from_slice(as_bytes(&data));
            let d32 = client.empty(n * 8);
            let d64 = client.empty(n * 8);
            for _ in 0..5 {
                hl.forward(&hsrc, &hdst, rows as u64, log_n);
                c32.enqueue(&csrc, n, &d32, n, rows, log_n, log_n, MODE_COPY, false, None, None)?;
                c64.enqueue(&csrc, n, &d64, n, rows, log_n, log_n, MODE_COPY, false, None, None)?;
                cubecl::future::block_on(client.sync()).unwrap();
            }
            let h = HlMetal::read(&hdst, n);
            let a = to_u64s(&client.read_one_unchecked(d32.clone()));
            let b = to_u64s(&client.read_one_unchecked(d64.clone()));
            if h != a || h != b {
                return Err("bench-addr: outputs differ".into());
            }
            let (mut hg, mut g32, mut g64) = (vec![], vec![], vec![]);
            for it in 0..runs {
                hg.push(hl.forward(&hsrc, &hdst, rows as u64, log_n).gpu_s);
                // alternate which width goes first
                let order: [&CubeNtt; 2] = if it % 2 == 0 { [&c32, &c64] } else { [&c64, &c32] };
                for c in order {
                    let d = if c.addr == Some(AddressType::U32) { &d32 } else { &d64 };
                    if let Some(t) = gpu_time(&client, || c.enqueue(&csrc, n, d, n, rows, log_n, log_n, MODE_COPY, false, None, None)) {
                        if c.addr == Some(AddressType::U32) {
                            g32.push(t)
                        } else {
                            g64.push(t)
                        }
                    }
                }
            }
            let (_, hm, _) = stats(&mut hg);
            let (_, m32, _) = stats(&mut g32);
            let (_, m64, _) = stats(&mut g64);
            println!(
                "  NTT 2^{log_n} x {rows:<2} runs {runs}: median GPU ms  hashline {:.3}  CubeCL U32 {:.3}  CubeCL U64 {:.3}  | U64/U32 x{:.3}  U32/hashline x{:.3}  U64/hashline x{:.3}",
                hm * 1e3, m32 * 1e3, m64 * 1e3, m64 / m32, m32 / hm, m64 / hm
            );
        }
    }
    // the column leaves (the BLAKE3 kernels' word, cv and leaf offsets)
    let nn = 1u32 << 16;
    for rows in [64u32, 512] {
        let words = rows as usize * nn as usize;
        let chunks = (rows as usize).div_ceil(128);
        let data = random_fp(0xD97_A3 + rows as u64, words);
        let cenc = client.create_from_slice(as_bytes(&data));
        let cvs = client.empty(chunks.max(1) * nn as usize * 32);
        let l32 = client.empty(nn as usize * 32);
        let l64 = client.empty(nn as usize * 32);
        let cv = if chunks > 1 { Some(&cvs) } else { None };
        for _ in 0..5 {
            cube_blake3::enqueue_leaves(&client, &cenc, words, cv, &l32, None, rows, nn, Some(AddressType::U32))?;
            cube_blake3::enqueue_leaves(&client, &cenc, words, cv, &l64, None, rows, nn, Some(AddressType::U64))?;
            cubecl::future::block_on(client.sync()).unwrap();
        }
        if client.read_one_unchecked(l32.clone()).to_vec() != client.read_one_unchecked(l64.clone()).to_vec() {
            return Err("bench-addr: leaves differ".into());
        }
        let (mut g32, mut g64) = (vec![], vec![]);
        for it in 0..runs {
            for w in if it % 2 == 0 { [AddressType::U32, AddressType::U64] } else { [AddressType::U64, AddressType::U32] } {
                let l = if w == AddressType::U32 { &l32 } else { &l64 };
                if let Some(t) = gpu_time(&client, || cube_blake3::enqueue_leaves(&client, &cenc, words, cv, l, None, rows, nn, Some(w))) {
                    if w == AddressType::U32 {
                        g32.push(t)
                    } else {
                        g64.push(t)
                    }
                }
            }
        }
        let (_, m32, _) = stats(&mut g32);
        let (_, m64, _) = stats(&mut g64);
        println!("  leaves {rows} x 2^16, runs {runs}: median GPU ms  U32 {:.3}  U64 {:.3}  | U64/U32 x{:.3}", m32 * 1e3, m64 * 1e3, m64 / m32);
    }
    Ok(())
}

// ------------------------------------------------------------------ main

fn run(step: &str, f: impl FnOnce() -> Result<bool, String>) -> bool {
    match f() {
        Ok(ok) => ok,
        Err(e) => {
            println!("{step}: ERROR {e}");
            false
        }
    }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let cmd = args.get(1).map(String::as_str).unwrap_or("all");
    let num = |i: usize, d: usize| args.get(i).and_then(|s| s.parse().ok()).unwrap_or(d);
    let ok = match cmd {
        "probe" => probe(),
        "identity" => run("identity", identity),
        "zk" => run("zk", zk_identity),
        "blake3" => run("blake3", || leaves(num(2, 30))),
        "addr" => run("addr", addr),
        "large" => run("large", large),
        "bench" => run("bench", || bench(num(2, 30), num(3, 1) as u32).map(|_| true)),
        "bench-addr" => run("bench-addr", || bench_addr(num(2, 50)).map(|_| true)),
        "all" => {
            let with_large = args.iter().any(|a| a == "--large");
            let mut results = vec![
                ("probe", probe()),
                ("identity", run("identity", identity)),
                ("zk", run("zk", zk_identity)),
                ("blake3", run("blake3", || leaves(0))),
                ("addr", run("addr", addr)),
            ];
            if with_large {
                results.push(("large", run("large", large)));
            }
            println!("== all: {}", results.iter().map(|(s, ok)| format!("{s} {}", if *ok { "PASS" } else { "FAIL" })).collect::<Vec<_>>().join(", "));
            results.iter().all(|(_, ok)| *ok)
        }
        other => {
            eprintln!("unknown subcommand {other:?}");
            false
        }
    };
    std::process::exit(if ok { 0 } else { 1 });
}
