//! **D63 Tick 81 Test `T-X1` (2026-11-30): value-by-value public-table corpus export and
//! `PubGen` / `nG` / pad-tail audit on the installed W16R2 Shieldstral-1.0-3B T128 classifier
//! export (`export_u1`, `W16R2_SHIELD_T128_H24`).**
//!
//! TEST CODE ONLY: a child of the test-only `private_block/token_io/classify_w16r2_tests.rs`
//! (declared there by one `#[cfg(test)]` line; lives in `src/`, beside
//! `d63_item9_export_u1_tests.rs`, `lean_l47_export_tests.rs`, and `lean_l49_export_tests.rs`,
//! so `s25_tests`' `TEST_ONLY_FILES` needs no entry). Zero prover or verifier source changes;
//! nothing here is reachable from a production build.
//!
//! What `d63_tx1_export_u1_public_tables` does (CPU only, run alone through the resource guard):
//! 1. Loads `export_u1` (`$HL_TX1_EXPORT_U1`, defaulting to `$D63_ITEM9_EXPORT_U1_DIR` /
//!    `$ZK60_EXPORT_U1` / `$HOME/zk60-artifacts/a29-uniform-calibration/export_u1`) via the
//!    production W16R2 loader `classify_w16r2::load_export_w16r2`, authenticating every layer
//!    manifest and SHA-256.
//! 2. Audits ALL 26 layers `0..=25` of `export_u1` for:
//!    - CS-6 `blk.digest() == ep.digests[k]` (and confirms `AccuracyPublic::encode` binds
//!      `groups().len()`, `(e_in, e_out)`, `group_ids`, and `tables` into `blk.digest()`),
//!    - exact equality `blk.accuracy().groups().len() == shieldExportU1[k].nG` (`3` on layer 0),
//!    - zero-padded tails `gamma_a[3072..4096] == 0` and `gamma_m[3072..4096] == 0`,
//!    - `group_ids.len() == 9216` with every `id < nG`, and `scaled_tables[g][2048] == 0`.
//! 3. On `$HL_TX1_LAYER` (default `0`), builds the deterministic public embedding input
//!    (token id `1`, then `1000 + 37 * t`, L49's exact convention), constructs the witness via
//!    production `witness::build_for_block`, proves one block core on CPU via production
//!    `protocol::prove_core` (`w16r2_tests::prove`), and verifies it via production
//!    `protocol::verify_core` (`w16r2_tests::verify`).
//! 4. Audits Tick 81 §3's `PubGen` gap on the live layer-0 transcript: runs `argument::define`
//!    with `pts.prove_side = true; pts.pub_gen_prove = true` under `HL_HOST_FAST=1` and
//!    `HL_HOST_FAST_W2=1` beside the verifier's materialized `Tab::Pub(v)` path across all 23
//!    slots, asserting entry-for-entry equality across every `PubGen`-materialized table AND
//!    byte-identical seeded `prove_core` output with `HL_HOST_FAST=1` + `HL_HOST_FAST_W2=1` on vs off.
//! 5. Replays `verify_core`'s head and `argument::define` + `run_slot` (`Side::Verify`) across
//!    all 23 slots and streams both the `short` (`$LEAN_TX1_CORPUS_SHORT`) and `full`
//!    (`$LEAN_TX1_CORPUS_FULL`) corpora outside the repository for
//!    `formal/ZK60Formal/BlockW16U1ExportCheck.lean`:
//!    - all 40 non-fold public tables of slots `0..=4` and `14..=20` (`9,617,408` `Fp2` entries),
//!    - verified empty public-table lists on slots `2, 8, 9, 21, 22`,
//!    - sampled fold entries (`FSAMPLE`) + exact weight columns (`WCOL`) on all 7 matmul fold
//!      slots `5, 6, 7, 10, 11, 12, 13`,
//!    - `SLOT_KINDS` and `protocol::logup_sum_claim(&lay)` (`SUMCLAIM` + `PART`s).

use crate::field::{Fp, Fp2};
use crate::ntt::NttTables;
use crate::private_block::accuracy_fold::{coefficients, Site};
use crate::private_block::argument::{define, run_slot, Acc, Coord, Ctx, Points, Side, Tab};
use crate::private_block::layout::{Dom, Ids, Layout, SlotKind, A_X, A_X2, SLOT_KINDS, TAG_DD};
use crate::private_block::protocol::{self, CoreProof, CoreView};
use crate::private_block::run::RUN_PROFILE_CLASSIFY_W16R2_SHIELD_T128_DEV;
use crate::private_block::shape::{self, Shape};
use crate::private_block::witness::{self, Witness};
use crate::private_block::{timing, BlockPublic};
use crate::transcript::Transcript;
use super::super::load_export_w16r2;
use sha2::{Digest as _, Sha256};
use std::fmt::Write as _;
use std::fs::File;
use std::io::{BufWriter, Read as _, Seek as _, SeekFrom, Write as _};
use std::path::{Path, PathBuf};
use std::time::Instant;
use zkp_core::rng::ZkRng;

fn io_planes(sh: &Shape, w: &Witness) -> (Vec<Fp>, Vec<Fp>) {
    let ids = Ids::new(sh).unwrap();
    let (rows, n) = (sh.endpoint_rows, 1usize << sh.endpoint_log_n);
    let io = |p: usize| -> Vec<Fp> {
        let mut d = vec![Fp::ZERO; rows * n];
        for (i, v) in w.planes[p].iter().enumerate().take(d.len()) {
            d[i] = Fp::from_i64(*v);
        }
        d
    };
    (io(ids.at(A_X)), io(ids.at(A_X2)))
}

fn header(sh: &Shape, lay: &Layout) -> Transcript {
    let mut tr = protocol::tagged_transcript(sh, b"zk60 W16R2 core");
    tr.absorb(b"profile", sh.profile.as_bytes());
    tr.absorb(b"schedule", &lay.schedule_digest());
    tr
}

fn prove(sh: &Shape, blk: &BlockPublic, w: Witness) -> Result<CoreProof, String> {
    let lay = Layout::for_shape(sh).map_err(|e| format!("prover: {e}"))?;
    let (ein, eout) = io_planes(sh, &w);
    let ntt = NttTables::new(protocol::ntt_log_at(sh));
    let mut rng = ZkRng::new(20261101, b"zk60 W16R2 core");
    let mut tr = header(sh, &lay);
    let mut ph = timing::Phases::start();
    let (mut phases, mut tick) = (Vec::new(), Instant::now());
    protocol::prove_core(
        sh,
        &lay,
        blk,
        w,
        [ein.as_slice(), eout.as_slice()],
        &ntt,
        &mut rng,
        &mut tr,
        &mut ph,
        &mut phases,
        &mut tick,
    )
    .map_err(|e| format!("prover: {e}"))
}

fn verify(sh: &Shape, blk: &BlockPublic, core: &CoreProof) -> Result<(), String> {
    let lay = Layout::for_shape(sh)?;
    let ntt = NttTables::new(protocol::ntt_log_at(sh));
    let mut vt = header(sh, &lay);
    let view = CoreView {
        b6b_open: None,
        a_root: core.a_root,
        h_root: core.h_root,
        mask_root: core.mask_root,
        slots: &core.slots,
        mask_open: &core.mask_open,
        a_open: &core.a_open,
        h_open: &core.h_open,
    };
    let mut vph = timing::Phases::start();
    protocol::verify_core(sh, &lay, blk, view, &ntt, &mut vt, &mut vph).map(|_| ())
}

fn copy(w: &Witness) -> Witness {
    Witness {
        planes: w.planes.clone(),
        output_plane: w.output_plane,
    }
}

fn coords_eq(a: &[Coord], b: &[Coord]) -> bool {
    a.len() == b.len()
        && a.iter().zip(b.iter()).all(|(x, y)| match (x, y) {
            (Coord::Rho(i), Coord::Rho(j)) => i == j,
            (Coord::Flip(i), Coord::Flip(j)) => i == j,
            (Coord::Fixed(u), Coord::Fixed(v)) => u == v,
            _ => false,
        })
}

/// Exact 26-layer `shieldExportU1` calibrations from `formal/ZK60Formal/RunShapeShieldU1.lean:48-74`:
/// `(sh_ao, sh_s, sh_h, sh_z, gate_shift, cn_a, cn_m, nG)`.
const LEAN_SHIELD_EXPORT_U1: [(u32, u32, u32, u32, u32, i64, i64, usize); 26] = [
    (7, 7, 16, 8, 20, 848, 1716, 3),
    (7, 7, 15, 8, 20, 2600, 1471, 3),
    (7, 7, 16, 8, 20, 2727, 1196, 4),
    (7, 7, 15, 8, 20, 2899, 1448, 3),
    (7, 7, 15, 8, 20, 2304, 1289, 3),
    (7, 7, 15, 8, 20, 2277, 1539, 3),
    (7, 7, 15, 8, 20, 2190, 1370, 3),
    (7, 7, 15, 8, 20, 2212, 1424, 3),
    (7, 7, 15, 8, 20, 2248, 1479, 3),
    (7, 7, 14, 8, 20, 2267, 1302, 4),
    (7, 7, 16, 8, 20, 2218, 1539, 3),
    (7, 7, 15, 8, 20, 2233, 1533, 4),
    (7, 7, 14, 8, 20, 2208, 1246, 4),
    (7, 7, 13, 8, 20, 2185, 999, 4),
    (7, 7, 14, 8, 20, 2118, 1052, 3),
    (7, 7, 13, 8, 20, 2015, 1182, 4),
    (7, 7, 14, 8, 20, 2174, 1481, 4),
    (7, 7, 14, 8, 20, 2430, 1435, 4),
    (7, 7, 15, 8, 20, 2448, 1607, 4),
    (7, 7, 15, 8, 20, 2599, 1835, 4),
    (7, 7, 16, 8, 20, 2273, 1926, 4),
    (7, 7, 14, 8, 20, 2343, 2091, 3),
    (7, 7, 15, 8, 20, 2753, 2455, 3),
    (7, 7, 16, 8, 20, 3854, 2062, 4),
    (7, 7, 15, 8, 20, 4532, 2467, 4),
    (7, 7, 14, 8, 20, 3047, 3106, 4),
];

const ENDS: usize = 64;
const FOLD_SLOTS: [usize; 7] = [5, 6, 7, 10, 11, 12, 13];

fn f2(x: &Fp2) -> String {
    format!("{},{}", x.c0.0, x.c1.0)
}

fn f2s(v: &[Fp2]) -> String {
    if v.is_empty() {
        "-".to_string()
    } else {
        v.iter().map(f2).collect::<Vec<_>>().join(",")
    }
}

fn ints(v: &[i64]) -> String {
    if v.is_empty() {
        "-".to_string()
    } else {
        v.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(",")
    }
}

fn i8s(v: &[i8]) -> String {
    if v.is_empty() {
        "-".to_string()
    } else {
        v.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(",")
    }
}

fn u64s(v: &[u64]) -> String {
    if v.is_empty() {
        "-".to_string()
    } else {
        v.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(",")
    }
}

fn usizes(v: &[usize]) -> String {
    if v.is_empty() {
        "-".to_string()
    } else {
        v.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(",")
    }
}

fn kind_s(k: SlotKind) -> &'static str {
    match k {
        SlotKind::Private => "private",
        SlotKind::Standalone => "standalone",
        SlotKind::Host => "host",
    }
}

/// `sum_i v_i rho^i` (Horner from the last entry, matching L47 & L49).
fn fingerprint(v: &[Fp2], rho: Fp2) -> Fp2 {
    v.iter().rev().fold(Fp2::ZERO, |acc, x| acc.mul(rho).add(*x))
}

fn sha256_file(path: &Path) -> (u64, String) {
    let mut f = File::open(path).unwrap_or_else(|e| panic!("open {}: {e}", path.display()));
    let mut h = Sha256::new();
    let mut buf = vec![0u8; 64 * 1024];
    let mut total = 0u64;
    loop {
        let n = f.read(&mut buf).unwrap();
        if n == 0 {
            break;
        }
        total += n as u64;
        h.update(&buf[..n]);
    }
    let out: [u8; 32] = h.finalize().into();
    let mut hex = String::with_capacity(64);
    for b in out {
        write!(hex, "{b:02x}").unwrap();
    }
    (total, hex)
}

struct StreamOut {
    short: Option<BufWriter<File>>,
    full: Option<BufWriter<File>>,
}

impl StreamOut {
    fn open(short_path: Option<&Path>, full_path: Option<&Path>) -> Self {
        let mk = |p: &Path| {
            if let Some(parent) = p.parent() {
                if !parent.as_os_str().is_empty() {
                    std::fs::create_dir_all(parent).unwrap();
                }
            }
            BufWriter::with_capacity(256 * 1024, File::create(p).unwrap())
        };
        Self {
            short: short_path.map(mk),
            full: full_path.map(mk),
        }
    }

    fn both(&mut self, line: &str) {
        if let Some(w) = &mut self.short {
            writeln!(w, "{line}").unwrap();
        }
        if let Some(w) = &mut self.full {
            writeln!(w, "{line}").unwrap();
        }
    }

    fn full_only(&mut self, line: &str) {
        if let Some(w) = &mut self.full {
            writeln!(w, "{line}").unwrap();
        }
    }

    fn table(&mut self, slot: usize, idx: usize, v: &[Fp2], rho1: Fp2, rho2: Fp2) {
        let n = v.len();
        let e = ENDS.min(n);
        let fp1 = fingerprint(v, rho1);
        let fp2 = fingerprint(v, rho2);
        let summary = format!(
            "PUB {slot} {idx} {n} FP {} {} HEAD {} TAIL {}",
            f2(&fp1),
            f2(&fp2),
            f2s(&v[..e]),
            f2s(&v[n - e..])
        );
        self.both(&summary);
        if let Some(w) = &mut self.full {
            write!(w, "FULL {slot} {idx} {n} ").unwrap();
            if v.is_empty() {
                writeln!(w, "-").unwrap();
            } else {
                for (k, x) in v.iter().enumerate() {
                    if k > 0 {
                        w.write_all(b",").unwrap();
                    }
                    write!(w, "{},{}", x.c0.0, x.c1.0).unwrap();
                }
                w.write_all(b"\n").unwrap();
            }
        }
    }

    fn flush(&mut self) {
        if let Some(w) = &mut self.short {
            w.flush().unwrap();
        }
        if let Some(w) = &mut self.full {
            w.flush().unwrap();
        }
    }
}

fn core_fingerprint(core: &CoreProof) -> [u8; 32] {
    let text = format!(
        "{:?}|{:?}|{:?}|{:?}|{:?}|{:?}|{:?}|{:?}|{:?}|{:?}",
        core.a_root,
        core.h_root,
        core.mask_root,
        core.slots,
        core.mask_open,
        core.a_open,
        core.h_open,
        core.io_claims,
        core.order,
        core.lookups
    );
    *blake3::hash(text.as_bytes()).as_bytes()
}

fn resolve_export_u1_dir() -> PathBuf {
    std::env::var_os("HL_TX1_EXPORT_U1")
        .or_else(|| std::env::var_os("D63_ITEM9_EXPORT_U1_DIR"))
        .or_else(|| std::env::var_os("ZK60_EXPORT_U1"))
        .map(PathBuf::from)
        .unwrap_or_else(|| {
            let home = std::env::var_os("HOME").expect("HOME or HL_TX1_EXPORT_U1 must be set");
            PathBuf::from(home).join("zk60-artifacts/a29-uniform-calibration/export_u1")
        })
}

/// Audits `PubGen` descriptors (`HL_HOST_FAST=1`, with `HL_HOST_FAST_W2=w2_on`, on `Side::Prove`)
/// against the verifier's materialized `Tab::Pub(v)` vectors across all 23 slots on the exact
/// layer-0 transcript, closing Tick 81 §3 and Tick 83's Test `T-P1` at `W16R2_SHIELD_T128_H24`.
fn audit_pub_gen_parity(
    sh: &Shape,
    lay: &Layout,
    blk: &BlockPublic,
    core: &CoreProof,
    w2_on: bool,
) -> (usize, usize) {
    let _guard = crate::zk::host_fast_test_lock();
    let prev_hf = crate::zk::set_host_fast_for_test(Some(true));
    let prev_w2 = crate::zk::set_host_fast_w2_for_test(Some(w2_on));

    let mut tr_ver = header(sh, lay);
    protocol::absorb_root(&mut tr_ver, b"A", &core.a_root, lay.a_rows, sh.log_cols);
    tr_ver.absorb(b"M", &core.mask_root);
    let beta = tr_ver.challenge_fp2();
    let gamma = tr_ver.challenge_fp2();
    let alpha = tr_ver.challenge_fp2();
    let g_u8 = gamma.mul_base(Fp::new(crate::tables_attn::TAG_U8));
    let g_exp = gamma.mul_base(Fp::new(crate::tables_attn::TAG_EXP));
    let g_act = gamma.mul_base(Fp::new(crate::tables_attn::TAG_ACT));
    protocol::absorb_root(&mut tr_ver, b"H", &core.h_root, lay.h_rows, sh.log_cols);
    let g_dd = gamma.mul_base(Fp::new(TAG_DD));

    let mut tr_prv = Transcript::clone_state(&tr_ver);
    let ctx = Ctx {
        accuracy: blk.accuracy(),
        lay,
        public: blk.attention(),
        ff: blk.feed_forward(),
        alpha,
        beta,
        g_u8,
        g_exp,
        g_act,
        g_dd,
    };

    let mut side_ver = Side::Verify { slots: &core.slots };
    let mut acc_ver = Acc::default();
    let mut pts_ver = Points::default();
    let mut pts_prv = Points::default();
    pts_prv.prove_side = true;
    pts_prv.pub_gen_prove = true;

    let mut pub_gen_tables = 0usize;
    let mut pub_gen_entries = 0usize;

    for s in 0..sh.n_slots() {
        let def_ver = define(s, &ctx, &mut pts_ver, &mut tr_ver)
            .unwrap_or_else(|e| panic!("PubGen audit verify define slot {s}: {e}"));
        let def_prv = define(s, &ctx, &mut pts_prv, &mut tr_prv)
            .unwrap_or_else(|e| panic!("PubGen audit prove define slot {s}: {e}"));
        assert_eq!(
            tr_prv.state(),
            tr_ver.state(),
            "slot {s}: PubGen prove define moved transcript relative to verify define"
        );
        assert_eq!(
            def_prv.tabs.len(),
            def_ver.tabs.len(),
            "slot {s}: PubGen prove define changed tabs.len()"
        );

        for (t_idx, (tv, tp)) in def_ver.tabs.iter().zip(def_prv.tabs.iter()).enumerate() {
            let pg = def_prv
                .pub_gens
                .iter()
                .find(|(idx, _)| *idx == t_idx)
                .map(|(_, g)| g);
            match (tv, tp, pg) {
                (Tab::Pub(vv), Tab::Pub(vp), Some(gen)) => {
                    assert!(
                        vp.is_empty(),
                        "slot {s} tab {t_idx}: expected empty placeholder Vec when PubGen is present"
                    );
                    let materialized = gen.to_vec();
                    assert_eq!(
                        materialized.len(),
                        vv.len(),
                        "slot {s} tab {t_idx}: PubGen length {} != verifier Tab::Pub length {}",
                        materialized.len(),
                        vv.len()
                    );
                    if let Some(diff_i) = materialized
                        .iter()
                        .zip(vv.iter())
                        .position(|(a, b)| a != b)
                    {
                        panic!(
                            "slot {s} tab {t_idx}: PubGen mismatch at entry {diff_i}: PubGen={:?} vs verifier={:?}",
                            materialized[diff_i], vv[diff_i]
                        );
                    }
                    pub_gen_tables += 1;
                    pub_gen_entries += materialized.len();
                }
                (Tab::Pub(vv), Tab::Pub(vp), None) => {
                    assert_eq!(
                        vp, vv,
                        "slot {s} tab {t_idx}: materialized Tab::Pub differs between prove and verify"
                    );
                }
                (Tab::Eq { point: pv, start: sv }, Tab::Eq { point: pp, start: sp }, None) => {
                    assert_eq!(
                        (pp, sp),
                        (pv, sv),
                        "slot {s} tab {t_idx}: Tab::Eq differs between prove and verify"
                    );
                }
                (Tab::Priv(pv), Tab::Priv(pp), None) => {
                    assert!(
                        pp.cm == pv.cm
                            && pp.slices == pv.slices
                            && pp.log == pv.log
                            && coords_eq(&pp.coords, &pv.coords)
                            && pp.mask_row == pv.mask_row
                            && pp.ext_round == pv.ext_round,
                        "slot {s} tab {t_idx}: Tab::Priv differs between prove and verify"
                    );
                }
                _ => panic!("slot {s} tab {t_idx}: mismatched Tab/PubGen variant between prove and verify"),
            }
        }

        // Advance `pts_ver` via `run_slot` on the real transcript, and mirror `pts_prv` by
        // running `run_slot` on a twin `Side::Verify` with materialized `def_ver`? Even simpler:
        // `run_slot` never mutates `pts`! Wait: `define` mutates `pts`, and `run_slot` advances `tr`!
        run_slot(&mut side_ver, &mut acc_ver, def_ver, &mut tr_ver)
            .unwrap_or_else(|e| panic!("PubGen audit run_slot {s}: {e}"));
        tr_prv = Transcript::clone_state(&tr_ver);
    }

    crate::zk::set_host_fast_for_test(prev_hf);
    crate::zk::set_host_fast_w2_for_test(prev_w2);

    let min_expected = if w2_on { 14 } else { 9 };
    assert!(
        pub_gen_tables >= min_expected,
        "expected >= {min_expected} PubGen-backed public tables under HL_HOST_FAST=1 W2={w2_on}, got {pub_gen_tables}"
    );
    (pub_gen_tables, pub_gen_entries)
}

#[test]
#[ignore = "D63 Tick 81 T-X1: export_u1 W16R2_SHIELD_T128_H24 public-table corpus + PubGen/nG/pad audit; CPU only, run alone through the resource guard"]
fn d63_tx1_export_u1_public_tables() {
    let t_total = Instant::now();
    let root = resolve_export_u1_dir();
    let target_layer: usize = std::env::var("HL_TX1_LAYER")
        .ok()
        .and_then(|v| v.parse().ok())
        .unwrap_or(0);
    assert!(target_layer < 26, "HL_TX1_LAYER={target_layer} out of range 0..26");

    // 1. Load `export_u1` via the production W16R2 classifier loader.
    let t_load = Instant::now();
    let (ep, _) = load_export_w16r2(&root, false)
        .unwrap_or_else(|e| panic!("load_export_w16r2({}) failed: {e}", root.display()));
    assert_eq!(ep.sh.profile, shape::W16R2_SHIELD_T128_H24);
    assert_eq!(ep.profile, RUN_PROFILE_CLASSIFY_W16R2_SHIELD_T128_DEV);
    assert_eq!(ep.layers.len(), 26);

    // 2. Audit all 26 layers of `export_u1` for `nG`, `gate_shift`, `gamma` zero-pad tails,
    //    `group_ids` bounds, `act[g][2048] == 0`, and CS-6 digest binding; retain `target_layer`.
    let mut target_blk: Option<BlockPublic> = None;
    let mut target_sh: Option<Shape> = None;
    let mut target_gate: u32 = 0;

    for k in 0..26usize {
        let blk = ep
            .ex
            .reload_block(&ep.sh, &ep.c, k as u32, false)
            .unwrap_or_else(|e| panic!("reload_block L{k}: {e}"));
        assert_eq!(blk.digest(), ep.digests[k], "L{k}: CS-6 digest mismatch");

        let rec = &ep.model.layers[k];
        let ssh = rec
            .shape_at(&ep.sh)
            .unwrap_or_else(|e| panic!("L{k}: shape_at: {e}"));
        assert_eq!(ssh.profile, shape::W16R2_SHIELD_T128_H24, "L{k}: profile");
        blk.check_for_shape(&ssh)
            .unwrap_or_else(|e| panic!("L{k}: check_for_shape: {e}"));

        let (want_ao, want_s, want_h, want_z, want_gate, want_cna, want_cnm, want_ng) =
            LEAN_SHIELD_EXPORT_U1[k];
        let cal = ssh.norm_calibration();
        assert_eq!(
            (cal.sh_ao, cal.sh_s, cal.sh_h, cal.sh_z, ssh.accuracy_gate_shift, cal.cn_a, cal.cn_m),
            (want_ao, want_s, want_h, want_z, want_gate, want_cna, want_cnm),
            "L{k}: calibration mismatch against RunShapeShieldU1.shieldExportU1"
        );
        assert_eq!(rec.accuracy_gate_shift, Some(want_gate), "L{k}: record gate_shift");

        let acc = blk.accuracy().expect("W16R2 Shieldstral block carries AccuracyPublic");
        assert_eq!(
            acc.groups().len(),
            want_ng,
            "L{k}: AccuracyPublic::groups().len() != shieldExportU1[{k}].nG"
        );
        // Verify `AccuracyPublic::encode()` (hashed into `BlockPublic::digest()` for CS-6)
        // uses the `zk60-low-public/v2\0` domain and its exact `nG`-dependent byte length.
        let enc = acc.encode();
        assert!(enc.starts_with(b"zk60-low-public/v2\0"));
        assert_eq!(
            enc.len(),
            crate::private_block::accuracy_public::encoded_len(
                acc.geometry(),
                acc.registry(),
                acc.stack(),
                want_ng
            )
            .expect("encoded_len"),
            "L{k}: AccuracyPublic::encode length mismatch for nG={want_ng}"
        );
        assert_eq!(acc.group_ids().len(), ssh.hidden, "L{k}: group_ids len");
        assert!(
            acc.group_ids().iter().all(|&id| id < want_ng),
            "L{k}: group_id >= nG"
        );
        assert_eq!(acc.scaled_tables().len(), want_ng, "L{k}: scaled_tables len");
        for (g, tbl) in acc.scaled_tables().iter().enumerate() {
            assert_eq!(tbl.len(), 4096, "L{k} group {g}: ACT table len");
            assert_eq!(tbl[2048], 0, "L{k} group {g}: ACT[2048] must be 0");
        }

        // Tick 81 §4 risk check across ALL 26 layers: gamma_a & gamma_m pad tails [3072..4096) == 0.
        let ap = blk.attention();
        let ff = blk.feed_forward();
        assert_eq!(ap.gamma_a.len(), ssh.d_pad, "L{k}: gamma_a len");
        assert_eq!(ff.gamma_m.len(), ssh.d_pad, "L{k}: gamma_m len");
        assert!(
            ap.gamma_a[ssh.width..ssh.d_pad].iter().all(|&v| v == 0),
            "L{k}: nonzero gamma_a pad entry in [{}..{})",
            ssh.width,
            ssh.d_pad
        );
        assert!(
            ff.gamma_m[ssh.width..ssh.d_pad].iter().all(|&v| v == 0),
            "L{k}: nonzero gamma_m pad entry in [{}..{})",
            ssh.width,
            ssh.d_pad
        );

        if k == target_layer {
            target_gate = want_gate;
            target_sh = Some(ssh);
            target_blk = Some(blk);
        }
    }
    let load_audit_s = t_load.elapsed().as_secs_f64();
    let sh = target_sh.expect("target shape");
    let blk = target_blk.expect("target block");
    let want_ng = LEAN_SHIELD_EXPORT_U1[target_layer].7;
    eprintln!(
        "T-X1 | 26-layer export_u1 pre-audit PASS in {load_audit_s:.2}s: all 26 CS-6 digests, nG values (L0 nG={want_ng}), ACT[2048]==0, and gamma_a/gamma_m [3072..4096) zero-pad tails verified"
    );

    // 3. Deterministic public input `x`: `export_u1/token_io/embedding_int16.bin` at L49's
    //    public token sequence (id 1, then `1000 + 37 * t`).
    let ids: Vec<u64> = (0..sh.tokens as u64)
        .map(|t| if t == 0 { 1 } else { 1000 + 37 * t })
        .collect();
    let mut emb_file = File::open(root.join("token_io").join("embedding_int16.bin"))
        .expect("open export_u1/token_io/embedding_int16.bin");
    let mut x = vec![0i16; sh.tokens * sh.width];
    let mut row_bytes = vec![0u8; 2 * sh.width];
    for (t, id) in ids.iter().enumerate() {
        emb_file
            .seek(SeekFrom::Start(id * 2 * sh.width as u64))
            .unwrap();
        emb_file.read_exact(&mut row_bytes).unwrap();
        for i in 0..sh.width {
            x[t * sh.width + i] = i16::from_le_bytes([row_bytes[2 * i], row_bytes[2 * i + 1]]);
        }
    }

    // 4. Build witness, prove one block core on CPU (HL_HOST_FAST off, then HL_HOST_FAST+W2 on
    //    for seeded byte-identity audit!), and verify via production `verify_core`.
    let t_wit = Instant::now();
    let w = witness::build_for_block(&sh, &blk, &x)
        .expect("witness::build_for_block on export_u1 layer");
    let wit_s = t_wit.elapsed().as_secs_f64();

    let (core, prove_off_s, prove_hf_s, prove_w2_s) = {
        let _guard = crate::zk::host_fast_test_lock();
        let prev_hf = crate::zk::set_host_fast_for_test(Some(false));
        let prev_w2 = crate::zk::set_host_fast_w2_for_test(Some(false));
        let t0 = Instant::now();
        let core_off = prove(&sh, &blk, copy(&w)).expect("prove_core (host_fast=0, w2=0)");
        let off_s = t0.elapsed().as_secs_f64();

        crate::zk::set_host_fast_for_test(Some(true));
        crate::zk::set_host_fast_w2_for_test(Some(false));
        let t1 = Instant::now();
        let core_hf = prove(&sh, &blk, copy(&w)).expect("prove_core (host_fast=1, w2=0)");
        let hf_s = t1.elapsed().as_secs_f64();

        crate::zk::set_host_fast_for_test(Some(true));
        crate::zk::set_host_fast_w2_for_test(Some(true));
        let t2 = Instant::now();
        let core_w2 = prove(&sh, &blk, w).expect("prove_core (host_fast=1, w2=1)");
        let w2_s = t2.elapsed().as_secs_f64();

        crate::zk::set_host_fast_for_test(prev_hf);
        crate::zk::set_host_fast_w2_for_test(prev_w2);

        let fp_off = core_fingerprint(&core_off);
        assert_eq!(
            fp_off,
            core_fingerprint(&core_hf),
            "T-X1/T-P1 audit: CoreProof moved between HL_HOST_FAST=0 and HL_HOST_FAST=1 (W2=0, deploy.json)"
        );
        assert_eq!(
            fp_off,
            core_fingerprint(&core_w2),
            "T-X1/T-P1 audit: CoreProof moved between HL_HOST_FAST=0 and HL_HOST_FAST=1 + HL_HOST_FAST_W2=1"
        );
        (core_off, off_s, hf_s, w2_s)
    };

    let t_ver = Instant::now();
    verify(&sh, &blk, &core).expect("production verify_core accepts export_u1 W16R2_SHIELD_T128_H24 block");
    let ver_s = t_ver.elapsed().as_secs_f64();
    eprintln!(
        "T-X1 | layer {target_layer} ({}, gate={target_gate}, nG={want_ng}): witness={wit_s:.2}s, prove(hf=0)={prove_off_s:.2}s, prove(hf=1,w2=0)={prove_hf_s:.2}s, prove(hf=1,w2=1)={prove_w2_s:.2}s (all 3 byte-identical!), verify={ver_s:.2}s",
        sh.name
    );

    // 5. Audit `PubGen` descriptors entry-for-entry against materialized `Tab::Pub` vectors
    //    under BOTH deployed (`HL_HOST_FAST=1, W2=0`) and W2 (`HL_HOST_FAST=1, W2=1`) settings (Tick 83 T-P1).
    let lay = Layout::for_shape(&sh).unwrap();
    let t_pg = Instant::now();
    let (pg_tabs_dep, pg_entries_dep) = audit_pub_gen_parity(&sh, &lay, &blk, &core, false);
    let (pg_tabs_w2, pg_entries_w2) = audit_pub_gen_parity(&sh, &lay, &blk, &core, true);
    let pg_s = t_pg.elapsed().as_secs_f64();
    eprintln!(
        "T-X1/T-P1 | PubGen vs materialized Tab::Pub audit PASS in {pg_s:.2}s: deploy(hf=1,w2=0) {pg_tabs_dep} tables ({pg_entries_dep} Fp2 entries), w2(hf=1,w2=1) {pg_tabs_w2} tables ({pg_entries_w2} Fp2 entries) matched entry-for-entry"
    );

    // 6. Stream `short` and `full` corpora for `formal/ZK60Formal/BlockW16U1ExportCheck.lean`.
    let short_path = std::env::var_os("LEAN_TX1_CORPUS_SHORT").map(PathBuf::from);
    let full_path = std::env::var_os("LEAN_TX1_CORPUS_FULL").map(PathBuf::from);
    let t_exp = Instant::now();
    let mut out = StreamOut::open(short_path.as_deref(), full_path.as_deref());

    let rho1 = Fp2::new(Fp::new(7), Fp::new(3));
    let rho2 = Fp2::new(Fp::new(1234567), Fp::new(89));
    let (ap, ff) = (blk.attention(), blk.feed_forward());
    let data = blk.accuracy().expect("AccuracyPublic");

    out.both(&format!(
        "TX1U1 {} {} {} {} {} {}",
        sh.name,
        sh.n_slots(),
        sh.log_cols,
        target_layer,
        target_gate,
        data.groups().len()
    ));
    out.both(&format!("RHO {} {}", f2(&rho1), f2(&rho2)));
    out.both(&format!(
        "SHAPE {} {} {} {} {} {} {} {} {} {} {}",
        sh.tokens,
        sh.width,
        sh.hidden,
        sh.q_heads,
        sh.head_dim,
        sh.kv_heads,
        sh.t_pad,
        sh.d_pad,
        sh.f_pad,
        sh.h_pad,
        sh.q_pad()
    ));
    out.both(&format!("LSIZE {}", sh.size(Dom::L)));
    let slots: Vec<usize> = (0..sh.q_heads).map(|h| sh.head_slot(h)).collect();
    out.both(&format!("HEADSLOT {}", usizes(&slots)));
    let truth: Vec<usize> = (0..sh.h_pad)
        .map(|s| usize::from(sh.slot_is_true_head(s)))
        .collect();
    out.both(&format!("TRUESLOT {}", usizes(&truth)));
    out.both(&format!("GAMA {} {}", ap.gamma_a.len(), i8s(&ap.gamma_a)));
    out.both(&format!("GAMM {} {}", ff.gamma_m.len(), i8s(&ff.gamma_m)));
    out.both(&format!("ROPECOS {} {}", ap.rope_cos.len(), ints(&ap.rope_cos)));
    out.both(&format!("ROPESIN {} {}", ap.rope_sin.len(), ints(&ap.rope_sin)));
    out.both(&format!(
        "GROUPIDS {} {}",
        data.group_ids().len(),
        usizes(data.group_ids())
    ));
    for (nm, site) in [
        ("Q", Site::Q),
        ("K", Site::K),
        ("V", Site::V),
        ("O", Site::O),
        ("G", Site::Gate),
        ("U", Site::Up),
        ("D", Site::Down),
    ] {
        let c = coefficients(&sh, data, site).expect("fold coefficients");
        out.both(&format!("COEF {nm} {} {}", c.len(), u64s(&c)));
    }
    assert!(ap.exp.len() >= 256, "exp table len >= 256");
    out.both(&format!("EXP {} {}", ap.exp.len(), ints(&ap.exp[..256])));
    out.both(&format!("NG {}", data.groups().len()));
    for (g, t) in data.scaled_tables().iter().enumerate() {
        out.both(&format!("ACT {g} {} {}", t.len(), ints(t)));
    }
    let kinds: Vec<&str> = (0..sh.n_slots()).map(|s| kind_s(SLOT_KINDS[s])).collect();
    out.both(&format!("KINDS {} {}", kinds.len(), kinds.join(",")));

    // Replay `verify_core`'s head and slot loop on the real transcript.
    let mut tr = header(&sh, &lay);
    protocol::absorb_root(&mut tr, b"A", &core.a_root, lay.a_rows, sh.log_cols);
    tr.absorb(b"M", &core.mask_root);
    let beta = tr.challenge_fp2();
    let gamma = tr.challenge_fp2();
    let alpha = tr.challenge_fp2();
    let g_u8 = gamma.mul_base(Fp::new(crate::tables_attn::TAG_U8));
    let g_exp = gamma.mul_base(Fp::new(crate::tables_attn::TAG_EXP));
    let g_act = gamma.mul_base(Fp::new(crate::tables_attn::TAG_ACT));
    protocol::absorb_root(&mut tr, b"H", &core.h_root, lay.h_rows, sh.log_cols);
    let g_dd = gamma.mul_base(Fp::new(TAG_DD));
    out.both(&format!("LOGUP {} {} {}", f2(&beta), f2(&gamma), f2(&alpha)));

    let lc = protocol::logup_sum_claim(&lay);
    out.both(&format!("SUMCLAIM {} {}", lc.parts.len(), f2(&lc.value)));
    for (j, p) in lc.parts.iter().enumerate() {
        out.both(&format!(
            "PART {j} {} {} {} {}",
            p.slice.offset,
            p.slice.log_size,
            f2(&p.coef),
            f2s(&p.point)
        ));
    }

    let ctx = Ctx {
        accuracy: blk.accuracy(),
        lay: &lay,
        public: ap,
        ff,
        alpha,
        beta,
        g_u8,
        g_exp,
        g_act,
        g_dd,
    };
    let mut side = Side::Verify { slots: &core.slots };
    let mut acc = Acc::default();
    let mut pts = Points::default();
    let (mut n_tabs, mut n_entries) = (0usize, 0usize);
    let mut folds: Vec<(usize, Vec<Fp2>)> = Vec::new();

    for s in 0..sh.n_slots() {
        let before_def = Transcript::clone_state(&tr);
        let def = define(s, &ctx, &mut pts, &mut tr).unwrap_or_else(|e| panic!("slot {s}: {e}"));
        let mut replay = Transcript::clone_state(&before_def);
        let mut draws = Vec::new();
        while replay.counter() < tr.counter() {
            draws.push(replay.challenge_fp2());
        }
        assert_eq!(
            replay.state(),
            tr.state(),
            "slot {s}: define did more than squeeze"
        );
        let pubs: Vec<&Vec<Fp2>> = def
            .tabs
            .iter()
            .filter_map(|t| if let Tab::Pub(v) = t { Some(v) } else { None })
            .collect();
        out.both(&format!("SLOT {s} {} {}", def.tabs.len(), pubs.len()));
        out.both(&format!("DRAWS {s} {}", f2s(&draws)));
        if FOLD_SLOTS.contains(&s) {
            assert_eq!(pubs.len(), 1, "fold slot {s}: expected 1 public table");
            folds.push((s, pubs[0].clone()));
        } else {
            for (i, v) in pubs.iter().enumerate() {
                out.table(s, i, v, rho1, rho2);
                n_tabs += 1;
                n_entries += v.len();
            }
        }
        run_slot(&mut side, &mut acc, def, &mut tr)
            .unwrap_or_else(|e| panic!("run_slot {s}: {e}"));
    }

    // Also emit L49's sampled fold entries (`FSAMPLE`) + exact weight columns (`WCOL`) for the 7 fold slots.
    let kvw = sh.kv_heads * sh.head_dim;
    for (s, v) in &folds {
        let (nm, m, live): (&str, &[i8], usize) = match *s {
            5 => ("Q", ap.wq.as_slice(), sh.width),
            6 => ("K", ap.wk.as_slice(), sh.width),
            7 => ("V", ap.wv.as_slice(), sh.width),
            10 => ("O", ap.wo.as_slice(), v.len()),
            11 => ("G", ff.wg_t.as_slice(), sh.width),
            12 => ("U", ff.wu_t.as_slice(), sh.width),
            _ => ("D", ff.wd_t.as_slice(), sh.hidden),
        };
        let n = v.len();
        let mut idx: Vec<usize> = (0..ENDS.min(n))
            .chain(live.saturating_sub(ENDS)..live.min(n))
            .chain(n.saturating_sub(ENDS)..n)
            .collect();
        idx.sort();
        idx.dedup();
        let vals: Vec<Fp2> = idx.iter().map(|&i| v[i]).collect();
        out.both(&format!("FSAMPLE {s} 0 {} {}", usizes(&idx), f2s(&vals)));
        for &i in &idx {
            let (k, stride, count) = match *s {
                5 => (i, sh.d_pad, sh.q_pad()),
                6 | 7 => (i, sh.d_pad, kvw),
                10 => (i, sh.q_pad(), sh.d_pad),
                11 | 12 => (i * sh.f_pad, 1, sh.f_pad),
                _ => (i * sh.d_pad, 1, sh.d_pad),
            };
            assert!(
                k + (count - 1) * stride < m.len(),
                "slot {s}: weight column outside stored matrix"
            );
            let col: Vec<i8> = (0..count).map(|j| m[k + j * stride]).collect();
            out.full_only(&format!("WCOL {nm} {k} {stride} {count} {}", i8s(&col)));
        }
    }

    out.both(&format!("INPUT {} embedding-rows-of-ids-1-then-1000+37t", sh.tokens));
    out.both(&format!("DONE {n_tabs} {n_entries}"));
    out.flush();
    drop(out);

    assert_eq!(n_tabs, 40, "expected 40 non-fold public tables in slots 0..=4 and 14..=20");
    assert_eq!(
        n_entries, 9_617_408,
        "expected 9,617,408 Fp2 entries across the 40 non-fold public tables"
    );

    let exp_s = t_exp.elapsed().as_secs_f64();
    let total_s = t_total.elapsed().as_secs_f64();
    eprintln!(
        "T-X1 | export complete in {exp_s:.2}s (total {total_s:.2}s): {n_tabs} non-fold public tables, {n_entries} Fp2 entries (+ 7 sampled fold tables)"
    );
    if let Some(ref p) = short_path {
        let (sz, sha) = sha256_file(p);
        eprintln!("T-X1 | SHORT corpus: {sz} bytes, sha256={sha}");
    }
    if let Some(ref p) = full_path {
        let (sz, sha) = sha256_file(p);
        eprintln!("T-X1 | FULL corpus:  {sz} bytes, sha256={sha}");
    }
}
