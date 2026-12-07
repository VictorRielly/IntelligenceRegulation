//! [ZK60-METAL M0/M1, 2026-10-31] The commitment encode-and-hash on the Apple
//! GPU (feature `gpu-metal`, runtime toggle `HL_GPU=1`), for the M3 Ultra Mac
//! Studio. Plan: `docs/zkmatrix-poc/ZK60_METAL_PORT_PLAN.md`.
//!
//! Scope of this rung: zkp-core's `Backend` seam only (`try_commit`,
//! `try_commit_zk`, `try_commit_zk_keyed`). The kernels in
//! `metal_kernels.metal` are compiled from source at first use
//! (`newLibraryWithSource`, so the build needs no Xcode Metal toolchain). Every
//! other device entry point of the CUDA module stays CUDA-only and the prover
//! keeps its CPU bodies for them.
//!
//! DIFFERENTIAL DISCIPLINE: the encoding and the column leaves are exactly the
//! CPU's (canonical Goldilocks values, the same evaluation order, BLAKE3); the
//! store's `fold_rows` / `columns` run the core's own arithmetic on the CPU over
//! the encoding in unified (shared) memory. `tests/zk60_metal_commit.rs`
//! compares every output with the CPU oracle; a decline (`Err`) runs the CPU.

use crate::field::{Fp, Fp2};
use crate::merkle::Digest;
use crate::ntt::NttTables;
use metal::{
    Buffer, CommandQueue, CompileOptions, ComputePipelineState, Device, Library, MTLCommandBufferStatus, MTLResourceOptions, MTLSize,
};
use rayon::prelude::*;
use std::collections::HashMap;
use std::ffi::c_void;
use std::sync::atomic::{AtomicBool, AtomicU32, AtomicU64, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex, OnceLock, RwLock};
use zkp_core::pcs::PcsParams;

const SRC: &str = include_str!("metal_kernels.metal");
const KERNELS: [&str; 26] = [
    "k_ntt_head_pruned",
    "k_hash_chunk",
    "k_hash_merge",
    "k_hash_cols_salted",
    "k_hash_chunk_salted",
    "k_hash_merge_salted",
    "k_fs_test",
    "k_sc_fs_step",
    "k_sc_part_reduce",
    "k_fold_tables_dev",
    "k_fold_tables",
    "k_fold_tables_dev3",
    "k_fold_tables3",
    "k_gather_cols",
    "k_fold_partial",
    "k_fold_reduce",
    "k_gl_probe",
    "k_bitrev_copy",
    "k_ntt_stage",
    "k_scale",
    "k_init_plain_bitrev",
    "k_init_zk_bitrev",
    "k_hash_cols",
    "k_ntt_head",
    "k_ntt_tail",
    "k_fold_rows",
];
/// threadgroup tile of the fused NTT (TILE_LOG in the MSL source)
const TILE_LOG: u32 = 11;

/// [OPT-NEXT-1] Lazily compiled fused RS encoder pipelines; untouched when
/// `HL_METAL_FUSED_RS` is off so startup and failure modes stay unchanged.
struct FusedRsPipes {
    dif_top_1: ComputePipelineState,
    dif_top_2: ComputePipelineState,
    dif_top_3: ComputePipelineState,
    fused_r1: ComputePipelineState,
    fused_r2: ComputePipelineState,
}

/// [Opt 1] Lazily compiled sparse-fold pipelines; untouched when
/// `HL_METAL_SPARSE_FOLD` is off so startup and failure modes stay unchanged.
struct SparseFoldPipes {
    partial: ComputePipelineState,
    reduce: ComputePipelineState,
}

/// [K9] Lazily compiled fast sumcheck-chain pipelines; untouched when
/// `HL_METAL_SC_CHAIN_FAST` is off so startup and failure modes stay unchanged.
struct ScChainFastPipes {
    fs_step_v3: ComputePipelineState,
    fold_dev3_xy: ComputePipelineState,
}

/// [Opt 1, reg8] Lazily compiled register-only (0 B TG memory) G_CHUNK=8
/// sparse-fold pipelines; untouched when `HL_METAL_SPARSE_FOLD_REG8` is off.
struct SparseFoldReg8Pipes {
    partial: ComputePipelineState,
    reduce: ComputePipelineState,
}

struct Ctx {
    device: Device,
    /// compiled kernel library, retained for lazy opt-in pipeline creation
    lib: Library,
    /// the process-wide queue (the default, `HL_METAL_QUEUES=shared`; [A7] the
    /// opt-in `thread` gives each thread its own, `OWN_QUEUE`)
    queue: CommandQueue,
    pipes: HashMap<&'static str, ComputePipelineState>,
    /// [OPT-NEXT-1] lazy fused-RS pipelines (created on first enabled dispatch)
    fused_rs_pipes: OnceLock<Result<FusedRsPipes, String>>,
    /// [Opt 1] lazy sparse-fold pipelines (created on first enabled dispatch)
    sparse_fold_pipes: OnceLock<Result<SparseFoldPipes, String>>,
    /// [K9] lazy fast sumcheck-chain pipelines (created on first enabled dispatch)
    sc_chain_fast_pipes: OnceLock<Result<ScChainFastPipes, String>>,
    /// [Opt 1, reg8] lazy reg8 sparse-fold pipelines (created on first enabled dispatch)
    sparse_fold_reg8_pipes: OnceLock<Result<SparseFoldReg8Pipes, String>>,
    /// (forward, inverse) twiddle buffers per NttTables::max_log
    twiddles: Mutex<HashMap<u32, (Buffer, Buffer)>>,
    /// [M12] the compact head twiddles (forward, inverse) per max_log: the
    /// 1024 powers of the 2048th root the head's 11 stages use, contiguous
    head_tw: Mutex<HashMap<u32, (Buffer, Buffer)>>,
    /// [M3] compiled sumcheck round kernels, one per generated slot polynomial
    sc_pipes: Mutex<HashMap<String, ComputePipelineState>>,
    /// [HOST-FAST-W2 W2-4] structural-keyed sumcheck pipeline cache (`(topo_key, req_sc_fast)`)
    slot_pipe_cache: RwLock<HashMap<(Arc<[u8]>, bool), Arc<CachedSlotPipes>>>,
    /// [HOST-FAST-W2 W2-4] cached `with_host_tail` `per_eval` micro-benchmark per `(topo_key, n_vars)`
    tail_per_eval: RwLock<HashMap<(Arc<[u8]>, usize), f64>>,
}

static CTX: OnceLock<Result<Ctx, String>> = OnceLock::new();

fn ctx() -> Result<&'static Ctx, String> {
    CTX.get_or_init(|| {
        objc::rc::autoreleasepool(|| {
            let device = Device::system_default().ok_or("no Metal device")?;
            let opts = CompileOptions::new();
            let lib = device.new_library_with_source(SRC, &opts).map_err(|e| format!("metal compile: {e}"))?;
            let mut pipes = HashMap::new();
            for k in KERNELS {
                let f = lib.get_function(k, None).map_err(|e| format!("metal function {k}: {e}"))?;
                let p = device.new_compute_pipeline_state_with_function(&f).map_err(|e| format!("metal pipeline {k}: {e}"))?;
                pipes.insert(k, p);
            }
            use metal::foreign_types::ForeignType;
            let queue = device.new_command_queue();
            if queue.as_ptr().is_null() {
                return Err("metal: failed to create command queue".into());
            }
            Ok(Ctx {
                device,
                lib,
                queue,
                pipes,
                fused_rs_pipes: OnceLock::new(),
                sparse_fold_pipes: OnceLock::new(),
                sc_chain_fast_pipes: OnceLock::new(),
                sparse_fold_reg8_pipes: OnceLock::new(),
                twiddles: Mutex::new(HashMap::new()),
                head_tw: Mutex::new(HashMap::new()),
                sc_pipes: Mutex::new(HashMap::new()),
                slot_pipe_cache: RwLock::new(HashMap::new()),
                tail_per_eval: RwLock::new(HashMap::new()),
            })
        })
    })
    .as_ref()
    .map_err(|e| e.clone())
}

fn fused_rs_pipes(c: &Ctx) -> Result<&FusedRsPipes, &String> {
    c.fused_rs_pipes
        .get_or_init(|| {
            objc::rc::autoreleasepool(|| {
                let make = |k: &str| -> Result<ComputePipelineState, String> {
                    let f = c.lib.get_function(k, None).map_err(|e| format!("metal function {k}: {e}"))?;
                    c.device.new_compute_pipeline_state_with_function(&f).map_err(|e| format!("metal pipeline {k}: {e}"))
                };
                Ok(FusedRsPipes {
                    dif_top_1: make("k_inv_dif_top_1")?,
                    dif_top_2: make("k_inv_dif_top_2")?,
                    dif_top_3: make("k_inv_dif_top_3")?,
                    fused_r1: make("k_inv_fwd_fused_r1")?,
                    fused_r2: make("k_inv_fwd_fused_r2")?,
                })
            })
        })
        .as_ref()
}

fn sparse_fold_pipes(c: &Ctx) -> Result<&SparseFoldPipes, &String> {
    c.sparse_fold_pipes
        .get_or_init(|| {
            objc::rc::autoreleasepool(|| {
                let make = |k: &str| -> Result<ComputePipelineState, String> {
                    let f = c.lib.get_function(k, None).map_err(|e| format!("metal function {k}: {e}"))?;
                    c.device.new_compute_pipeline_state_with_function(&f).map_err(|e| format!("metal pipeline {k}: {e}"))
                };
                Ok(SparseFoldPipes {
                    partial: make("k_fold_sparse_partial")?,
                    reduce: make("k_fold_sparse_reduce")?,
                })
            })
        })
        .as_ref()
}

fn sc_chain_fast_pipes(c: &Ctx) -> Result<&ScChainFastPipes, &String> {
    c.sc_chain_fast_pipes
        .get_or_init(|| {
            objc::rc::autoreleasepool(|| {
                let make = |k: &str| -> Result<ComputePipelineState, String> {
                    let f = c.lib.get_function(k, None).map_err(|e| format!("metal function {k}: {e}"))?;
                    c.device.new_compute_pipeline_state_with_function(&f).map_err(|e| format!("metal pipeline {k}: {e}"))
                };
                Ok(ScChainFastPipes {
                    fs_step_v3: make("k_sc_fs_step_v3")?,
                    fold_dev3_xy: make("k_fold_tables_dev3_xy")?,
                })
            })
        })
        .as_ref()
}

fn sparse_fold_reg8_pipes(c: &Ctx) -> Result<&SparseFoldReg8Pipes, &String> {
    c.sparse_fold_reg8_pipes
        .get_or_init(|| {
            objc::rc::autoreleasepool(|| {
                let make = |k: &str| -> Result<ComputePipelineState, String> {
                    let f = c.lib.get_function(k, None).map_err(|e| format!("metal function {k}: {e}"))?;
                    c.device.new_compute_pipeline_state_with_function(&f).map_err(|e| format!("metal pipeline {k}: {e}"))
                };
                Ok(SparseFoldReg8Pipes {
                    partial: make("k_fold_sparse_reg8_partial")?,
                    reduce: make("k_fold_sparse_reg8_reduce")?,
                })
            })
        })
        .as_ref()
}

/// [K9, tests] 0 lets `HL_METAL_SC_CHAIN_FAST=1` decide, 1 forces off, 2 forces on
static SC_CHAIN_FAST_TEST: AtomicUsize = AtomicUsize::new(0);
/// [K9] count of `batched_rounds` dispatches that executed on the fast sumcheck chain
static SC_CHAIN_FAST_BATCHES: AtomicU64 = AtomicU64::new(0);
/// [K9] count of calls where `HL_METAL_SC_CHAIN_FAST=1` was enabled but fell back to the standard chain
static SC_CHAIN_FAST_FALLBACKS: AtomicU64 = AtomicU64::new(0);
static SC_CHAIN_FAST_FALLBACK_LOGGED: AtomicBool = AtomicBool::new(false);

fn record_sc_chain_fast_fallback(reason: &str) {
    SC_CHAIN_FAST_FALLBACKS.fetch_add(1, Ordering::Relaxed);
    if !SC_CHAIN_FAST_FALLBACK_LOGGED.swap(true, Ordering::Relaxed) {
        eprintln!("[ZK60-METAL] HL_METAL_SC_CHAIN_FAST=1 fell back to standard sumcheck chain ({reason})");
    }
}

/// [K9] `HL_METAL_SC_CHAIN_FAST=1` (default OFF): in-kernel SIMD reduction + SoA `part`,
/// `k_sc_fs_step_v3` (zero-array scalar-register BLAKE3 + SIMD-parallel mask/interp),
/// and fused `k_fold_tables_dev3_xy`.
fn sc_chain_fast_on() -> bool {
    match SC_CHAIN_FAST_TEST.load(Ordering::Relaxed) {
        1 => false,
        2 => true,
        _ => {
            static ENV: OnceLock<bool> = OnceLock::new();
            *ENV.get_or_init(|| std::env::var("HL_METAL_SC_CHAIN_FAST").map(|v| v == "1").unwrap_or(false))
        }
    }
}

/// [K9] in-process test override for `HL_METAL_SC_CHAIN_FAST` (`None`: env); returns previous override
pub fn set_sc_chain_fast_for_test(on: Option<bool>) -> Option<bool> {
    let v = match on {
        None => 0,
        Some(false) => 1,
        Some(true) => 2,
    };
    match SC_CHAIN_FAST_TEST.swap(v, Ordering::Relaxed) {
        1 => Some(false),
        2 => Some(true),
        _ => None,
    }
}

/// [K9] whether the fast sumcheck chain is currently active
pub fn sc_chain_fast_for_test() -> bool {
    sc_chain_fast_on()
}

/// [K9] total batched sumchecks executed via the fast sumcheck chain
pub fn sc_chain_fast_batches_for_test() -> u64 {
    SC_CHAIN_FAST_BATCHES.load(Ordering::Relaxed)
}

/// [K9] total sumchecks where `HL_METAL_SC_CHAIN_FAST=1` fell back to the standard chain
pub fn sc_chain_fast_fallbacks_for_test() -> u64 {
    SC_CHAIN_FAST_FALLBACKS.load(Ordering::Relaxed)
}

/// [M4e / K9 M1] requested threadgroup size for sumcheck round kernels (`HL_METAL_SC_TG`, clamped `32..=1024`)
fn sc_tg_env() -> u64 {
    std::env::var("HL_METAL_SC_TG").ok().and_then(|v| v.parse().ok()).unwrap_or(64).clamp(32, 1024)
}

/// [K9] whether a sumcheck of `degree` can use the fast chain (pipelines compiled,
/// `tgw >= 256`, `HL_METAL_SC_TG` a multiple of 32, and 32-lane SIMD execution width
/// matching `simd_shuffle_down` / `>> 5`)
fn sc_chain_fast_ready(c: &Ctx, degree: usize) -> bool {
    if !sc_chain_fast_on() {
        return false;
    }
    if degree == 0 || degree + 1 > FS_MAX_POINTS {
        record_sc_chain_fast_fallback("degree outside 1..=7");
        return false;
    }
    if sc_tg_env() % 32 != 0 {
        record_sc_chain_fast_fallback("HL_METAL_SC_TG not a multiple of 32");
        return false;
    }
    match sc_chain_fast_pipes(c) {
        Ok(p) => {
            if p.fs_step_v3.max_total_threads_per_threadgroup() < 256 {
                record_sc_chain_fast_fallback("k_sc_fs_step_v3 max_total_threads_per_threadgroup < 256");
                return false;
            }
            if p.fs_step_v3.thread_execution_width() != 32 {
                record_sc_chain_fast_fallback("k_sc_fs_step_v3 thread_execution_width != 32");
                return false;
            }
            true
        }
        Err(_) => {
            record_sc_chain_fast_fallback("fast pipeline compile failed");
            false
        }
    }
}

/// [K9] resolve round pipelines and enforce 32-lane SIMD width when `sc_fast` is active
fn sc_pipelines_checked(c: &Ctx, kernel_src: &str, k: usize, degree: usize, sc_fast: bool) -> Result<(ComputePipelineState, ComputePipelineState, bool), String> {
    let (p0, p) = sc_pipelines(c, kernel_src, k, degree, sc_fast)?;
    if sc_fast
        && (p0.thread_execution_width() != 32
            || p.thread_execution_width() != 32
            || p0.max_total_threads_per_threadgroup() < 32
            || p.max_total_threads_per_threadgroup() < 32)
    {
        record_sc_chain_fast_fallback("round pipeline SIMD width != 32 or max_tg < 32");
        let (s0, s) = sc_pipelines(c, kernel_src, k, degree, false)?;
        return Ok((s0, s, false));
    }
    Ok((p0, p, sc_fast))
}

/// `HL_GPU=1` and a Metal device whose kernels compiled.
///
/// FAILS CLOSED under `HL_GPU_REQUIRED=1`: a requested device that does not
/// initialise (no device, a kernel-library compile error) panics here instead
/// of silently routing every call to the CPU. Found 2026-10-31: a compile
/// error left a whole "metal" golden arm on the CPU with REQUIRED set.
pub fn enabled() -> bool {
    if !std::env::var("HL_GPU").map(|v| v == "1").unwrap_or(false) {
        return false;
    }
    match ctx() {
        Ok(_) => true,
        Err(e) => {
            if super::required() {
                panic!("[ZK60-METAL] HL_GPU=1 and HL_GPU_REQUIRED=1 but the Metal device is unavailable: {e}");
            }
            false
        }
    }
}

/// Human-readable state (printed by the CLIs and recorded in run logs).
pub fn label() -> String {
    if !std::env::var("HL_GPU").map(|v| v == "1").unwrap_or(false) {
        return "gpu: off (built with gpu-metal; HL_GPU unset)".to_string();
    }
    match ctx() {
        Ok(c) => format!(
            "gpu: ON (Metal, {}, unified memory, max buffer {} GiB; commitments on the device)",
            c.device.name(),
            c.device.max_buffer_length() >> 30
        ),
        Err(e) => format!("gpu: off (Metal unavailable: {e})"),
    }
}

// --------------------------------------------------------------- statistics

static SECS_COMMIT_NS: AtomicU64 = AtomicU64::new(0);
static N_COMMITS: AtomicU64 = AtomicU64::new(0);
static BYTES_ENCODED: AtomicU64 = AtomicU64::new(0);
static FUSED_RS_CALLS: AtomicU64 = AtomicU64::new(0);
static SPARSE_FOLD_CALLS: AtomicU64 = AtomicU64::new(0);
static SPARSE_FOLD_REG8_CALLS: AtomicU64 = AtomicU64::new(0);
static SPARSE_FOLD_FALLBACKS: AtomicU64 = AtomicU64::new(0);
static SPARSE_FOLD_ERR_LOGGED: AtomicBool = AtomicBool::new(false);
static OPEN_FAST_CALLS: AtomicU64 = AtomicU64::new(0);
static HOST_TILED_GATHER_CALLS: AtomicU64 = AtomicU64::new(0);

/// [Opt 1] Emit a single diagnostic line on the first error-caused sparse-fold fallback
/// (not on expected design declines such as `k > SPARSE_FOLD_MAX_K`).
fn log_sparse_fold_err(where_: &str, err: &str) {
    if !SPARSE_FOLD_ERR_LOGGED.swap(true, Ordering::Relaxed) {
        eprintln!("[ZK60-METAL] sparse-fold first error fallback ({where_}): {err}");
    }
}

/// [OPT-NEXT-1] Total commitments that executed the fused DIF-INTT -> DIT-FWD path (anti-vacuity counter for tests).
pub fn fused_rs_calls_for_test() -> u64 {
    FUSED_RS_CALLS.load(Ordering::Relaxed)
}

/// [Opt 1] Total opening folds that executed the sparse GPU kernel path (anti-vacuity counter for tests).
pub fn sparse_fold_calls_for_test() -> u64 {
    SPARSE_FOLD_CALLS.load(Ordering::Relaxed)
}

/// [Opt 1, reg8] Total opening folds that executed the register-only reg8 sparse GPU kernel path.
pub fn sparse_fold_reg8_calls_for_test() -> u64 {
    SPARSE_FOLD_REG8_CALLS.load(Ordering::Relaxed)
}

/// [Opt 1] Total opening folds that declined/errored on the sparse GPU path and fell back to host.
pub fn sparse_fold_fallbacks_for_test() -> u64 {
    SPARSE_FOLD_FALLBACKS.load(Ordering::Relaxed)
}

/// [OPT-NEXT-2b] Record one `open_zk_fast` fast-path execution (called by `crate::pcs::open_zk_fast`).
pub(crate) fn record_open_fast_call() {
    OPEN_FAST_CALLS.fetch_add(1, Ordering::Relaxed);
}

/// [OPT-NEXT-2b] Total openings that executed the `open_zk_fast` fast path (anti-vacuity counter for tests).
pub fn open_fast_calls_for_test() -> u64 {
    OPEN_FAST_CALLS.load(Ordering::Relaxed)
}

/// [OPT-NEXT-2b] Total calls that executed `gather_columns_host_tiled` (anti-vacuity counter for tests).
pub fn host_tiled_gather_calls_for_test() -> u64 {
    HOST_TILED_GATHER_CALLS.load(Ordering::Relaxed)
}

/// (commitments made on the device, their summed wall seconds, encoded bytes)
pub fn stats() -> (u64, f64, u64) {
    (
        N_COMMITS.load(Ordering::Relaxed),
        SECS_COMMIT_NS.load(Ordering::Relaxed) as f64 * 1e-9,
        BYTES_ENCODED.load(Ordering::Relaxed),
    )
}

// ---------------------------------------------------------------- arguments
// #[repr(C)] mirrors of the MSL structs (same field order, natural alignment).

#[repr(C)]
struct ProbeArgs {
    count: u64,
}
#[repr(C)]
struct CopyRevArgs {
    rows: u64,
    log_n: u32,
    pad0: u32,
}
#[repr(C)]
struct StageArgs {
    rows: u64,
    log_n: u32,
    log_len: u32,
    stride: u64,
}
#[repr(C)]
struct ScaleArgs {
    rows: u64,
    log_n: u32,
    pad0: u32,
    s: u64,
}
#[repr(C)]
struct InitArgs {
    rows: u64,
    log_n: u32,
    log_nn: u32,
    q: u64,
}
#[repr(C)]
struct HeadArgs {
    rows: u64,
    log_n: u32,
    log_src: u32,
    mode: u32,
    max_log: u32,
    q: u64,
    scale: u64,
    apply_scale: u32,
    /// [M12] 1: the head reads the compact twiddles (buffer 6)
    use_hw: u32,
    /// [A27] the head's stages `1..=pow2` multiply by their twiddle as a power of 2
    /// (exponents in buffer 7, [`head_pow2_buffers`]); 0: every stage by `gl_mul`
    pow2: u32,
    /// [A27] 1: two stages per pass (radix 4 in registers, [`ntt_r4_on`])
    r4: u32,
}
#[repr(C)]
struct TailArgs {
    rows: u64,
    log_n: u32,
    max_log: u32,
    scale: u64,
    apply_scale: u32,
    /// [A27] 1: two stages per pass (radix 4 in registers, [`ntt_r4_on`])
    r4: u32,
}
#[repr(C)]
struct DifTopArgs {
    rows: u64,
    log_n: u32,
    max_log: u32,
}
#[repr(C)]
struct FusedRsArgs {
    rows: u64,
    log_n: u32,
    log_nn: u32,
    mode: u32,
    max_log: u32,
    q: u64,
    inv_n: u64,
    use_hw: u32,
    pow2: u32,
}

/// [OPT-NEXT-1] tests: 0 lets `HL_METAL_FUSED_RS=1` decide (default off), 1 forces off, 2 forces on.
static FUSED_RS_TEST: AtomicUsize = AtomicUsize::new(0);

/// **[OPT-NEXT-1] `HL_METAL_FUSED_RS=1`** (default off): fused DIF-INTT -> DIT-FWD
/// zero-gather coset RS encoder for `log_n in 12..=14`, `inv_rate in {2, 4}`, `q <= n`.
/// Computes the exact same canonical Goldilocks words, leaves and openings as the 4-pass path.
fn fused_rs_on() -> bool {
    match FUSED_RS_TEST.load(Ordering::Relaxed) {
        1 => false,
        2 => true,
        _ => {
            static ENV: OnceLock<bool> = OnceLock::new();
            *ENV.get_or_init(|| std::env::var("HL_METAL_FUSED_RS").map(|v| v == "1").unwrap_or(false))
        }
    }
}

/// [OPT-NEXT-1] in-process test override for `HL_METAL_FUSED_RS` (`Some(true)` forces on,
/// `Some(false)` forces off, `None` restores the environment setting); returns the previous override.
pub fn set_fused_rs_for_test(on: Option<bool>) -> Option<bool> {
    let v = match on {
        None => 0,
        Some(false) => 1,
        Some(true) => 2,
    };
    match FUSED_RS_TEST.swap(v, Ordering::Relaxed) {
        1 => Some(false),
        2 => Some(true),
        _ => None,
    }
}

/// [OPT-NEXT-1] whether the fused DIF-INTT -> DIT-FWD RS encoder is currently active.
pub fn fused_rs_for_test() -> bool {
    fused_rs_on()
}

/// [OPT-NEXT-2b] tests: 0 lets env decide (default off), 1 forces off, 2 forces on.
static OPEN_FAST_TEST: AtomicUsize = AtomicUsize::new(0);
static OPEN_SKIP_TABLES_TEST: AtomicUsize = AtomicUsize::new(0);
static OPEN_HOST_GATHER_TEST: AtomicUsize = AtomicUsize::new(0);

fn open_fast_env() -> bool {
    static ENV: OnceLock<bool> = OnceLock::new();
    *ENV.get_or_init(|| std::env::var("HL_METAL_OPEN_FAST").map(|v| v == "1").unwrap_or(false))
}

/// **[OPT-NEXT-2b half 1] `HL_METAL_OPEN_SKIP_TABLES=1`** (or composite `HL_METAL_OPEN_FAST=1`, default off):
/// host-only unread-table skip in `pcs::open_zk_fast` (skips dead `cw` column-weight table allocation and
/// dense per-part `row_w` materialization while keeping whatever column gather `MetalCommit::columns` uses).
pub fn open_skip_tables_on() -> bool {
    match OPEN_SKIP_TABLES_TEST.load(Ordering::Relaxed) {
        1 => false,
        2 => true,
        _ => match OPEN_FAST_TEST.load(Ordering::Relaxed) {
            1 => false,
            2 => true,
            _ => {
                static ENV: OnceLock<bool> = OnceLock::new();
                *ENV.get_or_init(|| {
                    std::env::var("HL_METAL_OPEN_SKIP_TABLES").map(|v| v == "1").unwrap_or(false)
                }) || open_fast_env()
            }
        },
    }
}

/// [OPT-NEXT-2b half 1] in-process test override for `HL_METAL_OPEN_SKIP_TABLES`.
pub fn set_open_skip_tables_for_test(on: Option<bool>) -> Option<bool> {
    let v = match on {
        None => 0,
        Some(false) => 1,
        Some(true) => 2,
    };
    match OPEN_SKIP_TABLES_TEST.swap(v, Ordering::Relaxed) {
        1 => Some(false),
        2 => Some(true),
        _ => None,
    }
}

/// [OPT-NEXT-2b half 1] whether the host-only unread-table skip path is currently active.
pub fn open_skip_tables_for_test() -> bool {
    open_skip_tables_on()
}

/// **[OPT-NEXT-2b half 2] `HL_METAL_OPEN_HOST_GATHER=1`** (or composite `HL_METAL_OPEN_FAST=1`, default off):
/// row-outer tiled host gather (`MetalCommit::columns_host_tiled`) inside `MetalCommit::columns`
/// instead of submitting the `k_gather_cols` Metal command buffer. Because this sits inside
/// `MetalCommit::columns` (`EncodedStore::columns`), when enabled it also covers unswapped
/// `MetalCommit` gathers in `src/zk.rs` and non-hiding `pcs::open`.
pub fn open_host_gather_on() -> bool {
    match OPEN_HOST_GATHER_TEST.load(Ordering::Relaxed) {
        1 => false,
        2 => true,
        _ => match OPEN_FAST_TEST.load(Ordering::Relaxed) {
            1 => false,
            2 => true,
            _ => {
                static ENV: OnceLock<bool> = OnceLock::new();
                *ENV.get_or_init(|| {
                    std::env::var("HL_METAL_OPEN_HOST_GATHER").map(|v| v == "1").unwrap_or(false)
                }) || open_fast_env()
            }
        },
    }
}

/// [OPT-NEXT-2b half 2] in-process test override for `HL_METAL_OPEN_HOST_GATHER`.
pub fn set_open_host_gather_for_test(on: Option<bool>) -> Option<bool> {
    let v = match on {
        None => 0,
        Some(false) => 1,
        Some(true) => 2,
    };
    match OPEN_HOST_GATHER_TEST.swap(v, Ordering::Relaxed) {
        1 => Some(false),
        2 => Some(true),
        _ => None,
    }
}

/// [OPT-NEXT-2b half 2] whether the row-outer tiled host gather path is currently active.
pub fn open_host_gather_for_test() -> bool {
    open_host_gather_on()
}

/// **[OPT-NEXT-2b composite] `HL_METAL_OPEN_FAST=1`** (default off): enables both
/// `HL_METAL_OPEN_SKIP_TABLES` and `HL_METAL_OPEN_HOST_GATHER`.
/// Produces bit-identical `OpeningZk` bytes and `Transcript` state to `zkp_core::pcs::open_zk`.
pub fn open_fast_on() -> bool {
    open_skip_tables_on() && open_host_gather_on()
}

/// [OPT-NEXT-2b] in-process test override for composite `HL_METAL_OPEN_FAST` (`Some(true)` forces both
/// halves on unless individually overridden, `Some(false)` forces both off, `None` restores env).
pub fn set_open_fast_for_test(on: Option<bool>) -> Option<bool> {
    let v = match on {
        None => 0,
        Some(false) => 1,
        Some(true) => 2,
    };
    match OPEN_FAST_TEST.swap(v, Ordering::Relaxed) {
        1 => Some(false),
        2 => Some(true),
        _ => None,
    }
}

/// [OPT-NEXT-2b] whether both `open_zk_fast` halves are currently active.
pub fn open_fast_for_test() -> bool {
    open_fast_on()
}

/// **[A27] `HL_A27_NTT4`** (default on; `0`: one radix-2 stage per pass, as before): the
/// fused NTT's head and tail run stages s and s + 1 in one pass, each thread holding four
/// elements and applying exactly the two radix-2 butterflies each stage applies to them, with
/// the same twiddles: the same words, with half the threadgroup barriers and round trips
/// (`metal_kernels.metal`; the commitment tests compare every leaf, root, column and fold with
/// the CPU). The A27 commitment bench at the classifier's A shape (4577 x 2^14 -> 2^16): the
/// forward head 22.5 -> 19.5 ms, its tail 11.6 -> 9.5 ms (`results/zk60_a27_app_20261107/nb1.log`).
fn ntt_r4_on() -> bool {
    static ON: OnceLock<bool> = OnceLock::new();
    *ON.get_or_init(|| std::env::var("HL_A27_NTT4").map(|v| v != "0").unwrap_or(true))
}

/// **[A28] `HL_A28_PRUNE`** (default on; `0`: the head loads every word and runs its first radix-4
/// pass as A27 did): the encoding's forward transform reads a plain or hiding row zero-padded to
/// 2^log_n words. When all its nonzero words lie below 2^(log_n - 1) (rate 1/4 or lower: the
/// classifier's commitments), every bit-reversed working position whose bit 0 is set holds zero, so
/// stages 1 and 2 (the head's first radix-4 pass) read only the words at positions 4b and 4b + 2 and
/// skip the products and sums of the zeros: the same canonical words (`metal_kernels.metal`,
/// `k_ntt_head`). The zero positions are a function of the shape alone, never of a value. Measured
/// with the A28 bench at the classifier's A shape (`results/zk60_a28_app_20261107`).
fn prune_on() -> bool {
    static ON: OnceLock<bool> = OnceLock::new();
    *ON.get_or_init(|| std::env::var("HL_A28_PRUNE").map(|v| v != "0").unwrap_or(true))
}

/// **[A28] `HL_A28_HASH`** (default on; `0`: `k_hash_cols`, one thread per column, as before): the
/// column leaves in two passes, one thread per (column, 1024-byte chunk) for the chunks' chaining
/// values (36 per column at the classifier's A shape instead of one thread walking all 36), then one
/// thread per column merging them with BLAKE3's chaining-value stack (`k_hash_chunk`,
/// `k_hash_merge`). BLAKE3 is a function: the same leaves (the commitment tests compare every leaf
/// and root with the CPU). The A28 bench at the A shape: 5.47 -> 4.23 ms.
fn hash2_on() -> bool {
    static ON: OnceLock<bool> = OnceLock::new();
    *ON.get_or_init(|| std::env::var("HL_A28_HASH").map(|v| v != "0").unwrap_or(true))
}

/// [A28] the column leaves of `e` (rows x nn) into `leaves`: [`hash2_on`]'s two passes, or
/// `k_hash_cols`. `cvs` is the chunks' chaining-value buffer of the two-pass form (nn x chunks x
/// 32 bytes), required when a column has more than one chunk; a one-chunk column's thread writes
/// its leaf itself (buffer 1 then unread).
fn encode_hash(c: &Ctx, enc: &metal::ComputeCommandEncoderRef, e: &Buffer, leaves: &Buffer, cvs: Option<&Buffer>, args: &HashArgs) {
    let chunks = (args.rows * 8).div_ceil(1024);
    match (chunks == 1).then_some(leaves).or(cvs) {
        Some(cv) if hash2_on() => {
            let p = &c.pipes["k_hash_chunk"];
            enc.set_compute_pipeline_state(p);
            enc.set_buffer(0, Some(e), 0);
            enc.set_buffer(1, Some(cv), 0);
            enc.set_buffer(2, Some(leaves), 0);
            set_args(enc, 3, args);
            let tg = p.max_total_threads_per_threadgroup().min(64).min(args.nn.max(1));
            enc.dispatch_threads(MTLSize::new(args.nn, chunks, 1), MTLSize::new(tg, 1, 1));
            if chunks > 1 {
                enc.set_buffer(0, Some(cv), 0);
                enc.set_buffer(1, Some(leaves), 0);
                set_args(enc, 2, args);
                dispatch_2d(c, enc, "k_hash_merge", args.nn, 1);
            }
        }
        _ => {
            enc.set_buffer(0, Some(e), 0);
            enc.set_buffer(1, Some(leaves), 0);
            set_args(enc, 2, args);
            dispatch_2d(c, enc, "k_hash_cols", args.nn, 1);
        }
    }
}

/// [D109] single-query salted column leaves `H_leaf(salt || col_bytes)` on the device.
fn encode_hash_salted(
    c: &Ctx, enc: &metal::ComputeCommandEncoderRef, e: &Buffer, salts: &Buffer, leaves: &Buffer, cvs: Option<&Buffer>, args: &HashArgs,
) {
    let chunks = (32 + args.rows * 8).div_ceil(1024);
    match (chunks == 1).then_some(leaves).or(cvs) {
        Some(cv) if hash2_on() => {
            let p = &c.pipes["k_hash_chunk_salted"];
            enc.set_compute_pipeline_state(p);
            enc.set_buffer(0, Some(e), 0);
            enc.set_buffer(1, Some(salts), 0);
            enc.set_buffer(2, Some(cv), 0);
            enc.set_buffer(3, Some(leaves), 0);
            set_args(enc, 4, args);
            let tg = p.max_total_threads_per_threadgroup().min(64).min(args.nn.max(1));
            enc.dispatch_threads(MTLSize::new(args.nn, chunks, 1), MTLSize::new(tg, 1, 1));
            if chunks > 1 {
                enc.set_buffer(0, Some(cv), 0);
                enc.set_buffer(1, Some(leaves), 0);
                set_args(enc, 2, args);
                dispatch_2d(c, enc, "k_hash_merge_salted", args.nn, 1);
            }
        }
        _ => {
            enc.set_buffer(0, Some(e), 0);
            enc.set_buffer(1, Some(salts), 0);
            enc.set_buffer(2, Some(leaves), 0);
            set_args(enc, 3, args);
            dispatch_2d(c, enc, "k_hash_cols_salted", args.nn, 1);
        }
    }
}

/// Head input modes (k_ntt_head): a natural-order copy, the plain RS row, the hiding row.
const MODE_COPY: u32 = 0;
const MODE_PLAIN: u32 = 1;
const MODE_ZK: u32 = 2;

/// The fused two-pass transform: HEAD (gather + stages 1..min(log_n, 11)) and,
/// for log_n > 11, TAIL (the remaining stages). `scale` multiplies the final
/// outputs (the inverse's 1/n). `src`, `pads`, `pows` are read by HEAD only.
/// `hw`: the compact head twiddles and, [A27], their stage-1..6 exponents (each
/// such twiddle a power of 2, [`head_pow2_buffers`]).
#[allow(clippy::too_many_arguments)]
fn encode_fused(
    c: &Ctx, enc: &metal::ComputeCommandEncoderRef, src: &Buffer, pads: Option<&Buffer>, pows: Option<&Buffer>, dst: &Buffer,
    tw: &Buffer, hw: Option<(&Buffer, Option<&Buffer>)>, rows: u64, log_n: u32, log_src: u32, mode: u32, q: u64, max_log: u32, scale: Option<u64>,
) {
    let l = log_n.min(TILE_LOG);
    let tile = 1u64 << l;
    // [A28] the first radix-4 pass pruned when every nonzero word of the row (the plain row's 2^log_src
    // coefficients, the hiding row's 2^log_src + q) lies below 2^(log_n - 1): then every working
    // position whose bit 0 is set holds zero ([`prune_on`]; the kernel's PRUNE instance)
    let extent = (1u64 << log_src) + if mode == MODE_ZK { q } else { 0 };
    let prune = prune_on() && ntt_r4_on() && mode != MODE_COPY && l >= 2 && log_n >= 1 && extent <= 1u64 << (log_n - 1);
    let head = &c.pipes[if prune { "k_ntt_head_pruned" } else { "k_ntt_head" }];
    enc.set_compute_pipeline_state(head);
    enc.set_buffer(0, Some(src), 0);
    enc.set_buffer(1, Some(pads.unwrap_or(src)), 0);
    enc.set_buffer(2, Some(pows.unwrap_or(src)), 0);
    enc.set_buffer(3, Some(dst), 0);
    enc.set_buffer(4, Some(tw), 0);
    enc.set_buffer(6, Some(hw.map(|h| h.0).unwrap_or(tw)), 0);
    let hx = hw.and_then(|h| h.1);
    enc.set_buffer(7, Some(hx.unwrap_or(tw)), 0);
    let pow2 = if hx.is_some() { l.min(6) } else { 0 };
    let head_scales = scale.is_some() && log_n <= TILE_LOG;
    set_args(
        enc,
        5,
        &HeadArgs { rows, log_n, log_src, mode, max_log, q, scale: scale.unwrap_or(1), apply_scale: head_scales as u32, use_hw: hw.is_some() as u32, pow2, r4: ntt_r4_on() as u32 },
    );
    // [A27] with two stages per pass a thread holds four elements (the single stage left over,
    // if any, loops twice per thread)
    let per = if ntt_r4_on() { 4 } else { 2 };
    let th = (tile / per).max(1).min(head.max_total_threads_per_threadgroup());
    enc.dispatch_thread_groups(MTLSize::new((1u64 << log_n) / tile, rows, 1), MTLSize::new(th, 1, 1));
    if log_n > TILE_LOG {
        let tail = &c.pipes["k_ntt_tail"];
        enc.set_compute_pipeline_state(tail);
        enc.set_buffer(0, Some(dst), 0);
        enc.set_buffer(1, Some(tw), 0);
        set_args(enc, 2, &TailArgs { rows, log_n, max_log, scale: scale.unwrap_or(1), apply_scale: scale.is_some() as u32, r4: ntt_r4_on() as u32 });
        let th = ((1u64 << TILE_LOG) / per).min(tail.max_total_threads_per_threadgroup());
        enc.dispatch_thread_groups(MTLSize::new(1u64 << (log_n - TILE_LOG), rows, 1), MTLSize::new(th, 1, 1));
    }
}

/// [OPT-NEXT-1] whether the fused DIF-INTT -> DIT-FWD path can serve this geometry;
/// lazily builds the five fused-RS pipelines only when the switch is on.
fn can_encode_fused_rs(c: &Ctx, log_n: u32, log_nn: u32, q: usize) -> Option<&FusedRsPipes> {
    if !fused_rs_on() || !(12..=14).contains(&log_n) {
        return None;
    }
    let rate_log = log_nn.saturating_sub(log_n);
    if rate_log != 1 && rate_log != 2 {
        return None;
    }
    if q > (1usize << log_n) {
        return None;
    }
    let fp = fused_rs_pipes(c).ok()?;
    let fused = if rate_log == 1 { &fp.fused_r1 } else { &fp.fused_r2 };
    (fused.max_total_threads_per_threadgroup() >= 512).then_some(fp)
}

/// [OPT-NEXT-1] 3-pass zero-gather DIF-INTT -> DIT-FWD coset RS encoder:
/// Pass 1 (`k_inv_dif_top_{1,2,3}`), Pass 2 (`k_inv_fwd_fused_r{1,2}`),
/// Pass 3 (existing `k_ntt_tail`, stages 12..=log_nn).
#[allow(clippy::too_many_arguments)]
fn encode_fused_rs(
    c: &Ctx, fp: &FusedRsPipes, enc: &metal::ComputeCommandEncoderRef, d: &Buffer, t: &Buffer, pads: Option<&Buffer>, pows: Option<&Buffer>, e: &Buffer,
    tw_i: &Buffer, tw_f: &Buffer, hw: Option<&(Buffer, Buffer)>, hx: Option<&(Buffer, Buffer)>,
    rows: u64, log_n: u32, log_nn: u32, mode: u32, q: u64, max_log: u32, inv_n: u64,
) {
    let dif_top = match log_n {
        12 => &fp.dif_top_1,
        13 => &fp.dif_top_2,
        14 => &fp.dif_top_3,
        _ => unreachable!("encode_fused_rs: log_n must be in 12..=14"),
    };
    enc.set_buffer(0, Some(d), 0);
    enc.set_buffer(1, Some(t), 0);
    enc.set_buffer(2, Some(tw_i), 0);
    set_args(enc, 3, &DifTopArgs { rows, log_n, max_log });
    dispatch_2d_pipe(enc, dif_top, 1u64 << TILE_LOG, rows);

    let rate_log = log_nn - log_n;
    let fused = if rate_log == 1 { &fp.fused_r1 } else { &fp.fused_r2 };
    enc.set_compute_pipeline_state(fused);
    enc.set_buffer(0, Some(t), 0);
    enc.set_buffer(1, Some(pads.unwrap_or(d)), 0);
    enc.set_buffer(2, Some(pows.unwrap_or(d)), 0);
    enc.set_buffer(3, Some(e), 0);
    enc.set_buffer(4, Some(tw_i), 0);
    enc.set_buffer(5, Some(tw_f), 0);
    enc.set_buffer(6, Some(hw.map(|h| &h.1).unwrap_or(tw_i)), 0);
    enc.set_buffer(7, Some(hw.map(|h| &h.0).unwrap_or(tw_f)), 0);
    enc.set_buffer(8, Some(hx.map(|x| &x.1).unwrap_or(tw_i)), 0);
    enc.set_buffer(9, Some(hx.map(|x| &x.0).unwrap_or(tw_f)), 0);
    let pow2 = if hx.is_some() { 6 } else { 0 };
    set_args(
        enc,
        10,
        &FusedRsArgs { rows, log_n, log_nn, mode, max_log, q, inv_n, use_hw: hw.is_some() as u32, pow2 },
    );
    enc.dispatch_thread_groups(MTLSize::new(1u64 << (log_n - TILE_LOG), rows, 1), MTLSize::new(512, 1, 1));

    let tail = &c.pipes["k_ntt_tail"];
    enc.set_compute_pipeline_state(tail);
    enc.set_buffer(0, Some(e), 0);
    enc.set_buffer(1, Some(tw_f), 0);
    set_args(enc, 2, &TailArgs { rows, log_n: log_nn, max_log, scale: 1, apply_scale: 0, r4: ntt_r4_on() as u32 });
    let per = if ntt_r4_on() { 4 } else { 2 };
    let th = ((1u64 << TILE_LOG) / per).min(tail.max_total_threads_per_threadgroup());
    enc.dispatch_thread_groups(MTLSize::new(1u64 << (log_nn - TILE_LOG), rows, 1), MTLSize::new(th, 1, 1));
}

#[repr(C)]
struct HashArgs {
    rows: u64,
    nn: u64,
    keyed: u32,
    pad0: u32,
    key: [u32; 8],
}

/// [M4f] A shared buffer that goes back to a process-wide pool when dropped.
///
/// **Why.** The first touch of a FRESH shared Metal buffer is slow on this Mac:
/// 74-78 ms to write 973 MB the first time, 5 ms the second (2.4 GB: 0.17-0.20
/// s against 0.011 s; `results/zk60_metal_20261031/README.md`, M4f). A block
/// allocates gigabytes of them (the commitments' data, row and encoded
/// matrices, the zero-checks' tables), and the next block asks for the same
/// sizes again, so reusing them skips that cost.
///
/// **Why it cannot change a byte.** A pooled buffer comes back with its last
/// contents, so every user must write all it later reads: the upload copies
/// every word, the NTT head writes every element of its rows (the padding as
/// explicit zeros), the hash, gather and fold kernels write every output, the
/// sumcheck tables are written whole, and each round's kernel writes the
/// partial of every thread the host then reads. Nothing reads a buffer it has
/// not written; the seeded byte gates and the golden gate hold this.
/// `HL_METAL_POOL=0` turns the pool off; `HL_METAL_POOL_GIB` caps what it keeps
/// (default 48 GiB of the 256).
pub struct PBuf(Option<Buffer>);

impl std::ops::Deref for PBuf {
    type Target = Buffer;
    fn deref(&self) -> &Buffer {
        self.0.as_ref().expect("metal: pooled buffer taken")
    }
}

impl PBuf {
    /// keep the buffer outside the pool (a cache that lives for the process)
    fn keep(mut self) -> Buffer {
        self.0.take().expect("metal: pooled buffer taken")
    }
}

impl Drop for PBuf {
    fn drop(&mut self) {
        if let Some(b) = self.0.take() {
            pool_put(b);
        }
    }
}

/// free buffers and the bytes they hold
static POOL: Mutex<(Vec<Buffer>, u64)> = Mutex::new((Vec::new(), 0));
static POOL_HITS: AtomicU64 = AtomicU64::new(0);
static POOL_MISSES: AtomicU64 = AtomicU64::new(0);

fn pool_on() -> bool {
    static ON: OnceLock<bool> = OnceLock::new();
    *ON.get_or_init(|| std::env::var("HL_METAL_POOL").map(|v| v != "0").unwrap_or(true))
}

fn pool_cap() -> u64 {
    static CAP: OnceLock<u64> = OnceLock::new();
    *CAP.get_or_init(|| std::env::var("HL_METAL_POOL_GIB").ok().and_then(|v| v.parse::<u64>().ok()).unwrap_or(48) << 30)
}

/// the smallest free buffer of at least `bytes` and at most 1.25x that
fn pool_take(bytes: u64) -> Option<Buffer> {
    if !pool_on() {
        return None;
    }
    let mut g = POOL.lock().ok()?;
    let best = g.0.iter().enumerate().filter(|(_, b)| b.length() >= bytes && b.length() <= bytes + bytes / 4).min_by_key(|(_, b)| b.length()).map(|(i, _)| i)?;
    let b = g.0.swap_remove(best);
    g.1 -= b.length();
    Some(b)
}

fn pool_put(b: Buffer) {
    if !pool_on() {
        return;
    }
    let Ok(mut g) = POOL.lock() else { return };
    if g.1 + b.length() <= pool_cap() {
        g.1 += b.length();
        g.0.push(b);
    }
}

/// (pool hits, misses) since the process started (diagnostics)
pub fn pool_stats() -> (u64, u64) {
    (POOL_HITS.load(Ordering::Relaxed), POOL_MISSES.load(Ordering::Relaxed))
}

fn shared_buffer(c: &Ctx, bytes: u64) -> Result<PBuf, String> {
    if bytes == 0 {
        return Err("metal: zero-length buffer".into());
    }
    if bytes > c.device.max_buffer_length() {
        return Err(format!("metal: buffer of {bytes} B exceeds the device maximum {} B", c.device.max_buffer_length()));
    }
    if let Some(b) = pool_take(bytes) {
        POOL_HITS.fetch_add(1, Ordering::Relaxed);
        return Ok(PBuf(Some(b)));
    }
    POOL_MISSES.fetch_add(1, Ordering::Relaxed);
    use metal::foreign_types::ForeignType;
    let b = c.device.new_buffer(bytes, MTLResourceOptions::StorageModeShared);
    if b.as_ptr().is_null() {
        return Err(format!("metal: failed to allocate shared buffer of {bytes} B"));
    }
    Ok(PBuf(Some(b)))
}

fn upload(c: &Ctx, vals: &[Fp]) -> Result<PBuf, String> {
    let buf = shared_buffer(c, (vals.len() * 8) as u64)?;
    // SAFETY: the buffer is at least vals.len() * 8 bytes of shared, CPU-visible
    // memory, not yet used by the GPU, and Fp is repr(transparent) over u64.
    let dst = unsafe { std::slice::from_raw_parts_mut(buf.contents() as *mut u64, vals.len()) };
    // [M4d] large uploads in parallel: the copy of a block's A matrix (600 MB at
    // the Shieldstral shape) also takes the fresh buffer's first-touch faults
    const UPLOAD_PAR_MIN: usize = 1 << 20;
    const UPLOAD_CHUNK: usize = 1 << 17;
    let src: &[u64] = unsafe { std::slice::from_raw_parts(vals.as_ptr() as *const u64, vals.len()) };
    if vals.len() < UPLOAD_PAR_MIN {
        dst.copy_from_slice(src);
    } else {
        dst.par_chunks_mut(UPLOAD_CHUNK).zip(src.par_chunks(UPLOAD_CHUNK)).for_each(|(d, s)| d.copy_from_slice(s));
    }
    Ok(buf)
}

fn as_u64s(buf: &Buffer, len: usize) -> &[u64] {
    // SAFETY: callers pass len <= buffer length / 8; the buffer lives as long as
    // the borrow and the GPU no longer writes it (its command buffer completed).
    unsafe { std::slice::from_raw_parts(buf.contents() as *const u64, len) }
}

fn twiddle_buffers(c: &Ctx, ntt: &NttTables) -> Result<(Buffer, Buffer), String> {
    let mut map = c.twiddles.lock().map_err(|_| "metal: twiddle cache poisoned")?;
    if let Some((f, i)) = map.get(&ntt.max_log) {
        return Ok((f.clone(), i.clone()));
    }
    let (fw, inv) = ntt.twiddle_tables();
    let f = upload(c, fw)?.keep();
    let i = upload(c, inv)?.keep();
    map.insert(ntt.max_log, (f.clone(), i.clone()));
    Ok((f, i))
}

/// **[ZK60-METAL M12]** the head stages' twiddles, compact: `hw[m] =
/// tw[m << (max_log - 11)]` (= omega_2048^m) for m < 1024. Stage s <= 11 of
/// the head reads `tw[k << (max_log - s)]` = `hw[k << (11 - s)]`, the same
/// word, from 8 KB of consecutive words instead of a gather whose stride is
/// 2^(max_log - s) words. `None` when the tables are smaller than a tile or
/// `HL_METAL_HEAD_TW=0`.
fn head_twiddle_buffers(c: &Ctx, ntt: &NttTables) -> Result<Option<(Buffer, Buffer)>, String> {
    static ON: OnceLock<bool> = OnceLock::new();
    if !*ON.get_or_init(|| std::env::var("HL_METAL_HEAD_TW").map(|v| v != "0").unwrap_or(true)) || ntt.max_log < TILE_LOG {
        return Ok(None);
    }
    let mut map = c.head_tw.lock().map_err(|_| "metal: head twiddle cache poisoned")?;
    if let Some((f, i)) = map.get(&ntt.max_log) {
        return Ok(Some((f.clone(), i.clone())));
    }
    let (fw, inv) = ntt.twiddle_tables();
    let sh = ntt.max_log - TILE_LOG;
    let pick = |t: &[Fp]| -> Vec<Fp> { (0..1usize << (TILE_LOG - 1)).map(|m| t[m << sh]).collect() };
    let f = upload(c, &pick(fw))?.keep();
    let i = upload(c, &pick(inv))?.keep();
    map.insert(ntt.max_log, (f.clone(), i.clone()));
    Ok(Some((f, i)))
}

/// **[A27] `HL_A27_NTT`** (default on; `0`: every head stage multiplies by `gl_mul`,
/// as before): the exponents `e` with `hw[32 j] = 2^e mod p` for `j < 32`, forward
/// and inverse, as u32 words (buffer 7 of `k_ntt_head`). Stage `s <= 6` of the head
/// reads `hw[k << (11 - s)]`, a multiple-of-32 index, so its twiddle is a 64th root of
/// unity, and every 64th root of unity of the Goldilocks field is a power of 2 (2 has
/// order 192). The head then multiplies by it with shifts and reductions
/// (`gl_mul_pow2`), the same canonical words. `None` (every stage by `gl_mul`) when
/// the compact table is not in use, the switch is off, or a twiddle is not found
/// among the 192 powers of 2 (it cannot happen; a fallback, never a different word).
fn head_pow2_buffers(c: &Ctx, ntt: &NttTables) -> Result<Option<(Buffer, Buffer)>, String> {
    static ON: OnceLock<bool> = OnceLock::new();
    static CACHE: Mutex<Option<HashMap<u32, Option<(Buffer, Buffer)>>>> = Mutex::new(None);
    if !*ON.get_or_init(|| std::env::var("HL_A27_NTT").map(|v| v != "0").unwrap_or(true)) || ntt.max_log < TILE_LOG {
        return Ok(None);
    }
    if head_twiddle_buffers(c, ntt)?.is_none() {
        return Ok(None);
    }
    let mut g = CACHE.lock().map_err(|_| "metal: pow2 twiddle cache poisoned")?;
    let map = g.get_or_insert_with(HashMap::new);
    if let Some(v) = map.get(&ntt.max_log) {
        return Ok(v.clone());
    }
    // 2^e mod p for e < 192
    let mut pow: HashMap<u64, u32> = HashMap::new();
    let mut x = Fp::ONE;
    for e in 0..192u32 {
        pow.insert(x.0, e);
        x = x.add(x);
    }
    let (fw, inv) = ntt.twiddle_tables();
    let sh = ntt.max_log - TILE_LOG;
    let exps = |t: &[Fp]| -> Option<Vec<u32>> { (0..32usize).map(|j| pow.get(&t[(32 * j) << sh].0).copied()).collect() };
    let made = match (exps(fw), exps(inv)) {
        (Some(f), Some(i)) => {
            let up = |v: &[u32]| -> Result<Buffer, String> {
                use metal::foreign_types::ForeignType;
                let b = c.device.new_buffer((v.len() * 4) as u64, MTLResourceOptions::StorageModeShared);
                if b.as_ptr().is_null() {
                    return Err("metal: failed to allocate pow2 twiddle buffer".into());
                }
                // SAFETY: a fresh shared buffer of v.len() u32 words, not yet used by the GPU
                unsafe { std::ptr::copy_nonoverlapping(v.as_ptr(), b.contents() as *mut u32, v.len()) };
                Ok(b)
            };
            Some((up(&f)?, up(&i)?))
        }
        _ => None,
    };
    map.insert(ntt.max_log, made.clone());
    Ok(made)
}

/// **[M6, tests] one device Fiat-Shamir round step** (`k_fs_test`), from a
/// transcript `state` and squeeze `counter`: `absorb_fp2(b"sc-round", vals)`
/// then `challenge_fp2()`. Returns the new state and the challenge.
#[cfg(test)]
pub fn fs_round_for_test(state: [u8; 32], key: Option<[u8; 32]>, counter: u64, vals: &[Fp2]) -> Result<([u8; 32], Fp2), String> {
    #[repr(C)]
    struct FsTestArgs {
        n: u32,
        keyed: u32,
        counter: u64,
    }
    if vals.is_empty() || vals.len() > 8 {
        return Err("metal fs test: 1..=8 round values".into());
    }
    let c = ctx()?;
    let words = |b: &[u8; 32]| -> Vec<u32> { (0..8).map(|i| u32::from_le_bytes([b[4 * i], b[4 * i + 1], b[4 * i + 2], b[4 * i + 3]])).collect() };
    let put_u32 = |v: &[u32]| -> Result<PBuf, String> {
        let buf = shared_buffer(c, (v.len() * 4) as u64)?;
        // SAFETY: v.len() * 4 bytes of shared memory owned here
        unsafe { std::slice::from_raw_parts_mut(buf.contents() as *mut u32, v.len()) }.copy_from_slice(v);
        Ok(buf)
    };
    let st = put_u32(&words(&state))?;
    let kb = put_u32(&words(&key.unwrap_or([0u8; 32])))?;
    let flat: Vec<Fp> = vals.iter().flat_map(|x| [x.c0, x.c1]).collect();
    let vb = upload(c, &flat)?;
    let out = shared_buffer(c, 10 * 8)?;
    run(c, |enc| {
        enc.set_buffer(0, Some(&st), 0);
        enc.set_buffer(1, Some(&kb), 0);
        enc.set_buffer(2, Some(&vb), 0);
        enc.set_buffer(3, Some(&out), 0);
        set_args(enc, 4, &FsTestArgs { n: vals.len() as u32, keyed: key.is_some() as u32, counter });
        dispatch_2d(c, enc, "k_fs_test", 1, 1);
        Ok(())
    })?;
    // SAFETY: 10 words, completed command buffer
    let o = unsafe { std::slice::from_raw_parts(out.contents() as *const u64, 10) };
    let mut st_out = [0u8; 32];
    for i in 0..8 {
        st_out[4 * i..4 * i + 4].copy_from_slice(&(o[i] as u32).to_le_bytes());
    }
    Ok((st_out, Fp2::new(Fp::new(o[8]), Fp::new(o[9]))))
}

/// **[M6, probe] what a device round's fixed cost is made of.** `n` rounds of
/// a one-thread `k_fs_test` dispatch, optionally followed by a fold of
/// `fold_half` pairs over 3 tables: [0] each round in its own command buffer,
/// waited (today's shape); [1] all rounds in one command buffer. [2]/[3] the
/// same with the fold. Seconds; diagnostics only, values are not checked.
#[cfg(test)]
pub fn dispatch_overhead_probe(n: usize, fold_half: usize) -> Result<[f64; 4], String> {
    #[repr(C)]
    struct FsTestArgs {
        n: u32,
        keyed: u32,
        counter: u64,
    }
    let c = ctx()?;
    let st = shared_buffer(c, 32)?;
    let kb = shared_buffer(c, 32)?;
    let vb = shared_buffer(c, 16 * 8)?;
    let out = shared_buffer(c, 10 * 8)?;
    let cap = (2 * fold_half).max(2);
    let tabs = shared_buffer(c, (3 * cap * 16) as u64)?;
    let one = |enc: &metal::ComputeCommandEncoderRef, i: usize, fold: bool| {
        enc.set_buffer(0, Some(&st), 0);
        enc.set_buffer(1, Some(&kb), 0);
        enc.set_buffer(2, Some(&vb), 0);
        enc.set_buffer(3, Some(&out), 0);
        set_args(enc, 4, &FsTestArgs { n: 4, keyed: 1, counter: i as u64 });
        dispatch_2d(c, enc, "k_fs_test", 1, 1);
        if fold {
            enc.set_buffer(0, Some(&tabs), 0);
            set_args(enc, 1, &FoldTabArgs { half: fold_half as u64, cap: cap as u64, k: 3, r0: 3, r1: 5 });
            dispatch_2d(c, enc, "k_fold_tables", fold_half as u64, 3);
        }
    };
    let mut t = [0f64; 4];
    for (slot, fold) in [(0usize, false), (2, true)] {
        // warm the pipelines once
        objc::rc::autoreleasepool(|| run(c, |enc| { one(enc, 0, fold); Ok(()) }))?;
        let t0 = std::time::Instant::now();
        for i in 0..n {
            objc::rc::autoreleasepool(|| run(c, |enc| { one(enc, i, fold); Ok(()) }))?;
        }
        t[slot] = t0.elapsed().as_secs_f64();
        let t0 = std::time::Instant::now();
        objc::rc::autoreleasepool(|| {
            run(c, |enc| {
                for i in 0..n {
                    one(enc, i, fold);
                }
                Ok(())
            })
        })?;
        t[slot + 1] = t0.elapsed().as_secs_f64();
    }
    Ok(t)
}

/// **[M11, bench] Goldilocks multiply throughput on the device.** Compiles
/// `gl_header()` + `variant` (which must define `inline ulong vmul(ulong a,
/// ulong b)`), runs `threads` threads of an `iters`-long chain `x = vmul(x, y)
/// + x` (a dependent chain, as a butterfly's), and returns (seconds, outputs).
/// Two variants that compute the same field product return equal outputs.
#[cfg(test)]
pub fn mul_bench_for_test(variant: &str, threads: usize, iters: u32) -> Result<(f64, Vec<u64>), String> {
    let c = ctx()?;
    let src = format!(
        "{}\n{variant}\nkernel void k_mul_bench(device ulong *buf [[buffer(0)]], constant uint &iters [[buffer(1)]], uint tid [[thread_position_in_grid]]) {{\n    ulong x = buf[2 * tid], y = buf[2 * tid + 1];\n    for (uint i = 0; i < iters; i++) {{ x = gl_add(vmul(x, y), x); y = gl_add(y, 1UL); }}\n    buf[2 * tid] = x;\n}}\n",
        gl_header()
    );
    let lib = c.device.new_library_with_source(&src, &CompileOptions::new()).map_err(|e| format!("bench compile: {e}"))?;
    let f = lib.get_function("k_mul_bench", None).map_err(|e| format!("bench function: {e}"))?;
    let pipe = c.device.new_compute_pipeline_state_with_function(&f).map_err(|e| format!("bench pipeline: {e}"))?;
    let vals: Vec<Fp> = (0..2 * threads as u64).map(|i| Fp::new(i.wrapping_mul(0x9E37_79B9_7F4A_7C15) ^ (i << 7))).collect();
    let buf = upload(c, &vals)?;
    let tg = pipe.max_total_threads_per_threadgroup().min(256);
    let t = std::time::Instant::now();
    run(c, |enc| {
        enc.set_compute_pipeline_state(&pipe);
        enc.set_buffer(0, Some(&buf), 0);
        enc.set_bytes(1, 4, &iters as *const u32 as *const c_void);
        enc.dispatch_threads(MTLSize::new(threads as u64, 1, 1), MTLSize::new(tg, 1, 1));
        Ok(())
    })?;
    let secs = t.elapsed().as_secs_f64();
    let o = as_u64s(&buf, 2 * threads);
    Ok((secs, (0..threads).map(|i| o[2 * i]).collect()))
}

/// **[M18, bench] any arithmetic chain on the device.** Compiles `gl_header()`
/// + `SC_PRELUDE` + `src`, which must define `kernel void k_bench(device ulong
/// *buf [[buffer(0)]], constant uint &iters [[buffer(1)]], uint tid
/// [[thread_position_in_grid]])` using `buf[4 tid .. 4 tid + 4)`; returns
/// (seconds, the buffer after the run). `init` fills the buffer (4 words per
/// thread).
#[cfg(test)]
pub fn src_bench_for_test(src: &str, threads: usize, iters: u32, init: &[u64]) -> Result<(f64, Vec<u64>), String> {
    let c = ctx()?;
    if init.len() != 4 * threads {
        return Err("bench: 4 words per thread".into());
    }
    let full = format!("{}{SC_PRELUDE}\n{src}\n", gl_header());
    let lib = c.device.new_library_with_source(&full, &CompileOptions::new()).map_err(|e| format!("bench compile: {e}"))?;
    let f = lib.get_function("k_bench", None).map_err(|e| format!("bench function: {e}"))?;
    let pipe = c.device.new_compute_pipeline_state_with_function(&f).map_err(|e| format!("bench pipeline: {e}"))?;
    let buf = upload(c, &init.iter().map(|&w| Fp(w)).collect::<Vec<Fp>>())?;
    let tg = pipe.max_total_threads_per_threadgroup().min(256);
    let t = std::time::Instant::now();
    run(c, |enc| {
        enc.set_compute_pipeline_state(&pipe);
        enc.set_buffer(0, Some(&buf), 0);
        enc.set_bytes(1, 4, &iters as *const u32 as *const c_void);
        enc.dispatch_threads(MTLSize::new(threads as u64, 1, 1), MTLSize::new(tg, 1, 1));
        Ok(())
    })?;
    let secs = t.elapsed().as_secs_f64();
    Ok((secs, as_u64s(&buf, 4 * threads).to_vec()))
}

/// One command buffer, one serial compute encoder (each dispatch sees the
/// previous one's writes); `encode` records the dispatches.
fn run(c: &Ctx, encode: impl FnOnce(&metal::ComputeCommandEncoderRef) -> Result<(), String>) -> Result<(), String> {
    run_tagged(c, "other", encode)
}

#[cfg(test)]
#[derive(Clone, Copy, Debug)]
struct CbErrSpec {
    /// If `Some(t)`, fire only when `tag == t`; if `None`, fire on any tag.
    tag: Option<&'static str>,
    /// Number of matching command buffers to skip before firing.
    skip: usize,
    /// Remaining errors to inject (`1` = one-shot).
    remaining: usize,
}

#[cfg(test)]
thread_local! {
    static INJECT_CB_ERR: std::cell::Cell<Option<CbErrSpec>> = const { std::cell::Cell::new(None) };
    static INJECT_M6_CORRUPT: std::cell::Cell<u8> = const { std::cell::Cell::new(0) };
}

#[cfg(test)]
fn take_injected_cb_err(tag: &'static str) -> Option<String> {
    INJECT_CB_ERR.with(|cell| {
        let mut spec = cell.get()?;
        if spec.tag.is_some_and(|t| t != tag) {
            return None;
        }
        if spec.skip > 0 {
            spec.skip -= 1;
            cell.set(Some(spec));
            return None;
        }
        if spec.remaining == 0 {
            cell.set(None);
            return None;
        }
        spec.remaining -= 1;
        if spec.remaining == 0 {
            cell.set(None);
        } else {
            cell.set(Some(spec));
        }
        Some(format!("metal: injected command buffer Error on tag '{tag}'"))
    })
}

/// Thread-local RAII guard for injecting a Metal command buffer error in tests.
/// Restores the previous state on drop (including unwind).
#[cfg(test)]
pub struct CbErrGuard {
    prev: Option<CbErrSpec>,
}

#[cfg(test)]
impl CbErrGuard {
    /// Arm a one-shot CB error on the (`skip + 1`)-th CB matching `tag` (`None` = any tag).
    pub fn arm(tag: Option<&'static str>, skip: usize) -> Self {
        let prev = INJECT_CB_ERR.with(|c| c.replace(Some(CbErrSpec { tag, skip, remaining: 1 })));
        Self { prev }
    }
}

#[cfg(test)]
impl Drop for CbErrGuard {
    fn drop(&mut self) {
        INJECT_CB_ERR.with(|c| c.set(self.prev));
    }
}

/// Thread-local RAII guard for injecting an M6 replay mismatch in tests.
/// `mode == 1`: corrupt `dev_sums[*][1]`; `mode == 2`: corrupt `dev_r[0]`.
#[cfg(test)]
pub struct M6CorruptGuard {
    prev: u8,
}

#[cfg(test)]
impl M6CorruptGuard {
    pub fn arm(mode: u8) -> Self {
        let prev = INJECT_M6_CORRUPT.with(|c| c.replace(mode));
        Self { prev }
    }
}

#[cfg(test)]
impl Drop for M6CorruptGuard {
    fn drop(&mut self) {
        INJECT_M6_CORRUPT.with(|c| c.set(self.prev));
    }
}

/// [`run`], with a call-site tag for the [A7] timeline. The command buffer goes
/// to this thread's queue ([`Ctx::with_queue`]) and is waited for before
/// the call returns, as before: every later command buffer, on any queue, is
/// committed after this one completed, so the queue it ran on cannot reorder
/// any read against any write.
fn run_tagged(c: &Ctx, tag: &'static str, encode: impl FnOnce(&metal::ComputeCommandEncoderRef) -> Result<(), String>) -> Result<(), String> {
    let tl = tl_on();
    let begin = if tl { host_time_s() } else { 0.0 };
    c.with_queue(|queue, qi| {
        let cb = queue.new_command_buffer();
        let enc = cb.new_compute_command_encoder();
        let r = encode(enc);
        enc.end_encoding();
        r?;
        let committed = if tl { host_time_s() } else { 0.0 };
        cb.commit();
        wait_done(cb);
        let status = cb.status();
        if tl {
            tl_record(cb, tag, qi, begin, committed);
        }
        #[cfg(test)]
        if let Some(err) = take_injected_cb_err(tag) {
            reset_own_queue();
            return Err(err);
        }
        match status {
            MTLCommandBufferStatus::Completed => Ok(()),
            s => {
                reset_own_queue();
                Err(format!("metal: command buffer ended {s:?}"))
            }
        }
    })
}

// ------------------------------------------- [A7] queues and GPU timestamps
//
// (`docs/zkmatrix-poc/ZK60_EFFICIENCY_PLAN_20261105.md`, item A7; H121;
// `results/zk60_effplan_20261105/a7/README.md`.)
//
// QUEUES. `HL_METAL_QUEUES=shared` (the default) keeps the one process-wide queue
// every proof thread shares; `thread` (opt-in, [`DEFAULT_QUEUES`] says why) gives
// every thread its own queue, made at its first command buffer and released when the thread ends (a
// fork run's workers are fresh threads, so each fork worker has a queue of its
// own; the witness products keep their own queue, A4). No byte can
// move: every command buffer is still waited for by the thread that made it
// before that thread goes on (`run_tagged`), so nothing ever runs ahead of a
// write it reads, whichever queue carries it; the queue only decides which
// waiting command buffers the GPU may run side by side.
//
// TIMESTAMPS. Diagnostic only: while the timeline is on (tests:
// `gpu_timeline_start` .. `gpu_timeline_take`), each completed command buffer's
// `GPUStartTime` / `GPUEndTime` (host time, seconds) is kept with its thread,
// queue, call-site tag and the host times it was begun, committed and seen
// complete. Reading them after completion changes nothing the GPU computed; off,
// the cost is one relaxed load per command buffer. No value is read or kept.

/// [A7] queue modes: one shared queue, or one queue per thread
const Q_SHARED: usize = 1;
const Q_THREAD: usize = 2;
/// [A7] the mode when `HL_METAL_QUEUES` is unset: the one shared queue, as before
/// A7. Per-thread queues change the GPU's picture (W16R2 8B T128, 32 blocks, N = 6:
/// up to six command buffers at once instead of three, a finished one seen complete
/// 0.2 ms late instead of 1.7) but not the D55 wall. Interleaved in one process with
/// the arm order run both ways (the second arm of a pass ran about 4.5% faster
/// either way): the proof-only fork run about +1.4%, the 4-request stream's steady
/// state about -2.7% (`results/zk60_effplan_20261105/a7/README.md`). So they stay
/// an opt-in (`HL_METAL_QUEUES=thread`).
const DEFAULT_QUEUES: usize = Q_SHARED;
/// 0 until read from the environment (or set by a test)
static QUEUES: AtomicUsize = AtomicUsize::new(0);

#[cfg(test)]
thread_local! {
    static QUEUES_TL: std::cell::Cell<Option<usize>> = const { std::cell::Cell::new(None) };
}

/// [A7] `HL_METAL_QUEUES`: `shared` (or `1`) or `thread`; anything else, the default
fn queue_mode() -> usize {
    #[cfg(test)]
    if let Some(m) = QUEUES_TL.with(|c| c.get()) {
        return m;
    }
    match QUEUES.load(Ordering::Relaxed) {
        0 => {
            let m = match std::env::var("HL_METAL_QUEUES").as_deref() {
                Ok("shared") | Ok("1") => Q_SHARED,
                Ok("thread") => Q_THREAD,
                _ => DEFAULT_QUEUES,
            };
            QUEUES.store(m, Ordering::Relaxed);
            m
        }
        m => m,
    }
}

/// tests: from now on every thread gets its own queue (`per_thread`) or all share
/// one; returns whether they had their own before. Changes no byte (see above).
#[cfg(test)]
pub fn set_queues_for_test(per_thread: bool) -> bool {
    let before = queue_mode() == Q_THREAD;
    QUEUES.store(if per_thread { Q_THREAD } else { Q_SHARED }, Ordering::Relaxed);
    before
}

/// tests: the queue mode in force, `shared` or `thread`
#[cfg(test)]
pub fn queues_for_test() -> &'static str {
    if queue_mode() == Q_THREAD {
        "thread"
    } else {
        "shared"
    }
}

/// this thread's serial number, from 0 in the order threads first ask
fn thread_serial() -> u32 {
    static NEXT: AtomicU32 = AtomicU32::new(0);
    thread_local! {
        static ME: u32 = NEXT.fetch_add(1, Ordering::Relaxed);
    }
    ME.with(|m| *m)
}

thread_local! {
    /// [A7] this thread's own queue (`HL_METAL_QUEUES=thread`), made at its first
    /// command buffer, released when the thread ends or dropped via [`reset_own_queue`]
    /// on any non-`Completed` CB status; `None` while uninitialized/reset (or if
    /// Metal refused queue creation, in which case `with_queue` uses the shared queue).
    static OWN_QUEUE: std::cell::RefCell<Option<CommandQueue>> = const { std::cell::RefCell::new(None) };
}

/// Drop this thread's Metal command queue so the next GPU call allocates a fresh
/// queue instead of reusing a queue that suffered a command buffer error/hang.
fn reset_own_queue() {
    OWN_QUEUE.with(|q| {
        q.borrow_mut().take();
    });
}

#[cfg(test)]
fn own_queue_ptr() -> Option<usize> {
    use metal::foreign_types::ForeignType;
    OWN_QUEUE.with(|q| q.borrow().as_ref().map(|cq| cq.as_ptr() as usize))
}

impl Ctx {
    /// run `f` on the queue this thread's command buffers go to, with its number
    /// for the timeline (0: the shared queue; 1 + the thread's serial: its own)
    fn with_queue<R>(&self, f: impl FnOnce(&CommandQueue, u32) -> R) -> R {
        if queue_mode() != Q_THREAD {
            return f(&self.queue, 0);
        }
        // Clone the handle and release the `RefCell` borrow BEFORE calling `f`
        // so `f` may safely call `reset_own_queue()` on CB error without a
        // re-entrant `BorrowMutError`.
        let own: Option<CommandQueue> = OWN_QUEUE.with(|q| {
            let mut slot = q.borrow_mut();
            if slot.is_none() {
                use metal::foreign_types::ForeignType;
                let made = objc::rc::autoreleasepool(|| self.device.new_command_queue());
                if !made.as_ptr().is_null() {
                    *slot = Some(made);
                }
            }
            slot.clone()
        });
        match own {
            Some(ref own) => f(own, thread_serial() + 1),
            None => f(&self.queue, 0),
        }
    }
}

/// [A7] the mach host clock in seconds, the clock of a command buffer's
/// `GPUStartTime` / `GPUEndTime` (`CACurrentMediaTime`'s)
pub fn host_time_s() -> f64 {
    #[repr(C)]
    struct Timebase {
        numer: u32,
        denom: u32,
    }
    extern "C" {
        fn mach_absolute_time() -> u64;
        fn mach_timebase_info(info: *mut Timebase) -> i32;
    }
    static SCALE: OnceLock<f64> = OnceLock::new();
    let s = *SCALE.get_or_init(|| {
        let mut tb = Timebase { numer: 0, denom: 0 };
        // SAFETY: writes the two fields of `tb`
        if unsafe { mach_timebase_info(&mut tb) } == 0 && tb.denom != 0 {
            tb.numer as f64 / tb.denom as f64 * 1e-9
        } else {
            1e-9
        }
    });
    // SAFETY: no preconditions
    let ticks = unsafe { mach_absolute_time() };
    ticks as f64 * s
}

/// a completed command buffer's (GPUStartTime, GPUEndTime), host seconds; a
/// failed message reads as zero
fn gpu_times(cb: &metal::CommandBufferRef) -> (f64, f64) {
    use objc::Message;
    // SAFETY: two CFTimeInterval (f64) getters of a completed command buffer
    unsafe {
        let t0: f64 = cb.send_message(objc::runtime::Sel::register("GPUStartTime"), ()).unwrap_or(0.0);
        let t1: f64 = cb.send_message(objc::runtime::Sel::register("GPUEndTime"), ()).unwrap_or(0.0);
        (t0, t1)
    }
}

/// [A7] one completed command buffer on the timeline (host seconds throughout)
#[derive(Clone, Copy, Debug)]
pub struct CbSpan {
    /// the call site (`commit`, `batch`, `round`, `fold`, `gather`, `wprod`, ...)
    pub tag: &'static str,
    /// [`thread_serial`] of the thread that made and waited for it
    pub thread: u32,
    /// 0: the shared queue; 1..: a per-thread queue; 99: the witness queue
    pub queue: u32,
    /// the host began encoding it
    pub begin: f64,
    /// the host committed it
    pub committed: f64,
    pub gpu_start: f64,
    pub gpu_end: f64,
    /// the waiting thread saw it complete
    pub done: f64,
}

static TL_ON: AtomicBool = AtomicBool::new(false);
static TL: Mutex<Vec<CbSpan>> = Mutex::new(Vec::new());

/// whether a completed command buffer is recorded (the tests' timeline or the
/// [A27] trace); off, one relaxed load and one `OnceLock` read per command buffer
fn tl_on() -> bool {
    TL_ON.load(Ordering::Relaxed) || trace_on()
}

fn tl_record(cb: &metal::CommandBufferRef, tag: &'static str, queue: u32, begin: f64, committed: f64) {
    let done = host_time_s();
    let (gpu_start, gpu_end) = gpu_times(cb);
    if TL_ON.load(Ordering::Relaxed) {
        if let Ok(mut g) = TL.lock() {
            g.push(CbSpan { tag, thread: thread_serial(), queue, begin, committed, gpu_start, gpu_end, done });
        }
    }
    trace_write(tag, queue, begin, committed, gpu_start, gpu_end, done);
}

// ------------------------------------- [A27] the GPU trace in any build (diagnostic)
//
// `HL_A27_GPU_TRACE=<path prefix>`: every completed command buffer of this
// process is appended to `<prefix>.<pid>.tsv` as one line: its call-site tag, a
// shape detail (a slot's label, table count and size, degree, rounds; a
// commitment's rows and widths), the thread and queue, and the host times it was
// begun, committed and seen complete with its GPUStartTime / GPUEndTime. Read
// only after the command buffer completed; nothing the GPU computed is read, and
// the detail names shapes only (functions of the public profile), never a value.
// Unset (the default), nothing is formatted or written.

static TRACE: OnceLock<Option<Mutex<(std::fs::File, String, f64)>>> = OnceLock::new();

fn trace_cell() -> &'static Option<Mutex<(std::fs::File, String, f64)>> {
    TRACE.get_or_init(|| {
        let prefix = std::env::var("HL_A27_GPU_TRACE").ok().filter(|p| !p.is_empty())?;
        let path = format!("{prefix}.{}.tsv", std::process::id());
        let f = std::fs::OpenOptions::new().create(true).append(true).open(&path).ok()?;
        extern "C" fn flush_at_exit() {
            trace_flush();
        }
        extern "C" {
            fn atexit(cb: extern "C" fn()) -> i32;
        }
        // SAFETY: registers a plain function with no arguments
        unsafe {
            atexit(flush_at_exit);
        }
        Some(Mutex::new((f, String::from("tag\tdetail\tthread\tqueue\tbegin\tcommitted\tgpu_start\tgpu_end\tdone\n"), 0.0)))
    })
}

pub fn trace_on() -> bool {
    trace_cell().is_some()
}

thread_local! {
    /// [A27] the shape detail of this thread's next recorded command buffer
    static TRACE_DETAIL: std::cell::RefCell<String> = const { std::cell::RefCell::new(String::new()) };
}

/// [A27] the shape detail for this thread's next command buffer (formatted only
/// while the trace is on)
fn trace_detail(f: impl FnOnce() -> String) {
    if trace_on() {
        let s = f();
        TRACE_DETAIL.with(|d| *d.borrow_mut() = s);
    }
}

/// [A27] write the trace's buffered lines (also at exit)
pub fn trace_flush() {
    use std::io::Write;
    if let Some(m) = trace_cell() {
        if let Ok(mut g) = m.lock() {
            let (f, buf, _) = &mut *g;
            let _ = f.write_all(buf.as_bytes());
            let _ = f.flush();
            buf.clear();
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn trace_write(tag: &'static str, queue: u32, begin: f64, committed: f64, gpu_start: f64, gpu_end: f64, done: f64) {
    use std::fmt::Write as _;
    use std::io::Write as _;
    let Some(m) = trace_cell() else { return };
    let detail = TRACE_DETAIL.with(|d| std::mem::take(&mut *d.borrow_mut()));
    let th = thread_serial();
    if let Ok(mut g) = m.lock() {
        let (f, buf, last) = &mut *g;
        let _ = writeln!(buf, "{tag}\t{detail}\t{th}\t{queue}\t{begin:.7}\t{committed:.7}\t{gpu_start:.7}\t{gpu_end:.7}\t{done:.7}");
        if buf.len() > 1 << 16 || done - *last > 1.0 {
            let _ = f.write_all(buf.as_bytes());
            buf.clear();
            *last = done;
        }
    }
}

/// tests: clear the timeline and start recording; returns the host time now
#[cfg(test)]
pub fn gpu_timeline_start() -> f64 {
    if let Ok(mut g) = TL.lock() {
        g.clear();
    }
    TL_ON.store(true, Ordering::SeqCst);
    host_time_s()
}

/// tests: stop recording and take what was recorded
#[cfg(test)]
pub fn gpu_timeline_take() -> Vec<CbSpan> {
    TL_ON.store(false, Ordering::SeqCst);
    TL.lock().map(|mut g| std::mem::take(&mut *g)).unwrap_or_default()
}

/// **[A7] what the GPU did over the host-time window `[a, b]`**: the time at
/// least one command buffer was executing (busy) against the window, the idle
/// gaps between, how many ran at once, and per call site, thread and queue the
/// command buffers' GPU time, their wait from commit to the GPU's start, and the
/// host's time between them. Every interval is clipped to the window.
#[cfg(test)]
pub fn gpu_timeline_report(spans: &[CbSpan], a: f64, b: f64) -> String {
    use std::fmt::Write;
    let wall = (b - a).max(0.0);
    let inw: Vec<&CbSpan> = spans.iter().filter(|s| s.gpu_end > a && s.gpu_start < b && s.gpu_end >= s.gpu_start && s.gpu_start > 0.0).collect();
    let clip = |s: &CbSpan| (s.gpu_start.max(a), s.gpu_end.min(b));
    // sweep: busy (>= 1 executing), time at >= 2, and the idle gaps
    let mut ev: Vec<(f64, i32)> = inw
        .iter()
        .flat_map(|s| {
            let (x, y) = clip(*s);
            [(x, 1), (y, -1)]
        })
        .collect();
    ev.sort_by(|p, q| p.0.partial_cmp(&q.0).unwrap().then(q.1.cmp(&p.1)));
    let (mut busy, mut multi, mut depth, mut last) = (0.0f64, 0.0f64, 0i32, a);
    let mut gaps: Vec<f64> = Vec::new();
    let mut depth_time = [0.0f64; 8];
    for &(t, d) in &ev {
        let dt = t - last;
        if depth == 0 {
            if dt > 0.0 {
                gaps.push(dt);
            }
        } else {
            busy += dt;
            if depth >= 2 {
                multi += dt;
            }
        }
        depth_time[(depth.max(0) as usize).min(7)] += dt;
        depth += d;
        last = t;
    }
    if b > last {
        gaps.push(b - last);
        depth_time[0] += b - last;
    }
    let sum_gpu: f64 = inw
        .iter()
        .map(|s| {
            let (x, y) = clip(*s);
            y - x
        })
        .sum();
    let mut o = String::new();
    let _ = writeln!(o, "  window {wall:.4} s: {} command buffers; GPU busy (>= 1 executing) {busy:.4} s = {:.1}%, idle {:.4} s = {:.1}%; summed command-buffer GPU time {sum_gpu:.4} s (mean {:.2} at once while busy); >= 2 at once {multi:.4} s = {:.1}% of busy", inw.len(), 100.0 * busy / wall.max(1e-12), wall - busy, 100.0 * (wall - busy) / wall.max(1e-12), sum_gpu / busy.max(1e-12), 100.0 * multi / busy.max(1e-12));
    let _ = writeln!(o, "  time at k executing: {}", (0..8).map(|k| format!("{k}{}: {:.4} s", if k == 7 { "+" } else { "" }, depth_time[k])).collect::<Vec<_>>().join(", "));
    let edges = [0.0, 20e-6, 50e-6, 200e-6, 1e-3, 5e-3, f64::INFINITY];
    let names = ["< 20 us", "20-50 us", "50-200 us", "0.2-1 ms", "1-5 ms", ">= 5 ms"];
    let hist: Vec<String> = (0..6)
        .map(|i| {
            let g: Vec<f64> = gaps.iter().cloned().filter(|&x| x >= edges[i] && x < edges[i + 1]).collect();
            format!("{} {} ({:.4} s)", names[i], g.len(), g.iter().fold(0.0f64, |s, x| s + x))
        })
        .collect();
    let longest = gaps.iter().cloned().fold(0.0f64, f64::max);
    let _ = writeln!(o, "  idle gaps: {} totalling {:.4} s, longest {:.2} ms; {}", gaps.len(), gaps.iter().sum::<f64>(), longest * 1e3, hist.join(", "));
    // per call site
    let mut tags: Vec<&str> = inw.iter().map(|s| s.tag).collect();
    tags.sort();
    tags.dedup();
    for t in tags {
        let v: Vec<&&CbSpan> = inw.iter().filter(|s| s.tag == t).collect();
        let g: f64 = v.iter().map(|s| s.gpu_end - s.gpu_start).sum();
        let qd: f64 = v.iter().map(|s| (s.gpu_start - s.committed).max(0.0)).sum();
        let cd: f64 = v.iter().map(|s| (s.done - s.gpu_end).max(0.0)).sum();
        let en: f64 = v.iter().map(|s| (s.committed - s.begin).max(0.0)).sum();
        let _ = writeln!(o, "  tag {t:<7} {:>5} cbs: GPU {g:.4} s (mean {:.3} ms); commit -> GPU start {qd:.4} s (mean {:.3} ms); GPU end -> seen {cd:.4} s; encode {en:.4} s", v.len(), 1e3 * g / v.len() as f64, 1e3 * qd / v.len() as f64);
    }
    // per thread: time inside run (begin .. done) and the host time between
    let mut ths: Vec<u32> = inw.iter().map(|s| s.thread).collect();
    ths.sort();
    ths.dedup();
    let mut lines = Vec::new();
    for th in ths {
        let mut v: Vec<&CbSpan> = spans.iter().filter(|s| s.thread == th && s.done > a && s.begin < b).collect();
        v.sort_by(|p, q| p.begin.partial_cmp(&q.begin).unwrap());
        let inside: f64 = v.iter().map(|s| s.done.min(b) - s.begin.max(a)).sum();
        let gpu: f64 = v.iter().map(|s| (s.gpu_end.min(b) - s.gpu_start.max(a)).max(0.0)).sum();
        let qd: f64 = v.iter().map(|s| (s.gpu_start - s.committed).max(0.0)).sum();
        let first = v.first().map(|s| s.begin.max(a)).unwrap_or(a);
        let lastd = v.last().map(|s| s.done.min(b)).unwrap_or(a);
        let qs: Vec<u32> = {
            let mut q: Vec<u32> = v.iter().map(|s| s.queue).collect();
            q.sort();
            q.dedup();
            q
        };
        lines.push(format!("t{th} q{qs:?} {} cbs, active {:.3} s: in run {inside:.3} s (GPU {gpu:.3}, commit -> start {qd:.3}), host between {:.3} s", v.len(), lastd - first, (lastd - first - inside).max(0.0)));
    }
    let _ = writeln!(o, "  per thread: {}", lines.join("; "));
    // per queue: did command buffers of one queue ever execute side by side?
    let mut qs: Vec<u32> = inw.iter().map(|s| s.queue).collect();
    qs.sort();
    qs.dedup();
    for q in qs {
        let mut v: Vec<&&CbSpan> = inw.iter().filter(|s| s.queue == q).collect();
        v.sort_by(|x, y| x.gpu_start.partial_cmp(&y.gpu_start).unwrap());
        let (mut overlap, mut end) = (0usize, f64::NEG_INFINITY);
        for s in &v {
            if s.gpu_start < end {
                overlap += 1;
            }
            end = end.max(s.gpu_end);
        }
        let _ = writeln!(o, "  queue {q}: {} cbs, {overlap} started before the queue's earlier ones had all ended", v.len());
    }
    o
}

/// [A7] the wait policy: [`WAIT_SPIN`] spins on the status for as long as it
/// takes (M5d), 0 blocks in `waitUntilCompleted`, `n` spins `n` microseconds
/// and then blocks; [`WAIT_UNREAD`] until read from the environment
const WAIT_UNREAD: u64 = u64::MAX;
const WAIT_SPIN: u64 = u64::MAX - 1;
static WAIT: AtomicU64 = AtomicU64::new(WAIT_UNREAD);

/// `HL_METAL_SPIN=0`: block; `HL_METAL_SPIN_US=n`: spin `n` us, then block;
/// otherwise spin (M5d's default)
fn wait_mode() -> u64 {
    match WAIT.load(Ordering::Relaxed) {
        WAIT_UNREAD => {
            let m = if std::env::var("HL_METAL_SPIN").map(|v| v == "0").unwrap_or(false) {
                0
            } else {
                std::env::var("HL_METAL_SPIN_US").ok().and_then(|v| v.parse::<u64>().ok()).filter(|&us| us < WAIT_SPIN).unwrap_or(WAIT_SPIN)
            };
            WAIT.store(m, Ordering::Relaxed);
            m
        }
        m => m,
    }
}

/// tests: the wait policy from now on (`None`: spin until done; `Some(0)`: block;
/// `Some(n)`: spin `n` us, then block); returns the previous one. Only how the
/// host waits changes: the same command buffer, the same results.
#[cfg(test)]
pub fn set_wait_for_test(spin_us: Option<u64>) -> Option<u64> {
    let before = match wait_mode() {
        WAIT_SPIN => None,
        m => Some(m),
    };
    WAIT.store(spin_us.map(|us| us.min(WAIT_SPIN - 1)).unwrap_or(WAIT_SPIN), Ordering::Relaxed);
    before
}

/// **[M5d] Wait for a committed command buffer by spinning on its status**
/// instead of `waitUntilCompleted`, whose thread sleep and wake-up cost
/// hundreds of microseconds per call. A block makes about 190 device sumcheck
/// rounds, each ending in one such wait (researcher H113). Only the waiting
/// changes: the same command buffer, the same results. `HL_METAL_SPIN=0`
/// restores the blocking wait; [A7] `HL_METAL_SPIN_US=n` spins `n` us and then
/// blocks (a spinning thread holds a core the fork run's host work could use).
fn wait_done(cb: &metal::CommandBufferRef) {
    let m = wait_mode();
    if m == 0 {
        cb.wait_until_completed();
        return;
    }
    let t0 = if m == WAIT_SPIN { None } else { Some(std::time::Instant::now()) };
    loop {
        match cb.status() {
            MTLCommandBufferStatus::Completed | MTLCommandBufferStatus::Error => return,
            _ => {
                if let Some(t0) = t0 {
                    if t0.elapsed().as_micros() as u64 >= m {
                        cb.wait_until_completed();
                        return;
                    }
                }
                std::hint::spin_loop()
            }
        }
    }
}

fn set_args<T>(enc: &metal::ComputeCommandEncoderRef, index: u64, args: &T) {
    enc.set_bytes(index, std::mem::size_of::<T>() as u64, args as *const T as *const c_void);
}

fn dispatch_2d_pipe(enc: &metal::ComputeCommandEncoderRef, p: &ComputePipelineState, w: u64, h: u64) {
    enc.set_compute_pipeline_state(p);
    let tg = p.max_total_threads_per_threadgroup().min(256).min(w.max(1));
    enc.dispatch_threads(MTLSize::new(w, h, 1), MTLSize::new(tg, 1, 1));
}

fn dispatch_2d(c: &Ctx, enc: &metal::ComputeCommandEncoderRef, kernel: &str, w: u64, h: u64) {
    dispatch_2d_pipe(enc, &c.pipes[kernel], w, h);
}

/// The NTT stages of `ntt.rs::transform` on `a` (rows rows of 2^log_n),
/// whose rows are ALREADY in bit-reversed order.
fn encode_stages(c: &Ctx, enc: &metal::ComputeCommandEncoderRef, a: &Buffer, tw: &Buffer, rows: u64, log_n: u32, max_log: u32) {
    for log_len in 1..=log_n {
        enc.set_buffer(0, Some(a), 0);
        enc.set_buffer(1, Some(tw), 0);
        let stride = 1u64 << (max_log - log_len);
        set_args(enc, 2, &StageArgs { rows, log_n, log_len, stride });
        dispatch_2d(c, enc, "k_ntt_stage", 1u64 << (log_n - 1), rows);
    }
}

// ------------------------------------------------------------------- probe

/// M0: (a+b, a-b, a*b) for each pair, on the device.
pub fn probe_field(a: &[Fp], b: &[Fp]) -> Result<Vec<(Fp, Fp, Fp)>, String> {
    assert_eq!(a.len(), b.len());
    let c = ctx()?;
    objc::rc::autoreleasepool(|| {
        let ab = upload(c, a)?;
        let bb = upload(c, b)?;
        let out = shared_buffer(c, (a.len() * 24) as u64)?;
        run(c, |enc| {
            enc.set_buffer(0, Some(&ab), 0);
            enc.set_buffer(1, Some(&bb), 0);
            enc.set_buffer(2, Some(&out), 0);
            set_args(enc, 3, &ProbeArgs { count: a.len() as u64 });
            dispatch_2d(c, enc, "k_gl_probe", a.len() as u64, 1);
            Ok(())
        })?;
        let v = as_u64s(&out, a.len() * 3);
        Ok((0..a.len()).map(|i| (Fp(v[3 * i]), Fp(v[3 * i + 1]), Fp(v[3 * i + 2]))).collect())
    })
}

// ------------------------------------------------------------------- store

/// The device-made encoding (rows x nn, row-major) in shared memory, plus, for
/// the hiding form, the message rows the opening folds (`fold_rows_multi_zk`
/// folds the DATA, not the coset encoding).
pub struct MetalCommit {
    rows: usize,
    n: usize,
    nn: usize,
    ir: usize,
    enc: PBuf,
    /// Some(rows x n data) for the hiding form; None for the plain form, whose
    /// fold reads the systematic positions of the encoding.
    data: Option<PBuf>,
    /// [HOST-FAST-W2 W2-7a] Retained ZK pads buffer `(buf, len)` from
    /// `commit_impl` when `HL_HOST_FAST_W2=1` so `fold_rows_sparse_device`
    /// reuses it after full byte-for-byte slice verification without re-uploading
    /// 11.5 MB/blk. Freed on `drop(MetalCommit)`.
    pads: Option<(PBuf, usize)>,
}

impl MetalCommit {
    /// `rho^T M` over the systematic data, the same arithmetic as zkp-core's
    /// `fold_rows_host` (only the summation's chunking is the same too, so the
    /// values are identical; field addition is exact either way).
    pub fn fold_rows(&self, rhos: &[Vec<Fp2>]) -> Result<Vec<Vec<Fp2>>, String> {
        for r in rhos {
            if r.len() < self.rows {
                return Err(format!("metal fold: rho of {} entries for {} rows", r.len(), self.rows));
            }
        }
        let (buf, nn, ir) = match &self.data {
            Some(d) => (d, self.n, 1usize),
            None => (&self.enc, self.nn, self.ir),
        };
        // The host fold over the shared buffer is the default: measured on the
        // 8B T128 block it beats the device fold, whose per-call overhead the
        // core's chunks of four rho vectors multiply. HL_METAL_DEVICE_FOLD=1
        // selects the device kernels (equal values; kept for larger shapes).
        if device_fold_on() {
            return fold_rows_device(buf, self.rows, self.n, nn, ir, rhos);
        }
        let t = std::time::Instant::now();
        let src = as_u64s(buf, self.rows * nn);
        #[cfg(test)]
        if let Some(c) = FOLD_CAPTURE.lock().expect("the fold capture").as_mut() {
            c.push(FoldCapture { rows: self.rows, n: self.n, nn, ir, src: src.to_vec(), rhos: rhos.to_vec(), pads: None });
        }
        if sparse_fold_on() {
            match fold_rows_sparse_device(buf, self.rows, self.n, nn, ir, rhos, &[], 0, None) {
                Ok(Some(out)) => {
                    if std::env::var("HL_METAL_TIMING").map(|v| v == "1").unwrap_or(false) {
                        let kind = if sparse_fold_reg8_on() { "sparse-gpu-reg8" } else { "sparse-gpu" };
                        eprintln!("[ZK60-METAL] store fold ({kind}): {} rho x {} rows x {} cols ({}) in {:.4} s", rhos.len(), self.rows, self.n, if self.data.is_some() { "zk data" } else { "systematic" }, t.elapsed().as_secs_f64());
                    }
                    return Ok(out);
                }
                Ok(None) => {}
                Err(e) => {
                    SPARSE_FOLD_FALLBACKS.fetch_add(1, Ordering::Relaxed);
                    log_sparse_fold_err("fold_rows", &e);
                }
            }
        }
        let out = fold_rows_host_by_form(src, self.rows, self.n, nn, ir, rhos);
        if std::env::var("HL_METAL_TIMING").map(|v| v == "1").unwrap_or(false) {
            eprintln!("[ZK60-METAL] store fold: {} rho x {} rows x {} cols ({}) in {:.4} s", rhos.len(), self.rows, self.n, if self.data.is_some() { "zk data" } else { "systematic" }, t.elapsed().as_secs_f64());
        }
        Ok(out)
    }

    /// **[A8]** the hiding opening's vectors `rho^T [M | pads]` in ONE parallel
    /// pass ([`fold_segments_a8`]: the data rows' chunks and the pad rows'
    /// chunks together, written straight into vectors of their final length).
    /// Before A8 the core folded the pads afterwards on ONE thread (`q = 280`
    /// columns are a single chunk of its host fold) and grew every vector to
    /// append them. The same values (see `EncodedStore::fold_rows_with_pads`).
    /// `None` (the core's path, as before) under the M11 forms, the device
    /// fold or the plain (systematic) form.
    pub fn fold_rows_with_pads(&self, rhos: &[Vec<Fp2>], pads: &[Fp], q: usize) -> Option<Result<Vec<Vec<Fp2>>, String>> {
        let small = match a8_fold_form() {
            A8Form::M11 => return None,
            A8Form::Sparse => false,
            A8Form::Small => true,
        };
        let data = match &self.data {
            Some(d) if !device_fold_on() => d,
            _ => return None,
        };
        if let Some(r) = rhos.iter().find(|r| r.len() < self.rows) {
            return Some(Err(format!("metal fold: rho of {} entries for {} rows", r.len(), self.rows)));
        }
        if pads.len() != self.rows * q {
            return Some(Err(format!("metal fold: {} pad words for {} rows x q = {q}", pads.len(), self.rows)));
        }
        let t = std::time::Instant::now();
        let src = as_u64s(data, self.rows * self.n);
        // SAFETY: Fp is repr(transparent) over u64
        let pw: &[u64] = unsafe { std::slice::from_raw_parts(pads.as_ptr() as *const u64, pads.len()) };
        #[cfg(test)]
        if let Some(c) = FOLD_CAPTURE.lock().expect("the fold capture").as_mut() {
            c.push(FoldCapture { rows: self.rows, n: self.n, nn: self.n, ir: 1, src: src.to_vec(), rhos: rhos.to_vec(), pads: Some((pw.to_vec(), q)) });
        }
        if sparse_fold_on() {
            let cached_pads = if q > 0 && crate::zk::host_fast_w2_on() {
                cached_pads_ref_w2(&self.pads, pads.len(), pw)
            } else {
                None
            };
            match fold_rows_sparse_device(data, self.rows, self.n, self.n, 1, rhos, pads, q, cached_pads) {
                Ok(Some(out)) => {
                    if std::env::var("HL_METAL_TIMING").map(|v| v == "1").unwrap_or(false) {
                        let kind = if sparse_fold_reg8_on() { "sparse-gpu-reg8" } else { "sparse-gpu" };
                        eprintln!("[ZK60-METAL] store fold with pads ({kind}): {} rho x {} rows x ({} + {q}) cols (zk data) in {:.4} s", rhos.len(), self.rows, self.n, t.elapsed().as_secs_f64());
                    }
                    return Some(Ok(out));
                }
                Ok(None) => {}
                Err(e) => {
                    SPARSE_FOLD_FALLBACKS.fetch_add(1, Ordering::Relaxed);
                    log_sparse_fold_err("fold_rows_with_pads", &e);
                }
            }
        }
        let segs = [A8Seg { src, n: self.n, nn: self.n, ir: 1 }, A8Seg { src: pw, n: q, nn: q, ir: 1 }];
        let out = fold_segments_a8_opts(&segs, self.rows, rhos, a8_opts(self.n, small));
        if std::env::var("HL_METAL_TIMING").map(|v| v == "1").unwrap_or(false) {
            eprintln!("[ZK60-METAL] store fold with pads ({:?}): {} rho x {} rows x ({} + {q}) cols (zk data) in {:.4} s", a8_fold_form(), rhos.len(), self.rows, self.n, t.elapsed().as_secs_f64());
        }
        Some(Ok(out))
    }

    /// The encoded columns at `idx` (each `rows` entries), in the order of `idx`.
    pub fn columns(&self, idx: &[usize]) -> Result<Vec<Vec<Fp>>, String> {
        if open_host_gather_on() {
            return self.columns_host_tiled(idx);
        }
        let enc = as_u64s(&self.enc, self.rows * self.nn);
        if let Some(&j) = idx.iter().find(|&&j| j >= self.nn) {
            return Err(format!("metal columns: index {j} >= {}", self.nn));
        }
        let t = std::time::Instant::now();
        let out: Vec<Vec<Fp>> = if std::env::var("HL_METAL_HOST_GATHER").map(|v| v == "1").unwrap_or(false) {
            // the host gather (strided reads across the whole encoding)
            idx.par_iter().map(|&j| (0..self.rows).map(|i| Fp(enc[i * self.nn + j])).collect()).collect()
        } else {
            gather_columns_device(&self.enc, self.rows, self.nn, idx)?
        };
        if std::env::var("HL_METAL_TIMING").map(|v| v == "1").unwrap_or(false) {
            eprintln!("[ZK60-METAL] store columns: {} x {} rows in {:.4} s", idx.len(), self.rows, t.elapsed().as_secs_f64());
        }
        Ok(out)
    }

    /// [OPT-NEXT-2b] Row-outer tiled host gather of the encoded columns at `idx`
    /// (each `rows` entries), in the order of `idx`. Eliminates the `k_gather_cols`
    /// Metal command-buffer round-trip while keeping each row's working set within
    /// L1 DTLB (~16 VM pages at `nn = 32768`).
    pub fn columns_host_tiled(&self, idx: &[usize]) -> Result<Vec<Vec<Fp>>, String> {
        if let Some(&j) = idx.iter().find(|&&j| j >= self.nn) {
            return Err(format!("metal columns: index {j} >= {}", self.nn));
        }
        let t = std::time::Instant::now();
        let enc = as_u64s(&self.enc, self.rows * self.nn);
        let out = gather_columns_host_tiled(enc, self.rows, self.nn, idx);
        if std::env::var("HL_METAL_TIMING").map(|v| v == "1").unwrap_or(false) {
            eprintln!(
                "[ZK60-METAL] store columns (host tiled): {} x {} rows in {:.4} s",
                idx.len(),
                self.rows,
                t.elapsed().as_secs_f64()
            );
        }
        Ok(out)
    }
}

#[repr(C)]
struct FoldArgs {
    rows: u64,
    n: u64,
    nn: u64,
    ir: u64,
    k: u32,
    pad0: u32,
}

#[repr(C)]
struct FoldPartArgs {
    rows: u64,
    n: u64,
    nn: u64,
    ir: u64,
    rows_per_block: u64,
    k: u32,
    blocks: u32,
}

/// `fold_rows_host` on the device (k_fold_partial over row blocks, then
/// k_fold_reduce), eight rho vectors per dispatch.
fn fold_rows_device(src: &Buffer, rows: usize, n: usize, nn: usize, ir: usize, rhos: &[Vec<Fp2>]) -> Result<Vec<Vec<Fp2>>, String> {
    let c = ctx()?;
    let mut out_all = Vec::with_capacity(rhos.len());
    objc::rc::autoreleasepool(|| {
        for chunk in rhos.chunks(8) {
            let k = chunk.len();
            let mut flat = Vec::with_capacity(k * rows * 2);
            for r in chunk {
                for v in &r[..rows] {
                    flat.push(Fp(v.c0.0));
                    flat.push(Fp(v.c1.0));
                }
            }
            let rb = upload(c, &flat)?;
            let ob = shared_buffer(c, (k * n * 16) as u64)?;
            // enough row blocks for ~2M threads, at least 16 rows each
            let blocks = ((2usize << 20) / n.max(1)).clamp(1, rows.div_ceil(16).max(1)).min(rows.max(1));
            let rpb = rows.div_ceil(blocks);
            let blocks = rows.div_ceil(rpb);
            let pa = FoldPartArgs { rows: rows as u64, n: n as u64, nn: nn as u64, ir: ir as u64, rows_per_block: rpb as u64, k: k as u32, blocks: blocks as u32 };
            let part = shared_buffer(c, (blocks * k * n * 16) as u64)?;
            let _ = FoldArgs { rows: 0, n: 0, nn: 0, ir: 0, k: 0, pad0: 0 }; // the single-pass k_fold_rows stays compiled as a reference
            run_tagged(c, "devfold", |enc| {
                enc.set_buffer(0, Some(src), 0);
                enc.set_buffer(1, Some(&rb), 0);
                enc.set_buffer(2, Some(&part), 0);
                set_args(enc, 3, &pa);
                dispatch_2d(c, enc, "k_fold_partial", n as u64, blocks as u64);
                enc.set_buffer(0, Some(&part), 0);
                enc.set_buffer(1, Some(&ob), 0);
                set_args(enc, 2, &pa);
                dispatch_2d(c, enc, "k_fold_reduce", n as u64, k as u64);
                Ok(())
            })?;
            let o = as_u64s(&ob, k * n * 2);
            for g in 0..k {
                out_all.push((0..n).map(|j| Fp2::new(Fp(o[(g * n + j) * 2]), Fp(o[(g * n + j) * 2 + 1]))).collect());
            }
        }
        Ok(out_all)
    })
}

#[repr(C)]
struct GatherArgs {
    rows: u64,
    nn: u64,
    nidx: u64,
}

#[cold]
#[inline(never)]
fn cached_pads_ref_w2<'a>(pads_slot: &'a Option<(PBuf, usize)>, want_len: usize, pw: &[u64]) -> Option<&'a Buffer> {
    match pads_slot {
        Some((pb, plen)) if *plen == want_len && as_u64s(pb, *plen) == pw => {
            crate::zk::record_host_fast_w2_hit(crate::zk::HF_W2_PADS_REUSE);
            Some(pb)
        }
        _ => {
            crate::zk::record_host_fast_w2_fallback(
                crate::zk::HF_W2_FB_PADS_REUSE,
                "W2-7a pads_reuse: cached pads absent or mismatched",
            );
            None
        }
    }
}

#[cold]
#[inline(never)]
fn read_gather_cols_w2(ob: &PBuf, n_cols: usize, rows: usize) -> Vec<Vec<Fp>> {
    crate::zk::record_host_fast_w2_hit(crate::zk::HF_W2_PAR_OPEN);
    // SAFETY: `Fp` is `#[repr(transparent)]` over `u64` (size 8, align 8 checked by caller);
    // `ob` is page-aligned shared memory holding `n_cols * rows` completed `u64` words.
    let fp_all = unsafe { std::slice::from_raw_parts(ob.contents() as *const Fp, n_cols * rows) };
    if n_cols > 1 && n_cols * rows >= 16_384 {
        fp_all.par_chunks_exact(rows).map(|col| col.to_vec()).collect()
    } else {
        fp_all.chunks_exact(rows).map(|col| col.to_vec()).collect()
    }
}

#[cold]
#[inline(never)]
fn read_sparse_fold_out_w2(out_buf: &PBuf, k: usize, total_cols: usize) -> Vec<Vec<Fp2>> {
    crate::zk::record_host_fast_w2_hit(crate::zk::HF_W2_PAR_OPEN);
    // SAFETY: `Fp2` layout `(c0: Fp, c1: Fp)` verified by caller (16 bytes, align <= 8);
    // `out_buf` is page-aligned shared memory holding `k * total_cols` completed `Fp2` elements.
    let all = unsafe { std::slice::from_raw_parts(out_buf.contents() as *const Fp2, k * total_cols) };
    if k > 1 && k * total_cols >= 65_536 {
        all.par_chunks_exact(total_cols).map(|row| row.to_vec()).collect()
    } else {
        all.chunks_exact(total_cols).map(|row| row.to_vec()).collect()
    }
}

/// The opened columns on the device (k_gather_cols): a scattered read is cheap
/// on the GPU, while the host's strided walk over a multi-GB encoding pays a TLB
/// miss per element.
fn gather_columns_device(enc: &Buffer, rows: usize, nn: usize, idx: &[usize]) -> Result<Vec<Vec<Fp>>, String> {
    if idx.is_empty() {
        return Ok(Vec::new());
    }
    let c = ctx()?;
    objc::rc::autoreleasepool(|| {
        let ib: Vec<Fp> = idx.iter().map(|&j| Fp(j as u64)).collect();
        let ibuf = upload(c, &ib)?;
        let ob = shared_buffer(c, (idx.len() * rows * 8) as u64)?;
        trace_detail(|| format!("rows={rows} nn={nn} cols={}", idx.len()));
        run_tagged(c, "gather", |e| {
            e.set_buffer(0, Some(enc), 0);
            e.set_buffer(1, Some(&ibuf), 0);
            e.set_buffer(2, Some(&ob), 0);
            set_args(e, 3, &GatherArgs { rows: rows as u64, nn: nn as u64, nidx: idx.len() as u64 });
            dispatch_2d(c, e, "k_gather_cols", idx.len() as u64, rows as u64);
            Ok(())
        })?;
        if crate::zk::host_fast_w2_on()
            && std::mem::size_of::<Fp>() == 8
            && std::mem::align_of::<Fp>() == 8
        {
            return Ok(read_gather_cols_w2(&ob, idx.len(), rows));
        }
        let o = as_u64s(&ob, idx.len() * rows);
        Ok(o.chunks_exact(rows).map(|col| col.iter().map(|&v| Fp(v)).collect()).collect())
    })
}

/// [OPT-NEXT-2b] One row strip (`r0..r1`) of [`gather_columns_host_tiled`]: reads `enc`
/// row-outer in ascending column order into a compact strip-local tile (keeping the L1
/// DTLB footprint to a single encoded row plus the contiguous tile), then scatters each
/// column sequentially into `strip_cols[slot]`.
#[inline]
#[allow(clippy::too_many_arguments)]
fn gather_strip_host_tiled(
    enc: &[u64],
    nn: usize,
    order: &[(u32, u32)],
    stride: usize,
    r0: usize,
    r1: usize,
    tile: &mut Vec<Fp>,
    strip_cols: &mut [&mut [Fp]],
) {
    const PF_ROWS: usize = 2;
    let q = order.len();
    let tile_len = r1 - r0;
    let pad = stride - q;
    tile.clear();
    for i in r0..r1 {
        let row = &enc[i * nn..(i + 1) * nn];
        if i + PF_ROWS < r1 {
            let pf_row = &enc[(i + PF_ROWS) * nn..(i + PF_ROWS + 1) * nn];
            for &(col, _) in order {
                let c = col as usize;
                a8_prefetch(&pf_row[c]);
                tile.push(Fp(row[c]));
            }
        } else {
            for &(col, _) in order {
                tile.push(Fp(row[col as usize]));
            }
        }
        for _ in 0..pad {
            tile.push(Fp::ZERO);
        }
    }
    debug_assert_eq!(tile.len(), tile_len * stride);
    for (k, &(_, slot)) in order.iter().enumerate() {
        let dst = &mut strip_cols[slot as usize];
        debug_assert_eq!(dst.len(), tile_len);
        for (local, out_val) in dst.iter_mut().enumerate() {
            *out_val = tile[local * stride + k];
        }
    }
}

/// [OPT-NEXT-2b] Row-outer tiled host gather over canonical Goldilocks words in `enc`
/// (`rows x nn`, row-major): returns `idx.len()` columns of length `rows` in caller order,
/// handling duplicate indices identically to [`gather_columns_device`].
///
/// Sorting `(col_idx, out_slot)` by `col_idx` and walking `TILE_R = 64`-row strips row-outer
/// keeps each row within ~16 VM pages (at `nn = 32768`) in the L1 DTLB while scattering through
/// a strip-local contiguous tile to avoid destination TLB thrashing across ~280 output vectors.
/// Small matrices (`rows < 128`, e.g. boundary commitments) run single-threaded to avoid rayon overhead.
pub fn gather_columns_host_tiled(enc: &[u64], rows: usize, nn: usize, idx: &[usize]) -> Vec<Vec<Fp>> {
    HOST_TILED_GATHER_CALLS.fetch_add(1, Ordering::Relaxed);
    if idx.is_empty() {
        return Vec::new();
    }
    if rows == 0 {
        return vec![Vec::new(); idx.len()];
    }
    let total = rows.checked_mul(nn).expect("gather_columns_host_tiled: rows * nn overflow");
    assert!(
        enc.len() >= total,
        "gather_columns_host_tiled: enc length {} < rows * nn ({rows} * {nn})",
        enc.len()
    );
    if let Some(&bad) = idx.iter().find(|&&j| j >= nn) {
        panic!("gather_columns_host_tiled: index {bad} >= {nn}");
    }
    assert!(nn <= u32::MAX as usize, "gather_columns_host_tiled: nn {nn} exceeds u32::MAX");
    assert!(
        idx.len() <= u32::MAX as usize,
        "gather_columns_host_tiled: idx len {} exceeds u32::MAX",
        idx.len()
    );

    const TILE_R: usize = 64;
    const PAR_MIN_ROWS: usize = 128;

    let q = idx.len();
    // Avoid power-of-two L1D cache-set aliasing during the tile transpose (e.g. q = 256).
    let stride = if q & 15 == 0 { q + 1 } else { q };
    let mut order: Vec<(u32, u32)> = idx
        .iter()
        .enumerate()
        .map(|(slot, &col)| (col as u32, slot as u32))
        .collect();
    order.sort_unstable_by_key(|&(col, _)| col);

    let mut out: Vec<Vec<Fp>> = (0..q).map(|_| vec![Fp::ZERO; rows]).collect();
    let n_strips = rows.div_ceil(TILE_R);
    let mut strips: Vec<Vec<&mut [Fp]>> = (0..n_strips).map(|_| Vec::with_capacity(q)).collect();
    for col_vec in out.iter_mut() {
        for (s, chunk) in col_vec.chunks_mut(TILE_R).enumerate() {
            strips[s].push(chunk);
        }
    }

    if rows < PAR_MIN_ROWS {
        let mut tile: Vec<Fp> = Vec::with_capacity(rows.min(TILE_R) * stride);
        for (si, mut strip_cols) in strips.into_iter().enumerate() {
            let r0 = si * TILE_R;
            let r1 = (r0 + TILE_R).min(rows);
            gather_strip_host_tiled(enc, nn, &order, stride, r0, r1, &mut tile, &mut strip_cols);
        }
    } else {
        strips.into_par_iter().enumerate().for_each_init(
            || Vec::with_capacity(TILE_R * stride),
            |tile, (si, mut strip_cols)| {
                let r0 = si * TILE_R;
                let r1 = (r0 + TILE_R).min(rows);
                gather_strip_host_tiled(enc, nn, &order, stride, r0, r1, tile, &mut strip_cols);
            },
        );
    }
    out
}

/// [A7] tests: 0 lets `HL_METAL_DEVICE_FOLD=1` decide (read at each fold, as
/// before), 1 keeps the host fold, 2 takes the device fold
static DEVICE_FOLD_TEST: AtomicUsize = AtomicUsize::new(0);

/// whether the opening's row fold runs on the device (equal values either way)
fn device_fold_on() -> bool {
    match DEVICE_FOLD_TEST.load(Ordering::Relaxed) {
        1 => false,
        2 => true,
        _ => std::env::var("HL_METAL_DEVICE_FOLD").map(|v| v == "1").unwrap_or(false),
    }
}

/// tests: the opening's row fold on the device (`Some(true)`), on the host
/// (`Some(false)`), or as the environment says (`None`)
#[cfg(test)]
pub fn set_device_fold_for_test(on: Option<bool>) {
    DEVICE_FOLD_TEST.store(
        match on {
            None => 0,
            Some(false) => 1,
            Some(true) => 2,
        },
        Ordering::Relaxed,
    );
}

/// [Opt 1] hard cap on rho vectors for `k_fold_sparse_partial` (64 * 32 * 16 B = 32 KiB TG memory)
const SPARSE_FOLD_MAX_K: usize = 64;

/// [Opt 1, tests] 0 lets `HL_METAL_SPARSE_FOLD=1` decide, 1 forces off, 2 forces on
static SPARSE_FOLD_TEST: AtomicUsize = AtomicUsize::new(0);

/// [Opt 1] `HL_METAL_SPARSE_FOLD=1` (default OFF): 1-CB row-sparse GPU opening fold.
/// Environment read is cached in a `OnceLock` (like `fused_rs_on`), with an atomic test override.
fn sparse_fold_on() -> bool {
    match SPARSE_FOLD_TEST.load(Ordering::Relaxed) {
        1 => false,
        2 => true,
        _ => {
            static ENV: OnceLock<bool> = OnceLock::new();
            *ENV.get_or_init(|| std::env::var("HL_METAL_SPARSE_FOLD").map(|v| v == "1").unwrap_or(false))
        }
    }
}

/// [Opt 1] in-process test override for `HL_METAL_SPARSE_FOLD` (`None`: env); returns previous override
pub fn set_sparse_fold_for_test(on: Option<bool>) -> Option<bool> {
    let v = match on {
        None => 0,
        Some(false) => 1,
        Some(true) => 2,
    };
    match SPARSE_FOLD_TEST.swap(v, Ordering::Relaxed) {
        1 => Some(false),
        2 => Some(true),
        _ => None,
    }
}

/// [Opt 1] whether the sparse GPU opening fold is currently active
pub fn sparse_fold_for_test() -> bool {
    sparse_fold_on()
}

/// [Opt 1, reg8, tests] 0 lets `HL_METAL_SPARSE_FOLD_REG8=1` decide, 1 forces off, 2 forces on
static SPARSE_FOLD_REG8_TEST: AtomicUsize = AtomicUsize::new(0);

/// [Opt 1, reg8] `HL_METAL_SPARSE_FOLD_REG8=1` (default OFF): sorted G_CHUNK=8
/// register-only (0 B threadgroup memory) GPU opening fold when `HL_METAL_SPARSE_FOLD=1`.
fn sparse_fold_reg8_on() -> bool {
    match SPARSE_FOLD_REG8_TEST.load(Ordering::Relaxed) {
        1 => false,
        2 => true,
        _ => {
            static ENV: OnceLock<bool> = OnceLock::new();
            *ENV.get_or_init(|| std::env::var("HL_METAL_SPARSE_FOLD_REG8").map(|v| v == "1").unwrap_or(false))
        }
    }
}

/// [Opt 1, reg8] in-process test override for `HL_METAL_SPARSE_FOLD_REG8` (`None`: env); returns previous override
pub fn set_sparse_fold_reg8_for_test(on: Option<bool>) -> Option<bool> {
    let v = match on {
        None => 0,
        Some(false) => 1,
        Some(true) => 2,
    };
    match SPARSE_FOLD_REG8_TEST.swap(v, Ordering::Relaxed) {
        1 => Some(false),
        2 => Some(true),
        _ => None,
    }
}

/// [Opt 1, reg8] whether the reg8 sparse GPU opening fold switch is active
pub fn sparse_fold_reg8_for_test() -> bool {
    sparse_fold_reg8_on()
}

#[repr(C)]
struct SparseFoldArgs {
    n: u64,
    nn: u64,
    ir: u64,
    q: u64,
    k: u32,
    blocks: u32,
}

#[repr(C)]
struct SparseFoldReg8Args {
    n: u64,
    nn: u64,
    ir: u64,
    q: u64,
    ck: u32,
    blocks: u32,
    g_map: [u32; 8],
}

const _: () = assert!(std::mem::size_of::<SparseFoldReg8Args>() == 72);

/// **[Opt 1] 1-CB row-sparse GPU opening fold** over `[data | pads]`.
/// When `HL_METAL_SPARSE_FOLD_REG8=1` is also set, delegates to
/// [`fold_rows_sparse_reg8_device`] (0 B TG memory, no `k <= 64` cap).
/// Returns `Ok(None)` when runtime limits (e.g. `k > 64`, threadgroup memory,
/// or `u32` index ceiling) are exceeded so the caller falls back cleanly to
/// `fold_segments_a8_opts` with bit-identical canonical outputs.
#[allow(clippy::too_many_arguments)]
fn fold_rows_sparse_device(
    data: &Buffer,
    rows: usize,
    n: usize,
    nn: usize,
    ir: usize,
    rhos: &[Vec<Fp2>],
    pads: &[Fp],
    q: usize,
    cached_pads: Option<&Buffer>,
) -> Result<Option<Vec<Vec<Fp2>>>, String> {
    if sparse_fold_reg8_on() {
        return fold_rows_sparse_reg8_device(data, rows, n, nn, ir, rhos, pads, q);
    }
    let k = rhos.len();
    let total_cols = n + q;
    if k == 0 || total_cols == 0 || rows == 0 {
        return Ok(Some(vec![vec![Fp2::ZERO; total_cols]; k]));
    }
    if k > SPARSE_FOLD_MAX_K || rows > u32::MAX as usize {
        SPARSE_FOLD_FALLBACKS.fetch_add(1, Ordering::Relaxed);
        return Ok(None);
    }
    if pads.len() != rows * q {
        return Err(format!("metal sparse fold: {} pad words for {} rows x q = {q}", pads.len(), rows));
    }

    let c = ctx()?;
    let sp = match sparse_fold_pipes(c) {
        Ok(p) => p,
        Err(e) => {
            SPARSE_FOLD_FALLBACKS.fetch_add(1, Ordering::Relaxed);
            log_sparse_fold_err("sparse_fold_pipes", &e);
            return Ok(None);
        }
    };
    let p_part = &sp.partial;
    #[cfg(test)]
    let tg_bytes = ((k * 32 * 16) as u64).max(SPARSE_FOLD_MIN_TG_BYTES.load(Ordering::Relaxed));
    #[cfg(not(test))]
    let tg_bytes = (k * 32 * 16) as u64;
    let max_tg = c
        .device
        .max_threadgroup_memory_length()
        .saturating_sub(p_part.static_threadgroup_memory_length())
        .min(32 * 1024);
    if tg_bytes > max_tg || p_part.max_total_threads_per_threadgroup() < 32 {
        SPARSE_FOLD_FALLBACKS.fetch_add(1, Ordering::Relaxed);
        return Ok(None);
    }

    // Active-row CSR: skip rows with zero coefficients across all k vectors.
    let mut row_idx: Vec<u32> = Vec::with_capacity(rows);
    let mut row_starts: Vec<u32> = Vec::with_capacity(rows + 1);
    let mut term_r: Vec<u64> = Vec::new();
    let mut term_g: Vec<u32> = Vec::new();
    row_starts.push(0);
    for i in 0..rows {
        let before = term_g.len();
        for (g, rho) in rhos.iter().enumerate() {
            let r = rho[i];
            if !r.is_zero() {
                term_r.push(r.c0.0);
                term_r.push(r.c1.0);
                term_g.push(g as u32);
            }
        }
        if term_g.len() > before {
            if term_g.len() > u32::MAX as usize {
                SPARSE_FOLD_FALLBACKS.fetch_add(1, Ordering::Relaxed);
                return Ok(None);
            }
            row_idx.push(i as u32);
            row_starts.push(term_g.len() as u32);
        }
    }
    let active_rows = row_idx.len();
    if active_rows == 0 {
        return Ok(Some(vec![vec![Fp2::ZERO; total_cols]; k]));
    }

    // Adaptive block count capped at 128 MiB partial buffer; blocks == 1 writes
    // directly into out_buf with 0 part_buf and 1 dispatch.
    let per_blk_bytes = k.saturating_mul(total_cols).saturating_mul(16).max(1);
    let max_by_mem = ((128usize << 20) / per_blk_bytes).max(1);
    let max_by_rows = (active_rows / 64).max(1);
    let target = 262_144usize.div_ceil(total_cols.max(1)).clamp(1, 16);
    let blocks = target.min(max_by_mem).min(max_by_rows).min(active_rows).max(1);

    // NNZ-balanced disjoint partition of [0, active_rows), weight = 1 + nnz(r).
    let mut blk_starts: Vec<u32> = Vec::with_capacity(blocks + 1);
    blk_starts.push(0);
    if blocks == 1 {
        blk_starts.push(active_rows as u32);
    } else {
        let total_w: u64 = (active_rows as u64) + (term_g.len() as u64);
        let mut acc_w: u64 = 0;
        let mut next_b: usize = 1;
        for r in 0..active_rows {
            let row_nnz = (row_starts[r + 1] - row_starts[r]) as u64;
            acc_w += 1 + row_nnz;
            while next_b < blocks && acc_w * (blocks as u64) >= total_w * (next_b as u64) {
                blk_starts.push((r + 1) as u32);
                next_b += 1;
            }
        }
        while blk_starts.len() <= blocks {
            blk_starts.push(active_rows as u32);
        }
    }
    debug_assert_eq!(blk_starts.len(), blocks + 1);
    debug_assert_eq!(blk_starts[0], 0);
    debug_assert_eq!(blk_starts[blocks], active_rows as u32);

    let align256 = |x: usize| (x + 255) & !255;
    let off_row_idx = 0usize;
    let off_row_starts = align256(off_row_idx + row_idx.len() * 4);
    let off_term_g = align256(off_row_starts + row_starts.len() * 4);
    let off_blk_starts = align256(off_term_g + term_g.len() * 4);
    let meta_bytes = off_blk_starts + blk_starts.len() * 4;

    objc::rc::autoreleasepool(|| {
        let pads_buf = if q > 0 && cached_pads.is_none() { Some(upload(c, pads)?) } else { None };
        let meta_buf = shared_buffer(c, meta_bytes as u64)?;
        // SAFETY: meta_buf has >= meta_bytes of exclusively owned shared memory;
        // every section offset is 256-byte aligned (4-byte aligned for u32) and disjoint.
        unsafe {
            let base = meta_buf.contents() as *mut u8;
            std::ptr::copy_nonoverlapping(row_idx.as_ptr(), base.add(off_row_idx) as *mut u32, row_idx.len());
            std::ptr::copy_nonoverlapping(row_starts.as_ptr(), base.add(off_row_starts) as *mut u32, row_starts.len());
            std::ptr::copy_nonoverlapping(term_g.as_ptr(), base.add(off_term_g) as *mut u32, term_g.len());
            std::ptr::copy_nonoverlapping(blk_starts.as_ptr(), base.add(off_blk_starts) as *mut u32, blk_starts.len());
        }
        let term_r_buf = shared_buffer(c, (term_r.len() * 8) as u64)?;
        // SAFETY: term_r_buf has >= term_r.len() * 8 bytes of exclusively owned shared memory.
        unsafe {
            std::ptr::copy_nonoverlapping(term_r.as_ptr(), term_r_buf.contents() as *mut u64, term_r.len());
        }
        let out_bytes = (k as u64) * (total_cols as u64) * 16;
        let out_buf = shared_buffer(c, out_bytes)?;
        let part_buf = if blocks > 1 {
            Some(shared_buffer(c, (blocks as u64) * out_bytes)?)
        } else {
            None
        };
        let pads_ref: &Buffer = cached_pads.or_else(|| pads_buf.as_deref()).unwrap_or(data);
        let dst_ref: &Buffer = part_buf.as_deref().unwrap_or(&out_buf);
        let args = SparseFoldArgs {
            n: n as u64,
            nn: nn as u64,
            ir: ir as u64,
            q: q as u64,
            k: k as u32,
            blocks: blocks as u32,
        };
        trace_detail(|| format!("rows={rows} active={active_rows} nnz={} n={n} q={q} k={k} blocks={blocks}", term_g.len()));
        run_tagged(c, "spfold", |enc| {
            enc.set_compute_pipeline_state(p_part);
            enc.set_buffer(0, Some(data), 0);
            enc.set_buffer(1, Some(pads_ref), 0);
            enc.set_buffer(2, Some(&meta_buf), off_row_idx as u64);
            enc.set_buffer(3, Some(&meta_buf), off_row_starts as u64);
            enc.set_buffer(4, Some(&term_r_buf), 0);
            enc.set_buffer(5, Some(&meta_buf), off_term_g as u64);
            enc.set_buffer(6, Some(&meta_buf), off_blk_starts as u64);
            enc.set_buffer(7, Some(dst_ref), 0);
            set_args(enc, 8, &args);
            enc.set_threadgroup_memory_length(0, tg_bytes);
            enc.dispatch_thread_groups(
                MTLSize::new(total_cols.div_ceil(32) as u64, blocks as u64, 1),
                MTLSize::new(32, 1, 1),
            );
            if let Some(part) = part_buf.as_deref() {
                enc.set_buffer(0, Some(part), 0);
                enc.set_buffer(1, Some(&out_buf), 0);
                set_args(enc, 2, &args);
                dispatch_2d_pipe(enc, &sp.reduce, total_cols as u64, k as u64);
            }
            Ok(())
        })?;
        SPARSE_FOLD_CALLS.fetch_add(1, Ordering::Relaxed);
        let out: Vec<Vec<Fp2>> = if crate::zk::host_fast_w2_on()
            && std::mem::size_of::<Fp2>() == 16
            && std::mem::offset_of!(Fp2, c0) == 0
            && std::mem::offset_of!(Fp2, c1) == 8
            && std::mem::align_of::<Fp2>() <= 8
        {
            read_sparse_fold_out_w2(&out_buf, k, total_cols)
        } else {
            let o = as_u64s(&out_buf, k * total_cols * 2);
            if k > 1 && k * total_cols >= 65_536 {
                (0..k)
                    .into_par_iter()
                    .map(|g| {
                        let row = &o[g * total_cols * 2..(g + 1) * total_cols * 2];
                        row.chunks_exact(2).map(|p| Fp2::new(Fp(p[0]), Fp(p[1]))).collect()
                    })
                    .collect()
            } else {
                (0..k)
                    .map(|g| {
                        let row = &o[g * total_cols * 2..(g + 1) * total_cols * 2];
                        row.chunks_exact(2).map(|p| Fp2::new(Fp(p[0]), Fp(p[1]))).collect()
                    })
                    .collect()
            }
        };
        Ok(Some(out))
    })
}

#[cfg(test)]
static SPARSE_FOLD_MIN_TG_BYTES: AtomicU64 = AtomicU64::new(0);

#[cfg(test)]
pub fn set_sparse_fold_min_tg_for_test(min_bytes: u64) -> u64 {
    SPARSE_FOLD_MIN_TG_BYTES.swap(min_bytes, Ordering::Relaxed)
}

/// [Opt 1, tests] run `fold_rows_sparse_device` directly on host slices (uploading
/// `src` to a temporary shared buffer). Returns `Ok(None)` on clean fallback.
#[cfg(test)]
#[allow(clippy::too_many_arguments)]
pub fn fold_rows_sparse_for_test(
    src: &[u64],
    rows: usize,
    n: usize,
    nn: usize,
    ir: usize,
    rhos: &[Vec<Fp2>],
    pads: Option<(&[u64], usize)>,
) -> Result<Option<Vec<Vec<Fp2>>>, String> {
    let c = ctx()?;
    let (pw, q) = pads.unwrap_or((&[], 0));
    objc::rc::autoreleasepool(|| {
        // SAFETY: Fp is repr(transparent) over u64
        let src_fp: &[Fp] = unsafe { std::slice::from_raw_parts(src.as_ptr() as *const Fp, src.len()) };
        let pads_fp: &[Fp] = unsafe { std::slice::from_raw_parts(pw.as_ptr() as *const Fp, pw.len()) };
        let data_buf = if src_fp.is_empty() {
            shared_buffer(c, 8)?
        } else {
            upload(c, src_fp)?
        };
        fold_rows_sparse_device(&data_buf, rows, n, nn, ir, rhos, pads_fp, q, None)
    })
}

#[cfg(test)]
static SPARSE_FOLD_REG8_LAST_PREP_NS: AtomicU64 = AtomicU64::new(0);
#[cfg(test)]
static SPARSE_FOLD_REG8_LAST_CB_NS: AtomicU64 = AtomicU64::new(0);
#[cfg(test)]
static SPARSE_FOLD_REG8_LAST_READ_NS: AtomicU64 = AtomicU64::new(0);
#[cfg(test)]
static SPARSE_FOLD_REG8_LAST_TOTAL_NS: AtomicU64 = AtomicU64::new(0);

/// [Opt 1, reg8, tests] `(prep_ms, cb_ms, read_ms, total_ms)` of the most recent
/// `fold_rows_sparse_reg8_device` call (excluding the test harness's `src` upload).
#[cfg(test)]
pub fn last_sparse_fold_reg8_timings_for_test() -> (f64, f64, f64, f64) {
    (
        SPARSE_FOLD_REG8_LAST_PREP_NS.load(Ordering::Relaxed) as f64 * 1e-6,
        SPARSE_FOLD_REG8_LAST_CB_NS.load(Ordering::Relaxed) as f64 * 1e-6,
        SPARSE_FOLD_REG8_LAST_READ_NS.load(Ordering::Relaxed) as f64 * 1e-6,
        SPARSE_FOLD_REG8_LAST_TOTAL_NS.load(Ordering::Relaxed) as f64 * 1e-6,
    )
}

/// **[Opt 1, reg8] Sorted `G_CHUNK = 8` register-only sparse GPU opening fold**
/// over `[data | pads]` (`0 B` threadgroup memory, no `k <= 64` cap).
/// Sorts active rho vectors by descending `nnz`, partitions them into chunks of
/// at most 8 vectors, packs all chunk CSRs and coefficients into one pooled
/// `meta_buf`, and dispatches all chunks in a single `"spfold"` command buffer.
/// Chunks with `active_rows < 128` use `blocks = 1` and write directly into
/// `out_buf` (zero partials, zero reduce); multi-block chunks write to disjoint
/// slices of one pooled `part_buf` and reduce into `out_buf` via `g_map`.
///
/// Pooled-buffer reuse safety (concurrent `N = 6` fork workers):
/// - Every `PBuf` (`pads_buf`, `meta_buf`, `out_buf`, `part_buf`) is exclusively
///   checked out from `POOL` for this call and returned on `Drop` strictly after
///   `run_tagged` completes and `out` has been copied out.
/// - Every active byte of `meta_buf` and `pads_buf` is overwritten before launch;
///   every `(b, lg, j)` of `part_buf` is written by `partial` before `reduce`;
///   every column `0..total_cols` of every active vector (`nnz[g] > 0`) in
///   `out_buf` is written by `partial` (`blocks == 1`) or `reduce` (`blocks > 1`);
///   inactive vectors (`nnz[g] == 0`) are never read from `out_buf` (filled as
///   `Fp2::ZERO` directly on host), so stale pooled bytes are never observed.
#[allow(clippy::too_many_arguments)]
fn fold_rows_sparse_reg8_device(
    data: &Buffer,
    rows: usize,
    n: usize,
    nn: usize,
    ir: usize,
    rhos: &[Vec<Fp2>],
    pads: &[Fp],
    q: usize,
) -> Result<Option<Vec<Vec<Fp2>>>, String> {
    #[cfg(test)]
    let t0 = std::time::Instant::now();

    let k = rhos.len();
    let Some(total_cols) = n.checked_add(q) else {
        SPARSE_FOLD_FALLBACKS.fetch_add(1, Ordering::Relaxed);
        return Ok(None);
    };
    if k == 0 || total_cols == 0 || rows == 0 {
        #[cfg(test)]
        {
            SPARSE_FOLD_REG8_LAST_PREP_NS.store(0, Ordering::Relaxed);
            SPARSE_FOLD_REG8_LAST_CB_NS.store(0, Ordering::Relaxed);
            SPARSE_FOLD_REG8_LAST_READ_NS.store(0, Ordering::Relaxed);
            SPARSE_FOLD_REG8_LAST_TOTAL_NS.store(0, Ordering::Relaxed);
        }
        return Ok(Some(vec![vec![Fp2::ZERO; total_cols]; k]));
    }
    if rows > u32::MAX as usize || k > u32::MAX as usize || total_cols > (u32::MAX as usize - 31) {
        SPARSE_FOLD_FALLBACKS.fetch_add(1, Ordering::Relaxed);
        return Ok(None);
    }
    if n > 0 && ir == 0 {
        return Err("metal sparse fold reg8: ir must be >= 1".to_string());
    }
    if pads.len() != rows * q {
        return Err(format!("metal sparse fold reg8: {} pad words for {rows} rows x q = {q}", pads.len()));
    }
    if let Some(r) = rhos.iter().find(|r| r.len() < rows) {
        return Err(format!("metal sparse fold reg8: rho of {} entries for {rows} rows", r.len()));
    }

    let c = ctx()?;
    let sp = sparse_fold_reg8_pipes(c).map_err(Clone::clone)?;
    let p_part = &sp.partial;
    if p_part.max_total_threads_per_threadgroup() < 32 {
        SPARSE_FOLD_FALLBACKS.fetch_add(1, Ordering::Relaxed);
        return Ok(None);
    }

    // Pass 1: per-vector nnz count (contiguous scan per rho), drop zero vectors, sort descending.
    let nnz: Vec<usize> = rhos.iter().map(|r| r[..rows].iter().filter(|x| !x.is_zero()).count()).collect();
    let mut active_order: Vec<usize> = (0..k).filter(|&g| nnz[g] > 0).collect();
    if active_order.is_empty() {
        #[cfg(test)]
        {
            SPARSE_FOLD_REG8_LAST_PREP_NS.store(0, Ordering::Relaxed);
            SPARSE_FOLD_REG8_LAST_CB_NS.store(0, Ordering::Relaxed);
            SPARSE_FOLD_REG8_LAST_READ_NS.store(0, Ordering::Relaxed);
            SPARSE_FOLD_REG8_LAST_TOTAL_NS.store(0, Ordering::Relaxed);
        }
        return Ok(Some(vec![vec![Fp2::ZERO; total_cols]; k]));
    }
    active_order.sort_unstable_by(|&a, &b| nnz[b].cmp(&nnz[a]).then_with(|| a.cmp(&b)));

    struct Reg8Chunk {
        ck: usize,
        g_map: [u32; 8],
        ri_start: usize,
        ri_end: usize,
        rs_start: usize,
        rs_end: usize,
        tl_start: usize,
        tl_end: usize,
        tr_start: usize,
        tr_end: usize,
        bs_start: usize,
        bs_end: usize,
        active_rows: usize,
        nnz: usize,
        blocks: usize,
        off_row_idx: usize,
        off_row_starts: usize,
        off_term_lg: usize,
        off_blk_starts: usize,
        off_term_r: usize,
        off_part: u64,
    }

    // Pass 2: build per-chunk active-row CSRs into flat backing vectors (4 allocations total).
    let total_nnz: usize = active_order.iter().map(|&g| nnz[g]).sum();
    let n_chunks = active_order.len().div_ceil(8);
    let est_active_rows: usize = active_order
        .chunks(8)
        .map(|cg| cg.iter().map(|&g| nnz[g]).sum::<usize>().min(rows))
        .sum();
    let mut all_row_idx: Vec<u32> = Vec::with_capacity(est_active_rows);
    let mut all_row_starts: Vec<u32> = Vec::with_capacity(est_active_rows + n_chunks);
    let mut all_term_lg: Vec<u8> = Vec::with_capacity(total_nnz);
    let mut all_term_r: Vec<u64> = Vec::with_capacity(total_nnz * 2);
    let mut chunks: Vec<Reg8Chunk> = Vec::with_capacity(n_chunks);

    for chunk_gs in active_order.chunks(8) {
        let ck = chunk_gs.len();
        let mut g_map = [0u32; 8];
        let mut slice_refs: [&[Fp2]; 8] = [&[]; 8];
        for (lg, &g) in chunk_gs.iter().enumerate() {
            g_map[lg] = g as u32;
            slice_refs[lg] = &rhos[g][..rows];
        }
        let ri_start = all_row_idx.len();
        let rs_start = all_row_starts.len();
        let tl_start = all_term_lg.len();
        let tr_start = all_term_r.len();
        all_row_starts.push(0u32);
        let mut local_terms = 0usize;
        for i in 0..rows {
            let before = local_terms;
            for (lg, &rho_slice) in slice_refs[..ck].iter().enumerate() {
                let r = rho_slice[i];
                if !r.is_zero() {
                    all_term_r.push(r.c0.0);
                    all_term_r.push(r.c1.0);
                    all_term_lg.push(lg as u8);
                    local_terms += 1;
                }
            }
            if local_terms > before {
                if local_terms > u32::MAX as usize {
                    SPARSE_FOLD_FALLBACKS.fetch_add(1, Ordering::Relaxed);
                    return Ok(None);
                }
                all_row_idx.push(i as u32);
                all_row_starts.push(local_terms as u32);
            }
        }
        let ri_end = all_row_idx.len();
        let rs_end = all_row_starts.len();
        let tl_end = all_term_lg.len();
        let tr_end = all_term_r.len();
        let active_rows = ri_end - ri_start;
        debug_assert!(active_rows > 0 && local_terms > 0);
        debug_assert_eq!(rs_end - rs_start, active_rows + 1);
        debug_assert_eq!(tl_end - tl_start, local_terms);
        debug_assert_eq!(tr_end - tr_start, local_terms * 2);
        chunks.push(Reg8Chunk {
            ck,
            g_map,
            ri_start,
            ri_end,
            rs_start,
            rs_end,
            tl_start,
            tl_end,
            tr_start,
            tr_end,
            bs_start: 0,
            bs_end: 0,
            active_rows,
            nnz: local_terms,
            blocks: 1,
            off_row_idx: 0,
            off_row_starts: 0,
            off_term_lg: 0,
            off_blk_starts: 0,
            off_term_r: 0,
            off_part: 0,
        });
    }

    // Choose per-chunk block counts and NNZ-balanced block partitions; bound total
    // partial buffer across all multi-block chunks to <= 128 MiB.
    let target = 262_144usize.div_ceil(total_cols.max(1)).clamp(1, 16);
    let want_multi = chunks.iter().filter(|ch| ch.active_rows >= 128).count();
    let chunk_mem_budget = (128usize << 20) / want_multi.max(1);
    let mut all_blk_starts: Vec<u32> = Vec::with_capacity(chunks.len() * 17);
    let mut max_blocks = 1usize;

    for ch in &mut chunks {
        let blocks = if ch.active_rows < 128 {
            1usize
        } else {
            let per_blk_bytes = ch.ck.saturating_mul(total_cols).saturating_mul(16).max(1);
            let max_by_mem = (chunk_mem_budget / per_blk_bytes).max(1);
            let max_by_rows = (ch.active_rows / 64).max(1);
            target.min(max_by_mem).min(max_by_rows).min(ch.active_rows).max(1)
        };
        ch.blocks = blocks;
        max_blocks = max_blocks.max(blocks);

        let bs_start = all_blk_starts.len();
        all_blk_starts.push(0);
        if blocks == 1 {
            all_blk_starts.push(ch.active_rows as u32);
        } else {
            let rs = &all_row_starts[ch.rs_start..ch.rs_end];
            let total_w: u64 = (ch.active_rows as u64) + (ch.nnz as u64);
            let mut acc_w: u64 = 0;
            let mut next_b: usize = 1;
            for r in 0..ch.active_rows {
                let row_nnz = (rs[r + 1] - rs[r]) as u64;
                acc_w += 1 + row_nnz;
                while next_b < blocks && acc_w * (blocks as u64) >= total_w * (next_b as u64) {
                    all_blk_starts.push((r + 1) as u32);
                    next_b += 1;
                }
            }
            while all_blk_starts.len() - bs_start <= blocks {
                all_blk_starts.push(ch.active_rows as u32);
            }
        }
        let bs_end = all_blk_starts.len();
        debug_assert_eq!(bs_end - bs_start, blocks + 1);
        debug_assert_eq!(all_blk_starts[bs_start], 0);
        debug_assert_eq!(all_blk_starts[bs_end - 1], ch.active_rows as u32);
        ch.bs_start = bs_start;
        ch.bs_end = bs_end;
    }

    // Pack all chunks' CSR metadata AND term_r into ONE pooled meta_buf (256-byte aligned
    // sections; rounded to power-of-two >= 4 KiB for reliable pool reuse across varying
    // per-layer nnz), and all multi-block partials into disjoint slices of ONE pooled part_buf.
    let align256 = |x: usize| (x + 255) & !255;
    let mut meta_cursor = 0usize;
    let mut part_cursor = 0u64;
    for ch in &mut chunks {
        ch.off_row_idx = meta_cursor;
        meta_cursor = align256(meta_cursor + (ch.ri_end - ch.ri_start) * 4);
        ch.off_row_starts = meta_cursor;
        meta_cursor = align256(meta_cursor + (ch.rs_end - ch.rs_start) * 4);
        ch.off_term_lg = meta_cursor;
        meta_cursor = align256(meta_cursor + (ch.tl_end - ch.tl_start));
        ch.off_blk_starts = meta_cursor;
        meta_cursor = align256(meta_cursor + (ch.bs_end - ch.bs_start) * 4);
        ch.off_term_r = meta_cursor;
        meta_cursor = align256(meta_cursor + (ch.tr_end - ch.tr_start) * 8);

        if ch.blocks > 1 {
            ch.off_part = part_cursor;
            let part_sz = (ch.blocks as u64)
                .checked_mul(ch.ck as u64)
                .and_then(|v| v.checked_mul(total_cols as u64))
                .and_then(|v| v.checked_mul(16))
                .ok_or_else(|| "metal sparse fold reg8: partial buffer size overflow".to_string())?;
            let aligned_sz = part_sz
                .checked_add(255)
                .map(|v| v & !255)
                .ok_or_else(|| "metal sparse fold reg8: aligned partial buffer size overflow".to_string())?;
            part_cursor = part_cursor
                .checked_add(aligned_sz)
                .ok_or_else(|| "metal sparse fold reg8: total partial buffer size overflow".to_string())?;
        }
    }
    let max_buf = c.device.max_buffer_length();
    let meta_req = meta_cursor as u64;
    let meta_alloc = meta_req
        .checked_next_power_of_two()
        .unwrap_or(meta_req)
        .max(4096)
        .min(max_buf.max(meta_req));
    let part_alloc = if part_cursor == 0 {
        0
    } else if part_cursor < (1u64 << 20) {
        part_cursor
            .checked_next_power_of_two()
            .unwrap_or(part_cursor)
            .max(4096)
            .min(max_buf.max(part_cursor))
    } else {
        let step = 1u64 << 20;
        part_cursor
            .checked_add(step - 1)
            .map(|v| v & !(step - 1))
            .unwrap_or(part_cursor)
            .min(max_buf.max(part_cursor))
    };
    let out_bytes = (k as u64)
        .checked_mul(total_cols as u64)
        .and_then(|v| v.checked_mul(16))
        .ok_or_else(|| "metal sparse fold reg8: output buffer size overflow".to_string())?;

    objc::rc::autoreleasepool(|| {
        let pads_buf = if q > 0 { Some(upload(c, pads)?) } else { None };
        let meta_buf = shared_buffer(c, meta_alloc)?;
        // SAFETY: meta_buf (>= meta_alloc >= meta_cursor B) is an exclusively owned
        // pooled shared buffer; every chunk section is disjoint and 256-byte aligned.
        unsafe {
            let base = meta_buf.contents() as *mut u8;
            for ch in &chunks {
                let ri = &all_row_idx[ch.ri_start..ch.ri_end];
                let rs = &all_row_starts[ch.rs_start..ch.rs_end];
                let tl = &all_term_lg[ch.tl_start..ch.tl_end];
                let bs = &all_blk_starts[ch.bs_start..ch.bs_end];
                let tr = &all_term_r[ch.tr_start..ch.tr_end];
                std::ptr::copy_nonoverlapping(ri.as_ptr(), base.add(ch.off_row_idx) as *mut u32, ri.len());
                std::ptr::copy_nonoverlapping(rs.as_ptr(), base.add(ch.off_row_starts) as *mut u32, rs.len());
                std::ptr::copy_nonoverlapping(tl.as_ptr(), base.add(ch.off_term_lg), tl.len());
                std::ptr::copy_nonoverlapping(bs.as_ptr(), base.add(ch.off_blk_starts) as *mut u32, bs.len());
                std::ptr::copy_nonoverlapping(tr.as_ptr(), base.add(ch.off_term_r) as *mut u64, tr.len());
            }
        }
        let out_buf = shared_buffer(c, out_bytes)?;
        let part_buf = if part_alloc > 0 {
            Some(shared_buffer(c, part_alloc)?)
        } else {
            None
        };
        let pads_ref: &Buffer = pads_buf.as_deref().unwrap_or(data);
        trace_detail(|| {
            format!(
                "reg8 rows={rows} active_vecs={} chunks={} nnz={total_nnz} n={n} q={q} k={k} max_blocks={max_blocks}",
                active_order.len(),
                chunks.len()
            )
        });
        #[cfg(test)]
        let t_cb = {
            let now = std::time::Instant::now();
            SPARSE_FOLD_REG8_LAST_PREP_NS.store((now - t0).as_nanos() as u64, Ordering::Relaxed);
            now
        };
        run_tagged(c, "spfold", |enc| {
            // Phase 1: partial pass for every chunk (0 B TG memory, 32-thread SIMD groups).
            // Chunks with blocks == 1 write directly into out_buf[g_map[lg]]; multi-block
            // chunks write to their disjoint 256-byte-aligned slice in part_buf.
            enc.set_compute_pipeline_state(p_part);
            enc.set_buffer(0, Some(data), 0);
            enc.set_buffer(1, Some(pads_ref), 0);
            let out_ref: &Buffer = &out_buf;
            let grid_x = total_cols.div_ceil(32) as u64;
            for ch in &chunks {
                let (dst_buf, dst_off): (&Buffer, u64) = if ch.blocks == 1 {
                    (out_ref, 0)
                } else {
                    (part_buf.as_deref().expect("part_buf allocated for blocks > 1"), ch.off_part)
                };
                let args = SparseFoldReg8Args {
                    n: n as u64,
                    nn: nn as u64,
                    ir: ir as u64,
                    q: q as u64,
                    ck: ch.ck as u32,
                    blocks: ch.blocks as u32,
                    g_map: ch.g_map,
                };
                enc.set_buffer(2, Some(&meta_buf), ch.off_row_idx as u64);
                enc.set_buffer(3, Some(&meta_buf), ch.off_row_starts as u64);
                enc.set_buffer(4, Some(&meta_buf), ch.off_term_r as u64);
                enc.set_buffer(5, Some(&meta_buf), ch.off_term_lg as u64);
                enc.set_buffer(6, Some(&meta_buf), ch.off_blk_starts as u64);
                enc.set_buffer(7, Some(dst_buf), dst_off);
                set_args(enc, 8, &args);
                enc.dispatch_thread_groups(
                    MTLSize::new(grid_x, ch.blocks as u64, 1),
                    MTLSize::new(32, 1, 1),
                );
            }
            // Phase 2: reduce pass for every multi-block chunk. Serial compute encoder
            // guarantees all Phase 1 writes to part_buf complete before Phase 2 reads.
            if let Some(part) = part_buf.as_deref() {
                for ch in &chunks {
                    if ch.blocks <= 1 {
                        continue;
                    }
                    let args = SparseFoldReg8Args {
                        n: n as u64,
                        nn: nn as u64,
                        ir: ir as u64,
                        q: q as u64,
                        ck: ch.ck as u32,
                        blocks: ch.blocks as u32,
                        g_map: ch.g_map,
                    };
                    enc.set_buffer(0, Some(part), ch.off_part);
                    enc.set_buffer(1, Some(&out_buf), 0);
                    set_args(enc, 2, &args);
                    dispatch_2d_pipe(enc, &sp.reduce, total_cols as u64, ch.ck as u64);
                }
            }
            Ok(())
        })?;
        #[cfg(test)]
        let t_read = {
            let now = std::time::Instant::now();
            SPARSE_FOLD_REG8_LAST_CB_NS.store((now - t_cb).as_nanos() as u64, Ordering::Relaxed);
            now
        };
        SPARSE_FOLD_CALLS.fetch_add(1, Ordering::Relaxed);
        SPARSE_FOLD_REG8_CALLS.fetch_add(1, Ordering::Relaxed);
        let o = as_u64s(&out_buf, k * total_cols * 2);
        let read_vec = |g: usize| -> Vec<Fp2> {
            if nnz[g] == 0 {
                vec![Fp2::ZERO; total_cols]
            } else {
                let row = &o[g * total_cols * 2..(g + 1) * total_cols * 2];
                let mut v = Vec::with_capacity(total_cols);
                for (slot, pair) in v.spare_capacity_mut()[..total_cols].iter_mut().zip(row.chunks_exact(2)) {
                    slot.write(Fp2::new(Fp(pair[0]), Fp(pair[1])));
                }
                // SAFETY: `row.len() == total_cols * 2`, so `chunks_exact(2)` yields exact
                // `total_cols` items and initializes every element of `v[..total_cols]`.
                unsafe {
                    v.set_len(total_cols);
                }
                v
            }
        };
        let out: Vec<Vec<Fp2>> = if k > 1 && k * total_cols >= 65_536 {
            (0..k).into_par_iter().map(read_vec).collect()
        } else {
            (0..k).map(read_vec).collect()
        };
        #[cfg(test)]
        {
            let now = std::time::Instant::now();
            SPARSE_FOLD_REG8_LAST_READ_NS.store((now - t_read).as_nanos() as u64, Ordering::Relaxed);
            SPARSE_FOLD_REG8_LAST_TOTAL_NS.store((now - t0).as_nanos() as u64, Ordering::Relaxed);
        }
        Ok(Some(out))
    })
}

/// [Opt 1, reg8, tests] run `fold_rows_sparse_reg8_device` directly on host slices
/// (uploading `src` to a temporary shared buffer). Returns `Ok(None)` on clean fallback.
#[cfg(test)]
#[allow(clippy::too_many_arguments)]
pub fn fold_rows_sparse_reg8_for_test(
    src: &[u64],
    rows: usize,
    n: usize,
    nn: usize,
    ir: usize,
    rhos: &[Vec<Fp2>],
    pads: Option<(&[u64], usize)>,
) -> Result<Option<Vec<Vec<Fp2>>>, String> {
    let c = ctx()?;
    let (pw, q) = pads.unwrap_or((&[], 0));
    objc::rc::autoreleasepool(|| {
        // SAFETY: Fp is repr(transparent) over u64
        let src_fp: &[Fp] = unsafe { std::slice::from_raw_parts(src.as_ptr() as *const Fp, src.len()) };
        let pads_fp: &[Fp] = unsafe { std::slice::from_raw_parts(pw.as_ptr() as *const Fp, pw.len()) };
        let data_buf = if src_fp.is_empty() {
            shared_buffer(c, 8)?
        } else {
            upload(c, src_fp)?
        };
        fold_rows_sparse_reg8_device(&data_buf, rows, n, nn, ir, rhos, pads_fp, q)
    })
}

/// [M11] the most rho vectors the opening fold takes the lazy form for
const LAZY_FOLD_MAX_RHOS: usize = 16;

/// [M11] `HL_METAL_LAZY_FOLD=0` keeps the per-term field arithmetic of the
/// opening's row fold, for a same-binary A/B
fn lazy_fold_on() -> bool {
    static ON: OnceLock<bool> = OnceLock::new();
    *ON.get_or_init(|| std::env::var("HL_METAL_LAZY_FOLD").map(|v| v != "0").unwrap_or(true))
}

/// **[ZK60-METAL M11]** [`fold_rows_host`] with ONE reduction per output
/// entry. Each component's sum `sum_i rho_g[i].c * src[i][j]` is formed as an
/// exact integer: every product of two canonical words fits a u128, and the
/// u128 overflows are counted in a u64 `H`, so the integer is `L + 2^128 H`.
/// Its value mod p is `(L mod p) + H (2^128 mod p)`, which is the field sum
/// the per-term form computes. The same chunking of the columns.
pub fn fold_rows_host_lazy(src: &[u64], rows: usize, n: usize, nn: usize, ir: usize, rhos: &[Vec<Fp2>]) -> Vec<Vec<Fp2>> {
    let k = rhos.len();
    let chunk = 256usize.min(n);
    let n_chunks = n.div_ceil(chunk);
    let t64 = Fp::from_u128(1u128 << 64);
    let c128 = t64.mul(t64);
    let red = |l: u128, h: u64| Fp::from_u128(l).add(Fp::new(h).mul(c128));
    let parts: Vec<Vec<Vec<Fp2>>> = (0..n_chunks)
        .into_par_iter()
        .map(|ci| {
            let c0 = ci * chunk;
            let w = chunk.min(n - c0);
            let mut lo = vec![0u128; k * w * 2];
            let mut hi = vec![0u64; k * w * 2];
            for i in 0..rows {
                let row = &src[i * nn..(i + 1) * nn];
                for (g, rho) in rhos.iter().enumerate() {
                    let r = rho[i];
                    if r.is_zero() {
                        continue;
                    }
                    let (r0, r1) = (r.c0.0 as u128, r.c1.0 as u128);
                    let (lo_g, hi_g) = (&mut lo[g * w * 2..(g + 1) * w * 2], &mut hi[g * w * 2..(g + 1) * w * 2]);
                    for j in 0..w {
                        let v = row[(c0 + j) * ir] as u128;
                        let (s0, o0) = lo_g[2 * j].overflowing_add(r0 * v);
                        lo_g[2 * j] = s0;
                        hi_g[2 * j] += o0 as u64;
                        let (s1, o1) = lo_g[2 * j + 1].overflowing_add(r1 * v);
                        lo_g[2 * j + 1] = s1;
                        hi_g[2 * j + 1] += o1 as u64;
                    }
                }
            }
            (0..k).map(|g| (0..w).map(|j| Fp2::new(red(lo[g * w * 2 + 2 * j], hi[g * w * 2 + 2 * j]), red(lo[g * w * 2 + 2 * j + 1], hi[g * w * 2 + 2 * j + 1]))).collect()).collect()
        })
        .collect();
    let mut out = vec![vec![Fp2::ZERO; n]; k];
    for (ci, p) in parts.into_iter().enumerate() {
        let c0 = ci * chunk;
        for g in 0..k {
            out[g][c0..c0 + p[g].len()].copy_from_slice(&p[g]);
        }
    }
    out
}

/// [M11, tests] the per-term host fold, for the equality test
#[cfg(test)]
pub fn fold_rows_host_for_test(src: &[u64], rows: usize, n: usize, nn: usize, ir: usize, rhos: &[Vec<Fp2>]) -> Vec<Vec<Fp2>> {
    fold_rows_host(src, rows, n, nn, ir, rhos)
}

/// [M11] the forms before A8: the lazy form for a few rho vectors (10 x 2606
/// rows 13.4 -> 8.7 ms); at 37 vectors it was no faster (8.3 -> 8.7 ms;
/// narrower chunks 15 ms), so many vectors kept the per-term form
/// (`logs/m11/fold_*.log`)
fn fold_rows_host_m11(src: &[u64], rows: usize, n: usize, nn: usize, ir: usize, rhos: &[Vec<Fp2>]) -> Vec<Vec<Fp2>> {
    if lazy_fold_on() && rhos.len() <= LAZY_FOLD_MAX_RHOS {
        fold_rows_host_lazy(src, rows, n, nn, ir, rhos)
    } else {
        fold_rows_host(src, rows, n, nn, ir, rhos)
    }
}

/// [M11, tests] the forms before A8, as the opening chose them
#[cfg(test)]
pub fn fold_rows_host_m11_for_test(src: &[u64], rows: usize, n: usize, nn: usize, ir: usize, rhos: &[Vec<Fp2>]) -> Vec<Vec<Fp2>> {
    fold_rows_host_m11(src, rows, n, nn, ir, rhos)
}

/// the opening's host fold, in the form the A8 switch selects (equal values)
fn fold_rows_host_by_form(src: &[u64], rows: usize, n: usize, nn: usize, ir: usize, rhos: &[Vec<Fp2>]) -> Vec<Vec<Fp2>> {
    match a8_fold_form() {
        A8Form::M11 => fold_rows_host_m11(src, rows, n, nn, ir, rhos),
        A8Form::Sparse => fold_rows_host_a8(src, rows, n, nn, ir, rhos, a8_opts(n, false)),
        A8Form::Small => fold_rows_host_a8(src, rows, n, nn, ir, rhos, a8_opts(n, true)),
    }
}

/// [A8] the opening fold's host form. Every form returns the same canonical
/// words (each output entry is the field sum `sum_i rho_g[i] * src[i][j]`,
/// formed exactly; only how it is formed differs)
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum A8Form {
    /// the M11 forms (lazy for at most 16 vectors, per-term above)
    M11,
    /// the row-sparse lazy form ([`fold_rows_host_a8`] without the small-word path)
    Sparse,
    /// the row-sparse lazy form with the 16-bit small-word path
    Small,
}

/// [A8, tests] 0 lets `HL_METAL_A8_FOLD` decide; 1 + the form's index otherwise
static A8_FORM_TEST: AtomicUsize = AtomicUsize::new(0);

/// [A8] `HL_METAL_A8_FOLD=m11|sparse|small` (read once); the default is the
/// small-word form (the in-process A/B at N = 6, both arm orders:
/// `results/zk60_effplan_20261105/a8/`); `m11` restores the forms before A8
fn a8_fold_form() -> A8Form {
    match A8_FORM_TEST.load(Ordering::Relaxed) {
        1 => A8Form::M11,
        2 => A8Form::Sparse,
        3 => A8Form::Small,
        _ => {
            static F: OnceLock<A8Form> = OnceLock::new();
            *F.get_or_init(|| match std::env::var("HL_METAL_A8_FOLD").as_deref() {
                Ok("m11") => A8Form::M11,
                Ok("sparse") => A8Form::Sparse,
                _ => A8Form::Small,
            })
        }
    }
}

/// [A8, tests] the opening fold's host form for this process (`None`: as the
/// environment says); returns the previous setting
#[cfg(test)]
pub fn set_a8_fold_for_test(form: Option<A8Form>) -> Option<A8Form> {
    let v = match form {
        None => 0,
        Some(A8Form::M11) => 1,
        Some(A8Form::Sparse) => 2,
        Some(A8Form::Small) => 3,
    };
    match A8_FORM_TEST.swap(v, Ordering::Relaxed) {
        1 => Some(A8Form::M11),
        2 => Some(A8Form::Sparse),
        3 => Some(A8Form::Small),
        _ => None,
    }
}

/// [A8, tests] the inputs of one host store fold (the census and the bench)
#[cfg(test)]
pub struct FoldCapture {
    pub rows: usize,
    pub n: usize,
    pub nn: usize,
    pub ir: usize,
    pub src: Vec<u64>,
    pub rhos: Vec<Vec<Fp2>>,
    /// the hiding opening's pads (rows x q, row-major) and q, when the fold
    /// took them too (`fold_rows_with_pads`)
    pub pads: Option<(Vec<u64>, usize)>,
}

#[cfg(test)]
static FOLD_CAPTURE: Mutex<Option<Vec<FoldCapture>>> = Mutex::new(None);

/// [A8, tests] start (`true`) or stop capturing the host store folds' inputs;
/// returns what was captured since the last call
#[cfg(test)]
pub fn fold_capture_for_test(on: bool) -> Vec<FoldCapture> {
    let mut g = FOLD_CAPTURE.lock().expect("the fold capture");
    let got = g.take().unwrap_or_default();
    if on {
        *g = Some(Vec::new());
    }
    got
}

/// **[A8] the opening fold's options**, as measured on the W16R2 8B T128
/// block's two store folds (`results/zk60_effplan_20261105/a8/`, stages 1 and
/// 1b): chunks of 256 columns, the next row's slice prefetched, the small-word
/// lanes in NEON. The fold is bound by the memory latency at each row's start
/// (every row's slice of a chunk is a page away from the last one's), not by
/// its accumulators: narrow chunks that keep the accumulators in L1 were up to
/// 2x slower, and one row of prefetch took a 6-thread pool's A fold from 21.7
/// to 14.1 ms (row-sparse) and to 9.9 ms with the small-word path.
pub fn a8_opts(n: usize, small: bool) -> A8Opts {
    A8Opts { w: 256usize.min(n.max(1)), small, pf: 1, neon: true }
}

/// the half-width of the small-word path: a word is small if it is a signed
/// integer `x` with `-2^15 <= x < 2^15` (that is `v < 2^15` or `v >= p - 2^15`)
const A8_SMALL_HALF: u64 = 1 << 15;

/// a canonical word `v` as `(x + 2^15) mod p` for its signed representative
/// `x`: below `2^16` exactly when the word is small (`v + 2^15` cannot wrap a
/// u64, as `v < p`)
#[inline(always)]
fn a8_shifted(v: u64) -> u64 {
    let t = v + A8_SMALL_HALF;
    if t >= crate::field::P {
        t - crate::field::P
    } else {
        t
    }
}

/// one rayon split's scratch for [`fold_rows_host_a8`] (reused across its chunks)
#[derive(Default)]
struct A8Scratch {
    lo: Vec<u128>,
    hi: Vec<u64>,
    sm: Vec<u64>,
    csum: Vec<u128>,
    vs: Vec<u32>,
    row: Vec<u64>,
}

/// **[A8] the opening's row fold, row-sparse and exact.** The same canonical
/// words as [`fold_rows_host`]: every output entry is the field sum
/// `sum_i rho_g[i] * src[i][j]` (per component), formed here as an exact
/// integer and reduced once. Only how the sum is formed differs:
/// - each row's nonzero coefficients are listed once (`terms`), so a row is
///   read once per column chunk and each of its vectors touches it without a
///   zero test per vector and row (the u128 form of [`fold_rows_host_lazy`]
///   for every vector count; the M11 per-term form above 16 vectors is gone);
/// - the slice of the row `pf` rows ahead is prefetched ([`A8Opts`],
///   [`a8_opts`]: the fold waits on each row's first lines otherwise);
/// - the outputs are written in place (no per-chunk vectors to copy);
/// - `small`: a row chunk whose words are all small signed integers
///   (`-2^15 <= x < 2^15`) is summed as `x + 2^15 < 2^16` against the
///   coefficient's two 32-bit halves in u64 lanes (products below 2^48, fewer
///   than 2^16 rows, so no lane overflows), and `2^15 * sum_i rho_g[i]` over
///   those rows is subtracted once per vector and chunk. That is the same
///   integer sum, so the same field value. Every other row chunk takes the
///   u128 form of [`fold_rows_host_lazy`].
#[allow(clippy::too_many_arguments)]
pub fn fold_rows_host_a8(src: &[u64], rows: usize, n: usize, nn: usize, ir: usize, rhos: &[Vec<Fp2>], opts: A8Opts) -> Vec<Vec<Fp2>> {
    fold_segments_a8_opts(&[A8Seg { src, n, nn, ir }], rows, rhos, opts)
}

/// [A8] one column segment of a fold: `n` columns whose entry `j` of row `i`
/// is `src[i * nn + j * ir]`
#[derive(Clone, Copy)]
pub struct A8Seg<'a> {
    pub src: &'a [u64],
    pub n: usize,
    pub nn: usize,
    pub ir: usize,
}

/// [A8] how [`fold_segments_a8_opts`] forms the same sums (equal values every way)
#[derive(Clone, Copy, Debug)]
pub struct A8Opts {
    /// the chunk width (columns per task)
    pub w: usize,
    /// the 16-bit small-word path
    pub small: bool,
    /// prefetch the slice of the row this many rows ahead (0: none)
    pub pf: usize,
    /// the small-word lanes in explicit NEON (aarch64) instead of the scalar loop
    pub neon: bool,
}

/// [A8, tests] [`fold_segments_a8_opts`] at chunk width `w`, without the
/// prefetch and with the scalar small-word lanes
#[cfg(test)]
pub fn fold_segments_a8(segs: &[A8Seg<'_>], rows: usize, rhos: &[Vec<Fp2>], w: usize, small: bool) -> Vec<Vec<Fp2>> {
    fold_segments_a8_opts(segs, rows, rhos, A8Opts { w, small, pf: 0, neon: false })
}

/// [A8] a prefetch hint for the cache line holding `p` (`prfm`: no
/// architectural effect, never faults)
#[inline(always)]
fn a8_prefetch(p: &u64) {
    #[cfg(target_arch = "aarch64")]
    // SAFETY: `prfm` only hints the cache; it reads and writes nothing
    // architecturally and cannot fault (and `p` is a live reference)
    unsafe {
        std::arch::asm!("prfm pldl1keep, [{0}]", in(reg) p as *const u64, options(nostack, preserves_flags, readonly));
    }
    #[cfg(not(target_arch = "aarch64"))]
    let _ = p;
}

/// [A8] the small-word lanes: `a[j] += l0 * v[j]`, `b[j] += h0 * v[j]`,
/// `c[j] += l1 * v[j]`, `e[j] += h1 * v[j]` (u32 x u32 -> u64), in NEON's
/// widening multiply-accumulate on aarch64; the same integers as the scalar loop
#[inline(always)]
#[allow(clippy::too_many_arguments)]
fn a8_small_lanes(a: &mut [u64], b: &mut [u64], c: &mut [u64], e: &mut [u64], vs: &[u32], l0: u32, h0: u32, l1: u32, h1: u32, neon: bool) {
    let n = vs.len();
    assert!(a.len() >= n && b.len() >= n && c.len() >= n && e.len() >= n);
    let mut j = 0usize;
    #[cfg(target_arch = "aarch64")]
    if neon {
        use std::arch::aarch64::*;
        let n4 = n & !3;
        // SAFETY: NEON is part of the aarch64 base ISA; every pointer below
        // addresses entries j..j + 4 <= n4 <= n of a slice holding at least n
        unsafe {
            while j < n4 {
                let v = vld1q_u32(vs.as_ptr().add(j));
                let vl = vget_low_u32(v);
                let pa = a.as_mut_ptr().add(j);
                vst1q_u64(pa, vmlal_n_u32(vld1q_u64(pa), vl, l0));
                vst1q_u64(pa.add(2), vmlal_high_n_u32(vld1q_u64(pa.add(2)), v, l0));
                let pb = b.as_mut_ptr().add(j);
                vst1q_u64(pb, vmlal_n_u32(vld1q_u64(pb), vl, h0));
                vst1q_u64(pb.add(2), vmlal_high_n_u32(vld1q_u64(pb.add(2)), v, h0));
                let pc = c.as_mut_ptr().add(j);
                vst1q_u64(pc, vmlal_n_u32(vld1q_u64(pc), vl, l1));
                vst1q_u64(pc.add(2), vmlal_high_n_u32(vld1q_u64(pc.add(2)), v, l1));
                let pe = e.as_mut_ptr().add(j);
                vst1q_u64(pe, vmlal_n_u32(vld1q_u64(pe), vl, h1));
                vst1q_u64(pe.add(2), vmlal_high_n_u32(vld1q_u64(pe.add(2)), v, h1));
                j += 4;
            }
        }
    }
    #[cfg(not(target_arch = "aarch64"))]
    let _ = neon;
    for ((((x, y), z), t), &v) in a[j..n].iter_mut().zip(b[j..n].iter_mut()).zip(c[j..n].iter_mut()).zip(e[j..n].iter_mut()).zip(vs[j..n].iter()) {
        *x += (l0 as u64) * (v as u64);
        *y += (h0 as u64) * (v as u64);
        *z += (l1 as u64) * (v as u64);
        *t += (h1 as u64) * (v as u64);
    }
}

/// [A8] [`fold_rows_host_a8`] over several column segments at once (the
/// hiding opening's message rows, then its pad rows): each output vector is
/// the segments' folds one after another, `sum_s n_s` entries, formed in ONE
/// parallel pass over every segment's chunks, as [`A8Opts`] says (the same
/// values every way)
pub fn fold_segments_a8_opts(segs: &[A8Seg<'_>], rows: usize, rhos: &[Vec<Fp2>], opts: A8Opts) -> Vec<Vec<Fp2>> {
    let A8Opts { w, small, pf, neon } = opts;
    let k = rhos.len();
    let total: usize = segs.iter().map(|s| s.n).sum();
    let mut out: Vec<Vec<Fp2>> = (0..k).into_par_iter().map(|_| vec![Fp2::ZERO; total]).collect();
    if k == 0 || total == 0 || rows == 0 {
        return out;
    }
    for s in segs {
        assert!(s.n == 0 || (s.ir >= 1 && s.src.len() >= (rows - 1) * s.nn + (s.n - 1) * s.ir + 1), "a8 fold: a segment's source is too short");
    }
    // u64 small-word lanes hold fewer than 2^16 rows of products below 2^48
    let small = small && rows < (1 << 16);
    // row i's nonzero coefficients, in vector order: terms[starts[i]..starts[i + 1]]
    let mut starts = Vec::with_capacity(rows + 1);
    let mut terms: Vec<(u64, u64, u32)> = Vec::new();
    starts.push(0usize);
    for i in 0..rows {
        for (g, rho) in rhos.iter().enumerate() {
            let r = rho[i];
            if !r.is_zero() {
                terms.push((r.c0.0, r.c1.0, g as u32));
            }
        }
        starts.push(terms.len());
    }
    let w = w.max(1);
    let t64 = Fp::from_u128(1u128 << 64);
    let c128 = t64.mul(t64);
    let red = |l: u128, h: u64| Fp::from_u128(l).add(Fp::new(h).mul(c128));
    let half = Fp::new(A8_SMALL_HALF);
    // the chunks: (segment, first column) for every w columns of each segment
    let chunks: Vec<(usize, usize)> = segs.iter().enumerate().flat_map(|(si, s)| (0..s.n.div_ceil(w)).map(move |c| (si, c * w))).collect();
    // each chunk's k output slices, so every chunk writes its own columns
    let mut dst: Vec<Vec<&mut [Fp2]>> = (0..chunks.len()).map(|_| Vec::with_capacity(k)).collect();
    for o in out.iter_mut() {
        let mut rest: &mut [Fp2] = o.as_mut_slice();
        let mut ci = 0usize;
        for s in segs {
            let (seg, tail) = std::mem::take(&mut rest).split_at_mut(s.n);
            rest = tail;
            for piece in seg.chunks_mut(w) {
                dst[ci].push(piece);
                ci += 1;
            }
        }
    }
    dst.into_par_iter().zip(chunks.into_par_iter()).for_each_init(A8Scratch::default, |sc, (mut d, (si, c0))| {
        let A8Seg { src, nn, ir, .. } = segs[si];
        let wc = d[0].len();
        // the u128 sums and their overflow counts, per vector: [2 * wc] each;
        // the small-word sums, per vector: four [wc] lanes (the low and high
        // coefficient halves of each component), and the coefficients' sums
        sc.lo.clear();
        sc.lo.resize(k * 2 * wc, 0);
        sc.hi.clear();
        sc.hi.resize(k * 2 * wc, 0);
        if small {
            sc.sm.clear();
            sc.sm.resize(k * 4 * wc, 0);
            sc.csum.clear();
            sc.csum.resize(k * 2, 0);
            sc.vs.resize(wc, 0);
        }
        if ir != 1 {
            sc.row.resize(wc, 0);
        }
        let A8Scratch { lo, hi, sm, csum, vs, row } = sc;
        for i in 0..rows {
            // the slice of the row `pf` rows ahead, one hint per 128-byte line:
            // each row's slice starts a page away from the last one's, which the
            // hardware prefetcher does not follow
            if pf > 0 && ir == 1 && i + pf < rows {
                let nb = (i + pf) * nn + c0;
                let mut o = 0;
                while o < wc {
                    a8_prefetch(&src[nb + o]);
                    o += 16;
                }
            }
            let ts = &terms[starts[i]..starts[i + 1]];
            if ts.is_empty() {
                continue;
            }
            let base = i * nn + c0 * ir;
            let r: &[u64] = if ir == 1 {
                &src[base..base + wc]
            } else {
                for (j, v) in row[..wc].iter_mut().enumerate() {
                    *v = src[base + j * ir];
                }
                &row[..wc]
            };
            // the row chunk's words as x + 2^15, and whether all are small (a
            // chunk whose first word is not small is not looked at further:
            // rows of full-width words, such as all of H's, cost one test)
            let is_small = small && a8_shifted(r[0]) >> 16 == 0 && {
                let mut any_big = 0u64;
                for (o, &v) in vs[..wc].iter_mut().zip(r.iter()) {
                    let t = a8_shifted(v);
                    any_big |= t >> 16;
                    *o = t as u32;
                }
                any_big == 0
            };
            if is_small {
                for &(r0, r1, g) in ts {
                    let g = g as usize;
                    let (l0, h0, l1, h1) = (r0 as u32, (r0 >> 32) as u32, r1 as u32, (r1 >> 32) as u32);
                    let s = &mut sm[g * 4 * wc..(g + 1) * 4 * wc];
                    let (s_l0, s) = s.split_at_mut(wc);
                    let (s_h0, s) = s.split_at_mut(wc);
                    let (s_l1, s_h1) = s.split_at_mut(wc);
                    a8_small_lanes(s_l0, s_h0, s_l1, s_h1, &vs[..wc], l0, h0, l1, h1, neon);
                    csum[2 * g] += r0 as u128;
                    csum[2 * g + 1] += r1 as u128;
                }
            } else {
                for &(r0, r1, g) in ts {
                    let g = g as usize;
                    let (r0, r1) = (r0 as u128, r1 as u128);
                    let lo_g = &mut lo[g * 2 * wc..(g + 1) * 2 * wc];
                    let hi_g = &mut hi[g * 2 * wc..(g + 1) * 2 * wc];
                    for ((l, h), &v) in lo_g.chunks_exact_mut(2).zip(hi_g.chunks_exact_mut(2)).zip(r.iter()) {
                        let v = v as u128;
                        let (s0, o0) = l[0].overflowing_add(r0 * v);
                        l[0] = s0;
                        h[0] += o0 as u64;
                        let (s1, o1) = l[1].overflowing_add(r1 * v);
                        l[1] = s1;
                        h[1] += o1 as u64;
                    }
                }
            }
        }
        for (g, o) in d.iter_mut().enumerate() {
            let (lo_g, hi_g) = (&lo[g * 2 * wc..(g + 1) * 2 * wc], &hi[g * 2 * wc..(g + 1) * 2 * wc]);
            for (j, e) in o.iter_mut().enumerate() {
                *e = Fp2::new(red(lo_g[2 * j], hi_g[2 * j]), red(lo_g[2 * j + 1], hi_g[2 * j + 1]));
            }
            if small {
                // sum_i r_i (x_i + 2^15) = (low lanes) + 2^32 (high lanes), each
                // lane below 2^64; minus 2^15 sum_i r_i over the same rows
                let c = Fp2::new(Fp::from_u128(csum[2 * g]).mul(half), Fp::from_u128(csum[2 * g + 1]).mul(half));
                let s = &sm[g * 4 * wc..(g + 1) * 4 * wc];
                let (s_l0, s_h0, s_l1, s_h1) = (&s[..wc], &s[wc..2 * wc], &s[2 * wc..3 * wc], &s[3 * wc..]);
                for (j, e) in o.iter_mut().enumerate() {
                    let x0 = Fp::from_u128(s_l0[j] as u128 + ((s_h0[j] as u128) << 32));
                    let x1 = Fp::from_u128(s_l1[j] as u128 + ((s_h1[j] as u128) << 32));
                    *e = e.add(Fp2::new(x0, x1)).sub(c);
                }
            }
        }
    });
    out
}

/// zkp-core `pcs::fold_rows_host`, over raw canonical u64 values.
fn fold_rows_host(src: &[u64], rows: usize, n: usize, nn: usize, ir: usize, rhos: &[Vec<Fp2>]) -> Vec<Vec<Fp2>> {
    let k = rhos.len();
    let chunk = 512usize.min(n);
    let n_chunks = (n + chunk - 1) / chunk;
    let parts: Vec<Vec<Vec<Fp2>>> = (0..n_chunks)
        .into_par_iter()
        .map(|ci| {
            let c0 = ci * chunk;
            let w = chunk.min(n - c0);
            let mut out = vec![vec![Fp2::ZERO; w]; k];
            for i in 0..rows {
                let row = &src[i * nn..(i + 1) * nn];
                for (g, rho) in rhos.iter().enumerate() {
                    let r = rho[i];
                    if r.is_zero() {
                        continue;
                    }
                    let o = &mut out[g];
                    for j in 0..w {
                        let v = Fp(row[(c0 + j) * ir]);
                        if v.is_zero() {
                            continue;
                        }
                        o[j] = o[j].add(r.mul_base(v));
                    }
                }
            }
            out
        })
        .collect();
    let mut out = vec![vec![Fp2::ZERO; n]; k];
    for (ci, p) in parts.into_iter().enumerate() {
        let c0 = ci * chunk;
        for g in 0..k {
            for (j, v) in p[g].iter().enumerate() {
                out[g][c0 + j] = *v;
            }
        }
    }
    out
}

// ---------------------------------------------------------------- commits

enum Init<'a> {
    Plain,
    Zk { pads: &'a [Fp], pows: &'a [Fp], q: usize },
}

fn check_shape(params: &PcsParams, data: &[Fp], ntt: &NttTables) -> Result<(usize, usize, usize), String> {
    let n = params.cols();
    let nn = params.enc_cols();
    if data.is_empty() || data.len() % n != 0 {
        return Err(format!("metal: data length {} not a multiple of n = {n}", data.len()));
    }
    if !nn.is_power_of_two() || nn % n != 0 {
        return Err(format!("metal: encoded width {nn} is not a power-of-two multiple of {n}"));
    }
    let log_nn = nn.trailing_zeros();
    if log_nn > ntt.max_log || log_nn > 31 {
        return Err(format!("metal: encoded width 2^{log_nn} exceeds the NTT tables (2^{})", ntt.max_log));
    }
    Ok((n, nn, data.len() / n))
}

fn upload_salts(c: &Ctx, salts: &[[u8; 32]]) -> Result<PBuf, String> {
    let buf = shared_buffer(c, (salts.len() * 32) as u64)?;
    // SAFETY: `buf` holds at least `salts.len() * 32` bytes of CPU-visible shared memory not yet touched by the GPU.
    let dst = unsafe { std::slice::from_raw_parts_mut(buf.contents() as *mut u8, salts.len() * 32) };
    let src = unsafe { std::slice::from_raw_parts(salts.as_ptr() as *const u8, salts.len() * 32) };
    dst.copy_from_slice(src);
    Ok(buf)
}

fn commit_impl(
    params: &PcsParams, data: &[Fp], ntt: &NttTables, init: Init, key: Option<&[u8; 32]>, salts: Option<&[[u8; 32]]>,
) -> Result<(MetalCommit, Vec<Digest>), String> {
    let t0 = std::time::Instant::now();
    let c = ctx()?;
    let (n, nn, rows) = check_shape(params, data, ntt)?;
    if let Some(s) = salts {
        if s.len() != nn {
            return Err(format!("metal salted: salts length {} != nn {nn}", s.len()));
        }
        if key.is_none() {
            return Err("metal salted: SaltedColumn requires a keyed leaf tag".into());
        }
    }
    let (log_n, log_nn) = (n.trailing_zeros(), nn.trailing_zeros());
    let rows64 = rows as u64;
    let timing = std::env::var("HL_METAL_TIMING").map(|v| v == "1").unwrap_or(false);
    objc::rc::autoreleasepool(|| {
        let (tw_f, tw_i) = twiddle_buffers(c, ntt)?;
        let hw = head_twiddle_buffers(c, ntt)?;
        // [A27] the head stages 1..6 by powers of 2 (None: by gl_mul, as before)
        let hx = head_pow2_buffers(c, ntt)?;
        let (hw_f, hw_i) = (hw.as_ref().map(|h| (&h.0, hx.as_ref().map(|x| &x.0))), hw.as_ref().map(|h| (&h.1, hx.as_ref().map(|x| &x.1))));
        let d = upload(c, data)?;
        let t = shared_buffer(c, (rows * n * 8) as u64)?;
        let e = shared_buffer(c, (rows * nn * 8) as u64)?;
        let leaves_buf = shared_buffer(c, (nn * 32) as u64)?;
        let salts_buf = match salts {
            Some(s) => Some(upload_salts(c, s)?),
            None => None,
        };
        // [A28] the chunks' chaining values of the two-pass hash (every word written before it is read)
        let total_hash_bytes = if salts_buf.is_some() { 32 + rows * 8 } else { rows * 8 };
        let chunks = total_hash_bytes.div_ceil(1024);
        let cvs = if hash2_on() && chunks > 1 { Some(shared_buffer(c, (nn * chunks * 32) as u64)?) } else { None };
        let t_setup = t0.elapsed().as_secs_f64();
        let zk_bufs = match &init {
            Init::Plain => None,
            Init::Zk { pads, pows, q } => {
                if pads.len() != rows * q || pows.len() != nn || n + q > nn {
                    return Err(format!("metal zk: pads {} / pows {} / q {q} do not fit rows {rows} n {n} nn {nn}", pads.len(), pows.len()));
                }
                let meta = if crate::zk::host_fast_w2_on() && !pads.is_empty() {
                    Some(pads.len())
                } else {
                    None
                };
                Some((upload(c, pads)?, upload(c, pows)?, *q, meta))
            }
        };
        let ninv = Fp::new(n as u64).inv();
        let mut kw = [0u32; 8];
        if let Some(k) = key {
            for (i, w) in kw.iter_mut().enumerate() {
                *w = u32::from_le_bytes([k[4 * i], k[4 * i + 1], k[4 * i + 2], k[4 * i + 3]]);
            }
        }
        let staged = std::env::var("HL_METAL_STAGED").map(|v| v == "1").unwrap_or(false);
        let fused_rs_fp = if !staged {
            can_encode_fused_rs(c, log_n, log_nn, zk_bufs.as_ref().map(|z| z.2).unwrap_or(0))
        } else {
            None
        };
        if fused_rs_fp.is_some() {
            FUSED_RS_CALLS.fetch_add(1, Ordering::Relaxed);
        }
        trace_detail(|| {
            format!(
                "rows={rows} log_n={log_n} log_nn={log_nn} zk={} keyed={}{}",
                zk_bufs.as_ref().map(|z| z.2).unwrap_or(0),
                key.is_some() as u8,
                if fused_rs_fp.is_some() { " frs=1" } else { "" }
            )
        });
        run_tagged(c, "commit", |enc| {
            if !staged {
                if let Some(fp) = fused_rs_fp {
                    // [OPT-NEXT-1] 3-pass zero-gather DIF-INTT -> DIT-FWD coset RS encoder
                    match &zk_bufs {
                        None => encode_fused_rs(c, fp, enc, &d, &t, None, None, &e, &tw_i, &tw_f, hw.as_ref(), hx.as_ref(), rows64, log_n, log_nn, MODE_PLAIN, 0, ntt.max_log, ninv.0),
                        Some((pb, wb, q, _)) => {
                            encode_fused_rs(c, fp, enc, &d, &t, Some(pb), Some(wb), &e, &tw_i, &tw_f, hw.as_ref(), hx.as_ref(), rows64, log_n, log_nn, MODE_ZK, *q as u64, ntt.max_log, ninv.0)
                        }
                    }
                } else {
                    // M2: two fused passes per transform (see metal_kernels.metal)
                    encode_fused(c, enc, &d, None, None, &t, &tw_i, hw_i, rows64, log_n, log_n, MODE_COPY, 0, ntt.max_log, Some(ninv.0));
                    match &zk_bufs {
                        None => encode_fused(c, enc, &t, None, None, &e, &tw_f, hw_f, rows64, log_nn, log_n, MODE_PLAIN, 0, ntt.max_log, None),
                        Some((pb, wb, q, _)) => {
                            encode_fused(c, enc, &t, Some(pb), Some(wb), &e, &tw_f, hw_f, rows64, log_nn, log_n, MODE_ZK, *q as u64, ntt.max_log, None)
                        }
                    }
                }
                // [A28] the leaves in two passes (HL_A28_HASH; `k_hash_cols[_salted]` with it off or one chunk a column)
                let ha = HashArgs { rows: rows64, nn: nn as u64, keyed: key.is_some() as u32, pad0: 0, key: kw };
                match &salts_buf {
                    Some(sb) => encode_hash_salted(c, enc, &e, sb, &leaves_buf, cvs.as_deref(), &ha),
                    None => encode_hash(c, enc, &e, &leaves_buf, cvs.as_deref(), &ha),
                }
                return Ok(());
            }
            // M1 reference path (HL_METAL_STAGED=1): one dispatch per stage
            // inverse transform of every row: bit-reverse D into T, stages, x 1/n
            enc.set_buffer(0, Some(&d), 0);
            enc.set_buffer(1, Some(&t), 0);
            set_args(enc, 2, &CopyRevArgs { rows: rows64, log_n, pad0: 0 });
            dispatch_2d(c, enc, "k_bitrev_copy", n as u64, rows64);
            encode_stages(c, enc, &t, &tw_i, rows64, log_n, ntt.max_log);
            enc.set_buffer(0, Some(&t), 0);
            set_args(enc, 1, &ScaleArgs { rows: rows64, log_n, pad0: 0, s: ninv.0 });
            dispatch_2d(c, enc, "k_scale", n as u64, rows64);
            // the forward transform's input, written bit-reversed into E
            match &zk_bufs {
                None => {
                    enc.set_buffer(0, Some(&t), 0);
                    enc.set_buffer(1, Some(&e), 0);
                    set_args(enc, 2, &InitArgs { rows: rows64, log_n, log_nn, q: 0 });
                    dispatch_2d(c, enc, "k_init_plain_bitrev", nn as u64, rows64);
                }
                Some((pb, wb, q, _)) => {
                    enc.set_buffer(0, Some(&t), 0);
                    enc.set_buffer(1, Some(pb), 0);
                    enc.set_buffer(2, Some(wb), 0);
                    enc.set_buffer(3, Some(&e), 0);
                    set_args(enc, 4, &InitArgs { rows: rows64, log_n, log_nn, q: *q as u64 });
                    dispatch_2d(c, enc, "k_init_zk_bitrev", nn as u64, rows64);
                }
            }
            encode_stages(c, enc, &e, &tw_f, rows64, log_nn, ntt.max_log);
            // the column leaves
            let ha = HashArgs { rows: rows64, nn: nn as u64, keyed: key.is_some() as u32, pad0: 0, key: kw };
            match &salts_buf {
                Some(sb) => {
                    enc.set_buffer(0, Some(&e), 0);
                    enc.set_buffer(1, Some(sb), 0);
                    enc.set_buffer(2, Some(&leaves_buf), 0);
                    set_args(enc, 3, &ha);
                    dispatch_2d(c, enc, "k_hash_cols_salted", nn as u64, 1);
                }
                None => {
                    enc.set_buffer(0, Some(&e), 0);
                    enc.set_buffer(1, Some(&leaves_buf), 0);
                    set_args(enc, 2, &ha);
                    dispatch_2d(c, enc, "k_hash_cols", nn as u64, 1);
                }
            }
            Ok(())
        })?;
        let t_gpu = t0.elapsed().as_secs_f64();
        if timing {
            // DIAGNOSTIC ONLY: the same GPU parts re-run one by one on SCRATCH
            // buffers (never on `e` or `leaves_buf`, which the result reads)
            let t2 = shared_buffer(c, (rows * n * 8) as u64)?;
            let e2 = shared_buffer(c, (rows * nn * 8) as u64)?;
            let l2 = shared_buffer(c, (nn * 32) as u64)?;
            let part = |f: &dyn Fn(&metal::ComputeCommandEncoderRef)| -> Result<f64, String> {
                let s = std::time::Instant::now();
                run_tagged(c, "diag", |enc| {
                    f(enc);
                    Ok(())
                })?;
                Ok(s.elapsed().as_secs_f64())
            };
            if let Some(fp) = fused_rs_fp {
                let frs = part(&|enc| match &zk_bufs {
                    None => encode_fused_rs(c, fp, enc, &d, &t2, None, None, &e2, &tw_i, &tw_f, hw.as_ref(), hx.as_ref(), rows64, log_n, log_nn, MODE_PLAIN, 0, ntt.max_log, ninv.0),
                    Some((pb, wb, q, _)) => {
                        encode_fused_rs(c, fp, enc, &d, &t2, Some(pb), Some(wb), &e2, &tw_i, &tw_f, hw.as_ref(), hx.as_ref(), rows64, log_n, log_nn, MODE_ZK, *q as u64, ntt.max_log, ninv.0)
                    }
                })?;
                let hash = part(&|enc| {
                    let ha = HashArgs { rows: rows64, nn: nn as u64, keyed: key.is_some() as u32, pad0: 0, key: kw };
                    match &salts_buf {
                        Some(sb) => encode_hash_salted(c, enc, &e2, sb, &l2, cvs.as_deref(), &ha),
                        None => encode_hash(c, enc, &e2, &l2, cvs.as_deref(), &ha),
                    }
                })?;
                eprintln!(
                    "[ZK60-METAL] commit {rows} x 2^{log_n} -> 2^{log_nn} (fused_rs): setup {t_setup:.3} s, gpu total {:.3} s (fused_rs {frs:.3}, hash {hash:.3})",
                    t_gpu - t_setup
                );
            } else {
                let inv = part(&|enc| {
                    encode_fused(c, enc, &d, None, None, &t2, &tw_i, hw_i, rows64, log_n, log_n, MODE_COPY, 0, ntt.max_log, Some(ninv.0));
                })?;
                let init = 0.0f64; // fused into the forward head on the default path
                let fwd = part(&|enc| {
                    encode_fused(c, enc, &t2, None, None, &e2, &tw_f, hw_f, rows64, log_nn, log_n, MODE_PLAIN, 0, ntt.max_log, None);
                })?;
                let hash = part(&|enc| {
                    let ha = HashArgs { rows: rows64, nn: nn as u64, keyed: key.is_some() as u32, pad0: 0, key: kw };
                    match &salts_buf {
                        Some(sb) => {
                            enc.set_buffer(0, Some(&e2), 0);
                            enc.set_buffer(1, Some(sb), 0);
                            enc.set_buffer(2, Some(&l2), 0);
                            set_args(enc, 3, &ha);
                            dispatch_2d(c, enc, "k_hash_cols_salted", nn as u64, 1);
                        }
                        None => {
                            enc.set_buffer(0, Some(&e2), 0);
                            enc.set_buffer(1, Some(&l2), 0);
                            set_args(enc, 2, &ha);
                            dispatch_2d(c, enc, "k_hash_cols", nn as u64, 1);
                        }
                    }
                })?;
                eprintln!(
                    "[ZK60-METAL] commit {rows} x 2^{log_n} -> 2^{log_nn}: setup {t_setup:.3} s, gpu total {:.3} s (inverse {inv:.3}, init {init:.3}, forward {fwd:.3}, hash {hash:.3})",
                    t_gpu - t_setup
                );
            }
        }
        // SAFETY: nn * 32 bytes, completed command buffer
        let raw = unsafe { std::slice::from_raw_parts(leaves_buf.contents() as *const u8, nn * 32) };
        let leaves: Vec<Digest> = raw.chunks_exact(32).map(|ch| ch.try_into().expect("32-byte leaf")).collect();
        let (data, pads) = match zk_bufs {
            Some((pb, _wb, _q, Some(plen))) => (Some(d), Some((pb, plen))),
            Some(_) => (Some(d), None),
            None => (None, None),
        };
        let store = MetalCommit {
            rows,
            n,
            nn,
            ir: params.inv_rate,
            enc: e,
            data,
            pads,
        };
        N_COMMITS.fetch_add(1, Ordering::Relaxed);
        SECS_COMMIT_NS.fetch_add(t0.elapsed().as_nanos() as u64, Ordering::Relaxed);
        BYTES_ENCODED.fetch_add((rows * nn * 8) as u64, Ordering::Relaxed);
        Ok((store, leaves))
    })
}

/// `pcs::commit`'s encode-and-hash on the device.
pub fn metal_commit(params: &PcsParams, data: &[Fp], ntt: &NttTables) -> Result<(MetalCommit, Vec<Digest>), String> {
    commit_impl(params, data, ntt, Init::Plain, None, None)
}

/// `pcs::commit_zk*`'s coset encode-and-hash on the device (UNSALTED leaves;
/// the core salts them), unkeyed (`key = None`) or under a column key.
pub fn metal_commit_zk(
    params: &PcsParams, data: &[Fp], pads: &[Fp], pows: &[Fp], ntt: &NttTables, key: Option<&[u8; 32]>,
) -> Result<(MetalCommit, Vec<Digest>), String> {
    let q = if data.is_empty() { 0 } else { pads.len() / (data.len() / params.cols()).max(1) };
    if q == 0 {
        return Err("metal zk: no pad symbols".into());
    }
    commit_impl(params, data, ntt, Init::Zk { pads, pows, q }, key, None)
}

/// [D109] `pcs::commit_zk_owned_with_tag` under [`zkp_core::hashtag::LeafRule::SaltedColumn`]:
/// coset encode + single-query salted Merkle leaf `H_leaf(salt || col_bytes)` on the device.
pub fn metal_commit_zk_salted(
    params: &PcsParams, data: &[Fp], pads: &[Fp], pows: &[Fp], ntt: &NttTables, salts: &[[u8; 32]], leaf_key: &[u8; 32],
) -> Result<(MetalCommit, Vec<Digest>), String> {
    let q = if data.is_empty() { 0 } else { pads.len() / (data.len() / params.cols()).max(1) };
    if q == 0 {
        return Err("metal zk salted: no pad symbols".into());
    }
    commit_impl(params, data, ntt, Init::Zk { pads, pows, q }, Some(leaf_key), Some(salts))
}

// ------------------------------------------------------- M3: sumcheck rounds

/// The Goldilocks section of `metal_kernels.metal` (everything before the
/// field probe): the SAME field code the commitment kernels use and M0 checks.
fn gl_header() -> &'static str {
    let end = SRC.find("// ------------------------------------------------------------- field probe").expect("metal source layout");
    &SRC[..end]
}

const SC_PRELUDE: &str = r#"
inline ulong gl_neg_sc(ulong a) { return a == 0UL ? 0UL : GL_P - a; }
struct fp2 { ulong c0; ulong c1; };
inline fp2 f2(ulong a, ulong b) { fp2 r; r.c0 = a; r.c1 = b; return r; }
inline fp2 f2_add(fp2 a, fp2 b) { return f2(gl_add(a.c0, b.c0), gl_add(a.c1, b.c1)); }
inline fp2 f2_sub(fp2 a, fp2 b) { return f2(gl_sub(a.c0, b.c0), gl_sub(a.c1, b.c1)); }
inline fp2 f2_neg(fp2 a) { return f2(gl_neg_sc(a.c0), gl_neg_sc(a.c1)); }
// Fp2::mul: (a0 + a1 u)(b0 + b1 u), u^2 = 7. [M4e] Karatsuba: three base
// products, the cross term as (a0 + a1)(b0 + b1) - ac - bd, and 7 bd as
// 8 bd - bd by doublings: the same field elements as Fp2::mul (exact
// arithmetic, every operation returns the canonical word), two products fewer.
inline ulong gl_mul7(ulong x) { ulong x2 = gl_add(x, x); ulong x4 = gl_add(x2, x2); return gl_sub(gl_add(x4, x4), x); }
inline fp2 f2_mul(fp2 a, fp2 b) {
    ulong ac = gl_mul(a.c0, b.c0), bd = gl_mul(a.c1, b.c1);
    ulong cross = gl_mul(gl_add(a.c0, a.c1), gl_add(b.c0, b.c1));
    return f2(gl_add(ac, gl_mul7(bd)), gl_sub(gl_sub(cross, ac), bd));
}
inline fp2 CF(constant ulong *cf, uint i) { return f2(cf[2 * i], cf[2 * i + 1]); }
// [M3b] mixed operands: an extension value times / plus a base-field word
inline fp2 f2_mulb(fp2 a, ulong b) { return f2(gl_mul(a.c0, b), gl_mul(a.c1, b)); }
inline fp2 f2_addb(fp2 a, ulong b) { return f2(gl_add(a.c0, b), a.c1); }
// [M4e] a table's value at point d of the pair's line (lo at 0, hi at 1,
// lo + d (hi - lo) beyond: what the CPU reaches by adding the step d times)
inline ulong ln_base(device const ulong *tabs, ulong lo, ulong hi, uint d, ulong dd) {
    ulong l = tabs[lo];
    if (d == 0u) { return l; }
    ulong h = tabs[hi];
    if (d == 1u) { return h; }
    return gl_add(l, gl_mul(gl_sub(h, l), dd));
}
inline fp2 ln_ext(device const ulong *tabs, ulong lo, ulong hi, uint d, ulong dd) {
    fp2 l = f2(tabs[lo], tabs[lo + 1]);
    if (d == 0u) { return l; }
    fp2 h = f2(tabs[hi], tabs[hi + 1]);
    if (d == 1u) { return h; }
    return f2_add(l, f2_mulb(f2_sub(h, l), dd));
}
"#;

#[allow(dead_code)] // the M3 untyped kernel contract, kept as documentation; since
// [M4e] the generated kernels run one thread per (stride, point) instead (metal_slot.rs)
const SC_ROUND: &str = r#"
struct RoundArgs { ulong nhalf; ulong cap; uint eval_one; uint nthreads; };
// One thread per stride of cube pairs: the round's evaluations at 0..=D along
// each pair's line, exactly as ClosureRounds::round (cur, then cur += dif).
kernel void k_sc_round(device const ulong *tabs [[buffer(0)]],
                       device ulong *part [[buffer(1)]],
                       constant ulong *cf [[buffer(2)]],
                       constant RoundArgs &a [[buffer(3)]],
                       uint gid [[thread_position_in_grid]]) {
    if (gid >= a.nthreads) { return; }
    fp2 acc[SC_D + 1];
    for (uint d = 0; d <= SC_D; d++) { acc[d] = f2(0UL, 0UL); }
    fp2 T[SC_K];
    fp2 dif[SC_K];
    for (ulong i = ulong(gid); i < a.nhalf; i += ulong(a.nthreads)) {
        for (uint t = 0; t < SC_K; t++) {
            ulong lo = (ulong(t) * a.cap + i) * 2UL;
            ulong hi = (ulong(t) * a.cap + i + a.nhalf) * 2UL;
            T[t] = f2(tabs[lo], tabs[lo + 1]);
            dif[t] = f2_sub(f2(tabs[hi], tabs[hi + 1]), T[t]);
        }
        acc[0] = f2_add(acc[0], slot_poly(T, cf));
        for (uint d = 1; d <= SC_D; d++) {
            for (uint t = 0; t < SC_K; t++) { T[t] = f2_add(T[t], dif[t]); }
            if (d != 1u || a.eval_one != 0u) { acc[d] = f2_add(acc[d], slot_poly(T, cf)); }
        }
    }
    for (uint d = 0; d <= SC_D; d++) {
        ulong o = (ulong(gid) * (SC_D + 1) + ulong(d)) * 2UL;
        part[o] = acc[d].c0;
        part[o + 1] = acc[d].c1;
    }
}
"#;

#[repr(C)]
struct RoundArgs {
    half: u64,
    cap: u64,
    eval_one: u32,
    nthreads: u32,
}
#[repr(C)]
struct FoldTabArgs {
    half: u64,
    cap: u64,
    k: u64,
    r0: u64,
    r1: u64,
}

static SC_COMPILE_NS: AtomicU64 = AtomicU64::new(0);
static SC_ROUND_NS: AtomicU64 = AtomicU64::new(0);

/// (seconds compiling generated slot kernels, seconds in device rounds+folds)
pub fn sumcheck_stats() -> (f64, f64) {
    (SC_COMPILE_NS.load(Ordering::Relaxed) as f64 * 1e-9, SC_ROUND_NS.load(Ordering::Relaxed) as f64 * 1e-9)
}

/// [A27] the number of materialized tables of a generated slot kernel source
/// (`#define SC_M m`, `private_block/metal_slot.rs::lin_plan`); 0 without one
fn kernel_m(kernel_src: &str) -> usize {
    let Some(at) = kernel_src.find("#define SC_M ") else { return 0 };
    kernel_src[at + 13..].chars().take_while(|c| c.is_ascii_digit()).collect::<String>().parse().unwrap_or(0)
}

/// [A27] a slot's materialization pipeline (`k_sc_mat`, in the same library as its
/// round kernels: compiled by [`sc_pipelines`]), when its source has one
fn sc_mat_pipeline(c: &Ctx, kernel_src: &str, k: usize, degree: usize, sc_fast: bool) -> Result<Option<ComputePipelineState>, String> {
    if kernel_m(kernel_src) == 0 {
        return Ok(None);
    }
    let sc_def = if sc_fast { "#define SC_SIMD_SOA 1\n" } else { "" };
    let src = format!("{}{SC_PRELUDE}\n{sc_def}#define SC_K {k}\n#define SC_D {degree}\n{kernel_src}", gl_header());
    let key = format!("k_sc_mat\n{src}");
    let cache = c.sc_pipes.lock().map_err(|_| "metal: sumcheck kernel cache poisoned")?;
    cache.get(&key).cloned().map(Some).ok_or_else(|| "metal: the materialization kernel was not compiled".to_string())
}

fn sc_pipelines(c: &Ctx, kernel_src: &str, k: usize, degree: usize, sc_fast: bool) -> Result<(ComputePipelineState, ComputePipelineState), String> {
    // [M4] ONE library compile for both kernels: the round-0 and the later
    // round kernel live in the same generated source, and compiling it once
    // per kernel doubled the (dominant, cold) compile time of a large slot
    let sc_def = if sc_fast { "#define SC_SIMD_SOA 1\n" } else { "" };
    let src = format!("{}{SC_PRELUDE}\n{sc_def}#define SC_K {k}\n#define SC_D {degree}\n{kernel_src}", gl_header());
    let names = ["k_sc_round0", "k_sc_round"];
    let keys = names.map(|n| format!("{n}\n{src}"));
    let mat = kernel_m(kernel_src) > 0;
    let mut cache = c.sc_pipes.lock().map_err(|_| "metal: sumcheck kernel cache poisoned")?;
    if let (Some(p0), Some(p1)) = (cache.get(&keys[0]), cache.get(&keys[1])) {
        return Ok((p0.clone(), p1.clone()));
    }
    // [M4e] DIAGNOSTIC: HL_METAL_DUMP=<dir> writes each compiled slot library
    if let Ok(dir) = std::env::var("HL_METAL_DUMP") {
        let _ = std::fs::write(format!("{dir}/slot_k{k}_d{degree}_{:016x}.metal", src.len() as u64 ^ (kernel_src.len() as u64) << 20), &src);
    }
    let t = std::time::Instant::now();
    let (p0, p1, pm) = objc::rc::autoreleasepool(|| -> Result<(ComputePipelineState, ComputePipelineState, Option<ComputePipelineState>), String> {
        let lib = c.device.new_library_with_source(&src, &CompileOptions::new()).map_err(|e| format!("metal sumcheck compile: {e}"))?;
        let mk = |name: &str| -> Result<ComputePipelineState, String> {
            let f = lib.get_function(name, None).map_err(|e| format!("metal sumcheck function {name}: {e}"))?;
            c.device.new_compute_pipeline_state_with_function(&f).map_err(|e| format!("metal sumcheck pipeline: {e}"))
        };
        Ok((mk(names[0])?, mk(names[1])?, if mat { Some(mk("k_sc_mat")?) } else { None }))
    })?;
    if let Some(pm) = pm {
        cache.insert(format!("k_sc_mat\n{src}"), pm);
    }
    SC_COMPILE_NS.fetch_add(t.elapsed().as_nanos() as u64, Ordering::Relaxed);
    if std::env::var("HL_METAL_TIMING").map(|v| v == "1").unwrap_or(false) {
        eprintln!("[ZK60-METAL] compiled a slot library ({k} tables, degree {degree}, {} B of source, 2 kernels) in {:.3} s", src.len(), t.elapsed().as_secs_f64());
    }
    cache.insert(keys[0].clone(), p0.clone());
    cache.insert(keys[1].clone(), p1.clone());
    Ok((p0, p1))
}

/// **[HOST-FAST-W2 W2-4]** Cached Metal sumcheck pipelines + metadata keyed by
/// the zero-allocation structural topology fingerprint of `SlotIr`.
pub struct CachedSlotPipes {
    topo_key: Arc<[u8]>,
    p0: ComputePipelineState,
    p1: ComputePipelineState,
    p_mat: Option<ComputePipelineState>,
    k: usize,
    degree: usize,
    m: usize,
    de: usize,
    base: Vec<bool>,
    cf_len: usize,
    sc_fast: bool,
}

impl CachedSlotPipes {
    pub fn base(&self) -> &[bool] {
        &self.base
    }
}

/// **[HOST-FAST-W2 W2-4]** Resolve `(p0, p1, p_mat, m, de, base)` from `Ctx::slot_pipe_cache`
/// without generating MSL strings or locking `sc_pipes`. Returns `Ok(None)` when
/// `HL_METAL_DUMP` is set so the caller takes the verbatim dump path.
#[cold]
#[inline(never)]
pub fn slot_pipes_get_or_compile(
    topo_key: Vec<u8>,
    k: usize,
    degree: usize,
    cf_len: usize,
    build_src: impl FnOnce() -> (String, usize, Vec<bool>),
) -> Result<Option<Arc<CachedSlotPipes>>, String> {
    if std::env::var_os("HL_METAL_DUMP").is_some() {
        return Ok(None);
    }
    let c = ctx()?;
    let req_sc_fast = sc_chain_fast_ready(c, degree);
    let topo_key: Arc<[u8]> = Arc::from(topo_key);
    let cache_key = (Arc::clone(&topo_key), req_sc_fast);
    {
        let cache = c.slot_pipe_cache.read().map_err(|_| "metal: slot_pipe_cache poisoned")?;
        if let Some(hit) = cache.get(&cache_key) {
            if hit.k == k && hit.degree == degree && hit.cf_len == cf_len {
                crate::zk::record_host_fast_w2_hit(crate::zk::HF_W2_PIPE_CACHE);
                return Ok(Some(Arc::clone(hit)));
            }
            crate::zk::record_host_fast_w2_fallback(
                crate::zk::HF_W2_FB_PIPE_CACHE,
                "W2-4 pipe cache: metadata mismatch on topo_key hit",
            );
            return Ok(None);
        }
    }
    let (kernel_src, gen_cf_len, base) = build_src();
    if gen_cf_len != cf_len || base.len() != k {
        crate::zk::record_host_fast_w2_fallback(
            crate::zk::HF_W2_FB_PIPE_CACHE,
            "W2-4 pipe cache: cf_len or base.len mismatch on compile",
        );
        return Ok(None);
    }
    let (p0, p1, actual_sc_fast) = sc_pipelines_checked(c, &kernel_src, k, degree, req_sc_fast)?;
    let m = kernel_m(&kernel_src);
    let de = kernel_de(&kernel_src, degree);
    let p_mat = sc_mat_pipeline(c, &kernel_src, k, degree, actual_sc_fast)?;
    let entry = Arc::new(CachedSlotPipes {
        topo_key,
        p0,
        p1,
        p_mat,
        k,
        degree,
        m,
        de,
        base,
        cf_len,
        sc_fast: actual_sc_fast,
    });
    let mut cache = c.slot_pipe_cache.write().map_err(|_| "metal: slot_pipe_cache poisoned")?;
    let stored = cache.entry(cache_key).or_insert_with(|| Arc::clone(&entry));
    Ok(Some(Arc::clone(stored)))
}

/// A sumcheck whose tables live on the Apple GPU and whose round polynomial is
/// the generated MSL function `slot_poly(T, cf)` (`poly_fn`), with `coefs` as
/// `cf`. The same contract as `ClosureRounds` (zkp-core sumcheck/rounds.rs):
/// unmasked evaluations at 0..=degree, folding in most-significant-variable
/// order, and the same s(1) recovery when `recover_one` is set.
pub struct MetalRounds {
    k: usize,
    n_vars: usize,
    degree: usize,
    cap: usize,
    len: usize,
    tabs: PBuf,
    coefs: PBuf,
    /// round 0: typed by field (base tables as one word); rounds 1..: every
    /// table extension-valued (the first fold makes them so)
    pipe0: ComputePipelineState,
    pipe: ComputePipelineState,
    next: usize,
    pending: Option<Vec<Fp2>>,
    recover_one: bool,
    unmasked_claim: Option<Fp2>,
    /// nanoseconds spent in this sumcheck's rounds and folds (diagnostics)
    busy_ns: std::cell::Cell<u64>,
    /// [M4d] the same split (diagnostics): round 0, later rounds, folds
    split_ns: std::cell::Cell<[u64; 3]>,
    /// [M4e] threads per round: log2 cap, pairs per thread and the
    /// threadgroup width (read once)
    cap_log: u32,
    per: usize,
    tg: u64,
    /// [M4e] the partials buffer, sized for round 0 and reused every round
    part: PBuf,
    /// [M4e] a fold not yet run: (its half, its challenge). It is encoded in
    /// the next round's command buffer, ahead of that round; the last fold
    /// runs at once, since the final tables are read after it.
    fold_r: Option<(usize, Fp2)>,
    /// [A12] the slot's tables' device build, not yet run: encoded ahead of
    /// the first command buffer that reads the tables (round 0's, the batch's)
    /// or run alone before the host reads them ([`MetalRounds::try_into_host`])
    prelude: Option<TabBuild>,
    /// [A27] the slot's label for the GPU trace (the generated source's first
    /// comment line: slot number, name, profile, table counts); empty unless
    /// the trace is on
    label: String,
    /// [A27] the degree the kernel evaluates ([`kernel_de`]): the points
    /// `de + 1..=degree` are extrapolated, on the host ([`extrapolate`]) or in the
    /// transcript step; `degree` when every point is evaluated
    de: usize,
    /// [A27] the materialized tables ([`kernel_m`]; `private_block/metal_slot.rs::lin_plan`):
    /// `m` tables of `cap` extension elements in `xtabs` (buffer 4 of the round
    /// kernels), written by `k_sc_mat` ahead of round 0 (`mat_pending` until then)
    /// and folded with the slot's own tables every round. Never read as a final:
    /// the slot's finals are its own `k` tables'.
    m: usize,
    xtabs: Option<PBuf>,
    pipe_mat: Option<ComputePipelineState>,
    mat_pending: bool,
    /// [K9] fast sumcheck chain (`HL_METAL_SC_CHAIN_FAST=1`): SIMD-reduced SoA `part`,
    /// `k_sc_fs_step_v3`, and fused `k_fold_tables_dev3_xy` (skips dead `j == nd` xfold)
    sc_fast: bool,
    /// [HOST-FAST-W2 W2-4] structural topology key for caching `with_host_tail`'s `per_eval`
    topo_key: Option<Arc<[u8]>>,
}

#[repr(C)]
struct MatArgs {
    cap: u64,
}

/// [A27] a slot's materialized tables, prepared: (their count, `k_sc_mat`, the
/// buffer of `m` tables of `cap` elements); `None` when its source has none
fn mat_parts(c: &Ctx, kernel_src: &str, k: usize, degree: usize, cap: usize, sc_fast: bool) -> Result<Option<(usize, ComputePipelineState, PBuf)>, String> {
    let m = kernel_m(kernel_src);
    if m == 0 {
        return Ok(None);
    }
    let pm = sc_mat_pipeline(c, kernel_src, k, degree, sc_fast)?.ok_or("metal: no materialization kernel")?;
    let x = objc::rc::autoreleasepool(|| shared_buffer(c, (m * cap * 16) as u64))?;
    Ok(Some((m, pm, x)))
}

impl MetalRounds {
    /// [A27] install the prepared materialized tables ([`mat_parts`])
    fn install_mat(&mut self, mat: Option<(usize, ComputePipelineState, PBuf)>) {
        if let Some((m, pm, x)) = mat {
            self.m = m;
            self.pipe_mat = Some(pm);
            self.xtabs = Some(x);
            self.mat_pending = true;
        }
    }

    /// [A27] encode `k_sc_mat` (ahead of round 0's kernel, in the same encoder:
    /// the caller clears `mat_pending`, so it runs once)
    fn encode_mat(&self, enc: &metal::ComputeCommandEncoderRef) {
        let (Some(p), Some(x)) = (self.pipe_mat.as_ref(), self.xtabs.as_ref()) else { return };
        enc.set_compute_pipeline_state(p);
        enc.set_buffer(0, Some(&self.tabs), 0);
        enc.set_buffer(1, Some(x), 0);
        enc.set_buffer(2, Some(&self.coefs), 0);
        set_args(enc, 3, &MatArgs { cap: self.cap as u64 });
        let tg = p.max_total_threads_per_threadgroup().min(256).min(self.cap as u64);
        enc.dispatch_threads(MTLSize::new(self.cap as u64, 1, 1), MTLSize::new(tg, 1, 1));
    }

    /// [A27] encode a fold of the materialized tables at `half` (the same kernel as
    /// the slot's own tables', over `xtabs`): by `r` as an argument, or by the
    /// device's challenge at word `roff` of `rbuf`
    fn encode_xfold(&self, c: &Ctx, enc: &metal::ComputeCommandEncoderRef, half: usize, r: Option<Fp2>, rbuf: Option<(&metal::BufferRef, u64)>) {
        let Some(x) = self.xtabs.as_ref() else { return };
        enc.set_buffer(0, Some(x), 0);
        match (r, rbuf) {
            (Some(r), _) => {
                set_args(enc, 1, &FoldTabArgs { half: half as u64, cap: self.cap as u64, k: self.m as u64, r0: r.c0.0, r1: r.c1.0 });
                dispatch_2d(c, enc, fold_kernels().0, half as u64, self.m as u64);
            }
            (None, Some((rb, roff))) => {
                set_args(enc, 1, &FoldDevArgs { half: half as u64, cap: self.cap as u64, k: self.m as u64, roff });
                enc.set_buffer(2, Some(rb), 0);
                dispatch_2d(c, enc, fold_kernels().1, half as u64, self.m as u64);
            }
            _ => {}
        }
    }
}

/// **[A27] the degree a generated slot kernel evaluates** (`#define SC_DE n` in its
/// source, `private_block/metal_slot.rs::evaluated_degree`: the IR's attained degree
/// when it is below the declared one); `degree` (every point) otherwise
fn kernel_de(kernel_src: &str, degree: usize) -> usize {
    let Some(at) = kernel_src.find("#define SC_DE ") else { return degree };
    let digits: String = kernel_src[at + 14..].chars().take_while(|c| c.is_ascii_digit()).collect();
    match digits.parse::<usize>() {
        Ok(de) if de >= 1 && de < degree => de,
        _ => degree,
    }
}

/// [A27] the Lagrange weights of the values `s(de + 1..=degree)` of a polynomial of
/// degree at most `de` from its values `s(0..=de)`: `s(e) = sum_i w[e - de - 1][i] s(i)`,
/// `w = prod_{m != i} (e - m) / (i - m)` (exact in the field)
fn extrapolation_weights(de: usize, degree: usize) -> Vec<Vec<Fp>> {
    (de + 1..=degree)
        .map(|e| {
            (0..=de)
                .map(|i| {
                    let (mut num, mut den) = (Fp::ONE, Fp::ONE);
                    for m in 0..=de {
                        if m != i {
                            num = num.mul(Fp::from_i64(e as i64 - m as i64));
                            den = den.mul(Fp::from_i64(i as i64 - m as i64));
                        }
                    }
                    num.mul(den.inv())
                })
                .collect()
        })
        .collect()
}

/// [A27] `sums[de + 1..]` from `sums[..=de]` ([`extrapolation_weights`])
fn extrapolate(sums: &mut [Fp2], de: usize) {
    let degree = sums.len() - 1;
    if de >= degree {
        return;
    }
    for (j, w) in extrapolation_weights(de, degree).iter().enumerate() {
        let mut acc = Fp2::ZERO;
        for (i, wi) in w.iter().enumerate() {
            acc = acc.add(sums[i].mul_base(*wi));
        }
        sums[de + 1 + j] = acc;
    }
}

/// [A27, tests] [`extrapolate`]
#[cfg(test)]
pub fn extrapolate_for_test(sums: &mut [Fp2], de: usize) {
    extrapolate(sums, de)
}

/// [A27, tests] whether the head's power-of-2 stages apply at NTT tables of
/// `2^max_log` ([`head_pow2_buffers`]), and every exponent's 2^e equals its twiddle
#[cfg(test)]
pub fn head_pow2_for_test(max_log: u32) -> Result<bool, String> {
    let c = ctx()?;
    let ntt = NttTables::new(max_log);
    let Some((f, i)) = head_pow2_buffers(c, &ntt)? else { return Ok(false) };
    let (fw, inv) = ntt.twiddle_tables();
    let sh = max_log - TILE_LOG;
    let pow2 = |e: u32| (0..e).fold(Fp::ONE, |x, _| x.add(x));
    // SAFETY: 32 u32 words each, written once when the buffers were made
    let (ef, ei) = unsafe { (std::slice::from_raw_parts(f.contents() as *const u32, 32), std::slice::from_raw_parts(i.contents() as *const u32, 32)) };
    Ok((0..32usize).all(|j| pow2(ef[j]) == fw[(32 * j) << sh] && pow2(ei[j]) == inv[(32 * j) << sh] && ef[j] < 192 && ei[j] < 192))
}

/// [A27, tests] one sumcheck fold of `k` tables of `cap` words-pairs (`tabs`, the
/// `MetalRounds` layout) at `half` by `r`, on the device: the five-product kernels
/// (`three = false`) or A27's (`true`), the challenge as an argument (`dev = false`)
/// or read from device memory (`true`). Returns the whole table buffer after it.
#[cfg(test)]
pub fn fold_for_test(tabs: &[u64], k: usize, cap: usize, half: usize, r: Fp2, three: bool, dev: bool) -> Result<Vec<u64>, String> {
    let c = ctx()?;
    objc::rc::autoreleasepool(|| {
        let tb = upload(c, &tabs.iter().map(|&w| Fp(w)).collect::<Vec<Fp>>())?;
        let rb = upload(c, &[Fp(5), r.c0, r.c1])?;
        run_tagged(c, "test", |enc| {
            enc.set_buffer(0, Some(&tb), 0);
            if dev {
                set_args(enc, 1, &FoldDevArgs { half: half as u64, cap: cap as u64, k: k as u64, roff: 1 });
                enc.set_buffer(2, Some(&rb), 0);
                dispatch_2d(c, enc, if three { "k_fold_tables_dev3" } else { "k_fold_tables_dev" }, half as u64, k as u64);
            } else {
                set_args(enc, 1, &FoldTabArgs { half: half as u64, cap: cap as u64, k: k as u64, r0: r.c0.0, r1: r.c1.0 });
                dispatch_2d(c, enc, if three { "k_fold_tables3" } else { "k_fold_tables" }, half as u64, k as u64);
            }
            Ok(())
        })?;
        Ok(as_u64s(&tb, tabs.len()).to_vec())
    })
}

/// [A27] the trace label of a generated slot kernel source (its first line)
fn slot_label(kernel_src: &str) -> String {
    if !trace_on() {
        return String::new();
    }
    kernel_src.lines().find(|l| l.starts_with("// slot")).unwrap_or("").trim_start_matches("// ").replace('\t', " ")
}

/// **[A27] `HL_A27_FOLD`** (default on; `0`: `k_fold_tables` / `k_fold_tables_dev`,
/// as before): the sumcheck folds by `k_fold_tables3` / `k_fold_tables_dev3`, the
/// step `r (hi - lo)` as three base products (Karatsuba) instead of five, and two
/// when its imaginary part is zero (a base-field table's first fold). The same
/// canonical words (`metal_kernels.metal`; `a27_` tests). Returns (the host-challenge
/// fold, the device-challenge fold).
#[cfg(test)]
static A27_FOLD_TEST: AtomicUsize = AtomicUsize::new(0);

#[cfg(test)]
pub fn set_a27_fold_for_test(on: Option<bool>) -> Option<bool> {
    let v = match on {
        None => 0,
        Some(false) => 1,
        Some(true) => 2,
    };
    match A27_FOLD_TEST.swap(v, Ordering::Relaxed) {
        1 => Some(false),
        2 => Some(true),
        _ => None,
    }
}

fn a27_fold_on() -> bool {
    #[cfg(test)]
    match A27_FOLD_TEST.load(Ordering::Relaxed) {
        1 => return false,
        2 => return true,
        _ => {}
    }
    static ON: OnceLock<bool> = OnceLock::new();
    *ON.get_or_init(|| std::env::var("HL_A27_FOLD").map(|v| v != "0").unwrap_or(true))
}

fn fold_kernels() -> (&'static str, &'static str) {
    if a27_fold_on() {
        ("k_fold_tables3", "k_fold_tables_dev3")
    } else {
        ("k_fold_tables", "k_fold_tables_dev")
    }
}

/// threads of a round over `half` pairs (the per-thread pair count and the cap)
fn sc_threads(half: usize, per: usize, cap_log: u32) -> usize {
    (half / per).clamp(1, 1 << cap_log)
}

/// `Ok(None)`: a table the kernel keeps as a base-field word has a nonzero
/// imaginary part, so the typed kernel does not apply; the caller keeps the CPU.
pub fn metal_rounds(kernel_src: &str, tables: &[Vec<Fp2>], degree: usize, coefs: &[Fp2], base: &[bool]) -> Result<Option<MetalRounds>, String> {
    let c = ctx()?;
    if tables.is_empty() || degree == 0 {
        return Err("metal sumcheck: no tables or degree 0".into());
    }
    let cap = tables[0].len();
    if !cap.is_power_of_two() || cap < 2 || tables.iter().any(|t| t.len() != cap) {
        return Err("metal sumcheck: table lengths".into());
    }
    let k = tables.len();
    if base.len() != k {
        return Err("metal sumcheck: base flags".into());
    }
    let sc_fast = sc_chain_fast_ready(c, degree);
    let (pipe0, pipe, sc_fast) = sc_pipelines_checked(c, kernel_src, k, degree, sc_fast)?;
    let t_setup = std::time::Instant::now();
    objc::rc::autoreleasepool(|| {
        // the tables straight into shared memory, one table per rayon task
        let tabs = shared_buffer(c, (k * cap * 16) as u64)?;
        {
            // SAFETY: k * cap * 2 u64 of shared, CPU-visible memory, written
            // once here before any GPU use; tasks write disjoint table ranges.
            let dst = unsafe { std::slice::from_raw_parts_mut(tabs.contents() as *mut u64, k * cap * 2) };
            let typed_ok: bool = dst
                .par_chunks_mut(cap * 2)
                .zip(tables.par_iter())
                .zip(base.par_iter())
                .map(|((d, t), &b)| {
                    let mut ok = true;
                    for (pair, v) in d.chunks_exact_mut(2).zip(t.iter()) {
                        pair[0] = v.c0.0;
                        pair[1] = v.c1.0;
                        ok &= !b || v.c1.0 == 0;
                    }
                    ok
                })
                .reduce(|| true, |a, b| a && b);
            if !typed_ok {
                return Ok(None);
            }
        }
        if std::env::var("HL_METAL_TIMING").map(|v| v == "1").unwrap_or(false) {
            eprintln!("[ZK60-METAL] sumcheck setup: {k} tables x 2^{} in {:.4} s", cap.trailing_zeros(), t_setup.elapsed().as_secs_f64());
        }
        let parts = rounds_parts(c, cap, degree, coefs, sc_fast)?;
        let mat = mat_parts(c, kernel_src, k, degree, cap, sc_fast)?;
        let mut r = assemble_rounds(tabs, k, cap, degree, pipe0, pipe, parts, sc_fast);
        r.label = slot_label(kernel_src);
        r.de = kernel_de(kernel_src, degree);
        r.install_mat(mat);
        Ok(Some(r))
    })
}

/// the coefficient buffer, the thread settings and the partials buffer of a
/// device sumcheck (everything but its tables)
struct RoundsParts {
    coefs: PBuf,
    cap_log: u32,
    per: usize,
    tg: u64,
    part: PBuf,
}

fn rounds_parts(c: &Ctx, cap: usize, degree: usize, coefs: &[Fp2], sc_fast: bool) -> Result<RoundsParts, String> {
    let mut cf: Vec<Fp> = coefs.iter().flat_map(|v| [v.c0, v.c1]).collect();
    if cf.is_empty() {
        cf.push(Fp::ZERO);
    }
    let coefs = upload(c, &cf)?;
    // [M4e] one pair per thread up to 2^17 strides, groups of 64 (measured
    // on slot 14's later rounds; HL_METAL_SC_THREADS / _PER / _TG override)
    let cap_log: u32 = std::env::var("HL_METAL_SC_THREADS").ok().and_then(|v| v.parse().ok()).unwrap_or(17).clamp(8, 22);
    let per: usize = std::env::var("HL_METAL_SC_PER").ok().and_then(|v| v.parse().ok()).unwrap_or(1).max(1);
    let tg: u64 = sc_tg_env();
    let t0n = sc_threads(cap / 2, per, cap_log);
    let entries = if sc_fast { t0n.div_ceil(32) } else { t0n };
    let part = shared_buffer(c, (entries * (degree + 1) * 16) as u64)?;
    Ok(RoundsParts { coefs, cap_log, per, tg, part })
}

fn assemble_rounds(tabs: PBuf, k: usize, cap: usize, degree: usize, pipe0: ComputePipelineState, pipe: ComputePipelineState, p: RoundsParts, sc_fast: bool) -> MetalRounds {
    MetalRounds {
        k,
        n_vars: cap.trailing_zeros() as usize,
        degree,
        cap,
        len: cap,
        tabs,
        coefs: p.coefs,
        pipe0,
        pipe,
        next: 0,
        pending: None,
        recover_one: false,
        unmasked_claim: None,
        busy_ns: std::cell::Cell::new(0),
        split_ns: std::cell::Cell::new([0; 3]),
        cap_log: p.cap_log,
        per: p.per,
        tg: p.tg,
        part: p.part,
        fold_r: None,
        prelude: None,
        label: String::new(),
        de: degree,
        m: 0,
        xtabs: None,
        pipe_mat: None,
        mat_pending: false,
        sc_fast,
        topo_key: None,
    }
}

/// **[ZK60-METAL M4i]** A slot's `k` tables of `cap` extension elements in ONE
/// pooled shared buffer, written IN PLACE by the slot's table builder and then
/// handed to [`metal_rounds_owned`]: no host vector per table (whose fresh,
/// recycled pages macOS zeroes first) and no copy into device memory. The
/// buffer is viewed as `[Fp2]`, so the constructor checks that `Fp2` is the two
/// words `c0, c1` and refuses otherwise (the caller then builds host vectors as
/// before). A pooled buffer holds stale words, so the builder writes every
/// element of every table.
pub struct MetalTables {
    buf: PBuf,
    k: usize,
    cap: usize,
    /// [A12] `Some(ok)` once a device build ([`MetalTables::build_planned`])
    /// has checked every table round 0 keeps as a base-field word (`ok`: all
    /// their words have `c1 = 0`); `None`: [`metal_rounds_owned`] checks on
    /// the host, as before
    typed: Option<bool>,
    /// [A12] the tables the device is to build, by table index
    plan: Vec<TabJob>,
    /// [A12] a device build planned and prepared but not yet run: it runs
    /// ahead of the slot's first round ([`metal_rounds_owned`] hands it to the
    /// rounds) or alone ([`MetalTables::flush`]) before anything reads a table
    pending: Option<TabBuild>,
}

impl MetalTables {
    pub fn new(k: usize, cap: usize) -> Result<MetalTables, String> {
        if std::mem::size_of::<Fp2>() != 16 || std::mem::offset_of!(Fp2, c0) != 0 || std::mem::offset_of!(Fp2, c1) != 8 || std::mem::align_of::<Fp2>() > 8 {
            return Err("metal tables: Fp2 is not the two words c0, c1".into());
        }
        if k == 0 || cap < 2 || !cap.is_power_of_two() {
            return Err("metal tables: table count or length".into());
        }
        let c = ctx()?;
        let buf = objc::rc::autoreleasepool(|| shared_buffer(c, (k * cap * 16) as u64))?;
        Ok(MetalTables { buf, k, cap, typed: None, plan: Vec::new(), pending: None })
    }

    /// the `k` tables as disjoint mutable slices of `cap` elements each ([A12]
    /// a host write of every table: any device build's plan, pending build and
    /// base check are dropped)
    pub fn tables_mut(&mut self) -> Vec<&mut [Fp2]> {
        self.typed = None;
        self.plan.clear();
        self.pending = None;
        // SAFETY: `k * cap * 16` bytes of shared, CPU-visible memory owned by
        // `self` (page-aligned, so aligned for `Fp2`; the layout was checked in
        // `new`) and not in use by the GPU; any two words are an `Fp2` value,
        // and the builder overwrites every element before anything reads it.
        let all = unsafe { std::slice::from_raw_parts_mut(self.buf.contents() as *mut Fp2, self.k * self.cap) };
        all.chunks_mut(self.cap).collect()
    }

    /// host copies of the tables (the CPU path when the device declines)
    pub fn to_vecs(&self) -> Vec<Vec<Fp2>> {
        assert!(self.pending.is_none(), "[ZK60-METAL A12] the tables were read before their deferred device build ran");
        // SAFETY: as in `tables_mut`, read-only, after the builder wrote them
        let all = unsafe { std::slice::from_raw_parts(self.buf.contents() as *const Fp2, self.k * self.cap) };
        all.chunks(self.cap).map(|t| t.to_vec()).collect()
    }
}

/// [`metal_rounds`] over tables already in device memory ([`MetalTables`]).
/// `Err((Some(tables), None))`: a table the kernel keeps as a base-field word has a
/// nonzero imaginary part (the typed kernel does not apply; the CPU runs);
/// `Err((Some(tables), Some(e)))`: a device error after any deferred build flushed;
/// `Err((None, Some(e)))`: a deferred table build failed to flush, so the device
/// buffer is unusable and the caller must rebuild tables on the host.
pub fn metal_rounds_owned(kernel_src: &str, t: MetalTables, degree: usize, coefs: &[Fp2], base: &[bool]) -> Result<MetalRounds, (Option<MetalTables>, Option<String>)> {
    // [A12] a decline hands the tables to the host: a deferred device build
    // runs first; if the flush fails, drop the unusable buffer and let the
    // caller rebuild on host (or fail closed under HL_GPU_REQUIRED=1).
    let fail = |mut t: MetalTables, why: Option<String>| -> Result<MetalRounds, (Option<MetalTables>, Option<String>)> {
        if let Err(e) = t.flush() {
            let msg = match why {
                Some(w) => format!("[ZK60-METAL A12] a deferred table build failed before a decline ({w}): {e}"),
                None => format!("[ZK60-METAL A12] a deferred table build failed before a decline: {e}"),
            };
            return Err((None, Some(msg)));
        }
        Err((Some(t), why))
    };
    let c = match ctx() {
        Ok(c) => c,
        Err(e) => return fail(t, Some(e)),
    };
    if degree == 0 || base.len() != t.k {
        return fail(t, Some("metal sumcheck: degree 0 or base flags".into()));
    }
    let sc_fast = sc_chain_fast_ready(c, degree);
    let (pipe0, pipe, sc_fast) = match sc_pipelines_checked(c, kernel_src, t.k, degree, sc_fast) {
        Ok(p) => p,
        Err(e) => return fail(t, Some(e)),
    };
    let t_setup = std::time::Instant::now();
    let (k, cap) = (t.k, t.cap);
    // the base-typing check the copy made, on the tables in place ([A12] or
    // its answer from the device build, which checked the same words)
    let typed_ok = match t.typed {
        Some(ok) => ok,
        None => {
            // SAFETY: as in `MetalTables::to_vecs`
            let all = unsafe { std::slice::from_raw_parts(t.buf.contents() as *const Fp2, k * cap) };
            all.par_chunks(cap).zip(base.par_iter()).all(|(tab, &b)| !b || tab.iter().all(|v| v.c1.0 == 0))
        }
    };
    if !typed_ok {
        return fail(t, None);
    }
    if std::env::var("HL_METAL_TIMING").map(|v| v == "1").unwrap_or(false) {
        eprintln!("[ZK60-METAL] sumcheck setup (tables in place): {k} tables x 2^{} in {:.4} s", cap.trailing_zeros(), t_setup.elapsed().as_secs_f64());
    }
    let parts = match objc::rc::autoreleasepool(|| rounds_parts(c, cap, degree, coefs, sc_fast)) {
        Ok(p) => p,
        Err(e) => return fail(t, Some(e)),
    };
    let mat = match mat_parts(c, kernel_src, k, degree, cap, sc_fast) {
        Ok(m) => m,
        Err(e) => return fail(t, Some(e)),
    };
    let MetalTables { buf, pending, .. } = t;
    let mut r = assemble_rounds(buf, k, cap, degree, pipe0, pipe, parts, sc_fast);
    r.label = slot_label(kernel_src);
    r.de = kernel_de(kernel_src, degree);
    // [A12] the deferred build runs ahead of the first round
    r.prelude = pending;
    // [A27] the materialized tables (prepared above: a failure there declined)
    r.install_mat(mat);
    Ok(r)
}

/// **[HOST-FAST-W2 W2-4]** [`metal_rounds`] using pre-resolved [`CachedSlotPipes`]
/// (skipping MSL generation, `sc_pipes` Mutex, and 100 KB string hashing).
#[inline(never)]
pub fn metal_rounds_cached(cached: &CachedSlotPipes, label: String, tables: &[Vec<Fp2>], degree: usize, coefs: &[Fp2]) -> Result<Option<MetalRounds>, String> {
    let c = ctx()?;
    if tables.is_empty() || degree == 0 {
        return Err("metal sumcheck: no tables or degree 0".into());
    }
    let cap = tables[0].len();
    if !cap.is_power_of_two() || cap < 2 || tables.iter().any(|t| t.len() != cap) {
        return Err("metal sumcheck: table lengths".into());
    }
    let k = tables.len();
    if cached.k != k || cached.degree != degree || cached.base.len() != k || cached.cf_len != coefs.len() {
        return Err("metal sumcheck: cached pipe metadata mismatch".into());
    }
    let sc_fast = cached.sc_fast;
    let t_setup = std::time::Instant::now();
    objc::rc::autoreleasepool(|| {
        let tabs = shared_buffer(c, (k * cap * 16) as u64)?;
        {
            // SAFETY: k * cap * 2 u64 of shared, CPU-visible memory, written
            // once here before any GPU use; tasks write disjoint table ranges.
            let dst = unsafe { std::slice::from_raw_parts_mut(tabs.contents() as *mut u64, k * cap * 2) };
            let typed_ok: bool = dst
                .par_chunks_mut(cap * 2)
                .zip(tables.par_iter())
                .zip(cached.base.par_iter())
                .map(|((d, t), &b)| {
                    let mut ok = true;
                    for (pair, v) in d.chunks_exact_mut(2).zip(t.iter()) {
                        pair[0] = v.c0.0;
                        pair[1] = v.c1.0;
                        ok &= !b || v.c1.0 == 0;
                    }
                    ok
                })
                .reduce(|| true, |a, b| a && b);
            if !typed_ok {
                return Ok(None);
            }
        }
        if std::env::var("HL_METAL_TIMING").map(|v| v == "1").unwrap_or(false) {
            eprintln!("[ZK60-METAL] sumcheck setup: {k} tables x 2^{} in {:.4} s", cap.trailing_zeros(), t_setup.elapsed().as_secs_f64());
        }
        let parts = rounds_parts(c, cap, degree, coefs, sc_fast)?;
        let mat = if cached.m > 0 {
            let pm = cached.p_mat.clone().ok_or("metal: no cached materialization kernel")?;
            let x = shared_buffer(c, (cached.m * cap * 16) as u64)?;
            Some((cached.m, pm, x))
        } else {
            None
        };
        let mut r = assemble_rounds(tabs, k, cap, degree, cached.p0.clone(), cached.p1.clone(), parts, sc_fast);
        r.label = label;
        r.de = cached.de;
        r.topo_key = Some(Arc::clone(&cached.topo_key));
        r.install_mat(mat);
        Ok(Some(r))
    })
}

/// **[HOST-FAST-W2 W2-4]** [`metal_rounds_owned`] using pre-resolved [`CachedSlotPipes`].
#[inline(never)]
pub fn metal_rounds_owned_cached(
    cached: &CachedSlotPipes,
    label: String,
    t: MetalTables,
    degree: usize,
    coefs: &[Fp2],
) -> Result<MetalRounds, (Option<MetalTables>, Option<String>)> {
    let fail = |mut t: MetalTables, why: Option<String>| -> Result<MetalRounds, (Option<MetalTables>, Option<String>)> {
        if let Err(e) = t.flush() {
            let msg = match why {
                Some(w) => format!("[ZK60-METAL A12] a deferred table build failed before a decline ({w}): {e}"),
                None => format!("[ZK60-METAL A12] a deferred table build failed before a decline: {e}"),
            };
            return Err((None, Some(msg)));
        }
        Err((Some(t), why))
    };
    let c = match ctx() {
        Ok(c) => c,
        Err(e) => return fail(t, Some(e)),
    };
    if degree == 0 || cached.k != t.k || cached.degree != degree || cached.base.len() != t.k || cached.cf_len != coefs.len() {
        return fail(t, Some("metal sumcheck: cached pipe metadata mismatch".into()));
    }
    let sc_fast = cached.sc_fast;
    let t_setup = std::time::Instant::now();
    let (k, cap) = (t.k, t.cap);
    let typed_ok = match t.typed {
        Some(ok) => ok,
        None => {
            // SAFETY: as in `MetalTables::to_vecs`
            let all = unsafe { std::slice::from_raw_parts(t.buf.contents() as *const Fp2, k * cap) };
            all.par_chunks(cap).zip(cached.base.par_iter()).all(|(tab, &b)| !b || tab.iter().all(|v| v.c1.0 == 0))
        }
    };
    if !typed_ok {
        return fail(t, None);
    }
    if std::env::var("HL_METAL_TIMING").map(|v| v == "1").unwrap_or(false) {
        eprintln!("[ZK60-METAL] sumcheck setup (tables in place): {k} tables x 2^{} in {:.4} s", cap.trailing_zeros(), t_setup.elapsed().as_secs_f64());
    }
    let parts = match objc::rc::autoreleasepool(|| rounds_parts(c, cap, degree, coefs, sc_fast)) {
        Ok(p) => p,
        Err(e) => return fail(t, Some(e)),
    };
    let mat = if cached.m > 0 {
        let pm = match cached.p_mat.clone() {
            Some(p) => p,
            None => return fail(t, Some("metal: no cached materialization kernel".into())),
        };
        let x = match objc::rc::autoreleasepool(|| shared_buffer(c, (cached.m * cap * 16) as u64)) {
            Ok(b) => b,
            Err(e) => return fail(t, Some(e)),
        };
        Some((cached.m, pm, x))
    } else {
        None
    };
    let MetalTables { buf, pending, .. } = t;
    let mut r = assemble_rounds(buf, k, cap, degree, cached.p0.clone(), cached.p1.clone(), parts, sc_fast);
    r.label = label;
    r.de = cached.de;
    r.topo_key = Some(Arc::clone(&cached.topo_key));
    r.prelude = pending;
    r.install_mat(mat);
    Ok(r)
}

// ------------------------------------ [A12] the device slots' tables, built on the device
//
// (`docs/zkmatrix-poc/ZK60_EFFICIENCY_PLAN_20261105.md`, item A12;
// `results/zk60_effplan_20261105/a12/README.md`.)
//
// WHAT. A device slot's tables (`private_block/argument.rs`, `build_tables_device`)
// written by two kernels instead of the host builder (`build_tables_into`):
// * an eq cube as the product of its point's two half tables, entry `x` being
//   `hi[y >> p_lo] * lo[y & (2^p_lo - 1)]` with `y = (x >> shift) & (2^p - 1)`
//   (the host's `eq_cube_split_into`, with the host's own half tables);
// * a committed plane's table, gathered from the committed rows through the
//   inverse bit map the host builder precomputes, `out[x] = sum_z eqf[z] *
//   v(inv(x & used) | zbits[z])` with `v(idx) = sum_s coef_s * data[off_s + idx]`
//   (the host's `priv_table_fill`; a plain store, `v(inv(x & used))`, when no
//   coordinate is fixed).
// The rows are read where they already are: `A`'s and `H`'s from their
// commitments' own device copies (`MetalCommit::resident_rows`, registered by
// `prove_core` for its slots), anything else through a no-copy view of the host
// slice's pages (or a pooled copy if Metal refuses the view). Mapping a fresh
// view of a 330 MB matrix for every slot cost about 2.2 ms of residency each
// (`results/zk60_effplan_20261105/a12/README.md`). Public tables, and any table
// the plan leaves out, are written by the host first (disjoint words; the
// device reads none of them). The build is then encoded AHEAD OF THE SLOT'S
// FIRST ROUND, in its own encoder of that round's (or batch's) command buffer
// (`MetalRounds::prelude`), so it costs no command buffer and no queue wait of
// its own; or, `HL_METAL_DEVICE_TABLES=sync`, in a command buffer of its own.
//
// WHY NO BYTE CAN MOVE. Every word is the canonical Goldilocks representative
// of the same field element the host builder writes: the same formula over the
// same inputs (the half tables, the bit maps, the eq weights and the slice
// coefficients are the host builder's own, made on the host), the same exact
// field operations (`gl_header` and `SC_PRELUDE`, the commit and round kernels'
// own), only the order of exact additions may differ. The resident copy is the
// copy the commitment encoded and its openings fold, of the same slice, and
// the slice cannot change while it is registered (it is borrowed). The base
// check `metal_rounds_owned` makes on the host is made by construction for the
// device's tables (a deferred build) or by the device (its own command
// buffer), and by the host for the host's; a deferred table the device then
// flags refuses the attempt. Nothing reads a table before the command buffer
// that built it completed. The tests compare every word of every table of every
// slot with the host builders (W16R2 8B, the W16R2 rung), in both forms, and
// prove the rung golden in every mode.

const TAB_SRC: &str = r#"
// [A12] the device slots' tables (gpu/metal.rs, TAB_SRC)
struct TabEqArgs {
    ulong out_off;   // the table's first word in `tabs`
    ulong cap;       // its length, elements
    ulong mask;      // 2^p - 1
    uint shift;      // n - start - p
    uint p_lo;       // the bottom half of the point
    uint hi_off;     // the top half's eq table in `aux64`, words
    uint lo_off;     // the bottom half's, words
    uint check;      // a table round 0 keeps as a base-field word
    uint pad0;
};
kernel void k_tab_eq(device ulong *tabs [[buffer(0)]],
                     device const ulong *aux64 [[buffer(1)]],
                     device atomic_uint *flag [[buffer(2)]],
                     constant TabEqArgs &a [[buffer(3)]],
                     uint gid [[thread_position_in_grid]]) {
    ulong x = ulong(gid);
    if (x >= a.cap) { return; }
    ulong y = (x >> a.shift) & a.mask;
    ulong h = ulong(a.hi_off) + 2UL * (y >> a.p_lo);
    ulong l = ulong(a.lo_off) + 2UL * (y & ((1UL << a.p_lo) - 1UL));
    fp2 v = f2_mul(f2(aux64[h], aux64[h + 1UL]), f2(aux64[l], aux64[l + 1UL]));
    ulong o = a.out_off + 2UL * x;
    tabs[o] = v.c0;
    tabs[o + 1UL] = v.c1;
    if (a.check != 0u && v.c1 != 0UL) { atomic_fetch_or_explicit(flag, 1u, memory_order_relaxed); }
}

struct TabPlaneArgs {
    ulong out_off;   // the table's first word in `tabs`
    ulong cap;       // its length, elements
    ulong used;      // the cube variables the plane reads
    ulong base;      // the committed data's first word in its view
    uint xlo;        // the low half of a cube index, bits
    uint nz;         // 2^(fixed coordinates); 0: a plain store, no eq weight
    uint ns;         // slices
    uint one;        // one slice, coefficient 1
    uint inv_lo;     // the inverse bit map's low half in `aux32`
    uint inv_hi;     // its high half
    uint zb;         // the fixed coordinates' index bits in `aux32`
    uint sl;         // the slices in `aux64`: (offset, c0, c1) each
    uint eqf;        // the fixed coordinates' eq table in `aux64`, words
    uint check;      // a table round 0 keeps as a base-field word
};
// sum over the slices of coef * data[off + idx], from zero (`priv_table_fill`'s fold)
inline fp2 tab_val(device const ulong *data, device const ulong *aux64, constant TabPlaneArgs &a, ulong idx) {
    if (a.one != 0u) { return f2(data[a.base + aux64[a.sl] + idx], 0UL); }
    fp2 v = f2(0UL, 0UL);
    for (uint s = 0u; s < a.ns; s++) {
        ulong w = ulong(a.sl) + 3UL * ulong(s);
        v = f2_add(v, f2_mulb(f2(aux64[w + 1UL], aux64[w + 2UL]), data[a.base + aux64[w] + idx]));
    }
    return v;
}
kernel void k_tab_plane(device ulong *tabs [[buffer(0)]],
                        device const ulong *data [[buffer(1)]],
                        device const uint *aux32 [[buffer(2)]],
                        device const ulong *aux64 [[buffer(3)]],
                        device atomic_uint *flag [[buffer(4)]],
                        constant TabPlaneArgs &a [[buffer(5)]],
                        uint gid [[thread_position_in_grid]]) {
    ulong x = ulong(gid);
    if (x >= a.cap) { return; }
    ulong xu = x & a.used;
    ulong im = ulong(aux32[a.inv_hi + uint(xu >> a.xlo)]) | ulong(aux32[a.inv_lo + uint(xu & ((1UL << a.xlo) - 1UL))]);
    fp2 v;
    if (a.nz == 0u) {
        v = tab_val(data, aux64, a, im);
    } else {
        v = f2(0UL, 0UL);
        for (uint z = 0u; z < a.nz; z++) {
            ulong e = ulong(a.eqf) + 2UL * ulong(z);
            v = f2_add(v, f2_mul(f2(aux64[e], aux64[e + 1UL]), tab_val(data, aux64, a, im | ulong(aux32[a.zb + z]))));
        }
    }
    ulong o = a.out_off + 2UL * x;
    tabs[o] = v.c0;
    tabs[o + 1UL] = v.c1;
    if (a.check != 0u && v.c1 != 0UL) { atomic_fetch_or_explicit(flag, 1u, memory_order_relaxed); }
}
"#;

/// [HOST-FAST H6] standalone MSL source for `k_tab_pub_gen`, compiled lazily
/// only when a `PubGen` job is planned so a driver compile failure never
/// declines A12's `k_tab_eq` / `k_tab_plane` builds.
const TAB_PUB_GEN_SRC: &str = r#"
#include <metal_stdlib>
using namespace metal;

struct TabPubGenArgs {
    ulong out_off;    // the table's first word in `tabs`
    ulong cap;        // its length, elements
    uint kind;        // 0=Box, 1=GroupCol, 2=Causal, 3=Repeat, 4=HeadQ, 5=HeadHt, 6=HeadS, 7=Rope, 8=ConstOne
    uint shift;       // right-shift for lifted support indicators (rep = 1 << shift), or is_sin (0/1) for Rope
    uint rows_live;   // live rows (Box/GroupCol) or tokens (Head*/Rope)
    uint cols_live;   // live cols (Box/GroupCol) or group = q_heads / kv_heads (Head*/Rope; 1 for Kv)
    uint row_stride;  // row stride (Box/GroupCol), t_pad (Causal/HeadHt/HeadS), or head_dim (HeadQ/Rope)
    uint vals_off;    // offset into `aux64` (GroupCol/Repeat/Rope)
    uint vals_len;    // length in `aux64` (GroupCol/Repeat/Rope)
    uint aux_a;       // h_pad (Head*) or heads (Rope: h_pad for Q, kv_heads for Kv)
    uint aux_b;       // slots_per_kv_group = h_pad / kv_heads (Head*/Rope; 1 for Kv)
    uint pad0;
};
kernel void k_tab_pub_gen(device ulong *tabs [[buffer(0)]],
                          device const ulong *aux64 [[buffer(1)]],
                          constant TabPubGenArgs &a [[buffer(2)]],
                          uint gid [[thread_position_in_grid]]) {
    ulong x = ulong(gid);
    if (x >= a.cap) { return; }
    ulong val = 0UL;
    if (a.kind == 0u) {
        ulong idx = x >> a.shift;
        ulong rs = ulong(a.row_stride);
        ulong r = idx / rs;
        ulong c = idx % rs;
        val = (r < ulong(a.rows_live) && c < ulong(a.cols_live)) ? 1UL : 0UL;
    } else if (a.kind == 1u) {
        ulong rs = ulong(a.row_stride);
        ulong r = x / rs;
        ulong c = x % rs;
        val = (r < ulong(a.rows_live) && c < ulong(a.cols_live)) ? aux64[ulong(a.vals_off) + c] : 0UL;
    } else if (a.kind == 2u) {
        ulong t = ulong(a.row_stride);
        val = ((x % t) <= ((x / t) % t)) ? 1UL : 0UL;
    } else if (a.kind == 3u) {
        val = aux64[ulong(a.vals_off) + (x % ulong(a.vals_len))];
    } else if (a.kind == 4u) {
        ulong idx = x >> a.shift;
        ulong dh = ulong(a.row_stride);
        ulong hp = ulong(a.aux_a);
        ulong q_pad = hp * dh;
        ulong t = idx / q_pad;
        ulong sl = (idx / dh) % hp;
        val = (t < ulong(a.rows_live) && (sl % ulong(a.aux_b)) < ulong(a.cols_live)) ? 1UL : 0UL;
    } else if (a.kind == 5u) {
        ulong idx = x >> a.shift;
        ulong tp = ulong(a.row_stride);
        ulong h = idx / tp;
        ulong t = idx % tp;
        val = (h < ulong(a.aux_a) && (h % ulong(a.aux_b)) < ulong(a.cols_live) && t < ulong(a.rows_live)) ? 1UL : 0UL;
    } else if (a.kind == 6u) {
        ulong idx = x >> a.shift;
        ulong tp = ulong(a.row_stride);
        ulong j = idx % tp;
        ulong t = (idx / tp) % tp;
        ulong h = idx / (tp * tp);
        val = (h < ulong(a.aux_a) && (h % ulong(a.aux_b)) < ulong(a.cols_live) && t < ulong(a.rows_live) && j < ulong(a.rows_live)) ? 1UL : 0UL;
    }
    ulong o = a.out_off + 2UL * x;
    tabs[o] = val;
    tabs[o + 1UL] = 0UL;
}
"#;

/// [HOST-FAST-W2 W2-4c] Separate standalone MSL source for `PUB_GEN_ROPE` (kind 7)
/// and `PUB_GEN_CONST_ONE` (kind 8), kept out of `k_tab_pub_gen` so the `HL_HOST_FAST_W2`
/// unset path compiles and dispatches the exact base `k_tab_pub_gen` shader with zero
/// extra 64-bit div/mod register pressure.
const TAB_PUB_GEN_W2_SRC: &str = r#"
#include <metal_stdlib>
using namespace metal;

struct TabPubGenArgs {
    ulong out_off;
    ulong cap;
    uint kind;        // 7=Rope, 8=ConstOne
    uint shift;       // is_sin (0/1) for Rope
    uint rows_live;   // tokens for Rope
    uint cols_live;   // group = q_heads / kv_heads (1 for Kv)
    uint row_stride;  // head_dim for Rope
    uint vals_off;    // offset into `aux64`
    uint vals_len;    // length in `aux64`
    uint aux_a;       // heads (h_pad for Q, kv_heads for Kv)
    uint aux_b;       // slots_per_kv_group = h_pad / kv_heads (1 for Kv)
    uint pad0;
};
kernel void k_tab_pub_gen_w2(device ulong *tabs [[buffer(0)]],
                             device const ulong *aux64 [[buffer(1)]],
                             constant TabPubGenArgs &a [[buffer(2)]],
                             uint gid [[thread_position_in_grid]]) {
    ulong x = ulong(gid);
    if (x >= a.cap) { return; }
    ulong val = 0UL;
    if (a.kind == 7u) {
        ulong dh = ulong(a.row_stride);
        ulong half_d = dh >> 1;
        ulong heads = ulong(a.aux_a);
        ulong i = x % dh;
        ulong sl = (x / dh) % heads;
        ulong t = x / (dh * heads);
        if (t < ulong(a.rows_live) && (sl % ulong(a.aux_b)) < ulong(a.cols_live)) {
            ulong at = t * half_d + (i % half_d);
            ulong w = aux64[ulong(a.vals_off) + at];
            val = (a.shift != 0u && i < half_d) ? ((w == 0UL) ? 0UL : (0xFFFFFFFF00000001UL - w)) : w;
        }
    } else if (a.kind == 8u) {
        val = 1UL;
    }
    ulong o = a.out_off + 2UL * x;
    tabs[o] = val;
    tabs[o + 1UL] = 0UL;
}
"#;

#[repr(C)]
struct TabEqArgs {
    out_off: u64,
    cap: u64,
    mask: u64,
    shift: u32,
    p_lo: u32,
    hi_off: u32,
    lo_off: u32,
    check: u32,
    pad0: u32,
}

#[repr(C)]
struct TabPlaneArgs {
    out_off: u64,
    cap: u64,
    used: u64,
    base: u64,
    xlo: u32,
    nz: u32,
    ns: u32,
    one: u32,
    inv_lo: u32,
    inv_hi: u32,
    zb: u32,
    sl: u32,
    eqf: u32,
    check: u32,
}

#[repr(C)]
struct TabPubGenArgs {
    out_off: u64,
    cap: u64,
    kind: u32,
    shift: u32,
    rows_live: u32,
    cols_live: u32,
    row_stride: u32,
    vals_off: u32,
    vals_len: u32,
    aux_a: u32,
    aux_b: u32,
    pad0: u32,
}

/// [A12] one table of a slot the device builds ([`MetalTables::plan_eq`],
/// [`MetalTables::plan_plane`], [`MetalTables::plan_pub_gen`])
enum TabJob {
    Eq { t: usize, hi: Vec<Fp2>, lo: Vec<Fp2>, shift: u32, p: u32 },
    Plane { t: usize, src: usize, log: u32, slices: Vec<(usize, Fp2)>, used: u64, xlo: u32, inv_lo: Vec<u32>, inv_hi: Vec<u32>, zbits: Vec<u32>, eqf: Vec<Fp2> },
    PubGen { t: usize, kind: u32, shift: u32, rows_live: u32, cols_live: u32, row_stride: u32, aux_a: u32, aux_b: u32, vals: Vec<u64> },
}

impl TabJob {
    fn table(&self) -> usize {
        match self {
            TabJob::Eq { t, .. } | TabJob::Plane { t, .. } | TabJob::PubGen { t, .. } => *t,
        }
    }
}

struct TabPipes {
    eq: ComputePipelineState,
    plane: ComputePipelineState,
}

static TAB_PIPES: OnceLock<Result<TabPipes, String>> = OnceLock::new();
static TAB_PUB_GEN_PIPE: OnceLock<Result<ComputePipelineState, String>> = OnceLock::new();
static TAB_PUB_GEN_W2_PIPE: OnceLock<Result<ComputePipelineState, String>> = OnceLock::new();

/// [A12] the table kernels, compiled once (the field code of the commit
/// and round kernels: `gl_header`, `SC_PRELUDE`)
fn tab_pipes(c: &Ctx) -> Result<&'static TabPipes, String> {
    TAB_PIPES
        .get_or_init(|| {
            objc::rc::autoreleasepool(|| {
                let src = format!("{}{SC_PRELUDE}\n{TAB_SRC}", gl_header());
                let lib = c.device.new_library_with_source(&src, &CompileOptions::new()).map_err(|e| format!("metal table kernels compile: {e}"))?;
                let mk = |name: &str| -> Result<ComputePipelineState, String> {
                    let f = lib.get_function(name, None).map_err(|e| format!("metal table function {name}: {e}"))?;
                    c.device.new_compute_pipeline_state_with_function(&f).map_err(|e| format!("metal table pipeline {name}: {e}"))
                };
                Ok(TabPipes { eq: mk("k_tab_eq")?, plane: mk("k_tab_plane")? })
            })
        })
        .as_ref()
        .map_err(|e| e.clone())
}

/// [HOST-FAST H6] optional `k_tab_pub_gen` pipeline, compiled lazily only when a
/// `PubGen` job is planned so a compile failure never declines A12 `Eq`/`Plane` builds.
fn tab_pub_gen_pipe(c: &Ctx) -> Result<&'static ComputePipelineState, String> {
    TAB_PUB_GEN_PIPE
        .get_or_init(|| {
            objc::rc::autoreleasepool(|| {
                let lib = c.device.new_library_with_source(TAB_PUB_GEN_SRC, &CompileOptions::new()).map_err(|e| format!("metal pub_gen kernel compile: {e}"))?;
                let f = lib.get_function("k_tab_pub_gen", None).map_err(|e| format!("metal table function k_tab_pub_gen: {e}"))?;
                c.device.new_compute_pipeline_state_with_function(&f).map_err(|e| format!("metal table pipeline k_tab_pub_gen: {e}"))
            })
        })
        .as_ref()
        .map_err(|e| e.clone())
}

/// [HOST-FAST-W2 W2-4c] optional `k_tab_pub_gen_w2` pipeline for `PUB_GEN_ROPE`
/// and `PUB_GEN_CONST_ONE`, compiled lazily only when `HL_HOST_FAST_W2=1` plans one.
#[cold]
#[inline(never)]
fn tab_pub_gen_w2_pipe(c: &Ctx) -> Result<&'static ComputePipelineState, String> {
    TAB_PUB_GEN_W2_PIPE
        .get_or_init(|| {
            objc::rc::autoreleasepool(|| {
                let lib = c.device.new_library_with_source(TAB_PUB_GEN_W2_SRC, &CompileOptions::new()).map_err(|e| format!("metal pub_gen_w2 kernel compile: {e}"))?;
                let f = lib.get_function("k_tab_pub_gen_w2", None).map_err(|e| format!("metal table function k_tab_pub_gen_w2: {e}"))?;
                c.device.new_compute_pipeline_state_with_function(&f).map_err(|e| format!("metal table pipeline k_tab_pub_gen_w2: {e}"))
            })
        })
        .as_ref()
        .map_err(|e| e.clone())
}

/// [A12] a pooled shared buffer holding `words` (a small auxiliary table)
fn upload_words<T: Copy>(c: &Ctx, words: &[T]) -> Result<PBuf, String> {
    let bytes = std::mem::size_of_val(words).max(16);
    let buf = shared_buffer(c, bytes as u64)?;
    // SAFETY: at least `size_of_val(words)` bytes of shared memory owned here,
    // not in use by the GPU; `T` is a plain integer type
    unsafe { std::ptr::copy_nonoverlapping(words.as_ptr() as *const u8, buf.contents() as *mut u8, std::mem::size_of_val(words)) };
    Ok(buf)
}

thread_local! {
    /// [A12] the committed rows this thread's block proof has registered as
    /// resident on the device ([`MetalCommit::resident_rows`]): (an id, the
    /// host slice's first word, its length in words, the commitment's own
    /// device copy of exactly those words)
    static RESIDENT: std::cell::RefCell<Vec<(u64, usize, usize, Buffer)>> = const { std::cell::RefCell::new(Vec::new()) };
}

/// [A12] the registration of [`MetalCommit::resident_rows`]: its entries leave
/// this thread's list when it drops. It borrows the host rows and their
/// commitments, so it cannot outlive them, and the rows cannot change while it
/// lives.
struct ResidentRows<'a> {
    ids: Vec<u64>,
    _rows: std::marker::PhantomData<&'a [Fp]>,
    /// not `Send`: the entries are this thread's and leave with its drop
    _here: std::marker::PhantomData<*const ()>,
}

impl Drop for ResidentRows<'_> {
    fn drop(&mut self) {
        let _ = RESIDENT.try_with(|r| r.borrow_mut().retain(|e| !self.ids.contains(&e.0)));
    }
}

fn register_resident_rows<'a>(pairs: &[(&'a [Fp], &Buffer)]) -> ResidentRows<'a> {
    static NEXT: AtomicU64 = AtomicU64::new(1);
    let mut ids = Vec::with_capacity(pairs.len());
    RESIDENT.with(|r| {
        let mut r = r.borrow_mut();
        for (rows, data) in pairs {
            if !rows.is_empty() && data.length() >= std::mem::size_of_val(*rows) as u64 {
                let id = NEXT.fetch_add(1, Ordering::Relaxed);
                r.push((id, rows.as_ptr() as usize, rows.len(), (*data).clone()));
                ids.push(id);
            }
        }
    });
    ResidentRows { ids, _rows: std::marker::PhantomData, _here: std::marker::PhantomData }
}

struct CompactSlotRows<'a> {
    // Unregister before the two buffers can return to their pool.
    _registration: ResidentRows<'a>,
    _uploaded: [PBuf; 2],
}

impl MetalCommit {
    /// **[A12] While the returned value lives, the table kernels read each
    /// `rows` slice from its commitment's own device copy** (the hiding
    /// form's message rows, uploaded once for the commit and read by its
    /// openings) instead of mapping the host pages anew for every slot. A
    /// pair is registered only when the commitment holds that copy and it is
    /// exactly the slice's length; the kernels find it by the slice's address
    /// and length, on this thread only. The caller pairs each slice with the
    /// commitment made of it (`CommittedZk::data` and its store); the borrow
    /// keeps both alive and the rows unchanged for as long as it is held.
    pub fn resident_rows<'a>(pairs: &[(&'a [Fp], &'a MetalCommit)]) -> impl Sized + 'a {
        let data: Vec<_> = pairs.iter().filter_map(|&(rows, mc)| {
            let d = mc.data.as_ref()?;
            (mc.rows * mc.n == rows.len()).then_some((rows, &**d))
        }).collect();
        register_resident_rows(&data)
    }
}

/// [A12] the commitment's resident copy of exactly `d`, if this thread registered one
fn resident(d: &[Fp]) -> Option<Buffer> {
    RESIDENT.with(|r| r.borrow().iter().find(|e| e.1 == d.as_ptr() as usize && e.2 == d.len()).map(|e| e.3.clone()))
}

#[cfg(test)]
#[test]
#[ignore = "needs the guarded Metal slot; run alone with HL_GPU=1"]
fn a12_compact_upload_registration_drops_with_the_lease() {
    let a = vec![Fp::ONE; 16];
    let h = vec![Fp::new(7); 32];
    assert!(resident(&a).is_none() && resident(&h).is_none());
    {
        let _lease = MetalTables::resident_compact_inputs(&a, &h).unwrap().expect("Metal enabled");
        assert!(resident(&a).is_some() && resident(&h).is_some());
        assert!(resident(&a[1..]).is_none());
    }
    assert!(resident(&a).is_none() && resident(&h).is_none());
}

/// **[A12] the largest committed slice the table kernels map anew** (words):
/// above it a slice is read only from a resident copy, and a build that would
/// need a larger view is left to the host. A fresh view of a block's 330 MB
/// matrix cost about 2.2 ms of residency per slot, more than the host build
/// (`results/zk60_effplan_20261105/a12/README.md`); the endpoints' 5 MB are cheap.
const TAB_VIEW_MAX_WORDS: usize = 1 << 22;

/// [A12] the committed data as the table kernel reads it, and `d`'s first
/// word in it: the commitment's resident copy when this thread registered one
/// for exactly `d` (word 0), else a read-only no-copy view of the whole pages
/// holding `d`, else a pooled copy (word 0). The caller keeps it until its
/// command buffer completed, while `d` is still borrowed.
fn data_buffer(c: &Ctx, d: &[Fp]) -> Result<(WeightBuf, u64), String> {
    if let Some(b) = resident(d) {
        TAB_BUILDS[5].fetch_add(1, Ordering::Relaxed);
        return Ok((WeightBuf::View(b), 0));
    }
    // SAFETY: `d`'s own bytes, read only
    let bytes = unsafe { std::slice::from_raw_parts(d.as_ptr() as *const i8, std::mem::size_of_val(d)) };
    if let Some((b, off)) = page_view(c, bytes) {
        if off % 8 == 0 {
            TAB_BUILDS[3].fetch_add(1, Ordering::Relaxed);
            return Ok((WeightBuf::View(b), off / 8));
        }
    }
    TAB_BUILDS[4].fetch_add(1, Ordering::Relaxed);
    Ok((WeightBuf::Copy(upload(c, d)?), 0))
}

/// [A12] how a slot's tables were built, for the A/B and the tests
/// (diagnostics): device builds, tables built on the device, tables the host
/// wrote beside them, no-copy data views, data copies, resident data, builds
/// deferred into the slot's first round command buffer, builds left to the
/// host (a large slice not resident)
static TAB_BUILDS: [AtomicU64; 8] = [const { AtomicU64::new(0) }; 8];

/// [A12] one table kernel's dispatch
enum TabArg {
    Eq(TabEqArgs),
    /// (the data source, the args with its base word filled in)
    Plane(usize, TabPlaneArgs),
    /// [HOST-FAST H6] generated base-field public table
    PubGen(TabPubGenArgs),
}

/// **[A12] A device table build, ready to encode**: the dispatches, their
/// auxiliary tables, the committed data they read (kept alive until the
/// command buffer that ran them completed) and the base-check flag. Encoded in
/// a command buffer of its own ([`MetalTables::build_planned`] with
/// `defer = false`) or ahead of the slot's first round
/// ([`MetalRounds`]' `prelude`), in an encoder of its own: its dispatches run
/// concurrently (each writes only its own table), and the rounds' encoder after
/// it sees its writes (the buffers are hazard-tracked).
struct TabBuild {
    args: Vec<TabArg>,
    a32: PBuf,
    a64: PBuf,
    flag: PBuf,
    data: [Option<(WeightBuf, u64)>; 4],
    cap: u64,
}

impl TabBuild {
    fn encode(&self, c: &Ctx, cb: &metal::CommandBufferRef, tabs: &metal::BufferRef) -> Result<(), String> {
        let pipes = tab_pipes(c)?;
        let enc = cb.compute_command_encoder_with_dispatch_type(metal::MTLDispatchType::Concurrent);
        for a in &self.args {
            match a {
                TabArg::Eq(ea) => {
                    enc.set_compute_pipeline_state(&pipes.eq);
                    enc.set_buffer(0, Some(tabs), 0);
                    enc.set_buffer(1, Some(&self.a64), 0);
                    enc.set_buffer(2, Some(&self.flag), 0);
                    set_args(enc, 3, ea);
                    let tg = pipes.eq.max_total_threads_per_threadgroup().min(256).min(self.cap);
                    enc.dispatch_threads(MTLSize::new(self.cap, 1, 1), MTLSize::new(tg, 1, 1));
                }
                TabArg::Plane(src, pa) => {
                    let Some((vb, _)) = self.data[*src].as_ref() else {
                        enc.end_encoding();
                        return Err("metal tables: a plane without its data".into());
                    };
                    enc.set_compute_pipeline_state(&pipes.plane);
                    enc.set_buffer(0, Some(tabs), 0);
                    enc.set_buffer(1, Some(vb.buffer()), 0);
                    enc.set_buffer(2, Some(&self.a32), 0);
                    enc.set_buffer(3, Some(&self.a64), 0);
                    enc.set_buffer(4, Some(&self.flag), 0);
                    set_args(enc, 5, pa);
                    let tg = pipes.plane.max_total_threads_per_threadgroup().min(256).min(self.cap);
                    enc.dispatch_threads(MTLSize::new(self.cap, 1, 1), MTLSize::new(tg, 1, 1));
                }
                TabArg::PubGen(ga) => {
                    let pg = if ga.kind >= MetalTables::PUB_GEN_ROPE {
                        tab_pub_gen_w2_pipe(c)?
                    } else {
                        tab_pub_gen_pipe(c)?
                    };
                    enc.set_compute_pipeline_state(pg);
                    enc.set_buffer(0, Some(tabs), 0);
                    enc.set_buffer(1, Some(&self.a64), 0);
                    set_args(enc, 2, ga);
                    let tg = pg.max_total_threads_per_threadgroup().min(256).min(self.cap);
                    enc.dispatch_threads(MTLSize::new(self.cap, 1, 1), MTLSize::new(tg, 1, 1));
                }
            }
        }
        enc.end_encoding();
        Ok(())
    }

    /// whether a device table flagged base-field had a nonzero `c1` (read only
    /// after the command buffer that ran this build completed)
    fn flagged(&self) -> bool {
        // SAFETY: four bytes of shared memory the completed command buffer may have written
        unsafe { *(self.flag.contents() as *const u32) != 0 }
    }
}

/// **[A12] [`run_tagged`] with a table build encoded first**, in its own
/// encoder of the same command buffer (`pre`; none: exactly `run_tagged`).
fn run_tagged_pre(c: &Ctx, tag: &'static str, pre: Option<(&TabBuild, &metal::BufferRef)>, encode: impl FnOnce(&metal::ComputeCommandEncoderRef) -> Result<(), String>) -> Result<(), String> {
    let Some((tb, tabs)) = pre else { return run_tagged(c, tag, encode) };
    let tl = tl_on();
    let begin = if tl { host_time_s() } else { 0.0 };
    c.with_queue(|queue, qi| {
        let cb = queue.new_command_buffer();
        tb.encode(c, cb, tabs)?;
        let enc = cb.new_compute_command_encoder();
        let r = encode(enc);
        enc.end_encoding();
        r?;
        let committed = if tl { host_time_s() } else { 0.0 };
        cb.commit();
        wait_done(cb);
        let status = cb.status();
        if tl {
            tl_record(cb, tag, qi, begin, committed);
        }
        #[cfg(test)]
        if let Some(err) = take_injected_cb_err(tag) {
            reset_own_queue();
            return Err(err);
        }
        match status {
            MTLCommandBufferStatus::Completed => Ok(()),
            s => {
                reset_own_queue();
                Err(format!("metal: command buffer ended {s:?}"))
            }
        }
    })
}

impl MetalTables {
    /// Stage the exact slices read by the slot table builder, not the codewords.
    /// No entry becomes visible until both uploads have succeeded.
    pub(crate) fn resident_compact_inputs<'a>(a: &'a [Fp], h: &'a [Fp]) -> Result<Option<impl Sized + 'a>, String> {
        if !enabled() { return Ok(None); }
        if a.is_empty() || h.is_empty() { return Err("compact slot source is empty".into()); }
        let c = ctx()?;
        let uploaded = [upload(c, a)?, upload(c, h)?];
        let registration = register_resident_rows(&[(a, &*uploaded[0]), (h, &*uploaded[1])]);
        Ok(Some(CompactSlotRows { _registration: registration, _uploaded: uploaded }))
    }

    /// [A12] (device builds, device tables, host tables beside them, no-copy
    /// data views, data copies, resident data, deferred builds, builds left to
    /// the host) since the process started (diagnostics)
    pub fn build_stats() -> [u64; 8] {
        std::array::from_fn(|i| TAB_BUILDS[i].load(Ordering::Relaxed))
    }

    /// **[A12]** plan table `t` as the eq cube of a point split in two
    /// halves: `hi` the eq table of its first `p - p / 2` coordinates, `lo` of
    /// its last `p / 2`, `shift = n - start - p`
    pub fn plan_eq(&mut self, t: usize, hi: Vec<Fp2>, lo: Vec<Fp2>, shift: usize, p: usize) {
        self.plan.push(TabJob::Eq { t, hi, lo, shift: shift as u32, p: p as u32 });
    }

    /// **[A12]** plan table `t` as a committed plane's table over data source
    /// `src` (`ProverData::data`'s index): `log` the plane's index bits,
    /// `slices` its (offset, coefficient) parts, `used` the cube variables it
    /// reads, `inv_lo` / `inv_hi` the inverse bit map's halves (split at
    /// `xlo` bits), `zbits` the fixed coordinates' index bits and `eqf` their
    /// eq table (empty for a plain store, `zbits` then `[0]`)
    #[allow(clippy::too_many_arguments)]
    pub fn plan_plane(&mut self, t: usize, src: usize, log: usize, slices: Vec<(usize, Fp2)>, used: usize, xlo: usize, inv_lo: Vec<u32>, inv_hi: Vec<u32>, zbits: Vec<u32>, eqf: Vec<Fp2>) {
        self.plan.push(TabJob::Plane { t, src, log: log as u32, slices, used: used as u64, xlo: xlo as u32, inv_lo, inv_hi, zbits, eqf });
    }

    pub const PUB_GEN_BOX: u32 = 0;
    pub const PUB_GEN_GROUP_COL: u32 = 1;
    pub const PUB_GEN_CAUSAL: u32 = 2;
    pub const PUB_GEN_REPEAT: u32 = 3;
    pub const PUB_GEN_HEAD_Q: u32 = 4;
    pub const PUB_GEN_HEAD_HT: u32 = 5;
    pub const PUB_GEN_HEAD_S: u32 = 6;
    pub const PUB_GEN_ROPE: u32 = 7;
    pub const PUB_GEN_CONST_ONE: u32 = 8;

    /// **[HOST-FAST H6]** whether the optional `k_tab_pub_gen` pipeline compiled
    /// cleanly (compiled lazily on first `PubGen` query so a missing pipeline
    /// never affects A12's `Eq`/`Plane` builds).
    pub fn pub_gen_available(&self) -> bool {
        ctx().and_then(tab_pub_gen_pipe).is_ok()
    }

    /// **[HOST-FAST H6]** plan table `t` as a generated base-field (`c1 = 0`)
    /// public table materialized on the device by `k_tab_pub_gen` inside A12's
    /// prelude (`aux64` carries small `vals` for `GroupCol`/`Repeat`).
    #[allow(clippy::too_many_arguments)]
    pub fn plan_pub_gen(&mut self, t: usize, kind: u32, shift: u32, rows_live: u32, cols_live: u32, row_stride: u32, aux_a: u32, aux_b: u32, vals: Vec<u64>) {
        self.plan.push(TabJob::PubGen { t, kind, shift, rows_live, cols_live, row_stride, aux_a, aux_b, vals });
    }

    /// the number of tables planned so far
    pub fn planned(&self) -> usize {
        self.plan.len()
    }

    /// [A12] the device build's base check (`None`: no device build since the
    /// last host write)
    pub fn base_checked(&self) -> Option<bool> {
        self.typed
    }

    /// [A12] whether a device build is still to run (deferred into the slot's
    /// first round command buffer)
    pub fn deferred(&self) -> bool {
        self.pending.is_some()
    }

    /// **[A12] Run a deferred device build now**, in a command buffer of its
    /// own (a slot that leaves the device after its tables were planned: the
    /// host then reads them). `Err`: the command buffer failed or the device
    /// found a base-flagged word with `c1 != 0`; the tables are then not the
    /// planned ones.
    pub fn flush(&mut self) -> Result<(), String> {
        let Some(tb) = self.pending.take() else { return Ok(()) };
        let c = ctx()?;
        let tabs: &metal::BufferRef = &self.buf;
        objc::rc::autoreleasepool(|| run_tagged_pre(c, "tables", Some((&tb, tabs)), |_| Ok(())))?;
        if tb.flagged() {
            return Err("metal tables: a base-field table has an extension word".into());
        }
        Ok(())
    }

    /// **[A12] Build the planned tables on the device**, and every other table
    /// with `host` (given `(table index, its elements)`, on this thread, before
    /// the device runs). `data` is the slot's committed data (`ProverData`'s
    /// four), `base` the round-0 kernel's base-field flags. Every planned table
    /// is checked against its data's bounds first.
    ///
    /// The base check (kept for [`metal_rounds_owned`]): the host checks the
    /// host's tables; a device table flagged base must be base-field BY
    /// CONSTRUCTION (an eq cube whose half tables are base-field; a plane whose
    /// slice coefficients and fixed-point weights are), and the device checks
    /// its words as well. With `defer` and every flagged device table base by
    /// construction, the build is not run here but encoded ahead of the slot's
    /// first round ([`MetalRounds`]; [`MetalTables::flush`] if the tables are
    /// read first), and a word the device then flags refuses the attempt
    /// (it cannot happen: the construction makes those words base-field).
    /// Otherwise it runs now, in a command buffer of its own, and the device's
    /// flag is part of the answer.
    ///
    /// `Ok(false)`: the device does not take this build, and nothing was
    /// written: a slice above [`TAB_VIEW_MAX_WORDS`] words is not resident on
    /// this thread and `views` does not allow mapping it (the caller builds on
    /// the host, as without A12). `Err`: nothing usable was built; the caller
    /// rebuilds every table on the host. The plan is consumed either way.
    pub fn build_planned(&mut self, data: [&[Fp]; 4], base: &[bool], defer: bool, views: bool, host: impl FnOnce(Vec<(usize, &mut [Fp2])>)) -> Result<bool, String> {
        let plan = std::mem::take(&mut self.plan);
        self.typed = None;
        self.pending = None;
        let (k, cap) = (self.k, self.cap);
        let n = cap.trailing_zeros();
        if base.len() != k {
            return Err("metal tables: base flags".into());
        }
        if !views {
            for j in &plan {
                if let TabJob::Plane { src, .. } = j {
                    let d = data.get(*src).copied().unwrap_or(&[]);
                    if d.len() > TAB_VIEW_MAX_WORDS && resident(d).is_none() {
                        TAB_BUILDS[7].fetch_add(1, Ordering::Relaxed);
                        return Ok(false);
                    }
                }
            }
        }
        let mut planned = vec![false; k];
        // whether every device table flagged base is base-field by construction
        let mut base_by_construction = true;
        let is_base = |v: &[Fp2]| v.iter().all(|e| e.c1.0 == 0);
        for j in &plan {
            let t = j.table();
            if t >= k || planned[t] {
                return Err(format!("metal tables: table {t} planned twice or out of range"));
            }
            planned[t] = true;
            let ok = match j {
                TabJob::Eq { hi, lo, shift, p, .. } => {
                    let p_lo = p / 2;
                    if base[t] && !(is_base(hi) && is_base(lo)) {
                        base_by_construction = false;
                    }
                    *p < 32 && hi.len() == 1usize << (p - p_lo) && lo.len() == 1usize << p_lo && shift + p <= n
                }
                TabJob::Plane { src, log, slices, used, xlo, inv_lo, inv_hi, zbits, eqf, .. } => {
                    if base[t] && !(slices.iter().all(|(_, cf)| cf.c1.0 == 0) && is_base(eqf)) {
                        base_by_construction = false;
                    }
                    let lim = if *log < 32 { 1u64 << log } else { 0 };
                    let fits = |v: &u32| u64::from(*v) < lim;
                    *src < 4
                        && *log < 32
                        && !slices.is_empty()
                        && *xlo <= n
                        && used >> n == 0
                        && inv_lo.len() == 1usize << xlo
                        && inv_hi.len() == 1usize << (n - xlo)
                        && (if eqf.is_empty() { zbits.len() == 1 } else { zbits.len() == eqf.len() })
                        && inv_lo.iter().chain(inv_hi.iter()).chain(zbits.iter()).all(fits)
                        && slices.iter().all(|(off, _)| off.checked_add(1usize << log).is_some_and(|e| e <= data[*src].len()))
                }
                TabJob::PubGen { kind, shift, rows_live, cols_live, row_stride, aux_a, aux_b, vals, .. } => {
                    // Always base-field (`c1 = 0`) by construction.
                    vals.len() <= u32::MAX as usize
                        && vals.iter().all(|&w| w < crate::field::P)
                        && match *kind {
                            Self::PUB_GEN_BOX => *row_stride > 0 && *shift < 64,
                            Self::PUB_GEN_GROUP_COL => *row_stride > 0 && vals.len() >= *cols_live as usize,
                            Self::PUB_GEN_CAUSAL => *row_stride > 0,
                            Self::PUB_GEN_REPEAT => !vals.is_empty(),
                            Self::PUB_GEN_HEAD_Q => *row_stride > 0 && *aux_a > 0 && *aux_b > 0 && *shift < 64,
                            Self::PUB_GEN_HEAD_HT => *row_stride > 0 && *aux_b > 0 && *shift < 64,
                            Self::PUB_GEN_HEAD_S => *row_stride > 0 && *aux_b > 0 && *shift < 64,
                            Self::PUB_GEN_ROPE => {
                                *row_stride >= 2
                                    && (*row_stride & 1) == 0
                                    && *aux_a > 0
                                    && *aux_b > 0
                                    && (*rows_live as usize)
                                        .checked_mul((*row_stride as usize) / 2)
                                        .is_some_and(|need| vals.len() >= need)
                            }
                            Self::PUB_GEN_CONST_ONE => true,
                            _ => false,
                        }
                }
            };
            if !ok {
                return Err(format!("metal tables: table {t}'s plan does not fit its slot or its data"));
            }
        }
        let c = ctx()?;
        tab_pipes(c)?;
        let mut plan = plan;
        if plan.iter().any(|j| matches!(j, TabJob::PubGen { kind, .. } if *kind < Self::PUB_GEN_ROPE)) {
            if let Err(e) = tab_pub_gen_pipe(c) {
                crate::gpu::declined("[ZK60-HOST-FAST H6] k_tab_pub_gen pipeline", &e);
                for j in &plan {
                    if let TabJob::PubGen { t, kind, .. } = j {
                        if *kind < Self::PUB_GEN_ROPE {
                            planned[*t] = false;
                            crate::zk::record_host_fast_fallback(crate::zk::HF_FB_H6_GPU_PUB_GEN, "H6 pub_gen: k_tab_pub_gen pipeline unavailable");
                        }
                    }
                }
                plan.retain(|j| !matches!(j, TabJob::PubGen { kind, .. } if *kind < Self::PUB_GEN_ROPE));
            }
        }
        if plan.iter().any(|j| matches!(j, TabJob::PubGen { kind, .. } if *kind >= Self::PUB_GEN_ROPE)) {
            if let Err(e) = tab_pub_gen_w2_pipe(c) {
                crate::gpu::declined("[ZK60-HOST-FAST-W2 W2-4c] k_tab_pub_gen_w2 pipeline", &e);
                for j in &plan {
                    if let TabJob::PubGen { t, kind, .. } = j {
                        if *kind >= Self::PUB_GEN_ROPE {
                            planned[*t] = false;
                            crate::zk::record_host_fast_w2_fallback(crate::zk::HF_W2_FB_ROPE_GEN, "W2-4c pub_gen_w2: k_tab_pub_gen_w2 pipeline unavailable");
                        }
                    }
                }
                plan.retain(|j| !matches!(j, TabJob::PubGen { kind, .. } if *kind >= Self::PUB_GEN_ROPE));
            }
        }
        objc::rc::autoreleasepool(|| {
            // the small tables, packed: u32 index maps, u64 field words
            let (mut aux32, mut aux64): (Vec<u32>, Vec<u64>) = (Vec::new(), Vec::new());
            let off32 = |aux32: &mut Vec<u32>, v: &[u32]| -> u32 {
                let o = aux32.len() as u32;
                aux32.extend_from_slice(v);
                o
            };
            let off64 = |aux64: &mut Vec<u64>, v: &[Fp2]| -> u32 {
                let o = aux64.len() as u32;
                aux64.extend(v.iter().flat_map(|e| [e.c0.0, e.c1.0]));
                o
            };
            // the committed data, in place (resident, or a view, or a copy)
            let mut views: [Option<(WeightBuf, u64)>; 4] = [None, None, None, None];
            for j in &plan {
                if let TabJob::Plane { src, .. } = j {
                    if views[*src].is_none() {
                        views[*src] = Some(data_buffer(c, data[*src])?);
                    }
                }
            }
            let mut args: Vec<TabArg> = Vec::with_capacity(plan.len());
            for j in &plan {
                let out_off = (j.table() * cap * 2) as u64;
                let check = u32::from(base[j.table()]);
                match j {
                    TabJob::Eq { hi, lo, shift, p, .. } => {
                        let (hi_off, lo_off) = (off64(&mut aux64, hi), off64(&mut aux64, lo));
                        let mask = if *p == 0 { 0 } else { (1u64 << p) - 1 };
                        args.push(TabArg::Eq(TabEqArgs { out_off, cap: cap as u64, mask, shift: *shift, p_lo: p / 2, hi_off, lo_off, check, pad0: 0 }));
                    }
                    TabJob::Plane { src, slices, used, xlo, inv_lo, inv_hi, zbits, eqf, .. } => {
                        let (il, ih, zb) = (off32(&mut aux32, inv_lo), off32(&mut aux32, inv_hi), off32(&mut aux32, zbits));
                        let sl = aux64.len() as u32;
                        for (o, cf) in slices {
                            aux64.extend_from_slice(&[*o as u64, cf.c0.0, cf.c1.0]);
                        }
                        let ef = off64(&mut aux64, eqf);
                        let one = u32::from(slices.len() == 1 && slices[0].1 == Fp2::ONE);
                        let base_word = views[*src].as_ref().map(|v| v.1).unwrap_or(0);
                        let a = TabPlaneArgs { out_off, cap: cap as u64, used: *used, base: base_word, xlo: *xlo, nz: eqf.len() as u32, ns: slices.len() as u32, one, inv_lo: il, inv_hi: ih, zb, sl, eqf: ef, check };
                        args.push(TabArg::Plane(*src, a));
                    }
                    TabJob::PubGen { kind, shift, rows_live, cols_live, row_stride, aux_a, aux_b, vals, .. } => {
                        let vals_off = aux64.len() as u32;
                        aux64.extend_from_slice(vals);
                        args.push(TabArg::PubGen(TabPubGenArgs {
                            out_off,
                            cap: cap as u64,
                            kind: *kind,
                            shift: *shift,
                            rows_live: *rows_live,
                            cols_live: *cols_live,
                            row_stride: *row_stride,
                            vals_off,
                            vals_len: vals.len() as u32,
                            aux_a: *aux_a,
                            aux_b: *aux_b,
                            pad0: 0,
                        }));
                    }
                }
            }
            if aux32.len() > u32::MAX as usize / 2 || aux64.len() > u32::MAX as usize / 2 {
                return Err("metal tables: auxiliary tables too large".into());
            }
            let tb = TabBuild { args, a32: upload_words(c, &aux32)?, a64: upload_words(c, &aux64)?, flag: upload_words(c, &[0u32; 4])?, data: views, cap: cap as u64 };
            // the host's tables (the ones the plan leaves out), before any
            // device work: slices of those tables only, never of a planned one
            let at = self.buf.contents() as usize;
            let host_tables: Vec<usize> = (0..k).filter(|&t| !planned[t]).collect();
            // SAFETY: table `t` is the `cap` elements at `t * cap` of the
            // `k * cap` elements of shared memory `self` owns (the layout was
            // checked in `new`), not in use by the GPU; each slice is its own table's
            let tabs: Vec<(usize, &mut [Fp2])> = host_tables.iter().map(|&t| (t, unsafe { std::slice::from_raw_parts_mut((at as *mut Fp2).add(t * cap), cap) })).collect();
            host(tabs);
            let host_ok = host_tables.par_iter().filter(|&&t| base[t]).all(|&t| {
                // SAFETY: as above, read after `host` wrote it
                let tab = unsafe { std::slice::from_raw_parts((at as *const Fp2).add(t * cap), cap) };
                tab.iter().all(|v| v.c1.0 == 0)
            });
            TAB_BUILDS[0].fetch_add(1, Ordering::Relaxed);
            TAB_BUILDS[1].fetch_add(plan.len() as u64, Ordering::Relaxed);
            TAB_BUILDS[2].fetch_add(host_tables.len() as u64, Ordering::Relaxed);
            if defer && base_by_construction {
                TAB_BUILDS[6].fetch_add(1, Ordering::Relaxed);
                self.typed = Some(host_ok);
                self.pending = Some(tb);
                return Ok(true);
            }
            let tabs: &metal::BufferRef = &self.buf;
            trace_detail(|| format!("k={k} log_cap={n} plans={} sync", tb.args.len()));
            run_tagged_pre(c, "tables", Some((&tb, tabs)), |_| Ok(()))?;
            self.typed = Some(host_ok && !tb.flagged());
            Ok(true)
        })
    }
}

impl MetalRounds {
    /// `ClosureRounds::recover_one`, the same semantics.
    pub fn recover_one(mut self, initial_unmasked_claim: Option<Fp2>) -> Self {
        assert!(self.degree >= 1, "claim recovery requires degree >= 1");
        self.recover_one = true;
        self.unmasked_claim = initial_unmasked_claim;
        self
    }

    /// the folded tables after the last round (each of length 1), as the CPU
    /// evaluator leaves its `tables`
    pub fn final_tables(&self) -> Vec<Vec<Fp2>> {
        self.finals_inner().into_iter().map(|v| vec![v]).collect()
    }

    fn finals_inner(&self) -> Vec<Fp2> {
        assert!(self.fold_r.is_none(), "metal sumcheck: a fold is still deferred");
        assert!(self.prelude.is_none(), "[ZK60-METAL A12] the tables were read before their deferred device build ran");
        let raw = as_u64s(&self.tabs, self.k * self.cap * 2);
        (0..self.k).map(|t| Fp2::new(Fp(raw[t * self.cap * 2]), Fp(raw[t * self.cap * 2 + 1]))).collect()
    }
}

impl MetalRounds {
    fn try_round(&mut self, j: usize) -> Result<Vec<Fp2>, String> {
        if j != self.next {
            return Err(format!("metal sumcheck: round order mismatch (got {j}, expected {})", self.next));
        }
        if j >= self.n_vars || self.pending.is_some() {
            return Err("metal sumcheck: round needs the preceding fold".into());
        }
        let t0 = std::time::Instant::now();
        let c = ctx()?;
        let half = self.len / 2;
        let claim = if self.recover_one { self.unmasked_claim } else { None };
        let eval_one = claim.is_none();
        // threads per round: HL_METAL_SC_THREADS (log2, default 15) caps it
        let nthreads = sc_threads(half, self.per, self.cap_log);
        let d1 = self.degree + 1;
        let fold = self.fold_r.take();
        // [A12] the tables' deferred device build, ahead of the first round
        let pre = self.prelude.take();
        trace_detail(|| format!("{} | k={} m={} log_cap={} deg={} j={j} half={half} fold={} pre={}", self.label, self.k, self.m, self.cap.trailing_zeros(), self.degree, fold.is_some() as u8, pre.is_some() as u8));
        // [A27] the materialized tables' values, ahead of the first round's kernel
        let mat = std::mem::replace(&mut self.mat_pending, false);
        let sums = objc::rc::autoreleasepool(|| -> Result<Vec<Fp2>, String> {
            let pipe = if j == 0 { &self.pipe0 } else { &self.pipe };
            let tabs: &metal::BufferRef = &self.tabs;
            run_tagged_pre(c, "round", pre.as_ref().map(|p| (p, tabs)), |enc| {
                // [M4e] the previous round's fold, in this command buffer: the
                // encoder runs its dispatches in order (as the NTT stages do)
                if let Some((fh, r)) = fold {
                    enc.set_buffer(0, Some(&self.tabs), 0);
                    set_args(enc, 1, &FoldTabArgs { half: fh as u64, cap: self.cap as u64, k: self.k as u64, r0: r.c0.0, r1: r.c1.0 });
                    dispatch_2d(c, enc, fold_kernels().0, fh as u64, self.k as u64);
                    self.encode_xfold(c, enc, fh, Some(r), None);
                }
                if mat {
                    self.encode_mat(enc);
                }
                enc.set_compute_pipeline_state(pipe);
                enc.set_buffer(0, Some(&self.tabs), 0);
                enc.set_buffer(1, Some(&self.part), 0);
                enc.set_buffer(2, Some(&self.coefs), 0);
                if let Some(x) = self.xtabs.as_ref() {
                    enc.set_buffer(4, Some(x), 0);
                }
                set_args(enc, 3, &RoundArgs { half: half as u64, cap: self.cap as u64, eval_one: eval_one as u32, nthreads: nthreads as u32 });
                // [M4e] one thread per (stride, evaluation point); [M4g] 32
                // lanes per point, point 1 not launched when the claim gives s(1);
                // [A27] the points up to the evaluated degree only
                let np = if eval_one { self.de + 1 } else { self.de };
                let grid = (nthreads.div_ceil(32) * 32 * np) as u64;
                let tg_raw = pipe.max_total_threads_per_threadgroup().min(self.tg).min(grid);
                let tg = if self.sc_fast { (tg_raw & !31).max(32) } else { tg_raw };
                enc.dispatch_threads(MTLSize::new(grid, 1, 1), MTLSize::new(tg, 1, 1));
                Ok(())
            })?;
            let de = self.de;
            // [A12] the deferred build's base-field tables were base by
            // construction; a word the device flags is a device fault
            if pre.as_ref().is_some_and(|p| p.flagged()) {
                return Err("[ZK60-METAL A12] a base-field table built on the device has an extension word".into());
            }
            // [M4e] small rounds on this thread (a rayon region costs about
            // half a millisecond here), large ones in parallel; field addition
            // is exact, so the grouping does not change the sums. [M4g] Point
            // 1 was not evaluated when the claim gives s(1): its partials are
            // not read (the sum stays zero until the claim sets it below).
            if self.sc_fast {
                // [K9] SIMD-reduced SoA partials: `n_sg = ceil(nthreads / 32)` entries per point
                let n_sg = nthreads.div_ceil(32);
                let p = as_u64s(&self.part, n_sg * d1 * 2);
                let mut acc = vec![Fp2::ZERO; d1];
                for (d, s) in acc.iter_mut().enumerate() {
                    if (d != 1 || eval_one) && d <= de {
                        let base = d * n_sg * 2;
                        let mut a = Fp2::ZERO;
                        for g in 0..n_sg {
                            a = a.add(Fp2::new(Fp(p[base + 2 * g]), Fp(p[base + 2 * g + 1])));
                        }
                        *s = a;
                    }
                }
                Ok(acc)
            } else {
                let p = as_u64s(&self.part, nthreads * d1 * 2);
                let sum = |blk: &[u64]| -> Vec<Fp2> {
                    let mut acc = vec![Fp2::ZERO; d1];
                    for th in blk.chunks_exact(d1 * 2) {
                        for (d, s) in acc.iter_mut().enumerate() {
                            if (d != 1 || eval_one) && d <= de {
                                *s = s.add(Fp2::new(Fp(th[2 * d]), Fp(th[2 * d + 1])));
                            }
                        }
                    }
                    acc
                };
                Ok(if nthreads <= 1 << 14 {
                    sum(p)
                } else {
                    p.par_chunks(4096 * d1 * 2).map(sum).reduce(|| vec![Fp2::ZERO; d1], |mut a, b| {
                        for (x, y) in a.iter_mut().zip(b.iter()) {
                            *x = x.add(*y);
                        }
                        a
                    })
                })
            }
        })?;
        let mut sums = sums;
        if let Some(claim) = claim {
            sums[1] = claim.sub(sums[0]);
        }
        // [A27] the points above the evaluated degree, exactly
        extrapolate(&mut sums, self.de);
        self.pending = Some(sums.clone());
        let ns = t0.elapsed().as_nanos() as u64;
        SC_ROUND_NS.fetch_add(ns, Ordering::Relaxed);
        self.busy_ns.set(self.busy_ns.get() + ns);
        let mut sp = self.split_ns.get();
        sp[if j == 0 { 0 } else { 1 }] += ns;
        self.split_ns.set(sp);
        Ok(sums)
    }

    fn try_fold(&mut self, r: Fp2) -> Result<(), String> {
        let t0 = std::time::Instant::now();
        let sums = self.pending.take().ok_or_else(|| "metal sumcheck: fold needs a round".to_string())?;
        if self.recover_one {
            self.unmasked_claim = Some(zkp_core::mle::interpolate_eval(&sums, r));
        }
        let half = self.len / 2;
        if self.next + 1 < self.n_vars {
            // [M4e] encoded ahead of the next round, in its command buffer
            self.fold_r = Some((half, r));
        } else {
            // the last fold: the final tables are read right after it
            let c = ctx()?;
            trace_detail(|| format!("{} | k={} half={half} last", self.label, self.k));
            objc::rc::autoreleasepool(|| {
                run_tagged(c, "fold", |enc| {
                    enc.set_buffer(0, Some(&self.tabs), 0);
                    set_args(enc, 1, &FoldTabArgs { half: half as u64, cap: self.cap as u64, k: self.k as u64, r0: r.c0.0, r1: r.c1.0 });
                    dispatch_2d(c, enc, fold_kernels().0, half as u64, self.k as u64);
                    Ok(())
                })
            })?;
        }
        self.len = half;
        self.next += 1;
        let ns = t0.elapsed().as_nanos() as u64;
        SC_ROUND_NS.fetch_add(ns, Ordering::Relaxed);
        self.busy_ns.set(self.busy_ns.get() + ns);
        let mut sp = self.split_ns.get();
        sp[2] += ns;
        self.split_ns.set(sp);
        Ok(())
    }

    fn try_finals(&self) -> Result<Vec<Fp2>, String> {
        if self.next != self.n_vars {
            return Err(format!("metal sumcheck: finals need all folds (got {}, expected {})", self.next, self.n_vars));
        }
        if self.pending.is_some() || self.fold_r.is_some() {
            return Err("metal sumcheck: pending round or deferred fold at finals".into());
        }
        if self.prelude.is_some() {
            return Err("[ZK60-METAL A12] the tables were read before their deferred device build ran".into());
        }
        if std::env::var("HL_METAL_TIMING").map(|v| v == "1").unwrap_or(false) {
            let sp = self.split_ns.get();
            eprintln!(
                "[ZK60-METAL] sumcheck rounds ({}): {} tables, {} rounds, degree {} in {:.4} s (round 0 {:.4}, rounds 1.. {:.4}, folds {:.4}; max threads/group {} / {})",
                if self.sc_fast { "sc-chain-fast" } else { "std" },
                self.k,
                self.n_vars,
                self.degree,
                self.busy_ns.get() as f64 * 1e-9,
                sp[0] as f64 * 1e-9,
                sp[1] as f64 * 1e-9,
                sp[2] as f64 * 1e-9,
                self.pipe0.max_total_threads_per_threadgroup(),
                self.pipe.max_total_threads_per_threadgroup()
            );
        }
        Ok(self.finals_inner())
    }
}

impl zkp_core::sumcheck::SumcheckRounds for MetalRounds {
    fn n_vars(&self) -> usize {
        self.n_vars
    }
    fn degree(&self) -> usize {
        self.degree
    }

    fn round(&mut self, j: usize) -> Vec<Fp2> {
        self.try_round(j).expect("metal sumcheck round")
    }

    fn fold(&mut self, r: Fp2) {
        self.try_fold(r).expect("metal sumcheck fold")
    }

    fn finals(&self) -> Vec<Fp2> {
        self.try_finals().expect("metal sumcheck finals")
    }
}

// ------------------------------------------- M4k: the late rounds on the host

/// [ZK60-METAL M4k] the host round a device round must beat: a device round
/// costs about 0.35-0.4 ms here whatever its size (command buffer, wait,
/// partial sum; `logs/m4g_split.log`, 18 rounds of 3 tables in 6.8 ms)
const TAIL_ROUND_BUDGET_S: f64 = 2.5e-4;

/// [M5e] the host-tail budget, overridable for an A/B (`HL_METAL_TAIL_BUDGET_US`,
/// microseconds). Which side computes a round changes no byte (M4k).
fn tail_round_budget_s() -> f64 {
    static B: OnceLock<f64> = OnceLock::new();
    *B.get_or_init(|| std::env::var("HL_METAL_TAIL_BUDGET_US").ok().and_then(|v| v.parse::<f64>().ok()).filter(|v| v.is_finite() && *v >= 0.0).map(|us| us * 1e-6).unwrap_or(TAIL_ROUND_BUDGET_S))
}

fn measure_per_eval(poly: &(dyn Fn(&[Fp2]) -> Fp2 + Sync), k: usize) -> f64 {
    let pts: Vec<Vec<Fp2>> = (0..8u64).map(|s| (0..k as u64).map(|t| Fp2::new(Fp::new(s * 7919 + t * 104_729 + 1), Fp::new(t + 3 * s + 1))).collect()).collect();
    let t = std::time::Instant::now();
    let mut sink = Fp2::ZERO;
    for p in &pts {
        sink = sink.add(poly(p));
    }
    std::hint::black_box(sink);
    t.elapsed().as_secs_f64() / 8.0
}

#[cold]
#[inline(never)]
fn measure_per_eval_w2(poly: &(dyn Fn(&[Fp2]) -> Fp2 + Sync), k: usize, topo_key: Option<&Arc<[u8]>>, n_vars: usize) -> f64 {
    if let Some(tk) = topo_key {
        let key = (Arc::clone(tk), n_vars);
        if let Ok(c) = ctx() {
            if let Some(pe) = c.tail_per_eval.read().ok().and_then(|g| g.get(&key).copied()) {
                return pe;
            }
            let pe = measure_per_eval(poly, k);
            if let Ok(mut g) = c.tail_per_eval.write() {
                g.insert(key, pe);
            }
            return pe;
        }
    }
    measure_per_eval(poly, k)
}

impl MetalRounds {
    /// **[ZK60-METAL M4k]** this sumcheck, finished on the HOST from the first
    /// round whose host cost (pairs x points evaluated x one evaluation of
    /// `poly`, timed here on eight points) is under a device round's latency.
    /// `poly` is the slot's own polynomial (the closure the IR was checked
    /// against before this kernel was allowed to run), so a host round is the
    /// `ClosureRounds` round over the same tables: the same unmasked values, the
    /// same s(1) recovery, the same folds. Where the switch lands changes no
    /// value. `HL_METAL_HOST_TAIL=0` keeps every round on the device.
    pub fn with_host_tail(self, poly: &(dyn Fn(&[Fp2]) -> Fp2 + Sync)) -> TailedRounds<'_> {
        let k = self.k;
        let per_eval = if crate::zk::host_fast_w2_on() {
            measure_per_eval_w2(poly, k, self.topo_key.as_ref(), self.n_vars)
        } else {
            measure_per_eval(poly, k)
        };
        let on = std::env::var("HL_METAL_HOST_TAIL").map(|v| v != "0").unwrap_or(true);
        let (degree, n_vars) = (self.degree, self.n_vars);
        TailedRounds { dev: Some(self), host: Vec::new(), poly, per_eval, on, degree, n_vars, next: 0, pending: None, recover_one: false, unmasked_claim: None, host_rounds: 0 }
    }

    fn try_run_fold_now(&self, half: usize, r: Fp2) -> Result<(), String> {
        let c = ctx()?;
        trace_detail(|| format!("{} | k={} half={half} to-host", self.label, self.k));
        objc::rc::autoreleasepool(|| {
            run_tagged(c, "fold", |enc| {
                enc.set_buffer(0, Some(&self.tabs), 0);
                set_args(enc, 1, &FoldTabArgs { half: half as u64, cap: self.cap as u64, k: self.k as u64, r0: r.c0.0, r1: r.c1.0 });
                dispatch_2d(c, enc, fold_kernels().0, half as u64, self.k as u64);
                Ok(())
            })
        })
    }

    /// [M4k] the current tables (`len` entries each) as host vectors, any
    /// deferred fold run first, and the claim-recovery state
    fn try_into_host(mut self) -> Result<(Vec<Vec<Fp2>>, bool, Option<Fp2>), String> {
        // [A12] a deferred table build not yet run (the host takes the first round)
        if let Some(pre) = self.prelude.take() {
            let c = ctx()?;
            let tabs: &metal::BufferRef = &self.tabs;
            trace_detail(|| format!("{} | k={} log_cap={} plans={} to-host", self.label, self.k, self.cap.trailing_zeros(), pre.args.len()));
            objc::rc::autoreleasepool(|| run_tagged_pre(c, "tables", Some((&pre, tabs)), |_| Ok(())))?;
            if pre.flagged() {
                return Err("[ZK60-METAL A12] a base-field table built on the device has an extension word".into());
            }
        }
        if let Some((fh, r)) = self.fold_r.take() {
            self.try_run_fold_now(fh, r)?;
        }
        let raw = as_u64s(&self.tabs, self.k * self.cap * 2);
        let tables = (0..self.k).map(|t| (0..self.len).map(|i| Fp2::new(Fp(raw[(t * self.cap + i) * 2]), Fp(raw[(t * self.cap + i) * 2 + 1]))).collect()).collect();
        Ok((tables, self.recover_one, self.unmasked_claim))
    }
}

/// [`MetalRounds`] with its late rounds on the host ([`MetalRounds::with_host_tail`]).
pub struct TailedRounds<'p> {
    dev: Option<MetalRounds>,
    host: Vec<Vec<Fp2>>,
    poly: &'p (dyn Fn(&[Fp2]) -> Fp2 + Sync),
    per_eval: f64,
    on: bool,
    degree: usize,
    n_vars: usize,
    next: usize,
    pending: Option<Vec<Fp2>>,
    recover_one: bool,
    unmasked_claim: Option<Fp2>,
    host_rounds: usize,
}

impl TailedRounds<'_> {
    /// the folded tables after the last round, as [`MetalRounds::final_tables`]
    pub fn final_tables(&self) -> Vec<Vec<Fp2>> {
        match &self.dev {
            Some(d) => d.final_tables(),
            None => self.host.iter().map(|t| vec![t[0]]).collect(),
        }
    }

    /// how many rounds ran on the host (diagnostics)
    pub fn host_rounds(&self) -> usize {
        self.host_rounds
    }

    /// `ClosureRounds::round` (zkp-core sumcheck/rounds.rs), one thread: the
    /// small tables of the last rounds
    fn host_round(&mut self) -> Vec<Fp2> {
        let k = self.host.len();
        let half = self.host[0].len() / 2;
        let claim = if self.recover_one { self.unmasked_claim } else { None };
        let eval_one = claim.is_none();
        let mut acc = vec![Fp2::ZERO; self.degree + 1];
        let (mut cur, mut dif) = (vec![Fp2::ZERO; k], vec![Fp2::ZERO; k]);
        for i in 0..half {
            for (t, tb) in self.host.iter().enumerate() {
                cur[t] = tb[i];
                dif[t] = tb[i + half].sub(tb[i]);
            }
            acc[0] = acc[0].add((self.poly)(&cur));
            for d in 1..=self.degree {
                for t in 0..k {
                    cur[t] = cur[t].add(dif[t]);
                }
                if d != 1 || eval_one {
                    acc[d] = acc[d].add((self.poly)(&cur));
                }
            }
        }
        if let Some(claim) = claim {
            acc[1] = claim.sub(acc[0]);
        }
        self.pending = Some(acc.clone());
        self.host_rounds += 1;
        acc
    }
}

impl TailedRounds<'_> {
    fn try_round(&mut self, j: usize) -> Result<Vec<Fp2>, String> {
        if j != self.next {
            return Err(format!("metal sumcheck: round order mismatch (got {j}, expected {})", self.next));
        }
        if let Some(d) = self.dev.as_mut() {
            let half = d.len / 2;
            let points = if d.recover_one && d.unmasked_claim.is_some() { self.degree } else { self.degree + 1 };
            if !self.on || (half * points) as f64 * self.per_eval > tail_round_budget_s() {
                return d.try_round(j);
            }
            let dev = self.dev.take().ok_or_else(|| "metal sumcheck: missing device evaluator".to_string())?;
            let (tables, recover_one, unmasked_claim) = dev.try_into_host()?;
            self.host = tables;
            self.recover_one = recover_one;
            self.unmasked_claim = unmasked_claim;
        }
        if self.pending.is_some() {
            return Err("metal sumcheck: round needs the preceding fold".into());
        }
        Ok(self.host_round())
    }

    fn try_fold(&mut self, r: Fp2) -> Result<(), String> {
        match self.dev.as_mut() {
            Some(d) => d.try_fold(r)?,
            None => {
                let sums = self.pending.take().ok_or_else(|| "metal sumcheck: fold needs a round".to_string())?;
                if self.recover_one {
                    self.unmasked_claim = Some(zkp_core::mle::interpolate_eval(&sums, r));
                }
                let half = self.host[0].len() / 2;
                for tb in self.host.iter_mut() {
                    let (lo, hi) = tb.split_at_mut(half);
                    for (a, b) in lo.iter_mut().zip(hi.iter()) {
                        *a = a.add(r.mul(b.sub(*a)));
                    }
                    tb.truncate(half);
                }
            }
        }
        self.next += 1;
        Ok(())
    }

    fn try_finals(&self) -> Result<Vec<Fp2>, String> {
        if self.next != self.n_vars {
            return Err(format!("metal sumcheck: finals need all folds (got {}, expected {})", self.next, self.n_vars));
        }
        match &self.dev {
            Some(d) => d.try_finals(),
            None => {
                if self.pending.is_some() {
                    return Err("metal sumcheck: pending round at host finals".into());
                }
                Ok(self.host.iter().map(|t| t[0]).collect())
            }
        }
    }
}

impl zkp_core::sumcheck::SumcheckRounds for TailedRounds<'_> {
    fn n_vars(&self) -> usize {
        self.n_vars
    }
    fn degree(&self) -> usize {
        self.degree
    }

    fn round(&mut self, j: usize) -> Vec<Fp2> {
        self.try_round(j).expect("metal sumcheck round")
    }

    fn fold(&mut self, r: Fp2) {
        self.try_fold(r).expect("metal sumcheck fold")
    }

    fn finals(&self) -> Vec<Fp2> {
        self.try_finals().expect("metal sumcheck finals")
    }
}

// ------------------------------------- M6: a sumcheck's device rounds in one submission

/// **[ZK60-METAL M6]** the host-tail budget when the device rounds are
/// batched. A batched device round costs about 0.025 ms of fixed time against
/// about 0.21 ms in a command buffer of its own (`logs/m6_probe`, 190 and
/// 1000 rounds), so the host takes only the rounds cheaper than that.
/// `HL_METAL_BATCH_TAIL_US` overrides it (microseconds; 0 keeps every round
/// on the device). Which side computes a round changes no byte (M4k).
const BATCH_TAIL_BUDGET_S: f64 = 2.5e-5;

fn batch_tail_budget_s() -> f64 {
    static B: OnceLock<f64> = OnceLock::new();
    *B.get_or_init(|| std::env::var("HL_METAL_BATCH_TAIL_US").ok().and_then(|v| v.parse::<f64>().ok()).filter(|v| v.is_finite() && *v >= 0.0).map(|us| us * 1e-6).unwrap_or(BATCH_TAIL_BUDGET_S))
}

#[cfg(test)]
static BATCH_TEST: AtomicUsize = AtomicUsize::new(0);

#[cfg(test)]
pub fn set_batch_for_test(on: Option<bool>) -> Option<bool> {
    let v = match on {
        None => 0,
        Some(false) => 1,
        Some(true) => 2,
    };
    match BATCH_TEST.swap(v, Ordering::Relaxed) {
        1 => Some(false),
        2 => Some(true),
        _ => None,
    }
}

#[cfg(test)]
thread_local! {
    static BATCH_TL: std::cell::Cell<Option<bool>> = const { std::cell::Cell::new(None) };
}

/// Thread-local RAII override for [`batch_on()`] in unit tests so tests are
/// isolated from process-wide `BATCH_TEST` toggles and `HL_METAL_BATCH`.
#[cfg(test)]
pub struct BatchModeGuard {
    prev: Option<bool>,
}

#[cfg(test)]
impl BatchModeGuard {
    pub fn set(on: Option<bool>) -> Self {
        Self { prev: BATCH_TL.with(|c| c.replace(on)) }
    }
}

#[cfg(test)]
impl Drop for BatchModeGuard {
    fn drop(&mut self) {
        BATCH_TL.with(|c| c.set(self.prev));
    }
}

/// `HL_METAL_BATCH=0` restores one command buffer per device round (M4).
fn batch_on() -> bool {
    #[cfg(test)]
    if let Some(b) = BATCH_TL.with(|c| c.get()) {
        return b;
    }
    #[cfg(test)]
    match BATCH_TEST.load(Ordering::Relaxed) {
        1 => return false,
        2 => return true,
        _ => {}
    }
    static B: OnceLock<bool> = OnceLock::new();
    *B.get_or_init(|| std::env::var("HL_METAL_BATCH").map(|v| v != "0").unwrap_or(true))
}

/// the widest round message the device transcript step absorbs (`fs_absorb_round`)
const FS_MAX_POINTS: usize = 8;

/// [M6] a round with more partials than this per point is first reduced
/// across the whole GPU to `PART_RED_WIDTH` per point (`k_sc_part_reduce`):
/// one threadgroup reading 2^17 x (D + 1) partials cost about 0.3 ms a round
/// (`logs/m6diag`, the 2^19-table slots at 0.36 ms per batched round)
const PART_RED_MIN: usize = 4096;
const PART_RED_WIDTH: usize = 4096;

#[repr(C)]
struct PartRedArgs {
    nthreads: u32,
    d1: u32,
    width: u32,
    eval_one: u32,
    /// [A27] the evaluated degree: points above it are not read (written zero)
    de: u32,
}

#[repr(C)]
struct FsStepArgs {
    nthreads: u32,
    d1: u32,
    j: u32,
    eval_one: u32,
    tgw: u32,
    /// [A27] the evaluated degree: the points above it are extrapolated from
    /// `s(0..=de)` with the weights in buffer 5 ([`extrapolation_weights`])
    de: u32,
}
#[repr(C)]
struct FoldDevArgs {
    half: u64,
    cap: u64,
    k: u64,
    roff: u64,
}
#[repr(C)]
struct FoldDevXYArgs {
    half: u64,
    cap: u64,
    k: u64,
    m: u64,
    roff: u64,
}

static SC_BATCH_ROUNDS: AtomicU64 = AtomicU64::new(0);
static SC_BATCHES: AtomicU64 = AtomicU64::new(0);

/// (device sumchecks batched, their rounds) (diagnostics)
pub fn batch_stats() -> (u64, u64) {
    (SC_BATCHES.load(Ordering::Relaxed), SC_BATCH_ROUNDS.load(Ordering::Relaxed))
}

fn words_le(b: &[u8; 32]) -> [u64; 8] {
    std::array::from_fn(|i| u32::from_le_bytes([b[4 * i], b[4 * i + 1], b[4 * i + 2], b[4 * i + 3]]) as u64)
}

impl MetalRounds {
    /// **[M6]** rounds `0..nd` of this sumcheck in ONE command buffer: per
    /// round the round kernel, the transcript step (`k_sc_fs_step`: reduce,
    /// recover s(1), CFS-mask, absorb `sc-round`, squeeze) and the fold by the
    /// device's challenge. Returns the device's unmasked rounds and
    /// challenges, UNCHECKED: the caller replays them through `tr`. `tr` is
    /// only read (its state, counter and key) and must not have a masker.
    fn try_batched_rounds(&mut self, nd: usize, mask: &zkp_core::sumcheck::CfsMask, c: Fp2, tr: &crate::transcript::Transcript) -> Result<(Vec<Vec<Fp2>>, Vec<Fp2>), String> {
        let cx = ctx()?;
        let (d, d1) = (self.degree, self.degree + 1);
        if self.next != 0 || self.pending.is_some() || self.fold_r.is_some() || nd == 0 || nd > self.n_vars || d1 > FS_MAX_POINTS || mask.degree != d || mask.n_vars < self.n_vars {
            return Err("metal batched rounds: state, round count or mask shape".into());
        }
        let n = mask.n_vars;
        // the mask's per-round terms that do not depend on the challenges
        let a = |i: usize, e: usize| mask.coeffs[2 + i * d + (e - 1)];
        let u = |i: usize, x: Fp2| {
            let (mut acc, mut xp) = (Fp2::ZERO, Fp2::ONE);
            for e in 1..=d {
                xp = xp.mul(x);
                acc = acc.add(a(i, e).mul(xp));
            }
            acc
        };
        let half_inv = Fp::new(2).inv();
        let mut suffix = vec![Fp2::ZERO; n + 1];
        for i in (0..n).rev() {
            suffix[i] = suffix[i + 1].add(u(i, Fp2::ONE).mul_base(half_inv));
        }
        let mut mk: Vec<u64> = Vec::with_capacity(4 + d1 + nd * 2 * (2 + d1 + d));
        let push = |mk: &mut Vec<u64>, v: Fp2| {
            mk.push(v.c0.0);
            mk.push(v.c1.0);
        };
        push(&mut mk, c);
        push(&mut mk, mask.coeffs[1]);
        for i in 0..d1 {
            // zkp-core `mle::interpolate_eval`'s weights 1 / prod_{m != i} (i - m)
            let mut den = Fp::ONE;
            for m in 0..d1 {
                if m != i {
                    den = den.mul(Fp::from_i64(i as i64 - m as i64));
                }
            }
            mk.push(den.inv().0);
        }
        for j in 0..nd {
            let scale = Fp2::from_u64(1u64 << (n - 1 - j));
            debug_assert_eq!(scale.c1.0, 0, "k_sc_fs_step_v3 assumes real base-field scale");
            push(&mut mk, scale);
            push(&mut mk, mask.coeffs[0].add(suffix[j + 1]));
            for x in 0..d1 {
                push(&mut mk, u(j, Fp2::from_u64(x as u64)));
            }
            for e in 1..=d {
                push(&mut mk, a(j, e));
            }
        }
        let mut fs = [0u64; 32];
        fs[..8].copy_from_slice(&words_le(&tr.state()));
        let key = tr.fs_key();
        fs[8..16].copy_from_slice(&words_le(&key.unwrap_or([0u8; 32])));
        fs[16] = tr.counter();
        fs[17] = key.is_some() as u64;
        fs[18] = self.recover_one as u64;
        if let Some(cl) = self.unmasked_claim.filter(|_| self.recover_one) {
            fs[19] = cl.c0.0;
            fs[20] = cl.c1.0;
        }
        fs[23] = 1; // the empty product of the challenges
        let rec = 2 * (2 * d1 + 1);
        let fast_pipes = if self.sc_fast { Some(sc_chain_fast_pipes(cx).map_err(Clone::clone)?) } else { None };
        let (fs_pipe, tgw) = if let Some(fp) = fast_pipes {
            (&fp.fs_step_v3, 256u64)
        } else {
            let p = &cx.pipes["k_sc_fs_step"];
            let tg_max = p.max_total_threads_per_threadgroup().min(256);
            (p, 1u64 << (63 - tg_max.leading_zeros()))
        };
        let t0 = std::time::Instant::now();
        // [A12] the tables' deferred device build, ahead of the batch's rounds
        let pre = self.prelude.take();
        // [A27] the extrapolation weights of the points above the evaluated degree
        // (one zero word when every point is evaluated: the step reads none)
        let de = self.de;
        let mut xw: Vec<Fp> = extrapolation_weights(de, d).into_iter().flatten().collect();
        if xw.is_empty() {
            xw.push(Fp::ZERO);
        }
        let (sums, rs) = objc::rc::autoreleasepool(|| -> Result<(Vec<Vec<Fp2>>, Vec<Fp2>), String> {
            let mkb = upload(cx, &mk.iter().map(|&w| Fp(w)).collect::<Vec<Fp>>())?;
            let fsb = upload(cx, &fs.iter().map(|&w| Fp(w)).collect::<Vec<Fp>>())?;
            let xwb = upload(cx, &xw)?;
            let out = shared_buffer(cx, (nd * rec * 8) as u64)?;
            let part2 = if fast_pipes.is_some() { None } else { Some(shared_buffer(cx, (PART_RED_WIDTH * d1 * 16) as u64)?) };
            let mut claim_known = self.recover_one && self.unmasked_claim.is_some();
            let tabs: &metal::BufferRef = &self.tabs;
            trace_detail(|| format!("{} | k={} m={} log_cap={} deg={} de={de} nd={nd} n_vars={} recover={} pre={} sc={}", self.label, self.k, self.m, self.cap.trailing_zeros(), self.degree, self.n_vars, self.recover_one as u8, pre.as_ref().map(|p| p.args.len()).unwrap_or(0), if fast_pipes.is_some() { "fast" } else { "std" }));
            // [A27] the materialized tables' values, ahead of round 0's kernel
            let mat = self.mat_pending;
            run_tagged_pre(cx, "batch", pre.as_ref().map(|p| (p, tabs)), |enc| {
                if mat {
                    self.encode_mat(enc);
                }
                for j in 0..=nd {
                    if j > 0 {
                        // the fold of round j - 1 by the device's challenge
                        let hprev = (self.len >> (j - 1)) / 2;
                        let roff = ((j - 1) * rec + 4 * d1) as u64;
                        if let Some(fp) = fast_pipes.filter(|_| a27_fold_on()) {
                            // [K9 C1 / M2 / L4] fused tabs + xtabs fold in one dispatch (all 1..=nd so xtabs stays consistent; respects HL_A27_FOLD=0)
                            if let Some(x) = self.xtabs.as_ref() {
                                enc.set_buffer(0, Some(&self.tabs), 0);
                                enc.set_buffer(1, Some(x), 0);
                                set_args(enc, 2, &FoldDevXYArgs { half: hprev as u64, cap: self.cap as u64, k: self.k as u64, m: self.m as u64, roff });
                                enc.set_buffer(3, Some(&out), 0);
                                dispatch_2d_pipe(enc, &fp.fold_dev3_xy, hprev as u64, (self.k + self.m) as u64);
                            } else {
                                enc.set_buffer(0, Some(&self.tabs), 0);
                                set_args(enc, 1, &FoldDevArgs { half: hprev as u64, cap: self.cap as u64, k: self.k as u64, roff });
                                enc.set_buffer(2, Some(&out), 0);
                                dispatch_2d(cx, enc, fold_kernels().1, hprev as u64, self.k as u64);
                            }
                        } else {
                            enc.set_buffer(0, Some(&self.tabs), 0);
                            set_args(enc, 1, &FoldDevArgs { half: hprev as u64, cap: self.cap as u64, k: self.k as u64, roff });
                            enc.set_buffer(2, Some(&out), 0);
                            dispatch_2d(cx, enc, fold_kernels().1, hprev as u64, self.k as u64);
                            self.encode_xfold(cx, enc, hprev, None, Some((&out, roff)));
                        }
                    }
                    if j == nd {
                        break;
                    }
                    let half = (self.len >> j) / 2;
                    let eval_one = !claim_known;
                    let nthreads = sc_threads(half, self.per, self.cap_log);
                    let pipe = if j == 0 { &self.pipe0 } else { &self.pipe };
                    enc.set_compute_pipeline_state(pipe);
                    enc.set_buffer(0, Some(&self.tabs), 0);
                    enc.set_buffer(1, Some(&self.part), 0);
                    enc.set_buffer(2, Some(&self.coefs), 0);
                    if let Some(x) = self.xtabs.as_ref() {
                        enc.set_buffer(4, Some(x), 0);
                    }
                    set_args(enc, 3, &RoundArgs { half: half as u64, cap: self.cap as u64, eval_one: eval_one as u32, nthreads: nthreads as u32 });
                    // [A27] the points up to the evaluated degree only
                    let np = if eval_one { de + 1 } else { de };
                    let grid = (nthreads.div_ceil(32) * 32 * np) as u64;
                    let tg_raw = pipe.max_total_threads_per_threadgroup().min(self.tg).min(grid);
                    let tg = if fast_pipes.is_some() { (tg_raw & !31).max(32) } else { tg_raw };
                    enc.dispatch_threads(MTLSize::new(grid, 1, 1), MTLSize::new(tg, 1, 1));
                    // [K9 A] under sc_fast, each 32-lane SIMD group already reduced to 1 SoA entry
                    // -> skip `k_sc_part_reduce` completely and pass `n_sg` directly to `k_sc_fs_step_v3`
                    let (src, count) = if fast_pipes.is_some() {
                        (&self.part, nthreads.div_ceil(32))
                    } else if nthreads > PART_RED_MIN {
                        let p2 = part2.as_ref().ok_or_else(|| "metal batched rounds: missing part2 reduction buffer".to_string())?;
                        enc.set_buffer(0, Some(&self.part), 0);
                        enc.set_buffer(1, Some(p2), 0);
                        set_args(enc, 2, &PartRedArgs { nthreads: nthreads as u32, d1: d1 as u32, width: PART_RED_WIDTH as u32, eval_one: eval_one as u32, de: de as u32 });
                        dispatch_2d(cx, enc, "k_sc_part_reduce", PART_RED_WIDTH as u64, 1);
                        (p2, PART_RED_WIDTH)
                    } else {
                        (&self.part, nthreads)
                    };
                    enc.set_compute_pipeline_state(fs_pipe);
                    enc.set_buffer(0, Some(src), 0);
                    enc.set_buffer(1, Some(&fsb), 0);
                    enc.set_buffer(2, Some(&mkb), 0);
                    enc.set_buffer(3, Some(&out), 0);
                    set_args(enc, 4, &FsStepArgs { nthreads: count as u32, d1: d1 as u32, j: j as u32, eval_one: eval_one as u32, tgw: tgw as u32, de: de as u32 });
                    enc.set_buffer(5, Some(&xwb), 0);
                    enc.dispatch_thread_groups(MTLSize::new(1, 1, 1), MTLSize::new(tgw, 1, 1));
                    claim_known = self.recover_one;
                }
                Ok(())
            })?;
            // [A12] the deferred build's base-field tables were base by
            // construction; a word the device flags is a device fault
            if pre.as_ref().is_some_and(|p| p.flagged()) {
                return Err("[ZK60-METAL A12] a base-field table built on the device has an extension word".into());
            }
            let o = as_u64s(&out, nd * rec);
            let at = |w: usize| Fp2::new(Fp(o[w]), Fp(o[w + 1]));
            let sums = (0..nd).map(|j| (0..d1).map(|x| at(j * rec + 2 * x)).collect()).collect();
            let rs = (0..nd).map(|j| at(j * rec + 4 * d1)).collect();
            Ok((sums, rs))
        })?;
        self.mat_pending = false;
        self.len >>= nd;
        self.next = nd;
        let ns = t0.elapsed().as_nanos() as u64;
        SC_ROUND_NS.fetch_add(ns, Ordering::Relaxed);
        self.busy_ns.set(self.busy_ns.get() + ns);
        SC_BATCHES.fetch_add(1, Ordering::Relaxed);
        SC_BATCH_ROUNDS.fetch_add(nd as u64, Ordering::Relaxed);
        if fast_pipes.is_some() {
            SC_CHAIN_FAST_BATCHES.fetch_add(1, Ordering::Relaxed);
        }
        Ok((sums, rs))
    }
}

impl TailedRounds<'_> {
    /// [M6] how many leading rounds run batched on the device: those the host
    /// tail would not take at the batched budget (all of them when the tail
    /// is off), 0 when batching does not apply
    fn batched_round_count(&self) -> usize {
        let Some(d) = self.dev.as_ref() else { return 0 };
        if !batch_on() || d.next != 0 || d.pending.is_some() || d.fold_r.is_some() || self.degree + 1 > FS_MAX_POINTS {
            return 0;
        }
        let budget = batch_tail_budget_s();
        let mut claim_known = d.recover_one && d.unmasked_claim.is_some();
        let mut nd = 0;
        for j in 0..self.n_vars {
            let half = d.len >> (j + 1);
            let points = if claim_known { self.degree } else { self.degree + 1 };
            if self.on && (half * points) as f64 * self.per_eval <= budget {
                break;
            }
            nd += 1;
            claim_known = d.recover_one;
        }
        nd
    }

    /// **[ZK60-METAL M6]** Fallible `crate::zk::masked_prove_rounds` for this
    /// evaluator, with its device rounds in ONE command buffer
    /// ([`MetalRounds::try_batched_rounds`]). The host then REPLAYS each device
    /// round through `tr` with the real `CfsMasker`: s(1) recomputed from its
    /// own claim, the masked message absorbed, the challenge drawn, and the
    /// device's challenge required to equal it (the device folded by it). Any
    /// Metal command buffer failure, A12 base-field fault, or M6 device/host
    /// mismatch returns `Err(String)` with the masker removed from `tr` so the
    /// caller can fall back cleanly to the CPU oracle (or fail closed under
    /// `HL_GPU_REQUIRED=1`). Returns (masked rounds, challenges, finals), the
    /// transcript left exactly as the CPU leaves it.
    pub fn try_masked_prove(
        &mut self,
        mask: &zkp_core::sumcheck::CfsMask,
        c: Fp2,
        tr: &mut crate::transcript::Transcript,
    ) -> Result<(Vec<Vec<Fp2>>, Vec<Fp2>, Vec<Fp2>), String> {
        assert!(!c.is_zero(), "zero mask challenge: abandon proof attempt");
        assert_eq!(self.degree, mask.degree, "masked evaluator degree mismatch");
        assert!(self.n_vars <= mask.n_vars, "masked evaluator variable count");
        let nd = self.batched_round_count();
        if nd < 2 {
            tr.set_masker(Box::new(zkp_core::sumcheck::CfsMasker { mask: mask.clone(), c, challenges: Vec::new() }));
            let run: Result<(Vec<Fp2>, Vec<Fp2>), String> = (|| {
                let mut challenges = Vec::with_capacity(self.n_vars);
                for j in 0..self.n_vars {
                    let sums = self.try_round(j)?;
                    if sums.len() != self.degree + 1 {
                        return Err(format!("metal sumcheck: round length mismatch ({} != {})", sums.len(), self.degree + 1));
                    }
                    tr.absorb_fp2(b"sc-round", &sums);
                    let r = tr.challenge_fp2();
                    self.try_fold(r)?;
                    challenges.push(r);
                }
                let finals = self.try_finals()?;
                Ok((challenges, finals))
            })();
            let (_, masked) = tr.take_masker();
            let (challenges, finals) = run?;
            return Ok((masked, challenges, finals));
        }
        let t0 = std::time::Instant::now();
        let dev = self.dev.as_mut().ok_or_else(|| "metal sumcheck: missing device evaluator".to_string())?;
        let fast_chain = dev.sc_fast;
        #[allow(unused_mut)]
        let (mut dev_sums, mut dev_r) = dev.try_batched_rounds(nd, mask, c, tr)?;
        #[cfg(test)]
        {
            let mode = INJECT_M6_CORRUPT.with(|cell| cell.replace(0));
            if mode == 1 {
                let target = if dev.recover_one && dev.unmasked_claim.is_some() { 0 } else { 1.min(nd - 1) };
                dev_sums[target][1] = dev_sums[target][1].add(Fp2::ONE);
            } else if mode == 2 {
                dev_r[0] = dev_r[0].add(Fp2::ONE);
            }
        }
        tr.set_masker(Box::new(zkp_core::sumcheck::CfsMasker { mask: mask.clone(), c, challenges: Vec::new() }));
        let recover = dev.recover_one;
        let de = dev.de;
        let mut claim = if recover { dev.unmasked_claim } else { None };
        let run: Result<(Vec<Fp2>, Vec<Fp2>, f64), String> = (|| {
            let mut challenges = Vec::with_capacity(self.n_vars);
            for j in 0..nd {
                let mut sums = dev_sums[j].clone();
                if let Some(cl) = claim {
                    sums[1] = cl.sub(sums[0]);
                }
                // [A27] and the points above the evaluated degree, from the same values
                extrapolate(&mut sums, de);
                if sums != dev_sums[j] {
                    return Err(format!(
                        "[ZK60-METAL M6] the device's s(1) differs from the host's claim at round {j} of {}",
                        self.n_vars
                    ));
                }
                tr.absorb_fp2(b"sc-round", &sums);
                let r = tr.challenge_fp2();
                if r != dev_r[j] {
                    return Err(format!(
                        "[ZK60-METAL M6] the device transcript differs from the host's at round {j} of {}",
                        self.n_vars
                    ));
                }
                if recover {
                    claim = Some(zkp_core::mle::interpolate_eval(&sums, r));
                }
                challenges.push(r);
            }
            if recover {
                if let Some(dev) = self.dev.as_mut() {
                    dev.unmasked_claim = claim;
                }
            }
            self.next = nd;
            let replay_s = t0.elapsed().as_secs_f64();
            for j in nd..self.n_vars {
                let sums = self.try_round(j)?;
                if sums.len() != self.degree + 1 {
                    return Err(format!("metal sumcheck: round length mismatch ({} != {})", sums.len(), self.degree + 1));
                }
                tr.absorb_fp2(b"sc-round", &sums);
                let r = tr.challenge_fp2();
                self.try_fold(r)?;
                challenges.push(r);
            }
            let finals = self.try_finals()?;
            Ok((challenges, finals, replay_s))
        })();
        let (_, masked) = tr.take_masker();
        let (challenges, finals, replay_s) = run?;
        if std::env::var("HL_METAL_TIMING").map(|v| v == "1").unwrap_or(false) {
            eprintln!(
                "[ZK60-METAL M6] {} of {} rounds batched (degree {}, {}), batch + replay {:.4} s, then {} host rounds",
                nd,
                self.n_vars,
                self.degree,
                if fast_chain { "sc-chain-fast" } else { "std" },
                replay_s,
                self.host_rounds
            );
        }
        Ok((masked, challenges, finals))
    }
}

// ============================================================================
// [A4, 2026-11-05] THE WITNESS WEIGHT PRODUCTS ON THE DEVICE, EXACTLY
// (`docs/zkmatrix-poc/ZK60_EFFICIENCY_PLAN_20261105.md`, item A4;
// `results/zk60_effplan_20261105/a4/README.md`).
//
// WHAT. `out[t, j] = sum_i x[t, i] w(i, j)` for the private block's seven weight
// products (`private_block/witness.rs`: `matmul`, `matmul_in_out`), with int16
// activations `x` and int8 weights `w` stored (output, input) or (input, output).
// The CPU path (`tiled16` there) stays the reference and the default: the builder
// calls here only under `gpu::enabled()`, for a product large enough to pay,
// and the activations must fit i16 (otherwise `Ok(None)`: the CPU path, silently).
// Every output is an exact integer, so the device must return the same words.
//
// PRIVACY. `x` and `out` are private witness values. They stay on this machine
// (unified memory, the local GPU); nothing here prints, hashes or keeps them: the
// packed activations go back to the buffer pool (stale contents are never read,
// see `PBuf`), the result plane is the caller's own `Vec`, and an error names a
// shape or a device state, never a value.
//
// TWO EXACT ROUTES (`HL_GPU_WITNESS_ROUTE`; (b) at the 2 x 4 layout is the
// default, the fastest measured on the GPU's clock, see the README):
//
// (b) `simd4x2` / `simd2x4`, `k_wprod_sg<FM, FN>` (two simdgroup layouts of the
// same arithmetic): FlashProve's byte decomposition (`products.cuh`,
// pinned in `results/zk60_astra_20261026/flashprove_comparison_20261104/`) on
// the float matrix units (`simdgroup_float8x8`), which Metal has instead of INT8
// tensor cores. THE BOUND, proved:
// * x in [-32768, 32767] splits as x = 256 hi + lo, lo = x & 255 in [0, 255] and
//   hi = (x - lo) / 256 in [-128, 127] (an exact division). w is in [-128, 127].
//   Every operand is an integer of magnitude <= 255, a binary32 value.
// * |lo w| <= 255 * 128 = 32,640 and |hi w| <= 128 * 128 = 16,384.
// * A SLAB is 512 consecutive terms (16 tiles of 32, `WP_SLAB_TILES`). Whatever
//   order or fusion the matrix hardware uses, each value it forms inside a slab is
//   a sum of a subset of the slab's products, so its magnitude is at most
//   512 * 32,640 = 16,711,680 < 2^24 = 16,777,216. Every integer of magnitude
//   <= 2^24 is a binary32 value, and a multiply or add whose exact result is
//   representable returns it unchanged (correct or faithful rounding alike).
//   So every slab sum is the exact integer.
// * Each slab sum converts to int32 exactly and is added to an int32 total:
//   |sum lo w| <= K * 32,640 < 2^31 for K <= 65,536 terms (`WP_MAX_K`, checked
//   before any device work); the same for hi. The output is then
//   256 * hi_total + lo_total in int64 = sum x w, exactly.
// * The library is compiled with fast math OFF, and a start-up self-check runs
//   every route at these bounds against the host's i64 sums; any difference turns
//   the device path off for the process (every call declines).
//
// (a) `int`, `k_wprod_int`: plain int32 multiply-adds in a tiled kernel.
// |x w| <= 32,768 * 128 = 2^22, so an int32 partial over 256 terms
// (`WP_INT_TILES` tiles of 32) is at most 2^30 < 2^31; partials are widened to
// int64 between them. Exact by construction.
//
// Every kernel tiles 64 tokens x 64 outputs x 32 terms on 256 threads. The
// activations are packed into a pooled int16 buffer. With `HL_GPU_WITNESS_VIEW`
// unset (the default) the weights reach the device as a read-only no-copy view of
// the pages that hold them, and the kernel writes the int64 result plane in place
// through a view of that `Vec`'s own pages when its allocation is page-aligned;
// otherwise (or with `HL_GPU_WITNESS_VIEW=0`) the weights are copied into a pooled
// buffer and the outputs written compactly there, then scattered at the caller's
// row stride. The products run on their own command queue, so a sealing pass never
// waits behind a fork prover's command buffers in the shared queue.
// ============================================================================

const WPROD_SRC: &str = r##"
#include <metal_stdlib>
#include <metal_simdgroup_matrix>
using namespace metal;

// [A4] the witness weight products, exactly (see metal.rs for the bounds)
struct WProdArgs {
    uint t;       // output rows (true tokens)
    uint k;       // terms per output (the inner width)
    uint n;       // output columns (the outer width)
    uint kp;      // row stride of the packed activations, a multiple of WP_BK
    uint in_out;  // 1: w[i * n + j]; 0: w[j * k + i]
    uint os;      // row stride of the output
    ulong w_off;  // byte offset of w in its buffer
};

#define WP_BM 64
#define WP_BN 64
#define WP_BK 32
// (b): 16 tiles of 32 = 512 terms per exact float slab
#define WP_SLAB_TILES 16
// (a): 8 tiles of 32 = 256 terms per int32 partial
#define WP_INT_TILES 8

// one tile of 32 terms x 64 outputs of the weights into threadgroup memory as
// [term][output], converted exactly (int8 -> T), zero outside the matrix
template <typename T>
inline void wp_weights(threadgroup T *b, device const char *w, constant WProdArgs &a, uint k0, uint n0, uint tid) {
    if (a.in_out != 0) {
        const uint r = tid >> 3, c = (tid & 7) * 8, i = k0 + r;
        for (uint e = 0; e < 8; e++) {
            const uint j = n0 + c + e;
            b[r * WP_BN + c + e] = (i < a.k && j < a.n) ? T(w[(ulong)i * a.n + j]) : T(0);
        }
    } else {
        const uint c = tid >> 2, r = (tid & 3) * 8, j = n0 + c;
        for (uint e = 0; e < 8; e++) {
            const uint i = k0 + r + e;
            b[(r + e) * WP_BN + c] = (i < a.k && j < a.n) ? T(w[(ulong)j * a.k + i]) : T(0);
        }
    }
}

// (b) byte-split activations on simdgroup_float8x8. 8 simdgroups tile the 64 x 64
// output tile, each FM x FN fragments of 8 x 8 (FM * FN = 8), with a low-byte and
// a high-byte accumulator per fragment, flushed to int32 every slab.
template <uint FM, uint FN>
kernel void k_wprod_sg(device const short *x [[buffer(0)]],
                       device const char *wbuf [[buffer(1)]],
                       device long *out [[buffer(2)]],
                       constant WProdArgs &a [[buffer(3)]],
                       uint2 tg [[threadgroup_position_in_grid]],
                       uint tid [[thread_index_in_threadgroup]],
                       uint sg [[simdgroup_index_in_threadgroup]],
                       uint lane [[thread_index_in_simdgroup]]) {
    threadgroup float xlo[WP_BM * WP_BK];
    threadgroup float xhi[WP_BM * WP_BK];
    threadgroup float wt[WP_BK * WP_BN];
    threadgroup float scr[8 * 64];
    device const char *w = wbuf + a.w_off;
    const uint m0 = tg.y * WP_BM, n0 = tg.x * WP_BN;
    // simdgroups along the outputs, and this one's place: rows r0.., columns c0..
    const uint sgn = WP_BN / (8 * FN);
    const uint r0 = (sg / sgn) * 8 * FM, c0 = (sg % sgn) * 8 * FN;
    simdgroup_float8x8 clo[FM][FN], chi[FM][FN];
    int2 ilo[FM][FN], ihi[FM][FN];
    for (uint i = 0; i < FM; i++) {
        for (uint j = 0; j < FN; j++) {
            clo[i][j] = make_filled_simdgroup_matrix<float, 8, 8>(0.0f);
            chi[i][j] = make_filled_simdgroup_matrix<float, 8, 8>(0.0f);
            ilo[i][j] = int2(0);
            ihi[i][j] = int2(0);
        }
    }
    threadgroup float *sc = scr + sg * 64;
    const uint nkt = (a.k + WP_BK - 1) / WP_BK;
    for (uint kt = 0; kt < nkt; kt++) {
        const uint k0 = kt * WP_BK;
        {
            // 64 rows x 32 terms of the packed (zero-padded) activations, 8 per thread
            const uint r = tid >> 2, c = (tid & 3) * 8;
            device const short *src = x + (ulong)(m0 + r) * a.kp + k0 + c;
            for (uint e = 0; e < 8; e++) {
                const int v = int(src[e]);
                const int lo = v & 255;
                xlo[r * WP_BK + c + e] = float(lo);
                xhi[r * WP_BK + c + e] = float((v - lo) / 256);
            }
        }
        wp_weights(wt, w, a, k0, n0, tid);
        threadgroup_barrier(mem_flags::mem_threadgroup);
        for (uint kk = 0; kk < WP_BK; kk += 8) {
            simdgroup_float8x8 b[FN];
            for (uint j = 0; j < FN; j++) {
                simdgroup_load(b[j], wt + kk * WP_BN + c0 + j * 8, WP_BN);
            }
            for (uint i = 0; i < FM; i++) {
                simdgroup_float8x8 al, ah;
                simdgroup_load(al, xlo + (r0 + i * 8) * WP_BK + kk, WP_BK);
                simdgroup_load(ah, xhi + (r0 + i * 8) * WP_BK + kk, WP_BK);
                for (uint j = 0; j < FN; j++) {
                    simdgroup_multiply_accumulate(clo[i][j], al, b[j], clo[i][j]);
                    simdgroup_multiply_accumulate(chi[i][j], ah, b[j], chi[i][j]);
                }
            }
        }
        threadgroup_barrier(mem_flags::mem_threadgroup);
        if ((kt + 1) % WP_SLAB_TILES == 0 || kt + 1 == nkt) {
            // the slab is complete: its sums are exact integers below 2^24; move
            // them into the int32 totals through this simdgroup's own scratch
            // (lane l reads positions 2l and 2l + 1 of the row-major 8 x 8)
            for (uint i = 0; i < FM; i++) {
                for (uint j = 0; j < FN; j++) {
                    simdgroup_store(clo[i][j], sc, 8);
                    simdgroup_barrier(mem_flags::mem_threadgroup);
                    ilo[i][j] += int2(int(sc[2 * lane]), int(sc[2 * lane + 1]));
                    simdgroup_barrier(mem_flags::mem_threadgroup);
                    simdgroup_store(chi[i][j], sc, 8);
                    simdgroup_barrier(mem_flags::mem_threadgroup);
                    ihi[i][j] += int2(int(sc[2 * lane]), int(sc[2 * lane + 1]));
                    simdgroup_barrier(mem_flags::mem_threadgroup);
                    clo[i][j] = make_filled_simdgroup_matrix<float, 8, 8>(0.0f);
                    chi[i][j] = make_filled_simdgroup_matrix<float, 8, 8>(0.0f);
                }
            }
        }
    }
    for (uint i = 0; i < FM; i++) {
        for (uint j = 0; j < FN; j++) {
            const uint row = m0 + r0 + i * 8 + (lane >> 2);
            const uint col = n0 + c0 + j * 8 + 2 * (lane & 3);
            if (row < a.t) {
                device long *o = out + (ulong)row * a.os;
                if (col < a.n) {
                    o[col] = long(ihi[i][j].x) * 256 + long(ilo[i][j].x);
                }
                if (col + 1 < a.n) {
                    o[col + 1] = long(ihi[i][j].y) * 256 + long(ilo[i][j].y);
                }
            }
        }
    }
}

#define WP_SG_INSTANCE(NAME, FM, FN) \
template [[host_name(NAME)]] [[kernel]] void k_wprod_sg<FM, FN>( \
    device const short *x [[buffer(0)]], device const char *wbuf [[buffer(1)]], device long *out [[buffer(2)]], \
    constant WProdArgs &a [[buffer(3)]], uint2 tg [[threadgroup_position_in_grid]], uint tid [[thread_index_in_threadgroup]], \
    uint sg [[simdgroup_index_in_threadgroup]], uint lane [[thread_index_in_simdgroup]]);
// 32 tokens x 16 outputs per simdgroup, and 16 tokens x 32 outputs
WP_SG_INSTANCE("k_wprod_sg_4x2", 4, 2)
WP_SG_INSTANCE("k_wprod_sg_2x4", 2, 4)

// (a) int32 multiply-adds: 16 x 16 threads, 4 tokens x 4 outputs each
kernel void k_wprod_int(device const short *x [[buffer(0)]],
                        device const char *wbuf [[buffer(1)]],
                        device long *out [[buffer(2)]],
                        constant WProdArgs &a [[buffer(3)]],
                        uint2 tg [[threadgroup_position_in_grid]],
                        uint tid [[thread_index_in_threadgroup]]) {
    threadgroup int4 xt4[WP_BK * WP_BM / 4];
    threadgroup int4 wt4[WP_BK * WP_BN / 4];
    threadgroup int *xt = (threadgroup int *)xt4;
    threadgroup int *wt = (threadgroup int *)wt4;
    device const char *w = wbuf + a.w_off;
    const uint m0 = tg.y * WP_BM, n0 = tg.x * WP_BN;
    const uint tr = tid >> 4, tc = tid & 15;
    int4 acc[4];
    long tot[4][4];
    for (uint i = 0; i < 4; i++) {
        acc[i] = int4(0);
        for (uint j = 0; j < 4; j++) {
            tot[i][j] = 0;
        }
    }
    const uint nkt = (a.k + WP_BK - 1) / WP_BK;
    for (uint kt = 0; kt < nkt; kt++) {
        const uint k0 = kt * WP_BK;
        {
            // [term][token]
            const uint r = tid >> 2, c = (tid & 3) * 8;
            device const short *src = x + (ulong)(m0 + r) * a.kp + k0 + c;
            for (uint e = 0; e < 8; e++) {
                xt[(c + e) * WP_BM + r] = int(src[e]);
            }
        }
        wp_weights(wt, w, a, k0, n0, tid);
        threadgroup_barrier(mem_flags::mem_threadgroup);
        for (uint kk = 0; kk < WP_BK; kk++) {
            const int4 av = xt4[kk * (WP_BM / 4) + tr];
            const int4 bv = wt4[kk * (WP_BN / 4) + tc];
            acc[0] += av.x * bv;
            acc[1] += av.y * bv;
            acc[2] += av.z * bv;
            acc[3] += av.w * bv;
        }
        threadgroup_barrier(mem_flags::mem_threadgroup);
        if ((kt + 1) % WP_INT_TILES == 0 || kt + 1 == nkt) {
            for (uint i = 0; i < 4; i++) {
                tot[i][0] += long(acc[i].x);
                tot[i][1] += long(acc[i].y);
                tot[i][2] += long(acc[i].z);
                tot[i][3] += long(acc[i].w);
                acc[i] = int4(0);
            }
        }
    }
    for (uint i = 0; i < 4; i++) {
        const uint row = m0 + tr * 4 + i;
        if (row < a.t) {
            for (uint j = 0; j < 4; j++) {
                const uint col = n0 + tc * 4 + j;
                if (col < a.n) {
                    out[(ulong)row * a.os + col] = tot[i][j];
                }
            }
        }
    }
}
"##;

/// `#[repr(C)]` mirror of the MSL `WProdArgs`
#[repr(C)]
struct WProdArgs {
    t: u32,
    k: u32,
    n: u32,
    kp: u32,
    in_out: u32,
    os: u32,
    w_off: u64,
}

/// the tile both kernels use (tokens, outputs, terms) and its thread count
const WP_BM: usize = 64;
const WP_BN: usize = 64;
const WP_BK: usize = 32;
const WP_THREADS: u64 = 256;
/// the most terms per output the float route's int32 totals hold: K * 32,640 < 2^31
const WP_MAX_K: usize = 1 << 16;

/// [A4] which exact route computes the witness products (see the section comment)
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WProdRoute {
    /// (b) byte-split activations on the float matrix units, exact slabs of 512
    /// terms; each simdgroup 32 tokens x 16 outputs
    Simd4x2,
    /// (b), each simdgroup 16 tokens x 32 outputs
    Simd2x4,
    /// (a) int32 multiply-adds, partials of 256 terms widened to int64
    Int,
}

/// every route, for the self-check and the tests
pub const WP_ROUTES: [WProdRoute; 3] = [WProdRoute::Simd4x2, WProdRoute::Simd2x4, WProdRoute::Int];
/// the route a product takes unless `HL_GPU_WITNESS_ROUTE` names another
/// (the fastest measured, `results/zk60_effplan_20261105/a4/README.md`)
const WP_DEFAULT_ROUTE: WProdRoute = WProdRoute::Simd2x4;

#[cfg(test)]
thread_local! {
    /// tests: this thread's (route, weight view) instead of the environment's
    static WP_TEST_OPTS: std::cell::Cell<Option<(WProdRoute, bool)>> = const { std::cell::Cell::new(None) };
}

/// tests: run `f` with this thread's device products on `route`, the weights as a
/// page view (`view`) or a copy
#[cfg(test)]
pub fn with_witness_options<R>(route: WProdRoute, view: bool, f: impl FnOnce() -> R) -> R {
    let before = WP_TEST_OPTS.with(|o| o.replace(Some((route, view))));
    let r = f();
    WP_TEST_OPTS.with(|o| o.set(before));
    r
}

/// the route and the transfers: `HL_GPU_WITNESS_ROUTE` = `int` (a), `simd2x4` or
/// `simd4x2` (b), unset [`WP_DEFAULT_ROUTE`]; `HL_GPU_WITNESS_VIEW=0` copies the
/// weights in and the outputs out, anything else maps their pages
fn witness_options() -> (WProdRoute, bool) {
    #[cfg(test)]
    if let Some(o) = WP_TEST_OPTS.with(|o| o.get()) {
        return o;
    }
    let route = match std::env::var("HL_GPU_WITNESS_ROUTE").as_deref() {
        Ok("int") => WProdRoute::Int,
        Ok("simd2x4") => WProdRoute::Simd2x4,
        Ok("simd4x2") => WProdRoute::Simd4x2,
        _ => WP_DEFAULT_ROUTE,
    };
    let view = std::env::var("HL_GPU_WITNESS_VIEW").map(|v| v != "0").unwrap_or(true);
    (route, view)
}

/// the compiled witness-product kernels and their own command queue
struct WCtx {
    sg42: ComputePipelineState,
    sg24: ComputePipelineState,
    int: ComputePipelineState,
    queue: CommandQueue,
}

impl WCtx {
    fn pipe(&self, route: WProdRoute) -> &ComputePipelineState {
        match route {
            WProdRoute::Simd4x2 => &self.sg42,
            WProdRoute::Simd2x4 => &self.sg24,
            WProdRoute::Int => &self.int,
        }
    }
}

static WCTX: OnceLock<Result<WCtx, String>> = OnceLock::new();

/// the device context and the witness kernels, compiled (fast math off) and
/// self-checked once per process; a failure is kept and every call declines
fn wctx() -> Result<(&'static Ctx, &'static WCtx), String> {
    let c = ctx()?;
    let w = WCTX
        .get_or_init(|| {
            let w = objc::rc::autoreleasepool(|| -> Result<WCtx, String> {
                let opts = CompileOptions::new();
                opts.set_fast_math_enabled(false);
                let lib = c.device.new_library_with_source(WPROD_SRC, &opts).map_err(|e| format!("metal witness-product compile: {e}"))?;
                let pipe = |name: &str| -> Result<ComputePipelineState, String> {
                    let f = lib.get_function(name, None).map_err(|e| format!("metal function {name}: {e}"))?;
                    let p = c.device.new_compute_pipeline_state_with_function(&f).map_err(|e| format!("metal pipeline {name}: {e}"))?;
                    if p.max_total_threads_per_threadgroup() < WP_THREADS || p.thread_execution_width() != 32 {
                        return Err(format!("metal pipeline {name}: {} threads per threadgroup, SIMD width {} (needs {WP_THREADS} and 32)", p.max_total_threads_per_threadgroup(), p.thread_execution_width()));
                    }
                    Ok(p)
                };
                use metal::foreign_types::ForeignType;
                let queue = c.device.new_command_queue();
                if queue.as_ptr().is_null() {
                    return Err("metal witness-product: failed to create command queue".into());
                }
                Ok(WCtx { sg42: pipe("k_wprod_sg_4x2")?, sg24: pipe("k_wprod_sg_2x4")?, int: pipe("k_wprod_int")?, queue })
            })?;
            wprod_self_check(c, &w)?;
            Ok(w)
        })
        .as_ref()
        .map_err(|e| e.clone())?;
    Ok((c, w))
}

/// **The exactness self-check.** Every route and both weight layouts, at 65 tokens
/// x 1,100 terms x 70 outputs (three slabs, the last partial; partial tiles in every
/// dimension), on two public patterns: every product at the float route's slab
/// bound (x = 32,767, whose low byte is 255 and high byte 127, times w = -128), and
/// mixed extremes. Each must equal the host's i64 sums.
fn wprod_self_check(c: &Ctx, w: &WCtx) -> Result<(), String> {
    let (t, k, n) = (65usize, 1100usize, 70usize);
    const XS: [i64; 8] = [-32768, 32767, -1, 255, 0, -256, 12345, -129];
    const WS: [i8; 6] = [-128, 127, -127, 1, 0, -1];
    for pattern in 0..2 {
        let x: Vec<i64> = (0..t * k).map(|i| if pattern == 0 { 32767 } else { XS[(i * 5 + i / 7) % 8] }).collect();
        let wt: Vec<i8> = (0..k * n).map(|i| if pattern == 0 { -128 } else { WS[(i * 7 + i / 11) % 6] }).collect();
        for in_out in [false, true] {
            let want: Vec<i64> = (0..t * n)
                .map(|o| {
                    let (r, j) = (o / n, o % n);
                    (0..k).map(|i| x[r * k + i] * i64::from(if in_out { wt[i * n + j] } else { wt[j * k + i] })).sum()
                })
                .collect();
            for route in WP_ROUTES {
                for view in [false, true] {
                    let got = objc::rc::autoreleasepool(|| wprod_run(c, w, route, view, t, &x, k, &wt, k, n, n, t * n, in_out))?;
                    if got.as_deref() != Some(&want[..]) {
                        return Err(format!("the {route:?} route's exactness self-check failed (pattern {pattern}, in_out {in_out}, view {view}): the device path is off"));
                    }
                }
            }
        }
    }
    Ok(())
}

static WP_CALLS: AtomicU64 = AtomicU64::new(0);
/// of which wrote their result plane in place
static WP_IN_PLACE: AtomicU64 = AtomicU64::new(0);
/// summed nanoseconds per phase, see [`WP_PHASES`]
static WP_NS: [AtomicU64; 7] = [const { AtomicU64::new(0) }; 7];
/// the phases of one device product, in order
#[cfg(test)]
pub const WP_PHASES: [&str; 7] = ["activation buffer", "pack", "weights", "output plane + encode", "command buffer", "of which on the GPU", "scatter"];

/// tests: (device products made, how many wrote their result in place, and their
/// summed seconds per phase of [`WP_PHASES`])
#[cfg(test)]
pub fn witness_product_stats() -> (u64, u64, [f64; 7]) {
    (WP_CALLS.load(Ordering::Relaxed), WP_IN_PLACE.load(Ordering::Relaxed), std::array::from_fn(|i| WP_NS[i].load(Ordering::Relaxed) as f64 * 1e-9))
}

/// **[A4] One witness weight product on the device**: `out[t * os + j] =
/// sum_i x[t * xs + i] * w(i, j)` for `t < t_rows`, `j < outer` (`w[j * inner + i]`,
/// or `w[i * outer + j]` when `in_out`), every other word of the `out_len` plane
/// zero: exactly `witness::matmul_reference`. `Ok(None)` when the CPU must take it
/// (an activation outside i16, or a shape outside the kernels' bounds; the CPU
/// path then runs exactly as before); `Err` on a device failure (the caller
/// declines).
#[allow(clippy::too_many_arguments)]
pub fn witness_product(t_rows: usize, x: &[i64], xs: usize, w: &[i8], inner: usize, outer: usize, os: usize, out_len: usize, in_out: bool) -> Result<Option<Vec<i64>>, String> {
    let (route, view) = witness_options();
    witness_product_with(route, view, t_rows, x, xs, w, inner, outer, os, out_len, in_out)
}

/// [`witness_product`] on a given route and weight transfer
#[allow(clippy::too_many_arguments)]
pub fn witness_product_with(route: WProdRoute, view: bool, t_rows: usize, x: &[i64], xs: usize, w: &[i8], inner: usize, outer: usize, os: usize, out_len: usize, in_out: bool) -> Result<Option<Vec<i64>>, String> {
    let rows_end = |stride: usize, width: usize| t_rows.checked_sub(1).and_then(|r| r.checked_mul(stride)).and_then(|v| v.checked_add(width));
    let fits = t_rows >= 1
        && inner >= 1
        && outer >= 1
        && inner <= WP_MAX_K
        && t_rows < 1 << 30
        && outer < 1 << 30
        && xs >= inner
        && os >= outer
        && os <= u32::MAX as usize
        && rows_end(xs, inner).is_some_and(|e| e <= x.len())
        && rows_end(os, outer).is_some_and(|e| e <= out_len)
        && inner.checked_mul(outer).is_some_and(|e| e <= w.len());
    if !fits {
        return Ok(None);
    }
    let (c, wc) = wctx()?;
    objc::rc::autoreleasepool(|| wprod_run(c, wc, route, view, t_rows, x, xs, w, inner, outer, os, out_len, in_out))
}

/// the weights as the kernels read them: a no-copy view of their pages, or a copy
enum WeightBuf {
    View(Buffer),
    Copy(PBuf),
}

impl WeightBuf {
    fn buffer(&self) -> &metal::BufferRef {
        match self {
            WeightBuf::View(b) => b,
            WeightBuf::Copy(b) => b,
        }
    }
}

extern "C" {
    fn getpagesize() -> std::os::raw::c_int;
}

/// the VM page size (a power of two), or `None`
fn page_size() -> Option<usize> {
    // SAFETY: getpagesize has no preconditions
    usize::try_from(unsafe { getpagesize() }).ok().filter(|p| p.is_power_of_two())
}

/// **A no-copy device buffer over the whole pages `[base, base + len)`.** The caller
/// guarantees `base` is page-aligned, `len` a positive multiple of the page size,
/// every page mapped, and that the memory outlives the buffer (it drops the buffer
/// once its command buffer completes, while it still owns or borrows the memory);
/// a nil deallocator leaves the memory to its owner. `None` if Metal refuses.
unsafe fn pages_view(c: &Ctx, base: usize, len: usize) -> Option<Buffer> {
    use metal::foreign_types::ForeignType;
    use objc::Message;
    if len == 0 || len as u64 > c.device.max_buffer_length() {
        return None;
    }
    let device: &metal::DeviceRef = &c.device;
    let sel = objc::runtime::Sel::register("newBufferWithBytesNoCopy:length:options:deallocator:");
    let args = (base as *mut c_void, len as u64, MTLResourceOptions::StorageModeShared, std::ptr::null_mut::<c_void>());
    let raw: *mut objc::runtime::Object = device.send_message(sel, args).ok()?;
    if raw.is_null() {
        return None;
    }
    // SAFETY: a non-nil MTLBuffer from a `new` method (+1), now owned by the Buffer
    Some(Buffer::from_ptr(raw as *mut metal::MTLBuffer))
}

/// **A read-only device view of the whole pages holding `w`**, and `w`'s offset in
/// it. Those pages are mapped and readable (each holds at least one byte of `w`);
/// the kernels only read, and only inside `w` (`w_off`, `k * n` bytes).
fn page_view(c: &Ctx, w: &[i8]) -> Option<(Buffer, u64)> {
    let page = page_size()?;
    let p = w.as_ptr() as usize;
    let base = p & !(page - 1);
    let end = p.checked_add(w.len())?.checked_add(page - 1)? & !(page - 1);
    // SAFETY: whole mapped pages (above); the caller drops the view while `w` is borrowed
    let b = unsafe { pages_view(c, base, end - base) }?;
    Some((b, (p - base) as u64))
}

/// the weights for one product: a page view (when `view` and Metal accepts it) or a pooled copy
fn weight_buffer(c: &Ctx, w: &[i8], view: bool) -> Result<(WeightBuf, u64), String> {
    if view {
        if let Some((b, off)) = page_view(c, w) {
            return Ok((WeightBuf::View(b), off));
        }
    }
    let b = shared_buffer(c, w.len() as u64)?;
    // SAFETY: w.len() bytes of shared memory owned here, not in use by the GPU
    let d = unsafe { std::slice::from_raw_parts_mut(b.contents() as *mut i8, w.len()) };
    const CHUNK: usize = 1 << 20;
    if w.len() <= CHUNK {
        d.copy_from_slice(w);
    } else {
        d.par_chunks_mut(CHUNK).zip(w.par_chunks(CHUNK)).for_each(|(d, s)| d.copy_from_slice(s));
    }
    Ok((WeightBuf::Copy(b), 0))
}

/// **The result plane, written in place when it can be**: a zeroed `Vec` of
/// `out_len` words whose allocation starts on a page and spans whole pages of its
/// own (its capacity is rounded up to a page), with a writable device view of
/// exactly those pages. The kernels write only `row * os + col` for `row < t`,
/// `col < n`, inside the first `out_len` words. `None` for the view when the
/// allocator gave an unaligned block or Metal refuses: the caller then writes a
/// pooled buffer and scatters it.
fn result_plane(c: &Ctx, out_len: usize, view: bool) -> (Vec<i64>, Option<Buffer>) {
    let page = match page_size() {
        Some(p) if view && p % 8 == 0 => p,
        _ => return (vec![0i64; out_len], None),
    };
    let cap = (out_len * 8).div_ceil(page) * page / 8;
    let mut v = vec![0i64; cap];
    let base = v.as_mut_ptr() as usize;
    // SAFETY: [base, base + cap * 8) is whole pages of `v`'s own allocation (aligned
    // start, a page multiple long), all of it `v`'s zeroed words; `v` outlives the
    // view (the caller drops the view after the command buffer completes)
    let b = if base % page == 0 { unsafe { pages_view(c, base, cap * 8) } } else { None };
    v.truncate(out_len);
    (v, b)
}

/// pack, present, run, write back (shapes already checked)
#[allow(clippy::too_many_arguments)]
fn wprod_run(c: &Ctx, wc: &WCtx, route: WProdRoute, view: bool, t: usize, x: &[i64], xs: usize, w: &[i8], k: usize, n: usize, os: usize, out_len: usize, in_out: bool) -> Result<Option<Vec<i64>>, String> {
    let now = std::time::Instant::now;
    let mut at = [now(); 7];
    let (tp, kp) = (t.div_ceil(WP_BM) * WP_BM, k.div_ceil(WP_BK) * WP_BK);
    let xb = shared_buffer(c, (tp * kp * 2) as u64)?;
    at[1] = now();
    // SAFETY: tp * kp i16 of shared memory owned here, not in use by the GPU
    let xd = unsafe { std::slice::from_raw_parts_mut(xb.contents() as *mut i16, tp * kp) };
    // every word is written (the pad as zeros): a pooled buffer's old contents are
    // never read. Eight rows per task.
    const ROWS: usize = 8;
    let fits = xd
        .par_chunks_mut(kp * ROWS)
        .enumerate()
        .map(|(b, rows)| {
            let mut ok = true;
            for (dr, row) in rows.chunks_mut(kp).enumerate() {
                let r = b * ROWS + dr;
                if r >= t {
                    row.fill(0);
                    continue;
                }
                for (d, &v) in row[..k].iter_mut().zip(&x[r * xs..r * xs + k]) {
                    *d = v as i16;
                    ok &= i64::from(*d) == v;
                }
                row[k..].fill(0);
            }
            ok
        })
        .reduce(|| true, |a, b| a && b);
    if !fits {
        return Ok(None);
    }
    at[2] = now();
    let (wb, w_off) = weight_buffer(c, &w[..k * n], view)?;
    at[3] = now();
    // the output: in place at the caller's stride, or compact in a pooled buffer
    let (mut out, in_place) = result_plane(c, out_len, view);
    let pooled = match in_place {
        Some(_) => None,
        None => Some(shared_buffer(c, (t * n * 8) as u64)?),
    };
    let ob: &metal::BufferRef = match (&in_place, &pooled) {
        (Some(b), _) => b,
        (None, Some(b)) => b,
        (None, None) => unreachable!("one output buffer"),
    };
    let ostride = if in_place.is_some() { os } else { n };
    let wrote_in_place = in_place.is_some();
    let args = WProdArgs { t: t as u32, k: k as u32, n: n as u32, kp: kp as u32, in_out: in_out as u32, os: ostride as u32, w_off };
    // one command buffer on the witness queue (`run`'s shape, with the GPU's own clock)
    let tl = tl_on();
    let begin = if tl { host_time_s() } else { 0.0 };
    let cb = wc.queue.new_command_buffer();
    let enc = cb.new_compute_command_encoder();
    enc.set_compute_pipeline_state(wc.pipe(route));
    enc.set_buffer(0, Some(&xb), 0);
    enc.set_buffer(1, Some(wb.buffer()), 0);
    enc.set_buffer(2, Some(ob), 0);
    set_args(enc, 3, &args);
    enc.dispatch_thread_groups(MTLSize::new(n.div_ceil(WP_BN) as u64, (tp / WP_BM) as u64, 1), MTLSize::new(WP_THREADS, 1, 1));
    enc.end_encoding();
    at[4] = now();
    let committed = if tl { host_time_s() } else { 0.0 };
    cb.commit();
    wait_done(cb);
    if !matches!(cb.status(), MTLCommandBufferStatus::Completed) {
        return Err(format!("metal witness product: command buffer ended {:?}", cb.status()));
    }
    if tl {
        trace_detail(|| format!("t={t} k={k} n={n} in_out={}", in_out as u8));
        tl_record(cb, "wprod", 99, begin, committed);
    }
    // GPUStartTime / GPUEndTime of the completed command buffer (a failed message counts as zero)
    let gpu_s = {
        let (t0, t1) = gpu_times(cb);
        (t1 - t0).max(0.0)
    };
    drop(wb);
    drop(in_place);
    at[5] = now();
    if let Some(pb) = &pooled {
        // SAFETY: t * n words, every one written by the completed command buffer (the
        // grid covers every row below tp >= t and every column below a multiple of 64 >= n)
        let dev = unsafe { std::slice::from_raw_parts(pb.contents() as *const i64, t * n) };
        out.par_chunks_mut(os).zip(dev.par_chunks(n)).for_each(|(o, d)| o[..n].copy_from_slice(d));
    }
    at[6] = now();
    WP_CALLS.fetch_add(1, Ordering::Relaxed);
    if wrote_in_place {
        WP_IN_PLACE.fetch_add(1, Ordering::Relaxed);
    }
    let ns = |a: std::time::Instant, b: std::time::Instant| (b - a).as_nanos() as u64;
    for i in 0..5 {
        WP_NS[i].fetch_add(ns(at[i], at[i + 1]), Ordering::Relaxed);
    }
    WP_NS[5].fetch_add((gpu_s * 1e9) as u64, Ordering::Relaxed);
    WP_NS[6].fetch_add(ns(at[5], at[6]), Ordering::Relaxed);
    Ok(Some(out))
}

#[cfg(test)]
mod sc_chain_fast_tests {
    use super::*;

    fn next_u64(s: &mut u64) -> u64 {
        *s ^= *s << 13;
        *s ^= *s >> 7;
        *s ^= *s << 17;
        *s
    }

    fn next_fp(s: &mut u64) -> Fp {
        Fp::new(next_u64(s))
    }

    /// [K9] Differential test: `k_sc_fs_step_v3` vs verbatim `k_sc_fs_step` across EVERY
    /// supported `d1 in 2..=FS_MAX_POINTS (8)`, `de in {d1-1, d1-2}`, `eval_one in {0, 1}`,
    /// `recover_one in {0, 1}`, `keyed in {0, 1}`, and `count in {4096, 128, 32, 1}` over
    /// 5 chained rounds (verifying every `out` and `fs` word bit-for-bit).
    #[test]
    fn sc_chain_fast_fs_step_v3_matches_verbatim_all_degrees() {
        let Ok(c) = ctx() else { return };
        let fp = sc_chain_fast_pipes(c).expect("sc_chain_fast_pipes compile");
        let base_pipe = &c.pipes["k_sc_fs_step"];
        let mut seed = 0x2026_1123_5C33_0001u64;
        let mut cases_checked = 0usize;

        for d1 in 2..=FS_MAX_POINTS {
            let deg = d1 - 1;
            let mut des: Vec<usize> = vec![deg];
            if deg >= 2 {
                des.push(deg - 1);
            }
            if deg >= 3 {
                des.push(1);
            }
            for &de in &des {
                let mut xw: Vec<Fp> = extrapolation_weights(de, deg).into_iter().flatten().collect();
                if xw.is_empty() {
                    xw.push(Fp::ZERO);
                }
                let nd = 5usize;
                let rec = 2 * (2 * d1 + 1);
                let mut mk: Vec<Fp> = vec![Fp::ZERO; 4 + d1 + nd * 2 * (2 + d1 + deg)];
                for i in 0..(4 + d1) {
                    mk[i] = next_fp(&mut seed);
                }
                for j in 0..nd {
                    let off = 4 + d1 + j * 2 * (2 + d1 + deg);
                    mk[off] = Fp::new(1u64 << (20 - j)); // base-field scale
                    mk[off + 1] = Fp::ZERO;
                    for k in 2..(2 * (2 + d1 + deg)) {
                        mk[off + k] = next_fp(&mut seed);
                    }
                }
                for &(cnt, init_e1, rec_one, keyed) in &[
                    (4096usize, 0u32, 1u32, 1u32),
                    (128, 1, 1, 1),
                    (64, 0, 1, 0),
                    (32, 1, 0, 0),
                    (1, 0, 1, 1),
                ] {
                    let mut p_aos = vec![Fp::ZERO; cnt * d1 * 2];
                    let mut p_soa = vec![Fp::ZERO; cnt * d1 * 2];
                    for g in 0..cnt {
                        for d in 0..d1 {
                            let c0 = next_fp(&mut seed);
                            let c1 = next_fp(&mut seed);
                            p_aos[(g * d1 + d) * 2] = c0;
                            p_aos[(g * d1 + d) * 2 + 1] = c1;
                            p_soa[(d * cnt + g) * 2] = c0;
                            p_soa[(d * cnt + g) * 2 + 1] = c1;
                        }
                    }
                    let mut fs = vec![Fp::ZERO; 32];
                    for i in 0..16 {
                        fs[i] = Fp(next_u64(&mut seed) as u32 as u64);
                    }
                    fs[16] = Fp(17 + (next_u64(&mut seed) & 0xFFFF));
                    fs[17] = Fp(keyed as u64);
                    fs[18] = Fp(rec_one as u64);
                    fs[19] = next_fp(&mut seed);
                    fs[20] = next_fp(&mut seed);
                    fs[21] = next_fp(&mut seed);
                    fs[22] = next_fp(&mut seed);
                    fs[23] = Fp::ONE;
                    fs[24] = Fp::ZERO;

                    objc::rc::autoreleasepool(|| {
                        let baos = upload(c, &p_aos).unwrap();
                        let bsoa = upload(c, &p_soa).unwrap();
                        let bmk = upload(c, &mk).unwrap();
                        let bxw = upload(c, &xw).unwrap();
                        let fsa = upload(c, &fs).unwrap();
                        let fsb = upload(c, &fs).unwrap();
                        let outa = shared_buffer(c, (nd * rec * 8) as u64).unwrap();
                        let outb = shared_buffer(c, (nd * rec * 8) as u64).unwrap();

                        run_tagged(c, "test", |enc| {
                            for j in 0..nd {
                                let e1 = if j == 0 { init_e1 } else if rec_one != 0 { 0 } else { 1 };
                                let args = FsStepArgs { nthreads: cnt as u32, d1: d1 as u32, j: j as u32, eval_one: e1, tgw: 256, de: de as u32 };
                                enc.set_compute_pipeline_state(base_pipe);
                                enc.set_buffer(0, Some(&baos), 0);
                                enc.set_buffer(1, Some(&fsa), 0);
                                enc.set_buffer(2, Some(&bmk), 0);
                                enc.set_buffer(3, Some(&outa), 0);
                                set_args(enc, 4, &args);
                                enc.set_buffer(5, Some(&bxw), 0);
                                enc.dispatch_thread_groups(MTLSize::new(1, 1, 1), MTLSize::new(256, 1, 1));

                                enc.set_compute_pipeline_state(&fp.fs_step_v3);
                                enc.set_buffer(0, Some(&bsoa), 0);
                                enc.set_buffer(1, Some(&fsb), 0);
                                enc.set_buffer(2, Some(&bmk), 0);
                                enc.set_buffer(3, Some(&outb), 0);
                                set_args(enc, 4, &args);
                                enc.set_buffer(5, Some(&bxw), 0);
                                enc.dispatch_thread_groups(MTLSize::new(1, 1, 1), MTLSize::new(256, 1, 1));
                            }
                            Ok(())
                        })
                        .unwrap();

                        assert_eq!(as_u64s(&outa, nd * rec), as_u64s(&outb, nd * rec), "out mismatch d1={d1} de={de} cnt={cnt} e1={init_e1} rec={rec_one} keyed={keyed}");
                        assert_eq!(as_u64s(&fsa, 25), as_u64s(&fsb, 25), "fs mismatch d1={d1} de={de} cnt={cnt} e1={init_e1} rec={rec_one} keyed={keyed}");
                    });
                    cases_checked += 1;
                }
            }
        }
        assert!(cases_checked >= 50, "expected full d1=2..=8 matrix, got {cases_checked}");
    }

    /// [K9] Differential test: fused `k_fold_tables_dev3_xy` matches back-to-back
    /// `k_fold_tables_dev3(tabs)` + `k_fold_tables_dev3(xtabs)` word-for-word.
    #[test]
    fn sc_chain_fast_fold_xy_matches_separate_folds() {
        let Ok(c) = ctx() else { return };
        let fp = sc_chain_fast_pipes(c).expect("sc_chain_fast_pipes compile");
        let mut seed = 0x2026_1123_F01D_0002u64;
        for &(k, m, cap, half) in &[(19usize, 3usize, 1024usize, 512usize), (36, 3, 256, 64), (58, 18, 64, 1)] {
            let tabs: Vec<Fp> = (0..(k * cap * 2)).map(|_| next_fp(&mut seed)).collect();
            let xtabs: Vec<Fp> = (0..(m * cap * 2)).map(|_| next_fp(&mut seed)).collect();
            let rb = vec![Fp::ZERO, next_fp(&mut seed), next_fp(&mut seed)];
            objc::rc::autoreleasepool(|| {
                let t1 = upload(c, &tabs).unwrap();
                let x1 = upload(c, &xtabs).unwrap();
                let t2 = upload(c, &tabs).unwrap();
                let x2 = upload(c, &xtabs).unwrap();
                let rbuf = upload(c, &rb).unwrap();
                run_tagged(c, "test", |enc| {
                    enc.set_buffer(0, Some(&t1), 0);
                    set_args(enc, 1, &FoldDevArgs { half: half as u64, cap: cap as u64, k: k as u64, roff: 1 });
                    enc.set_buffer(2, Some(&rbuf), 0);
                    dispatch_2d(c, enc, "k_fold_tables_dev3", half as u64, k as u64);

                    enc.set_buffer(0, Some(&x1), 0);
                    set_args(enc, 1, &FoldDevArgs { half: half as u64, cap: cap as u64, k: m as u64, roff: 1 });
                    enc.set_buffer(2, Some(&rbuf), 0);
                    dispatch_2d(c, enc, "k_fold_tables_dev3", half as u64, m as u64);

                    enc.set_buffer(0, Some(&t2), 0);
                    enc.set_buffer(1, Some(&x2), 0);
                    set_args(enc, 2, &FoldDevXYArgs { half: half as u64, cap: cap as u64, k: k as u64, m: m as u64, roff: 1 });
                    enc.set_buffer(3, Some(&rbuf), 0);
                    dispatch_2d_pipe(enc, &fp.fold_dev3_xy, half as u64, (k + m) as u64);
                    Ok(())
                })
                .unwrap();
                assert_eq!(as_u64s(&t1, k * cap * 2), as_u64s(&t2, k * cap * 2), "tabs mismatch k={k} m={m} half={half}");
                assert_eq!(as_u64s(&x1, m * cap * 2), as_u64s(&x2, m * cap * 2), "xtabs mismatch k={k} m={m} half={half}");
            });
        }
    }
}

#[cfg(test)]
mod err_recovery_tests {
    use super::*;

    /// Minimal valid 2-table degree-2 sumcheck kernel: `poly(T) = T[0] * T[1]`
    /// with `base = [true, false]`, supporting both standard and `SC_SIMD_SOA` paths.
    const TEST_MUL_KERNEL_SRC: &str = r#"// test err_recovery: 2 tables (1 base), degree 2: T[0] * T[1]
struct RoundArgs { ulong nhalf; ulong cap; uint eval_one; uint nthreads; };
#ifndef SC_DE
#define SC_DE SC_D
#endif
kernel void k_sc_round0(device const ulong *tabs [[buffer(0)]],
                        device ulong *part [[buffer(1)]],
                        constant ulong *cf [[buffer(2)]],
                        constant RoundArgs &a [[buffer(3)]],
                        uint tid [[thread_position_in_grid]]) {
    (void)cf;
    uint np = a.eval_one != 0u ? SC_DE + 1u : SC_DE;
    uint grp = tid >> 5;
    uint di = grp % np;
    uint d = (a.eval_one != 0u || di == 0u) ? di : di + 1u;
#ifdef SC_SIMD_SOA
    uint sg = grp / np;
    uint lane = tid & 31u;
    uint gid = sg * 32u + lane;
    ulong dd = ulong(d);
    fp2 acc = f2(0UL, 0UL);
    if (gid < a.nthreads && (d != 1u || a.eval_one != 0u)) {
#else
    uint gid = (grp / np) * 32u + (tid & 31u);
    if (gid >= a.nthreads) { return; }
    ulong dd = ulong(d);
    fp2 acc = f2(0UL, 0UL);
    if (d != 1u || a.eval_one != 0u) {
#endif
        for (ulong i = ulong(gid); i < a.nhalf; i += ulong(a.nthreads)) {
            ulong v0 = ln_base(tabs, (0UL * a.cap + i) * 2UL, (0UL * a.cap + i + a.nhalf) * 2UL, d, dd);
            fp2 v1 = ln_ext(tabs, (1UL * a.cap + i) * 2UL, (1UL * a.cap + i + a.nhalf) * 2UL, d, dd);
            fp2 out = f2_mulb(v1, v0);
            acc = f2_add(acc, out);
        }
    }
#ifdef SC_SIMD_SOA
    for (ushort delta = 16; delta > 0; delta >>= 1) {
        uint lo0 = simd_shuffle_down(uint(acc.c0), delta);
        uint hi0 = simd_shuffle_down(uint(acc.c0 >> 32), delta);
        uint lo1 = simd_shuffle_down(uint(acc.c1), delta);
        uint hi1 = simd_shuffle_down(uint(acc.c1 >> 32), delta);
        acc.c0 = gl_add(acc.c0, ulong(lo0) | (ulong(hi0) << 32));
        acc.c1 = gl_add(acc.c1, ulong(lo1) | (ulong(hi1) << 32));
    }
    if (lane == 0u) {
        ulong n_sg = (ulong(a.nthreads) + 31UL) >> 5;
        ulong o = (ulong(d) * n_sg + ulong(sg)) * 2UL;
        part[o] = acc.c0;
        part[o + 1] = acc.c1;
    }
#else
    ulong o = (ulong(gid) * (SC_D + 1) + ulong(d)) * 2UL;
    part[o] = acc.c0;
    part[o + 1] = acc.c1;
#endif
}
kernel void k_sc_round(device const ulong *tabs [[buffer(0)]],
                       device ulong *part [[buffer(1)]],
                       constant ulong *cf [[buffer(2)]],
                       constant RoundArgs &a [[buffer(3)]],
                       uint tid [[thread_position_in_grid]]) {
    (void)cf;
    uint np = a.eval_one != 0u ? SC_DE + 1u : SC_DE;
    uint grp = tid >> 5;
    uint di = grp % np;
    uint d = (a.eval_one != 0u || di == 0u) ? di : di + 1u;
#ifdef SC_SIMD_SOA
    uint sg = grp / np;
    uint lane = tid & 31u;
    uint gid = sg * 32u + lane;
    ulong dd = ulong(d);
    fp2 acc = f2(0UL, 0UL);
    if (gid < a.nthreads && (d != 1u || a.eval_one != 0u)) {
#else
    uint gid = (grp / np) * 32u + (tid & 31u);
    if (gid >= a.nthreads) { return; }
    ulong dd = ulong(d);
    fp2 acc = f2(0UL, 0UL);
    if (d != 1u || a.eval_one != 0u) {
#endif
        for (ulong i = ulong(gid); i < a.nhalf; i += ulong(a.nthreads)) {
            fp2 v0 = ln_ext(tabs, (0UL * a.cap + i) * 2UL, (0UL * a.cap + i + a.nhalf) * 2UL, d, dd);
            fp2 v1 = ln_ext(tabs, (1UL * a.cap + i) * 2UL, (1UL * a.cap + i + a.nhalf) * 2UL, d, dd);
            fp2 out = f2_mul(v0, v1);
            acc = f2_add(acc, out);
        }
    }
#ifdef SC_SIMD_SOA
    for (ushort delta = 16; delta > 0; delta >>= 1) {
        uint lo0 = simd_shuffle_down(uint(acc.c0), delta);
        uint hi0 = simd_shuffle_down(uint(acc.c0 >> 32), delta);
        uint lo1 = simd_shuffle_down(uint(acc.c1), delta);
        uint hi1 = simd_shuffle_down(uint(acc.c1 >> 32), delta);
        acc.c0 = gl_add(acc.c0, ulong(lo0) | (ulong(hi0) << 32));
        acc.c1 = gl_add(acc.c1, ulong(lo1) | (ulong(hi1) << 32));
    }
    if (lane == 0u) {
        ulong n_sg = (ulong(a.nthreads) + 31UL) >> 5;
        ulong o = (ulong(d) * n_sg + ulong(sg)) * 2UL;
        part[o] = acc.c0;
        part[o + 1] = acc.c1;
    }
#else
    ulong o = (ulong(gid) * (SC_D + 1) + ulong(d)) * 2UL;
    part[o] = acc.c0;
    part[o + 1] = acc.c1;
#endif
}
"#;

    struct QueueModeGuard(Option<usize>);
    impl QueueModeGuard {
        fn set(mode: Option<usize>) -> Self {
            Self(QUEUES_TL.with(|c| c.replace(mode)))
        }
    }
    impl Drop for QueueModeGuard {
        fn drop(&mut self) {
            QUEUES_TL.with(|c| c.set(self.0));
        }
    }

    fn test_poly(v: &[Fp2]) -> Fp2 {
        v[0].mul(v[1])
    }

    static TEST_POLY_FN: fn(&[Fp2]) -> Fp2 = test_poly;

    /// Build two deterministic tables of length `1 << 4 = 16`:
    /// table 0 = `hi[x >> 2] * lo[x & 3]` (all base-field, `c1 == 0`) so it can
    /// also be built via deferred A12 `plan_eq`; table 1 = extension-field.
    fn make_test_tables_and_deferred() -> (Vec<Vec<Fp2>>, MetalTables) {
        let hi = vec![Fp2::from_u64(3), Fp2::from_u64(5), Fp2::from_u64(7), Fp2::from_u64(11)];
        let lo = vec![Fp2::from_u64(13), Fp2::from_u64(17), Fp2::from_u64(19), Fp2::from_u64(23)];
        let t0: Vec<Fp2> = (0..16).map(|x| hi[x >> 2].mul(lo[x & 3])).collect();
        let t1: Vec<Fp2> = (0..16)
            .map(|x| Fp2::new(Fp::new(100 + 7 * x as u64), Fp::new(200 + 13 * x as u64)))
            .collect();
        let mut mt = MetalTables::new(2, 16).expect("MetalTables::new");
        mt.plan_eq(0, hi, lo, 0, 4);
        let taken = mt
            .build_planned([&[]; 4], &[true, false], true, false, |host| {
                for (ti, dst) in host {
                    assert_eq!(ti, 1);
                    dst.copy_from_slice(&t1);
                }
            })
            .expect("build_planned deferred");
        assert!(taken && mt.deferred(), "expected deferred MetalTables prelude");
        (vec![t0, t1], mt)
    }

    fn set_prelude_flag(tb: &TabBuild) {
        // SAFETY: `tb.flag` is a 4-byte shared Metal buffer; GPU kernels only ever
        // atomically OR/store nonzero on `c1 != 0`, never clear it to 0.
        unsafe {
            *(tb.flag.contents() as *mut u32) = 1;
        }
    }

    #[test]
    fn own_queue_resets_on_cb_error_and_recovers() {
        let Ok(c) = ctx() else { return };
        let _q = QueueModeGuard::set(Some(Q_THREAD));

        // 1. Healthy `run_tagged` populates OWN_QUEUE.
        objc::rc::autoreleasepool(|| {
            run_tagged(c, "test-ok", |_| Ok(())).expect("healthy run_tagged");
        });
        assert!(own_queue_ptr().is_some(), "OWN_QUEUE must be populated in Q_THREAD mode");

        // 2. Injected CB error in `run_tagged` returns Err and resets OWN_QUEUE cleanly (no RefCell BorrowMutError).
        {
            let _err = CbErrGuard::arm(Some("test-err"), 0);
            let res = objc::rc::autoreleasepool(|| run_tagged(c, "test-err", |_| Ok(())));
            let msg = res.expect_err("injected run_tagged CB error must return Err");
            assert!(msg.contains("injected"), "unexpected error: {msg}");
        }
        assert!(own_queue_ptr().is_none(), "OWN_QUEUE must be cleared after run_tagged CB error");

        // 3. Subsequent healthy call recreates OWN_QUEUE and succeeds.
        objc::rc::autoreleasepool(|| {
            run_tagged(c, "test-recover", |_| Ok(())).expect("recovery run_tagged");
        });
        assert!(own_queue_ptr().is_some(), "OWN_QUEUE must be recreated after recovery");

        // 4. Injected CB error in `run_tagged_pre` (via deferred MetalTables::flush) resets OWN_QUEUE and recovers.
        let (want, mut mt_bad) = make_test_tables_and_deferred();
        {
            let _err = CbErrGuard::arm(Some("tables"), 0);
            let msg = mt_bad.flush().expect_err("injected flush CB error must return Err");
            assert!(msg.contains("injected"), "unexpected flush error: {msg}");
        }
        assert!(own_queue_ptr().is_none(), "OWN_QUEUE must be cleared after run_tagged_pre CB error");

        let (_, mut mt_ok) = make_test_tables_and_deferred();
        mt_ok.flush().expect("recovery flush must succeed");
        assert!(own_queue_ptr().is_some(), "OWN_QUEUE must be recreated after flush recovery");
        assert_eq!(mt_ok.to_vecs(), want, "recovered deferred tables must match host reference");
    }

    #[test]
    fn metal_rounds_owned_and_cached_deferred_flush_err_returns_none_tables() {
        if ctx().is_err() {
            return;
        }
        let _q = QueueModeGuard::set(Some(Q_THREAD));

        // 1. `metal_rounds_owned`: decline with injected CB error during deferred flush -> Err((None, Some(_))), no panic.
        let (want, mt) = make_test_tables_and_deferred();
        {
            let _err = CbErrGuard::arm(Some("tables"), 0);
            let err = match metal_rounds_owned(TEST_MUL_KERNEL_SRC, mt, 0, &[], &[true, false]) {
                Ok(_) => panic!("degree 0 must decline"),
                Err(e) => e,
            };
            assert!(err.0.is_none(), "failed flush must drop unusable MetalTables");
            assert!(err.1.as_deref().is_some_and(|s| s.contains("A12") && s.contains("injected")), "unexpected err: {:?}", err.1);
        }
        assert!(own_queue_ptr().is_none(), "OWN_QUEUE must reset on flush CB error");

        // 2. `metal_rounds_owned`: decline with A12 `flagged()` during deferred flush -> Err((None, Some(_))), no panic.
        let (_, mut mt_flag) = make_test_tables_and_deferred();
        mt_flag.typed = Some(false); // triggers `fail(t, None)` (unsupported-typing decline path)
        set_prelude_flag(mt_flag.pending.as_ref().expect("deferred prelude"));
        let err_flag = match metal_rounds_owned(TEST_MUL_KERNEL_SRC, mt_flag, 2, &[], &[true, false]) {
            Ok(_) => panic!("typed=Some(false) must decline"),
            Err(e) => e,
        };
        assert!(err_flag.0.is_none(), "A12-flagged flush must return None tables");
        assert!(err_flag.1.as_deref().is_some_and(|s| s.contains("A12")), "unexpected A12 err: {:?}", err_flag.1);

        // 3. `metal_rounds_owned`: healthy decline flushes deferred tables and returns Err((Some(mt), None)).
        let (_, mut mt_ok_dec) = make_test_tables_and_deferred();
        mt_ok_dec.typed = Some(false);
        let (mt_back, why) = match metal_rounds_owned(TEST_MUL_KERNEL_SRC, mt_ok_dec, 2, &[], &[true, false]) {
            Ok(_) => panic!("typed=Some(false) must decline"),
            Err(e) => e,
        };
        assert!(why.is_none(), "typing decline after clean flush keeps why=None");
        assert_eq!(mt_back.expect("clean flush returns Some(mt)").to_vecs(), want);

        // 4. `metal_rounds_owned_cached`: decline with injected CB error during deferred flush -> Err((None, Some(_))), no panic.
        if let Some(cached) = slot_pipes_get_or_compile(
            b"err-recovery-test-mul-k2-d2".to_vec(),
            2,
            2,
            0,
            || (TEST_MUL_KERNEL_SRC.to_string(), 0, vec![true, false]),
        )
        .expect("slot_pipes_get_or_compile")
        {
            let (_, mt_c) = make_test_tables_and_deferred();
            {
                let _err = CbErrGuard::arm(Some("tables"), 0);
                let err_c = match metal_rounds_owned_cached(&cached, "test".into(), mt_c, 0, &[]) {
                    Ok(_) => panic!("degree 0 cached must decline"),
                    Err(e) => e,
                };
                assert!(err_c.0.is_none(), "cached failed flush must return None tables");
                assert!(err_c.1.as_deref().is_some_and(|s| s.contains("A12") && s.contains("injected")), "unexpected cached err: {:?}", err_c.1);
            }
            assert!(own_queue_ptr().is_none(), "OWN_QUEUE must reset on cached flush CB error");

            // Healthy cached call succeeds right after error.
            let (_, mt_c_ok) = make_test_tables_and_deferred();
            let mut r = metal_rounds_owned_cached(&cached, "test".into(), mt_c_ok, 2, &[])
                .unwrap_or_else(|(_, w)| panic!("healthy cached call failed: {w:?}"));
            let s0 = r.try_round(0).expect("healthy cached try_round(0)");
            assert_eq!(s0.len(), 3);
        }
    }

    #[test]
    fn metal_rounds_try_round_fold_into_host_and_a12_err_recover() {
        if ctx().is_err() {
            return;
        }
        let _q = QueueModeGuard::set(Some(Q_THREAD));

        // (a) `MetalRounds::try_round` CB error on tag "round".
        let (host_tabs, mt) = make_test_tables_and_deferred();
        let mut r = metal_rounds_owned(TEST_MUL_KERNEL_SRC, mt, 2, &[], &[true, false])
            .unwrap_or_else(|(_, w)| panic!("metal_rounds_owned: {w:?}"));
        {
            let _err = CbErrGuard::arm(Some("round"), 0);
            let msg = r.try_round(0).expect_err("injected round CB error");
            assert!(msg.contains("injected"), "unexpected round err: {msg}");
        }
        assert!(own_queue_ptr().is_none(), "OWN_QUEUE must reset on round CB error");

        // (b) `MetalRounds::try_round` A12 `flagged()` error.
        let (_, mt_a12) = make_test_tables_and_deferred();
        let mut r_a12 = metal_rounds_owned(TEST_MUL_KERNEL_SRC, mt_a12, 2, &[], &[true, false])
            .unwrap_or_else(|(_, w)| panic!("metal_rounds_owned: {w:?}"));
        set_prelude_flag(r_a12.prelude.as_ref().expect("prelude"));
        let msg_a12 = r_a12.try_round(0).expect_err("A12 flagged round must return Err");
        assert!(msg_a12.contains("A12"), "unexpected A12 round err: {msg_a12}");

        // (c) `MetalRounds::try_fold` last-fold CB error on tag "fold".
        let mut r_fold = metal_rounds(TEST_MUL_KERNEL_SRC, &host_tabs, 2, &[], &[true, false])
            .expect("metal_rounds")
            .expect("Some(MetalRounds)");
        let challenge = Fp2::new(Fp::new(42), Fp::new(99));
        for j in 0..3 {
            r_fold.try_round(j).expect("healthy round");
            r_fold.try_fold(challenge).expect("deferred fold");
        }
        r_fold.try_round(3).expect("healthy final round");
        {
            let _err = CbErrGuard::arm(Some("fold"), 0);
            let msg = r_fold.try_fold(challenge).expect_err("injected last-fold CB error");
            assert!(msg.contains("injected"), "unexpected fold err: {msg}");
        }
        assert!(own_queue_ptr().is_none(), "OWN_QUEUE must reset on last-fold CB error");

        // (d) `MetalRounds::try_into_host` deferred prelude CB error on tag "tables".
        let (_, mt_ih1) = make_test_tables_and_deferred();
        let r_ih1 = metal_rounds_owned(TEST_MUL_KERNEL_SRC, mt_ih1, 2, &[], &[true, false])
            .unwrap_or_else(|(_, w)| panic!("metal_rounds_owned: {w:?}"));
        {
            let _err = CbErrGuard::arm(Some("tables"), 0);
            let msg = r_ih1.try_into_host().expect_err("injected into_host prelude CB error");
            assert!(msg.contains("injected"), "unexpected into_host tables err: {msg}");
        }
        assert!(own_queue_ptr().is_none(), "OWN_QUEUE must reset on into_host tables CB error");

        // (e) `MetalRounds::try_into_host` deferred prelude A12 `flagged()` error.
        let (_, mt_ih2) = make_test_tables_and_deferred();
        let r_ih2 = metal_rounds_owned(TEST_MUL_KERNEL_SRC, mt_ih2, 2, &[], &[true, false])
            .unwrap_or_else(|(_, w)| panic!("metal_rounds_owned: {w:?}"));
        set_prelude_flag(r_ih2.prelude.as_ref().expect("prelude"));
        let msg_ih2 = r_ih2.try_into_host().expect_err("A12 flagged into_host must return Err");
        assert!(msg_ih2.contains("A12"), "unexpected A12 into_host err: {msg_ih2}");

        // (f) `MetalRounds::try_into_host` with deferred `fold_r` -> `try_run_fold_now` CB error on tag "fold".
        let mut r_ih3 = metal_rounds(TEST_MUL_KERNEL_SRC, &host_tabs, 2, &[], &[true, false])
            .expect("metal_rounds")
            .expect("Some(MetalRounds)");
        r_ih3.try_round(0).expect("round 0");
        r_ih3.try_fold(challenge).expect("deferred fold 0");
        assert!(r_ih3.fold_r.is_some(), "fold_r must be deferred");
        {
            let _err = CbErrGuard::arm(Some("fold"), 0);
            let msg = r_ih3.try_into_host().expect_err("injected try_run_fold_now CB error");
            assert!(msg.contains("injected"), "unexpected run_fold_now err: {msg}");
        }
        assert!(own_queue_ptr().is_none(), "OWN_QUEUE must reset on run_fold_now CB error");

        // (g) Healthy recovery call right after all errors.
        let mut r_ok = metal_rounds(TEST_MUL_KERNEL_SRC, &host_tabs, 2, &[], &[true, false])
            .expect("recovery metal_rounds")
            .expect("Some(MetalRounds)");
        for j in 0..4 {
            r_ok.try_round(j).expect("recovery round");
            r_ok.try_fold(challenge).expect("recovery fold");
        }
        let finals = r_ok.try_finals().expect("recovery finals");
        assert_eq!(finals.len(), 2);
        assert!(own_queue_ptr().is_some(), "OWN_QUEUE recreated on recovery");
    }

    #[test]
    fn tailed_rounds_try_masked_prove_all_error_paths_and_recovery() {
        if ctx().is_err() {
            return;
        }
        let _q = QueueModeGuard::set(Some(Q_THREAD));
        let (host_tabs, _) = make_test_tables_and_deferred();
        let mut rng = crate::zk::ZkRng::new(0x2026_1124_E440_0001, b"metal-err-recovery-mask");
        let mask = zkp_core::sumcheck::CfsMask::random(&mut rng, 4, 2);
        let c = Fp2::new(Fp::new(17), Fp::new(31));
        let claim: Fp2 = (0..16).fold(Fp2::ZERO, |acc, i| acc.add(host_tabs[0][i].mul(host_tabs[1][i])));

        // Pure CPU oracle
        let mut cpu_tabs = host_tabs.clone();
        let mut cpu_tr = crate::transcript::Transcript::new(b"metal-err-recovery-oracle");
        let cpu_out = crate::zk::masked_prove(&mut cpu_tabs, 2, test_poly, &mask, c, &mut cpu_tr);

        let fresh_ev = |with_deferred: bool| -> TailedRounds<'static> {
            let r = if with_deferred {
                let (_, mt) = make_test_tables_and_deferred();
                metal_rounds_owned(TEST_MUL_KERNEL_SRC, mt, 2, &[], &[true, false])
                    .unwrap_or_else(|(_, w)| panic!("metal_rounds_owned: {w:?}"))
            } else {
                metal_rounds(TEST_MUL_KERNEL_SRC, &host_tabs, 2, &[], &[true, false])
                    .expect("metal_rounds")
                    .expect("Some(MetalRounds)")
            };
            r.recover_one(Some(claim)).with_host_tail(&TEST_POLY_FN)
        };

        // (a) `nd >= 2`: batched CB error on tag "batch".
        {
            let _b = BatchModeGuard::set(Some(true));
            let mut ev = fresh_ev(false);
            ev.on = false; // all 4 rounds batched
            let mut tr = crate::transcript::Transcript::new(b"metal-err-recovery-oracle");
            let _err = CbErrGuard::arm(Some("batch"), 0);
            let msg = ev.try_masked_prove(&mask, c, &mut tr).expect_err("injected batch CB error");
            assert!(msg.contains("injected"), "unexpected batch err: {msg}");
            // Must leave no masker installed on `tr` (`clone_state` asserts `masker.is_none()`).
            let _ = crate::transcript::Transcript::clone_state(&tr);
            assert!(own_queue_ptr().is_none(), "OWN_QUEUE must reset on batch CB error");
        }

        // (b) `nd >= 2`: `try_batched_rounds` A12 `flagged()` error.
        {
            let _b = BatchModeGuard::set(Some(true));
            let mut ev = fresh_ev(true);
            ev.on = false;
            set_prelude_flag(ev.dev.as_ref().unwrap().prelude.as_ref().expect("prelude"));
            let mut tr = crate::transcript::Transcript::new(b"metal-err-recovery-oracle");
            let msg = ev.try_masked_prove(&mask, c, &mut tr).expect_err("A12 flagged batch must return Err");
            assert!(msg.contains("A12"), "unexpected A12 batch err: {msg}");
            let _ = crate::transcript::Transcript::clone_state(&tr);
        }

        // (c) `nd >= 2`: M6 s(1) mismatch -> Err + masker removed.
        {
            let _b = BatchModeGuard::set(Some(true));
            let mut ev = fresh_ev(false);
            ev.on = false;
            let mut tr = crate::transcript::Transcript::new(b"metal-err-recovery-oracle");
            let _m6 = M6CorruptGuard::arm(1);
            let msg = ev.try_masked_prove(&mask, c, &mut tr).expect_err("M6 s(1) mismatch must return Err");
            assert!(msg.contains("M6"), "unexpected M6 s(1) err: {msg}");
            let _ = crate::transcript::Transcript::clone_state(&tr);
        }

        // (d) `nd >= 2`: M6 transcript challenge mismatch -> Err + masker removed.
        {
            let _b = BatchModeGuard::set(Some(true));
            let mut ev = fresh_ev(false);
            ev.on = false;
            let mut tr = crate::transcript::Transcript::new(b"metal-err-recovery-oracle");
            let _m6 = M6CorruptGuard::arm(2);
            let msg = ev.try_masked_prove(&mask, c, &mut tr).expect_err("M6 challenge mismatch must return Err");
            assert!(msg.contains("M6"), "unexpected M6 challenge err: {msg}");
            let _ = crate::transcript::Transcript::clone_state(&tr);
        }

        // (e) `nd < 2`: unbatched `try_round` CB error ("round") and last `try_fold` CB error ("fold").
        for tag in ["round", "fold"] {
            let _b = BatchModeGuard::set(Some(false));
            let mut ev = fresh_ev(false);
            ev.on = false;
            let mut tr = crate::transcript::Transcript::new(b"metal-err-recovery-oracle");
            let _err = CbErrGuard::arm(Some(tag), 0);
            let msg = ev.try_masked_prove(&mask, c, &mut tr).expect_err("unbatched CB error must return Err");
            assert!(msg.contains("injected"), "unexpected unbatched {tag} err: {msg}");
            let _ = crate::transcript::Transcript::clone_state(&tr);
            assert!(own_queue_ptr().is_none(), "OWN_QUEUE must reset on unbatched {tag} CB error");
        }

        // (f) `nd < 2` with host-tail switch at round 1 (`try_into_host` -> `try_run_fold_now` CB error).
        if tail_round_budget_s() > 0.0 {
            let _b = BatchModeGuard::set(Some(false));
            let mut ev = fresh_ev(false);
            ev.on = true;
            // Round 0: half=8, points=2 (claim known) => 16 * per_eval > budget (device);
            // Round 1: half=4, points=2 => 8 * per_eval <= budget (switches via try_into_host -> fold!).
            ev.per_eval = tail_round_budget_s() / 12.0;
            let mut tr = crate::transcript::Transcript::new(b"metal-err-recovery-oracle");
            let _err = CbErrGuard::arm(Some("fold"), 0);
            let msg = ev.try_masked_prove(&mask, c, &mut tr).expect_err("host-tail into_host fold CB error");
            assert!(msg.contains("injected"), "unexpected tail fold err: {msg}");
            let _ = crate::transcript::Transcript::clone_state(&tr);
            assert!(own_queue_ptr().is_none(), "OWN_QUEUE must reset on tail fold CB error");
        }

        // (g) Healthy recovery on both batched (`nd >= 2`) and unbatched (`nd < 2`) matches CPU oracle bit-for-bit.
        for batch in [true, false] {
            let _b = BatchModeGuard::set(Some(batch));
            let mut ev = fresh_ev(true);
            ev.on = false;
            let mut tr = crate::transcript::Transcript::new(b"metal-err-recovery-oracle");
            let got = ev.try_masked_prove(&mask, c, &mut tr).expect("healthy recovery try_masked_prove");
            assert_eq!(got, cpu_out, "recovery output mismatch (batch={batch})");
            assert_eq!((tr.state(), tr.counter()), (cpu_tr.state(), cpu_tr.counter()), "recovery transcript mismatch (batch={batch})");
            assert!(own_queue_ptr().is_some(), "OWN_QUEUE active after recovery (batch={batch})");
        }
    }
}
