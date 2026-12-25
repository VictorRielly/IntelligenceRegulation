//! Standalone Metal prover backend for the first B6b row fold
//! (`wide/row_fold.rs::prove_with`) on the unregistered public-content
//! development profile `w16b6b-dev-only`.
//!
//! Contract:
//! - Prover-only trait [`zk60_b6b_opening_dev::row_fold::RowFoldBackend`] +
//!   [`RowFoldSession`]. Verifier / replay paths (`row_fold::replay`,
//!   `Tower::verify`, `block_compact::verify`) never touch this module.
//! - Protocol state (`Mask`, `Transcript`, `start`/`advance`, `ProverSum`,
//!   `input.admit_words`, and terminal `pads` dot) stays in
//!   `wide/row_fold.rs::prove_with_input_and_backend`. This backend runs only
//!   the two bulk data-parallel operations over immutable canonical source
//!   message planes:
//!   1. Sparse `Batch::round` reductions (column-tiled into uniform `<= 4096`-
//!      word tiles with 256-wide coalesced loads and deterministic ascending
//!      tile summation on the host).
//!   2. Dense row folds (`k_fold_r0_paired`, `k_fold_r1_mixed`, `k_shrink_fp2`),
//!      taking the exact same structural-zero shortcut as `row_fold/dense.rs`:
//!      Round 0 materializes only the `paired0 = total_rows - extent / 2` rows
//!      with a live right partner (`12 × 16 MiB = 192 MiB` on `/2`); Round 1
//!      reads the remaining `extent / 2 - paired0` rows (`52/64` on `/2`)
//!      directly from base-field `Fp` planes with common factor `(1 - x_0)`
//!      applied once per tile lane, then materializes `extent / 4` rows
//!      (`32 × 16 MiB = 512 MiB` on `/2`) directly into `msg_buf` using the
//!      factored weights `(1 - x_1)`, `(1 - x_1)(1 - x_0)`, `x_1(1 - x_0)`
//!      (zero division even at `x_0 = 0` or `1`) and immediately drops the
//!      Round-0/1 buffers (`800 MiB`); Rounds `2..k-1` shrink `msg_buf`
//!      strictly in place (`[0, count)` disjoint from `[count, 2*count)`) with
//!      zero ping-pong copy; `finish()` copies out only the final `width`-word
//!      row (`16 MiB` on `/2`) and drops all GPU buffers (`0 MiB` lingering).
//! - Isolation: self-contained Metal device, thread-local command queues (no
//!   cross-lane serialization), per-session unpooled shared buffers. Touches
//!   zero lines of `src/gpu/metal.rs`.
//! - GPU discipline: compiled only under `all(feature = "gpu-metal", not(feature
//!   = "gpu-cuda"))`; active only when `HL_GPU=1` (unless overridden by
//!   `HL_B6B_FIRST_FOLD=cpu|metal`). On any device error, fails closed with
//!   `RowFoldBackendError` -> `FoldError::Backend` when `HL_GPU_REQUIRED=1`, or
//!   drops all GPU buffers first and resumes exact CPU folding via
//!   `cpu_resume_session` when `HL_GPU_REQUIRED=0`.

use crate::field::Fp;
use std::sync::atomic::{AtomicU64, Ordering};
use zk60_b6b_opening_dev::row_fold::{
    Batch, CpuRowFoldBackend, RowFoldBackend, RowFoldBackendError, RowFoldSession,
};

/// Maximum column width of one flattened sparse-round GPU work-tile.
pub const FIRST_FOLD_TILE_COLS: usize = 4096;

static FIRST_FOLD_METAL_CALLS: AtomicU64 = AtomicU64::new(0);
static FIRST_FOLD_METAL_ROUNDS: AtomicU64 = AtomicU64::new(0);
static FIRST_FOLD_METAL_FALLBACKS: AtomicU64 = AtomicU64::new(0);
static FIRST_FOLD_METAL_NANOS: AtomicU64 = AtomicU64::new(0);

static FIRST_FOLD_CUDA_CALLS: AtomicU64 = AtomicU64::new(0);
static FIRST_FOLD_CUDA_ROUNDS: AtomicU64 = AtomicU64::new(0);
static FIRST_FOLD_CUDA_FALLBACKS: AtomicU64 = AtomicU64::new(0);
static FIRST_FOLD_CUDA_NANOS: AtomicU64 = AtomicU64::new(0);

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct FirstFoldMetalStats {
    pub calls: u64,
    pub rounds: u64,
    pub fallbacks: u64,
    pub nanos: u64,
}

pub fn first_fold_metal_stats() -> FirstFoldMetalStats {
    FirstFoldMetalStats {
        calls: FIRST_FOLD_METAL_CALLS.load(Ordering::Relaxed),
        rounds: FIRST_FOLD_METAL_ROUNDS.load(Ordering::Relaxed),
        fallbacks: FIRST_FOLD_METAL_FALLBACKS.load(Ordering::Relaxed),
        nanos: FIRST_FOLD_METAL_NANOS.load(Ordering::Relaxed),
    }
}

pub fn reset_first_fold_metal_stats() {
    FIRST_FOLD_METAL_CALLS.store(0, Ordering::Relaxed);
    FIRST_FOLD_METAL_ROUNDS.store(0, Ordering::Relaxed);
    FIRST_FOLD_METAL_FALLBACKS.store(0, Ordering::Relaxed);
    FIRST_FOLD_METAL_NANOS.store(0, Ordering::Relaxed);
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct FirstFoldCudaStats {
    pub calls: u64,
    pub rounds: u64,
    pub fallbacks: u64,
    pub nanos: u64,
}

pub fn first_fold_cuda_stats() -> FirstFoldCudaStats {
    FirstFoldCudaStats {
        calls: FIRST_FOLD_CUDA_CALLS.load(Ordering::Relaxed),
        rounds: FIRST_FOLD_CUDA_ROUNDS.load(Ordering::Relaxed),
        fallbacks: FIRST_FOLD_CUDA_FALLBACKS.load(Ordering::Relaxed),
        nanos: FIRST_FOLD_CUDA_NANOS.load(Ordering::Relaxed),
    }
}

pub fn reset_first_fold_cuda_stats() {
    FIRST_FOLD_CUDA_CALLS.store(0, Ordering::Relaxed);
    FIRST_FOLD_CUDA_ROUNDS.store(0, Ordering::Relaxed);
    FIRST_FOLD_CUDA_FALLBACKS.store(0, Ordering::Relaxed);
    FIRST_FOLD_CUDA_NANOS.store(0, Ordering::Relaxed);
}

#[cfg(all(test, any(feature = "gpu-metal", feature = "gpu-cuda")))]
static FIRST_FOLD_STATS_LOCK: std::sync::Mutex<()> = std::sync::Mutex::new(());

/// Runtime selection for the first B6b row-fold bulk backend.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FirstFoldBackendMode {
    Cpu,
    Metal,
    Cuda,
}

/// Pure selector helper, mirroring `metal_wide::select_mode_from_parts`.
pub fn select_first_fold_mode_from_parts(
    metal_compiled: bool,
    gpu_enabled: bool,
    gpu_required: bool,
    override_val: Option<&str>,
) -> Result<FirstFoldBackendMode, String> {
    select_first_fold_mode_for_target(metal_compiled, false, gpu_enabled, gpu_required, override_val)
}

/// Target-aware selector supporting both Metal (`gpu-metal`) and CUDA (`gpu-cuda`).
pub fn select_first_fold_mode_for_target(
    metal_compiled: bool,
    cuda_compiled: bool,
    gpu_enabled: bool,
    gpu_required: bool,
    override_val: Option<&str>,
) -> Result<FirstFoldBackendMode, String> {
    if let Some(raw) = override_val {
        let v = raw.trim().to_ascii_lowercase();
        match v.as_str() {
            "" | "auto" => {}
            "cpu" => return Ok(FirstFoldBackendMode::Cpu),
            "metal" => {
                if !metal_compiled {
                    return Err(
                        "HL_B6B_FIRST_FOLD=metal requested, but binary was built without gpu-metal (or with gpu-cuda)"
                            .to_string(),
                    );
                }
                if !gpu_enabled {
                    if gpu_required {
                        return Err(
                            "HL_B6B_FIRST_FOLD=metal requested with HL_GPU_REQUIRED=1, but HL_GPU is not enabled"
                                .to_string(),
                        );
                    }
                    return Ok(FirstFoldBackendMode::Cpu);
                }
                return Ok(FirstFoldBackendMode::Metal);
            }
            "cuda" => {
                if !cuda_compiled {
                    return Err(
                        "HL_B6B_FIRST_FOLD=cuda requested, but binary was built without gpu-cuda"
                            .to_string(),
                    );
                }
                if !gpu_enabled {
                    if gpu_required {
                        return Err(
                            "HL_B6B_FIRST_FOLD=cuda requested with HL_GPU_REQUIRED=1, but HL_GPU is not enabled"
                                .to_string(),
                        );
                    }
                    return Ok(FirstFoldBackendMode::Cpu);
                }
                return Ok(FirstFoldBackendMode::Cuda);
            }
            "gpu" => {
                if !cuda_compiled && !metal_compiled {
                    return Err(
                        "HL_B6B_FIRST_FOLD=gpu requested, but binary was built without GPU support"
                            .to_string(),
                    );
                }
                if !gpu_enabled {
                    if gpu_required {
                        return Err(
                            "HL_B6B_FIRST_FOLD=gpu requested with HL_GPU_REQUIRED=1, but HL_GPU is not enabled"
                                .to_string(),
                        );
                    }
                    return Ok(FirstFoldBackendMode::Cpu);
                }
                return Ok(if cuda_compiled {
                    FirstFoldBackendMode::Cuda
                } else {
                    FirstFoldBackendMode::Metal
                });
            }
            other => {
                return Err(format!(
                    "HL_B6B_FIRST_FOLD={other:?} is invalid (expected auto, cpu, metal, cuda, or gpu)"
                ));
            }
        }
    }
    if cuda_compiled && gpu_enabled {
        Ok(FirstFoldBackendMode::Cuda)
    } else if metal_compiled && gpu_enabled {
        Ok(FirstFoldBackendMode::Metal)
    } else if gpu_required && (cuda_compiled || metal_compiled) {
        Err("HL_GPU_REQUIRED=1 with unset HL_B6B_FIRST_FOLD, but HL_GPU is not enabled".to_string())
    } else {
        Ok(FirstFoldBackendMode::Cpu)
    }
}

impl FirstFoldBackendMode {
    pub fn from_env() -> Result<Self, String> {
        let cuda_compiled = cfg!(feature = "gpu-cuda");
        let metal_compiled = cfg!(all(feature = "gpu-metal", not(feature = "gpu-cuda")));
        let gpu_enabled = (cuda_compiled || metal_compiled) && crate::gpu::enabled();
        let gpu_required = crate::gpu::required();
        let ov = std::env::var("HL_B6B_FIRST_FOLD").ok();
        let mode = select_first_fold_mode_for_target(
            metal_compiled,
            cuda_compiled,
            gpu_enabled,
            gpu_required,
            ov.as_deref(),
        )?;
        let explicit_cpu = ov
            .as_deref()
            .is_some_and(|v| v.trim().eq_ignore_ascii_case("cpu"));
        if matches!(mode, FirstFoldBackendMode::Cpu) && gpu_required && !explicit_cpu {
            crate::gpu::require_live()?;
        }
        Ok(mode)
    }
}

/// Deterministic fault injection points for verifying CPU fallback parity
/// (`HL_GPU_REQUIRED=0`) and fail-closed refusal (`HL_GPU_REQUIRED=1`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FirstFoldFault {
    Begin,
    Round(usize),
    Fold(usize),
    Finish,
}

#[derive(Clone, Copy, Debug, Default)]
pub struct MetalFirstFoldBackend {
    pub fault: Option<FirstFoldFault>,
}

impl MetalFirstFoldBackend {
    pub const fn new() -> Self {
        Self { fault: None }
    }

    pub const fn with_fault(fault: FirstFoldFault) -> Self {
        Self { fault: Some(fault) }
    }
}

#[derive(Clone, Copy, Debug, Default)]
pub struct CudaFirstFoldBackend {
    pub fault: Option<FirstFoldFault>,
}

impl CudaFirstFoldBackend {
    pub const fn new() -> Self {
        Self { fault: None }
    }

    pub const fn with_fault(fault: FirstFoldFault) -> Self {
        Self { fault: Some(fault) }
    }
}

impl RowFoldBackend for FirstFoldBackendMode {
    fn begin<'a, 'b>(
        &self,
        batch: &'a Batch<'b>,
        a_message: &'a [Fp],
        h_message: &'a [Fp],
    ) -> Result<Box<dyn RowFoldSession + 'a>, RowFoldBackendError>
    where
        'b: 'a,
    {
        match self {
            Self::Cpu => CpuRowFoldBackend.begin(batch, a_message, h_message),
            Self::Metal => MetalFirstFoldBackend::new().begin(batch, a_message, h_message),
            Self::Cuda => CudaFirstFoldBackend::new().begin(batch, a_message, h_message),
        }
    }
}

#[cfg(not(feature = "gpu-cuda"))]
impl RowFoldBackend for CudaFirstFoldBackend {
    fn begin<'a, 'b>(
        &self,
        batch: &'a Batch<'b>,
        a_message: &'a [Fp],
        h_message: &'a [Fp],
    ) -> Result<Box<dyn RowFoldSession + 'a>, RowFoldBackendError>
    where
        'b: 'a,
    {
        let err = "cuda_first_fold unavailable: binary built without gpu-cuda feature";
        if crate::gpu::required() {
            return Err(RowFoldBackendError(err.to_string()));
        }
        FIRST_FOLD_CUDA_FALLBACKS.fetch_add(1, Ordering::Relaxed);
        CpuRowFoldBackend.begin(batch, a_message, h_message)
    }
}

#[cfg(not(all(feature = "gpu-metal", not(feature = "gpu-cuda"))))]
impl RowFoldBackend for MetalFirstFoldBackend {
    fn begin<'a, 'b>(
        &self,
        batch: &'a Batch<'b>,
        a_message: &'a [Fp],
        h_message: &'a [Fp],
    ) -> Result<Box<dyn RowFoldSession + 'a>, RowFoldBackendError>
    where
        'b: 'a,
    {
        let err = "metal_first_fold unavailable: binary built without gpu-metal feature";
        if crate::gpu::required() {
            return Err(RowFoldBackendError(err.to_string()));
        }
        FIRST_FOLD_METAL_FALLBACKS.fetch_add(1, Ordering::Relaxed);
        CpuRowFoldBackend.begin(batch, a_message, h_message)
    }
}

#[cfg(any(test, feature = "gpu-metal", feature = "gpu-cuda"))]
const DEFAULT_FIRST_FOLD_SLOTS: usize = 1;
#[cfg(any(test, feature = "gpu-metal", feature = "gpu-cuda"))]
const MAX_FIRST_FOLD_SLOTS: usize = 6;

#[cfg(any(test, feature = "gpu-metal", feature = "gpu-cuda"))]
fn parse_first_fold_slots(raw: Option<&str>) -> usize {
    raw.and_then(|s| s.trim().parse::<usize>().ok())
        .map(|n| n.clamp(1, MAX_FIRST_FOLD_SLOTS))
        .unwrap_or(DEFAULT_FIRST_FOLD_SLOTS)
}

#[cfg(any(test, feature = "gpu-metal", feature = "gpu-cuda"))]
struct FoldSlotGate {
    limit: usize,
    in_flight: std::sync::Mutex<usize>,
    ready: std::sync::Condvar,
}

#[cfg(any(test, feature = "gpu-metal", feature = "gpu-cuda"))]
struct FoldGpuPermit<'a> {
    gate: &'a FoldSlotGate,
}

#[cfg(any(test, feature = "gpu-metal", feature = "gpu-cuda"))]
impl FoldSlotGate {
    fn new(limit: usize) -> Self {
        Self {
            limit: limit.clamp(1, MAX_FIRST_FOLD_SLOTS),
            in_flight: std::sync::Mutex::new(0),
            ready: std::sync::Condvar::new(),
        }
    }

    #[cfg(any(feature = "gpu-metal", feature = "gpu-cuda"))]
    fn global() -> &'static Self {
        static GATE: std::sync::OnceLock<FoldSlotGate> = std::sync::OnceLock::new();
        GATE.get_or_init(|| {
            let raw = std::env::var("HL_B6B_FIRST_FOLD_SLOTS").ok();
            FoldSlotGate::new(parse_first_fold_slots(raw.as_deref()))
        })
    }

    fn acquire(&self) -> FoldGpuPermit<'_> {
        let mut active = self.in_flight.lock().unwrap_or_else(|e| e.into_inner());
        while *active >= self.limit {
            active = self.ready.wait(active).unwrap_or_else(|e| e.into_inner());
        }
        *active += 1;
        FoldGpuPermit { gate: self }
    }
}

#[cfg(any(test, feature = "gpu-metal", feature = "gpu-cuda"))]
impl Drop for FoldGpuPermit<'_> {
    fn drop(&mut self) {
        let mut active = self.gate.in_flight.lock().unwrap_or_else(|e| e.into_inner());
        *active = active.saturating_sub(1);
        self.gate.ready.notify_one();
    }
}

#[cfg(feature = "gpu-cuda")]
mod cuda_impl {
    use super::*;
    use crate::field::Fp2;
    use std::time::Instant;
    use zk60_b6b_opening_dev::row_fold::cpu_resume_session;

    enum CudaSessionMode<'a> {
        Cuda(Box<crate::gpu::cuda::CudaFirstFoldState>),
        Cpu(Box<dyn RowFoldSession + 'a>),
        Empty,
    }

    struct HybridCudaFirstFoldSession<'a, 'b> {
        batch: &'a Batch<'b>,
        a_message: &'a [Fp],
        h_message: &'a [Fp],
        extent: usize,
        rounds: usize,
        round_idx: usize,
        challenges: Vec<Fp2>,
        fault: Option<FirstFoldFault>,
        t0: Instant,
        mode: CudaSessionMode<'a>,
        // Must stay LAST: GPU buffers drop before releasing the concurrency slot.
        _permit: Option<FoldGpuPermit<'static>>,
    }

    impl<'a, 'b> HybridCudaFirstFoldSession<'a, 'b>
    where
        'b: 'a,
    {
        fn fallback_or_err(
            &mut self,
            site: &str,
            err: String,
        ) -> Result<(), RowFoldBackendError> {
            self.mode = CudaSessionMode::Empty;
            self._permit = None;
            if crate::gpu::required() {
                return Err(RowFoldBackendError(format!(
                    "cuda_first_fold ({site}) failed with HL_GPU_REQUIRED=1: {err}"
                )));
            }
            FIRST_FOLD_CUDA_FALLBACKS.fetch_add(1, Ordering::Relaxed);
            crate::gpu::declined("[NEON-51 Stage 4] cuda first fold", &err);
            let cpu = cpu_resume_session(self.batch, self.a_message, self.h_message, &self.challenges)?;
            self.mode = CudaSessionMode::Cpu(cpu);
            Ok(())
        }
    }

    impl<'a, 'b> RowFoldSession for HybridCudaFirstFoldSession<'a, 'b>
    where
        'b: 'a,
    {
        fn round(&mut self, prefix: &[Fp2]) -> Result<[Fp2; 3], RowFoldBackendError> {
            if prefix.len() != self.round_idx || self.round_idx >= self.rounds {
                return Err(RowFoldBackendError(format!(
                    "cuda_first_fold: round prefix len {} out of order (expected {}, rounds {})",
                    prefix.len(),
                    self.round_idx,
                    self.rounds
                )));
            }
            let half = self.extent >> (self.round_idx + 1);
            if let CudaSessionMode::Cuda(ref mut st) = self.mode {
                let res = if self.fault == Some(FirstFoldFault::Round(self.round_idx)) {
                    Err(format!("injected fault at round {}", self.round_idx))
                } else {
                    st.run_round(prefix, half)
                };
                match res {
                    Ok(q) => {
                        FIRST_FOLD_CUDA_ROUNDS.fetch_add(1, Ordering::Relaxed);
                        return Ok(q);
                    }
                    Err(e) => self.fallback_or_err("round", e)?,
                }
            }
            match &mut self.mode {
                CudaSessionMode::Cpu(cpu) => cpu.round(prefix),
                _ => Err(RowFoldBackendError("cuda_first_fold: invalid session state".into())),
            }
        }

        fn fold_rows(&mut self, x: Fp2) -> Result<(), RowFoldBackendError> {
            if self.round_idx >= self.rounds {
                return Err(RowFoldBackendError(
                    "cuda_first_fold: fold_rows called past final round".into(),
                ));
            }
            let r = self.round_idx;
            let half = self.extent >> (r + 1);
            if let CudaSessionMode::Cuda(ref mut st) = self.mode {
                if self.fault == Some(FirstFoldFault::Fold(r)) {
                    self.fallback_or_err("fold_rows", format!("injected fault at fold {r}"))?;
                } else {
                    st.queue_fold(r, half, x);
                    self.challenges.push(x);
                    self.round_idx += 1;
                    return Ok(());
                }
            }
            match &mut self.mode {
                CudaSessionMode::Cpu(cpu) => {
                    cpu.fold_rows(x)?;
                    self.challenges.push(x);
                    self.round_idx += 1;
                    Ok(())
                }
                _ => Err(RowFoldBackendError("cuda_first_fold: invalid session state".into())),
            }
        }

        fn finish(mut self: Box<Self>) -> Result<Vec<Fp2>, RowFoldBackendError> {
            if self.round_idx != self.rounds {
                return Err(RowFoldBackendError(format!(
                    "cuda_first_fold: finish called at round {} of {}",
                    self.round_idx, self.rounds
                )));
            }
            let prev = std::mem::replace(&mut self.mode, CudaSessionMode::Empty);
            match prev {
                CudaSessionMode::Cuda(st) => {
                    let res = if self.fault == Some(FirstFoldFault::Finish) {
                        drop(st);
                        Err("injected fault at finish".to_string())
                    } else {
                        st.run_finish()
                    };
                    self._permit = None;
                    match res {
                        Ok(msg) => {
                            FIRST_FOLD_CUDA_NANOS.fetch_add(
                                self.t0.elapsed().as_nanos().min(u64::MAX as u128) as u64,
                                Ordering::Relaxed,
                            );
                            Ok(msg)
                        }
                        Err(e) => {
                            if crate::gpu::required() {
                                return Err(RowFoldBackendError(format!(
                                    "cuda_first_fold (finish) failed with HL_GPU_REQUIRED=1: {e}"
                                )));
                            }
                            FIRST_FOLD_CUDA_FALLBACKS.fetch_add(1, Ordering::Relaxed);
                            crate::gpu::declined("[NEON-51 Stage 4] cuda first fold", &e);
                            let cpu = cpu_resume_session(
                                self.batch,
                                self.a_message,
                                self.h_message,
                                &self.challenges,
                            )?;
                            cpu.finish()
                        }
                    }
                }
                CudaSessionMode::Cpu(cpu) => {
                    self._permit = None;
                    cpu.finish()
                }
                CudaSessionMode::Empty => {
                    Err(RowFoldBackendError("cuda_first_fold: session already finished".into()))
                }
            }
        }
    }

    impl RowFoldBackend for CudaFirstFoldBackend {
        fn begin<'a, 'b>(
            &self,
            batch: &'a Batch<'b>,
            a_message: &'a [Fp],
            h_message: &'a [Fp],
        ) -> Result<Box<dyn RowFoldSession + 'a>, RowFoldBackendError>
        where
            'b: 'a,
        {
            let t0 = Instant::now();
            let permit = FoldSlotGate::global().acquire();
            let init = if self.fault == Some(FirstFoldFault::Begin) {
                Err("injected fault at begin".to_string())
            } else {
                crate::gpu::cuda::CudaFirstFoldState::begin(batch, a_message, h_message)
            };
            match init {
                Ok(st) => {
                    FIRST_FOLD_CUDA_CALLS.fetch_add(1, Ordering::Relaxed);
                    Ok(Box::new(HybridCudaFirstFoldSession {
                        batch,
                        a_message,
                        h_message,
                        extent: batch.extent(),
                        rounds: batch.rounds(),
                        round_idx: 0,
                        challenges: Vec::with_capacity(batch.rounds()),
                        fault: self.fault,
                        t0,
                        mode: CudaSessionMode::Cuda(Box::new(st)),
                        _permit: Some(permit),
                    }))
                }
                Err(dev_err) => {
                    drop(permit);
                    if crate::gpu::required() {
                        return Err(RowFoldBackendError(format!(
                            "cuda_first_fold (begin) failed with HL_GPU_REQUIRED=1: {dev_err}"
                        )));
                    }
                    FIRST_FOLD_CUDA_FALLBACKS.fetch_add(1, Ordering::Relaxed);
                    crate::gpu::declined("[NEON-51 Stage 4] cuda first fold", &dev_err);
                    CpuRowFoldBackend.begin(batch, a_message, h_message)
                }
            }
        }
    }
}

#[cfg(all(feature = "gpu-metal", not(feature = "gpu-cuda")))]
mod metal_impl {
    use super::*;
    use crate::field::Fp2;
    use zk60_b6b_opening_dev::row_fold::{cpu_resume_session, FoldTerm};
    use metal::{
        Buffer, CommandQueue, CompileOptions, ComputePipelineState, Device, MTLCommandBufferStatus,
        MTLResourceOptions, MTLSize,
    };
    use rayon::prelude::*;
    use std::cell::RefCell;
    use std::ffi::c_void;
    use std::sync::OnceLock;
    use std::time::Instant;

    const TG_SIZE: u64 = 256;
    const PAR_COPY_MIN_WORDS: usize = 1 << 20;
    const PAR_COPY_CHUNK_WORDS: usize = 1 << 17;

    const FIRST_FOLD_MSL: &str = r#"
#include <metal_stdlib>
using namespace metal;

constant ulong GL_P = 0xFFFFFFFF00000001UL;
constant ulong GL_EPS = 0xFFFFFFFFUL;

inline ulong gl_canon(ulong v) { return v >= GL_P ? v - GL_P : v; }

inline ulong gl_add(ulong a, ulong b) {
    ulong r = a + b;
    if (r < a) { r += GL_EPS; }
    return gl_canon(r);
}

inline ulong gl_sub(ulong a, ulong b) {
    ulong r = a - b;
    if (a < b) { r -= GL_EPS; }
    return r;
}

inline ulong gl_neg(ulong a) { return a == 0UL ? 0UL : GL_P - a; }

inline void mul_64x64(ulong a, ulong b, thread ulong &lo, thread ulong &hi) {
    ulong a0 = a & 0xFFFFFFFFUL, a1 = a >> 32;
    ulong b0 = b & 0xFFFFFFFFUL, b1 = b >> 32;
    ulong p00 = a0 * b0;
    ulong p01 = a0 * b1;
    ulong p10 = a1 * b0;
    ulong p11 = a1 * b1;
    ulong mid = (p00 >> 32) + (p01 & 0xFFFFFFFFUL) + (p10 & 0xFFFFFFFFUL);
    lo = (p00 & 0xFFFFFFFFUL) | (mid << 32);
    hi = p11 + (p01 >> 32) + (p10 >> 32) + (mid >> 32);
}

inline ulong gl_reduce128(ulong x_lo, ulong x_hi) {
    ulong x_hi_hi = x_hi >> 32;
    ulong x_hi_lo = x_hi & GL_EPS;
    ulong t0 = x_lo - x_hi_hi;
    if (x_lo < x_hi_hi) { t0 -= GL_EPS; }
    ulong t1 = x_hi_lo * GL_EPS;
    ulong res = t0 + t1;
    if (res < t0) { res += GL_EPS; }
    return gl_canon(res);
}

inline ulong gl_mul(ulong a, ulong b) {
    ulong lo, hi;
    mul_64x64(a, b, lo, hi);
    return gl_reduce128(lo, hi);
}

// Exact multiplication by NONRESIDUE = 7 via 8*x - x (zero 64x64 multiplies).
inline ulong gl_mul7(ulong x) {
    ulong x8 = x << 3;
    ulong hi = (x >> 61) - (x8 < x ? 1UL : 0UL);
    ulong lo = x8 - x;
    return gl_reduce128(lo, hi);
}

struct GpuFp2 {
    ulong c0;
    ulong c1;
};

constant GpuFp2 FP2_ZERO = { 0UL, 0UL };
constant GpuFp2 FP2_ONE  = { 1UL, 0UL };

inline GpuFp2 fp2_add(GpuFp2 a, GpuFp2 b) {
    return GpuFp2 { gl_add(a.c0, b.c0), gl_add(a.c1, b.c1) };
}

inline GpuFp2 fp2_sub(GpuFp2 a, GpuFp2 b) {
    return GpuFp2 { gl_sub(a.c0, b.c0), gl_sub(a.c1, b.c1) };
}

inline GpuFp2 fp2_neg(GpuFp2 a) {
    return GpuFp2 { gl_neg(a.c0), gl_neg(a.c1) };
}

inline GpuFp2 fp2_mul_base(GpuFp2 a, ulong b) {
    return GpuFp2 { gl_mul(a.c0, b), gl_mul(a.c1, b) };
}

// Exact Karatsuba Fp2 multiplication (3 gl_mul + 1 shift-sub gl_mul7).
inline GpuFp2 fp2_mul(GpuFp2 a, GpuFp2 b) {
    ulong ac = gl_mul(a.c0, b.c0);
    ulong bd = gl_mul(a.c1, b.c1);
    ulong ab = gl_mul(gl_add(a.c0, a.c1), gl_add(b.c0, b.c1));
    return GpuFp2 { gl_add(ac, gl_mul7(bd)), gl_sub(gl_sub(ab, ac), bd) };
}

struct TermTileDesc {
    GpuFp2 coeff;
    uint row;
    uint col_start;
    uint tile_len;
    uint is_eval;
    uint lo_log;
    uint hi_log;
    uint hi_base;
    uint pt_offset;
};

struct RoundArgs {
    uint n_tiles;
    uint a_rows;
    uint total_rows;
    uint width;
    uint half_rows;
    uint paired0;
    uint pad0;
    uint pad1;
    GpuFp2 one_minus_x0;
};

inline ulong read_src_fp(
    device const ulong *a_buf,
    device const ulong *h_buf,
    uint a_rows,
    uint width,
    uint row,
    ulong col
) {
    if (row < a_rows) {
        return a_buf[ulong(row) * ulong(width) + col];
    }
    return h_buf[ulong(row - a_rows) * ulong(width) + col];
}

inline GpuFp2 eval_eq_bits(
    device const GpuFp2 *points,
    uint offset,
    uint n_bits,
    uint idx
) {
    GpuFp2 acc = FP2_ONE;
    for (uint j = 0u; j < n_bits; j++) {
        GpuFp2 x = points[offset + j];
        uint b = (idx >> (n_bits - 1u - j)) & 1u;
        acc = fp2_mul(acc, b == 0u ? fp2_sub(FP2_ONE, x) : x);
    }
    return acc;
}

inline void finish_tile_reduce(
    threadgroup GpuFp2 *tg_l,
    threadgroup GpuFp2 *tg_r,
    uint tid,
    uint tg_id,
    TermTileDesc desc,
    GpuFp2 row_eq_w,
    uint half_rows,
    bool scale_l_omx,
    bool scale_r_omx,
    GpuFp2 one_minus_x0,
    device GpuFp2 *partials
) {
    threadgroup_barrier(mem_flags::mem_threadgroup);
    for (uint s = 128u; s > 0u; s >>= 1u) {
        if (tid < s) {
            tg_l[tid] = fp2_add(tg_l[tid], tg_l[tid + s]);
            tg_r[tid] = fp2_add(tg_r[tid], tg_r[tid + s]);
        }
        threadgroup_barrier(mem_flags::mem_threadgroup);
    }
    if (tid == 0u) {
        GpuFp2 left = scale_l_omx ? fp2_mul(tg_l[0], one_minus_x0) : tg_l[0];
        GpuFp2 right = scale_r_omx ? fp2_mul(tg_r[0], one_minus_x0) : tg_r[0];
        GpuFp2 delta = fp2_sub(right, left);
        GpuFp2 scale = fp2_mul(desc.coeff, row_eq_w);
        GpuFp2 m0, m1, m2;
        if ((desc.row & half_rows) == 0u) {
            m0 = left;
            m1 = fp2_sub(delta, left);
            m2 = fp2_neg(delta);
        } else {
            m0 = FP2_ZERO;
            m1 = left;
            m2 = delta;
        }
        partials[3u * tg_id + 0u] = fp2_mul(scale, m0);
        partials[3u * tg_id + 1u] = fp2_mul(scale, m1);
        partials[3u * tg_id + 2u] = fp2_mul(scale, m2);
    }
}

// Round 0: base-field Fp inputs, right lane skipped whenever r1 >= total_rows.
kernel void k_sparse_round_r0_fp(
    device const ulong *a_buf [[buffer(0)]],
    device const ulong *h_buf [[buffer(1)]],
    device const TermTileDesc *tiles [[buffer(2)]],
    device const GpuFp2 *points [[buffer(3)]],
    device const GpuFp2 *row_eq [[buffer(4)]],
    device GpuFp2 *partials [[buffer(5)]],
    constant RoundArgs &args [[buffer(6)]],
    uint tid [[thread_position_in_threadgroup]],
    uint tg_id [[threadgroup_position_in_grid]]
) {
    if (tg_id >= args.n_tiles) { return; }
    TermTileDesc desc = tiles[tg_id];
    uint r0 = desc.row % args.half_rows;
    uint r1 = r0 + args.half_rows;
    bool r0_live = r0 < args.total_rows;
    bool r1_live = r1 < args.total_rows;

    threadgroup GpuFp2 tg_l[256];
    threadgroup GpuFp2 tg_r[256];
    threadgroup GpuFp2 tg_hi[16];

    if (desc.is_eval == 0u) {
        ulong sum_l = 0UL;
        ulong sum_r = 0UL;
        for (uint k = tid; k < desc.tile_len; k += 256u) {
            ulong col = ulong(desc.col_start) + ulong(k);
            if (r0_live) { sum_l = gl_add(sum_l, read_src_fp(a_buf, h_buf, args.a_rows, args.width, r0, col)); }
            if (r1_live) { sum_r = gl_add(sum_r, read_src_fp(a_buf, h_buf, args.a_rows, args.width, r1, col)); }
        }
        tg_l[tid] = GpuFp2 { sum_l, 0UL };
        tg_r[tid] = GpuFp2 { sum_r, 0UL };
    } else {
        uint lo_len = 1u << desc.lo_log;
        uint n_subs = desc.tile_len >> desc.lo_log;
        if (tid < n_subs) {
            tg_hi[tid] = eval_eq_bits(points, desc.pt_offset, desc.hi_log, desc.hi_base + tid);
        }
        GpuFp2 w_tid = FP2_ZERO;
        if (tid < lo_len) {
            w_tid = eval_eq_bits(points, desc.pt_offset + desc.hi_log, desc.lo_log, tid);
        }
        threadgroup_barrier(mem_flags::mem_threadgroup);
        GpuFp2 acc_l = FP2_ZERO;
        GpuFp2 acc_r = FP2_ZERO;
        if (tid < lo_len) {
            for (uint sub = 0u; sub < n_subs; sub++) {
                GpuFp2 hw = tg_hi[sub];
                ulong col = ulong(desc.col_start) + (ulong(sub) << desc.lo_log) + ulong(tid);
                if (r0_live) {
                    ulong v0 = read_src_fp(a_buf, h_buf, args.a_rows, args.width, r0, col);
                    acc_l = fp2_add(acc_l, fp2_mul_base(hw, v0));
                }
                if (r1_live) {
                    ulong v1 = read_src_fp(a_buf, h_buf, args.a_rows, args.width, r1, col);
                    acc_r = fp2_add(acc_r, fp2_mul_base(hw, v1));
                }
            }
            if (r0_live) { acc_l = fp2_mul(acc_l, w_tid); }
            if (r1_live) { acc_r = fp2_mul(acc_r, w_tid); }
        }
        tg_l[tid] = acc_l;
        tg_r[tid] = acc_r;
    }

    finish_tile_reduce(
        tg_l, tg_r, tid, tg_id, desc, row_eq[desc.row], args.half_rows,
        false, false, FP2_ONE, partials
    );
}

// Round 1 (mixed): rows < paired0 live as Fp2 in r0_paired; rows >= paired0
// are deferred base-field Fp rows with common factor one_minus_x0 = 1 - x0.
kernel void k_sparse_round_r1_mixed(
    device const ulong *a_buf [[buffer(0)]],
    device const ulong *h_buf [[buffer(1)]],
    device const GpuFp2 *r0_paired [[buffer(2)]],
    device const TermTileDesc *tiles [[buffer(3)]],
    device const GpuFp2 *points [[buffer(4)]],
    device const GpuFp2 *row_eq [[buffer(5)]],
    device GpuFp2 *partials [[buffer(6)]],
    constant RoundArgs &args [[buffer(7)]],
    uint tid [[thread_position_in_threadgroup]],
    uint tg_id [[threadgroup_position_in_grid]]
) {
    if (tg_id >= args.n_tiles) { return; }
    TermTileDesc desc = tiles[tg_id];
    uint r0 = desc.row % args.half_rows;
    uint r1 = r0 + args.half_rows;
    bool r0_p = r0 < args.paired0;
    bool r1_p = r1 < args.paired0;
    bool r0_live = r0 < args.total_rows;
    bool r1_live = r1 < args.total_rows;

    threadgroup GpuFp2 tg_l[256];
    threadgroup GpuFp2 tg_r[256];
    threadgroup GpuFp2 tg_hi[16];

    if (desc.is_eval == 0u) {
        GpuFp2 acc_l = FP2_ZERO;
        GpuFp2 acc_r = FP2_ZERO;
        for (uint k = tid; k < desc.tile_len; k += 256u) {
            ulong col = ulong(desc.col_start) + ulong(k);
            if (r0_p) {
                acc_l = fp2_add(acc_l, r0_paired[ulong(r0) * ulong(args.width) + col]);
            } else if (r0_live) {
                acc_l.c0 = gl_add(acc_l.c0, read_src_fp(a_buf, h_buf, args.a_rows, args.width, r0, col));
            }
            if (r1_p) {
                acc_r = fp2_add(acc_r, r0_paired[ulong(r1) * ulong(args.width) + col]);
            } else if (r1_live) {
                acc_r.c0 = gl_add(acc_r.c0, read_src_fp(a_buf, h_buf, args.a_rows, args.width, r1, col));
            }
        }
        tg_l[tid] = acc_l;
        tg_r[tid] = acc_r;
    } else {
        uint lo_len = 1u << desc.lo_log;
        uint n_subs = desc.tile_len >> desc.lo_log;
        if (tid < n_subs) {
            tg_hi[tid] = eval_eq_bits(points, desc.pt_offset, desc.hi_log, desc.hi_base + tid);
        }
        GpuFp2 w_tid = FP2_ZERO;
        if (tid < lo_len) {
            w_tid = eval_eq_bits(points, desc.pt_offset + desc.hi_log, desc.lo_log, tid);
        }
        threadgroup_barrier(mem_flags::mem_threadgroup);
        GpuFp2 acc_l = FP2_ZERO;
        GpuFp2 acc_r = FP2_ZERO;
        if (tid < lo_len) {
            for (uint sub = 0u; sub < n_subs; sub++) {
                GpuFp2 hw = tg_hi[sub];
                ulong col = ulong(desc.col_start) + (ulong(sub) << desc.lo_log) + ulong(tid);
                if (r0_p) {
                    acc_l = fp2_add(acc_l, fp2_mul(hw, r0_paired[ulong(r0) * ulong(args.width) + col]));
                } else if (r0_live) {
                    acc_l = fp2_add(acc_l, fp2_mul_base(hw, read_src_fp(a_buf, h_buf, args.a_rows, args.width, r0, col)));
                }
                if (r1_p) {
                    acc_r = fp2_add(acc_r, fp2_mul(hw, r0_paired[ulong(r1) * ulong(args.width) + col]));
                } else if (r1_live) {
                    acc_r = fp2_add(acc_r, fp2_mul_base(hw, read_src_fp(a_buf, h_buf, args.a_rows, args.width, r1, col)));
                }
            }
            if (r0_live) { acc_l = fp2_mul(acc_l, w_tid); }
            if (r1_live) { acc_r = fp2_mul(acc_r, w_tid); }
        }
        tg_l[tid] = acc_l;
        tg_r[tid] = acc_r;
    }

    finish_tile_reduce(
        tg_l, tg_r, tid, tg_id, desc, row_eq[desc.row], args.half_rows,
        !r0_p && r0_live, !r1_p && r1_live, args.one_minus_x0, partials
    );
}

// Rounds >= 2: dense Fp2 rows in msg_buf.
kernel void k_sparse_round_fp2(
    device const GpuFp2 *msg_buf [[buffer(0)]],
    device const TermTileDesc *tiles [[buffer(1)]],
    device const GpuFp2 *points [[buffer(2)]],
    device const GpuFp2 *row_eq [[buffer(3)]],
    device GpuFp2 *partials [[buffer(4)]],
    constant RoundArgs &args [[buffer(5)]],
    uint tid [[thread_position_in_threadgroup]],
    uint tg_id [[threadgroup_position_in_grid]]
) {
    if (tg_id >= args.n_tiles) { return; }
    TermTileDesc desc = tiles[tg_id];
    uint r0 = desc.row % args.half_rows;
    uint r1 = r0 + args.half_rows;
    ulong base0 = ulong(r0) * ulong(args.width);
    ulong base1 = ulong(r1) * ulong(args.width);

    threadgroup GpuFp2 tg_l[256];
    threadgroup GpuFp2 tg_r[256];
    threadgroup GpuFp2 tg_hi[16];

    if (desc.is_eval == 0u) {
        GpuFp2 acc_l = FP2_ZERO;
        GpuFp2 acc_r = FP2_ZERO;
        for (uint k = tid; k < desc.tile_len; k += 256u) {
            ulong col = ulong(desc.col_start) + ulong(k);
            acc_l = fp2_add(acc_l, msg_buf[base0 + col]);
            acc_r = fp2_add(acc_r, msg_buf[base1 + col]);
        }
        tg_l[tid] = acc_l;
        tg_r[tid] = acc_r;
    } else {
        uint lo_len = 1u << desc.lo_log;
        uint n_subs = desc.tile_len >> desc.lo_log;
        if (tid < n_subs) {
            tg_hi[tid] = eval_eq_bits(points, desc.pt_offset, desc.hi_log, desc.hi_base + tid);
        }
        GpuFp2 w_tid = FP2_ZERO;
        if (tid < lo_len) {
            w_tid = eval_eq_bits(points, desc.pt_offset + desc.hi_log, desc.lo_log, tid);
        }
        threadgroup_barrier(mem_flags::mem_threadgroup);
        GpuFp2 acc_l = FP2_ZERO;
        GpuFp2 acc_r = FP2_ZERO;
        if (tid < lo_len) {
            for (uint sub = 0u; sub < n_subs; sub++) {
                GpuFp2 hw = tg_hi[sub];
                ulong col = ulong(desc.col_start) + (ulong(sub) << desc.lo_log) + ulong(tid);
                acc_l = fp2_add(acc_l, fp2_mul(hw, msg_buf[base0 + col]));
                acc_r = fp2_add(acc_r, fp2_mul(hw, msg_buf[base1 + col]));
            }
            acc_l = fp2_mul(acc_l, w_tid);
            acc_r = fp2_mul(acc_r, w_tid);
        }
        tg_l[tid] = acc_l;
        tg_r[tid] = acc_r;
    }

    finish_tile_reduce(
        tg_l, tg_r, tid, tg_id, desc, row_eq[desc.row], args.half_rows,
        false, false, FP2_ONE, partials
    );
}

struct FoldArgs {
    ulong count;
    uint a_rows;
    uint total_rows;
    uint width;
    uint half_rows;
    uint paired0;
    uint pad0;
    GpuFp2 x;
    GpuFp2 one_minus_x;
    GpuFp2 left_base;
    GpuFp2 right_base;
};

// Round 0 fold: materialize only the paired0 rows whose right partner is live.
kernel void k_fold_r0_paired(
    device const ulong *a_buf [[buffer(0)]],
    device const ulong *h_buf [[buffer(1)]],
    device GpuFp2 *r0_paired [[buffer(2)]],
    constant FoldArgs &args [[buffer(3)]],
    uint gid [[thread_position_in_grid]]
) {
    if (ulong(gid) >= args.count) { return; }
    uint row = uint(ulong(gid) / ulong(args.width));
    ulong col = ulong(gid) % ulong(args.width);
    ulong l = read_src_fp(a_buf, h_buf, args.a_rows, args.width, row, col);
    uint right_row = row + args.half_rows;
    ulong r = right_row < args.total_rows
        ? read_src_fp(a_buf, h_buf, args.a_rows, args.width, right_row, col)
        : 0UL;
    ulong diff = gl_sub(r, l);
    GpuFp2 prod = fp2_mul_base(args.x, diff);
    r0_paired[gid] = GpuFp2 { gl_add(l, prod.c0), prod.c1 };
}

// Round 1 fold: materialize half1 = extent/4 Fp2 rows directly into msg_buf,
// algebraically matching `row_fold/dense.rs` with zero division at x0 in {0, 1}.
kernel void k_fold_r1_mixed(
    device const ulong *a_buf [[buffer(0)]],
    device const ulong *h_buf [[buffer(1)]],
    device const GpuFp2 *r0_paired [[buffer(2)]],
    device GpuFp2 *msg_buf [[buffer(3)]],
    constant FoldArgs &args [[buffer(4)]],
    uint gid [[thread_position_in_grid]]
) {
    if (ulong(gid) >= args.count) { return; }
    uint row = uint(ulong(gid) / ulong(args.width));
    ulong col = ulong(gid) % ulong(args.width);
    uint r_row = row + args.half_rows;
    if (r_row < args.paired0) {
        // Both row and r_row live in r0_paired.
        GpuFp2 l = r0_paired[ulong(row) * ulong(args.width) + col];
        GpuFp2 r = r0_paired[ulong(r_row) * ulong(args.width) + col];
        msg_buf[gid] = fp2_add(l, fp2_mul(args.x, fp2_sub(r, l)));
    } else if (row < args.paired0) {
        // Left in r0_paired, right is deferred base-field row scaled by (1 - x0).
        GpuFp2 l = r0_paired[ulong(row) * ulong(args.width) + col];
        ulong r_fp = read_src_fp(a_buf, h_buf, args.a_rows, args.width, r_row, col);
        msg_buf[gid] = fp2_add(fp2_mul(args.one_minus_x, l), fp2_mul_base(args.right_base, r_fp));
    } else {
        // Both rows are deferred base-field rows scaled by (1 - x0).
        ulong l_fp = read_src_fp(a_buf, h_buf, args.a_rows, args.width, row, col);
        ulong r_fp = read_src_fp(a_buf, h_buf, args.a_rows, args.width, r_row, col);
        msg_buf[gid] = fp2_add(fp2_mul_base(args.left_base, l_fp), fp2_mul_base(args.right_base, r_fp));
    }
}

// Rounds >= 2 fold: strictly race-free in-place shrink ([0, count) vs [count, 2*count)).
kernel void k_shrink_fp2(
    device GpuFp2 *msg_buf [[buffer(0)]],
    constant FoldArgs &args [[buffer(1)]],
    uint gid [[thread_position_in_grid]]
) {
    if (ulong(gid) >= args.count) { return; }
    GpuFp2 l = msg_buf[gid];
    GpuFp2 r = msg_buf[ulong(gid) + args.count];
    msg_buf[gid] = fp2_add(l, fp2_mul(args.x, fp2_sub(r, l)));
}
"#;

    #[repr(C)]
    #[derive(Clone, Copy, Default)]
    struct GpuFp2 {
        c0: u64,
        c1: u64,
    }

    impl GpuFp2 {
        #[inline(always)]
        fn from_fp2(v: Fp2) -> Self {
            Self { c0: v.c0.0, c1: v.c1.0 }
        }
        #[inline(always)]
        fn to_fp2(self) -> Fp2 {
            Fp2::new(Fp(self.c0), Fp(self.c1))
        }
    }

    #[repr(C)]
    #[derive(Clone, Copy)]
    struct TermTileDesc {
        coeff: GpuFp2,
        row: u32,
        col_start: u32,
        tile_len: u32,
        is_eval: u32,
        lo_log: u32,
        hi_log: u32,
        hi_base: u32,
        pt_offset: u32,
    }

    #[repr(C)]
    #[derive(Clone, Copy)]
    struct RoundArgs {
        n_tiles: u32,
        a_rows: u32,
        total_rows: u32,
        width: u32,
        half_rows: u32,
        paired0: u32,
        pad0: u32,
        pad1: u32,
        one_minus_x0: GpuFp2,
    }

    #[repr(C)]
    #[derive(Clone, Copy)]
    struct FoldArgs {
        count: u64,
        a_rows: u32,
        total_rows: u32,
        width: u32,
        half_rows: u32,
        paired0: u32,
        pad0: u32,
        x: GpuFp2,
        one_minus_x: GpuFp2,
        left_base: GpuFp2,
        right_base: GpuFp2,
    }

    struct FirstFoldCtx {
        device: Device,
        k_round_r0: ComputePipelineState,
        k_round_r1: ComputePipelineState,
        k_round_fp2: ComputePipelineState,
        k_fold_r0: ComputePipelineState,
        k_fold_r1: ComputePipelineState,
        k_shrink: ComputePipelineState,
    }

    static FF_CTX: OnceLock<Result<FirstFoldCtx, String>> = OnceLock::new();

    // Thread-local command queue so concurrent multi-lane prover threads never
    // serialize on a single command queue.
    thread_local! {
        static TL_QUEUE: RefCell<Option<CommandQueue>> = const { RefCell::new(None) };
    }

    fn ctx() -> Result<&'static FirstFoldCtx, String> {
        FF_CTX
            .get_or_init(|| {
                objc::rc::autoreleasepool(|| {
                    let device = Device::system_default()
                        .ok_or_else(|| "metal_first_fold: no Metal device".to_string())?;
                    let opts = CompileOptions::new();
                    let lib = device
                        .new_library_with_source(FIRST_FOLD_MSL, &opts)
                        .map_err(|e| format!("metal_first_fold compile: {e}"))?;
                    let make = |name: &str| -> Result<ComputePipelineState, String> {
                        let f = lib
                            .get_function(name, None)
                            .map_err(|e| format!("metal_first_fold function {name}: {e}"))?;
                        device
                            .new_compute_pipeline_state_with_function(&f)
                            .map_err(|e| format!("metal_first_fold pipeline {name}: {e}"))
                    };
                    Ok(FirstFoldCtx {
                        k_round_r0: make("k_sparse_round_r0_fp")?,
                        k_round_r1: make("k_sparse_round_r1_mixed")?,
                        k_round_fp2: make("k_sparse_round_fp2")?,
                        k_fold_r0: make("k_fold_r0_paired")?,
                        k_fold_r1: make("k_fold_r1_mixed")?,
                        k_shrink: make("k_shrink_fp2")?,
                        device,
                    })
                })
            })
            .as_ref()
            .map_err(Clone::clone)
    }

    fn thread_queue(c: &FirstFoldCtx) -> Result<CommandQueue, String> {
        TL_QUEUE.with(|cell| {
            let mut slot = cell.borrow_mut();
            if let Some(q) = slot.as_ref() {
                return Ok(q.clone());
            }
            use metal::foreign_types::ForeignType;
            let q = c.device.new_command_queue();
            if q.as_ptr().is_null() {
                return Err("metal_first_fold: failed to create command queue".to_string());
            }
            *slot = Some(q.clone());
            Ok(q)
        })
    }

    fn alloc_shared(device: &Device, bytes: u64) -> Result<Buffer, String> {
        let bytes = bytes.max(16);
        let max_len = device.max_buffer_length();
        if bytes > max_len {
            return Err(format!(
                "metal_first_fold: buffer {bytes} B exceeds device max {max_len} B"
            ));
        }
        use metal::foreign_types::ForeignType;
        let b = device.new_buffer(bytes, MTLResourceOptions::StorageModeShared);
        if b.as_ptr().is_null() {
            return Err(format!(
                "metal_first_fold: failed to allocate shared buffer of {bytes} B"
            ));
        }
        Ok(b)
    }

    fn upload_fp(dst_buf: &Buffer, src: &[Fp]) {
        if src.is_empty() {
            return;
        }
        let dst = unsafe { std::slice::from_raw_parts_mut(dst_buf.contents() as *mut u64, src.len()) };
        let src_u64 = unsafe { std::slice::from_raw_parts(src.as_ptr() as *const u64, src.len()) };
        if src.len() < PAR_COPY_MIN_WORDS {
            dst.copy_from_slice(src_u64);
        } else {
            dst.par_chunks_mut(PAR_COPY_CHUNK_WORDS)
                .zip(src_u64.par_chunks(PAR_COPY_CHUNK_WORDS))
                .for_each(|(d, s)| d.copy_from_slice(s));
        }
    }

    fn upload_slice<T: Copy>(dst_buf: &Buffer, src: &[T]) {
        if src.is_empty() {
            return;
        }
        let dst = unsafe { std::slice::from_raw_parts_mut(dst_buf.contents() as *mut T, src.len()) };
        dst.copy_from_slice(src);
    }

    fn eq_msb(point: &[Fp2], index: usize) -> Fp2 {
        point.iter().enumerate().fold(Fp2::ONE, |acc, (i, &x)| {
            let bit = (index >> (point.len() - i - 1)) & 1;
            acc.mul(if bit == 0 { Fp2::ONE.sub(x) } else { x })
        })
    }

    fn flatten_terms<'a>(
        terms: impl ExactSizeIterator<Item = FoldTerm<'a>>,
    ) -> Result<(Vec<TermTileDesc>, Vec<GpuFp2>), String> {
        let mut descs = Vec::with_capacity(terms.len());
        let mut points = Vec::new();
        for t in terms {
            if !t.len.is_power_of_two() {
                return Err("metal_first_fold: non-power-of-two term length".to_string());
            }
            let term_log = t.len.trailing_zeros();
            let (is_eval, lo_log, hi_log, pt_offset) = match t.point {
                Some(p) => {
                    if p.len() != term_log as usize {
                        return Err("metal_first_fold: point length mismatch".to_string());
                    }
                    let lo = term_log.min(8);
                    let hi = term_log - lo;
                    let off = u32::try_from(points.len())
                        .map_err(|_| "metal_first_fold: points buffer overflow".to_string())?;
                    for &coord in p {
                        points.push(GpuFp2::from_fp2(coord));
                    }
                    (1u32, lo, hi, off)
                }
                None => (0u32, 0u32, 0u32, 0u32),
            };
            let tile_len = t.len.min(FIRST_FOLD_TILE_COLS);
            let n_sub = t.len / tile_len;
            for sub in 0..n_sub {
                let local_off = sub * tile_len;
                let col_start = t
                    .column
                    .checked_add(local_off)
                    .and_then(|v| u32::try_from(v).ok())
                    .ok_or_else(|| "metal_first_fold: column offset overflow".to_string())?;
                descs.push(TermTileDesc {
                    coeff: GpuFp2::from_fp2(t.coefficient),
                    row: u32::try_from(t.row)
                        .map_err(|_| "metal_first_fold: row index overflow".to_string())?,
                    col_start,
                    tile_len: tile_len as u32,
                    is_eval,
                    lo_log,
                    hi_log,
                    hi_base: (local_off >> lo_log) as u32,
                    pt_offset,
                });
            }
        }
        Ok((descs, points))
    }

    #[derive(Clone, Copy)]
    struct PendingFold {
        round: usize,
        half: usize,
        x: Fp2,
    }

    struct MetalState {
        ctx: &'static FirstFoldCtx,
        queue: CommandQueue,
        a_rows: u32,
        total_rows: u32,
        width: u32,
        rounds: usize,
        paired0: u32,
        n_tiles: u32,
        a_buf: Option<Buffer>,
        h_buf: Option<Buffer>,
        r0_paired_buf: Option<Buffer>,
        msg_buf: Option<Buffer>,
        tiles_buf: Buffer,
        points_buf: Buffer,
        row_eq_buf: Buffer,
        partials_buf: Buffer,
        one_minus_x0: Fp2,
        pending_fold: Option<PendingFold>,
        t0: Instant,
        // Must stay LAST: Rust drops struct fields in declaration order, so all
        // Metal buffers are freed before releasing the concurrency slot.
        _permit: FoldGpuPermit<'static>,
    }

    impl MetalState {
        fn encode_pending_fold(
            &mut self,
            enc: &metal::ComputeCommandEncoderRef,
            pf: PendingFold,
        ) -> Result<(), String> {
            let total_elems = (pf.half as u64)
                .checked_mul(self.width as u64)
                .ok_or_else(|| "metal_first_fold: fold element count overflow".to_string())?;
            if total_elems > u32::MAX as u64 {
                return Err("metal_first_fold: fold element count exceeds u32 grid".to_string());
            }
            if pf.round == 0 {
                // Materialize only the `paired0` rows with a live right partner.
                let paired_elems = (self.paired0 as u64)
                    .checked_mul(self.width as u64)
                    .ok_or_else(|| "metal_first_fold: paired0 overflow".to_string())?;
                if paired_elems > u32::MAX as u64 {
                    return Err("metal_first_fold: paired0 exceeds u32 grid".to_string());
                }
                let bytes = paired_elems
                    .checked_mul(16)
                    .ok_or_else(|| "metal_first_fold: paired0 byte overflow".to_string())?;
                let r0_buf = alloc_shared(&self.ctx.device, bytes)?;
                let a_buf = self
                    .a_buf
                    .as_ref()
                    .ok_or_else(|| "metal_first_fold: missing a_buf in round 0".to_string())?;
                let h_buf = self
                    .h_buf
                    .as_ref()
                    .ok_or_else(|| "metal_first_fold: missing h_buf in round 0".to_string())?;
                let one_minus_x0 = Fp2::ONE.sub(pf.x);
                if paired_elems > 0 {
                    let args = FoldArgs {
                        count: paired_elems,
                        a_rows: self.a_rows,
                        total_rows: self.total_rows,
                        width: self.width,
                        half_rows: pf.half as u32,
                        paired0: self.paired0,
                        pad0: 0,
                        x: GpuFp2::from_fp2(pf.x),
                        one_minus_x: GpuFp2::from_fp2(one_minus_x0),
                        left_base: GpuFp2::from_fp2(Fp2::ZERO),
                        right_base: GpuFp2::from_fp2(Fp2::ZERO),
                    };
                    enc.set_compute_pipeline_state(&self.ctx.k_fold_r0);
                    enc.set_buffer(0, Some(a_buf), 0);
                    enc.set_buffer(1, Some(h_buf), 0);
                    enc.set_buffer(2, Some(&r0_buf), 0);
                    enc.set_bytes(
                        3,
                        std::mem::size_of::<FoldArgs>() as u64,
                        &args as *const FoldArgs as *const c_void,
                    );
                    let groups = paired_elems.div_ceil(TG_SIZE);
                    enc.dispatch_thread_groups(MTLSize::new(groups, 1, 1), MTLSize::new(TG_SIZE, 1, 1));
                }
                self.r0_paired_buf = Some(r0_buf);
                self.one_minus_x0 = one_minus_x0;
            } else if pf.round == 1 {
                let bytes = total_elems
                    .checked_mul(16)
                    .ok_or_else(|| "metal_first_fold: msg_buf byte overflow".to_string())?;
                let msg = alloc_shared(&self.ctx.device, bytes)?;
                let a_buf = self
                    .a_buf
                    .as_ref()
                    .ok_or_else(|| "metal_first_fold: missing a_buf in round 1".to_string())?;
                let h_buf = self
                    .h_buf
                    .as_ref()
                    .ok_or_else(|| "metal_first_fold: missing h_buf in round 1".to_string())?;
                let r0_buf = self
                    .r0_paired_buf
                    .as_ref()
                    .ok_or_else(|| "metal_first_fold: missing r0_paired in round 1".to_string())?;
                let one_minus_x = Fp2::ONE.sub(pf.x);
                let left_base = one_minus_x.mul(self.one_minus_x0);
                let right_base = pf.x.mul(self.one_minus_x0);
                let args = FoldArgs {
                    count: total_elems,
                    a_rows: self.a_rows,
                    total_rows: self.total_rows,
                    width: self.width,
                    half_rows: pf.half as u32,
                    paired0: self.paired0,
                    pad0: 0,
                    x: GpuFp2::from_fp2(pf.x),
                    one_minus_x: GpuFp2::from_fp2(one_minus_x),
                    left_base: GpuFp2::from_fp2(left_base),
                    right_base: GpuFp2::from_fp2(right_base),
                };
                enc.set_compute_pipeline_state(&self.ctx.k_fold_r1);
                enc.set_buffer(0, Some(a_buf), 0);
                enc.set_buffer(1, Some(h_buf), 0);
                enc.set_buffer(2, Some(r0_buf), 0);
                enc.set_buffer(3, Some(&msg), 0);
                enc.set_bytes(
                    4,
                    std::mem::size_of::<FoldArgs>() as u64,
                    &args as *const FoldArgs as *const c_void,
                );
                let groups = total_elems.div_ceil(TG_SIZE);
                enc.dispatch_thread_groups(MTLSize::new(groups, 1, 1), MTLSize::new(TG_SIZE, 1, 1));
                self.msg_buf = Some(msg);
            } else {
                let msg = self
                    .msg_buf
                    .as_ref()
                    .ok_or_else(|| "metal_first_fold: missing msg_buf in shrink".to_string())?;
                let args = FoldArgs {
                    count: total_elems,
                    a_rows: self.a_rows,
                    total_rows: self.total_rows,
                    width: self.width,
                    half_rows: pf.half as u32,
                    paired0: self.paired0,
                    pad0: 0,
                    x: GpuFp2::from_fp2(pf.x),
                    one_minus_x: GpuFp2::from_fp2(Fp2::ONE.sub(pf.x)),
                    left_base: GpuFp2::from_fp2(Fp2::ZERO),
                    right_base: GpuFp2::from_fp2(Fp2::ZERO),
                };
                enc.set_compute_pipeline_state(&self.ctx.k_shrink);
                enc.set_buffer(0, Some(msg), 0);
                enc.set_bytes(
                    1,
                    std::mem::size_of::<FoldArgs>() as u64,
                    &args as *const FoldArgs as *const c_void,
                );
                let groups = total_elems.div_ceil(TG_SIZE);
                enc.dispatch_thread_groups(MTLSize::new(groups, 1, 1), MTLSize::new(TG_SIZE, 1, 1));
            }
            Ok(())
        }

        fn run_round(&mut self, prefix: &[Fp2], half: usize) -> Result<[Fp2; 3], String> {
            let round_idx = prefix.len();
            let pending = self.pending_fold.take();
            let drop_r0_inputs_after = matches!(pending, Some(pf) if pf.round == 1);

            if self.n_tiles > 0 {
                // Precompute row prefix weights eq(prefix, row / (2 * half)) on host.
                let tail = 2 * half;
                let row_eqs: Vec<GpuFp2> = (0..self.total_rows as usize)
                    .map(|row| GpuFp2::from_fp2(eq_msb(prefix, row / tail)))
                    .collect();
                upload_slice(&self.row_eq_buf, &row_eqs);
            }

            if pending.is_some() || self.n_tiles > 0 {
                let queue = self.queue.clone();
                objc::rc::autoreleasepool(|| -> Result<(), String> {
                    let cb = queue.new_command_buffer();
                    let enc = cb.new_compute_command_encoder();
                    if let Some(pf) = pending {
                        self.encode_pending_fold(enc, pf)?;
                    }
                    if self.n_tiles > 0 {
                        let args = RoundArgs {
                            n_tiles: self.n_tiles,
                            a_rows: self.a_rows,
                            total_rows: self.total_rows,
                            width: self.width,
                            half_rows: half as u32,
                            paired0: self.paired0,
                            pad0: 0,
                            pad1: 0,
                            one_minus_x0: GpuFp2::from_fp2(self.one_minus_x0),
                        };
                        if round_idx == 0 {
                            let a_buf = self
                                .a_buf
                                .as_ref()
                                .ok_or_else(|| "metal_first_fold: missing a_buf".to_string())?;
                            let h_buf = self
                                .h_buf
                                .as_ref()
                                .ok_or_else(|| "metal_first_fold: missing h_buf".to_string())?;
                            enc.set_compute_pipeline_state(&self.ctx.k_round_r0);
                            enc.set_buffer(0, Some(a_buf), 0);
                            enc.set_buffer(1, Some(h_buf), 0);
                            enc.set_buffer(2, Some(&self.tiles_buf), 0);
                            enc.set_buffer(3, Some(&self.points_buf), 0);
                            enc.set_buffer(4, Some(&self.row_eq_buf), 0);
                            enc.set_buffer(5, Some(&self.partials_buf), 0);
                            enc.set_bytes(
                                6,
                                std::mem::size_of::<RoundArgs>() as u64,
                                &args as *const RoundArgs as *const c_void,
                            );
                        } else if round_idx == 1 {
                            let a_buf = self
                                .a_buf
                                .as_ref()
                                .ok_or_else(|| "metal_first_fold: missing a_buf".to_string())?;
                            let h_buf = self
                                .h_buf
                                .as_ref()
                                .ok_or_else(|| "metal_first_fold: missing h_buf".to_string())?;
                            let r0_buf = self
                                .r0_paired_buf
                                .as_ref()
                                .ok_or_else(|| "metal_first_fold: missing r0_paired".to_string())?;
                            enc.set_compute_pipeline_state(&self.ctx.k_round_r1);
                            enc.set_buffer(0, Some(a_buf), 0);
                            enc.set_buffer(1, Some(h_buf), 0);
                            enc.set_buffer(2, Some(r0_buf), 0);
                            enc.set_buffer(3, Some(&self.tiles_buf), 0);
                            enc.set_buffer(4, Some(&self.points_buf), 0);
                            enc.set_buffer(5, Some(&self.row_eq_buf), 0);
                            enc.set_buffer(6, Some(&self.partials_buf), 0);
                            enc.set_bytes(
                                7,
                                std::mem::size_of::<RoundArgs>() as u64,
                                &args as *const RoundArgs as *const c_void,
                            );
                        } else {
                            let msg = self
                                .msg_buf
                                .as_ref()
                                .ok_or_else(|| "metal_first_fold: missing msg_buf".to_string())?;
                            enc.set_compute_pipeline_state(&self.ctx.k_round_fp2);
                            enc.set_buffer(0, Some(msg), 0);
                            enc.set_buffer(1, Some(&self.tiles_buf), 0);
                            enc.set_buffer(2, Some(&self.points_buf), 0);
                            enc.set_buffer(3, Some(&self.row_eq_buf), 0);
                            enc.set_buffer(4, Some(&self.partials_buf), 0);
                            enc.set_bytes(
                                5,
                                std::mem::size_of::<RoundArgs>() as u64,
                                &args as *const RoundArgs as *const c_void,
                            );
                        }
                        enc.dispatch_thread_groups(
                            MTLSize::new(self.n_tiles as u64, 1, 1),
                            MTLSize::new(TG_SIZE, 1, 1),
                        );
                    }
                    enc.end_encoding();
                    cb.commit();
                    cb.wait_until_completed();
                    if cb.status() != MTLCommandBufferStatus::Completed {
                        return Err(format!(
                            "metal_first_fold: round {round_idx} CB status {:?}",
                            cb.status()
                        ));
                    }
                    Ok(())
                })?;
            }

            // Release Round-0/1 source + paired buffers (~800 MiB on /2) as
            // soon as Round 1's fold into msg_buf has completed.
            if drop_r0_inputs_after {
                self.a_buf = None;
                self.h_buf = None;
                self.r0_paired_buf = None;
            }

            if self.n_tiles == 0 {
                FIRST_FOLD_METAL_ROUNDS.fetch_add(1, Ordering::Relaxed);
                return Ok([Fp2::ZERO; 3]);
            }

            // Deterministic ascending tile-index sum on host.
            let n_words = (self.n_tiles as usize) * 3;
            let raw = unsafe {
                std::slice::from_raw_parts(self.partials_buf.contents() as *const GpuFp2, n_words)
            };
            let mut sum = [Fp2::ZERO; 3];
            for chunk in raw.chunks_exact(3) {
                sum[0] = sum[0].add(chunk[0].to_fp2());
                sum[1] = sum[1].add(chunk[1].to_fp2());
                sum[2] = sum[2].add(chunk[2].to_fp2());
            }
            FIRST_FOLD_METAL_ROUNDS.fetch_add(1, Ordering::Relaxed);
            Ok(sum)
        }

        fn run_finish(mut self) -> Result<Vec<Fp2>, String> {
            if let Some(pf) = self.pending_fold.take() {
                let queue = self.queue.clone();
                objc::rc::autoreleasepool(|| -> Result<(), String> {
                    let cb = queue.new_command_buffer();
                    let enc = cb.new_compute_command_encoder();
                    self.encode_pending_fold(enc, pf)?;
                    enc.end_encoding();
                    cb.commit();
                    cb.wait_until_completed();
                    if cb.status() != MTLCommandBufferStatus::Completed {
                        return Err(format!(
                            "metal_first_fold: final fold CB status {:?}",
                            cb.status()
                        ));
                    }
                    Ok(())
                })?;
            }
            let src_buf = if self.rounds == 1 {
                self.r0_paired_buf
                    .as_ref()
                    .ok_or_else(|| "metal_first_fold: missing r0_paired_buf at finish".to_string())?
            } else {
                self.msg_buf
                    .as_ref()
                    .ok_or_else(|| "metal_first_fold: missing msg_buf at finish".to_string())?
            };
            let w = self.width as usize;
            let raw = unsafe { std::slice::from_raw_parts(src_buf.contents() as *const GpuFp2, w) };
            let mut out = vec![Fp2::ZERO; w];
            for (dst, &src) in out.iter_mut().zip(raw.iter()) {
                *dst = src.to_fp2();
            }
            FIRST_FOLD_METAL_NANOS.fetch_add(
                self.t0.elapsed().as_nanos().min(u64::MAX as u128) as u64,
                Ordering::Relaxed,
            );
            Ok(out)
        }
    }

    enum SessionMode<'a> {
        Metal(Box<MetalState>),
        Cpu(Box<dyn RowFoldSession + 'a>),
        Empty,
    }

    struct HybridFirstFoldSession<'a, 'b> {
        batch: &'a Batch<'b>,
        a_message: &'a [Fp],
        h_message: &'a [Fp],
        extent: usize,
        rounds: usize,
        round_idx: usize,
        challenges: Vec<Fp2>,
        fault: Option<FirstFoldFault>,
        mode: SessionMode<'a>,
    }

    impl<'a, 'b> HybridFirstFoldSession<'a, 'b>
    where
        'b: 'a,
    {
        fn fallback_or_err(
            &mut self,
            site: &str,
            err: String,
        ) -> Result<(), RowFoldBackendError> {
            // Drop GPU buffers immediately before returning or materializing CPU state.
            self.mode = SessionMode::Empty;
            if crate::gpu::required() {
                return Err(RowFoldBackendError(format!(
                    "metal_first_fold ({site}) failed with HL_GPU_REQUIRED=1: {err}"
                )));
            }
            FIRST_FOLD_METAL_FALLBACKS.fetch_add(1, Ordering::Relaxed);
            let cpu = cpu_resume_session(self.batch, self.a_message, self.h_message, &self.challenges)?;
            self.mode = SessionMode::Cpu(cpu);
            Ok(())
        }
    }

    impl<'a, 'b> RowFoldSession for HybridFirstFoldSession<'a, 'b>
    where
        'b: 'a,
    {
        fn round(&mut self, prefix: &[Fp2]) -> Result<[Fp2; 3], RowFoldBackendError> {
            if prefix.len() != self.round_idx || self.round_idx >= self.rounds {
                return Err(RowFoldBackendError(format!(
                    "metal_first_fold: round prefix len {} out of order (expected {}, rounds {})",
                    prefix.len(),
                    self.round_idx,
                    self.rounds
                )));
            }
            let half = self.extent >> (self.round_idx + 1);
            if let SessionMode::Metal(ref mut st) = self.mode {
                let res = if self.fault == Some(FirstFoldFault::Round(self.round_idx)) {
                    Err(format!("injected fault at round {}", self.round_idx))
                } else {
                    st.run_round(prefix, half)
                };
                match res {
                    Ok(q) => return Ok(q),
                    Err(e) => self.fallback_or_err("round", e)?,
                }
            }
            match &mut self.mode {
                SessionMode::Cpu(cpu) => cpu.round(prefix),
                _ => Err(RowFoldBackendError("metal_first_fold: invalid session state".into())),
            }
        }

        fn fold_rows(&mut self, x: Fp2) -> Result<(), RowFoldBackendError> {
            if self.round_idx >= self.rounds {
                return Err(RowFoldBackendError(
                    "metal_first_fold: fold_rows called past final round".into(),
                ));
            }
            let r = self.round_idx;
            let half = self.extent >> (r + 1);
            if let SessionMode::Metal(ref mut st) = self.mode {
                if self.fault == Some(FirstFoldFault::Fold(r)) {
                    self.fallback_or_err("fold_rows", format!("injected fault at fold {r}"))?;
                } else {
                    st.pending_fold = Some(PendingFold { round: r, half, x });
                    self.challenges.push(x);
                    self.round_idx += 1;
                    return Ok(());
                }
            }
            match &mut self.mode {
                SessionMode::Cpu(cpu) => {
                    cpu.fold_rows(x)?;
                    self.challenges.push(x);
                    self.round_idx += 1;
                    Ok(())
                }
                _ => Err(RowFoldBackendError("metal_first_fold: invalid session state".into())),
            }
        }

        fn finish(mut self: Box<Self>) -> Result<Vec<Fp2>, RowFoldBackendError> {
            if self.round_idx != self.rounds {
                return Err(RowFoldBackendError(format!(
                    "metal_first_fold: finish called at round {} of {}",
                    self.round_idx, self.rounds
                )));
            }
            let prev = std::mem::replace(&mut self.mode, SessionMode::Empty);
            match prev {
                SessionMode::Metal(st) => {
                    let res = if self.fault == Some(FirstFoldFault::Finish) {
                        drop(st);
                        Err("injected fault at finish".to_string())
                    } else {
                        st.run_finish()
                    };
                    match res {
                        Ok(msg) => Ok(msg),
                        Err(e) => {
                            if crate::gpu::required() {
                                return Err(RowFoldBackendError(format!(
                                    "metal_first_fold (finish) failed with HL_GPU_REQUIRED=1: {e}"
                                )));
                            }
                            FIRST_FOLD_METAL_FALLBACKS.fetch_add(1, Ordering::Relaxed);
                            let cpu = cpu_resume_session(
                                self.batch,
                                self.a_message,
                                self.h_message,
                                &self.challenges,
                            )?;
                            cpu.finish()
                        }
                    }
                }
                SessionMode::Cpu(cpu) => cpu.finish(),
                SessionMode::Empty => {
                    Err(RowFoldBackendError("metal_first_fold: session already finished".into()))
                }
            }
        }
    }

    fn begin_metal(
        batch: &Batch<'_>,
        a_message: &[Fp],
        h_message: &[Fp],
        fault: Option<FirstFoldFault>,
    ) -> Result<Box<MetalState>, String> {
        let t0 = Instant::now();
        let a_rows = batch.a_rows();
        let h_rows = batch.h_rows();
        let total_rows = batch.total_rows();
        let width = batch.width();
        let extent = batch.extent();
        let rounds = batch.rounds();
        if rounds == 0
            || a_message.len() != a_rows.saturating_mul(width)
            || h_message.len() != h_rows.saturating_mul(width)
            || total_rows > extent
            || extent < 2
        {
            return Err("metal_first_fold: invalid batch/message geometry".to_string());
        }
        let a_rows_u32 =
            u32::try_from(a_rows).map_err(|_| "metal_first_fold: a_rows overflow".to_string())?;
        let total_rows_u32 = u32::try_from(total_rows)
            .map_err(|_| "metal_first_fold: total_rows overflow".to_string())?;
        let width_u32 =
            u32::try_from(width).map_err(|_| "metal_first_fold: width overflow".to_string())?;
        let _extent_u32 =
            u32::try_from(extent).map_err(|_| "metal_first_fold: extent overflow".to_string())?;
        if fault == Some(FirstFoldFault::Begin) {
            return Err("injected fault at begin".to_string());
        }
        let c = ctx()?;
        let queue = thread_queue(c)?;

        let a_bytes = (a_message.len() as u64)
            .checked_mul(8)
            .ok_or_else(|| "metal_first_fold: a_message byte overflow".to_string())?;
        let h_bytes = (h_message.len() as u64)
            .checked_mul(8)
            .ok_or_else(|| "metal_first_fold: h_message byte overflow".to_string())?;
        let (descs, points) = flatten_terms(batch.terms_iter())?;
        let n_tiles = u32::try_from(descs.len())
            .map_err(|_| "metal_first_fold: tile count overflow".to_string())?;

        // Cap concurrent 1,315 MiB shared Metal fold sessions across multi-lane
        // serving (HL_B6B_FIRST_FOLD_SLOTS, default 1, clamped 1..=6). Waiting
        // lanes hold zero Metal buffers until admitted.
        let permit = FoldSlotGate::global().acquire();

        let a_buf = alloc_shared(&c.device, a_bytes)?;
        let h_buf = alloc_shared(&c.device, h_bytes)?;
        upload_fp(&a_buf, a_message);
        upload_fp(&h_buf, h_message);
        let tiles_buf = alloc_shared(
            &c.device,
            (descs.len() as u64) * (std::mem::size_of::<TermTileDesc>() as u64),
        )?;
        upload_slice(&tiles_buf, &descs);
        let points_buf = alloc_shared(&c.device, (points.len() as u64) * 16)?;
        upload_slice(&points_buf, &points);
        let row_eq_buf = alloc_shared(&c.device, (total_rows as u64) * 16)?;
        let partials_buf = alloc_shared(&c.device, (n_tiles as u64) * 3 * 16)?;

        let half0 = extent / 2;
        let paired0 = total_rows.saturating_sub(half0) as u32;
        FIRST_FOLD_METAL_CALLS.fetch_add(1, Ordering::Relaxed);

        Ok(Box::new(MetalState {
            ctx: c,
            queue,
            a_rows: a_rows_u32,
            total_rows: total_rows_u32,
            width: width_u32,
            rounds,
            paired0,
            n_tiles,
            a_buf: Some(a_buf),
            h_buf: Some(h_buf),
            r0_paired_buf: None,
            msg_buf: None,
            tiles_buf,
            points_buf,
            row_eq_buf,
            partials_buf,
            one_minus_x0: Fp2::ONE,
            pending_fold: None,
            t0,
            _permit: permit,
        }))
    }

    impl RowFoldBackend for MetalFirstFoldBackend {
        fn begin<'a, 'b>(
            &self,
            batch: &'a Batch<'b>,
            a_message: &'a [Fp],
            h_message: &'a [Fp],
        ) -> Result<Box<dyn RowFoldSession + 'a>, RowFoldBackendError>
        where
            'b: 'a,
        {
            match begin_metal(batch, a_message, h_message, self.fault) {
                Ok(st) => Ok(Box::new(HybridFirstFoldSession {
                    batch,
                    a_message,
                    h_message,
                    extent: batch.extent(),
                    rounds: batch.rounds(),
                    round_idx: 0,
                    challenges: Vec::with_capacity(batch.rounds()),
                    fault: self.fault,
                    mode: SessionMode::Metal(st),
                })),
                Err(dev_err) => {
                    if crate::gpu::required() {
                        return Err(RowFoldBackendError(format!(
                            "metal_first_fold (begin) failed with HL_GPU_REQUIRED=1: {dev_err}"
                        )));
                    }
                    FIRST_FOLD_METAL_FALLBACKS.fetch_add(1, Ordering::Relaxed);
                    CpuRowFoldBackend.begin(batch, a_message, h_message)
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn selector_respects_feature_and_env_discipline() {
        assert_eq!(
            select_first_fold_mode_from_parts(false, false, false, None).unwrap(),
            FirstFoldBackendMode::Cpu
        );
        assert_eq!(
            select_first_fold_mode_from_parts(false, true, true, None).unwrap(),
            FirstFoldBackendMode::Cpu
        );
        assert!(select_first_fold_mode_from_parts(false, true, false, Some("metal")).is_err());
        assert_eq!(
            select_first_fold_mode_from_parts(true, false, false, None).unwrap(),
            FirstFoldBackendMode::Cpu
        );
        assert_eq!(
            select_first_fold_mode_from_parts(true, true, false, None).unwrap(),
            FirstFoldBackendMode::Metal
        );
        assert_eq!(
            select_first_fold_mode_from_parts(true, true, true, Some("cpu")).unwrap(),
            FirstFoldBackendMode::Cpu
        );
        assert_eq!(
            select_first_fold_mode_from_parts(true, false, false, Some("metal")).unwrap(),
            FirstFoldBackendMode::Cpu
        );
        assert!(select_first_fold_mode_from_parts(true, false, true, Some("metal")).is_err());
        assert!(select_first_fold_mode_from_parts(true, true, false, Some("bogus")).is_err());
        // CUDA target selector cases:
        assert_eq!(
            select_first_fold_mode_for_target(false, true, true, false, None).unwrap(),
            FirstFoldBackendMode::Cuda
        );
        assert_eq!(
            select_first_fold_mode_for_target(false, true, true, false, Some("cuda")).unwrap(),
            FirstFoldBackendMode::Cuda
        );
        assert_eq!(
            select_first_fold_mode_for_target(false, true, true, false, Some("gpu")).unwrap(),
            FirstFoldBackendMode::Cuda
        );
        assert_eq!(
            select_first_fold_mode_for_target(false, true, false, false, None).unwrap(),
            FirstFoldBackendMode::Cpu
        );
        assert_eq!(
            select_first_fold_mode_for_target(false, true, false, false, Some("cuda")).unwrap(),
            FirstFoldBackendMode::Cpu
        );
        assert!(select_first_fold_mode_for_target(false, true, false, true, None).is_err());
        assert!(select_first_fold_mode_for_target(false, true, false, true, Some("cuda")).is_err());
        assert!(select_first_fold_mode_for_target(false, false, true, false, Some("cuda")).is_err());
        assert_eq!(
            select_first_fold_mode_for_target(false, true, true, true, Some("cpu")).unwrap(),
            FirstFoldBackendMode::Cpu
        );
    }

    #[test]
    fn fold_slot_gate_caps_concurrency_and_releases_after_drop_and_panic() {
        assert_eq!(parse_first_fold_slots(None), 1);
        assert_eq!(parse_first_fold_slots(Some("")), 1);
        assert_eq!(parse_first_fold_slots(Some("0")), 1);
        assert_eq!(parse_first_fold_slots(Some("1")), 1);
        assert_eq!(parse_first_fold_slots(Some(" 3 ")), 3);
        assert_eq!(parse_first_fold_slots(Some("6")), 6);
        assert_eq!(parse_first_fold_slots(Some("99")), 6);
        assert_eq!(parse_first_fold_slots(Some("bogus")), 1);

        for limit in [1usize, 2usize] {
            let gate = FoldSlotGate::new(limit);
            let cur = std::sync::atomic::AtomicUsize::new(0);
            let peak = std::sync::atomic::AtomicUsize::new(0);
            std::thread::scope(|s| {
                for _ in 0..6 {
                    s.spawn(|| {
                        let _p = gate.acquire();
                        let now = cur.fetch_add(1, Ordering::SeqCst) + 1;
                        peak.fetch_max(now, Ordering::SeqCst);
                        std::thread::sleep(std::time::Duration::from_millis(5));
                        cur.fetch_sub(1, Ordering::SeqCst);
                    });
                }
            });
            assert!(peak.load(Ordering::SeqCst) <= limit);
            assert_eq!(*gate.in_flight.lock().unwrap(), 0);
        }

        // Verify drop order (earlier field drops before _permit releases slot)
        // and clean slot release even if a holder panics.
        let gate = FoldSlotGate::new(1);
        let buffer_freed = std::sync::atomic::AtomicBool::new(false);
        struct DummyBuf<'a>(&'a std::sync::atomic::AtomicBool);
        impl Drop for DummyBuf<'_> {
            fn drop(&mut self) {
                self.0.store(true, Ordering::SeqCst);
            }
        }
        struct Ordered<'a> {
            _buf: DummyBuf<'a>,
            _permit: FoldGpuPermit<'a>,
        }
        let panicked = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            let _holder = Ordered {
                _buf: DummyBuf(&buffer_freed),
                _permit: gate.acquire(),
            };
            panic!("simulated fold failure");
        }));
        assert!(panicked.is_err());
        assert!(buffer_freed.load(Ordering::SeqCst));
        assert_eq!(*gate.in_flight.lock().unwrap(), 0);
        let _next = gate.acquire();
        assert_eq!(*gate.in_flight.lock().unwrap(), 1);
        drop(_next);
        assert_eq!(*gate.in_flight.lock().unwrap(), 0);
    }

    #[cfg(all(feature = "gpu-metal", not(feature = "gpu-cuda")))]
    mod metal_tests {
        use super::*;
        use crate::field::{Fp2, P};
        use zk60_b6b_opening_dev::{
            row_fold::{prove, prove_with, Channel, FoldError, PadPolicy, Published, Roots, Source},
            EvalSite, Layout, LogicalPart, RowUnion,
        };

        struct TestChannel(u64);

        impl Channel for TestChannel {
            fn absorb(&mut self, label: &[u8], words: &[u8]) {
                for &b in label.iter().chain(words.iter()) {
                    self.0 = self.0.wrapping_mul(0x9E37_79B9_7F4A_7C15).wrapping_add(u64::from(b) + 1);
                }
            }
            fn draw(&mut self) -> Fp2 {
                self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
                let c0 = Fp::new(self.0);
                self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
                let c1 = Fp::new(self.0);
                Fp2::new(c0, c1)
            }
        }

        struct FixedFirstRoundChannel {
            inner: TestChannel,
            draws: usize,
            x0: Fp2,
        }

        impl Channel for FixedFirstRoundChannel {
            fn absorb(&mut self, label: &[u8], words: &[u8]) {
                self.inner.absorb(label, words);
            }
            fn draw(&mut self) -> Fp2 {
                let idx = self.draws;
                self.draws += 1;
                if idx == 1 {
                    self.x0
                } else {
                    self.inner.draw()
                }
            }
        }

        fn fp(x: u64) -> Fp {
            Fp::new(x)
        }

        fn fp2(a: u64, b: u64) -> Fp2 {
            Fp2::new(fp(a), fp(b))
        }

        fn next_u64(st: &mut u64) -> u64 {
            *st ^= *st << 13;
            *st ^= *st >> 7;
            *st ^= *st << 17;
            *st
        }

        fn build_synthetic_case(
            width_log: u32,
            a_msg_words: usize,
            h_msg_words: usize,
            seed: u64,
        ) -> (
            RowUnion,
            Vec<Fp>,
            Vec<Fp>,
            Vec<Fp>,
            Vec<Fp>,
            Vec<Fp2>,
            PadPolicy,
            Roots,
            Vec<zk60_b6b_opening_dev::Claim>,
            Vec<zk60_b6b_opening_dev::Claim>,
            Vec<Fp2>,
            Vec<Fp2>,
        ) {
            let la = Layout::new(width_log, a_msg_words, 3).unwrap();
            let lh = Layout::new(width_log, h_msg_words, 2).unwrap();
            let union = RowUnion::new(la, lh).unwrap();
            let width = 1usize << width_log;
            let mut st = seed | 1;
            let gen_words = |n: usize, st: &mut u64| -> Vec<Fp> {
                (0..n)
                    .map(|i| match i % 17 {
                        0 => Fp::ZERO,
                        1 => Fp::ONE,
                        2 => Fp(P - 1),
                        3 => Fp(P - 2),
                        _ => fp(next_u64(st)),
                    })
                    .collect()
            };
            let a_raw = gen_words(a_msg_words, &mut st);
            let h_raw = gen_words(h_msg_words, &mut st);
            let a_masks = [[fp(11), fp(13)], [fp(17), fp(19)], [Fp(P - 1), fp(23)]];
            let h_masks = [[fp(29), fp(31)], [Fp::ZERO, fp(37)]];
            let a_message = la.pack_owned(a_raw, &a_masks, || fp(next_u64(&mut st))).unwrap();
            let h_message = lh.pack_owned(h_raw, &h_masks, || fp(next_u64(&mut st))).unwrap();

            let pad = 7usize.min(width / 2).max(1);
            let policy = PadPolicy {
                words_per_row: pad,
                sample_count: pad.min(3),
            };
            let a_pads = gen_words(la.rows() * pad, &mut st);
            let h_pads = gen_words(lh.rows() * pad, &mut st);
            let extent = (la.rows() + lh.rows()).next_power_of_two();
            let k = extent.trailing_zeros() as usize;
            let mask: Vec<Fp2> = (0..(1 + 2 * k))
                .map(|i| fp2(101 + i as u64 * 17, 203 + i as u64 * 29))
                .collect();

            let pt_full: Vec<Fp2> = (0..width_log as usize)
                .map(|i| fp2(5 + i as u64 * 11, 9 + i as u64 * 13))
                .collect();
            let pt_small: Vec<Fp2> = (0..3usize)
                .map(|i| fp2(41 + i as u64 * 7, 53 + i as u64 * 19))
                .collect();
            let a_p0 = [LogicalPart {
                offset: 0,
                log: width_log.min(a_msg_words.trailing_zeros()),
                coefficient: fp2(3, 5),
                point: Some(&pt_full[..(width_log.min(a_msg_words.trailing_zeros())) as usize]),
            }];
            let a_p1_log = width_log.saturating_sub(1).max(3).min(width_log);
            let a_p1_off = (1usize << a_p1_log).min(a_msg_words.saturating_sub(1 << a_p1_log));
            let a_p1 = [LogicalPart {
                offset: a_p1_off,
                log: a_p1_log,
                coefficient: fp2(7, 11),
                point: Some(&pt_full[..a_p1_log as usize]),
            }];
            let a_p2 = [LogicalPart {
                offset: 8.min(a_msg_words - 8),
                log: 3,
                coefficient: fp2(13, 17),
                point: Some(&pt_small),
            }];
            let a_claims = la
                .eval_claims(&[
                    EvalSite { ordinal: 0, parts: &a_p0, mask_coefficient: fp2(2, 3) },
                    EvalSite { ordinal: 1, parts: &a_p1, mask_coefficient: fp2(5, 7) },
                    EvalSite { ordinal: 2, parts: &a_p2, mask_coefficient: fp2(11, 13) },
                ])
                .unwrap();

            let h_p0_log = width_log.min(h_msg_words.trailing_zeros());
            let h_p0 = [LogicalPart {
                offset: 0,
                log: h_p0_log,
                coefficient: fp2(19, 23),
                point: Some(&pt_full[..h_p0_log as usize]),
            }];
            let h_p1 = [LogicalPart {
                offset: 0,
                log: 3,
                coefficient: fp2(29, 31),
                point: Some(&pt_small),
            }];
            let mut h_claims = lh
                .eval_claims(&[
                    EvalSite { ordinal: 0, parts: &h_p0, mask_coefficient: fp2(17, 19) },
                    EvalSite { ordinal: 1, parts: &h_p1, mask_coefficient: fp2(23, 29) },
                ])
                .unwrap();
            let sum_parts = [
                LogicalPart { offset: 0, log: 3, coefficient: Fp2::ONE, point: None },
                LogicalPart { offset: 0, log: 3, coefficient: Fp2::ONE.neg(), point: None },
            ];
            h_claims.push(lh.data_claim(&sum_parts, false).unwrap());

            let a_vals: Vec<Fp2> = a_claims.iter().map(|c| c.evaluate(&a_message).unwrap()).collect();
            let h_vals: Vec<Fp2> = h_claims.iter().map(|c| c.evaluate(&h_message).unwrap()).collect();
            let roots = Roots { a: [1u8; 32], h: [2u8; 32], mask: [2u8; 32] };
            (union, a_message, h_message, a_pads, h_pads, mask, policy, roots, a_claims, h_claims, a_vals, h_vals)
        }

        #[test]
        fn metal_first_fold_matches_cpu_across_shapes_boundaries_and_fault_points() {
            let _guard = FIRST_FOLD_STATS_LOCK.lock().unwrap_or_else(|e| e.into_inner());
            reset_first_fold_metal_stats();

            // Cover k=1 (1+1=2), k=2 partial (2+1=3), k=2 exact pow2 (2+2=4),
            // k=3 partial (3+3=6), k=3 exact pow2 (4+4=8), k=4 wide > 4096 cols (5+6=11).
            let cases = [
                (6u32, 48usize, 48usize, 11u64),          // 1+1=2 rows (k=1)
                (6u32, 96usize, 48usize, 22u64),          // 2+1=3 rows (k=2, paired0=1)
                (6u32, 96usize, 96usize, 25u64),          // 2+2=4 rows (k=2, paired0=2 == half0)
                (9u32, 1500usize, 1500usize, 33u64),      // 3+3=6 rows (k=3, paired0=2)
                (9u32, 2000usize, 2000usize, 37u64),      // 4+4=8 rows (k=3, paired0=4 == half0)
                (13u32, 40_000usize, 48_000usize, 44u64), // 5+6=11 rows (k=4, paired0=3, > 4096 cols)
            ];

            for (width_log, am, hm, seed) in cases {
                let (union, a_msg, h_msg, a_pads, h_pads, mask, policy, roots, a_claims, h_claims, a_vals, h_vals) =
                    build_synthetic_case(width_log, am, hm, seed);
                let a_pub: Vec<Published<'_>> = a_claims
                    .iter()
                    .zip(&a_vals)
                    .enumerate()
                    .map(|(i, (claim, &value))| Published { claim, value, weight: fp2(3 + i as u64, 7) })
                    .collect();
                let h_pub: Vec<Published<'_>> = h_claims
                    .iter()
                    .zip(&h_vals)
                    .enumerate()
                    .map(|(i, (claim, &value))| Published { claim, value, weight: fp2(11 + i as u64, 13) })
                    .collect();
                let batch = Batch::new(union, &a_pub, &h_pub).unwrap();
                let src = Source {
                    a_message: &a_msg,
                    h_message: &h_msg,
                    a_pads: &a_pads,
                    h_pads: &h_pads,
                };

                let mut tr_cpu = TestChannel(seed);
                let (pf_cpu, pend_cpu, folded_cpu) =
                    prove(&batch, policy, src, roots, &mask, &mut tr_cpu).unwrap();

                let mut tr_mtl = TestChannel(seed);
                let _req = crate::gpu::RequiredGuard::set(Some(true));
                let (pf_mtl, pend_mtl, folded_mtl) = prove_with(
                    &batch,
                    policy,
                    src,
                    roots,
                    &mask,
                    &mut tr_mtl,
                    &MetalFirstFoldBackend::new(),
                )
                .unwrap();
                drop(_req);

                assert_eq!(pf_mtl, pf_cpu, "proof mismatch width_log={width_log}");
                assert_eq!(pend_mtl, pend_cpu, "pending mismatch width_log={width_log}");
                assert_eq!(folded_mtl.message, folded_cpu.message, "folded message mismatch width_log={width_log}");
                assert_eq!(folded_mtl.pads, folded_cpu.pads, "folded pads mismatch width_log={width_log}");
                assert_eq!(tr_mtl.0, tr_cpu.0, "transcript state mismatch width_log={width_log}");

                // Boundary x0 = 0 and x0 = 1 (zero-division freedom).
                for x0 in [Fp2::ZERO, Fp2::ONE] {
                    let mut ch_cpu = FixedFirstRoundChannel { inner: TestChannel(seed ^ 99), draws: 0, x0 };
                    let (p0, d0, f0) = prove(&batch, policy, src, roots, &mask, &mut ch_cpu).unwrap();
                    let mut ch_mtl = FixedFirstRoundChannel { inner: TestChannel(seed ^ 99), draws: 0, x0 };
                    let _req = crate::gpu::RequiredGuard::set(Some(true));
                    let (p1, d1, f1) = prove_with(
                        &batch,
                        policy,
                        src,
                        roots,
                        &mask,
                        &mut ch_mtl,
                        &MetalFirstFoldBackend::new(),
                    )
                    .unwrap();
                    drop(_req);
                    assert_eq!(p1, p0, "x0={x0:?} proof mismatch");
                    assert_eq!(d1, d0, "x0={x0:?} pending mismatch");
                    assert_eq!(f1.message, f0.message, "x0={x0:?} folded message mismatch");
                    assert_eq!(f1.pads, f0.pads, "x0={x0:?} folded pads mismatch");
                }

                // Non-canonical raw source word must return FoldError::NonCanonical
                // without mutating the transcript.
                let mut bad_a = a_msg.clone();
                let bad_a_last = bad_a.len() - 1;
                bad_a[bad_a_last] = Fp(P);
                let bad_src = Source { a_message: &bad_a, ..src };
                let mut tr_bad = TestChannel(seed);
                let err_mtl = prove_with(
                    &batch,
                    policy,
                    bad_src,
                    roots,
                    &mask,
                    &mut tr_bad,
                    &MetalFirstFoldBackend::new(),
                )
                .err()
                .unwrap();
                assert_eq!(err_mtl, FoldError::NonCanonical);
                assert_eq!(tr_bad.0, seed, "transcript mutated on NonCanonical refusal");
            }

            let st = first_fold_metal_stats();
            assert_eq!(st.calls, (cases.len() * 3) as u64);
            assert_eq!(st.fallbacks, 0);

            // Fault injection across Begin, Round(0..3), Fold(0..3), Finish on the k=4 case.
            let (union, a_msg, h_msg, a_pads, h_pads, mask, policy, roots, a_claims, h_claims, a_vals, h_vals) =
                build_synthetic_case(13, 40_000, 48_000, 77);
            let a_pub: Vec<Published<'_>> = a_claims
                .iter()
                .zip(&a_vals)
                .enumerate()
                .map(|(i, (claim, &value))| Published { claim, value, weight: fp2(3 + i as u64, 7) })
                .collect();
            let h_pub: Vec<Published<'_>> = h_claims
                .iter()
                .zip(&h_vals)
                .enumerate()
                .map(|(i, (claim, &value))| Published { claim, value, weight: fp2(11 + i as u64, 13) })
                .collect();
            let batch = Batch::new(union, &a_pub, &h_pub).unwrap();
            let src = Source { a_message: &a_msg, h_message: &h_msg, a_pads: &a_pads, h_pads: &h_pads };
            let mut tr_ref = TestChannel(77);
            let (pf_ref, pend_ref, folded_ref) = prove(&batch, policy, src, roots, &mask, &mut tr_ref).unwrap();

            for fault in [
                FirstFoldFault::Begin,
                FirstFoldFault::Round(0),
                FirstFoldFault::Fold(0),
                FirstFoldFault::Round(1),
                FirstFoldFault::Fold(1),
                FirstFoldFault::Round(2),
                FirstFoldFault::Fold(2),
                FirstFoldFault::Round(3),
                FirstFoldFault::Fold(3),
                FirstFoldFault::Finish,
            ] {
                // HL_GPU_REQUIRED=0: falls back cleanly and produces byte-identical outputs.
                let _req0 = crate::gpu::RequiredGuard::set(Some(false));
                let fb_before = first_fold_metal_stats().fallbacks;
                let mut tr_fb = TestChannel(77);
                let (pf_fb, pend_fb, folded_fb) = prove_with(
                    &batch,
                    policy,
                    src,
                    roots,
                    &mask,
                    &mut tr_fb,
                    &MetalFirstFoldBackend::with_fault(fault),
                )
                .unwrap();
                assert_eq!(first_fold_metal_stats().fallbacks, fb_before + 1, "expected fallback for {fault:?}");
                assert_eq!(pf_fb, pf_ref, "fallback proof mismatch {fault:?}");
                assert_eq!(pend_fb, pend_ref, "fallback pending mismatch {fault:?}");
                assert_eq!(folded_fb.message, folded_ref.message, "fallback message mismatch {fault:?}");
                assert_eq!(folded_fb.pads, folded_ref.pads, "fallback pads mismatch {fault:?}");
                assert_eq!(tr_fb.0, tr_ref.0, "fallback transcript mismatch {fault:?}");
                drop(_req0);

                // HL_GPU_REQUIRED=1: fails closed with FoldError::Backend.
                let _req1 = crate::gpu::RequiredGuard::set(Some(true));
                let mut tr_req = TestChannel(77);
                let err = prove_with(
                    &batch,
                    policy,
                    src,
                    roots,
                    &mask,
                    &mut tr_req,
                    &MetalFirstFoldBackend::with_fault(fault),
                )
                .err()
                .unwrap();
                assert_eq!(err, FoldError::Backend, "expected Backend refusal for {fault:?}");
                drop(_req1);
            }
        }
    }
}
