//! Standalone wide-row forward NTT backend for the unregistered public-content
//! development profile `w16b6b-dev-only`.
//!
//! Contract (Sol handoff 2026-11-29T18:39:08Z):
//! - Prover-only trait [`WideRowEncoder::forward_rows`], called from
//!   `row_fold/native.rs::Oracle::commit` immediately before `ntt.forward`.
//! - Input: checked row-major `&mut [Fp]` of physical base-field lanes, each
//!   `N = 1 << row_log` canonical Goldilocks words, already zero-padded and
//!   coset-scaled as coefficients of `D(z) + (z^width - 1) P(z)`.
//! - Output: replaces `coeff_rows` in place with `ntt.forward`'s natural-order
//!   evaluations (no inverse pass, no second coset, no extension
//!   reinterpretation, no column transposition).
//! - Isolation: self-contained Metal device/queue/pipeline/twiddle cache with
//!   bounded scratch chunks (default 256 MiB per buffer = 512 MiB max scratch).
//!   Touches zero lines of `src/gpu/metal.rs` and leaves every installed
//!   profile's NTT limit, pool, and dispatch completely untouched.
//! - Failure semantics: an explicit Metal error returns `Err(WideEncodeError)`
//!   and fails that run; callers must never re-run a partially overwritten
//!   slice on CPU. The default path and independent verifier stay CPU.
//! - Confidentiality / hygiene: receives no coins, salts, tree keys, or
//!   transcript, and never logs buffer contents.

use crate::field::Fp;
use crate::ntt::NttTables;
use std::fmt;
use std::sync::atomic::{AtomicU64, Ordering};

/// Maximum transform log supported by the two-pass `TILE_LOG = 11` Metal
/// kernels (`G = row_log - 11` must lie in `1..=11`, so `row_log <= 22`).
pub const MAX_WIDE_ROW_LOG: u32 = 22;

/// Default maximum bytes per temporary device scratch buffer (256 MiB).
/// Two buffers (`src`, `dst`) are held, bounding temporary GPU scratch to
/// 512 MiB regardless of row count (`A` = 36 rows @ 16 MiB, `H` = 42 rows @
/// 16 MiB, `W2` = 68 rows @ 8 MiB or 2 MiB).
pub const DEFAULT_MAX_CHUNK_BYTES: usize = 256 << 20;

/// Explicit error returned by [`WideRowEncoder::forward_rows`].
///
/// Callers must propagate this error and abort the run rather than retrying a
/// partially overwritten slice on CPU.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WideEncodeError(pub String);

impl WideEncodeError {
    pub fn new(msg: impl Into<String>) -> Self {
        Self(msg.into())
    }
}

impl fmt::Display for WideEncodeError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.0)
    }
}

impl std::error::Error for WideEncodeError {}

/// Prover-only wide-row forward NTT hook matching Sol's `Oracle::commit`
/// boundary.
pub trait WideRowEncoder {
    fn forward_rows(
        &self,
        coeff_rows: &mut [Fp],
        row_log: u32,
        ntt: &NttTables,
    ) -> Result<(), WideEncodeError>;
}

/// Exact CPU reference encoder (`ntt.forward` per row).
#[derive(Clone, Copy, Debug)]
pub struct CpuWideRowEncoder {
    /// When true, encodes independent rows in parallel with Rayon.
    /// Each row runs the exact same `ntt.forward` and produces identical words.
    pub parallel: bool,
}

impl Default for CpuWideRowEncoder {
    fn default() -> Self {
        Self { parallel: false }
    }
}

impl CpuWideRowEncoder {
    pub const fn sequential() -> Self {
        Self { parallel: false }
    }

    pub const fn parallel() -> Self {
        Self { parallel: true }
    }
}

fn validate_shape(
    coeff_rows: &[Fp],
    row_log: u32,
    ntt: &NttTables,
    max_log_supported: u32,
) -> Result<(usize, usize), WideEncodeError> {
    if row_log > max_log_supported {
        return Err(WideEncodeError::new(format!(
            "wide forward_rows: row_log {row_log} exceeds maximum {max_log_supported}"
        )));
    }
    if row_log > ntt.max_log {
        return Err(WideEncodeError::new(format!(
            "wide forward_rows: row_log {row_log} exceeds NttTables::max_log {}",
            ntt.max_log
        )));
    }
    let row_len = 1usize
        .checked_shl(row_log)
        .ok_or_else(|| WideEncodeError::new(format!("wide forward_rows: row_log {row_log} overflow")))?;
    if coeff_rows.len() % row_len != 0 {
        return Err(WideEncodeError::new(format!(
            "wide forward_rows: slice length {} is not a multiple of 2^{row_log} ({row_len})",
            coeff_rows.len()
        )));
    }
    Ok((coeff_rows.len() / row_len, row_len))
}

impl WideRowEncoder for CpuWideRowEncoder {
    fn forward_rows(
        &self,
        coeff_rows: &mut [Fp],
        row_log: u32,
        ntt: &NttTables,
    ) -> Result<(), WideEncodeError> {
        let (rows, row_len) = validate_shape(coeff_rows, row_log, ntt, 31)?;
        if rows == 0 || row_log == 0 {
            return Ok(());
        }
        let tile_words = if self.parallel {
            row_len
        } else {
            coeff_rows.len().max(row_len)
        };
        zkp_core::kernel::launch_tiles(coeff_rows, tile_words, |_, rows| {
            for row in rows.chunks_exact_mut(row_len) {
                ntt.forward(row);
            }
        });
        Ok(())
    }
}

/// Process-wide dispatch counters for `MetalWideRowEncoder` (separate from
/// `src/gpu/metal.rs` installed-profile counters).
static WIDE_METAL_CALLS: AtomicU64 = AtomicU64::new(0);
static WIDE_METAL_ROWS: AtomicU64 = AtomicU64::new(0);
static WIDE_METAL_WORDS: AtomicU64 = AtomicU64::new(0);
static WIDE_METAL_NS: AtomicU64 = AtomicU64::new(0);
static WIDE_METAL_CHUNKS: AtomicU64 = AtomicU64::new(0);
static WIDE_METAL_FALLBACKS: AtomicU64 = AtomicU64::new(0);

/// Returns `(calls, chunks, rows, words, secs)` executed by
/// [`MetalWideRowEncoder`].
pub fn metal_wide_stats() -> (u64, u64, u64, u64, f64) {
    (
        WIDE_METAL_CALLS.load(Ordering::Relaxed),
        WIDE_METAL_CHUNKS.load(Ordering::Relaxed),
        WIDE_METAL_ROWS.load(Ordering::Relaxed),
        WIDE_METAL_WORDS.load(Ordering::Relaxed),
        WIDE_METAL_NS.load(Ordering::Relaxed) as f64 * 1e-9,
    )
}

/// Number of chunk-atomic CPU fallbacks taken after a declined/failed Metal
/// wide-row call (only possible when `HL_GPU_REQUIRED != 1`).
pub fn metal_wide_fallbacks() -> u64 {
    WIDE_METAL_FALLBACKS.load(Ordering::Relaxed)
}

/// Reset process-wide wide-row Metal counters (useful for per-test checks).
pub fn reset_metal_wide_stats() {
    WIDE_METAL_CALLS.store(0, Ordering::Relaxed);
    WIDE_METAL_CHUNKS.store(0, Ordering::Relaxed);
    WIDE_METAL_ROWS.store(0, Ordering::Relaxed);
    WIDE_METAL_WORDS.store(0, Ordering::Relaxed);
    WIDE_METAL_NS.store(0, Ordering::Relaxed);
    WIDE_METAL_FALLBACKS.store(0, Ordering::Relaxed);
}

/// Process-wide dispatch counters for `CudaWideRowEncoder`.
static WIDE_CUDA_CALLS: AtomicU64 = AtomicU64::new(0);
static WIDE_CUDA_ROWS: AtomicU64 = AtomicU64::new(0);
static WIDE_CUDA_WORDS: AtomicU64 = AtomicU64::new(0);
static WIDE_CUDA_NS: AtomicU64 = AtomicU64::new(0);
static WIDE_CUDA_CHUNKS: AtomicU64 = AtomicU64::new(0);
static WIDE_CUDA_FALLBACKS: AtomicU64 = AtomicU64::new(0);

/// Returns `(calls, chunks, rows, words, secs)` executed by [`CudaWideRowEncoder`].
pub fn cuda_wide_stats() -> (u64, u64, u64, u64, f64) {
    (
        WIDE_CUDA_CALLS.load(Ordering::Relaxed),
        WIDE_CUDA_CHUNKS.load(Ordering::Relaxed),
        WIDE_CUDA_ROWS.load(Ordering::Relaxed),
        WIDE_CUDA_WORDS.load(Ordering::Relaxed),
        WIDE_CUDA_NS.load(Ordering::Relaxed) as f64 * 1e-9,
    )
}

/// Number of chunk-atomic CPU fallbacks taken after a declined/failed CUDA wide-row call.
pub fn cuda_wide_fallbacks() -> u64 {
    WIDE_CUDA_FALLBACKS.load(Ordering::Relaxed)
}

/// Reset process-wide wide-row CUDA counters (useful for per-test checks).
pub fn reset_cuda_wide_stats() {
    WIDE_CUDA_CALLS.store(0, Ordering::Relaxed);
    WIDE_CUDA_CHUNKS.store(0, Ordering::Relaxed);
    WIDE_CUDA_ROWS.store(0, Ordering::Relaxed);
    WIDE_CUDA_WORDS.store(0, Ordering::Relaxed);
    WIDE_CUDA_NS.store(0, Ordering::Relaxed);
    WIDE_CUDA_FALLBACKS.store(0, Ordering::Relaxed);
}

/// Standalone CUDA GPU wide-row forward NTT encoder (shares `cuda.rs` device & pool).
#[derive(Clone, Copy, Debug)]
pub struct CudaWideRowEncoder {
    /// Maximum bytes per temporary scratch buffer (`src` and `dst` each).
    pub max_chunk_bytes: usize,
}

impl Default for CudaWideRowEncoder {
    fn default() -> Self {
        Self {
            max_chunk_bytes: DEFAULT_MAX_CHUNK_BYTES,
        }
    }
}

impl CudaWideRowEncoder {
    pub fn with_max_chunk_bytes(max_chunk_bytes: usize) -> Self {
        Self { max_chunk_bytes }
    }

    pub fn forward_rows_optional(
        &self,
        coeff_rows: &mut [Fp],
        row_log: u32,
        ntt: &NttTables,
    ) -> Result<(), WideEncodeError> {
        self.forward_rows_optional_with_fault(coeff_rows, row_log, ntt, None)
    }

    #[allow(unused_variables)]
    pub(crate) fn forward_rows_optional_with_fault(
        &self,
        coeff_rows: &mut [Fp],
        row_log: u32,
        ntt: &NttTables,
        fault: Option<ChunkFault>,
    ) -> Result<(), WideEncodeError> {
        let (total_rows, _row_len) = validate_shape(coeff_rows, row_log, ntt, MAX_WIDE_ROW_LOG)?;
        if total_rows == 0 || row_log == 0 {
            return Ok(());
        }
        match self.forward_rows_device_chunks(coeff_rows, row_log, ntt, fault) {
            Ok(()) => Ok(()),
            Err((completed_words, err)) => {
                if crate::gpu::required() {
                    return Err(err);
                }
                WIDE_CUDA_FALLBACKS.fetch_add(1, Ordering::Relaxed);
                crate::gpu::declined("b6b_wide_ntt_cuda", &err.0);
                CpuWideRowEncoder::parallel().forward_rows(&mut coeff_rows[completed_words..], row_log, ntt)
            }
        }
    }

    #[cfg(feature = "gpu-cuda")]
    pub(crate) fn forward_rows_device_chunks(
        &self,
        coeff_rows: &mut [Fp],
        row_log: u32,
        ntt: &NttTables,
        fault: Option<ChunkFault>,
    ) -> Result<(), (usize, WideEncodeError)> {
        let t0 = std::time::Instant::now();
        let words = coeff_rows.len() as u64;
        match crate::gpu::cuda::cuda_wide_forward_rows_chunks(coeff_rows, row_log, ntt, self.max_chunk_bytes, fault) {
            Ok((chunks, rows)) => {
                WIDE_CUDA_CALLS.fetch_add(1, Ordering::Relaxed);
                WIDE_CUDA_CHUNKS.fetch_add(chunks, Ordering::Relaxed);
                WIDE_CUDA_ROWS.fetch_add(rows, Ordering::Relaxed);
                WIDE_CUDA_WORDS.fetch_add(words, Ordering::Relaxed);
                WIDE_CUDA_NS.fetch_add(t0.elapsed().as_nanos() as u64, Ordering::Relaxed);
                Ok(())
            }
            Err((completed, msg)) => Err((completed, WideEncodeError::new(msg))),
        }
    }

    #[cfg(not(feature = "gpu-cuda"))]
    pub(crate) fn forward_rows_device_chunks(
        &self,
        _coeff_rows: &mut [Fp],
        _row_log: u32,
        _ntt: &NttTables,
        _fault: Option<ChunkFault>,
    ) -> Result<(), (usize, WideEncodeError)> {
        Err((
            0,
            WideEncodeError::new("CudaWideRowEncoder unavailable: binary built without gpu-cuda feature"),
        ))
    }
}

impl WideRowEncoder for CudaWideRowEncoder {
    fn forward_rows(
        &self,
        coeff_rows: &mut [Fp],
        row_log: u32,
        ntt: &NttTables,
    ) -> Result<(), WideEncodeError> {
        let (total_rows, _row_len) = validate_shape(coeff_rows, row_log, ntt, MAX_WIDE_ROW_LOG)?;
        if total_rows == 0 || row_log == 0 {
            return Ok(());
        }
        self.forward_rows_device_chunks(coeff_rows, row_log, ntt, None)
            .map_err(|(_, e)| e)
    }
}

/// Standalone Metal GPU wide-row forward NTT encoder.
///
/// Uses bounded row chunks so temporary shared device memory stays capped even
/// at `row_log = 21` (`16 MiB/row`).
#[derive(Clone, Copy, Debug)]
pub struct MetalWideRowEncoder {
    /// Maximum bytes per temporary scratch buffer (`src` and `dst` each).
    pub max_chunk_bytes: usize,
}

impl Default for MetalWideRowEncoder {
    fn default() -> Self {
        Self {
            max_chunk_bytes: DEFAULT_MAX_CHUNK_BYTES,
        }
    }
}

impl MetalWideRowEncoder {
    pub fn with_max_chunk_bytes(max_chunk_bytes: usize) -> Self {
        Self { max_chunk_bytes }
    }
}

/// Runtime selector for W16B6B wide-row dispatch, strictly capped by
/// `src/gpu/mod.rs`:
/// - When `!crate::gpu::enabled()` (`HL_GPU != 1` or built without `gpu-metal`),
///   Metal is never selected even if `HL_B6B_WIDE_NTT=metal`.
/// - When `crate::gpu::enabled()`, Metal is used with chunk-atomic CPU suffix
///   fallback unless `HL_B6B_WIDE_NTT` selects `cpu` or `cpu-par`.
/// - Fail-closed behavior on device error is tied exclusively to
///   `crate::gpu::required()` (`HL_GPU_REQUIRED=1`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WideBackendMode {
    CpuSequential,
    CpuParallel,
    /// Optional Metal with chunk-atomic CPU suffix fallback unless
    /// `HL_GPU_REQUIRED=1` (never re-transforms already-completed chunks).
    Metal,
    /// Optional CUDA with chunk-atomic CPU suffix fallback unless
    /// `HL_GPU_REQUIRED=1` (never re-transforms already-completed chunks).
    Cuda,
}

impl WideBackendMode {
    pub fn from_env() -> Result<Self, WideEncodeError> {
        let cuda_compiled = cfg!(feature = "gpu-cuda");
        let metal_compiled = cfg!(all(feature = "gpu-metal", not(feature = "gpu-cuda")));
        let gpu_enabled = (cuda_compiled || metal_compiled) && crate::gpu::enabled();
        let gpu_required = crate::gpu::required();
        Self::resolve_with_req(
            std::env::var("HL_B6B_WIDE_NTT").ok().as_deref(),
            metal_compiled,
            cuda_compiled,
            gpu_enabled,
            gpu_required,
        )
    }

    pub fn resolve(override_val: Option<&str>, gpu_enabled: bool) -> Result<Self, WideEncodeError> {
        Self::resolve_for_target(override_val, gpu_enabled, false)
    }

    pub fn resolve_for_target(
        override_val: Option<&str>,
        metal_enabled: bool,
        cuda_enabled: bool,
    ) -> Result<Self, WideEncodeError> {
        let default_gpu = if cuda_enabled {
            Self::Cuda
        } else if metal_enabled {
            Self::Metal
        } else {
            Self::CpuSequential
        };
        match override_val {
            None | Some("") => Ok(default_gpu),
            Some("0") | Some("cpu") | Some("cpu-seq") => Ok(Self::CpuSequential),
            Some("cpu-par") | Some("rayon") => Ok(Self::CpuParallel),
            Some("1") | Some("gpu") => Ok(default_gpu),
            Some("metal") => Ok(if metal_enabled { Self::Metal } else { Self::CpuSequential }),
            Some("cuda") => Ok(if cuda_enabled { Self::Cuda } else { Self::CpuSequential }),
            Some(other) => Err(WideEncodeError::new(format!(
                "HL_B6B_WIDE_NTT: unrecognized mode '{other}' (expected cpu, cpu-par, metal, cuda, or gpu)"
            ))),
        }
    }

    pub fn resolve_with_req(
        override_val: Option<&str>,
        metal_compiled: bool,
        cuda_compiled: bool,
        gpu_enabled: bool,
        gpu_required: bool,
    ) -> Result<Self, WideEncodeError> {
        let any_gpu_compiled = cuda_compiled || metal_compiled;
        let target_gpu = if cuda_compiled { Self::Cuda } else { Self::Metal };
        match override_val {
            None | Some("") => {
                if any_gpu_compiled && gpu_enabled {
                    Ok(target_gpu)
                } else if gpu_required {
                    Err(WideEncodeError::new(
                        "HL_GPU_REQUIRED=1 with unset HL_B6B_WIDE_NTT, but GPU path is not live",
                    ))
                } else {
                    Ok(Self::CpuSequential)
                }
            }
            Some("0") | Some("cpu") | Some("cpu-seq") => Ok(Self::CpuSequential),
            Some("cpu-par") | Some("rayon") => Ok(Self::CpuParallel),
            Some("1") | Some("gpu") => {
                if !any_gpu_compiled {
                    return Err(WideEncodeError::new(
                        "HL_B6B_WIDE_NTT=gpu requested, but binary was built without gpu-cuda or gpu-metal",
                    ));
                }
                if !gpu_enabled {
                    if gpu_required {
                        return Err(WideEncodeError::new(
                            "HL_B6B_WIDE_NTT=gpu requested with HL_GPU_REQUIRED=1, but HL_GPU is not enabled",
                        ));
                    }
                    return Ok(Self::CpuSequential);
                }
                Ok(target_gpu)
            }
            Some("metal") => {
                if !metal_compiled {
                    return Err(WideEncodeError::new(
                        "HL_B6B_WIDE_NTT=metal requested, but binary was built without gpu-metal (or with gpu-cuda)",
                    ));
                }
                if !gpu_enabled {
                    if gpu_required {
                        return Err(WideEncodeError::new(
                            "HL_B6B_WIDE_NTT=metal requested with HL_GPU_REQUIRED=1, but HL_GPU is not enabled",
                        ));
                    }
                    return Ok(Self::CpuSequential);
                }
                Ok(Self::Metal)
            }
            Some("cuda") => {
                if !cuda_compiled {
                    return Err(WideEncodeError::new(
                        "HL_B6B_WIDE_NTT=cuda requested, but binary was built without gpu-cuda",
                    ));
                }
                if !gpu_enabled {
                    if gpu_required {
                        return Err(WideEncodeError::new(
                            "HL_B6B_WIDE_NTT=cuda requested with HL_GPU_REQUIRED=1, but HL_GPU is not enabled",
                        ));
                    }
                    return Ok(Self::CpuSequential);
                }
                Ok(Self::Cuda)
            }
            Some(other) => Err(WideEncodeError::new(format!(
                "HL_B6B_WIDE_NTT: unrecognized mode '{other}' (expected cpu, cpu-par, metal, cuda, or gpu)"
            ))),
        }
    }

    /// Runtime selector for `batch_next`'s two wide forward NTTs:
    /// uses CUDA (`gpu-cuda`) or Metal (`gpu-metal`) under `HL_GPU=1`,
    /// and stays on the D84 parallel CPU launcher (`CpuParallel`) whenever
    /// GPU is disabled unless `HL_B6B_WIDE_NTT` explicitly asks for
    /// sequential CPU (`0`, `cpu`, `cpu-seq`).
    pub fn from_env_bat() -> Result<Self, WideEncodeError> {
        let cuda_compiled = cfg!(feature = "gpu-cuda");
        let metal_compiled = cfg!(all(feature = "gpu-metal", not(feature = "gpu-cuda")));
        let gpu_enabled = (cuda_compiled || metal_compiled) && crate::gpu::enabled();
        let gpu_required = crate::gpu::required();
        Self::resolve_bat_with_req(
            std::env::var("HL_B6B_WIDE_NTT").ok().as_deref(),
            metal_compiled,
            cuda_compiled,
            gpu_enabled,
            gpu_required,
        )
    }

    pub fn resolve_bat(override_val: Option<&str>, gpu_enabled: bool) -> Result<Self, WideEncodeError> {
        Self::resolve_bat_for_target(override_val, gpu_enabled, false)
    }

    pub fn resolve_bat_for_target(
        override_val: Option<&str>,
        metal_enabled: bool,
        cuda_enabled: bool,
    ) -> Result<Self, WideEncodeError> {
        let default_gpu = if cuda_enabled {
            Self::Cuda
        } else if metal_enabled {
            Self::Metal
        } else {
            Self::CpuParallel
        };
        match override_val {
            None | Some("") => Ok(default_gpu),
            Some("0") | Some("cpu") | Some("cpu-seq") => Ok(Self::CpuSequential),
            Some("cpu-par") | Some("rayon") => Ok(Self::CpuParallel),
            Some("1") | Some("gpu") => Ok(default_gpu),
            Some("metal") => Ok(if metal_enabled { Self::Metal } else { Self::CpuParallel }),
            Some("cuda") => Ok(if cuda_enabled { Self::Cuda } else { Self::CpuParallel }),
            Some(other) => Err(WideEncodeError::new(format!(
                "HL_B6B_WIDE_NTT: unrecognized mode '{other}' (expected cpu, cpu-par, metal, cuda, or gpu)"
            ))),
        }
    }

    pub fn resolve_bat_with_req(
        override_val: Option<&str>,
        metal_compiled: bool,
        cuda_compiled: bool,
        gpu_enabled: bool,
        gpu_required: bool,
    ) -> Result<Self, WideEncodeError> {
        let any_gpu_compiled = cuda_compiled || metal_compiled;
        let target_gpu = if cuda_compiled { Self::Cuda } else { Self::Metal };
        match override_val {
            None | Some("") => {
                if any_gpu_compiled && gpu_enabled {
                    Ok(target_gpu)
                } else if gpu_required {
                    Err(WideEncodeError::new(
                        "HL_GPU_REQUIRED=1 with unset HL_B6B_WIDE_NTT, but GPU path is not live",
                    ))
                } else {
                    Ok(Self::CpuParallel)
                }
            }
            Some("0") | Some("cpu") | Some("cpu-seq") => Ok(Self::CpuSequential),
            Some("cpu-par") | Some("rayon") => Ok(Self::CpuParallel),
            Some("1") | Some("gpu") => {
                if !any_gpu_compiled {
                    return Err(WideEncodeError::new(
                        "HL_B6B_WIDE_NTT=gpu requested, but binary was built without gpu-cuda or gpu-metal",
                    ));
                }
                if !gpu_enabled {
                    if gpu_required {
                        return Err(WideEncodeError::new(
                            "HL_B6B_WIDE_NTT=gpu requested with HL_GPU_REQUIRED=1, but HL_GPU is not enabled",
                        ));
                    }
                    return Ok(Self::CpuParallel);
                }
                Ok(target_gpu)
            }
            Some("metal") => {
                if !metal_compiled {
                    return Err(WideEncodeError::new(
                        "HL_B6B_WIDE_NTT=metal requested, but binary was built without gpu-metal (or with gpu-cuda)",
                    ));
                }
                if !gpu_enabled {
                    if gpu_required {
                        return Err(WideEncodeError::new(
                            "HL_B6B_WIDE_NTT=metal requested with HL_GPU_REQUIRED=1, but HL_GPU is not enabled",
                        ));
                    }
                    return Ok(Self::CpuParallel);
                }
                Ok(Self::Metal)
            }
            Some("cuda") => {
                if !cuda_compiled {
                    return Err(WideEncodeError::new(
                        "HL_B6B_WIDE_NTT=cuda requested, but binary was built without gpu-cuda",
                    ));
                }
                if !gpu_enabled {
                    if gpu_required {
                        return Err(WideEncodeError::new(
                            "HL_B6B_WIDE_NTT=cuda requested with HL_GPU_REQUIRED=1, but HL_GPU is not enabled",
                        ));
                    }
                    return Ok(Self::CpuParallel);
                }
                Ok(Self::Cuda)
            }
            Some(other) => Err(WideEncodeError::new(format!(
                "HL_B6B_WIDE_NTT: unrecognized mode '{other}' (expected cpu, cpu-par, metal, cuda, or gpu)"
            ))),
        }
    }

    pub fn forward_rows(
        self,
        coeff_rows: &mut [Fp],
        row_log: u32,
        ntt: &NttTables,
    ) -> Result<(), WideEncodeError> {
        match self {
            Self::CpuSequential => CpuWideRowEncoder::sequential().forward_rows(coeff_rows, row_log, ntt),
            Self::CpuParallel => CpuWideRowEncoder::parallel().forward_rows(coeff_rows, row_log, ntt),
            Self::Metal => MetalWideRowEncoder::default().forward_rows_optional(coeff_rows, row_log, ntt),
            Self::Cuda => CudaWideRowEncoder::default().forward_rows_optional(coeff_rows, row_log, ntt),
        }
    }
}

/// Fault-injection point for unit tests proving chunk-atomic suffix preservation.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum ChunkFault {
    /// Fail before launching device work for chunk `c`.
    BetweenChunks(usize),
    /// Fail inside the device path for chunk `c` after upload and GPU execution,
    /// strictly before copying results back into `coeff_rows`.
    BeforeDownload(usize),
}

impl MetalWideRowEncoder {
    /// Execute `forward_rows` on Metal with chunk-atomic CPU suffix fallback
    /// when `!crate::gpu::required()`.
    ///
    /// Satisfies both the prover's optional-GPU discipline (`src/gpu/mod.rs`:
    /// fall back to CPU on device decline unless `HL_GPU_REQUIRED=1`) and the
    /// never-retransform invariant (Sol 2026-11-29T18:39:08Z): on failure at
    /// `completed_words`, `coeff_rows[..completed_words]` already holds exact
    /// completed Metal outputs while `coeff_rows[completed_words..]` was never
    /// written to, so only `&mut coeff_rows[completed_words..]` runs on CPU.
    pub fn forward_rows_optional(
        &self,
        coeff_rows: &mut [Fp],
        row_log: u32,
        ntt: &NttTables,
    ) -> Result<(), WideEncodeError> {
        self.forward_rows_optional_with_fault(coeff_rows, row_log, ntt, None)
    }

    #[allow(unused_variables)]
    pub(crate) fn forward_rows_optional_with_fault(
        &self,
        coeff_rows: &mut [Fp],
        row_log: u32,
        ntt: &NttTables,
        fault: Option<ChunkFault>,
    ) -> Result<(), WideEncodeError> {
        // Shape errors are caller/geometry bugs, never device declines.
        let (total_rows, _row_len) = validate_shape(coeff_rows, row_log, ntt, MAX_WIDE_ROW_LOG)?;
        if total_rows == 0 || row_log == 0 {
            return Ok(());
        }
        match self.forward_rows_device_chunks(coeff_rows, row_log, ntt, fault) {
            Ok(()) => Ok(()),
            Err((completed_words, err)) => {
                if crate::gpu::required() {
                    return Err(err);
                }
                WIDE_METAL_FALLBACKS.fetch_add(1, Ordering::Relaxed);
                crate::gpu::declined("b6b_wide_ntt", &err.0);
                // Only the pristine untransformed suffix [completed_words..] runs on CPU.
                CpuWideRowEncoder::parallel().forward_rows(&mut coeff_rows[completed_words..], row_log, ntt)
            }
        }
    }
}

#[cfg(not(all(feature = "gpu-metal", not(feature = "gpu-cuda"))))]
impl MetalWideRowEncoder {
    pub(crate) fn forward_rows_device_chunks(
        &self,
        _coeff_rows: &mut [Fp],
        _row_log: u32,
        _ntt: &NttTables,
        _fault: Option<ChunkFault>,
    ) -> Result<(), (usize, WideEncodeError)> {
        Err((
            0,
            WideEncodeError::new("MetalWideRowEncoder unavailable: binary built without gpu-metal feature"),
        ))
    }
}

#[cfg(not(all(feature = "gpu-metal", not(feature = "gpu-cuda"))))]
impl WideRowEncoder for MetalWideRowEncoder {
    fn forward_rows(
        &self,
        coeff_rows: &mut [Fp],
        row_log: u32,
        ntt: &NttTables,
    ) -> Result<(), WideEncodeError> {
        self.forward_rows_device_chunks(coeff_rows, row_log, ntt, None)
            .map_err(|(_, e)| e)
    }
}

#[cfg(all(feature = "gpu-metal", not(feature = "gpu-cuda")))]
mod metal_impl {
    use super::*;
    use metal::{
        Buffer, CommandQueue, CompileOptions, ComputePipelineState, Device, MTLCommandBufferStatus,
        MTLResourceOptions, MTLSize,
    };
    use rayon::prelude::*;
    use std::collections::HashMap;
    use std::ffi::c_void;
    use std::sync::{Mutex, OnceLock};
    use std::time::Instant;

    const TILE_LOG: u32 = 11;
    const PAR_COPY_MIN_WORDS: usize = 1 << 20;
    const PAR_COPY_CHUNK_WORDS: usize = 1 << 17;

    /// Minimal self-contained MSL forward NTT kernels (two-pass Cooley-Tukey
    /// radix-4/radix-2, canonical Goldilocks arithmetic, `TILE_LOG = 11`,
    /// natural-order input -> natural-order output, `log_n <= 22`).
    const WIDE_NTT_MSL: &str = r#"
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

inline ulong gl_neg(ulong a) { return a == 0UL ? 0UL : GL_P - a; }

inline ulong gl_mul_pow2(ulong x, uint e) {
    uint neg = e >= 96u ? 1u : 0u;
    uint e2 = neg != 0u ? e - 96u : e;
    uint top = e2 >= 64u ? 1u : 0u;
    uint e3 = top != 0u ? e2 - 64u : e2;
    ulong y = gl_reduce128(x << e3, e3 == 0u ? 0UL : x >> (64u - e3));
    ulong z = top != 0u ? gl_reduce128(0UL, y) : y;
    return neg != 0u ? gl_neg(z) : z;
}

inline ulong rev_bits(ulong i, uint log_n) {
    uint lo = uint(i & 0xFFFFFFFFUL);
    uint r = reverse_bits(lo);
    return log_n == 0u ? 0UL : ulong(r >> (32u - log_n));
}

#define TILE_LOG 11u
#define TILE (1u << TILE_LOG)

struct WideHeadArgs {
    ulong rows;
    uint log_n;
    uint max_log;
    uint use_hw;
    uint pow2;
    uint r4;
    uint pad0;
};

inline ulong head_twiddle_mul(
    uint s, uint k, ulong x, constant WideHeadArgs &args,
    device const ulong *hw, device const uint *hx, device const ulong *tw
) {
    if (s <= args.pow2) {
        return gl_mul_pow2(x, hx[k << (6u - s)]);
    }
    ulong w = args.use_hw != 0u
        ? hw[ulong(k) << (TILE_LOG - s)]
        : tw[ulong(k) * (1UL << (args.max_log - s))];
    return gl_mul(x, w);
}

kernel void k_wide_ntt_head(
    device const ulong *src [[buffer(0)]],
    device ulong *dst [[buffer(1)]],
    device const ulong *tw [[buffer(2)]],
    device const ulong *hw [[buffer(3)]],
    device const uint *hx [[buffer(4)]],
    constant WideHeadArgs &args [[buffer(5)]],
    uint2 tid2 [[thread_position_in_threadgroup]],
    uint2 nth2 [[threads_per_threadgroup]],
    uint2 tg [[threadgroup_position_in_grid]]
) {
    uint tid = tid2.x;
    uint nth = nth2.x;
    threadgroup ulong sh[TILE];
    uint L = min(args.log_n, TILE_LOG);
    uint tile = 1u << L;
    ulong r = ulong(tg.y);
    ulong base = ulong(tg.x) << L;
    for (uint k = tid; k < tile; k += nth) {
        ulong g = base + ulong(k);
        sh[k] = src[(r << args.log_n) + rev_bits(g, args.log_n)];
    }
    threadgroup_barrier(mem_flags::mem_threadgroup);
    uint s0 = 1u;
    if (args.r4 != 0u) {
        for (; s0 + 1u <= L; s0 += 2u) {
            uint h = 1u << (s0 - 1u);
            for (uint b = tid; b < (tile >> 2); b += nth) {
                uint grp = b >> (s0 - 1u);
                uint k = b & (h - 1u);
                uint i0 = (grp << (s0 + 1u)) + k;
                ulong a = sh[i0], bb = sh[i0 + h], c = sh[i0 + 2u * h], d = sh[i0 + 3u * h];
                ulong t1 = head_twiddle_mul(s0, k, bb, args, hw, hx, tw);
                ulong a1 = gl_add(a, t1), b1 = gl_sub(a, t1);
                ulong t2 = head_twiddle_mul(s0, k, d, args, hw, hx, tw);
                ulong c1 = gl_add(c, t2), d1 = gl_sub(c, t2);
                ulong t3 = head_twiddle_mul(s0 + 1u, k, c1, args, hw, hx, tw);
                ulong t4 = head_twiddle_mul(s0 + 1u, k + h, d1, args, hw, hx, tw);
                sh[i0] = gl_add(a1, t3);
                sh[i0 + 2u * h] = gl_sub(a1, t3);
                sh[i0 + h] = gl_add(b1, t4);
                sh[i0 + 3u * h] = gl_sub(b1, t4);
            }
            threadgroup_barrier(mem_flags::mem_threadgroup);
        }
    }
    for (uint s = s0; s <= L; s++) {
        uint half_len = 1u << (s - 1u);
        ulong stride = 1UL << (args.max_log - s);
        for (uint b = tid; b < (tile >> 1); b += nth) {
            uint grp = b >> (s - 1u);
            uint k = b & (half_len - 1u);
            uint i0 = (grp << s) + k;
            ulong u = sh[i0];
            ulong v;
            if (s <= args.pow2) {
                v = gl_mul_pow2(sh[i0 + half_len], hx[k << (6u - s)]);
            } else {
                ulong w = args.use_hw != 0u ? hw[ulong(k) << (TILE_LOG - s)] : tw[ulong(k) * stride];
                v = gl_mul(sh[i0 + half_len], w);
            }
            sh[i0] = gl_add(u, v);
            sh[i0 + half_len] = gl_sub(u, v);
        }
        threadgroup_barrier(mem_flags::mem_threadgroup);
    }
    device ulong *row = dst + (r << args.log_n) + base;
    for (uint k = tid; k < tile; k += nth) {
        row[k] = sh[k];
    }
}

struct WideTailArgs {
    ulong rows;
    uint log_n;
    uint max_log;
    uint r4;
    uint pad0;
};

kernel void k_wide_ntt_tail(
    device ulong *a [[buffer(0)]],
    device const ulong *tw [[buffer(1)]],
    constant WideTailArgs &args [[buffer(2)]],
    uint2 tid2 [[thread_position_in_threadgroup]],
    uint2 nth2 [[threads_per_threadgroup]],
    uint2 tg [[threadgroup_position_in_grid]]
) {
    uint tid = tid2.x;
    uint nth = nth2.x;
    threadgroup ulong sh[TILE];
    uint G = args.log_n - TILE_LOG;
    uint C = TILE >> G;
    ulong low0 = ulong(tg.x) * ulong(C);
    device ulong *row = a + (ulong(tg.y) << args.log_n);
    for (uint t = tid; t < TILE; t += nth) {
        uint c = t % C;
        uint h = t / C;
        sh[h * C + c] = row[low0 + ulong(c) + (ulong(h) << TILE_LOG)];
    }
    threadgroup_barrier(mem_flags::mem_threadgroup);
    uint s0 = TILE_LOG + 1u;
    if (args.r4 != 0u) {
        for (; s0 + 1u <= args.log_n; s0 += 2u) {
            uint hs = s0 - TILE_LOG - 1u;
            uint H = 1u << hs;
            ulong st0 = 1UL << (args.max_log - s0);
            ulong st1 = 1UL << (args.max_log - s0 - 1u);
            for (uint b = tid; b < (TILE >> 2); b += nth) {
                uint c = b % C;
                uint hb = b / C;
                uint grp = hb >> hs;
                uint kh = hb & (H - 1u);
                uint h0 = (grp << (hs + 2u)) + kh;
                ulong kk = low0 + ulong(c) + (ulong(kh) << TILE_LOG);
                ulong w0 = tw[kk * st0];
                ulong w1 = tw[kk * st1];
                ulong w2 = tw[(kk + (ulong(H) << TILE_LOG)) * st1];
                ulong x0 = sh[h0 * C + c];
                ulong x1 = sh[(h0 + H) * C + c];
                ulong x2 = sh[(h0 + 2u * H) * C + c];
                ulong x3 = sh[(h0 + 3u * H) * C + c];
                ulong t = gl_mul(x1, w0);
                ulong y0 = gl_add(x0, t), y1 = gl_sub(x0, t);
                t = gl_mul(x3, w0);
                ulong y2 = gl_add(x2, t), y3 = gl_sub(x2, t);
                t = gl_mul(y2, w1);
                sh[h0 * C + c] = gl_add(y0, t);
                sh[(h0 + 2u * H) * C + c] = gl_sub(y0, t);
                t = gl_mul(y3, w2);
                sh[(h0 + H) * C + c] = gl_add(y1, t);
                sh[(h0 + 3u * H) * C + c] = gl_sub(y1, t);
            }
            threadgroup_barrier(mem_flags::mem_threadgroup);
        }
    }
    for (uint s = s0; s <= args.log_n; s++) {
        uint hs = s - TILE_LOG - 1u;
        uint half_h = 1u << hs;
        ulong stride = 1UL << (args.max_log - s);
        for (uint b = tid; b < (TILE >> 1); b += nth) {
            uint c = b % C;
            uint hb = b / C;
            uint grp = hb >> hs;
            uint kh = hb & (half_h - 1u);
            uint h0 = (grp << (hs + 1u)) + kh;
            uint h1 = h0 + half_h;
            ulong k = low0 + ulong(c) + (ulong(kh) << TILE_LOG);
            ulong w = tw[k * stride];
            ulong u = sh[h0 * C + c];
            ulong v = gl_mul(sh[h1 * C + c], w);
            sh[h0 * C + c] = gl_add(u, v);
            sh[h1 * C + c] = gl_sub(u, v);
        }
        threadgroup_barrier(mem_flags::mem_threadgroup);
    }
    for (uint t = tid; t < TILE; t += nth) {
        uint c = t % C;
        uint h = t / C;
        row[low0 + ulong(c) + (ulong(h) << TILE_LOG)] = sh[h * C + c];
    }
}
"#;

    #[repr(C)]
    struct WideHeadArgs {
        rows: u64,
        log_n: u32,
        max_log: u32,
        use_hw: u32,
        pow2: u32,
        r4: u32,
        pad0: u32,
    }

    #[repr(C)]
    struct WideTailArgs {
        rows: u64,
        log_n: u32,
        max_log: u32,
        r4: u32,
        pad0: u32,
    }

    struct TwiddleEntry {
        tw: Buffer,
        hw: Option<Buffer>,
        hx: Option<Buffer>,
    }

    struct ScratchPair {
        src: Buffer,
        dst: Buffer,
        cap_bytes: u64,
    }

    struct WideCtx {
        device: Device,
        queue: CommandQueue,
        head: ComputePipelineState,
        tail: ComputePipelineState,
        twiddles: Mutex<HashMap<u32, TwiddleEntry>>,
        scratch: Mutex<Option<ScratchPair>>,
    }

    static WIDE_CTX: OnceLock<Result<WideCtx, String>> = OnceLock::new();

    fn ctx() -> Result<&'static WideCtx, WideEncodeError> {
        WIDE_CTX
            .get_or_init(|| {
                objc::rc::autoreleasepool(|| {
                    use metal::foreign_types::ForeignType;
                    let device = Device::system_default().ok_or_else(|| "metal_wide: no Metal device".to_string())?;
                    let opts = CompileOptions::new();
                    let lib = device
                        .new_library_with_source(WIDE_NTT_MSL, &opts)
                        .map_err(|e| format!("metal_wide compile: {e}"))?;
                    let make = |name: &str| -> Result<ComputePipelineState, String> {
                        let f = lib
                            .get_function(name, None)
                            .map_err(|e| format!("metal_wide function {name}: {e}"))?;
                        device
                            .new_compute_pipeline_state_with_function(&f)
                            .map_err(|e| format!("metal_wide pipeline {name}: {e}"))
                    };
                    let head = make("k_wide_ntt_head")?;
                    let tail = make("k_wide_ntt_tail")?;
                    let queue = device.new_command_queue();
                    if queue.as_ptr().is_null() {
                        return Err("metal_wide: failed to create command queue".to_string());
                    }
                    Ok(WideCtx {
                        device,
                        queue,
                        head,
                        tail,
                        twiddles: Mutex::new(HashMap::new()),
                        scratch: Mutex::new(None),
                    })
                })
            })
            .as_ref()
            .map_err(|e| WideEncodeError::new(e.clone()))
    }

    fn alloc_shared(device: &Device, bytes: u64) -> Result<Buffer, WideEncodeError> {
        if bytes == 0 {
            return Err(WideEncodeError::new("metal_wide: zero-byte buffer allocation"));
        }
        let max_len = device.max_buffer_length();
        if bytes > max_len {
            return Err(WideEncodeError::new(format!(
                "metal_wide: buffer {bytes} B exceeds device max {max_len} B"
            )));
        }
        use metal::foreign_types::ForeignType;
        let b = device.new_buffer(bytes, MTLResourceOptions::StorageModeShared);
        if b.as_ptr().is_null() {
            return Err(WideEncodeError::new(format!(
                "metal_wide: failed to allocate shared buffer of {bytes} B"
            )));
        }
        Ok(b)
    }

    fn upload_u64s_into(dst_buf: &Buffer, src: &[Fp]) {
        // SAFETY: dst_buf has at least src.len() * 8 bytes of shared CPU-visible
        // memory and is exclusively locked while not in use by the GPU.
        // Fp is #[repr(transparent)] over u64.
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

    fn download_u64s_from(src_buf: &Buffer, dst: &mut [Fp]) {
        // SAFETY: src_buf has at least dst.len() * 8 bytes of shared memory
        // whose GPU command buffer has already reached Completed status.
        let src = unsafe { std::slice::from_raw_parts(src_buf.contents() as *const u64, dst.len()) };
        let dst_u64 = unsafe { std::slice::from_raw_parts_mut(dst.as_mut_ptr() as *mut u64, dst.len()) };
        if dst.len() < PAR_COPY_MIN_WORDS {
            dst_u64.copy_from_slice(src);
        } else {
            dst_u64
                .par_chunks_mut(PAR_COPY_CHUNK_WORDS)
                .zip(src.par_chunks(PAR_COPY_CHUNK_WORDS))
                .for_each(|(d, s)| d.copy_from_slice(s));
        }
    }

    fn get_twiddles(c: &WideCtx, ntt: &NttTables) -> Result<(Buffer, Option<Buffer>, Option<Buffer>), WideEncodeError> {
        let mut map = c
            .twiddles
            .lock()
            .map_err(|_| WideEncodeError::new("metal_wide: twiddle cache poisoned"))?;
        if let Some(entry) = map.get(&ntt.max_log) {
            return Ok((entry.tw.clone(), entry.hw.clone(), entry.hx.clone()));
        }
        let (fw, _) = ntt.twiddle_tables();
        let tw = alloc_shared(&c.device, (fw.len() * 8) as u64)?;
        upload_u64s_into(&tw, fw);

        let (hw, hx) = if ntt.max_log >= TILE_LOG {
            let sh = ntt.max_log - TILE_LOG;
            let hw_vals: Vec<Fp> = (0..(1usize << (TILE_LOG - 1)))
                .map(|m| fw[m << sh])
                .collect();
            let hw_buf = alloc_shared(&c.device, (hw_vals.len() * 8) as u64)?;
            upload_u64s_into(&hw_buf, &hw_vals);

            let mut pow = HashMap::with_capacity(192);
            let mut x = Fp::ONE;
            for e in 0..192u32 {
                pow.insert(x.0, e);
                x = x.add(x);
            }
            let exps: Option<Vec<u32>> = (0..32usize)
                .map(|j| pow.get(&fw[(32 * j) << sh].0).copied())
                .collect();
            let hx_buf = match exps {
                Some(v) => {
                    let b = alloc_shared(&c.device, (v.len() * 4) as u64)?;
                    // SAFETY: fresh shared buffer of v.len() u32 words.
                    unsafe {
                        std::ptr::copy_nonoverlapping(v.as_ptr(), b.contents() as *mut u32, v.len());
                    }
                    Some(b)
                }
                None => None,
            };
            (Some(hw_buf), hx_buf)
        } else {
            (None, None)
        };

        let out = (tw.clone(), hw.clone(), hx.clone());
        map.insert(ntt.max_log, TwiddleEntry { tw, hw, hx });
        Ok(out)
    }

    fn set_bytes<T>(enc: &metal::ComputeCommandEncoderRef, idx: u64, v: &T) {
        enc.set_bytes(idx, std::mem::size_of::<T>() as u64, v as *const T as *const c_void);
    }

    impl MetalWideRowEncoder {
        /// Single chunk-loop device executor returning `Err((completed_words, err))`
        /// on any device failure. Guarantees that `coeff_rows[..completed_words]`
        /// holds exact evaluations from completed command buffers and
        /// `coeff_rows[completed_words..]` has not been written to.
        pub(crate) fn forward_rows_device_chunks(
            &self,
            coeff_rows: &mut [Fp],
            row_log: u32,
            ntt: &NttTables,
            fault: Option<ChunkFault>,
        ) -> Result<(), (usize, WideEncodeError)> {
            let (total_rows, row_len) =
                validate_shape(coeff_rows, row_log, ntt, MAX_WIDE_ROW_LOG).map_err(|e| (0, e))?;
            if total_rows == 0 || row_log == 0 {
                return Ok(());
            }
            let row_bytes = row_len
                .checked_mul(8)
                .ok_or_else(|| (0, WideEncodeError::new("metal_wide: row byte length overflow")))?;
            let max_chunk_bytes = self.max_chunk_bytes.max(row_bytes);
            let chunk_rows = (max_chunk_bytes / row_bytes).max(1).min(total_rows);
            let need_bytes = (chunk_rows * row_bytes) as u64;

            let t0 = Instant::now();
            let c = ctx().map_err(|e| (0, e))?;
            let (tw, hw, hx) = get_twiddles(c, ntt).map_err(|e| (0, e))?;

            let mut scratch_guard = c
                .scratch
                .lock()
                .map_err(|_| (0, WideEncodeError::new("metal_wide: scratch mutex poisoned")))?;
            let realloc = match scratch_guard.as_ref() {
                Some(pair) => pair.cap_bytes < need_bytes,
                None => true,
            };
            if realloc {
                // Drop existing pair first so peak VRAM stays strictly bounded.
                *scratch_guard = None;
                let src = alloc_shared(&c.device, need_bytes).map_err(|e| (0, e))?;
                let dst = alloc_shared(&c.device, need_bytes).map_err(|e| (0, e))?;
                *scratch_guard = Some(ScratchPair {
                    src,
                    dst,
                    cap_bytes: need_bytes,
                });
            }
            let pair = scratch_guard
                .as_ref()
                .ok_or_else(|| (0, WideEncodeError::new("metal_wide: scratch pair missing")))?;

            let l = row_log.min(TILE_LOG);
            let tile = 1u64 << l;
            let head_r4 = u32::from(l >= 2);
            let head_per = if head_r4 != 0 { 4u64 } else { 2u64 };
            let head_th = (tile / head_per)
                .max(1)
                .min(c.head.max_total_threads_per_threadgroup());
            let use_hw = u32::from(hw.is_some());
            let pow2 = if hx.is_some() { l.min(6) } else { 0 };
            let tail_r4 = 1u32;
            let tail_th = ((1u64 << TILE_LOG) / 4)
                .min(c.tail.max_total_threads_per_threadgroup());

            let mut completed_words = 0usize;
            let mut chunks_done = 0u64;
            for (chunk_idx, chunk) in coeff_rows.chunks_mut(chunk_rows * row_len).enumerate() {
                if fault == Some(ChunkFault::BetweenChunks(chunk_idx)) {
                    return Err((
                        completed_words,
                        WideEncodeError::new(format!(
                            "metal_wide: injected inter-chunk failure at chunk {chunk_idx}"
                        )),
                    ));
                }
                let c_rows = (chunk.len() / row_len) as u64;
                // Upload reads `chunk` only; `coeff_rows[completed_words..]` remains untouched.
                upload_u64s_into(&pair.src, chunk);

                let status = objc::rc::autoreleasepool(|| -> Result<(), WideEncodeError> {
                    let cb = c.queue.new_command_buffer();
                    let enc = cb.new_compute_command_encoder();

                    enc.set_compute_pipeline_state(&c.head);
                    enc.set_buffer(0, Some(&pair.src), 0);
                    enc.set_buffer(1, Some(&pair.dst), 0);
                    enc.set_buffer(2, Some(&tw), 0);
                    enc.set_buffer(3, Some(hw.as_ref().unwrap_or(&tw)), 0);
                    enc.set_buffer(4, Some(hx.as_ref().unwrap_or(&tw)), 0);
                    set_bytes(
                        enc,
                        5,
                        &WideHeadArgs {
                            rows: c_rows,
                            log_n: row_log,
                            max_log: ntt.max_log,
                            use_hw,
                            pow2,
                            r4: head_r4,
                            pad0: 0,
                        },
                    );
                    enc.dispatch_thread_groups(
                        MTLSize::new((1u64 << row_log) / tile, c_rows, 1),
                        MTLSize::new(head_th, 1, 1),
                    );

                    if row_log > TILE_LOG {
                        enc.set_compute_pipeline_state(&c.tail);
                        enc.set_buffer(0, Some(&pair.dst), 0);
                        enc.set_buffer(1, Some(&tw), 0);
                        set_bytes(
                            enc,
                            2,
                            &WideTailArgs {
                                rows: c_rows,
                                log_n: row_log,
                                max_log: ntt.max_log,
                                r4: tail_r4,
                                pad0: 0,
                            },
                        );
                        enc.dispatch_thread_groups(
                            MTLSize::new(1u64 << (row_log - TILE_LOG), c_rows, 1),
                            MTLSize::new(tail_th, 1, 1),
                        );
                    }

                    enc.end_encoding();
                    cb.commit();
                    cb.wait_until_completed();
                    if cb.status() != MTLCommandBufferStatus::Completed {
                        return Err(WideEncodeError::new(format!(
                            "metal_wide: command buffer failed with status {:?}",
                            cb.status()
                        )));
                    }
                    if fault == Some(ChunkFault::BeforeDownload(chunk_idx)) {
                        return Err(WideEncodeError::new(format!(
                            "metal_wide: injected device failure before download at chunk {chunk_idx}"
                        )));
                    }
                    Ok(())
                });
                if let Err(err) = status {
                    return Err((completed_words, err));
                }
                // Copy-back happens strictly after command completion and error checks.
                download_u64s_from(&pair.dst, chunk);
                completed_words += chunk.len();
                chunks_done += 1;
            }

            let elapsed_ns = t0.elapsed().as_nanos() as u64;
            WIDE_METAL_CALLS.fetch_add(1, Ordering::Relaxed);
            WIDE_METAL_CHUNKS.fetch_add(chunks_done, Ordering::Relaxed);
            WIDE_METAL_ROWS.fetch_add(total_rows as u64, Ordering::Relaxed);
            WIDE_METAL_WORDS.fetch_add(coeff_rows.len() as u64, Ordering::Relaxed);
            WIDE_METAL_NS.fetch_add(elapsed_ns, Ordering::Relaxed);
            Ok(())
        }
    }

    pub(crate) struct WideNttSession {
        pub(crate) device: Device,
        pub(crate) queue: CommandQueue,
        head: ComputePipelineState,
        tail: ComputePipelineState,
        tw: Buffer,
        hw: Option<Buffer>,
        hx: Option<Buffer>,
        scratch_guard: std::sync::MutexGuard<'static, Option<ScratchPair>>,
    }

    impl WideNttSession {
        pub(crate) fn src_buf(&self) -> &Buffer {
            &self.scratch_guard.as_ref().expect("scratch pair allocated").src
        }

        pub(crate) fn dst_buf(&self) -> &Buffer {
            &self.scratch_guard.as_ref().expect("scratch pair allocated").dst
        }

        pub(crate) fn encode_forward_ntt(
            &self,
            enc: &metal::ComputeCommandEncoderRef,
            c_rows: u64,
            row_log: u32,
            max_log: u32,
        ) {
            if row_log == 0 {
                return;
            }
            let l = row_log.min(TILE_LOG);
            let tile = 1u64 << l;
            let head_r4 = u32::from(l >= 2);
            let head_per = if head_r4 != 0 { 4u64 } else { 2u64 };
            let head_th = (tile / head_per)
                .max(1)
                .min(self.head.max_total_threads_per_threadgroup());
            let use_hw = u32::from(self.hw.is_some());
            let pow2 = if self.hx.is_some() { l.min(6) } else { 0 };
            enc.set_compute_pipeline_state(&self.head);
            enc.set_buffer(0, Some(self.src_buf()), 0);
            enc.set_buffer(1, Some(self.dst_buf()), 0);
            enc.set_buffer(2, Some(&self.tw), 0);
            enc.set_buffer(3, Some(self.hw.as_ref().unwrap_or(&self.tw)), 0);
            enc.set_buffer(4, Some(self.hx.as_ref().unwrap_or(&self.tw)), 0);
            set_bytes(
                enc,
                5,
                &WideHeadArgs {
                    rows: c_rows,
                    log_n: row_log,
                    max_log,
                    use_hw,
                    pow2,
                    r4: head_r4,
                    pad0: 0,
                },
            );
            enc.dispatch_thread_groups(
                MTLSize::new((1u64 << row_log) / tile, c_rows, 1),
                MTLSize::new(head_th, 1, 1),
            );
            if row_log > TILE_LOG {
                let tail_th = ((1u64 << TILE_LOG) / 4)
                    .min(self.tail.max_total_threads_per_threadgroup());
                enc.set_compute_pipeline_state(&self.tail);
                enc.set_buffer(0, Some(self.dst_buf()), 0);
                enc.set_buffer(1, Some(&self.tw), 0);
                set_bytes(
                    enc,
                    2,
                    &WideTailArgs {
                        rows: c_rows,
                        log_n: row_log,
                        max_log,
                        r4: 1u32,
                        pad0: 0,
                    },
                );
                enc.dispatch_thread_groups(
                    MTLSize::new(1u64 << (row_log - TILE_LOG), c_rows, 1),
                    MTLSize::new(tail_th, 1, 1),
                );
            }
        }
    }

    pub(crate) fn acquire_wide_ntt_session(
        need_bytes: u64,
        ntt: &NttTables,
    ) -> Result<WideNttSession, WideEncodeError> {
        let c = ctx()?;
        let (tw, hw, hx) = get_twiddles(c, ntt)?;
        let mut scratch_guard = c
            .scratch
            .lock()
            .map_err(|_| WideEncodeError::new("metal_wide: scratch mutex poisoned"))?;
        let realloc = match scratch_guard.as_ref() {
            Some(pair) => pair.cap_bytes < need_bytes,
            None => true,
        };
        if realloc {
            *scratch_guard = None;
            let src = alloc_shared(&c.device, need_bytes)?;
            let dst = alloc_shared(&c.device, need_bytes)?;
            *scratch_guard = Some(ScratchPair {
                src,
                dst,
                cap_bytes: need_bytes,
            });
        }
        Ok(WideNttSession {
            device: c.device.clone(),
            queue: c.queue.clone(),
            head: c.head.clone(),
            tail: c.tail.clone(),
            tw,
            hw,
            hx,
            scratch_guard,
        })
    }

    pub(crate) fn shared_device() -> Result<Device, WideEncodeError> {
        Ok(ctx()?.device.clone())
    }

    pub(crate) fn shared_queue() -> Result<CommandQueue, WideEncodeError> {
        Ok(ctx()?.queue.clone())
    }

    pub(crate) fn alloc_shared_buf(device: &Device, bytes: u64) -> Result<Buffer, WideEncodeError> {
        alloc_shared(device, bytes)
    }

    pub(crate) fn download_fp_slice(src_buf: &Buffer, dst: &mut [Fp]) {
        download_u64s_from(src_buf, dst);
    }

    impl WideRowEncoder for MetalWideRowEncoder {
        fn forward_rows(
            &self,
            coeff_rows: &mut [Fp],
            row_log: u32,
            ntt: &NttTables,
        ) -> Result<(), WideEncodeError> {
            self.forward_rows_device_chunks(coeff_rows, row_log, ntt, None)
                .map_err(|(_, e)| e)
        }
    }
}

#[cfg(all(feature = "gpu-metal", not(feature = "gpu-cuda")))]
pub(crate) use metal_impl::{
    acquire_wide_ntt_session, alloc_shared_buf, download_fp_slice, shared_device, shared_queue,
};

#[cfg(test)]
mod tests {
    use super::*;

    #[cfg(all(feature = "gpu-metal", not(feature = "gpu-cuda")))]
    static METAL_WIDE_STATS_LOCK: std::sync::Mutex<()> = std::sync::Mutex::new(());

    fn seeded_rows(rows: usize, row_log: u32, width: usize, pads: usize, seed: u64, zero_tail_rows: usize) -> Vec<Fp> {
        let n = 1usize << row_log;
        let mut out = vec![Fp::ZERO; rows * n];
        let mut s = seed.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut next_fp = || {
            s ^= s << 13;
            s ^= s >> 7;
            s ^= s << 17;
            Fp::new(s % crate::field::P)
        };
        let active_rows = rows.saturating_sub(zero_tail_rows);
        for r in 0..rows {
            let row = &mut out[r * n..(r + 1) * n];
            let limit = if r < active_rows {
                (width + pads).min(n)
            } else {
                // Model H's U-mask zero tail: nonzero only on low prefix, zero tail above
                (width / 4 + pads).min(n)
            };
            for v in &mut row[..limit] {
                *v = next_fp();
            }
        }
        out
    }

    #[test]
    fn cpu_parallel_matches_cpu_sequential_word_for_word() {
        let ntt = NttTables::new(16);
        let input = seeded_rows(12, 16, 1 << 14, 120, 42, 2);
        let mut seq = input.clone();
        let mut par = input;
        CpuWideRowEncoder::sequential().forward_rows(&mut seq, 16, &ntt).unwrap();
        CpuWideRowEncoder::parallel().forward_rows(&mut par, 16, &ntt).unwrap();
        assert_eq!(seq, par);
    }

    #[test]
    fn validation_refuses_bad_shapes_without_mutating_slice() {
        let ntt = NttTables::new(16);
        let orig = vec![Fp::new(7), Fp::new(11), Fp::new(13)];
        let mut buf = orig.clone();
        assert!(CpuWideRowEncoder::sequential().forward_rows(&mut buf, 2, &ntt).is_err());
        assert_eq!(buf, orig);
        let mut ok_len = vec![Fp::new(5); 16];
        let orig_ok = ok_len.clone();
        assert!(CpuWideRowEncoder::sequential().forward_rows(&mut ok_len, 17, &ntt).is_err());
        assert_eq!(ok_len, orig_ok);
    }

    #[cfg(all(feature = "gpu-metal", not(feature = "gpu-cuda")))]
    #[test]
    fn metal_wide_matches_cpu_exact_across_all_b6b_logs_and_chunks() {
        let _stats_lock = METAL_WIDE_STATS_LOCK.lock().unwrap_or_else(|e| e.into_inner());
        let ntt = NttTables::new(21);
        let cases: &[(usize, u32, usize, usize, usize, usize)] = &[
            // (rows, row_log, width, pads, zero_tail_rows, max_chunk_bytes)
            (3, 1, 1, 0, 0, DEFAULT_MAX_CHUNK_BYTES),
            (5, 5, 16, 4, 1, DEFAULT_MAX_CHUNK_BYTES),
            (4, 11, 1024, 32, 1, DEFAULT_MAX_CHUNK_BYTES),
            (4, 12, 2048, 64, 1, DEFAULT_MAX_CHUNK_BYTES),
            (6, 15, 1024, 120, 2, DEFAULT_MAX_CHUNK_BYTES),
            (4, 16, 2048, 120, 0, DEFAULT_MAX_CHUNK_BYTES),
            // W2 rate-1/8 geometry (68 lanes @ log 18, multi-chunk test)
            (10, 18, 1 << 15, 120, 2, 3 * (1 << 18) * 8),
            // W2 rate-1/32 geometry (paired lanes @ log 20, multi-chunk test)
            (7, 20, 1 << 15, 120, 2, 3 * (1 << 20) * 8),
            // A/H geometry (log 21, width = 2^20 + 275 pads > 2^20, U zero tail, multi-chunk)
            (5, 21, 1 << 20, 275, 2, 2 * (1 << 21) * 8),
        ];
        reset_metal_wide_stats();
        for &(rows, row_log, width, pads, ztail, chunk_b) in cases {
            let input = seeded_rows(rows, row_log, width, pads, 0xB6B0_0000 ^ (row_log as u64), ztail);
            let mut cpu = input.clone();
            let mut gpu = input;
            CpuWideRowEncoder::parallel().forward_rows(&mut cpu, row_log, &ntt).unwrap();
            MetalWideRowEncoder::with_max_chunk_bytes(chunk_b)
                .forward_rows(&mut gpu, row_log, &ntt)
                .unwrap();
            assert_eq!(cpu, gpu, "mismatch at rows={rows} row_log={row_log}");
        }
        let (calls, chunks, rows, _words, _secs) = metal_wide_stats();
        assert_eq!(calls, cases.len() as u64);
        assert!(chunks > calls, "multi-chunk splitting must exercise >1 chunk");
        assert_eq!(rows, cases.iter().map(|c| c.0 as u64).sum::<u64>());
    }

    #[test]
    fn backend_selector_is_capped_by_gpu_gate() {
        assert_eq!(WideBackendMode::resolve(None, false).unwrap(), WideBackendMode::CpuSequential);
        assert_eq!(WideBackendMode::resolve(Some("metal"), false).unwrap(), WideBackendMode::CpuSequential);
        assert_eq!(WideBackendMode::resolve(Some("1"), false).unwrap(), WideBackendMode::CpuSequential);
        assert_eq!(WideBackendMode::resolve(Some("cpu-par"), false).unwrap(), WideBackendMode::CpuParallel);
        assert_eq!(WideBackendMode::resolve(None, true).unwrap(), WideBackendMode::Metal);
        assert_eq!(WideBackendMode::resolve(Some("metal"), true).unwrap(), WideBackendMode::Metal);
        assert_eq!(WideBackendMode::resolve(Some("0"), true).unwrap(), WideBackendMode::CpuSequential);
        assert!(WideBackendMode::resolve(Some("metal-strict"), true).is_err());

        // CUDA target selector checks
        assert_eq!(WideBackendMode::resolve_for_target(None, false, true).unwrap(), WideBackendMode::Cuda);
        assert_eq!(WideBackendMode::resolve_for_target(Some("cuda"), false, true).unwrap(), WideBackendMode::Cuda);
        assert_eq!(WideBackendMode::resolve_for_target(Some("gpu"), false, true).unwrap(), WideBackendMode::Cuda);
        assert_eq!(WideBackendMode::resolve_for_target(Some("1"), false, true).unwrap(), WideBackendMode::Cuda);
        assert_eq!(WideBackendMode::resolve_for_target(Some("cpu"), false, true).unwrap(), WideBackendMode::CpuSequential);
        assert_eq!(WideBackendMode::resolve_for_target(Some("cpu-par"), false, true).unwrap(), WideBackendMode::CpuParallel);
        assert_eq!(WideBackendMode::resolve_for_target(Some("cuda"), false, false).unwrap(), WideBackendMode::CpuSequential);
        assert_eq!(WideBackendMode::resolve_for_target(Some("metal"), false, true).unwrap(), WideBackendMode::CpuSequential);
        assert_eq!(WideBackendMode::resolve_for_target(Some("cuda"), true, false).unwrap(), WideBackendMode::CpuSequential);
        assert_eq!(WideBackendMode::resolve_bat_for_target(None, false, true).unwrap(), WideBackendMode::Cuda);
        assert_eq!(WideBackendMode::resolve_bat_for_target(Some("cuda"), false, false).unwrap(), WideBackendMode::CpuParallel);
        assert_eq!(WideBackendMode::resolve_bat_for_target(Some("metal"), false, true).unwrap(), WideBackendMode::CpuParallel);
        assert_eq!(WideBackendMode::resolve_bat_for_target(Some("cuda"), true, false).unwrap(), WideBackendMode::CpuParallel);
        // [CUDA-AUDIT F1 & F9] HL_GPU_REQUIRED=1 and missing feature must fail closed, never silently run CPU:
        assert!(WideBackendMode::resolve_with_req(None, false, true, false, true).is_err());
        assert!(WideBackendMode::resolve_with_req(None, false, false, false, true).is_err());
        assert!(WideBackendMode::resolve_with_req(Some("cuda"), false, false, false, false).is_err());
        assert!(WideBackendMode::resolve_with_req(Some("cuda"), false, true, false, true).is_err());
        assert!(WideBackendMode::resolve_with_req(Some("gpu"), false, true, false, true).is_err());
        assert!(WideBackendMode::resolve_with_req(Some("metal"), false, true, true, false).is_err());
        assert!(WideBackendMode::resolve_bat_with_req(None, false, true, false, true).is_err());
        assert!(WideBackendMode::resolve_bat_with_req(None, false, false, false, true).is_err());
        assert!(WideBackendMode::resolve_bat_with_req(Some("cuda"), false, false, false, false).is_err());
        assert!(WideBackendMode::resolve_bat_with_req(Some("cuda"), false, true, false, true).is_err());
        assert!(WideBackendMode::resolve_bat_with_req(Some("gpu"), false, true, false, true).is_err());
        assert_eq!(WideBackendMode::resolve_with_req(Some("cuda"), false, true, false, false).unwrap(), WideBackendMode::CpuSequential);
        assert_eq!(WideBackendMode::resolve_bat_with_req(Some("cuda"), false, true, false, false).unwrap(), WideBackendMode::CpuParallel);
    }

    #[test]
    fn bat_backend_selector_stays_parallel_when_metal_disabled() {
        for off in [None, Some(""), Some("1"), Some("metal"), Some("gpu"), Some("cpu-par"), Some("rayon")] {
            assert_eq!(WideBackendMode::resolve_bat(off, false).unwrap(), WideBackendMode::CpuParallel);
        }
        for seq in [Some("0"), Some("cpu"), Some("cpu-seq")] {
            assert_eq!(WideBackendMode::resolve_bat(seq, false).unwrap(), WideBackendMode::CpuSequential);
            assert_eq!(WideBackendMode::resolve_bat(seq, true).unwrap(), WideBackendMode::CpuSequential);
        }
        for on in [None, Some(""), Some("1"), Some("metal"), Some("gpu")] {
            assert_eq!(WideBackendMode::resolve_bat(on, true).unwrap(), WideBackendMode::Metal);
        }
        for par in [Some("cpu-par"), Some("rayon")] {
            assert_eq!(WideBackendMode::resolve_bat(par, true).unwrap(), WideBackendMode::CpuParallel);
        }
        assert!(WideBackendMode::resolve_bat(Some("metal-strict"), false).is_err());
        assert!(WideBackendMode::resolve_bat(Some("metal-strict"), true).is_err());
    }

    #[cfg(all(feature = "gpu-metal", not(feature = "gpu-cuda")))]
    #[test]
    fn bat_batch_next_fault_injection_preserves_parity_and_required_gate() {
        use crate::field::Fp2;
        use zk60_b6b_opening_dev::{
            row_fold::{
                native::{
                    Coins, Error as B6bError, Geometry as B6bGeometry,
                    WideEncodeError as B6bWideEncodeError, WideRowEncoder as B6bWideRowEncoder,
                },
                Batch, PadPolicy, Published,
            },
            EvalSite, Layout as WideLayout, LogicalPart, RowUnion,
        };
        struct FaultBatEncoder {
            enc: MetalWideRowEncoder,
            fault: Option<ChunkFault>,
        }
        impl B6bWideRowEncoder for FaultBatEncoder {
            fn forward_rows(
                &self,
                coeff_rows: &mut [Fp],
                row_log: u32,
                ntt: &NttTables,
            ) -> Result<(), B6bWideEncodeError> {
                self.enc
                    .forward_rows_optional_with_fault(coeff_rows, row_log, ntt, self.fault)
                    .map_err(|e| B6bWideEncodeError(e.0))
            }
        }
        let _stats_lock = METAL_WIDE_STATS_LOCK.lock().unwrap_or_else(|e| e.into_inner());
        let _local = crate::gpu::LocalDeclinesGuard::enter();
        let f2 = |a, b| Fp2::new(Fp::new(a), Fp::new(b));
        let a_lay = WideLayout::new(3, 18, 2).unwrap();
        let h_lay = WideLayout::new(3, 9, 1).unwrap();
        let union = RowUnion::new(a_lay, h_lay).unwrap();
        let a_words = a_lay
            .pack_owned(
                (0..18).map(|i| Fp::new(12 * i + 1)).collect(),
                &[[Fp::new(32), Fp::new(38)], [Fp::new(13), Fp::new(44)]],
                || Fp::new(9),
            )
            .unwrap();
        let mut h_data: Vec<_> = (0..9).map(|i| Fp::new(16 * i + 1)).collect();
        h_data[8] = h_data[7].neg();
        let h_words = h_lay
            .pack_owned(h_data, &[[Fp::new(16), Fp::new(77)]], || Fp::new(21))
            .unwrap();
        let q = [f2(13, 9), f2(5, 2), f2(12, 18)];
        let two = [LogicalPart { offset: 5, log: 3, coefficient: f2(1, 33), point: Some(&q) }];
        let four = [
            LogicalPart { offset: 1, log: 2, coefficient: f2(31, 8), point: Some(&q[1..]) },
            LogicalPart { offset: 5, log: 2, coefficient: f2(7, 6), point: Some(&q[1..]) },
        ];
        let a_claims = a_lay
            .eval_claims(&[
                EvalSite { ordinal: 0, parts: &two, mask_coefficient: f2(2, 3) },
                EvalSite { ordinal: 1, parts: &four, mask_coefficient: f2(5, 7) },
            ])
            .unwrap();
        let h_claims = h_lay
            .eval_claims(&[EvalSite { ordinal: 0, parts: &four, mask_coefficient: f2(4, 9) }])
            .unwrap();
        let balance = h_lay
            .data_claim(&[LogicalPart { offset: 7, log: 1, coefficient: Fp2::U, point: None }], false)
            .unwrap();
        let aa = [
            Published { claim: &a_claims[0], value: a_claims[0].evaluate(&a_words).unwrap(), weight: f2(15, 30) },
            Published { claim: &a_claims[1], value: a_claims[1].evaluate(&a_words).unwrap(), weight: f2(43, 24) },
        ];
        let hh = [
            Published { claim: &h_claims[0], value: h_claims[0].evaluate(&h_words).unwrap(), weight: f2(19, 29) },
            Published { claim: &balance, value: Fp2::ZERO, weight: f2(27, 15) },
        ];
        let batch = Batch::new(union, &aa, &hh).unwrap();
        let src_pol = PadPolicy { words_per_row: 3, sample_count: 3 };
        let next_pol = PadPolicy { words_per_row: 2, sample_count: 2 };
        let geo = B6bGeometry::new(&batch, src_pol, 4, 8, next_pol, 4).unwrap();
        let ntt = NttTables::new(4);
        let mut coins = Coins::from_os().unwrap();
        let a = geo.commit_a(&a_words, &ntt, &mut coins).unwrap();
        let h = geo.commit_h(&h_words, &ntt, &mut coins).unwrap();
        let parent = [0x5Au8; 32];
        let (rung, _) = geo.prove_first(&batch, parent, &a, &h, &ntt, &mut coins).unwrap();
        let pending = geo.replay_first(&batch, parent, a.root(), h.root(), &rung).unwrap();

        let expected = pending.batch_next(&ntt).unwrap();
        let metal_enc = FaultBatEncoder { enc: MetalWideRowEncoder::default(), fault: None };
        let got_metal = pending.batch_next_with(&ntt, &metal_enc).unwrap();
        assert_eq!(got_metal.target(), expected.target());
        assert_eq!(got_metal.transcript().state(), expected.transcript().state());
        for r in 0..geo.first_shapes().2.logical_rows() {
            assert_eq!(got_metal.row_weights(r), expected.row_weights(r));
        }

        // Single-chunk and two-chunk 2-row BAT transform faulted strictly before download:
        // HL_GPU_REQUIRED=0 -> clean suffix CPU fallback, exact parity, 1 decline each.
        for (idx, (chunk_bytes, fault)) in [
            (DEFAULT_MAX_CHUNK_BYTES, ChunkFault::BeforeDownload(0)),
            ((1usize << 4) * 8, ChunkFault::BeforeDownload(1)),
        ]
        .into_iter()
        .enumerate()
        {
            let _req = crate::gpu::RequiredGuard::set(Some(false));
            let fb0 = metal_wide_fallbacks();
            let fault_enc = FaultBatEncoder {
                enc: MetalWideRowEncoder::with_max_chunk_bytes(chunk_bytes),
                fault: Some(fault),
            };
            let got_fb = pending.batch_next_with(&ntt, &fault_enc).unwrap();
            assert_eq!(got_fb.target(), expected.target());
            for r in 0..geo.first_shapes().2.logical_rows() {
                assert_eq!(got_fb.row_weights(r), expected.row_weights(r));
            }
            assert_eq!(metal_wide_fallbacks(), fb0 + 1);
            assert_eq!(crate::gpu::declines(), idx + 1);
        }

        // HL_GPU_REQUIRED=1 -> fail closed with Error::Backend (both single- and two-chunk).
        for (chunk_bytes, fault) in [
            (DEFAULT_MAX_CHUNK_BYTES, ChunkFault::BeforeDownload(0)),
            ((1usize << 4) * 8, ChunkFault::BeforeDownload(1)),
        ] {
            let _req = crate::gpu::RequiredGuard::set(Some(true));
            let fault_enc = FaultBatEncoder {
                enc: MetalWideRowEncoder::with_max_chunk_bytes(chunk_bytes),
                fault: Some(fault),
            };
            let err = pending.batch_next_with(&ntt, &fault_enc);
            assert!(matches!(err, Err(B6bError::Backend)));
        }
    }

    #[cfg(all(feature = "gpu-metal", not(feature = "gpu-cuda")))]
    #[test]
    fn mid_chunk_fallback_preserves_completed_prefix_and_respects_required() {
        let _stats_lock = METAL_WIDE_STATS_LOCK.lock().unwrap_or_else(|e| e.into_inner());
        let _local = crate::gpu::LocalDeclinesGuard::enter();
        let ntt = NttTables::new(16);
        let input = seeded_rows(9, 16, 1 << 14, 120, 0xF00D_1234, 1);
        let mut expected = input.clone();
        CpuWideRowEncoder::parallel().forward_rows(&mut expected, 16, &ntt).unwrap();

        // Chunk size = 3 rows -> 3 chunks total (3 * 2^16 = 196,608 words per chunk).
        let chunk_words = 3 * (1usize << 16);
        let enc = MetalWideRowEncoder::with_max_chunk_bytes(chunk_words * 8);

        // (a) Direct device-chunk check: injected failure INSIDE device path before download
        //     at chunk 1 returns completed_words == chunk_words with prefix transformed and
        //     suffix 100% pristine (identical to original input).
        {
            let mut probe = input.clone();
            let (completed, _err) = enc
                .forward_rows_device_chunks(&mut probe, 16, &ntt, Some(ChunkFault::BeforeDownload(1)))
                .expect_err("BeforeDownload(1) must return Err");
            assert_eq!(completed, chunk_words);
            assert_eq!(&probe[..completed], &expected[..completed], "completed prefix must match exact NTT");
            assert_eq!(&probe[completed..], &input[completed..], "uncompleted suffix must remain pristine");
        }

        // (b) Both BetweenChunks(1) and BeforeDownload(1) under HL_GPU_REQUIRED=0 fall back
        //     cleanly on only the pristine suffix and match pure CPU word-for-word.
        for (idx, fault) in [ChunkFault::BetweenChunks(1), ChunkFault::BeforeDownload(1)].into_iter().enumerate() {
            let _req = crate::gpu::RequiredGuard::set(Some(false));
            let before_fb = metal_wide_fallbacks();
            let mut got = input.clone();
            enc.forward_rows_optional_with_fault(&mut got, 16, &ntt, Some(fault))
                .expect("optional GPU must fall back cleanly on untouched suffix");
            assert_eq!(got, expected, "mid-chunk fallback output mismatch for {fault:?}");
            assert_eq!(metal_wide_fallbacks(), before_fb + 1);
            assert_eq!(crate::gpu::declines(), idx + 1);
        }

        // (c) Both fault modes under HL_GPU_REQUIRED=1 fail closed with Err, never touching CPU
        //     and never incrementing metal_wide_fallbacks() (matching its doc contract).
        for fault in [ChunkFault::BetweenChunks(1), ChunkFault::BeforeDownload(1)] {
            let _req = crate::gpu::RequiredGuard::set(Some(true));
            let before_fb = metal_wide_fallbacks();
            let mut got = input.clone();
            let err = enc.forward_rows_optional_with_fault(&mut got, 16, &ntt, Some(fault));
            assert!(err.is_err(), "HL_GPU_REQUIRED=1 must fail closed for {fault:?}");
            assert_eq!(metal_wide_fallbacks(), before_fb, "HL_GPU_REQUIRED=1 refusal must not increment fallbacks");
            assert_eq!(&got[chunk_words..], &input[chunk_words..], "failed suffix must stay untouched");
        }
    }
}
