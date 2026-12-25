//! Standalone Metal prover backend for full wide-oracle commitments
//! (`wide/row_fold/native.rs::WideOracleCommitter`) on the unregistered
//! public-content development profile `w16b6b-dev-only`.
//!
//! Contract (Batch 4, 2026-11-30):
//! - Prover-only trait [`zk60_b6b_opening_dev::row_fold::native::WideOracleCommitter`].
//!   Verifier and replay paths (`Tower::verify`, `block_compact::verify`,
//!   `zkp-core`) never touch this module.
//! - Randomness stays strictly on the CPU: `Oracle::commit_with_committer` draws
//!   all `domain` 32-byte salts from `Coins` in the exact original order before
//!   calling `commit_oracle`, and this backend only uploads those pre-drawn salts
//!   (`OracleKernel.lean`'s pre-drawn salting model).
//! - Fuses `prepare_coeffs` (canonical `< P` check + `(D(z) + (z^w - 1)P(z))`
//!   coset scaling), forward NTT (reusing `metal_wide.rs`'s existing `ScratchPair`,
//!   twiddle cache, and `k_wide_ntt_{head,tail}` kernels), single-chunk keyed
//!   BLAKE3 column hashing (`<= 128` physical rows = `<= 1,024 B/col`), leaf
//!   salting, and the full Merkle tree on the GPU in row-streaming chunks.
//! - Isolation: touches zero lines of `src/gpu/metal.rs` and zero lines of
//!   `zkp-core/`. Reuses `metal_wide.rs`'s existing `256 + 256 = 512 MiB`
//!   `ScratchPair` and frees transient `merkle_buf` + `salts_buf` before
//!   releasing the `WideNttSession` lock (`0 MiB` transient buffers linger).
//! - GPU discipline: compiled only under `all(feature = "gpu-metal", not(feature
//!   = "gpu-cuda"))`; active only when `HL_GPU=1` (and respecting
//!   `HL_B6B_WIDE_COMMIT` / `HL_B6B_WIDE_NTT`). Semantic input errors
//!   (`WideCommitError::NonCanonical`, `Geometry`) never fall back to CPU. Device
//!   errors or unsupported shapes (`physical_rows > 128`, `code_log > 22`) fail
//!   closed when `HL_GPU_REQUIRED=1` and cleanly fall back to
//!   [`CpuWideOracleCommitter`] when `HL_GPU_REQUIRED=0`.

use crate::field::Fp;
use crate::ntt::NttTables;
use std::sync::atomic::{AtomicU64, Ordering};
use zk60_b6b_opening_dev::row_fold::native::{
    CpuWideOracleCommitter, OracleCommitInput, WideCommitError, WideOracleCommitter,
};
use zkp_core::merkle::MerkleTree;

/// Maximum physical base-field rows supported by single-chunk BLAKE3 column
/// hashing (`128 * 8 = 1,024` bytes = one BLAKE3 chunk). Installed B6b oracles
/// are `A = 36` (`288 B`), `H = 42` (`336 B`), and `W2 = 68` (`544 B`).
pub const MAX_SINGLE_CHUNK_ROWS: usize = 128;

/// [D109] Maximum physical base-field rows supported by single-chunk salted-column
/// BLAKE3 leaf hashing (`32 + 124 * 8 = 1,024` bytes = one BLAKE3 chunk).
/// Installed B6b/J oracles are `A = 36` (`320 B`), `H = 42` (`368 B`), and `W2 = 68` (`576 B`).
pub const MAX_SINGLE_CHUNK_SALTED_ROWS: usize = 124;

/// Default maximum bytes per temporary NTT scratch buffer (`256 MiB`, matching
/// `metal_wide::DEFAULT_MAX_CHUNK_BYTES`).
pub const DEFAULT_MAX_CHUNK_BYTES: usize = crate::gpu::metal_wide::DEFAULT_MAX_CHUNK_BYTES;

static WIDE_COMMIT_METAL_CALLS: AtomicU64 = AtomicU64::new(0);
static WIDE_COMMIT_METAL_CHUNKS: AtomicU64 = AtomicU64::new(0);
static WIDE_COMMIT_METAL_ROWS: AtomicU64 = AtomicU64::new(0);
static WIDE_COMMIT_METAL_FALLBACKS: AtomicU64 = AtomicU64::new(0);
static WIDE_COMMIT_METAL_NANOS: AtomicU64 = AtomicU64::new(0);

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct WideCommitMetalStats {
    pub calls: u64,
    pub chunks: u64,
    pub rows: u64,
    pub fallbacks: u64,
    pub nanos: u64,
}

pub fn wide_commit_metal_stats() -> WideCommitMetalStats {
    WideCommitMetalStats {
        calls: WIDE_COMMIT_METAL_CALLS.load(Ordering::Relaxed),
        chunks: WIDE_COMMIT_METAL_CHUNKS.load(Ordering::Relaxed),
        rows: WIDE_COMMIT_METAL_ROWS.load(Ordering::Relaxed),
        fallbacks: WIDE_COMMIT_METAL_FALLBACKS.load(Ordering::Relaxed),
        nanos: WIDE_COMMIT_METAL_NANOS.load(Ordering::Relaxed),
    }
}

pub fn reset_wide_commit_metal_stats() {
    WIDE_COMMIT_METAL_CALLS.store(0, Ordering::Relaxed);
    WIDE_COMMIT_METAL_CHUNKS.store(0, Ordering::Relaxed);
    WIDE_COMMIT_METAL_ROWS.store(0, Ordering::Relaxed);
    WIDE_COMMIT_METAL_FALLBACKS.store(0, Ordering::Relaxed);
    WIDE_COMMIT_METAL_NANOS.store(0, Ordering::Relaxed);
}

static WIDE_COMMIT_CUDA_CALLS: AtomicU64 = AtomicU64::new(0);
static WIDE_COMMIT_CUDA_CHUNKS: AtomicU64 = AtomicU64::new(0);
static WIDE_COMMIT_CUDA_ROWS: AtomicU64 = AtomicU64::new(0);
static WIDE_COMMIT_CUDA_FALLBACKS: AtomicU64 = AtomicU64::new(0);
static WIDE_COMMIT_CUDA_NANOS: AtomicU64 = AtomicU64::new(0);

pub type WideCommitCudaStats = WideCommitMetalStats;

pub fn wide_commit_cuda_stats() -> WideCommitCudaStats {
    WideCommitCudaStats {
        calls: WIDE_COMMIT_CUDA_CALLS.load(Ordering::Relaxed),
        chunks: WIDE_COMMIT_CUDA_CHUNKS.load(Ordering::Relaxed),
        rows: WIDE_COMMIT_CUDA_ROWS.load(Ordering::Relaxed),
        fallbacks: WIDE_COMMIT_CUDA_FALLBACKS.load(Ordering::Relaxed),
        nanos: WIDE_COMMIT_CUDA_NANOS.load(Ordering::Relaxed),
    }
}

pub fn reset_wide_commit_cuda_stats() {
    WIDE_COMMIT_CUDA_CALLS.store(0, Ordering::Relaxed);
    WIDE_COMMIT_CUDA_CHUNKS.store(0, Ordering::Relaxed);
    WIDE_COMMIT_CUDA_ROWS.store(0, Ordering::Relaxed);
    WIDE_COMMIT_CUDA_FALLBACKS.store(0, Ordering::Relaxed);
    WIDE_COMMIT_CUDA_NANOS.store(0, Ordering::Relaxed);
}

#[cfg(all(test, feature = "gpu-metal", not(feature = "gpu-cuda")))]
static WIDE_COMMIT_STATS_LOCK: std::sync::Mutex<()> = std::sync::Mutex::new(());

/// Runtime selection for the B6b full-oracle wide committer.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WideCommitBackendMode {
    Cpu,
    Metal,
    Cuda,
}

/// Pure selector helper, mirroring `metal_first_fold::select_first_fold_mode_from_parts`
/// and honoring `HL_B6B_WIDE_NTT=cpu*` in auto mode so existing CPU-mode harnesses
/// stay on CPU without extra environment variables.
pub fn select_wide_commit_mode_from_parts(
    metal_compiled: bool,
    gpu_enabled: bool,
    gpu_required: bool,
    commit_override: Option<&str>,
    wide_ntt_override: Option<&str>,
) -> Result<WideCommitBackendMode, String> {
    select_wide_commit_mode_for_target(
        metal_compiled,
        false,
        gpu_enabled,
        gpu_required,
        commit_override,
        wide_ntt_override,
    )
}

pub fn select_wide_commit_mode_for_target(
    metal_compiled: bool,
    cuda_compiled: bool,
    gpu_enabled: bool,
    gpu_required: bool,
    commit_override: Option<&str>,
    wide_ntt_override: Option<&str>,
) -> Result<WideCommitBackendMode, String> {
    let any_gpu_compiled = cuda_compiled || metal_compiled;
    let target_mode = if cuda_compiled {
        WideCommitBackendMode::Cuda
    } else {
        WideCommitBackendMode::Metal
    };
    if let Some(raw) = commit_override {
        let v = raw.trim().to_ascii_lowercase();
        match v.as_str() {
            "" | "auto" => {}
            "0" | "cpu" => return Ok(WideCommitBackendMode::Cpu),
            "metal" => {
                if !metal_compiled {
                    return Err(
                        "HL_B6B_WIDE_COMMIT=metal requested, but binary was built without gpu-metal (or with gpu-cuda)"
                            .to_string(),
                    );
                }
                if !gpu_enabled {
                    if gpu_required {
                        return Err(
                            "HL_B6B_WIDE_COMMIT=metal requested with HL_GPU_REQUIRED=1, but HL_GPU is not enabled"
                                .to_string(),
                        );
                    }
                    return Ok(WideCommitBackendMode::Cpu);
                }
                return Ok(WideCommitBackendMode::Metal);
            }
            "cuda" => {
                if !cuda_compiled {
                    return Err(
                        "HL_B6B_WIDE_COMMIT=cuda requested, but binary was built without gpu-cuda"
                            .to_string(),
                    );
                }
                if !gpu_enabled {
                    if gpu_required {
                        return Err(
                            "HL_B6B_WIDE_COMMIT=cuda requested with HL_GPU_REQUIRED=1, but HL_GPU is not enabled"
                                .to_string(),
                        );
                    }
                    return Ok(WideCommitBackendMode::Cpu);
                }
                return Ok(WideCommitBackendMode::Cuda);
            }
            "1" | "gpu" => {
                if !any_gpu_compiled {
                    return Err(
                        "HL_B6B_WIDE_COMMIT=gpu requested, but binary was built without gpu-cuda or gpu-metal"
                            .to_string(),
                    );
                }
                if !gpu_enabled {
                    if gpu_required {
                        return Err(
                            "HL_B6B_WIDE_COMMIT=gpu requested with HL_GPU_REQUIRED=1, but HL_GPU is not enabled"
                                .to_string(),
                        );
                    }
                    return Ok(WideCommitBackendMode::Cpu);
                }
                return Ok(target_mode);
            }
            other => {
                return Err(format!(
                    "HL_B6B_WIDE_COMMIT={other:?} is invalid (expected auto, cpu, metal, cuda, or gpu)"
                ));
            }
        }
    }
    if let Some(raw_ntt) = wide_ntt_override {
        let v = raw_ntt.trim().to_ascii_lowercase();
        match v.as_str() {
            "" | "1" | "metal" | "cuda" | "gpu" => {}
            "0" | "cpu" | "cpu-seq" | "cpu-par" | "rayon" => return Ok(WideCommitBackendMode::Cpu),
            other => {
                return Err(format!(
                    "HL_B6B_WIDE_NTT: unrecognized mode '{other}' (expected cpu, cpu-par, metal, cuda, or gpu)"
                ));
            }
        }
    }
    if any_gpu_compiled && gpu_enabled {
        Ok(target_mode)
    } else if gpu_required && any_gpu_compiled {
        Err("HL_GPU_REQUIRED=1 with unset HL_B6B_WIDE_COMMIT, but HL_GPU is not enabled".to_string())
    } else {
        Ok(WideCommitBackendMode::Cpu)
    }
}

impl WideCommitBackendMode {
    pub fn from_env() -> Result<Self, String> {
        let cuda_compiled = cfg!(feature = "gpu-cuda");
        let metal_compiled = cfg!(all(feature = "gpu-metal", not(feature = "gpu-cuda")));
        let gpu_enabled = (cuda_compiled || metal_compiled) && crate::gpu::enabled();
        let gpu_required = crate::gpu::required();
        let commit_ov = std::env::var("HL_B6B_WIDE_COMMIT").ok();
        let ntt_ov = std::env::var("HL_B6B_WIDE_NTT").ok();
        let mode = select_wide_commit_mode_for_target(
            metal_compiled,
            cuda_compiled,
            gpu_enabled,
            gpu_required,
            commit_ov.as_deref(),
            ntt_ov.as_deref(),
        )?;
        let explicit_cpu = commit_ov
            .as_deref()
            .is_some_and(|v| matches!(v.trim().to_ascii_lowercase().as_str(), "0" | "cpu"))
            || ntt_ov.as_deref().is_some_and(|v| {
                matches!(v.trim().to_ascii_lowercase().as_str(), "0" | "cpu" | "cpu-seq" | "cpu-par" | "rayon")
            });
        if matches!(mode, WideCommitBackendMode::Cpu) && gpu_required && !explicit_cpu {
            crate::gpu::require_live()?;
        }
        Ok(mode)
    }
}

impl WideOracleCommitter for WideCommitBackendMode {
    fn commit_oracle(
        &self,
        input: &OracleCommitInput<'_>,
        ntt: &NttTables,
    ) -> Result<(Vec<Fp>, MerkleTree), WideCommitError> {
        match self {
            Self::Cpu => CpuWideOracleCommitter.commit_oracle(input, ntt),
            Self::Metal => MetalWideOracleCommitter::default().commit_oracle(input, ntt),
            Self::Cuda => CudaWideOracleCommitter::default().commit_oracle(input, ntt),
        }
    }
}

/// Deterministic fault injection points for verifying optional CPU fallback
/// parity (`HL_GPU_REQUIRED=0`) and fail-closed refusal (`HL_GPU_REQUIRED=1`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CommitFault {
    Begin,
    Chunk(usize),
    BeforeMerkle,
    BeforeDownload,
}

/// Standalone Metal GPU full-oracle committer (coset prepare + forward NTT +
/// single-chunk keyed BLAKE3 column hash + pre-drawn CPU leaf salting + Merkle
/// tree).
#[derive(Clone, Copy, Debug)]
pub struct MetalWideOracleCommitter {
    pub max_chunk_bytes: usize,
    pub fault: Option<CommitFault>,
}

impl Default for MetalWideOracleCommitter {
    fn default() -> Self {
        Self {
            max_chunk_bytes: DEFAULT_MAX_CHUNK_BYTES,
            fault: None,
        }
    }
}

impl MetalWideOracleCommitter {
    pub const fn new() -> Self {
        Self {
            max_chunk_bytes: DEFAULT_MAX_CHUNK_BYTES,
            fault: None,
        }
    }

    pub const fn with_max_chunk_bytes(max_chunk_bytes: usize) -> Self {
        Self {
            max_chunk_bytes,
            fault: None,
        }
    }

    pub const fn with_fault(fault: CommitFault) -> Self {
        Self {
            max_chunk_bytes: DEFAULT_MAX_CHUNK_BYTES,
            fault: Some(fault),
        }
    }

    pub const fn with_chunk_bytes_and_fault(max_chunk_bytes: usize, fault: CommitFault) -> Self {
        Self {
            max_chunk_bytes,
            fault: Some(fault),
        }
    }
}

impl WideOracleCommitter for MetalWideOracleCommitter {
    fn commit_oracle(
        &self,
        input: &OracleCommitInput<'_>,
        ntt: &NttTables,
    ) -> Result<(Vec<Fp>, MerkleTree), WideCommitError> {
        // Geometry validation always runs first; invalid caller shapes never fall back.
        let (rows, domain) = input.validate(ntt)?;
        match self.commit_oracle_device(input, rows, domain, ntt) {
            Ok(out) => Ok(out),
            // Semantic errors and host allocation failures never silently fall back.
            Err(err @ (WideCommitError::NonCanonical | WideCommitError::Geometry(_) | WideCommitError::Allocation)) => {
                Err(err)
            }
            Err(WideCommitError::Backend(msg)) => {
                if crate::gpu::required() {
                    return Err(WideCommitError::Backend(msg));
                }
                WIDE_COMMIT_METAL_FALLBACKS.fetch_add(1, Ordering::Relaxed);
                crate::gpu::declined("b6b_wide_commit", &msg);
                CpuWideOracleCommitter.commit_oracle(input, ntt)
            }
        }
    }
}

/// Standalone CUDA GPU full-oracle committer (coset prepare + forward NTT +
/// single-chunk keyed BLAKE3 column hash + pre-drawn CPU leaf salting + Merkle
/// tree), sharing `cuda.rs`'s device, twiddle cache, and VRAM pool.
#[derive(Clone, Copy, Debug)]
pub struct CudaWideOracleCommitter {
    pub max_chunk_bytes: usize,
    pub fault: Option<CommitFault>,
}

impl Default for CudaWideOracleCommitter {
    fn default() -> Self {
        Self {
            max_chunk_bytes: DEFAULT_MAX_CHUNK_BYTES,
            fault: None,
        }
    }
}

impl CudaWideOracleCommitter {
    pub const fn new() -> Self {
        Self {
            max_chunk_bytes: DEFAULT_MAX_CHUNK_BYTES,
            fault: None,
        }
    }

    pub const fn with_max_chunk_bytes(max_chunk_bytes: usize) -> Self {
        Self {
            max_chunk_bytes,
            fault: None,
        }
    }

    pub const fn with_fault(fault: CommitFault) -> Self {
        Self {
            max_chunk_bytes: DEFAULT_MAX_CHUNK_BYTES,
            fault: Some(fault),
        }
    }

    pub const fn with_chunk_bytes_and_fault(max_chunk_bytes: usize, fault: CommitFault) -> Self {
        Self {
            max_chunk_bytes,
            fault: Some(fault),
        }
    }

    #[cfg(feature = "gpu-cuda")]
    fn commit_oracle_device(
        &self,
        input: &OracleCommitInput<'_>,
        rows: usize,
        domain: usize,
        ntt: &NttTables,
    ) -> Result<(Vec<Fp>, MerkleTree), WideCommitError> {
        let t0 = std::time::Instant::now();
        let (encoded, tree, chunks) = crate::gpu::cuda::cuda_wide_commit_oracle(
            input,
            rows,
            domain,
            ntt,
            self.max_chunk_bytes,
            self.fault,
        )?;
        WIDE_COMMIT_CUDA_CALLS.fetch_add(1, Ordering::Relaxed);
        WIDE_COMMIT_CUDA_CHUNKS.fetch_add(chunks, Ordering::Relaxed);
        WIDE_COMMIT_CUDA_ROWS.fetch_add(rows as u64, Ordering::Relaxed);
        WIDE_COMMIT_CUDA_NANOS.fetch_add(t0.elapsed().as_nanos() as u64, Ordering::Relaxed);
        Ok((encoded, tree))
    }

    #[cfg(not(feature = "gpu-cuda"))]
    fn commit_oracle_device(
        &self,
        _input: &OracleCommitInput<'_>,
        _rows: usize,
        _domain: usize,
        _ntt: &NttTables,
    ) -> Result<(Vec<Fp>, MerkleTree), WideCommitError> {
        Err(WideCommitError::Backend(
            "CudaWideOracleCommitter unavailable: binary built without gpu-cuda feature".into(),
        ))
    }
}

impl WideOracleCommitter for CudaWideOracleCommitter {
    fn commit_oracle(
        &self,
        input: &OracleCommitInput<'_>,
        ntt: &NttTables,
    ) -> Result<(Vec<Fp>, MerkleTree), WideCommitError> {
        let (rows, domain) = input.validate(ntt)?;
        match self.commit_oracle_device(input, rows, domain, ntt) {
            Ok(out) => Ok(out),
            Err(err @ (WideCommitError::NonCanonical | WideCommitError::Geometry(_) | WideCommitError::Allocation)) => {
                Err(err)
            }
            Err(WideCommitError::Backend(msg)) => {
                if crate::gpu::required() {
                    return Err(WideCommitError::Backend(msg));
                }
                WIDE_COMMIT_CUDA_FALLBACKS.fetch_add(1, Ordering::Relaxed);
                crate::gpu::declined("b6b_wide_commit_cuda", &msg);
                CpuWideOracleCommitter.commit_oracle(input, ntt)
            }
        }
    }
}

#[cfg(not(all(feature = "gpu-metal", not(feature = "gpu-cuda"))))]
impl MetalWideOracleCommitter {
    fn commit_oracle_device(
        &self,
        _input: &OracleCommitInput<'_>,
        _rows: usize,
        _domain: usize,
        _ntt: &NttTables,
    ) -> Result<(Vec<Fp>, MerkleTree), WideCommitError> {
        Err(WideCommitError::Backend(
            "MetalWideOracleCommitter unavailable: binary built without gpu-metal feature".into(),
        ))
    }
}

#[cfg(all(feature = "gpu-metal", not(feature = "gpu-cuda")))]
mod metal_impl {
    use super::*;
    use crate::gpu::metal_wide::{
        acquire_wide_ntt_session, alloc_shared_buf, download_fp_slice, shared_device, shared_queue,
        MAX_WIDE_ROW_LOG,
    };
    use metal::{
        Buffer, CompileOptions, ComputePipelineState, MTLCommandBufferStatus, MTLSize,
    };
    use rayon::prelude::*;
    use std::collections::HashMap;
    use std::ffi::c_void;
    use std::sync::{Mutex, OnceLock};
    use std::time::Instant;
    use zkp_core::merkle::Digest;
    use zkp_core::pcs::coset_powers;

    const TG_SIZE: u64 = 256;
    const PAR_COPY_MIN_WORDS: usize = 1 << 20;
    const PAR_COPY_MIN_DIGESTS: usize = 1 << 15;
    const PAR_COPY_CHUNK_DIGESTS: usize = 1 << 13;
    const MAX_COSET_CACHE_ENTRIES: usize = 32;

    const WIDE_COMMIT_MSL: &str = r#"
#include <metal_stdlib>
using namespace metal;

constant ulong GL_P = 0xFFFFFFFF00000001UL;
constant ulong GL_EPS = 0xFFFFFFFFUL;

inline ulong gl_canon(ulong v) { return v >= GL_P ? v - GL_P : v; }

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

struct PrepareArgs {
    uint c_rows;
    uint row_start;
    uint base_rows;
    uint width;
    uint pads_per_row;
    uint extra_prefix;
    uint raw_stride;
    uint domain;
};

kernel void k_prepare_coeffs_coset(
    device const ulong *raw_buf [[buffer(0)]],
    device const ulong *coset [[buffer(1)]],
    device ulong *dst_src [[buffer(2)]],
    device atomic_uint *noncanon_flag [[buffer(3)]],
    constant PrepareArgs &args [[buffer(4)]],
    uint2 gid [[thread_position_in_grid]]
) {
    uint col = gid.x;
    uint local_r = gid.y;
    if (col >= args.domain || local_r >= args.c_rows) {
        return;
    }
    uint global_r = args.row_start + local_r;
    uint msg_limit = (global_r < args.base_rows) ? args.width : args.extra_prefix;
    ulong raw_base = ulong(local_r) * ulong(args.raw_stride);
    ulong coeff = 0UL;
    if (col < args.width) {
        ulong m = (col < msg_limit) ? raw_buf[raw_base + ulong(col)] : 0UL;
        if (m >= GL_P) {
            atomic_fetch_or_explicit(noncanon_flag, 1u, memory_order_relaxed);
            m = 0UL;
        }
        if (col < args.pads_per_row) {
            ulong p = raw_buf[raw_base + ulong(args.width) + ulong(col)];
            if (p >= GL_P) {
                atomic_fetch_or_explicit(noncanon_flag, 1u, memory_order_relaxed);
                p = 0UL;
            }
            coeff = gl_sub(m, p);
        } else {
            coeff = m;
        }
    } else if (col < args.width + args.pads_per_row) {
        ulong p = raw_buf[raw_base + ulong(col)];
        if (p >= GL_P) {
            atomic_fetch_or_explicit(noncanon_flag, 1u, memory_order_relaxed);
            p = 0UL;
        }
        coeff = p;
    }
    ulong out_val = (coeff == 0UL) ? 0UL : gl_mul(coeff, coset[col]);
    dst_src[ulong(local_r) * ulong(args.domain) + ulong(col)] = out_val;
}

// ---------------------------------------------------------------------------
// Exact BLAKE3 single-chunk / 64-byte compression (unkeyed and keyed modes)
// ---------------------------------------------------------------------------

constant uint B3_IV[8] = {
    0x6A09E667u, 0xBB67AE85u, 0x3C6EF372u, 0xA54FF53Au,
    0x510E527Fu, 0x9B05688Cu, 0x1F83D9ABu, 0x5BE0CD19u
};

constant uint B3_CHUNK_START = 1u;
constant uint B3_CHUNK_END   = 2u;
constant uint B3_ROOT        = 8u;
constant uint B3_KEYED_HASH  = 16u;

inline uint rotr32(uint x, uint n) {
    return (x >> n) | (x << (32u - n));
}

inline void b3_g(thread uint *s, uint a, uint b, uint c, uint d, uint mx, uint my) {
    s[a] = s[a] + s[b] + mx;
    s[d] = rotr32(s[d] ^ s[a], 16u);
    s[c] = s[c] + s[d];
    s[b] = rotr32(s[b] ^ s[c], 12u);
    s[a] = s[a] + s[b] + my;
    s[d] = rotr32(s[d] ^ s[a], 8u);
    s[c] = s[c] + s[d];
    s[b] = rotr32(s[b] ^ s[c], 7u);
}

inline void b3_round(thread uint *s, thread const uint *m) {
    b3_g(s, 0u, 4u,  8u, 12u, m[0],  m[1]);
    b3_g(s, 1u, 5u,  9u, 13u, m[2],  m[3]);
    b3_g(s, 2u, 6u, 10u, 14u, m[4],  m[5]);
    b3_g(s, 3u, 7u, 11u, 15u, m[6],  m[7]);
    b3_g(s, 0u, 5u, 10u, 15u, m[8],  m[9]);
    b3_g(s, 1u, 6u, 11u, 12u, m[10], m[11]);
    b3_g(s, 2u, 7u,  8u, 13u, m[12], m[13]);
    b3_g(s, 3u, 4u,  9u, 14u, m[14], m[15]);
}

inline void b3_permute(thread uint *m) {
    uint t0  = m[2];
    uint t1  = m[6];
    uint t2  = m[3];
    uint t3  = m[10];
    uint t4  = m[7];
    uint t5  = m[0];
    uint t6  = m[4];
    uint t7  = m[13];
    uint t8  = m[1];
    uint t9  = m[11];
    uint t10 = m[12];
    uint t11 = m[5];
    uint t12 = m[9];
    uint t13 = m[14];
    uint t14 = m[15];
    uint t15 = m[8];
    m[0] = t0;   m[1] = t1;   m[2] = t2;   m[3] = t3;
    m[4] = t4;   m[5] = t5;   m[6] = t6;   m[7] = t7;
    m[8] = t8;   m[9] = t9;   m[10] = t10; m[11] = t11;
    m[12] = t12; m[13] = t13; m[14] = t14; m[15] = t15;
}

inline void b3_compress(thread uint *cv, thread uint *m, uint block_len, uint flags) {
    uint s[16];
    for (uint i = 0u; i < 8u; ++i) {
        s[i] = cv[i];
    }
    s[8]  = B3_IV[0];
    s[9]  = B3_IV[1];
    s[10] = B3_IV[2];
    s[11] = B3_IV[3];
    s[12] = 0u; // counter_lo = 0 (single chunk <= 1024 B or 64-byte leaf/node hash)
    s[13] = 0u; // counter_hi = 0
    s[14] = block_len;
    s[15] = flags;

    b3_round(s, m); b3_permute(m);
    b3_round(s, m); b3_permute(m);
    b3_round(s, m); b3_permute(m);
    b3_round(s, m); b3_permute(m);
    b3_round(s, m); b3_permute(m);
    b3_round(s, m); b3_permute(m);
    b3_round(s, m);

    for (uint i = 0u; i < 8u; ++i) {
        cv[i] = s[i] ^ s[i + 8u];
    }
}

struct ColChunkArgs {
    uint domain;
    uint c_rows;
    uint is_first_chunk;
    uint col_keyed;
    uint col_key[8];
    uint leaf_keyed;
    uint pad0;
    uint leaf_key[8];
};

// Non-final chunk kernel: c_rows > 0 and c_rows % 8 == 0.
// Reads/writes running CV in merkle_buf[0..domain] (8 u32 words per column).
kernel void k_blake3_col_chunk(
    device const ulong *enc [[buffer(0)]],
    device uint *merkle_buf [[buffer(1)]],
    constant ColChunkArgs &args [[buffer(2)]],
    uint gid [[thread_position_in_grid]]
) {
    if (gid >= args.domain) {
        return;
    }
    ulong col = ulong(gid);
    ulong dom = ulong(args.domain);
    uint mode_flag = (args.col_keyed != 0u) ? B3_KEYED_HASH : 0u;
    uint cv[8];
    if (args.is_first_chunk != 0u) {
        for (uint i = 0u; i < 8u; ++i) {
            cv[i] = (args.col_keyed != 0u) ? args.col_key[i] : B3_IV[i];
        }
    } else {
        ulong off = col * 8UL;
        for (uint i = 0u; i < 8u; ++i) {
            cv[i] = merkle_buf[off + i];
        }
    }
    uint num_blocks = args.c_rows >> 3;
    for (uint b = 0u; b < num_blocks; ++b) {
        uint m[16];
        ulong base_r = ulong(b << 3);
        for (uint j = 0u; j < 8u; ++j) {
            ulong w = enc[(base_r + ulong(j)) * dom + col];
            m[2u * j] = uint(w & 0xFFFFFFFFUL);
            m[2u * j + 1u] = uint(w >> 32);
        }
        uint flags = mode_flag | ((args.is_first_chunk != 0u && b == 0u) ? B3_CHUNK_START : 0u);
        b3_compress(cv, m, 64u, flags);
    }
    ulong off = col * 8UL;
    for (uint i = 0u; i < 8u; ++i) {
        merkle_buf[off + i] = cv[i];
    }
}

// Final chunk kernel: 1 <= c_rows <= 128. Finishes single-chunk column BLAKE3,
// salts with pre-drawn CPU salts_buf[col] under leaf_key, and writes the salted
// leaf into merkle_buf[0..domain] (levels[0]).
kernel void k_blake3_col_final_and_salt(
    device const ulong *enc [[buffer(0)]],
    device const uint *salts_buf [[buffer(1)]],
    device uint *merkle_buf [[buffer(2)]],
    constant ColChunkArgs &args [[buffer(3)]],
    uint gid [[thread_position_in_grid]]
) {
    if (gid >= args.domain) {
        return;
    }
    ulong col = ulong(gid);
    ulong dom = ulong(args.domain);
    ulong off = col * 8UL;
    uint col_mode = (args.col_keyed != 0u) ? B3_KEYED_HASH : 0u;
    uint cv[8];
    if (args.is_first_chunk != 0u) {
        for (uint i = 0u; i < 8u; ++i) {
            cv[i] = (args.col_keyed != 0u) ? args.col_key[i] : B3_IV[i];
        }
    } else {
        for (uint i = 0u; i < 8u; ++i) {
            cv[i] = merkle_buf[off + i];
        }
    }

    uint num_blocks = (args.c_rows + 7u) >> 3;
    for (uint b = 0u; b < num_blocks; ++b) {
        uint r0 = b << 3;
        uint r_in_block = min(8u, args.c_rows - r0);
        uint m[16];
        for (uint j = 0u; j < 8u; ++j) {
            if (j < r_in_block) {
                ulong w = enc[(ulong(r0 + j)) * dom + col];
                m[2u * j] = uint(w & 0xFFFFFFFFUL);
                m[2u * j + 1u] = uint(w >> 32);
            } else {
                m[2u * j] = 0u;
                m[2u * j + 1u] = 0u;
            }
        }
        bool is_first = (args.is_first_chunk != 0u) && (b == 0u);
        bool is_last = (b + 1u == num_blocks);
        uint flags = col_mode
            | (is_first ? B3_CHUNK_START : 0u)
            | (is_last ? (B3_CHUNK_END | B3_ROOT) : 0u);
        b3_compress(cv, m, r_in_block * 8u, flags);
    }

    // Salt column digest with pre-drawn CPU salt: BLAKE3_keyed(leaf_key, cv || salt)
    uint leaf_m[16];
    for (uint i = 0u; i < 8u; ++i) {
        leaf_m[i] = cv[i];
        leaf_m[8u + i] = salts_buf[off + i];
    }
    uint leaf_cv[8];
    uint leaf_mode = (args.leaf_keyed != 0u) ? B3_KEYED_HASH : 0u;
    for (uint i = 0u; i < 8u; ++i) {
        leaf_cv[i] = (args.leaf_keyed != 0u) ? args.leaf_key[i] : B3_IV[i];
    }
    b3_compress(leaf_cv, leaf_m, 64u, leaf_mode | B3_CHUNK_START | B3_CHUNK_END | B3_ROOT);

    for (uint i = 0u; i < 8u; ++i) {
        merkle_buf[off + i] = leaf_cv[i];
    }
}

// [D109] Non-final first chunk kernel for SaltedColumn: c_rows >= 4 and (c_rows - 4) % 8 == 0.
// Starts a single-chunk keyed BLAKE3 state under leaf_key with salt[32] || enc[0..c_rows]
// and stores the running CV in merkle_buf[0..domain].
kernel void k_blake3_salted_first_chunk(
    device const ulong *enc [[buffer(0)]],
    device const uint *salts_buf [[buffer(1)]],
    device uint *merkle_buf [[buffer(2)]],
    constant ColChunkArgs &args [[buffer(3)]],
    uint gid [[thread_position_in_grid]]
) {
    if (gid >= args.domain) {
        return;
    }
    ulong col = ulong(gid);
    ulong dom = ulong(args.domain);
    ulong off = col * 8UL;
    uint mode_flag = (args.leaf_keyed != 0u) ? B3_KEYED_HASH : 0u;
    uint cv[8];
    for (uint i = 0u; i < 8u; ++i) {
        cv[i] = (args.leaf_keyed != 0u) ? args.leaf_key[i] : B3_IV[i];
    }
    uint total_slots = 4u + args.c_rows;
    uint num_blocks = total_slots >> 3;
    for (uint b = 0u; b < num_blocks; ++b) {
        uint s0 = b << 3;
        uint m[16];
        for (uint j = 0u; j < 8u; ++j) {
            uint s = s0 + j;
            if (s < 4u) {
                m[2u * j] = salts_buf[off + 2u * s];
                m[2u * j + 1u] = salts_buf[off + 2u * s + 1u];
            } else {
                ulong w = enc[ulong(s - 4u) * dom + col];
                m[2u * j] = uint(w & 0xFFFFFFFFUL);
                m[2u * j + 1u] = uint(w >> 32);
            }
        }
        uint flags = mode_flag | ((b == 0u) ? B3_CHUNK_START : 0u);
        b3_compress(cv, m, 64u, flags);
    }
    for (uint i = 0u; i < 8u; ++i) {
        merkle_buf[off + i] = cv[i];
    }
}

// [D109] Final chunk kernel for SaltedColumn: computes leaf = BLAKE3_keyed(leaf_key, salt || col_bytes)
// directly in one BLAKE3 chunk (no second salting compression) and writes it to merkle_buf[0..domain].
kernel void k_blake3_salted_final(
    device const ulong *enc [[buffer(0)]],
    device const uint *salts_buf [[buffer(1)]],
    device uint *merkle_buf [[buffer(2)]],
    constant ColChunkArgs &args [[buffer(3)]],
    uint gid [[thread_position_in_grid]]
) {
    if (gid >= args.domain) {
        return;
    }
    ulong col = ulong(gid);
    ulong dom = ulong(args.domain);
    ulong off = col * 8UL;
    uint mode_flag = (args.leaf_keyed != 0u) ? B3_KEYED_HASH : 0u;
    uint cv[8];
    if (args.is_first_chunk != 0u) {
        for (uint i = 0u; i < 8u; ++i) {
            cv[i] = (args.leaf_keyed != 0u) ? args.leaf_key[i] : B3_IV[i];
        }
        uint total_slots = 4u + args.c_rows;
        uint num_blocks = (total_slots + 7u) >> 3;
        for (uint b = 0u; b < num_blocks; ++b) {
            uint s0 = b << 3;
            uint s_in_block = min(8u, total_slots - s0);
            uint m[16];
            for (uint j = 0u; j < 8u; ++j) {
                if (j < s_in_block) {
                    uint s = s0 + j;
                    if (s < 4u) {
                        m[2u * j] = salts_buf[off + 2u * s];
                        m[2u * j + 1u] = salts_buf[off + 2u * s + 1u];
                    } else {
                        ulong w = enc[ulong(s - 4u) * dom + col];
                        m[2u * j] = uint(w & 0xFFFFFFFFUL);
                        m[2u * j + 1u] = uint(w >> 32);
                    }
                } else {
                    m[2u * j] = 0u;
                    m[2u * j + 1u] = 0u;
                }
            }
            bool is_last = (b + 1u == num_blocks);
            uint flags = mode_flag
                | ((b == 0u) ? B3_CHUNK_START : 0u)
                | (is_last ? (B3_CHUNK_END | B3_ROOT) : 0u);
            b3_compress(cv, m, s_in_block * 8u, flags);
        }
    } else {
        for (uint i = 0u; i < 8u; ++i) {
            cv[i] = merkle_buf[off + i];
        }
        uint num_blocks = (args.c_rows + 7u) >> 3;
        for (uint b = 0u; b < num_blocks; ++b) {
            uint r0 = b << 3;
            uint r_in_block = min(8u, args.c_rows - r0);
            uint m[16];
            for (uint j = 0u; j < 8u; ++j) {
                if (j < r_in_block) {
                    ulong w = enc[ulong(r0 + j) * dom + col];
                    m[2u * j] = uint(w & 0xFFFFFFFFUL);
                    m[2u * j + 1u] = uint(w >> 32);
                } else {
                    m[2u * j] = 0u;
                    m[2u * j + 1u] = 0u;
                }
            }
            bool is_last = (b + 1u == num_blocks);
            uint flags = mode_flag | (is_last ? (B3_CHUNK_END | B3_ROOT) : 0u);
            b3_compress(cv, m, r_in_block * 8u, flags);
        }
    }
    for (uint i = 0u; i < 8u; ++i) {
        merkle_buf[off + i] = cv[i];
    }
}

struct MerkleLevelArgs {
    ulong in_offset;
    ulong out_offset;
    uint out_count;
    uint node_keyed;
    uint node_key[8];
};

kernel void k_merkle_level(
    device uint *merkle_buf [[buffer(0)]],
    constant MerkleLevelArgs &args [[buffer(1)]],
    uint gid [[thread_position_in_grid]]
) {
    if (gid >= args.out_count) {
        return;
    }
    ulong idx = ulong(gid);
    ulong src_off = (args.in_offset + 2UL * idx) * 8UL;
    uint m[16];
    for (uint i = 0u; i < 16u; ++i) {
        m[i] = merkle_buf[src_off + i];
    }
    uint cv[8];
    uint mode_flag = (args.node_keyed != 0u) ? B3_KEYED_HASH : 0u;
    for (uint i = 0u; i < 8u; ++i) {
        cv[i] = (args.node_keyed != 0u) ? args.node_key[i] : B3_IV[i];
    }
    b3_compress(cv, m, 64u, mode_flag | B3_CHUNK_START | B3_CHUNK_END | B3_ROOT);
    ulong dst_off = (args.out_offset + idx) * 8UL;
    for (uint i = 0u; i < 8u; ++i) {
        merkle_buf[dst_off + i] = cv[i];
    }
}

struct SingleChunkBytesArgs {
    uint byte_len;
    uint keyed;
    uint key[8];
};

// Direct word-for-word test kernel exercising the exact same b3_compress on
// arbitrary single-chunk byte slices (0 <= byte_len <= 1024), keyed or unkeyed.
kernel void k_blake3_single_chunk_bytes(
    device const uchar *input [[buffer(0)]],
    device uint *out_digest [[buffer(1)]],
    constant SingleChunkBytesArgs &args [[buffer(2)]],
    uint gid [[thread_position_in_grid]]
) {
    if (gid != 0u) {
        return;
    }
    uint cv[8];
    uint mode_flag = (args.keyed != 0u) ? B3_KEYED_HASH : 0u;
    for (uint i = 0u; i < 8u; ++i) {
        cv[i] = (args.keyed != 0u) ? args.key[i] : B3_IV[i];
    }
    if (args.byte_len == 0u) {
        uint m[16];
        for (uint i = 0u; i < 16u; ++i) { m[i] = 0u; }
        b3_compress(cv, m, 0u, mode_flag | B3_CHUNK_START | B3_CHUNK_END | B3_ROOT);
    } else {
        uint num_blocks = (args.byte_len + 63u) >> 6;
        for (uint b = 0u; b < num_blocks; ++b) {
            uint start = b << 6;
            uint blen = min(64u, args.byte_len - start);
            uint m[16];
            for (uint w = 0u; w < 16u; ++w) {
                uint acc = 0u;
                for (uint k = 0u; k < 4u; ++k) {
                    uint pos = w * 4u + k;
                    if (pos < blen) {
                        acc |= uint(input[start + pos]) << (k * 8u);
                    }
                }
                m[w] = acc;
            }
            bool is_first = (b == 0u);
            bool is_last = (b + 1u == num_blocks);
            uint flags = mode_flag
                | (is_first ? B3_CHUNK_START : 0u)
                | (is_last ? (B3_CHUNK_END | B3_ROOT) : 0u);
            b3_compress(cv, m, blen, flags);
        }
    }
    for (uint i = 0u; i < 8u; ++i) {
        out_digest[i] = cv[i];
    }
}
"#;

    #[repr(C)]
    struct PrepareArgs {
        c_rows: u32,
        row_start: u32,
        base_rows: u32,
        width: u32,
        pads_per_row: u32,
        extra_prefix: u32,
        raw_stride: u32,
        domain: u32,
    }

    #[repr(C)]
    struct ColChunkArgs {
        domain: u32,
        c_rows: u32,
        is_first_chunk: u32,
        col_keyed: u32,
        col_key: [u32; 8],
        leaf_keyed: u32,
        pad0: u32,
        leaf_key: [u32; 8],
    }

    #[repr(C)]
    struct MerkleLevelArgs {
        in_offset: u64,
        out_offset: u64,
        out_count: u32,
        node_keyed: u32,
        node_key: [u32; 8],
    }

    #[repr(C)]
    struct SingleChunkBytesArgs {
        byte_len: u32,
        keyed: u32,
        key: [u32; 8],
    }

    struct CommitCtx {
        prepare: ComputePipelineState,
        col_chunk: ComputePipelineState,
        col_final: ComputePipelineState,
        salted_first: ComputePipelineState,
        salted_final: ComputePipelineState,
        merkle_level: ComputePipelineState,
        single_bytes: ComputePipelineState,
        cosets: Mutex<HashMap<(u32, u64), Buffer>>,
    }

    static COMMIT_CTX: OnceLock<Result<CommitCtx, String>> = OnceLock::new();

    fn ctx() -> Result<&'static CommitCtx, WideCommitError> {
        COMMIT_CTX
            .get_or_init(|| {
                objc::rc::autoreleasepool(|| {
                    let device = shared_device().map_err(|e| e.0)?;
                    let opts = CompileOptions::new();
                    let lib = device
                        .new_library_with_source(WIDE_COMMIT_MSL, &opts)
                        .map_err(|e| format!("metal_wide_commit compile: {e}"))?;
                    let make = |name: &str| -> Result<ComputePipelineState, String> {
                        let f = lib
                            .get_function(name, None)
                            .map_err(|e| format!("metal_wide_commit function {name}: {e}"))?;
                        device
                            .new_compute_pipeline_state_with_function(&f)
                            .map_err(|e| format!("metal_wide_commit pipeline {name}: {e}"))
                    };
                    Ok(CommitCtx {
                        prepare: make("k_prepare_coeffs_coset")?,
                        col_chunk: make("k_blake3_col_chunk")?,
                        col_final: make("k_blake3_col_final_and_salt")?,
                        salted_first: make("k_blake3_salted_first_chunk")?,
                        salted_final: make("k_blake3_salted_final")?,
                        merkle_level: make("k_merkle_level")?,
                        single_bytes: make("k_blake3_single_chunk_bytes")?,
                        cosets: Mutex::new(HashMap::new()),
                    })
                })
            })
            .as_ref()
            .map_err(|e| WideCommitError::Backend(e.clone()))
    }

    fn set_bytes<T>(enc: &metal::ComputeCommandEncoderRef, idx: u64, v: &T) {
        enc.set_bytes(idx, std::mem::size_of::<T>() as u64, v as *const T as *const c_void);
    }

    fn key_to_words(key: Option<&[u8; 32]>) -> (u32, [u32; 8]) {
        match key {
            Some(k) => {
                let mut words = [0u32; 8];
                for (i, chunk) in k.chunks_exact(4).enumerate() {
                    words[i] = u32::from_le_bytes([chunk[0], chunk[1], chunk[2], chunk[3]]);
                }
                (1u32, words)
            }
            None => (0u32, [0u32; 8]),
        }
    }

    fn get_coset(c: &CommitCtx, code_log: u32, generator: Fp) -> Result<Buffer, WideCommitError> {
        let mut map = c
            .cosets
            .lock()
            .map_err(|_| WideCommitError::Backend("metal_wide_commit: coset cache poisoned".into()))?;
        let cache_key = (code_log, generator.0);
        if let Some(buf) = map.get(&cache_key) {
            return Ok(buf.clone());
        }
        let domain = 1usize << code_log;
        let powers = coset_powers(generator, domain);
        let device = shared_device().map_err(|e| WideCommitError::Backend(e.0))?;
        let buf = alloc_shared_buf(&device, (domain * 8) as u64)
            .map_err(|e| WideCommitError::Backend(e.0))?;
        // SAFETY: fresh shared buffer of `domain * 8` bytes; Fp is #[repr(transparent)] over u64.
        unsafe {
            let dst = std::slice::from_raw_parts_mut(buf.contents() as *mut u64, domain);
            let src = std::slice::from_raw_parts(powers.as_ptr() as *const u64, domain);
            dst.copy_from_slice(src);
        }
        if map.len() >= MAX_COSET_CACHE_ENTRIES {
            map.clear();
        }
        map.insert(cache_key, buf.clone());
        Ok(buf)
    }

    fn upload_raw_chunk(
        dst_buf: &Buffer,
        input: &OracleCommitInput<'_>,
        row_start: usize,
        c_rows: usize,
        raw_stride: usize,
    ) {
        let total_words = c_rows * raw_stride;
        // SAFETY: `dst_buf` has size >= `c_rows * domain * 8` >= `c_rows * raw_stride * 8`
        // and is exclusively owned under `WideNttSession`'s scratch mutex while idle.
        let dst = unsafe { std::slice::from_raw_parts_mut(dst_buf.contents() as *mut u64, total_words) };
        let fill_row = |local_r: usize, row_out: &mut [u64]| {
            let global_r = row_start + local_r;
            if global_r < input.base_rows {
                let m = &input.base_message[global_r * input.width..(global_r + 1) * input.width];
                let m_u64 = unsafe { std::slice::from_raw_parts(m.as_ptr() as *const u64, m.len()) };
                row_out[..input.width].copy_from_slice(m_u64);
                if input.pads_per_row > 0 {
                    let p = &input.base_pads
                        [global_r * input.pads_per_row..(global_r + 1) * input.pads_per_row];
                    let p_u64 = unsafe { std::slice::from_raw_parts(p.as_ptr() as *const u64, p.len()) };
                    row_out[input.width..input.width + input.pads_per_row].copy_from_slice(p_u64);
                }
            } else {
                let er = global_r - input.base_rows;
                if input.extra_prefix > 0 {
                    let m = &input.extra_message[er * input.extra_prefix..(er + 1) * input.extra_prefix];
                    let m_u64 = unsafe { std::slice::from_raw_parts(m.as_ptr() as *const u64, m.len()) };
                    row_out[..input.extra_prefix].copy_from_slice(m_u64);
                }
                if input.pads_per_row > 0 {
                    let p = &input.extra_pads[er * input.pads_per_row..(er + 1) * input.pads_per_row];
                    let p_u64 = unsafe { std::slice::from_raw_parts(p.as_ptr() as *const u64, p.len()) };
                    row_out[input.width..input.width + input.pads_per_row].copy_from_slice(p_u64);
                }
            }
        };
        if total_words < PAR_COPY_MIN_WORDS {
            for (local_r, row_out) in dst.chunks_exact_mut(raw_stride).enumerate() {
                fill_row(local_r, row_out);
            }
        } else {
            dst.par_chunks_exact_mut(raw_stride)
                .enumerate()
                .for_each(|(local_r, row_out)| fill_row(local_r, row_out));
        }
    }

    fn upload_salts(salts_buf: &Buffer, salts: &[[u8; 32]]) {
        // SAFETY: `salts_buf` is freshly allocated with `salts.len() * 32` bytes of shared memory.
        let dst = unsafe { std::slice::from_raw_parts_mut(salts_buf.contents() as *mut [u8; 32], salts.len()) };
        if salts.len() < PAR_COPY_MIN_DIGESTS {
            dst.copy_from_slice(salts);
        } else {
            dst.par_chunks_mut(PAR_COPY_CHUNK_DIGESTS)
                .zip(salts.par_chunks(PAR_COPY_CHUNK_DIGESTS))
                .for_each(|(d, s)| d.copy_from_slice(s));
        }
    }

    fn download_merkle_tree(merkle_buf: &Buffer, code_log: u32) -> Result<MerkleTree, WideCommitError> {
        let domain = 1usize << code_log;
        let total_digests = 2 * domain - 1;
        // SAFETY: `merkle_buf` holds `total_digests * 32` bytes written by a completed CB.
        // On little-endian Apple Silicon, each `[u32; 8]` digest matches `[u8; 32]` byte-for-byte.
        let src = unsafe {
            std::slice::from_raw_parts(merkle_buf.contents() as *const Digest, total_digests)
        };
        let mut levels = Vec::with_capacity(code_log as usize + 1);
        let mut off = 0usize;
        let mut count = domain;
        loop {
            let mut lvl = Vec::new();
            lvl.try_reserve_exact(count)
                .map_err(|_| WideCommitError::Allocation)?;
            lvl.resize(count, [0u8; 32]);
            let src_slice = &src[off..off + count];
            if count < PAR_COPY_MIN_DIGESTS {
                lvl.copy_from_slice(src_slice);
            } else {
                lvl.par_chunks_mut(PAR_COPY_CHUNK_DIGESTS)
                    .zip(src_slice.par_chunks(PAR_COPY_CHUNK_DIGESTS))
                    .for_each(|(d, s)| d.copy_from_slice(s));
            }
            levels.push(lvl);
            off += count;
            if count == 1 {
                break;
            }
            count >>= 1;
        }
        Ok(MerkleTree { levels })
    }

    impl MetalWideOracleCommitter {
        pub(super) fn commit_oracle_device(
            &self,
            input: &OracleCommitInput<'_>,
            rows: usize,
            domain: usize,
            ntt: &NttTables,
        ) -> Result<(Vec<Fp>, MerkleTree), WideCommitError> {
            if self.fault == Some(CommitFault::Begin) {
                return Err(WideCommitError::Backend(
                    "metal_wide_commit: injected Begin fault".into(),
                ));
            }
            if input.code_log > MAX_WIDE_ROW_LOG {
                return Err(WideCommitError::Backend(format!(
                    "metal_wide_commit: code_log {} exceeds Metal wide limit {}",
                    input.code_log, MAX_WIDE_ROW_LOG
                )));
            }
            let salted = input.keys.leaf_rule == zkp_core::hashtag::LeafRule::SaltedColumn;
            if salted && input.keys.leaf.is_none() {
                return Err(WideCommitError::Geometry(
                    "metal_wide_commit: SaltedColumn requires a keyed leaf tag".into(),
                ));
            }
            let max_rows = if salted {
                MAX_SINGLE_CHUNK_SALTED_ROWS
            } else {
                MAX_SINGLE_CHUNK_ROWS
            };
            if rows > max_rows {
                return Err(WideCommitError::Backend(format!(
                    "metal_wide_commit: physical_rows {rows} exceeds single-chunk BLAKE3 limit {max_rows}"
                )));
            }
            let row_bytes = domain
                .checked_mul(8)
                .ok_or_else(|| WideCommitError::Backend("metal_wide_commit: row byte overflow".into()))?;
            let raw_max_rows = (self.max_chunk_bytes / row_bytes).max(1);
            // Non-final row chunks must align to 64-byte BLAKE3 block boundaries:
            // TwoStep: each non-final chunk is a multiple of 8 rows (64 B).
            // SaltedColumn: salt occupies 32 B (4 u64 slots), so chunk 0 (if non-final)
            // has `4 + 8k` rows and subsequent non-final chunks have `8k` rows.
            let mut chunk_plan: Vec<usize> = Vec::new();
            if !salted {
                let chunk_rows = if rows <= 8 || raw_max_rows >= rows {
                    rows
                } else {
                    ((raw_max_rows / 8).max(1) * 8).min(rows)
                };
                let mut rem = rows;
                while rem > 0 {
                    let take = rem.min(chunk_rows);
                    chunk_plan.push(take);
                    rem -= take;
                }
            } else if rows <= 4 || raw_max_rows >= rows {
                chunk_plan.push(rows);
            } else {
                let first_rows = (((raw_max_rows.saturating_sub(4)) / 8) * 8 + 4).min(rows);
                chunk_plan.push(first_rows);
                let mid_rows = (raw_max_rows / 8).max(1) * 8;
                let mut rem = rows - first_rows;
                while rem > 0 {
                    let take = rem.min(mid_rows);
                    chunk_plan.push(take);
                    rem -= take;
                }
            }
            let max_chunk_rows = chunk_plan.iter().copied().max().unwrap_or(rows);
            let need_bytes = (max_chunk_rows as u64)
                .checked_mul(row_bytes as u64)
                .ok_or_else(|| WideCommitError::Backend("metal_wide_commit: scratch byte overflow".into()))?;

            let t0 = Instant::now();
            let c = ctx()?;
            let coset_buf = get_coset(c, input.code_log, input.coset_generator)?;

            // Allocate host `encoded` outside the `WideNttSession` lock so concurrent lanes
            // do not stall on host page faults and allocation errors fail cleanly before GPU work.
            let total_words = rows
                .checked_mul(domain)
                .ok_or(WideCommitError::Allocation)?;
            let mut encoded = Vec::new();
            encoded
                .try_reserve_exact(total_words)
                .map_err(|_| WideCommitError::Allocation)?;
            encoded.resize(total_words, Fp::ZERO);

            let (col_keyed, col_key) = key_to_words(input.keys.column.as_ref());
            let (leaf_keyed, leaf_key) = key_to_words(input.keys.leaf.as_ref());
            let (node_keyed, node_key) = key_to_words(input.keys.node.as_ref());
            let raw_stride = input.width + input.pads_per_row;
            let total_merkle_bytes = ((2usize * domain - 1) as u64) * 32u64;

            let session = acquire_wide_ntt_session(need_bytes, ntt)
                .map_err(|e| WideCommitError::Backend(e.0))?;
            let flag_buf = alloc_shared_buf(&session.device, 4)
                .map_err(|e| WideCommitError::Backend(e.0))?;
            let merkle_buf = alloc_shared_buf(&session.device, total_merkle_bytes)
                .map_err(|e| WideCommitError::Backend(e.0))?;

            let num_chunks = chunk_plan.len();
            let mut row_start = 0usize;
            for (chunk_idx, &c_rows) in chunk_plan.iter().enumerate() {
                if self.fault == Some(CommitFault::Chunk(chunk_idx)) {
                    return Err(WideCommitError::Backend(format!(
                        "metal_wide_commit: injected Chunk({chunk_idx}) fault"
                    )));
                }
                let is_first_chunk = chunk_idx == 0;
                let is_last_chunk = chunk_idx + 1 == num_chunks;
                if !salted {
                    debug_assert!(is_last_chunk || c_rows % 8 == 0);
                } else if !is_last_chunk {
                    debug_assert!((is_first_chunk && c_rows >= 4 && (c_rows - 4) % 8 == 0) || (!is_first_chunk && c_rows % 8 == 0));
                }

                // Stage raw message + pads for this chunk into `session.dst_buf()`.
                upload_raw_chunk(session.dst_buf(), input, row_start, c_rows, raw_stride);

                // Zero canonicality flag before launching this chunk's command buffer.
                // SAFETY: `flag_buf` is 4 bytes of exclusively-held shared memory while GPU is idle.
                unsafe {
                    *(flag_buf.contents() as *mut u32) = 0u32;
                }

                if is_last_chunk && self.fault == Some(CommitFault::BeforeMerkle) {
                    return Err(WideCommitError::Backend(
                        "metal_wide_commit: injected BeforeMerkle fault".into(),
                    ));
                }
                // Upload CPU-drawn salts only on the chunk that consumes them:
                // final chunk for TwoStep, first chunk for SaltedColumn.
                let need_salts = (!salted && is_last_chunk) || (salted && is_first_chunk);
                let salts_buf = if need_salts {
                    let sb = alloc_shared_buf(&session.device, (domain as u64) * 32u64)
                        .map_err(|e| WideCommitError::Backend(e.0))?;
                    upload_salts(&sb, input.salts);
                    Some(sb)
                } else {
                    None
                };

                let enc_buf = if input.code_log == 0 {
                    session.src_buf()
                } else {
                    session.dst_buf()
                };

                objc::rc::autoreleasepool(|| -> Result<(), WideCommitError> {
                    let cb = session.queue.new_command_buffer();
                    let enc = cb.new_compute_command_encoder();

                    // 1. Canonicality check + D(z) + (z^w - 1)P(z) + coset scaling: dst -> src.
                    let prep_tg = TG_SIZE.min(c.prepare.max_total_threads_per_threadgroup());
                    enc.set_compute_pipeline_state(&c.prepare);
                    enc.set_buffer(0, Some(session.dst_buf()), 0);
                    enc.set_buffer(1, Some(&coset_buf), 0);
                    enc.set_buffer(2, Some(session.src_buf()), 0);
                    enc.set_buffer(3, Some(&flag_buf), 0);
                    set_bytes(
                        enc,
                        4,
                        &PrepareArgs {
                            c_rows: c_rows as u32,
                            row_start: row_start as u32,
                            base_rows: input.base_rows as u32,
                            width: input.width as u32,
                            pads_per_row: input.pads_per_row as u32,
                            extra_prefix: input.extra_prefix as u32,
                            raw_stride: raw_stride as u32,
                            domain: domain as u32,
                        },
                    );
                    enc.dispatch_thread_groups(
                        MTLSize::new((domain as u64).div_ceil(prep_tg), c_rows as u64, 1),
                        MTLSize::new(prep_tg, 1, 1),
                    );

                    // 2. Forward NTT reusing `metal_wide.rs`'s existing pipelines and twiddles:
                    //    src -> dst (no-op when code_log == 0, where evaluations stay in src).
                    session.encode_forward_ntt(enc, c_rows as u64, input.code_log, ntt.max_log);

                    // 3. Single-chunk keyed BLAKE3 column hashing (+ leaf salting & Merkle tree on final chunk).
                    let col_args = ColChunkArgs {
                        domain: domain as u32,
                        c_rows: c_rows as u32,
                        is_first_chunk: u32::from(is_first_chunk),
                        col_keyed: if salted { leaf_keyed } else { col_keyed },
                        col_key: if salted { leaf_key } else { col_key },
                        leaf_keyed,
                        pad0: 0,
                        leaf_key,
                    };
                    if !salted {
                        if !is_last_chunk {
                            let col_tg = TG_SIZE.min(c.col_chunk.max_total_threads_per_threadgroup());
                            enc.set_compute_pipeline_state(&c.col_chunk);
                            enc.set_buffer(0, Some(enc_buf), 0);
                            enc.set_buffer(1, Some(&merkle_buf), 0);
                            set_bytes(enc, 2, &col_args);
                            enc.dispatch_thread_groups(
                                MTLSize::new((domain as u64).div_ceil(col_tg), 1, 1),
                                MTLSize::new(col_tg, 1, 1),
                            );
                        } else {
                            let sb = salts_buf.as_ref().expect("salts buffer allocated on final chunk");
                            let fin_tg = TG_SIZE.min(c.col_final.max_total_threads_per_threadgroup());
                            enc.set_compute_pipeline_state(&c.col_final);
                            enc.set_buffer(0, Some(enc_buf), 0);
                            enc.set_buffer(1, Some(sb), 0);
                            enc.set_buffer(2, Some(&merkle_buf), 0);
                            set_bytes(enc, 3, &col_args);
                            enc.dispatch_thread_groups(
                                MTLSize::new((domain as u64).div_ceil(fin_tg), 1, 1),
                                MTLSize::new(fin_tg, 1, 1),
                            );
                        }
                    } else if is_first_chunk && !is_last_chunk {
                        let sb = salts_buf.as_ref().expect("salts buffer allocated on first salted chunk");
                        let sf_tg = TG_SIZE.min(c.salted_first.max_total_threads_per_threadgroup());
                        enc.set_compute_pipeline_state(&c.salted_first);
                        enc.set_buffer(0, Some(enc_buf), 0);
                        enc.set_buffer(1, Some(sb), 0);
                        enc.set_buffer(2, Some(&merkle_buf), 0);
                        set_bytes(enc, 3, &col_args);
                        enc.dispatch_thread_groups(
                            MTLSize::new((domain as u64).div_ceil(sf_tg), 1, 1),
                            MTLSize::new(sf_tg, 1, 1),
                        );
                    } else if !is_last_chunk {
                        // Middle salted chunk: continues running leaf_key CV from merkle_buf.
                        let col_tg = TG_SIZE.min(c.col_chunk.max_total_threads_per_threadgroup());
                        enc.set_compute_pipeline_state(&c.col_chunk);
                        enc.set_buffer(0, Some(enc_buf), 0);
                        enc.set_buffer(1, Some(&merkle_buf), 0);
                        set_bytes(enc, 2, &col_args);
                        enc.dispatch_thread_groups(
                            MTLSize::new((domain as u64).div_ceil(col_tg), 1, 1),
                            MTLSize::new(col_tg, 1, 1),
                        );
                    } else {
                        let sb_ref: &Buffer = salts_buf.as_ref().unwrap_or(&merkle_buf);
                        let fin_tg = TG_SIZE.min(c.salted_final.max_total_threads_per_threadgroup());
                        enc.set_compute_pipeline_state(&c.salted_final);
                        enc.set_buffer(0, Some(enc_buf), 0);
                        enc.set_buffer(1, Some(sb_ref), 0);
                        enc.set_buffer(2, Some(&merkle_buf), 0);
                        set_bytes(enc, 3, &col_args);
                        enc.dispatch_thread_groups(
                            MTLSize::new((domain as u64).div_ceil(fin_tg), 1, 1),
                            MTLSize::new(fin_tg, 1, 1),
                        );
                    }

                    // 4. Keyed BLAKE3 Merkle levels 1..=code_log in the same command buffer.
                    if is_last_chunk && input.code_log > 0 {
                        let mk_tg = TG_SIZE.min(c.merkle_level.max_total_threads_per_threadgroup());
                        enc.set_compute_pipeline_state(&c.merkle_level);
                        enc.set_buffer(0, Some(&merkle_buf), 0);
                        let mut cur_off = 0u64;
                        let mut cur_n = domain as u64;
                        while cur_n > 1 {
                            let next_off = cur_off + cur_n;
                            let next_n = cur_n >> 1;
                            set_bytes(
                                enc,
                                1,
                                &MerkleLevelArgs {
                                    in_offset: cur_off,
                                    out_offset: next_off,
                                    out_count: next_n as u32,
                                    node_keyed,
                                    node_key,
                                },
                            );
                            enc.dispatch_thread_groups(
                                MTLSize::new(next_n.div_ceil(mk_tg), 1, 1),
                                MTLSize::new(mk_tg, 1, 1),
                            );
                            cur_off = next_off;
                            cur_n = next_n;
                        }
                    }

                    enc.end_encoding();
                    cb.commit();
                    cb.wait_until_completed();
                    if cb.status() != MTLCommandBufferStatus::Completed {
                        return Err(WideCommitError::Backend(format!(
                            "metal_wide_commit: command buffer failed with status {:?}",
                            cb.status()
                        )));
                    }
                    Ok(())
                })?;

                // Release `salts_buf` (`64 MiB` on A/H) immediately once the final CB finishes.
                drop(salts_buf);

                // Enforce canonicality strictly BEFORE downloading any encoded output.
                // SAFETY: CB has reached Completed status; `flag_buf` holds one u32.
                let noncanon = unsafe { *(flag_buf.contents() as *const u32) };
                if noncanon != 0 {
                    return Err(WideCommitError::NonCanonical);
                }
                if is_last_chunk && self.fault == Some(CommitFault::BeforeDownload) {
                    return Err(WideCommitError::Backend(
                        "metal_wide_commit: injected BeforeDownload fault".into(),
                    ));
                }

                let dst_slice = &mut encoded[row_start * domain..(row_start + c_rows) * domain];
                download_fp_slice(enc_buf, dst_slice);
                row_start += c_rows;
            }

            let tree = download_merkle_tree(&merkle_buf, input.code_log)?;

            // Explicitly release all transient GPU buffers BEFORE unlocking `WideNttSession`
            // so at most one lane holds transient commit buffers at any time.
            drop(merkle_buf);
            drop(flag_buf);
            drop(session);

            let elapsed_ns = t0.elapsed().as_nanos() as u64;
            WIDE_COMMIT_METAL_CALLS.fetch_add(1, Ordering::Relaxed);
            WIDE_COMMIT_METAL_CHUNKS.fetch_add(num_chunks as u64, Ordering::Relaxed);
            WIDE_COMMIT_METAL_ROWS.fetch_add(rows as u64, Ordering::Relaxed);
            WIDE_COMMIT_METAL_NANOS.fetch_add(elapsed_ns, Ordering::Relaxed);
            Ok((encoded, tree))
        }
    }

    /// Test-only direct invocation of the Metal `b3_compress` kernel on arbitrary
    /// single-chunk inputs (`0 <= input.len() <= 1024`), unkeyed (`None`) or
    /// keyed (`Some(key)`).
    pub fn metal_blake3_single_chunk_for_test(
        input: &[u8],
        key: Option<&[u8; 32]>,
    ) -> Result<[u8; 32], String> {
        if input.len() > 1024 {
            return Err(format!(
                "metal_blake3_single_chunk_for_test: length {} exceeds single-chunk limit 1024",
                input.len()
            ));
        }
        let c = ctx().map_err(|e| e.to_string())?;
        let device = shared_device().map_err(|e| e.0)?;
        let queue = shared_queue().map_err(|e| e.0)?;
        let in_bytes = input.len().max(1) as u64;
        let in_buf = alloc_shared_buf(&device, in_bytes).map_err(|e| e.0)?;
        let out_buf = alloc_shared_buf(&device, 32).map_err(|e| e.0)?;
        if !input.is_empty() {
            // SAFETY: `in_buf` has at least `input.len()` bytes of shared memory.
            unsafe {
                std::ptr::copy_nonoverlapping(input.as_ptr(), in_buf.contents() as *mut u8, input.len());
            }
        }
        let (keyed, key_words) = key_to_words(key);
        let args = SingleChunkBytesArgs {
            byte_len: input.len() as u32,
            keyed,
            key: key_words,
        };
        objc::rc::autoreleasepool(|| -> Result<(), String> {
            let cb = queue.new_command_buffer();
            let enc = cb.new_compute_command_encoder();
            enc.set_compute_pipeline_state(&c.single_bytes);
            enc.set_buffer(0, Some(&in_buf), 0);
            enc.set_buffer(1, Some(&out_buf), 0);
            set_bytes(enc, 2, &args);
            enc.dispatch_thread_groups(MTLSize::new(1, 1, 1), MTLSize::new(1, 1, 1));
            enc.end_encoding();
            cb.commit();
            cb.wait_until_completed();
            if cb.status() != MTLCommandBufferStatus::Completed {
                return Err(format!(
                    "metal_blake3_single_chunk_for_test: command buffer failed with status {:?}",
                    cb.status()
                ));
            }
            Ok(())
        })?;
        let mut digest = [0u8; 32];
        // SAFETY: `out_buf` is 32 bytes of completed shared memory.
        unsafe {
            std::ptr::copy_nonoverlapping(out_buf.contents() as *const u8, digest.as_mut_ptr(), 32);
        }
        Ok(digest)
    }
}

#[cfg(all(feature = "gpu-metal", not(feature = "gpu-cuda")))]
pub use metal_impl::metal_blake3_single_chunk_for_test;

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn wide_commit_selector_enforces_gpu_and_ntt_discipline() {
        // Without metal compiled: auto -> Cpu, explicit metal -> Err.
        assert_eq!(
            select_wide_commit_mode_from_parts(false, false, false, None, None).unwrap(),
            WideCommitBackendMode::Cpu
        );
        assert!(select_wide_commit_mode_from_parts(false, false, false, Some("metal"), None).is_err());
        assert!(select_wide_commit_mode_from_parts(false, true, true, Some("metal"), None).is_err());

        // Metal compiled, HL_GPU=0: auto -> Cpu, metal + required=0 -> Cpu, metal + required=1 -> Err.
        assert_eq!(
            select_wide_commit_mode_from_parts(true, false, false, None, None).unwrap(),
            WideCommitBackendMode::Cpu
        );
        assert_eq!(
            select_wide_commit_mode_from_parts(true, false, false, Some("metal"), None).unwrap(),
            WideCommitBackendMode::Cpu
        );
        assert!(select_wide_commit_mode_from_parts(true, false, true, Some("metal"), None).is_err());

        // Metal compiled, HL_GPU=1: auto -> Metal, unless HL_B6B_WIDE_NTT=cpu* or HL_B6B_WIDE_COMMIT=cpu.
        assert_eq!(
            select_wide_commit_mode_from_parts(true, true, false, None, None).unwrap(),
            WideCommitBackendMode::Metal
        );
        assert_eq!(
            select_wide_commit_mode_from_parts(true, true, false, Some("auto"), Some("cpu")).unwrap(),
            WideCommitBackendMode::Cpu
        );
        assert_eq!(
            select_wide_commit_mode_from_parts(true, true, false, None, Some("cpu-par")).unwrap(),
            WideCommitBackendMode::Cpu
        );
        assert_eq!(
            select_wide_commit_mode_from_parts(true, true, false, Some("metal"), Some("cpu")).unwrap(),
            WideCommitBackendMode::Metal
        );
        assert_eq!(
            select_wide_commit_mode_from_parts(true, true, true, Some("cpu"), None).unwrap(),
            WideCommitBackendMode::Cpu
        );
        assert!(select_wide_commit_mode_from_parts(true, true, false, Some("bogus"), None).is_err());
        assert!(select_wide_commit_mode_from_parts(true, true, false, None, Some("bogus")).is_err());

        // CUDA target selector checks
        assert_eq!(
            select_wide_commit_mode_for_target(false, true, true, false, None, None).unwrap(),
            WideCommitBackendMode::Cuda
        );
        assert_eq!(
            select_wide_commit_mode_for_target(false, true, true, false, Some("cuda"), None).unwrap(),
            WideCommitBackendMode::Cuda
        );
        assert_eq!(
            select_wide_commit_mode_for_target(false, true, true, false, Some("gpu"), None).unwrap(),
            WideCommitBackendMode::Cuda
        );
        assert_eq!(
            select_wide_commit_mode_for_target(false, true, true, false, None, Some("cpu")).unwrap(),
            WideCommitBackendMode::Cpu
        );
        assert_eq!(
            select_wide_commit_mode_for_target(false, true, false, false, Some("cuda"), None).unwrap(),
            WideCommitBackendMode::Cpu
        );
        assert!(select_wide_commit_mode_for_target(false, true, false, true, None, None).is_err());
        assert!(select_wide_commit_mode_for_target(false, true, false, true, Some("cuda"), None).is_err());
        assert!(select_wide_commit_mode_for_target(false, false, false, false, Some("cuda"), None).is_err());
    }

    #[cfg(all(feature = "gpu-metal", not(feature = "gpu-cuda")))]
    #[test]
    fn metal_blake3_single_chunk_matches_crate_word_for_word() {
        let key: [u8; 32] = *blake3::hash(b"b6b-wide-commit-test-key").as_bytes();
        let lengths = [
            0usize, 1, 7, 8, 16, 32, 63, 64, 65, 127, 128, 129, 288, 336, 544, 1023, 1024,
        ];
        for &len in &lengths {
            let data: Vec<u8> = (0..len)
                .map(|i| ((i * 131 + 17) ^ (len * 7)) as u8)
                .collect();
            let cpu_unkeyed = *blake3::hash(&data).as_bytes();
            let mtl_unkeyed = metal_blake3_single_chunk_for_test(&data, None).unwrap();
            assert_eq!(mtl_unkeyed, cpu_unkeyed, "unkeyed BLAKE3 mismatch at len={len}");

            let mut h = blake3::Hasher::new_keyed(&key);
            h.update(&data);
            let cpu_keyed = *h.finalize().as_bytes();
            let mtl_keyed = metal_blake3_single_chunk_for_test(&data, Some(&key)).unwrap();
            assert_eq!(mtl_keyed, cpu_keyed, "keyed BLAKE3 mismatch at len={len}");
        }
    }

    #[cfg(all(feature = "gpu-metal", not(feature = "gpu-cuda")))]
    #[test]
    fn metal_wide_commit_parity_streaming_noncanonical_and_faults() {
        use zk60_b6b_opening_dev::row_fold::native::OracleHashKeys;
        use zkp_core::hashtag::HashTag;
        use zkp_core::merkle::MerkleTree;

        let _stats_lock = WIDE_COMMIT_STATS_LOCK.lock().unwrap_or_else(|e| e.into_inner());
        let _local = crate::gpu::LocalDeclinesGuard::enter();

        let ntt = NttTables::new(12);
        let tag = HashTag::for_profile("hashline-zk-mr1/b6b-wide-opening-dev-only/1/source-h");
        let keyed = OracleHashKeys {
            column: tag.column_key().copied(),
            leaf: tag.leaf_key().copied(),
            node: tag.node_key().copied(),
            leaf_rule: zkp_core::hashtag::LeafRule::TwoStep,
        };
        let unkeyed = OracleHashKeys {
            column: None,
            leaf: None,
            node: None,
            leaf_rule: zkp_core::hashtag::LeafRule::TwoStep,
        };

        struct TestRng(u64);
        impl TestRng {
            fn next_u64(&mut self) -> u64 {
                self.0 ^= self.0 << 13;
                self.0 ^= self.0 >> 7;
                self.0 ^= self.0 << 17;
                self.0
            }
            fn next_fp(&mut self) -> Fp {
                Fp::new(self.next_u64() % crate::field::P)
            }
            fn next_salt(&mut self) -> [u8; 32] {
                let mut s = [0u8; 32];
                for chunk in s.chunks_exact_mut(8) {
                    chunk.copy_from_slice(&self.next_u64().to_le_bytes());
                }
                s
            }
        }
        let mut rng = TestRng(0xD844_1234_5678_9ABCu64);

        // Test edge shapes including code_log=0, 1..11, 12, extra rows, zero pads,
        // keyed & unkeyed, and forced 8-row streaming (max_chunk_bytes = 1).
        for &(base_rows, extra_rows, width, pads, extra_prefix, code_log, keys) in &[
            (1usize, 0usize, 1usize, 0usize, 0usize, 0u32, keyed),
            (8, 0, 16, 4, 0, 5, unkeyed),
            (15, 2, 1024, 17, 9, 11, keyed),
            (36, 0, 2048, 32, 0, 12, keyed),
            (40, 2, 2048, 32, 15, 12, keyed),
        ] {
            let domain = 1usize << code_log;
            let base_message: Vec<Fp> = (0..base_rows * width).map(|_| rng.next_fp()).collect();
            let base_pads: Vec<Fp> = (0..base_rows * pads).map(|_| rng.next_fp()).collect();
            let extra_message: Vec<Fp> = (0..extra_rows * extra_prefix).map(|_| rng.next_fp()).collect();
            let extra_pads: Vec<Fp> = (0..extra_rows * pads).map(|_| rng.next_fp()).collect();
            let salts: Vec<[u8; 32]> = (0..domain).map(|_| rng.next_salt()).collect();
            let input = OracleCommitInput {
                base_rows,
                base_message: &base_message,
                base_pads: &base_pads,
                extra_rows,
                extra_prefix,
                extra_message: &extra_message,
                extra_pads: &extra_pads,
                width,
                pads_per_row: pads,
                code_log,
                coset_generator: Fp::new(crate::field::GENERATOR),
                salts: &salts,
                keys,
            };
            let (enc_cpu, tree_cpu) = CpuWideOracleCommitter.commit_oracle(&input, &ntt).unwrap();
            for &chunk_b in &[DEFAULT_MAX_CHUNK_BYTES, 1usize] {
                let (enc_mtl, tree_mtl) = MetalWideOracleCommitter::with_max_chunk_bytes(chunk_b)
                    .commit_oracle(&input, &ntt)
                    .unwrap();
                assert_eq!(enc_mtl, enc_cpu);
                assert_eq!(tree_mtl.levels, tree_cpu.levels);
                assert_eq!(tree_mtl.root(), tree_cpu.root());
                for at in [0usize, domain / 2, domain - 1] {
                    let p_mtl = tree_mtl.path(at);
                    assert_eq!(p_mtl, tree_cpu.path(at));
                    assert!(MerkleTree::verify_path_keyed(
                        &tree_mtl.root(),
                        at,
                        &tree_mtl.levels[0][at],
                        &p_mtl,
                        keys.node.as_ref(),
                    ));
                }
            }
        }

        // Non-canonical words must return Err(NonCanonical) with zero fallback.
        let domain = 1usize << 6;
        let mut bm = vec![Fp::new(3); 9 * 16];
        let bp = vec![Fp::new(5); 9 * 4];
        let em = vec![Fp::new(7); 2 * 5];
        let ep = vec![Fp::new(11); 2 * 4];
        let salts: Vec<[u8; 32]> = (0..domain).map(|_| rng.next_salt()).collect();
        bm[17] = Fp(crate::field::P);
        let bad_in = OracleCommitInput {
            base_rows: 9,
            base_message: &bm,
            base_pads: &bp,
            extra_rows: 2,
            extra_prefix: 5,
            extra_message: &em,
            extra_pads: &ep,
            width: 16,
            pads_per_row: 4,
            code_log: 6,
            coset_generator: Fp::new(crate::field::GENERATOR),
            salts: &salts,
            keys: keyed,
        };
        let fb0 = wide_commit_metal_stats().fallbacks;
        assert_eq!(
            MetalWideOracleCommitter::with_max_chunk_bytes(1)
                .commit_oracle(&bad_in, &ntt)
                .err(),
            Some(WideCommitError::NonCanonical)
        );
        assert_eq!(wide_commit_metal_stats().fallbacks, fb0);

        // Fault injection: HL_GPU_REQUIRED=0 falls back cleanly, HL_GPU_REQUIRED=1 fails closed.
        bm[17] = Fp::new(3);
        let good_in = OracleCommitInput {
            base_rows: 9,
            base_message: &bm,
            base_pads: &bp,
            extra_rows: 2,
            extra_prefix: 5,
            extra_message: &em,
            extra_pads: &ep,
            width: 16,
            pads_per_row: 4,
            code_log: 6,
            coset_generator: Fp::new(crate::field::GENERATOR),
            salts: &salts,
            keys: keyed,
        };
        let (enc_cpu, tree_cpu) = CpuWideOracleCommitter.commit_oracle(&good_in, &ntt).unwrap();
        for fault in [
            CommitFault::Begin,
            CommitFault::Chunk(0),
            CommitFault::Chunk(1),
            CommitFault::BeforeMerkle,
            CommitFault::BeforeDownload,
        ] {
            {
                let _req = crate::gpu::RequiredGuard::set(Some(false));
                let fb_before = wide_commit_metal_stats().fallbacks;
                let (enc_fb, tree_fb) =
                    MetalWideOracleCommitter::with_chunk_bytes_and_fault(1, fault)
                        .commit_oracle(&good_in, &ntt)
                        .unwrap();
                assert_eq!(enc_fb, enc_cpu);
                assert_eq!(tree_fb.levels, tree_cpu.levels);
                assert_eq!(wide_commit_metal_stats().fallbacks, fb_before + 1);
            }
            {
                let _req = crate::gpu::RequiredGuard::set(Some(true));
                let fb_before = wide_commit_metal_stats().fallbacks;
                let err = MetalWideOracleCommitter::with_chunk_bytes_and_fault(1, fault)
                    .commit_oracle(&good_in, &ntt)
                    .err();
                assert!(matches!(err, Some(WideCommitError::Backend(_))));
                assert_eq!(wide_commit_metal_stats().fallbacks, fb_before);
            }
        }
    }

    #[cfg(all(feature = "gpu-metal", not(feature = "gpu-cuda")))]
    #[test]
    fn d109_metal_wide_commit_salted_column_parity_and_streaming() {
        use zk60_b6b_opening_dev::row_fold::native::OracleHashKeys;
        use zkp_core::hashtag::{HashTag, LeafRule};
        use zkp_core::merkle::MerkleTree;

        let _stats_lock = WIDE_COMMIT_STATS_LOCK.lock().unwrap_or_else(|e| e.into_inner());
        let _local = crate::gpu::LocalDeclinesGuard::enter();

        let ntt = NttTables::new(12);
        let tag_v2 = HashTag::for_profile("hashline-zk-mr1/b6b-wide-opening-dev-only/2/source-h");
        assert_eq!(tag_v2.leaf_rule(), LeafRule::SaltedColumn);
        let salted_keys = OracleHashKeys {
            column: tag_v2.column_key().copied(),
            leaf: tag_v2.leaf_key().copied(),
            node: tag_v2.node_key().copied(),
            leaf_rule: LeafRule::SaltedColumn,
        };
        let v1_same_keys = OracleHashKeys {
            leaf_rule: LeafRule::TwoStep,
            ..salted_keys
        };

        struct Rng(u64);
        impl Rng {
            fn next_u64(&mut self) -> u64 {
                self.0 ^= self.0 << 13;
                self.0 ^= self.0 >> 7;
                self.0 ^= self.0 << 17;
                self.0
            }
            fn next_fp(&mut self) -> Fp {
                Fp::new(self.next_u64() % crate::field::P)
            }
            fn next_salt(&mut self) -> [u8; 32] {
                let mut s = [0u8; 32];
                for chunk in s.chunks_exact_mut(8) {
                    chunk.copy_from_slice(&self.next_u64().to_le_bytes());
                }
                s
            }
        }
        let mut rng = Rng(0xD109_0001_CAFE_BABEu64);

        // Cover every single-chunk boundary including installed B6b/J row counts (A=36, H=42, W2=68)
        // and the exact 1024-byte ceiling (rows=124 -> 32 + 124*8 = 1024 B), both single-chunk and
        // forced multi-chunk streaming (first=4, mid=8, final=rem).
        for &(base_rows, extra_rows, width, pads, extra_prefix, code_log) in &[
            (1usize, 0usize, 1usize, 0usize, 0usize, 0u32),
            (4, 0, 16, 4, 0, 5),
            (12, 0, 16, 4, 0, 6),
            (15, 2, 64, 8, 5, 8),
            (36, 0, 128, 16, 0, 9),
            (40, 2, 128, 16, 9, 9),
            (68, 0, 128, 16, 0, 9),
            (124, 0, 16, 4, 0, 6),
        ] {
            let domain = 1usize << code_log;
            let base_message: Vec<Fp> = (0..base_rows * width).map(|_| rng.next_fp()).collect();
            let base_pads: Vec<Fp> = (0..base_rows * pads).map(|_| rng.next_fp()).collect();
            let extra_message: Vec<Fp> = (0..extra_rows * extra_prefix).map(|_| rng.next_fp()).collect();
            let extra_pads: Vec<Fp> = (0..extra_rows * pads).map(|_| rng.next_fp()).collect();
            let salts: Vec<[u8; 32]> = (0..domain).map(|_| rng.next_salt()).collect();
            let input = OracleCommitInput {
                base_rows,
                base_message: &base_message,
                base_pads: &base_pads,
                extra_rows,
                extra_prefix,
                extra_message: &extra_message,
                extra_pads: &extra_pads,
                width,
                pads_per_row: pads,
                code_log,
                coset_generator: Fp::new(crate::field::GENERATOR),
                salts: &salts,
                keys: salted_keys,
            };
            let (enc_cpu, tree_cpu) = CpuWideOracleCommitter.commit_oracle(&input, &ntt).unwrap();
            let (_, tree_v1) = CpuWideOracleCommitter
                .commit_oracle(&OracleCommitInput { keys: v1_same_keys, ..input }, &ntt)
                .unwrap();
            assert_ne!(tree_cpu.root(), tree_v1.root(), "v2 root must differ from v1 root");

            let fb0 = wide_commit_metal_stats().fallbacks;
            for &chunk_b in &[DEFAULT_MAX_CHUNK_BYTES, 1usize] {
                let (enc_mtl, tree_mtl) = MetalWideOracleCommitter::with_max_chunk_bytes(chunk_b)
                    .commit_oracle(&input, &ntt)
                    .unwrap();
                assert_eq!(wide_commit_metal_stats().fallbacks, fb0, "salted Metal commit must not fall back");
                assert_eq!(enc_mtl, enc_cpu, "encoded mismatch rows={} chunk_b={chunk_b}", base_rows + extra_rows);
                assert_eq!(tree_mtl.levels, tree_cpu.levels, "Merkle levels mismatch rows={} chunk_b={chunk_b}", base_rows + extra_rows);
                assert_eq!(tree_mtl.root(), tree_cpu.root(), "root mismatch rows={} chunk_b={chunk_b}", base_rows + extra_rows);
                for at in [0usize, domain / 2, domain - 1] {
                    let p_mtl = tree_mtl.path(at);
                    assert_eq!(p_mtl, tree_cpu.path(at));
                    assert!(MerkleTree::verify_path_keyed(
                        &tree_mtl.root(),
                        at,
                        &tree_mtl.levels[0][at],
                        &p_mtl,
                        salted_keys.node.as_ref(),
                    ));
                }
            }
        }

        // Unkeyed SaltedColumn is refused with Geometry error (never falls back).
        let bm = vec![Fp::new(3); 4 * 8];
        let bp = vec![Fp::new(5); 4 * 2];
        let salts = vec![[7u8; 32]; 32];
        let unkeyed_salted = OracleCommitInput {
            base_rows: 4,
            base_message: &bm,
            base_pads: &bp,
            extra_rows: 0,
            extra_prefix: 0,
            extra_message: &[],
            extra_pads: &[],
            width: 8,
            pads_per_row: 2,
            code_log: 5,
            coset_generator: Fp::new(crate::field::GENERATOR),
            salts: &salts,
            keys: OracleHashKeys {
                column: None,
                leaf: None,
                node: None,
                leaf_rule: LeafRule::SaltedColumn,
            },
        };
        assert!(matches!(
            MetalWideOracleCommitter::new().commit_oracle(&unkeyed_salted, &ntt),
            Err(WideCommitError::Geometry(_))
        ));

        // Over-limit rows = 125 (> MAX_SINGLE_CHUNK_SALTED_ROWS = 124) falls back cleanly under
        // HL_GPU_REQUIRED=0 (matching CPU byte-for-byte) and fails closed under HL_GPU_REQUIRED=1.
        let bm125 = vec![Fp::new(9); 125 * 8];
        let bp125 = vec![Fp::new(11); 125 * 2];
        let in125 = OracleCommitInput {
            base_rows: 125,
            base_message: &bm125,
            base_pads: &bp125,
            extra_rows: 0,
            extra_prefix: 0,
            extra_message: &[],
            extra_pads: &[],
            width: 8,
            pads_per_row: 2,
            code_log: 5,
            coset_generator: Fp::new(crate::field::GENERATOR),
            salts: &salts,
            keys: salted_keys,
        };
        let (enc125_cpu, tree125_cpu) = CpuWideOracleCommitter.commit_oracle(&in125, &ntt).unwrap();
        {
            let _req = crate::gpu::RequiredGuard::set(Some(false));
            let (enc125_fb, tree125_fb) = MetalWideOracleCommitter::new().commit_oracle(&in125, &ntt).unwrap();
            assert_eq!(enc125_fb, enc125_cpu);
            assert_eq!(tree125_fb.levels, tree125_cpu.levels);
        }
        {
            let _req = crate::gpu::RequiredGuard::set(Some(true));
            assert!(matches!(
                MetalWideOracleCommitter::new().commit_oracle(&in125, &ntt),
                Err(WideCommitError::Backend(_))
            ));
        }
    }
}
