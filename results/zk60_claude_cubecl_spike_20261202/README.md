# D97 part 1: a Goldilocks NTT written once in CubeCL, on Metal

Measured 2026-12-02 (UTC), Apple M3 Ultra, macOS 26.5, branch `claude/cubecl-spike`.
Crate: `ops/zkp-mvp/gpu-metal/cubecl-spike/` (standalone, its own `Cargo.lock`, not in any
workspace; `hashline` and `zkp-core` manifests and locks unchanged). Raw outputs: `logs/`.

## Short answer

**Pass on Metal.** The CubeCL NTT gives the same words as zkp-core's CPU NTT and as hashline's
Metal NTT at 2^12, 2^16, 2^20 and 2^21. It is not slower: GPU time is x0.88 at 2^20 and x0.88
at 2^21 (median of 100 runs each). 64-bit unsigned integers are native on both Metal paths that
CubeCL offers. The CUDA half of D97's kill line (64-bit integers "on a needed target") is not
tested here; that is part 2.

## Version and backend

- **CubeCL `=0.11.4`** (released 2026-11-09). This is the newest stable release. The only newer
  one, 0.12.0-pre.3, is a pre-release.
- **Backend: `cubecl-metal`** (feature `metal-native`). This is CubeCL's native Metal runtime:
  CubeCL IR is compiled to MSL by `cubecl-cpp` and run through the Metal API (`objc2-metal`).
  Every number below uses it unless marked otherwise.
- The same binary also builds **`cubecl-wgpu` with the MSL compiler** (feature `wgpu-msl`, selected
  at run time with `SPIKE_BACKEND=wgpu`). This is wgpu's Metal backend with CubeCL's MSL passed
  through. It passes the same identity checks and times the same within noise. CubeCL's default
  WGSL path was not tried: WGSL has no 64-bit integers, and the MSL paths make it unnecessary.
- Lockfile SHA-256: `6bc5e8c5f92bd30b76be5f4c7d2b5824c9fd7f98ea186a030e5558619ab1153c`
  (530 packages locked, all features and all targets).

## 64-bit integer finding

- On Metal, CubeCL emits real 64-bit integers. `u64` is registered as a full-use type by
  `cubecl-metal` and becomes `uint64_t` (MSL `unsigned long`) in the generated source; see
  `logs/k_probe_generated.msl`. A probe kernel compared 65,544 operand pairs (random words plus
  edge cases: 0, p - 1, p, 2^64 - 1, 2^32 and so on) with the CPU, and every result was equal
  on both backends (`logs/probe.txt`). The pairs covered wrapping add, sub and mul (low 64 bits),
  `u64::mul_hi`, and Goldilocks add, sub and mul.
- A 64x64 -> 128 multiply exists as `a * b` (low half) plus `a.mul_hi(b)` (high half). On Metal,
  CubeCL lowers the 64-bit `mul_hi` to a 32-bit-half simulation (`himul_sim`), not to MSL's
  `mulhi`. That costs four 64-bit products for the high half, plus one for the low half.
- **Main kernel:** the field multiply is written as hashline's MSL `mul_64x64`: four 32x32 -> 64
  products on u64 values, transcribed into CubeCL. This makes no limb-format change; values stay
  canonical u64 everywhere.
- **Variant:** the `mul_hi` form is also built and checked (comptime switch). It is 4-8 % slower
  than the limb form on Metal (bench tables, second block). Nothing had to be rewritten with
  u32 limbs.

## The kernel

`src/cube_ntt.rs` holds the transform of zkp-core `ntt.rs`: bit reversal, then radix-2
Cooley-Tukey stages with w = tw[k * (max_n / len)]. Its structure copies hashline's fused
two-pass Metal NTT (`k_ntt_head` / `k_ntt_tail`, A27 defaults):

- **Head:** a 2048-element tile in shared memory, stages 1..11. Two stages are done per pass
  (radix 4 in registers). Stages up to 6 multiply by powers of 2 with shifts; the rest use the
  compact twiddle table.
- **Tail:** stages 12..log_n, two per pass.
- **Threads:** 512 per cube, the same as hashline.
- **Tables:** `NttTables::new(21)`, the prover's `ntt_log_at` for the block_compact profiles.

Mode (copy or zero-padded RS row), the power-of-2 depth and the multiply form are comptime
parameters.

## Byte identity (fixed seeds; same results on both CubeCL backends)

**Forward NTT, 1 row.** Compared word for word (digest = first 16 hex digits of BLAKE3 of the
output):

| size | zkp-core CPU | CubeCL (limbs) | CubeCL (mul_hi) | hashline Metal kernels | result |
|---|---|---|---|---|---|
| 2^12 | 55310a73510c9521 | same | same | same | EQUAL |
| 2^16 | 73164a4038215539 | same | same | same | EQUAL |
| 2^20 | 9b7f83c2f35cd12d | same | same | same | EQUAL |
| 2^21 | 845b67102200c041 | same | same | same | EQUAL |

**Through hashline's public API.** hashline has no stand-alone NTT entry point; its NTT runs
inside the commitment. So the second check calls `hashline::gpu::metal_commit` (plain form,
inv_rate 2, 2 rows) and reads the whole encoding back with `MetalCommit::columns`. This runs
hashline's own host code and kernels: inverse NTT x 1/n into the zero-padded forward NTT. CubeCL
does the same composite (inverse tables plus scale, then the RS head mode). Both are compared
with zkp-core `inverse` + `rs_encode`:

| encoded width | CPU | CubeCL | hashline `metal_commit` | result |
|---|---|---|---|---|
| 2^12 | 213fcecf53db9b61 | same | same | EQUAL |
| 2^16 | 5175728c39ee6a38 | same | same | EQUAL |
| 2^20 | d71199d731a30d92 | same | same | EQUAL |
| 2^21 | 82bc06e1e046fe02 | same | same | EQUAL |

**Conventions.** No ordering or coset conversion was needed. hashline's Metal NTT is the CPU's
transform: natural-order input, natural-order output, the same twiddle tables, no coset shift.
The bench also asserts that the two GPU outputs are equal on the timed input.

## Timing (resource guard, `--class gpu`; the machine was quiet apart from Spotlight indexing)

**Method.**
- hashline's kernels come from its `metal_kernels.metal`, compiled at run time as hashline does.
  They are dispatched with hashline's `encode_fused` arguments (MODE_COPY, forward tables, r4,
  compact head table, pow2 = 6, 512 threads), head and tail in one command buffer.
- **hashline GPU time** = GPUEndTime - GPUStartTime of that command buffer.
- **CubeCL GPU time** = the runtime's device-timed profile window. `cubecl-metal` reports
  `TimingMethod::Device`.
- **Wall time** = from enqueue to completion, data already resident.
- Runs are warm (5 warm-up runs), and the two implementations alternate run by run.

**Single row, 100 runs each (guard runs `fc5929957270` and `995b779d8228`).** Median GPU time
in ms:

| size | hashline Metal | CubeCL (limbs) | ratio | CubeCL (mul_hi) | ratio |
|---|---|---|---|---|---|
| 2^20 | 0.166 | 0.146 | **x0.88** | 0.152 | x0.91 |
| 2^21 | 0.306 | 0.271 | **x0.88** | 0.292 | x0.90 |

Wall-time ratios in the same runs were x0.95 to x0.99. At this size wall time is mostly the
cost of submitting and waiting.

**16 rows, 50 runs (guard run `0c995f0cde45`).** Median GPU time in ms:

| size | hashline Metal | CubeCL (limbs) | ratio | CubeCL (mul_hi) | ratio |
|---|---|---|---|---|---|
| 2^20 x 16 | 2.089 | 1.857 | x0.89 | 1.942 | x0.93 |
| 2^21 x 16 | 4.220 | 3.826 | x0.91 | 4.022 | x0.95 |

**wgpu-MSL backend, 100 runs (guard run `962365ebcba1`).** GPU ratio x0.88 / x0.87 (limbs);
wall ratio x1.06 / x1.01. wgpu adds a little submission overhead.

**Why CubeCL is faster: a hypothesis, not tested.** The CubeCL kernels are specialised at
compile time (mode, pow2, r4) and do their index arithmetic in u32. hashline's MSL branches at
run time on `args` fields and computes several indices in `ulong`, which the Apple GPU emulates.
If so, hashline's own MSL could recover the same ~10 %. The gain is not a property of CubeCL
itself.

## BLAKE3 leaves (step 7)

`src/cube_blake3.rs` transcribes hashline's default two-pass leaf hash (`k_hash_chunk` and
`k_hash_merge`, unkeyed) for a rows x 2^16 matrix of columns. The leaves equal zkp-core
`pcs::hash_columns` (the `blake3` crate; spot-checked against `blake3::hash` directly) and
hashline's Metal kernels. Guard run `a675030e3893`, 50 runs, median GPU time:

| rows (chunks per column) | hashline Metal | CubeCL | ratio |
|---|---|---|---|
| 64 (1) | 0.081 ms | 0.066 ms | x0.82 |
| 512 (4) | 0.512 ms | 0.542 ms | x1.06 |

## Build friction

- **Clean release build:** 1 min 46 s at `-j 8`, 370 crates compiled, a 1.7 GB target
  directory, and a 47 MB binary. These figures include hashline, which the identity check
  links.
- **Dependency graph** on macOS: 423 unique crates with `metal-native` only, 468 with
  `wgpu-msl` too. hashline and zkp-core account for about 52.
- **Heavy CubeCL dependencies:**
  - `pliron` (an MLIR-like IR) and `awint`.
  - `turso`, an embedded database. `cubecl-environment` pulls it in with default features,
    even for the Metal runtime alone.
  - wgpu 30 and naga, only with `wgpu-msl`.
- **API churn.** The 0.11 API (`&[T]` kernel args, `Shared::<[T]>::new_slice`,
  `cubecl::Device::metal(..).client()`) differs from most 0.4-0.9 era examples online. The
  `Runtime` trait is not public under `cubecl::`; `cubecl::Device` is the way to get a client.
- **Pitfalls hit (both cost one rebuild):**
  - Integer literals passed to `#[comptime]` parameters need explicit suffixes.
  - `let mut x = CONST;` followed by `x |= ...` compiles in Rust. It then fails at the first
    launch with a pliron "verification failed: expected cube.ptr" error. Write
    `let mut x = 0u32; x |= CONST;` instead.
- **Run-time compile.** Kernels are compiled to MSL and then by Metal at first launch, as
  hashline does. No Xcode toolchain is needed.

## What part 2 (CUDA) needs

- **Hardware:** an NVIDIA machine with a CUDA toolkit. Building `cubecl/cuda` needs no code
  change in these kernels; the device selection in `main.rs` gains a `cubecl::Device::cuda(0)`
  arm.
- **Two CUDA compiler paths to measure:**
  - `cuda`, the default, lowers through pliron/LLVM to PTX. Its 64-bit `mul_hi` is the same
    32-bit-half simulation as on Metal; check whether LLVM folds it back to `mul.hi.u64`.
  - `cuda-cpp` uses NVRTC and emits `__umul64hi`, as the old hand-written `kernels.cu` did.
  - Time both the limb and `mul_hi` multiply variants on each.
- **Reference:** byte identity against zkp-core's CPU NTT at the same sizes and seeds; the digests
  above must reappear. There is no current CUDA prover to compare speed against: the `gpu-cuda`
  module (`cuda.rs` plus `kernels.cu`, radix passes `k_ntt_p1`/`k_ntt_p2` with `__umul64hi`) is
  from the laptop era and does not build on the current line. A speed reference would be that
  module rebuilt against the 2026-10 tree, or an outside Goldilocks NTT.
- **Shared memory:** one 16 KB tile per cube, well inside CUDA's 48 KB default; 512 threads per
  block is fine.
- **Kill check:** confirm that `u64` is a full-use type on the chosen CUDA path (expected) with
  the probe subcommand.

## Verdict against D97

| line | result |
|---|---|
| equal bytes (CPU and Metal) | **met**: 2^12, 2^16, 2^20, 2^21, forward and commitment encode |
| no worse than x1.2 slower | **met**: x0.88 GPU at 2^20 and 2^21 (x0.89-0.91 at 16 rows) |
| kill: 64-bit integers unavailable on a needed target | **not triggered on Metal** (native `uint64_t`, both backends); CUDA unverified until part 2 |

Part 1 passes. Under D97 the prover's dependencies do not change unless a port is decided;
nothing in `hashline` or `zkp-core` was modified.

## Reproduce

```
cargo build --release --locked --manifest-path ops/zkp-mvp/gpu-metal/cubecl-spike/Cargo.toml
target/release/cubecl-spike probe | identity | bench <runs> [rows] | blake3 <runs>
SPIKE_BACKEND=wgpu target/release/cubecl-spike all
```

(Run every build and GPU run through `scripts/zk60_resource_guard.py`, classes `build` and
`gpu`.)
