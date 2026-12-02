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

## Hardening (2026-12-02, branch `claude/cubecl-hardening`)

This section answers D97's "before any port" conditions on this Mac. Raw outputs are in
`logs/hardening_*.txt`. `hashline` and `zkp-core` are still unchanged. The crate is test-only:
every coin in it is seeded (SplitMix64 and `ZkRng::new`), and no seeded path may ship.

**Short answer.**
- Every kernel now has 64-bit-safe addressing.
- A real matrix of more than 2^32 words (34.4 GB a buffer) gives the CPU's words and leaves.
- 64-bit addressing costs 1-3 % of GPU time where it is used. Below 2^32 elements a launch keeps
  32-bit addressing at no cost.
- The hiding (`MODE_ZK`) encoding and keyed BLAKE3 are byte-identical to the prover at 2^12 to
  2^21, up to the salted Merkle root.
- The turso database is gone from the build.

### 1. Addressing

- **Choice:** every kernel is `#[cube(launch_unchecked, address_type = "dynamic")]`:
  `k_head`, `k_tail`, `k_b3_chunk`, `k_b3_merge`, `k_b3_pair`, `k_probe`, and the test kernels
  `k_addr_probe`, `k_fill`, `k_gather_rows` and `k_gather_cols`.
- **Per launch:** the host passes `AddressType::from_len` of the largest buffer. That is 32-bit up
  to u32::MAX elements and 64-bit above. A forced 32-bit launch on a larger buffer is refused.
- **Offsets:** every global index is formed in `usize` by one named function:
  - `row_off(r, log) = r << log`, for the NTT rows;
  - `pad_off(r, q) = r * q`, for the ZK pads;
  - `enc_off(e, nn, j) = e * nn + j`, for the BLAKE3 words;
  - `cv_off(c, nn, j) = (c * nn + j) * 8`, for the chaining values;
  - `leaf_off(j) = j * 8`, for the digests.

  In-row positions (< 2^31) and twiddle indices (< 2^max_log) stay in u32.
- **Chunk arithmetic:** BLAKE3 now counts rows per chunk (at most 128), not bytes, so
  `rows * 8` can no longer overflow.
- **Host sizes:** every size goes through `checked_mul` and returns an explicit error; there are
  no truncating `as` casts. Zero rows launch nothing (NTT). A column of zero rows hashes the empty
  input, as `hash_columns_keyed` does (BLAKE3). Short buffers and `MODE_ZK` without pads are
  refused before any launch.
- **Offset probe (`addr`, part of `all`):** the kernels' own offset functions run on the device
  at 36 offsets, 17 of them above u32::MAX (up to about 2^51).
  - With 64-bit addressing they equal exact u64 arithmetic.
  - With 32-bit addressing they equal the value mod 2^32, which shows the probe detects a wrap.
- **Real buffer (`large`, guard run `60d32513ff8e`):** 2049 x 2^21 = 4,297,064,448 words, so
  byte offsets reach 34.4 GB.
  - The matrix is filled on the device, then the forward NTT of every row (64-bit picked
    automatically), then the column leaves, plain and keyed.
  - Rows 0, 1, 2047 and 2048 were compared whole with zkp-core's CPU NTT. Row 2048 lies entirely
    above word 2^32.
  - 64 columns were compared across all 2049 rows, and those columns' leaves plain and keyed.
  - All equal. The run took 15.7 s of wall time. The guard sampled a peak RSS of 1.45 GiB, but
    its `ps` sampling does not count the two 34.4 GB Metal buffers, so plan for about 70 GB.
- **Cost (`bench-addr 50`, guard run `32d1db307173`):** median GPU time, the same kernels
  launched both ways, alternating run by run.

| shape | hashline | CubeCL U32 | CubeCL U64 | U64 / U32 |
|---|---|---|---|---|
| NTT 2^20 x 1 | 0.283 ms | 0.249 | 0.252 | x1.012 |
| NTT 2^21 x 1 | 0.328 ms | 0.278 | 0.282 | x1.014 |
| NTT 2^20 x 16 | 2.086 ms | 1.857 | 1.909 | x1.028 |
| NTT 2^21 x 16 | 4.220 ms | 3.816 | 3.908 | x1.024 |
| leaves 64 x 2^16 | | 0.059 | 0.062 | x1.051 |
| leaves 512 x 2^16 | | 0.552 | 0.567 | x1.027 |

  The U32 and U64 outputs were asserted equal. Against hashline, the 64-bit NTT is still
  x0.86-0.93.

### 2. The hiding NTT start (`MODE_ZK`)

- **What the head does:** it builds hashline's mode-2 input, which is zkp-core
  `encode_buffer.rs` `initialize_row`. For i < n the input is (c_i - pad_i [i < q]) * h^i. For
  n <= i < n + q it is (pad_j, or pad_j - pad_{n+j} when n + j < q) * h^i. Above that it is zero.
  The coset generator is 7.
- **Shapes:**
  - inv_rate 2, 3 rows, q = 280 (the A8 shape's q), encoded widths 2^12 to 2^21;
  - 300 rows at 2^12, more than one BLAKE3 chunk a column;
  - inv_rate 8 with q = 600 > n = 512, the pad-difference branch.
- **Coins:** fixed, from `ZkRng::new` with a seed, drawn in the prover's order (pads, then salts).
- **References:**
  - the prover's own CPU commitment, `pcs::commit_zk_owned_with_tag` on zkp-core's `Cpu`
    backend, with the same coins (asserted);
  - hashline's `gpu::metal_commit_zk` (encoding read through `columns`, and its leaves).
- **Result (`zk`, part of `all`, guard run `763fdc5d78f4`):** at every shape, under both the
  legacy tag and a keyed profile tag, these are equal word for word:
  - the encoding: CPU, CubeCL 32-bit, CubeCL 64-bit and hashline;
  - the column leaves: CPU, CubeCL (both widths) and hashline;
  - the salted Merkle root: CubeCL's, computed on the device, against the CPU commitment's
    root.

  Example digests (first 16 hex digits of BLAKE3 of the words): 2^12 encoding
  `1fd064849752f501`, 2^21 encoding `ca7a9e29d1614655`; 2^21 keyed salted root `cb883b0cce685c3b`.
  All 24 rows are in `logs/hardening_all.txt`.

### 3. Keyed BLAKE3 (`keyed = 1`, D19)

- **The kernels:** `k_b3_chunk` and `k_b3_merge` take the key and a comptime `keyed` switch.
  Under a key the key replaces the IV, and KEYED_HASH goes into every flag word. These are
  hashline's `HashArgs.keyed` semantics, and `blake3::Hasher::new_keyed`'s.
- **Salting and the tree:** a new `k_b3_pair` computes the 64-byte keyed hash that salts a leaf
  (`salt_leaf_keyed`, the leaf key). The same kernel joins two Merkle nodes (`hash_pair_keyed`,
  the node key). With it, the whole salted tree of a ZK commitment runs on the device.
- **Keys:** they come from `HashTag::for_profile("cubecl-spike/d97-hardening/keyed-test/1")`, the
  prover's own derivation.
- **Results:**
  - Leaves of 64 rows (1 chunk) and 512 rows (4 chunks) x 2^16 columns, plain and keyed, equal
    the CPU, hashline's `k_hash_chunk`/`k_hash_merge` with `keyed = 1`, and `blake3::keyed_hash`
    spot checks.
  - Zero rows equal the hash of the empty input.
  - Keyed GPU time against hashline (guard run `2307bcb0daac`, median of 50): x0.845 at 64 rows
    and x1.013 at 512 rows. The plain figures were x0.856 and x1.005.

### 4. Dependencies

- **Manifest:** `cubecl = { version = "=0.11.4", default-features = false, features = ["std"] }`.
  The default crate feature is now `native` only; `wgpu-msl` is optional.
- **The audit's fix alone is not enough on the native backend.** cubecl-metal 0.11.4 depends on
  cubecl-cpp with its default features, and those switch on cubecl-runtime's `persistence`
  (turso) anyway.
- **Patch:** a `[patch.crates-io]` points cubecl-metal at `vendor/cubecl-metal-0.11.4`.
  - The vendored copy is the crates.io source: checksum
    `888e4a690a66a484e8fec9e61598b0af1c44a6af20fed64d7c8fd4e628843d64`, upstream git `d092bd99`,
    18 files, 148 KB, licences included.
  - It has one added manifest line: `default-features = false` on cubecl-cpp.
  - An upstream fix would retire the patch.
- **Crate counts** (unique packages, `cargo tree -e normal,build`, including hashline and
  zkp-core):

| graph | before | after |
|---|---|---|
| macOS build, native Metal only | 342 | **200** |
| macOS build, native + wgpu-msl | 370 | 231 |
| default features, all targets | 476 | 230 |
| `Cargo.lock` entries | 530 | 366 |

- **turso, turso_core and their tree:** gone from the lockfile and from every build graph.
- **tokio, rustls and ring:** in no macOS build graph, for any feature. They remain only as
  `Cargo.lock` entries that no feature of this crate reaches: rustls and ring through cubecl's
  optional cpu/cuda/hip backends (cubecl-llvm, tracel-llvm-bundler, ureq), tokio through
  wasm-bindgen-futures (wasm only). `cargo tree --target all --all-features -i rustls` prints
  nothing.
- **Lockfile SHA-256:** `35a85c7f7a7e46fe31111fb254419963f6c07826b915cdc5847f603c4d0718ca`.
- **Build:** the clean guarded build took 59 s (guard run `2ca226299f45`, `-j 8`, peak RSS
  4.1 GiB).

### 5. One command

`target/release/cubecl-spike all` runs probe, identity (plain NTT and commitment encoding, 32- and
64-bit), zk (`MODE_ZK`, unkeyed and keyed leaves, salted roots), blake3 (unkeyed, keyed, zero
rows) and addr. It prints one PASS/FAIL line per part and exits non-zero on any mismatch or
error. It ran in 8.3 s, all PASS, in guard run `763fdc5d78f4`.

`all --large` adds the real-buffer run. That run needs about 70 GB of device memory; give the
guard `--need-gib 80`.

### What remains for a port

- The pruned NTT head (A28, `k_ntt_head_pruned`): a speed shortcut, not ported. hashline picks it
  for rows whose nonzero words lie below half the width. The words are the same.
- The fused DIF-INTT to DIT-FWD path (`HL_METAL_FUSED_RS`, off by default): a speed shortcut, not
  ported.
- The opening side is not in the spike: the column gather and the folds with pads
  (`fold_rows_with_pads`). Neither are the sumcheck and Fiat-Shamir kernels.
- Part 2 (CUDA) is still open. It must re-run `all` and its digests on an NVIDIA machine.
  - On CUDA, 64-bit addressing may cost differently.
  - CUDA has no unified memory, so the large run needs a 70 GB-class card or a smaller variant.
- The cubecl-metal patch should go upstream, or be carried as a reviewed vendored crate.
- Production randomness: a port takes its pads and salts from `ZkRng::from_os`, as the prover
  does. Nothing seeded may ship.

## Reproduce

```
cargo build --release --locked --manifest-path ops/zkp-mvp/gpu-metal/cubecl-spike/Cargo.toml
target/release/cubecl-spike all [--large]       # every identity check; non-zero on any mismatch
target/release/cubecl-spike probe | identity | zk | blake3 <runs> | addr | large
target/release/cubecl-spike bench <runs> [rows] | bench-addr <runs>
# the wgpu-MSL backend: build with --features wgpu-msl, run with SPIKE_BACKEND=wgpu
```

(Run every build and GPU run through `scripts/zk60_resource_guard.py`, classes `build` and
`gpu`.)
