# Direction of Inquiry: GPU-Friendly ("Op-Wasteful, Hardware-Aligned") ZKP Protocols & Computation Organization

**Date:** `2026-11-15`  
**Owner:** Coordinator (Inquiry Lead) + SOL (Metal / RTX 5090 Kernel Implementation)  
**Status:** Active Track -- Analytical Roofline `[MODEL]` + Empirical M3 Ultra Microbench (`microbench_gpu_friendly.py`)

## 1. Why Operation-Minimal ZKPs Lose on Modern GPUs

1. **Tensor/Matrix Units vs Scalar 64-bit Field ALUs (`>40x-190x` Compute Roof Gap):** On RTX 5090 (`sm_120`), dense INT8 Tensor Cores sustain `~1,500 TOPS` vs `~0.85 TOPS` scalar 64-bit Goldilocks modular mul. Inflating arithmetic ops by **`9x` (24-bit 3-limb slabs)** or **`36x` (64-bit Karatsuba 8-bit slabs)** to run on Tensor Cores raises the compute roof by **`49.0x` to `196.1x`** `[MODEL]`.
2. **Coalesced Streaming vs Random Gather/Scatter (`12x-15x` Bandwidth Gap):** An $O(N \log N)$ radix-16 coalesced NTT (`19.2x` more ops than $O(N)$ sparse RAA) finishes in `1.13 ms` vs `3.5 ms` on RTX 5090 (`3.4x` faster wall-clock despite `17.5x` more ops!) `[MODEL]`.
3. **Power-of-2 Padded Domains Beat Ragged Compaction (Already Measured in ZK60 `B3`):** Shrinking FFN width `16,384 -> 14,336` cut `14.29%` wasted lanes (`-424 KB` receipt) yet ran **`2.18%` SLOWER** on M3 Ultra Metal `[MEASURED]` (`MVP_STATUS.md:326`) due to ragged dispatch and piece-boundary branch masks.

## 2. Five Concrete Tracks (`G1-G5`)

- **G1 (Drop-In, Zero Verifier Change): INT8-Slab Tensor-Core / `simdgroup_matrix` Round-0/1 Sumcheck & Gram Folding** (`+9x` to `+36x` MACs, `0` inner-loop modular reductions, bit-identical Goldilocks transcript!).
- **G2 (Drop-In, Zero Verifier Change): Power-of-2 / 256-Tile Padded Dense Slabs** (formally keep `16,384` over `14,336` and pad ragged multi-plane batches to full warp tiles).
- **G3 (`W16R4` PCS Track): Tensor-Code / GEMM Reed-Solomon PCS (Brakedown / WHIR) + `B6b` Wide Rows (`2^18-2^20`)** (`>100x` more MACs on Tensor Cores, `2x-4x` faster GPU encode + shrinks 32L receipt `819 MB -> ~45 MB`).
- **G4 (`W16R4` Lookup Track): Coalesced Binary-Tree Fractional LogUp-GKR vs Atomic Table Scatter** (`+2x-3x` muls, `0` random scatter contention, eliminates `~45-52%` of committed PCS rows).
- **G5 (Drop-In RTX 5090 Unblocker): 32-Way Warp-Transposed On-GPU BLAKE3 Subtree Hashing** (`+10-25%` padded compressions, eliminates the `~60%` CPU Merkle/host bottleneck on RTX 5090 without changing receipt digests).

## 6. Cross-Review Update (`2026-11-16`): Synthetic `T1–T4` Withdrawn; Sound 0-ULP Chunked Kernel Verified in Stage 2 (`H128`)

Per co-coordinator Review `R2` (`results/zk60_claude_review_20261116/GPU_FRIENDLY_REVIEW.md`), the earlier synthetic `microbench_metal_gpu.mm` `T1–T4` table is **withdrawn** and must not be cited as verified production speedup evidence:
- `microbench_metal_gpu.mm` lacked CPU reference readbacks, omitted `- hi_lo` in `gl_mul` for `>24-bit` inputs, accumulated `K = 14,336` unchunked `FP32` products in `T1` (`9.32e8 > 2^24 = 1.677e7`), showed `16,384` padding was `1.135x` slower (`0.881x`) in `T2`, computed `512` byte-marginal bins rather than `65,536` joint bins in `T3`, and mocked `512`-wide tiles rather than production's `nn = 262,144` fused NTT in `T4`. Tracks `G2`, `G3`, `G4` are NOT routed into `W16R4` on that basis.

**Verified Replacement (`Stage 2` / `H128`, Audited & Hardened `2026-11-16`):**
- In `results/zk60_llama3_8b_feedforward_20261115/metal_int_gemm.mm` + `verify_stage2_hardening.py`, we implemented and verified the **mathematically exact 0-ULP `512`-column-chunked `simdgroup_float8x8` integer GEMM kernel** (`worst-case partial sum = 512 * 255 * 128 = 16,711,680 < 2^24 = 16,777,216`, headroom `65,536`, max exact chunk `514` cols):
  - **`0` bit error** against exact `int64` CPU reference across all `32` layers and `16,416,768` logits of trained `Llama-3-8B`, **`0` bit error** across `66` raw pre-shift `int64` GEMM matrices over 3 varied prompts, and **`0` bit error** on adversarial `255 x (-128)` boundary matrices (`stage2_r2_hardening_audit.json`).
  - Executes all `225` `Llama-3-8B` (`T=128`) integer GEMMs in **`509.77 ms`** GPU kernel time (`251.1 tok/s`, **`11.26x` faster** than `5,739.61 ms` CPU exact integer forward, and **`4.21x`** of `120.96 ms` native M3 Ultra `float16` GPU forward; direct speedup against the production witness forward kernel to be measured in `H128`).
