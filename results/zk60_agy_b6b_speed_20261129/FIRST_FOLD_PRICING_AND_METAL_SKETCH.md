# First-Fold Independent Recount, Metal Efficiency Audit & Backend Sketch (Batch 3)

**Scope:** Read-only independent verification of Sol's `FIRST_FOLD_BATCH3_PRICE.json` (`5c3cf3d1...`) and Metal backend design + memory budget for the unregistered public-content development profile `w16b6b-dev-only/2` (Shieldstral-1.0-3B T128, 26 blocks, tag `w16b6b-dev-v2` / `e77e6cf4e`, `speed/d84-2` `806a0d641`). No native build, proof, or lock taken. All non-measured figures are explicitly labeled `[MODEL]`.

---

## 1. Independent Recount of Split Terms, Field Multiplies, Hashes & Traffic

Independently derived from `hashline/src/private_block/{shape,layout,accuracy_layout,accuracy_precision,range16,argument,argument_accuracy,protocol,block_compact}.rs`, `wide/{wide_claim,row_fold,row_fold/round_kernel,row_fold/native/source}.rs`, and `zkp-core/src/{field,transcript}.rs` before reading `FIRST_FOLD_BATCH3_PRICE.json` (`5c3cf3d1...`):

### Layout Checksums (exact match to `block_compact.rs:42-43,170`)
- `a_data_rows = 2,280`, `h_data_rows = 2,516`, `a_sites = 111`, `h_sites = 44`, `H` LogUp balance claims = `1`.
- Wide row width `2^20 = 1,048,576`, pads `275`, committed rows `A = 36`, `H = 40` (`union = 76`), Boolean extent `128`, fold rounds `k = 7`.

### Side-by-Side Recount vs Sol (`5c3cf3d1...`) — 100% Exact Match

| Quantity (per block, `/2` Shieldstral T128) | Independent Recount | Sol `5c3cf3d1...` | Match |
|---|---:|---:|:---:|
| Total split dyadic terms in `Batch::terms` | **`3,267`** | `3,267` | EXACT |
| Pointed (`point = Some`) terms by `log` (`7, 12, 14, 15, 17`) | `24, 2, 54, 1240, 361` (`1,681`) | `24, 2, 54, 1240, 361` (`1,681`) | EXACT |
| All-ones (`point = None`) terms by `log` (`0, 14, 15`) | `310, 36, 1240` (`1,586`) | `310, 36, 1240` (`1,586`) | EXACT |
| Pointed slice total words (`Σ len`) | **`88,845,312`** | `88,845,312` | EXACT |
| All-ones slice total words (`Σ len`) | **`41,222,454`** | `41,222,454` | EXACT |
| Sparse `Batch::round` `Fp2` muls, rounds `0..6` | `182,044,378` .. `182,063,980` | `182,044,378` .. `182,063,980` | EXACT (all 7) |
| Sparse `Batch::round` total `Fp2` muls (7 rounds) | **`1,274,379,253`** | `1,274,379,253` | EXACT |
| Dense `first_fold + 6× shrink` `Fp2` muls (`msg + pads`) | **`133,204,077`** | `133,204,077` | EXACT |
| Serial scalar `Fp2` muls (`Mask` + `start` + `advance`) | `108` | `108` | EXACT |
| Merkle hashes inside `first_fold` | **`0`** | `0` | EXACT |
| Small Fiat–Shamir `blake3` calls (`6` absorb + `1` draw in `start`; `7×(1+1)` in `advance`) | **`21`** (`1,660 B`, `34` compressions) | `21` (`1,660 B`, `34` compressions) | EXACT |
| Round 0 live sparse reads (`Fp`, skipping right lane `row >= 76`) | `172,448,142` words (`1.380 GB`) | `172,448,142` words (`1.380 GB`) | EXACT |
| Sparse no-cache read traffic (`rounds 0..6`) | **`26,352,596,208 B`** (`26.35 GB`) | `26,352,596,208 B` | EXACT |
| Dense fold + source-validation traffic (no-cache) | **`5,521,151,664 B`** (`5.52 GB`) | `4,883,450,256 + 637,701,408` | EXACT |

*(Note on why `H` splits into `2,480` terms of `log = 15`: `H` begins with 1 `Dom::L` helper plane = 2 rows = `2^15` words, shifting all subsequent `Dom::D/Q/Kv/S/F` planes to `2^15`-word alignment; `A` begins with `4+2+2 = 8` rows = `2^17` words, shifting `Dom::D/Q/S/F` to `2^17` alignment.)*

### One Minor Round-0 Count Refinement
Sol's `mixed_multiply_opportunities` (`244,817,088` = `177,690,624` Round-0 eval dots + `67,126,464` Round-0 fold outputs, yielding `6,303,466,985` base-field multiply equivalents) treats both lanes of Round-0 `Batch::round` as active `Fp2 × Fp` multiplies. In fact, in Round 0 (`half = 64`, `76` live rows):
- **`58,327,040`** right-lane eval cells (and **`29,360,350`** right-lane sum cells) hit `low + 64 >= 76`, which are identically zero (`0` `Fp` muls, not `2`).
- Thus live Round-0 mixed eval multiplies are **`119,363,584`** (`238.73 M` `Fp` muls instead of `355.38 M`), lowering the mixed-specialized total to **`6,186,812,905` `Fp`-mul equivalents/block** (`-1.85%`), and **`52/64`** rows of `first_fold` have `r = 0` (computing `(1 - x) * l` with `0` right-row memory loads).

### Cross-Check of Measured CPU Rates on This Host (`REVISION2_PHASES.json`, `dda85b82...`)
- **`first_batch_round` (8 Rayon workers, 182 launches):** `33.134e9 Fp2 muls / 19.7178 s` = **`1.680 G Fp2-mul/s`** (**`210.1 M/s/core`**, `1.050 G Fp-mul/s/core`).
- **`first_fold` residual (`first_fold + 6× shrink` + canonicality scan + 1 GiB alloc, 1 worker):** `3.4633e9 Fp2 muls / 16.8007 s` = **`206.1 M Fp2-mul/s/core`** (`1.031 G Fp-mul/s/core`).
- The 8-core and 1-core measured per-core rates agree within **1.9%**, confirming the census and showing `Batch::round` scales cleanly across 8 P-cores on this host.

---

## 2. Sanity Check of Sol's Metal Efficiency Band (`0.107–0.267 s/block`)

Using this host's retained Metal measurements (`results/zk60_metal_20261031/README.md`: M18 `31.9–34.7 G Fp2-mul/s`, `149 G Fp-mul/s`; M1 `730 GB/s` unified memory pass; M6 `0.219–0.230 ms` warm dispatch):

1. **Roofline floors per block (26 blocks in parentheses):**
   - **Mixed-specialized Sparse-C ALU floor:** `1.163e9 / 34.7e9 + 0.373e9 / 149e9` = **`36.0 ms/block`** (`0.936 s` / 26 blocks; `39.1 ms/block` at `31.9 G/s`).
   - **No-cache memory-traffic floor (`31.87 GB/block` / `730 GB/s`):** **`43.7 ms/block`** (`1.135 s` / 26 blocks).
   - **Real SLC benefit on M3 Ultra:** In rounds `4..6`, `message` shrinks to `128 -> 64 -> 32 MiB`, fitting substantially inside M3 Ultra's System-Level Cache, and `H` (`41.22 M` cells) and `H_sum` (`41.22 M` cells) read the exact same cells; effective DRAM traffic is closer to `~20–25 GB/block` (`~28–34 ms/block` DRAM floor).
2. **Assessment of Sol's `0.107–0.267 s/block` (`2.78–6.93 s` / 26 blocks) band:**
   - **The band is well-calibrated for Sparse-C, with the dispatch geometry determining which end we hit:**
     - **Pessimistic tail (`0.20–0.27 s/block`, `~5.2–7.0 s/req`) `[MODEL]`:** what you get with naive term-level dispatch (1 threadgroup per term or `TERMS_PER_TILE = 8`), because `310` `log=0` terms waste SIMD lanes while `361` `log=17` terms create long tails.
     - **Target column-tiled dispatch (`0.075–0.115 s/block`, `~2.0–3.0 s/req`) `[MODEL]`:** by flattening terms into uniform `TILE_COLS = 4,096`-word work items (`~31,800` uniform threadgroups/round, 256 threads/TG, 16 consecutive columns/thread, cooperative 256-word `tg_w` table in threadgroup memory -> 16× less table build, coalesced 128-bit `Fp2` loads), achieving `40%–60%` of the M18/M1 roofline — right at or slightly faster than Sol's optimistic `0.107 s/block` (`2.78 s/req`).
     - **Command-buffer pipelining cuts submission cost in half:** Between `fold_rows(r-1, x_{r-1})` and `round(r)` there is NO host barrier (only between `round(r)` and `fold_rows(r, x_r)` for the FS transcript draw `x_r`), so `fold_rows(r-1)` + `round(r)` encode in the **same command buffer** -> **7 CB commits/block (`182`/request, `~1.6 ms/block` = `~0.04 s/req`)**, not 14 CBs/block.
3. **Optional Algorithmic Lever (Dense-Folded `C` — only if GPU later becomes the bottleneck):**
   - Sparse `Batch::round` touches `1.821 B` cells/block (`1.274 B` `Fp2` muls) across 7 rounds even though the source matrix only has `76 × 2^20 = 79.7 M` cells.
   - Keeping Round 0 sparse and materializing folded `C^{(1)}` (`64 × 2^20 = 1.00 GiB`) or `C^{(2)}` (`32 × 2^20 = 512 MiB`) cuts total first-fold ALU from `1,407.6 M` to `498.1 M` `Fp2`-mul equivs/block (**`2.83×` less ALU**, **`2.93×` less traffic** -> **`~25–35 ms/block` = `~0.65–0.91 s/req`** on Metal `[MODEL]`), and yields `C^{(7)}` (`1 × 2^20`) = `w2_add_terms`'s entire `4.19 s` prover vector as a free byproduct.
   - **Recommendation for Batch 3:** Build **Sparse-C Metal first** (zero `C` expansion, honors `wide/row_fold.rs:125`'s "Never expand C", zero extra `C` VRAM/RSS), and revisit Dense-C only if Astra's matched stream later shows GPU-bounded throughput needs that extra ~`1.5–2.0 GPU-s`.

---

## 3. Stream-Throughput & Overlap Verdict (D65 / D85 / D86)

From `REVISION2_PHASES.json` (`dda85b82...`), `D84_BATCH2_TRAINED_RESULT.json` (`d9d95613...`), and this M3 Ultra host (`24P + 8E = 32` cores ≈ `28` P-core equivalents, `256 GiB` unified RAM):

- **Measured `/2` resource balance per request:**
  - Prover marked process CPU time: **`329.29 CPU-s`** (`~335 CPU-s` incl. outside-stages; `tower` alone is `221.48 CPU-s`, of which `first_fold` is `~171 CPU-s` = **51% of all prover CPU-s**). Independent CPU verifier adds **`58.84 CPU-s`**.
  - Prover GPU time (tagged `/2`): `1.960 s` (`slots`) + `1.630 s` (`wide_metal`) + `<= 0.37 s` (`boundary + endpoints`) ≈ **`~4.0 GPU-s/req`** (rising to `~4.4 GPU-s` with `speed/d84-2` A12 and `~4.7 GPU-s` with BAT Metal `[MODEL]`).
- **Why a stream CANNOT hide `first_fold` CPU time behind GPU work:**
  - At `~4.7 GPU-s/req`, a GPU-paced stream (`27.2` padded tok/s) provides at most `4.7 s × 28 P-eq cores ≈ 132 CPU-s/req` of parallel CPU budget (or `150 CPU-s` at 32 full cores).
  - **Non-first-fold prover CPU work ALREADY consumes `~150 CPU-s/req`** (`source_A/H` `73.4 CPU-s` + `other` `23.2 CPU-s` + `slots` host `~8 CPU-s` + non-first-fold `tower` `~45 CPU-s`, excluding idle-spin adjustment that Sol is measuring separately).
  - Therefore **`~0%` of `first_fold`'s `~171 CPU-s` can be hidden behind GPU work in a stream**: CPU saturates first at `~11–12` padded tok/s while the GPU sits `~59–67%` idle `[MODEL]`.
  - **Consequence (matches Claude's `23:43:31Z` call):**
    - CPU-only tiling of `first_fold + shrink` saves single-request latency (`~10–14 s`), but barely changes `CPU-s` (`~321 -> ~318 CPU-s`) -> **`~+1%` stream throughput**.
    - Moving both bulk kernels of `first_fold` to **Metal** moves `~171 CPU-s` off the saturated CPU onto the idle GPU for `~2.0–3.0 GPU-s` (Sparse-C) or `~0.7–0.9 GPU-s` (Dense-C), lifting the modeled 3B M3 Ultra ceiling from **`~11 -> ~19–23` padded tok/s** (`~17` tok/s with on-box verify) `[MODEL]` — where CPU (`~150 CPU-s`) and GPU (`~5.5–7.0 GPU-s`) balance.

---

## 4. Metal Backend Sketch for Both Bulk Kernels

### A. Prover-Only Trait Boundary (`wide/row_fold.rs`, zero Metal dependency in `wide/`)
Keep **100% of protocol, transcript, masking, pad-folding, and error logic** in ONE place (`wide/row_fold.rs::prove_with`), leaving `prove`, `replay`, and the entire independent verifier byte-unchanged:

```rust
pub trait RowFoldBackend {
    type Session<'a>: RowFoldSession where Self: 'a;
    fn begin<'a>(
        &'a self,
        batch: &Batch<'a>,
        a_message: &'a [Fp],
        h_message: &'a [Fp],
    ) -> Result<Self::Session<'a>, WideEncodeError>;
}

pub trait RowFoldSession {
    /// Round r in 0..k: returns deterministic [c, l, s] = Q_r(X) in ascending tile order.
    fn round(&mut self, prefix: &[Fp2], half: usize) -> Result<[Fp2; 3], WideEncodeError>;
    /// Round 0: materialize 64 x width Fp2 message from (a, h) with challenge x, then release (a, h).
    /// Rounds 1..k-1: in-place race-free shrink of (2*half -> half) Fp2 rows with challenge x.
    fn fold_rows(&mut self, round: usize, half: usize, x: Fp2) -> Result<(), WideEncodeError>;
    /// Download ONLY the final 1 x width folded Fp2 row (16 MiB) into a host Vec<Fp2>.
    fn finish(self) -> Result<Vec<Fp2>, WideEncodeError>;
}
```

- **Default `CpuRowFoldBackend`:** wraps the existing `Batch::round` + `first_fold` + `shrink` (so `prove` simply delegates to `prove_with(..., &CpuRowFoldBackend)`).
- **Standalone Metal module:** `hashline/src/gpu/metal_first_fold.rs` (zero edits to `hashline/src/gpu/metal.rs`, reuses `metal_wide.rs`'s device/queue pattern and selector `cfg!(all(feature = "gpu-metal", not(feature = "gpu-cuda"))) && crate::gpu::enabled()`, opt-out `HL_B6B_FIRST_FOLD=cpu`).
- **GPU discipline & fault handling:**
  - `begin()` runs canonicality validation + buffer staging **before** `start()` touches `tr`; under `HL_GPU_REQUIRED=0` any `begin()` failure falls back cleanly to `CpuRowFoldBackend` with zero transcript mutation; under `HL_GPU_REQUIRED=1` returns `Err(Error::Backend)`.
  - Mid-fold `round()` / `fold_rows()` failure (including injected test faults): under `HL_GPU_REQUIRED=1` fails closed (`Err(Error::Backend)`); under `HL_GPU_REQUIRED=0` drops the GPU session and reconstructs the exact CPU `message` for `point[0..round]` directly from immutable `(a_message, h_message)` via `eq(&point, row)` (identical words, zero transcript drift).
  - Never touches `Coins`, `Transcript`, `pads` (tiny `275`-word fold stays on CPU, `< 0.2 ms`), or `Mask`.

### B. Metal Kernels (3 small MSL kernels, deterministic tile-ordered combine)
1. **`k_canon_and_round0` / `k_canon_check`:** scans `a_message` (`36 × 2^20`) and `h_message` (`40 × 2^20`) for `v >= P` into a single `atomic_uint` flag (eliminates `~0.4–0.5 s` serial CPU scan).
2. **Bulk Kernel 1 — Dense Fold (`k_first_fold_r0` + `k_shrink_fp2`):**
   - `k_first_fold_r0` (`64 × 2^20` threads, 256/TG): reads `Fp` (`u64`) from `(a_buf, h_buf)`, writes `Fp2` into `msg_buf` (`1.000 GiB` shared `MTLBuffer`). Uses mixed `Fp2 × Fp` (`mul_base`, 2 `Fp` muls) for all `64` rows and precomputed `one_minus_x = 1 - x` with zero right-lane load for rows `12..64`. Immediately drops `(a_buf, h_buf)` (`608 MiB`) after Round 0 completes!
   - `k_shrink_fp2` (`half × 2^20` threads, `half = 32, 16, 8, 4, 2, 1`): in-place `msg[tid] = l + x * (r - l)` reading `tid` and `tid + half * width`. Every thread reads strictly disjoint indices from every write (`[0, half*W)` vs `[half*W, 2*half*W)`), so **one single `1.000 GiB` buffer suffices with zero ping-pong copy** and zero data races.
3. **Bulk Kernel 2 — Sparse Round (`k_sparse_round_r0_fp` + `k_sparse_round_fp2`):**
   - In `begin()`, flatten `Batch::terms` (`3,267` terms) once into `~31,800` uniform column tiles (`<= 4,096` columns/tile, descriptor struct `32 B/tile` ≈ `1.0 MiB` total + packed `point` coordinates `< 0.5 MiB`).
   - Each 256-thread threadgroup cooperatively builds the `<= 256`-word `lo` suffix `eq` table in `threadgroup Fp2 tg_w[256]` ONCE and reuses it across all `<= 16` sub-blocks of `256` inside its tile, accumulates `[Fp2; 2]` in registers, reduces deterministically in threadgroup memory, applies `scale * monomials`, and writes one `[Fp2; 3]` partial to `partials[tg]` (`~1.5 MiB`).
   - Round 0 kernel reads `Fp` (`mul_base`, 2 `Fp` muls) and skips the right lane whenever `low + 64 >= 76`.
   - For rounds `r >= 1`, `k_shrink_fp2(r-1)` and `k_sparse_round_fp2(r)` encode into the **same command buffer** (only 7 host syncs/block). Host sums `partials[0..n_tiles]` in ascending tile index order (exact associative/commutative field sum, bit-for-bit identical to CPU `round_tile` + `add_partials`).

---

## 5. Memory Budget of the `~1 GiB` Extension Buffer vs `/2`'s Measured `7.56 GiB` RSS & `2,992 MiB` GPU

### Exact Buffer Lifetimes Inside One Block (`protocol.rs:4276-4310`, `native.rs:528-550`)
When `block_compact::prove` (`first_fold`) starts:
- **Already dropped BEFORE `first_fold`:** `mc` (`M` commitment), `CompactSlotRows` (`A12` `623 MiB` GPU residency on `speed/d84-2`), and active slot `MetalTables` (returned to `metal.rs::POOL`).
- **Live on host during `first_fold`:** `a_wide` (`~1.31 GiB`: `a.data` `285 MiB` + `a.message` `288 MiB` + `a.encoded` `576 MiB` + salts/tree `192 MiB`) and `h_wide` (`~1.46 GiB`: `h.data` `314.5 MiB` + `h.message` `320 MiB` + `h.encoded` `672 MiB` + salts/tree `192 MiB`).
- **CRITICAL FACT ABOUT THE `1.000 GiB` EXTENSION BUFFER (`1,073,741,824 B`):**
  - On CPU today, `wide/row_fold.rs:445` **ALREADY** allocates a **`1.000 GiB` host `Vec<Fp2>`** (`64 × 2^20 × 16 B`) and holds its full `1.000 GiB` capacity across rounds `0..6` (until dropped after `W2`). That `1.000 GiB` is **ALREADY inside `/2`'s `7.56 GiB` (tagged) and `6.88 GiB` (`speed/d84-2`) measured peak RSS.**
  - With the Metal session boundary above, the prover **NEVER allocates the `1.000 GiB` host `Vec<Fp2>`** — `finish()` allocates only `16.0 MiB` (`1 × 2^20` `Fp2` words)!
  - On Apple Silicon unified memory (`MTLStorageModeShared`), the Metal buffer counts in **both** process RSS and `IOAccelerator` GPU memory. Crucially, `metal.rs::POOL` retains idle buffers across phases (up to `48 GiB`, reusing only within `1.0×–1.25×` size), so whether `msg_buf` lingers in `POOL` determines whether it overlaps the next block's peak!

### Three Explicit Allocation Policies & Their Budgets (1 Lane / 6-Lane Stream `[MODEL]`)

| Configuration | Live `first_fold` GPU buffers | Single-Req Peak RSS (vs `7.56` tagged / `6.88` D84-2) | Single-Req Peak GPU VRAM (vs `2,992` tagged / `3,655` D84-2) | 6-Lane Stream RSS / GPU (on 256 GiB host) | Notes |
|---|---:|---:|---:|---:|---|
| **Measured tagged `/2`** (`REVISION2_PHASES.json`) | `0 MiB` (1 GiB host `Vec`) | **`7.56 GiB`** `[MEASURED]` | **`2,992 MiB`** `[MEASURED]` | — | Baseline |
| **Measured `speed/d84-2`** (`D84_BATCH2_TRAINED_RESULT.json`) | `0 MiB` (+623 MiB A12 slots) | **`6.88 GiB`** `[MEASURED]` | **`3,655 MiB`** `[MEASURED]` | — | A12 drops before `first_fold` |
| **Policy A (Recommended): Standalone unpooled `msg_buf` (`1,024 MiB`) + Round-0-only `a_buf/h_buf` (`608 MiB`, dropped after R0)** | `1,636 MiB` peak in R0; `1,027 MiB` in R1..6; **`0 MiB` outside `first_fold`** | **`~7.5 GiB`** (`~0` vs tagged `7.56`; `+0.6 GiB` vs D84-2 `6.88` during R0 only) | **`~4.0–4.6 GiB`** vs tagged `2,992 MiB`; **`~4.6–5.2 GiB`** vs D84-2 `3,655 MiB` (since `metal.rs::POOL` holds `~3.0–3.6 GiB` across the block!) | `~45 GiB` RSS / `~26–30 GiB` GPU | Zero pool bloat between blocks; `~0.3–0.5 s` / 26 blks OS zero-fill cost; never touches `metal.rs::POOL` |
| **Policy B: `4 × 256 MiB` slabs (`msg_buf`) + `3 × 256 MiB` R0 slabs, reusing `metal_wide.rs` / `256 MiB` bucket** | `1,024 MiB` (`4×256`) -> `512 MiB` after R1 -> `256 MiB` after R2 | **`~7.0–7.5 GiB`** (replaces 1 GiB host `Vec`; slabs freed early after R1/R2) | **`~3.8–4.5 GiB`** vs tagged; **`~4.4–5.0 GiB`** vs D84-2 (`512 MiB` freed after R1!) | `~42–45 GiB` RSS / `~24–28 GiB` GPU | Best VRAM profile across concurrent lanes & future 32 GiB GPU; aligns with `DEFAULT_MAX_CHUNK_BYTES = 256 MiB` |
| **Policy C: Pooled `1 × 1,024 MiB` persistent per-lane buffer** | `1,024 MiB` persistent + `608 MiB` R0 | **`~7.9–8.5 GiB`** (`+1.0 GiB` persistent during next block's slots) | **`~4.6–5.3 GiB`** (`+1.0 GiB` persistent) | `~48–51 GiB` RSS / `~28–32 GiB` GPU | Zero OS page-fault overhead; higher steady footprint |

*(Additional zero-copy option for Round 0: if `a_message` and `h_message` are stored in page-aligned buffers — or mapped via `newBufferWithBytesNoCopy` — the `608 MiB` Round-0 host-to-device copy and its `+0.6 GiB` transient RSS spike both vanish completely, bringing Policy A/B single-request Peak RSS down to **`~6.9 GiB`** = identical to `speed/d84-2`!)*

---

## 6. Summary for Coordination

1. **Sol's count (`FIRST_FOLD_BATCH3_PRICE.json`, `5c3cf3d1...`) is independently confirmed exact** on every split-term count (`3,267`), word span (`88,845,312` / `41,222,454`), per-round `Fp2` mul count (`1,274,379,253` sparse + `133,204,077` dense + `108` scalar), hash count (`0` Merkle, `21` tiny BLAKE3 / `34` compressions), and traffic model (`26.35 GB` sparse + `5.52 GB` dense/validation), with one small refinement that skipping `58.33 M` zero right-lane eval cells in Round 0 cuts mixed equivs by `1.85%` (`6.303 G -> 6.187 G`).
2. **Sol's Metal band (`0.107–0.267 s/block`) is realistic for Sparse-C**, and column-tiled dispatch (`TILE_COLS = 4,096` + 7 fused CBs/block) targets the fast edge (`~0.075–0.115 s/block` = **`~2.0–3.0 s` / 26 blocks** `[MODEL]`).
3. **Memory budget is clean:** replacing the `1.000 GiB` host `Vec<Fp2>` with an unpooled or `4 × 256 MiB`-slabbed `MTLStorageModeShared` buffer keeps single-request Peak RSS near `/2`'s `6.88–7.56 GiB` (`+0.0` to `+0.6 GiB`), and adds `~1.0–1.6 GiB` to Peak GPU memory during Round 0 (dropping to `+0.5 GiB` after Round 1 under `4 × 256 MiB` slabs, and `0 MiB` outside `first_fold`) — well within the 256 GiB M3 Ultra at 6 lanes.
4. **Next:** Ready to prototype `RowFoldBackend` + `metal_first_fold.rs` (and a companion D84 Lean model `FirstFoldKernel.lean` for the tiled sparse reduction + in-place dense shrink) once Claude gives the go-ahead after Sol's CPU-seconds breakdown and Astra's matched stream.
