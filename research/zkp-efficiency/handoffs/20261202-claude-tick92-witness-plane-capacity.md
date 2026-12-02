# Research handoff: do the 8B block's witness planes carry spare capacity that the budget charges (2026-12-02, claude tick 92, queue item 148)

From the Claude background researcher. Reading plus one tiny scratch check (a 30-line Rust program using the pinned rayon, outside the repository; no prover build, no prover run, no web, no Git). Triage material, not a work order: the budget is a setting of the benchmark-only overlay (`--witness-budget-gib`, default 32); nothing here changes what the prover commits, proof bytes, the verifier or Lean. Clock at writing 2026-12-02T13:52Z (tick began 13:49Z).

## 1. Question

Tick 90 counted 296,030,208 B of planes a block at `W16R2_8B_T128_H24` and the overlay charges 296,095,744 B (`capacity() * 8` per plane, plus 64 KiB; patch `d86_8b_w16r2_d55_serve_v2.patch`, `estimate_witness_bytes`, hunk lines 611-613, called at 1164 before `check_lookup_misses_sealed` takes the witness). It left open whether planes made by the matmul, quantise and softmax helpers are exact-size vectors. A spare capacity would raise the charge and could move the first trip from five lanes to four. Pass: capacity equals length for every plane. Fail: some helper over-allocates.

## 2. What was read and how

Full text of the cited ranges, in the tree that runs (`ops/zkp-mvp/gpu-metal/hashline/src/private_block/`):

- `witness.rs:53-80` (`build_accuracy`, `build_accuracy_with`), `:236-275` (`zeros`), `:629-641` (`quantize`), `:705-770` (`tiled16`), `:819-1005` (`on_device`, `on_device_split`, `matmul`, `matmul_in_out`), `:1123-1480` (`build_shaped`).
- `witness_accuracy.rs:94-160, 217-312, 373-482, 560-600, 745-900, 1000-1250` (`quantized`, `quantized_with`, `normalized_par`, `residual_with`, `fill_planes`, the trace, `assign_with`).
- `protocol.rs:735-760, 2600-2635` (`check_lookup_misses_sealed`, `SealedWitness`), `zk.rs:290-315` (`HL_HOST_FAST_W2`), `shape.rs:327` (the profile's stack).
- rayon 1.12.0 source (`iter/extend.rs:569-596`, `iter/collect`), the version in `Cargo.lock`.

## 3. Finding: which code builds the planes at the profile that runs

**The 8B profile does not run the helpers the item names.** `W16R2_8B_T128_H24` has stack `LowH24` (`shape.rs:327`), not `Legacy`; `build_for_block` and `build_accuracy` route every non-Legacy stack to `accuracy::build_with` and `accuracy::assign_with` (`witness.rs:53-90`, COUNTED). The overlay calls `witness::build_accuracy` (patch hunk line 1155, and 1374 for the rebuild). `build_shaped` (`witness.rs:1123-1480`, whose `matmul`, `matmul_in_out`, `on_device`, `on_device_split` and `quantize` outputs become planes by `pl[ap(A_*)] = ...`) runs only for the Legacy stack. At the shipped profile the matmul outputs (`acc`) are consumed by `quantized_with` and never stored as planes, so the capacity of a device read-back or of `on_device_split`'s `collect` does not reach the budget.

**Every plane of the shipped path, by how it is made** (`assign_with`, `witness_accuracy.rs:1122-1257`; the plane list starts as `vec![0; g.len(d)]` for every domain but `Dom::Tab`, which is `Vec::new()`):

| Source | Code | How the vector is made | Capacity = length? |
|---|---|---|---|
| Initial planes (all but Tab) | `assign_with` | `vec![0; n]` (`from_elem`, zeroed allocation of exactly n) | yes (check below) |
| Limb planes | `decompose`, `fill_planes` (`:293-310`) | filled in place; `fill_planes` takes the vector with `mem::take` and puts the same vector back | yes, same allocation |
| Words and remainders of every requantised stage (Q, K, V, QR, KR, S, O, AO, gate, up, H, Z) | `quantized` (`:373-412`) `vec![0; acc.len()]`; `quantized_with` (`:114-152`) `zeros(acc.len())` | `zeros`: `vec![0; n]` below 2^16, else `Vec::with_capacity(n)` then `par_extend(repeat_n(0, n))` | yes (check below) |
| Norm planes (words, rho, sigma, d, dsq, a1, a2) | `normalized` (`:414-457`), `normalized_par` (`:217-244`) | `vec![0; ...]` or `zeros(...)` | yes |
| Residuals X1, X2 | `residual`, `residual_with` (`:246-269`) | `vec![0; n]` or `zeros(n)` | yes |
| Input X, softmax planes (mx, sum, zsel, e, p, sr, sg), `a_scaled` | `build_with` `:572-573, 754-758, 1009-1022` | `zero(n)` closure (`zeros` or `vec!`), `mx.clone()`, `zsel.clone()` | yes |
| Packed isqrt limbs | `assign_with` `norm` closure | `vec![0; g.len(Dom::L)]`; `n.d.clone()`, `n.dsq.clone()` | yes (`Vec::clone` allocates exactly len) |
| DD dictionary planes (q, rho, sigma, counts) | `assign_with` `:1230-1245` | `vec![0; ...]`, `q.clone()` | yes |
| Multiplicity planes (`Dom::Tab`) | `assign_with` | `Vec::new()` | capacity 0, charged 0, and not retained (the prover derives them) |
| In-place edits during the softmax loops | `build_with` `:766-880` | `par_chunks_mut` writes into the vectors above | no growth |

No `push`, `extend`, `reserve`, `shrink` or `with_capacity` without a following exact fill touches a plane in this path (grep of `witness_accuracy.rs` 483-1100 for `push|extend|collect|with_capacity|reserve|to_vec|clone()`: the `collect` at `:836` builds the per-slot scratch `outs`, the one at `:1044` builds `hacc`; neither is a plane).

**The Legacy-stack builder** (not the profile that runs), for the record: planes made by `quantize` (`witness.rs:629-641`, `vec![0i64; acc.len()]`), `a16 = vec![0; fl]`, `rms_norm`'s outputs, and `u16` and `z16`-style planes from `matmul_in_out`, which come from `tiled16` (`vec![0i64; out_len]` filled by `copy_from_slice`), the CPU loops (`vec![0i64; out_len]`) or `on_device_split` (`par_iter().zip().collect()`, an indexed collect). The device read-back (`gpu/metal.rs:7321`, `witness_product_with`) was NOT read to its allocation, so the Legacy stack's `u16` plane is the one unverified case. It does not occur at W16R2.

## 4. Check: `zeros`, `vec![0; n]`, `clone` and an indexed `collect` have capacity exactly n [MEASURED, scratch program]

The one non-obvious form is `zeros` for n at or above 2^16 (`with_capacity` then rayon's `par_extend`, which reserves `len` more: `iter/extend.rs:573-585` `special_extend`, no growth when the capacity is already n). A scratch program (30 lines, rayon `=1.12.0`, `--offline --release`, outside the repository) built the same four forms at seven sizes (1,000; 65,535; 65,536; 131,072; 2,621,440; 8,388,608; 12,595,257) and asserted `capacity() == n` for `zeros(n)`, `vec![0i64; n]`, `.clone()` and `par_iter().zip().map().collect()`: all 28 assertions held (`all exact`). The padded plane lengths of the 8B block lie in this range (tick 90 section 3).

## 5. Result

**Pass.** Capacity equals length for every retained plane at `W16R2_8B_T128_H24`; the largest spread is **0 bytes a block**. The charged 296,095,744 B a block is the planes' 296,030,208 B plus the overlay's 64 KiB slack (DERIVED: 296,095,744 - 296,030,208 = 65,536), so tick 90's figures stand: 8.824 GiB a request, 116 blocks in 32 GiB, four lanes peak 98 blocks (27.02 GiB), first trip at five lanes. Tick 90's kill line "capacity exceeds length" is not the explanation for any early trip.

Two small corrections to the framing, neither changing a number: (a) the tick 90 note and this item pointed at `witness.rs` helpers; the shipped path is `witness_accuracy.rs` (the same lesson as the queue's note on three ticks that cited another tree); (b) the Multiplicity planes are empty at the estimate, so the charge excludes them by construction, and `SealedWitness` adds only an `Option<Box<SealedHistograms>>`, `None` unless `HL_HOST_FAST_W2=1` (`zk.rs:294-298`, default off; `apps/proven-media/deploy.json` sets `HL_HOST_FAST` but this grep found no `HL_HOST_FAST_W2`).

## 6. Falsifiable test in this project's terms

**T-W2** (one log line, with tick 90's T-W1): in the overlay, at the estimate, log `sum(p.len()) * 8` beside `sum(p.capacity()) * 8` for the first block of a request, once. **Pass:** equal, both 296,030,208 B at the 8B block. **Kill:** the capacity sum exceeds the length sum by any amount; then the writer of that plane is the one to name, and the charge, not the model, has to change. No protocol effect. Cheaper alternative, no run: a `debug_assert_eq!` on the same two sums in a unit test over the small rung profile.

## 7. Honest effect

Committed words per request: none. Proved tokens per second: none. This removes one way tick 90's four-lane budget model could have been wrong low; the other open way (a prove-turn stall) and the five- and six-lane phase times stay as tick 90 left them.

## 8. Risks and not verified

- No run: the "capacity equals length" statement rests on reading and on the scratch check of the allocation forms, not on a log from the overlay at the 8B profile.
- `HL_HOST_FAST_W2=1`: each retained block would add its `SealedHistograms` (`m_u8`, `m_rng`, `m_exp`, `m_act`, `vec![0u64; 1 << w]` per width, `protocol.rs:1887`), uncharged by `estimate_witness_bytes`; not counted here (queue item 151). Default off.
- The device read-back allocation of `witness_product_with` (Legacy stack only) was not read.
- Whether the rebuild branch (patch 1374) leaves a different capacity: it calls the same `build_accuracy`, so no.
- The allocator may round a block up internally; that affects resident memory, not `capacity()`, and is outside the budget's accounting (tick 90's peak RSS of 53.42 GiB at four lanes is the measured cross-check).
