# W16B6B Lever 2 (W2 Rate 1/8 + Metal forward_rows) Per-Phase Profile

- **Profile:** `w16b6b-dev-only` (unregistered public-content development profile)
- **Total `prove_seconds`:** `405.902 s` (`total_seconds = 441.160 s`, `blocks = 26`)
- **Proof size:** `46,151,248 B` (`tar = not measured`)

## Top-Level Disjoint Breakdown

| Phase | Total (s) | % of `prove_seconds` |
|---|---:|---:|
| input/output endpoints (`IN-C` + `OUT-C`) | 0.111 | 0.0% |
| sequential boundary work | 0.427 | 0.1% |
| block cores (26 blocks) | 403.631 | 99.4% |
| unaccounted / dispatcher / flush | 1.733 | 0.4% |
| **total proof** | **405.902** | **100.0%** |

## Block-Core Breakdown (26 Blocks Total & Mean/Block)

| Block-Core Phase | Total (s) | Mean/blk (s) | % of `prove_seconds` |
|---|---:|---:|---:|
| source-A commit (`Oracle::commit(A)` + prep) | 12.668 | 0.487 | 3.1% |
| source-H commit (`Oracle::commit(H)`) | 14.415 | 0.554 | 3.6% |
| slot arguments (23 slots + LogUp) | 4.514 | 0.174 | 1.1% |
| mask opening (`M` commit + open) | 0.100 | 0.004 | 0.0% |
| B6b attached tower (`prove` + wire) | 367.665 | 14.141 | 90.6% |
| other block work (witness/planes/glue) | 4.269 | 0.164 | 1.1% |

## B6b Tree Commitments Breakdown (`B6B-TREE`, All 26 Blocks)

| Role | Rows | Log N | Total (s) | Alloc (s) | Coset (s) | Coeff Prep (s) | NTT Forward (s) | Hash Cols (s) | Salt Leaves (s) | Merkle (s) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `A` | 36 | 21 | 12.159 | 0.096 | 0.184 | 2.164 | 0.701 | 2.818 | 5.689 | 0.506 |
| `H` | 42 | 21 | 13.448 | 0.809 | 0.188 | 2.539 | 0.649 | 3.019 | 5.731 | 0.513 |
| `W2` | 68 | 18 | 2.443 | 0.167 | 0.023 | 0.402 | 0.421 | 0.637 | 0.708 | 0.086 |
| `W3` | 68 | 15 | 1.773 | 0.002 | 0.003 | 0.047 | 1.533 | 0.077 | 0.088 | 0.023 |
| `W4` | 2 | 16 | 0.336 | 0.000 | 0.006 | 0.003 | 0.097 | 0.021 | 0.176 | 0.034 |
| `BaseMask` | 2 | 16 | 0.341 | 0.000 | 0.006 | 0.003 | 0.102 | 0.021 | 0.176 | 0.033 |

## B6b Tower Sub-Phases (`B6B-TOWER` & `B6B-PHASE`, All 26 Blocks)

| Sub-Phase | Total (s) | Mean/blk (ms) |
|---|---:|---:|
| `tower.base_s` | 0.346 | 13.3 |
| `tower.first_s` | 326.091 | 12542.0 |
| `tower.second_s` | 3.370 | 129.6 |
| `tower.third_s` | 0.393 | 15.1 |
| `tower.w2_batch_s` | 36.516 | 1404.5 |
| `tower.w3_batch_s` | 0.757 | 29.1 |
| `tower.w4_batch_s` | 0.071 | 2.7 |
| `first.first_fold_s` | 323.601 | 12446.2 |
| `first.first_reads_s` | 0.019 | 0.7 |
| `first.switch_pack_s` | 0.024 | 0.9 |
| `first.w2_commit_s` | 2.446 | 94.1 |

## Metal Dispatch Counters

- `fused_rs` = `4`
- `metal_commit_bytes` = `978812928`
- `metal_commit_s` = `0.199`
- `metal_commits` = `32`
- `pool_hits` = `3196`
- `pool_misses` = `80`
- `sc_batch_rounds` = `3762`
- `sc_batches` = `312`
- `sc_compile_s` = `0.764`
- `sc_fast_batches` = `312`
- `sc_round_s` = `1.985`
- `sparse_fold` = `32`
- `wide.calls` = `78`
- `wide.chunks` = `182`
- `wide.env` = `metal`
- `wide.rows` = `3796`
- `wide.secs` = `1.7705`
- `wide.words` = `4716494848`

## Top Raw `PB-TIMING` Phases (Top 25 by Total Seconds)

| Phase | Half | Bucket | Total (s) | Mean (ms) | Count |
|---|---|---|---:|---:|---:|
| `open A+H compact (B6b tower prove)` | openings | b6b_attached_tower | 367.554 | 14136.7 | 26 |
| `H: commit (pcs::commit_zk_owned: encode+Merkle, ONE call)` | commit | source_h_commit | 14.415 | 554.4 | 26 |
| `A: commit (pcs::commit_zk_owned: encode+Merkle, ONE call)` | commit | source_a_commit | 12.668 | 487.2 | 26 |
| `run: block load + statement check` | run (witness, boundary) | other_block_work | 1.863 | 71.7 | 26 |
| `run: witness (CliSource)` | run (witness, boundary) | other_block_work | 1.483 | 57.0 | 26 |
| `slot 18 14 F zero-check (hosts 13G, 13U)` | feed-forward | slot_arguments | 1.126 | 43.3 | 26 |
| `slot 14 03 D zero-check (hosts 12, 13D)` | residual | slot_arguments | 0.918 | 35.3 | 26 |
| `slot 17 06 softmax zero-check (hosts 07, 10)` | attention | slot_arguments | 0.440 | 16.9 | 26 |
| `slot 15 04 Q zero-check (hosts 09Q, 11)` | attention | slot_arguments | 0.384 | 14.8 | 26 |
| `slot 19 TAB table helper zero-check` | lookup-table | slot_arguments | 0.327 | 12.6 | 26 |
| `H: release the four witness buffers (S2 drops)` | commit | other_block_work | 0.317 | 12.2 | 26 |
| `run: boundary B_k commitment` | run (witness, boundary) | sequential_boundary_work | 0.272 | 10.5 | 26 |
| `H: LogUp helper inverses (six lookup domains)` | commit | other_block_work | 0.246 | 9.5 | 26 |
| `slot 16 05 KV zero-check (hosts 09K, 09V)` | attention | slot_arguments | 0.189 | 7.3 | 26 |
| `run: boundary B_(k-1) opening` | openings | sequential_boundary_work | 0.155 | 6.0 | 26 |
| `slot 00 01 SS row sums norm_a (private)` | norm | slot_arguments | 0.147 | 5.7 | 26 |
| `A: lookup values + the byte histogram` | commit | other_block_work | 0.144 | 5.5 | 26 |
| `slot 04 07 masked row sums + selector (private)` | attention | slot_arguments | 0.129 | 5.0 | 26 |
| `slot 01 01m SS row sums norm_m (private)` | norm | slot_arguments | 0.115 | 4.4 | 26 |
| `open A+H compact (TowerWire encode)` | openings | b6b_attached_tower | 0.111 | 4.3 | 26 |
| `A: allocate + witness planes -> committed rows` | commit | other_block_work | 0.103 | 4.0 | 26 |
| `slot 03 08 limb zero-check` | norm | slot_arguments | 0.099 | 3.8 | 26 |
| `slot 21 IO-in endpoint equality` | endpoints | slot_arguments | 0.087 | 3.3 | 26 |
| `slot 13 13D down matmul (private)` | feed-forward | slot_arguments | 0.086 | 3.3 | 26 |
| `slot 22 IO-out endpoint equality` | endpoints | slot_arguments | 0.081 | 3.1 | 26 |
