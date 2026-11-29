# W16B6B Lever 1 (Metal forward_rows) Per-Phase Profile

- **Profile:** `w16b6b-dev-only` (unregistered public-content development profile)
- **Total `prove_seconds`:** `413.010 s` (`total_seconds = 447.820 s`, `blocks = 26`)
- **Proof size:** `45,843,992 B` (`tar = not measured`)

## Top-Level Disjoint Breakdown

| Phase | Total (s) | % of `prove_seconds` |
|---|---:|---:|
| input/output endpoints (`IN-C` + `OUT-C`) | 0.123 | 0.0% |
| sequential boundary work | 0.429 | 0.1% |
| block cores (26 blocks) | 410.725 | 99.4% |
| unaccounted / dispatcher / flush | 1.733 | 0.4% |
| **total proof** | **413.010** | **100.0%** |

## Block-Core Breakdown (26 Blocks Total & Mean/Block)

| Block-Core Phase | Total (s) | Mean/blk (s) | % of `prove_seconds` |
|---|---:|---:|---:|
| source-A commit (`Oracle::commit(A)` + prep) | 12.309 | 0.473 | 3.0% |
| source-H commit (`Oracle::commit(H)`) | 14.152 | 0.544 | 3.4% |
| slot arguments (23 slots + LogUp) | 3.754 | 0.144 | 0.9% |
| mask opening (`M` commit + open) | 0.096 | 0.004 | 0.0% |
| B6b attached tower (`prove` + wire) | 376.086 | 14.465 | 91.1% |
| other block work (witness/planes/glue) | 4.328 | 0.166 | 1.0% |

## B6b Tree Commitments Breakdown (`B6B-TREE`, All 26 Blocks)

| Role | Rows | Log N | Total (s) | Alloc (s) | Coset (s) | Coeff Prep (s) | NTT Forward (s) | Hash Cols (s) | Salt Leaves (s) | Merkle (s) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `A` | 36 | 21 | 11.795 | 0.095 | 0.184 | 2.145 | 0.734 | 2.503 | 5.636 | 0.498 |
| `H` | 42 | 21 | 13.207 | 0.797 | 0.183 | 2.478 | 0.612 | 2.981 | 5.647 | 0.509 |
| `W2` | 68 | 20 | 8.368 | 0.657 | 0.093 | 1.484 | 0.764 | 2.264 | 2.842 | 0.264 |
| `W3` | 68 | 15 | 1.847 | 0.002 | 0.003 | 0.048 | 1.604 | 0.078 | 0.089 | 0.023 |
| `W4` | 2 | 16 | 0.341 | 0.000 | 0.006 | 0.003 | 0.101 | 0.022 | 0.176 | 0.034 |
| `BaseMask` | 2 | 16 | 0.348 | 0.000 | 0.006 | 0.003 | 0.107 | 0.021 | 0.178 | 0.033 |

## B6b Tower Sub-Phases (`B6B-TOWER` & `B6B-PHASE`, All 26 Blocks)

| Sub-Phase | Total (s) | Mean/blk (ms) |
|---|---:|---:|
| `tower.base_s` | 0.354 | 13.6 |
| `tower.first_s` | 332.491 | 12788.1 |
| `tower.second_s` | 3.482 | 133.9 |
| `tower.third_s` | 0.397 | 15.2 |
| `tower.w2_batch_s` | 36.955 | 1421.3 |
| `tower.w3_batch_s` | 2.213 | 85.1 |
| `tower.w4_batch_s` | 0.073 | 2.8 |
| `first.first_fold_s` | 324.077 | 12464.5 |
| `first.first_reads_s` | 0.019 | 0.7 |
| `first.switch_pack_s` | 0.023 | 0.9 |
| `first.w2_commit_s` | 8.371 | 322.0 |

## Metal Dispatch Counters

- `fused_rs` = `4`
- `metal_commit_bytes` = `978812928`
- `metal_commit_s` = `0.198`
- `metal_commits` = `32`
- `pool_hits` = `3203`
- `pool_misses` = `80`
- `sc_batch_rounds` = `3772`
- `sc_batches` = `313`
- `sc_compile_s` = `0.042`
- `sc_fast_batches` = `313`
- `sc_round_s` = `1.956`
- `sparse_fold` = `32`
- `wide.calls` = `78`
- `wide.chunks` = `234`
- `wide.env` = `metal`
- `wide.rows` = `3796`
- `wide.secs` = `2.1093`
- `wide.words` = `6106906624`

## Top Raw `PB-TIMING` Phases (Top 25 by Total Seconds)

| Phase | Half | Bucket | Total (s) | Mean (ms) | Count |
|---|---|---|---:|---:|---:|
| `open A+H compact (B6b tower prove)` | openings | b6b_attached_tower | 375.975 | 14460.6 | 26 |
| `H: commit (pcs::commit_zk_owned: encode+Merkle, ONE call)` | commit | source_h_commit | 14.152 | 544.3 | 26 |
| `A: commit (pcs::commit_zk_owned: encode+Merkle, ONE call)` | commit | source_a_commit | 12.309 | 473.4 | 26 |
| `run: block load + statement check` | run (witness, boundary) | other_block_work | 1.848 | 71.1 | 26 |
| `run: witness (CliSource)` | run (witness, boundary) | other_block_work | 1.517 | 58.3 | 26 |
| `slot 18 14 F zero-check (hosts 13G, 13U)` | feed-forward | slot_arguments | 1.033 | 39.7 | 26 |
| `slot 14 03 D zero-check (hosts 12, 13D)` | residual | slot_arguments | 0.723 | 27.8 | 26 |
| `H: release the four witness buffers (S2 drops)` | commit | other_block_work | 0.362 | 13.9 | 26 |
| `slot 17 06 softmax zero-check (hosts 07, 10)` | attention | slot_arguments | 0.347 | 13.3 | 26 |
| `slot 15 04 Q zero-check (hosts 09Q, 11)` | attention | slot_arguments | 0.321 | 12.3 | 26 |
| `run: boundary B_k commitment` | run (witness, boundary) | sequential_boundary_work | 0.269 | 10.3 | 26 |
| `H: LogUp helper inverses (six lookup domains)` | commit | other_block_work | 0.246 | 9.5 | 26 |
| `slot 19 TAB table helper zero-check` | lookup-table | slot_arguments | 0.192 | 7.4 | 26 |
| `run: boundary B_(k-1) opening` | openings | sequential_boundary_work | 0.160 | 6.2 | 26 |
| `A: lookup values + the byte histogram` | commit | other_block_work | 0.144 | 5.5 | 26 |
| `slot 16 05 KV zero-check (hosts 09K, 09V)` | attention | slot_arguments | 0.126 | 4.8 | 26 |
| `slot 00 01 SS row sums norm_a (private)` | norm | slot_arguments | 0.121 | 4.7 | 26 |
| `open A+H compact (TowerWire encode)` | openings | b6b_attached_tower | 0.111 | 4.3 | 26 |
| `slot 04 07 masked row sums + selector (private)` | attention | slot_arguments | 0.107 | 4.1 | 26 |
| `A: allocate + witness planes -> committed rows` | commit | other_block_work | 0.102 | 3.9 | 26 |
| `slot 01 01m SS row sums norm_m (private)` | norm | slot_arguments | 0.091 | 3.5 | 26 |
| `slot 13 13D down matmul (private)` | feed-forward | slot_arguments | 0.085 | 3.3 | 26 |
| `slot 05 09Q matmul (private)` | attention | slot_arguments | 0.078 | 3.0 | 26 |
| `slot 03 08 limb zero-check` | norm | slot_arguments | 0.068 | 2.6 | 26 |
| `slot 21 IO-in endpoint equality` | endpoints | slot_arguments | 0.063 | 2.4 | 26 |
