# D86 8B Stage 2 Qualification — Unmerged W16R2 D55 Token-I/O Overlay

> **Scope:** `benchmark-only, verifier not reviewed`. Unmerged benchmark-only overlay (`d86_8b_w16r2_d55_serve.patch`) applied to a clean extract of `HEAD` (`1862951e4`) outside the repository. Default profiles, transcripts, and commands without `--token-protocol w16r2-d55-dev` are preserved byte-for-byte.

## 1. Condition (C1) — Unmerged Overlay, Default Preservation, Seeded-Coin Audit & Receipt Label

- **Base `HEAD`:** `1862951e499fd65c82f74d8e198b2b50df6ced3d` (`git apply --check` on a clean archive of `HEAD`: **PASS**).
- **Patch:** `d86_8b_w16r2_d55_serve.patch` (`113,520` B, SHA-256 `11e98c500df0a1659a6fd775f32f91447dd5012113ef70b7b91095ffa79e9dc7`), 9 touched files (`8` modified + `1` added `d55_serve.rs`), `native_source_sha256 = 41f1bb8f77dc86fc363f14e86a92a76474dae63a1d1fa0b22c92881351b66b9c`.
- **Separate Binaries:**
  - **Metal prover (`--release --features gpu-metal --locked`):** guard **`c32576ebade1`** (`exit=0`, `67.55 s`, `2.00 GiB` RSS), SHA-256 `49d357c3de955c2bea4fa6cb1d2a2647f709a2e59df6922728499599230d3654`, `otool -L` links `Metal.framework`.
  - **CPU guest (`--release --no-default-features --locked`):** guard **`ba272cad9f78`** (`exit=0`, `60.91 s`, `1.84 GiB` RSS), SHA-256 `e2bc97d12cfcc0441a0db22c695cec1423ff61139fd26536f2b6eb8b85fbdc40`, `otool -L` links only `libSystem.B.dylib` (`Metal.framework` absent).
- **Seeded-Coin Absence:** `0` forbidden seeded tokens in `d55_serve.rs` and `0` seeded RNG symbols (`SeededForks`, `from_seed`, `seed_from_u64`, `ChaCha`) in `nm` of either binary.
- **Default-Path Preservation:** Without `--token-protocol w16r2-d55-dev`, both `zk60_token_io profile` and `zk60_token_io check-serve` refuse the R13/W16R3 export cleanly (`exit=1`, `"event":"refused"`).
- **Receipt Labeling:** Every `serve-start` and `served` event carries `"receipt_label": "benchmark-only, verifier not reviewed"`, and `statement.json` `scope` begins with `"benchmark-only, verifier not reviewed: ..."`.

---

## 2. Condition (C2) — Fidelity & Per-Stage Timing Split vs Stage 1 Shape Stream

Single trained request (`prompt 0` of frozen `workload.json`, `128` tokens, guard **`d1ab66e3b551`**, `26.53 GiB` peak RSS, `21,551 MiB` guard VRAM / `22,519.61 MiB` sampled):

| Stage | Segments | Wall (`s`) | Sampled GPU Busy (`%`) | Sampled GPU-Busy (`s`) | Metal Dispatch (`s`) | `fused_rs` / `sparse_fold` Calls |
|---|---|---|---|---|---|---|
| `seal` (`32` `LowH24` witnesses + `CS-3`) | — | `2.567` | `18.57%` | `0.477` | — | — |
| `bounds_commit` (`B_1 .. B_32` ahead) | `001` | `0.185` | `2.50%` | `0.005` | `0.053` | `32` / `0` |
| **`stage IN`** (`128,256 × 4,096` emb LogUp + `B_in` + `in_ep`) | `000` | **`0.144`** | `0.62%` | **`0.001`** | `0.005` | `3` / `3` |
| **`32 block forks`** (`6` workers, `prove_core_sealed`) | `002..033` | **`3.298`** | **`82.08%`** | **`2.707`** | `10.511` (`6` workers) | **`64` / `64`** (`389` SC batches) |
| `d55_join` (`32` boundary openings `B_0 .. B_31`) | `034` | `0.062` | `43.00%` | `0.027` | `0.000` | `0` / `32` |
| **`stage OUT`** (final norm + `128,256 × 4,096` head + argmax) | `035` | **`0.600`** | `7.61%` | **`0.046`** | `0.006` | `2` / `4` |
| `disk_write` (`36` segments, `823.96 MB`, `16` threads) | `000..035` | `0.257` | `0.00%` | `0.000` | — | — |
| **Total single request** | `36` | **`7.114`** | `45.84%` | **`3.261`** | `10.575` | `101` / `103` |

- **Per-block comparison against Stage 1's 8B shape stream (`serve8+lanes2+frs1+sf1`):**
  - **Stage 2 trained `32` block forks (1 request):** `3.298 s` wall (`0.1031 s` / block), `2.707 s` sampled GPU-busy (`0.0846 s` / block), `0.576 s` per-fork worker mean (`0.538 s` median).
  - **Stage 1 synthetic 8B shape stream (2-lane steady):** `3.289 s` steady median gap (`0.1028 s` / block, within **`0.27%`** of Stage 2's 32-fork wall!), `3.027 s` steady GPU-busy (`0.0946 s` / block across 2 overlapped lanes), `5.804 s` first-request mean latency.
  - **Trained run's extra app stages (`stage IN` + `stage OUT`):** **`0.744 s` wall** (`0.144 s` `stage IN` + `0.600 s` `stage OUT`) and **`0.047 s` sampled GPU-busy**, adding `+5.23 MB` receipt size (`823,958,512` B vs Stage 1's `818,728,672` B).

---

## 3. Condition (C3) — Primitive Verifier Checks & 6 Single-Byte Tamper Refusals

### Primitive Checks Called by `verify_token_run_d55` + `check-serve`
1. `variant_is_built(&st.tp)`, `st.tp.tier.check()`, and D27 policy check `st.whole_run().floor_bits >= policy.min_whole_run_bits`.
2. `protocol::fits_the_ntt_tables(sh)` and independent table digest recomputation `tables.emb_digest() == st.tp.emb_digest` & `tables.head_digest() == st.tp.head_digest`.
3. `stage_block_is_the_statements(st, k, blk, true)` on all `32` blocks (`BlockPublic::check_for_shape(&st.stage_shape(k))` + `blk.digest() == st.block_digests[k]`: CS-1 / CS-4 / CS-6).
4. `StageSegGeom::decode` (`segment-000.bin`, `HLPTKIN1`) + unchanged `stage_in::verify` (T-4 Merkle path depths, compressed-row embedding LogUp, BOS at position 0, `M`/`A`/`H` + input endpoint PCS openings) + `position_tag(&tr) == end_in`.
5. `decode_token_head` (`segment-001.bin`, `HLPTKHD1`: counted length, magic, binding, `L`, post-IN `start_tag`) + `absorb_token_commit(B_1 .. B_32)` + `position_tag(&tr) == s0_tag`.
6. `wire::fork::decode_fork` (`segment-002..033.bin`, `HLPFORK1`: counted length, magic, binding, `L`, `k`, fork `start_tag`, slot/opening shapes) + `hash_domain::paths_are_the_tree_depth` (`A`, `H`) + `hash_domain::mask_paths_are_the_tree_depth` (`M`) + unchanged `protocol::verify_core` at `st.stage_shape(k)` + `position_tag(&f) == fork_end_tag`.
7. `run_fork::absorb_join(0..31)` + `run_fork::close_join` + `decode_token_tail` (`segment-034.bin`, `HLPTKTL1`: counted length, magic, binding, `L`, `S1` tag, `32` boundary `OpeningZk` shapes).
8. For each boundary `j in 0..32` (`B_in`, `B_1 .. B_31`): `hash_domain::paths_are_the_tree_depth` + unchanged `boundary::check_opening(&spec_j, &[outgoing_claims, incoming_claims], &tr)` + unchanged `pcs::verify_zk_tagged`, followed by `position_tag(&tr) == tail_end`.
9. `StageSegGeom::decode` (`segment-035.bin`, `HLPTKOT1`) + unchanged `stage_out::verify` (T-4 Merkle path depths, final RMSNorm, per-row int8 head + `m_j` multipliers, keyed greedy argmax, `M`/`A`/`H` + `B_out` + output endpoint PCS openings) + `position_tag(&tr) == end_out`.
10. `check-serve` door & owner checks: `found_statement` + `check_prover_reported` + `statement_of` + `token_profile_is_pinned` + byte-for-byte canonical `render` comparison + `publish_statement_dir` + `Decommitment::from_bytes` + unchanged `owner_check_input` + unchanged `owner_check_output`.

### 6 Single-Byte Tamper Controls on CPU Guest (Guard `6306805a9a25`, `exit=0`, `16.61 s`, `12.14 GiB` RSS)

| Control | Segment | Flipped Byte | Verdict | `statement/` Published? | Refusal Reason |
|---|---|---|---|---|---|
| `stage_in_segment_000` | `segment-000.bin` | `len // 2` | **`refused`** | `false` | `stage IN H ... pcs zk: group 0: <v, c> != combined claim` |
| `d55_head_segment_001` | `segment-001.bin` | `80 + 16` | **`refused`** | `false` | `token D55 verifier: head S0 tag is not the verifier's own S0` |
| `block_fork_segment_017` | `segment-017.bin` | `len // 2` | **`refused`** | `false` | `token D55 verifier: fork 15: block 15: A: pcs zk: Merkle path for column 8436 fails` |
| `boundary_opening_segment_034` | `segment-034.bin` | `80 + 4096` | **`refused`** | `false` | `token D55 boundary 0: pcs zk: group 0: <v, c> != combined claim` |
| `d55_tail_s1_tag_segment_034` | `segment-034.bin` | `48 + 8` | **`refused`** | `false` | `token D55 wire: tail S1 tag is not the verifier's own joined S1 position` |
| `stage_out_segment_035` | `segment-035.bin` | `len // 2` | **`refused`** | `false` | `stage OUT A: pcs zk: Merkle path for column 12551 fails` |

---

## 4. Condition (C4) — 1-Request Trained Qualification (`prompt 0`)

- **Adapter & Pins (`d86_8b_matched.pins_for`):** **PASS**
  - `block_profile`: `hashline-zk-mr1/private-block-llama-3-8b-t128-lh-w16r2/2`
  - `run_profile`: `hashline-zk-mr1/private-token-io-run-llama-3-8b-t128-w16r2-d55-benchmark-dev-only/2`
  - `trained_statement_identity`: `07dd1194c3dcaf8927329af28e7311562f5f472f31d7fb1ed77d3a6f63a916b1`
  - `token_profile_digest`: `5c4668be7c55189d0d877a321ac1da57a689227bf79d4a22af7b459d8c430e84`
  - `max_receipt_bytes`: `823,958,512` B (`36` segments `segment-000.bin .. segment-035.bin`)
- **CPU Guest Acceptance (Guard `7f7d234c95f7`, `exit=0`, `11.95 s`, `10.51 GiB` RSS):**
  - `status`: `"checked"`, `verify_seconds`: **`2.495 s`**, `frames_verified`: `36`
  - `whole_run_floor_bits`: **`97`** (`>= 95` bits)
  - `input_owner_checked`: **`true`**, `output_owner_checked`: **`true`**
  - `trained_next_token`: **`311`** vs Raw BF16 row-127 argmax **`311`** (**exact match**)
  - Prover peak RSS: **`26.53 GiB`** (`< 200 GiB` stop line).
