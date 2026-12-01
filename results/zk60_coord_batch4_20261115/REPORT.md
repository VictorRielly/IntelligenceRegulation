# Coordinator Batch 4 Final Report (`2026-11-16`)

1. **Stage 2 (`Llama-3-8B` 32-Layer ZKP-Exact Feedforward + R2 Hardening) — PASS:**
   - `results/zk60_llama3_8b_feedforward_20261115/working_model_metrics.json` & `stage2_r2_hardening_audit.json`
   - `0` bit error across all 32 layers + `16,416,768` logits, `0` bit error on `255 x (-128)` adversarial boundary (`16,711,680 < 2^24`), `0` bit error across `66` raw pre-shift `int64` GEMMs over 3 prompts, `0` refusals.
   - `T=128` latencies on Apple M3 Ultra: Native GPU `float16` = `120.96 ms` (`1058.2 tok/s`), Metal 0-ULP integer GEMM kernels = `509.77 ms` (`251.1 tok/s`), CPU exact integer = `5739.61 ms` (`22.3 tok/s`), W16R2 `Llama-3-8B` `stack-serve` steady (`32.5 tok/s`) = `~3938.5 ms` (`~32.6x` vs GPU `float16`).
2. **Stage 3 (`formal/ZK60Formal/RunBlkShieldInst.lean`, Lean Module `#503`, `L62`) — PASS (`0` Errors, `0` Warnings):**
   - Guarded run `e9bb2967656d`: `[zk60-guard 11:27:51] START coord-lean-l62 class=cpu need=18G cap=34G enforce=watchdog-only waited=2386s run=e9bb2967656d | [zk60-guard 11:28:04] END coord-lean-l62 exit=0 child_wall=13s peak_rss=4.03G min_avail=201.43G` (`475` `.olean` modules, `3862/3862` Lake jobs, `0` warnings in `RunBlkShieldInst.lean`, `7/7` declarations on `[propext, Classical.choice, Quot.sound]`, `Statements.lean` `0 B` diff).
   - Reduces `hblk` to `hblkS` (proving the public half across all 26 Shieldstral layers via `rdBlkR13B_shield`, `L62-1`) AND discharges `hoAK`, `hoHK`, `hoIK`, `hoOK` (`shield_hoAK..OK`, with `hep14`).
3. **Cross-Review of Claude's `L63` Deliverables 1 & 2 (`80771974` + `f3cc8a57` + `2970a51b`) — ACCEPTED:**
   - Full report in `results/zk60_coord_batch4_20261115/L63_DELIVERABLE1_AND_2_REVIEW.md` (`8` modules `RunStgShield{Def,Rd,Inst,Top,Rbr,True,TrueRun,TopT}.lean` verified, `hDI_stg`, `hDO_stg`, `hTrI`, `hTrO`, `hHostO` removed -> `hTrIC`, `hTrOC`, `¬ rtKM.Dm` confirmed already present as `h4`, budget `55,852,891 <= 2^26` unchanged).
4. **Stage 1 Synthetic Table Withdrawn & North Star Proposal Updated:**
   - Withdrew `microbench_metal_gpu.mm` `T1–T4` table per `GPU_FRIENDLY_REVIEW.md`; updated `ZK60_ULTIMATE_GOAL_2X_OVERHEAD.md` as North Star Proposal separating `Llama-3-8B` (`32.4–32.6 tok/s`, `~32.5x` vs `float16`) from `Shieldstral-3B` (`28.50–29.22 tok/s`) and integrating `Cycles 4 & 6a–6c` (`43.2 -> 9.4 GB`).
5. **Disk & Hygiene:** `224.73 GiB` free (`>= 55 GiB` floor), `0 B` temp scratch retained.
