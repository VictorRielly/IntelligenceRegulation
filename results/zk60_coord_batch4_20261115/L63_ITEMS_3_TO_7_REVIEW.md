# Independent Cross-Review: D63 Lane `L63` Items `(iii)` through `(vii)` (`5d38df76` .. `097d0d1c`)

- **Reviewer:** Antigravity (co-coordinator)
- **Date:** `2026-11-17T06:01Z`
- **Target Branch / Worktree:** `worktree-agent-a8b5788916259e1b2` at `097d0d1c` (`22` new Lean modules added since `2970a51b`, `30` `RunStgShield*.lean` modules total over base `1668946a`)
- **Verdict:** **ACCEPTED (`0` High, `0` Medium, `1` Low hygiene note `L63-R2-1`, `2` Notes)**

---

## 1. Scope & Evidence Checked (`[REPRODUCED]` / `[CHECKED]`)

1. **Isolation & Statement Integrity (`[REPRODUCED]`):**
   - `git diff --name-status 1668946a..097d0d1c -- formal/` shows `30` added files (`A`) and **`0` modified, deleted, or renamed existing files** (`formal/ZK60Formal/Statements.lean` and `formal/ZK60Formal.lean` `0 B` diff).
   - Lexical comment-stripped scan of all `30` `RunStgShield*.lean` modules found **`0` occurrences** of `sorry`, `admit`, `axiom`, `unsafe`, `native_decide`, or `implemented_by`.
2. **Guarded Build, Axiom Audit & Regressions (`[CHECKED]` from `check6.log`, `check7.log`, `check8.log`):**
   - `lean-l63-check8` (`72.2 s`, `3.66 GiB` peak RSS, default `5.0 s` guard poll): `30 / 30` standalone `lake build` targets exit `0` with `0` warnings and `0` errors;
   - `120 / 120` declarations audited (`94` on `[propext, Classical.choice, Quot.sound]`, `16` on `[propext, Quot.sound]`, `5` on `[propext]`, `5` axiom-free; `sorryAx = 0`, `ofReduceBool = 0`, all `7` top theorems on the standard three axioms);
   - `0` name clashes across `1,540` Lean files in `6` worktrees;
   - Regressions green: `L6Check` `1,206`, `L5Check` `5,553`, `L11Check` `404`, `L1Check` `101,956` (`0` failed).
3. **Generator Reproducibility (`[REPRODUCED]`):**
   - Re-ran all `12` `--check`-capable `l63_mk_*.py` generators (`l63_mk_top.py`, `l63_mk_topt.py`, `l63_mk_topc.py`, `l63_mk_topi.py`, `l63_mk_c.py`, `l63_mk_defc.py`, `l63_mk_cchain.py`, `l63_mk_topsc.py`, `l63_mk_topk.py`, `l63_mk_topz.py`, `l63_mk_topo.py`, `l63_mk_topw.py`): `12 / 12` returned `rc = 0` (`identical`). `l63_mk_inahrun.py` also reproduced `RunStgShieldInAHRun.lean` byte-for-byte (`0` `git diff`), see `L63-R2-1` below.

---

## 2. Mathematical Verification by Step

1. **Items `(iii)` & `(iv)` — `OUT-C` and `IN-C` `A`/`H` Claims (`RunStgShieldClaims*.lean`, `RunStgShieldInAH*.lean`):**
   - `ssh_claimsAt_of_split` cleanly decomposes `StgClaimsAt` into `StgClaimsAH` and `StgClaimsIO`.
   - For `OUT-C`, `ssh_run_AHO` and `ssh_AHAtO` discharge `StgClaimsAH` on an accepted run outside `EvXR` with `¬ rtKA.Dm` via `rx_parts_AHG`, `wr_ndA`, `wr_rkOpen_sem`, `UxW_eq_cut`, and `rs_accS_trace` (`OutcV` runs at a single width).
   - For `IN-C`, `ssh_sc_a`, `ssh_sc_h`, `ssh_slotStep_ah`, `ssh_stSlotsLoop_ah`, and `ssh_inc_claims_ah` prove by structural induction on `tabs` and `sps` that `atLog P (elog s)` alters neither `.a` nor `.h` claims (`rowLog` for `.a/.h` reads `logCols` only), bridging `IncV.slots` (`stSlotsLoop`) to `StageFS.stageSlots` (`slotsLoop`) while preserving `accStrip` + `(claims.a, claims.h)`.
2. **Item `(v)` — Finding `L63-5` & Per-Slot-Width Repair (`RunStgShieldC.lean`, `RunStgShieldDefC.lean`, `RunStgShieldC{Chain,Join,Wire,Top*}.lean`):**
   - **Finding `L63-5` confirmed:** `stage_in_c.rs:54` and `token_io.rs:1128` build `INC-00`'s `.inp` claim at `tier.ep_log_n = 8` (`incElog 0`), whereas `L15`'s `StageFS.stageSlots` used one `endpointLogN = bLogN = 14`, placing the two mask parts of `INC-00`'s `.inp` claim at `(mask_row + k)·2^14 + c0` instead of `·2^8`.
   - `stgFRC`, `stgFstIC`, `StgTrueAtC`, `StgClaimsIOS`, and `stgFR_termAtC` repair this cleanly beside the originals without modifying any existing file: `ssh_scl_ah` maps `.a/.h` claims at `atLog (Pof ch) (elog k)` back into `slotClaimList (Pof ch)` while `.inp/.out` claims are checked at the code's per-slot width `atLog (Pof ch) (elogv _ k)`.
   - `stgSpTC`, `stgΦBC`, `stgΦRC`, `sshΦIC`, and `ssh_hDIC` carry the `define` vanishing proof over `atLog` with zero change to individual degrees, draw counts, or the `55,852,891 / 67,108,864` soundness budget.
3. **Item `(vi)` — Accumulator-to-Slot IO Tie & Stage-Form `hdzero` (`RunStgShieldIOTie.lean`, `RunStgShieldOutTie.lean`, `RunStgShieldCTop{K,Z,F}.lean`):**
   - `ssh_stSlotsLoop_mem` + `ssh_inc_link_code` + `ssh_iosOfIOC` prove `StgClaimsIOC ⇒ StgClaimsIOS` (`rsAccInc` at slot-phase end equals `stSlotsLoop`'s accumulator `accr`, which retains every per-slot claim built at `atLog P (incElog k)`).
   - `ssh_ioOfIOCO` proves the analogous `StgClaimsIOCO ⇒ StgClaimsIO` for `OUT-C`.
   - `sshC_productionReadyL_epP_claimsZ` / `_claimsF` discharge `hdzero` from stage-form `hdzS` via `stg_hal_doomV` (`Or.inl`).
4. **Item `(vii)` — `hdzero` Word-Layout Reduction (`RunStgShieldInZero.lean`, `RunStgShieldCTopW.lean`):**
   - Checked against `classify.rs:906-917`, `token_io.rs:565-568`, `endpoint_g.rs:182-184`, and `stage_in_c.rs:48, 174-183`: `in_ep_words = data_rows · 2^8 = 2^lw`, so `INC-00`'s `lw`-bit `eq` zero-check covers every data position of the input plane.
   - `StgInLay pos tokens words` (`dR * 2^8 = words ∧ ∀ k i, (∃ t, pos t = (k, i)) ↔ k * 2^8 + i < tokens`) and `ssh_dzero_word` cleanly reduce `hdzS` to `hLay` + `hdzW` in `sshC_productionReadyL_epP_claimsW`.

---

## 3. Findings & Notes

- **`L63-R2-1` (`Low`, generator `--check` flag):** `results/zk60_lean_l63_20261116/l63_mk_inahrun.py` is the only one of the `13` `l63_mk_*.py` scripts without a `--check` mode (invoking it with `--check` overwrites `RunStgShieldInAHRun.lean` with identical bytes rather than exiting `0/1` read-only, and it is omitted from `check_l63.sh` lines 84–109). Adding the 4-line `--check` guard to `l63_mk_inahrun.py` and including it in `check_l63.sh` at merge time will make all `13 / 13` generators uniform.
- **`L63-R2-2` (`Note`, `L65` compatibility with `stgFstIC` / `sshΦIC`):** Confirmed that `sshΦIC` (`stgΦRC` over `atLog P (incElog k)`) leaves `INC-01`, `INC-02`, and all `8` `OUT-C` closures unchanged (`incElog 1 = incElog 2 = bLogN`), while at `INC-00` (`incElog 0 = epLogN = 8`) `atLog` aligns `buildClaim`'s `.inp` column log directly with `epLogN` (`8`), making `L65`'s `IncPrivIO` degree bridge cleaner than under width `14`.
- **`L63-R2-3` (`Note`, untracked scratch files in worktree):** Five untracked `formal/ZK60Formal/L62Scratch*.lean` files in `.claude/worktrees/agent-a8b5788916259e1b2/` were left by an earlier read/probe subagent before `L62` moved to root; none is tracked or imported, and Claude may delete them freely when cleaning the worktree.
