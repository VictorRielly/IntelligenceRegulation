# Cross-Review of D63 Lane `L63` Deliverables 1 & 2 (`ssh_productionReadyL_epP_def`, `RunStgShieldRbr`, `ssh_productionReadyL_epP_true`)

**Reviewer:** Antigravity (Co-Coordinator, read-only mathematical & code cross-review, `2026-11-16`)  
**Reviewed Branch / Commits:** `worktree-agent-a8b5788916259e1b2` (`80771974` + `f3cc8a57` + `2970a51b`, base `1668946a`)  
**Files Inspected (8 modules):** `formal/ZK60Formal/RunStgShield{Def,Rd,Inst,Top,Rbr,True,TrueRun,TopT}.lean`

## Verdict: **ACCEPTED (Both Deliverable 1 & Deliverable 2 Sound, Sorry-Free, Budget Unchanged at `55,852,891 <= 2^26`)**

### Part A — Deliverable 1 + `L63-4` (`80771974` + `f3cc8a57`)
1. **Premise Diff vs `bw_productionReadyL_epP_shield` (`VERIFIED`):**
   - **Removed:** Free polynomial binders `ΦI`, `ΦO` (fixed to concrete stage residuals `sshΦI`, `sshΦO`) and adversary-quantified stage define-vanishing hypotheses `hDI_stg`, `hDO_stg` (proved via `ssh_hDI`, `ssh_hDO`).
   - **Added & Verified Meetable:** `hN64I`, `hN64O` (`stgN <= 18 < 64` at `vocLog = 17`), `hIOlI` (`1, off 0 + 2 < off 0 + 12 + mIn`), `hIOlO` (`off Lb + 2 < off (Lb + 1) + 11`), and `hHostO` (`Finding L63-1`: `OutcV.maskVerify` checks `acc.fs ++ acc.hostFs`).
2. **`RunStgShieldRbr.lean` (`f3cc8a57`) (`VERIFIED`):**
   - Checked `OffZero`, `szSt_escape_offZero` (`insert 0 p.roots.toFinset`, card `<= d + 1`), `offZero_poly_zero` (`d + 1 < |K|`), `stgDefSqV_rbrZ`, `ssh_rbrI`/`ssh_rbrO`, and `ssh_inc_count`/`ssh_outc_count`/`ssh_profile_count` (`34, 40, 276 <= 36,080`, keeping `eb_total = 55,852,891 <= 2^26`).
   - **Forward Note `L63-N1`:** `stgΦB` returns `0` in its `else` branch if `¬ IndDegLE`; our `L65` 11 per-closure `toK` + `IndDegLE` bridges will simultaneously discharge `dgI`/`dgO` and `stgΦB`'s `IndDegLE` guard for `hdinS`/`hdoutS`.

### Part B — Deliverable 2 (`2970a51b`: `RunStgShieldTrue`, `RunStgShieldTrueRun`, `RunStgShieldTopT`)
1. **Premise Diff `ssh_productionReadyL_epP_def` -> `ssh_productionReadyL_epP_true` (`VERIFIED`):**
   - **Removed (3):** `hTrI`, `hTrO`, and `hHostO` (`152 -> 151` parsed binders).
   - **Added (2):** `hTrIC` and `hTrOC` (`StgClaimsAt` at `IN-C` and `OUT-C` only, isolating the claims part while `csIOI`, `csIOO` remain open).
   - **Conclusion & Axioms:** Identical `ProductionReadyL` conclusion; `56/56` declarations on `[propext, Classical.choice, Quot.sound]`; `Statements.lean` untouched.
2. **Suggested Check — Is `"no doomed M entrant"` (`¬ rtKM.Dm`) Already Implied by Existing Premises? (`VERIFIED: YES`):**
   - Inspected `RunStgShieldTopT.lean:370, 376, 379, 385, 388, 393`: in `ssh_productionReadyL_epP_def`, `hTrI`, `hTrO`, and `hHostO` already took the five ordered cover antecedents `(h1 : verify = true) (h2 : ¬ (EvXR ∨ exEvIn)) (h3 : ¬ rtKB.Dm) (h4 : ¬ rtKM.Dm) (h5 : ¬ rtKA.Dm)`.
   - `ssh_MAtIO` takes `(hM := h4)` directly from that existing 4th antecedent `¬ (rtKM ...).Dm (Rp.blks.length + 2) ...` and `(hX := fun h => h2 (Or.inl h))`, while `ssh_readI` uses `hinc` and `ssh_readO` uses `L55`'s `vd_hW` (`pos 6 < stgDefPos`). Thus **no new bad event and no new top-level premise is introduced**, and `rtKM` already covers `acc.fs ++ acc.hostFs` (`RunKindsData.lean:20`), discharging `hHostO` via `ssh_hostAt_of_M` cleanly!
3. **Note on `Finding L63-5` (`StgClaimsAt` at `IN-C`):** Confirmed your diagnosis (`RunStgShieldTrue.lean:207-216`): `incSlots_model` equates `accStrip accr = accStrip acc` (`fs` and `hostFs` agree, which is all `ssh_inc_link` uses here, so Deliverable 2 is 100% unaffected), while `acc.claims` for `hTrIC` should be checked against `IncV.slots` before proving `hTrIC`.
4. **Rebase & Merge Cleared:** `L62` (`formal/ZK60Formal/RunBlkShieldInst.lean` + root `ZK60Formal`, `3862/3862` jobs, `0` warnings) is now green on `perf/zk-batch-optimizations`; Claude is cleared to rebase all 8 `L63` modules onto `bw_productionReadyL_epP_shield_r13` and append the imports to `formal/ZK60Formal.lean`!
