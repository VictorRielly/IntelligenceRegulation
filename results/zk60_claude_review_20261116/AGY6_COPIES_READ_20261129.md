# Reading B, 2026-11-29: the copied files of agy/lean-w16r2-shield-run (ff2073acb) against their originals

Read-only; nothing built. Method: a python3 difflib comparison of declaration statements (text up to the top-level `:=`,
whole body for definitions and structures) after mapping the branch's profile names onto the originals' names, then
reading every differing statement in both files. Section `variable` binders were compared separately.

## Verdicts
1. Statements that differ beyond renaming: **stands with a limit**. Every matched statement differs only by profile
   parameters, except one added hypothesis (`hLb : Lb ≤ 26`, four theorems and one lemma). No conjunct is dropped.
2. Weaker statements and the top theorem: **stands**. The added hypothesis is discharged at the 26-layer instance; the top
   theorem's meaning does not change.
3. Top theorems side by side: **stands**. Same hypotheses and the same conclusion after renaming; nothing the earlier
   profile proved is assumed. Limit: the profile's own definitions inside the conclusion were not traced (scope A).
4. Duplicated lemmas: **stands**. Each pair is confirmed and identical; there are three more small duplicates.
5. Docstrings: **stands with a limit**. 15 of 16 sampled docstrings match; one overstates ("ONLY").

## Findings, most serious first
F1 (item 1, the originals are partly other files). The branch's RunBlkU1Alive.lean follows the main tree's
RunBlkPinsHd.lean section BlkAliveRunD (1856-2819: `shield_hR0_blkD` ... `shield_hblkD`, `shieldTLD`, `shieldMlkLD`) more
closely than RunBlkAliveR13.lean. Against those D variants the residual differences are small (e.g. `shdU1_hR1_blk` 957 vs
`shield_hR1_blkD` 2113: 3 token edits). Of the branch's RunW16Kinds.lean, 20 of 44 declarations twin RunTrKinds.lean;
the other 24 twin RunOpenGeo.lean 93 (`OGeo.Ok`), RunKindsData.lean 61/83/128/275/317, RunEpBOpen.lean 83/389,
RunChainAssemble.lean 218, RunEpBInc.lean 293 and RunCloseBPcs.lean 63/86/105. The 40-50% line overlap is explained by
this: nearly every matched statement is a renamed copy, and the rest of each file is new instance-level material.

F2 (items 1-2, the one weaker statement). `hLb : Lb ≤ 26` is a new explicit hypothesis in the branch's
`blk_unmask_at_run_u1` (Alive 199), `shdU1_hR0_blk` (763), `shdU1_hH1_blk` (1141) and `shdU1_hLU_blk` (1349); it is
threaded through `shdU1_hsl_blk` (590). In the original it was derived inside the proof from the bundle
(`hPkD.toShieldRunAt.lb_le`, PinsHd 2556; AliveR13 1382, 2468). `ShieldU1RunAtD` has no such field (no `lb_le` in the branch's
RunBlkU1Spec.lean). Each instance lemma calls these theorems with `Lb := 26` (Alive 2013, 2380, 2499), so the bound holds
trivially. No later theorem depends on a dropped part, and the top theorem is unchanged. Classification: a parameter of the
profile (block count), moved from the bundle to an explicit premise.

F3 (item 1, profile parameters, all statements of the three pairs). RunW16Kinds: `RtOpen.ValidW` 126/131 has
`h ≤ 15` and column round `2^-113`, against RunTrKinds 370/375 with `h ≤ 16` and `2^-126` (also `OGeo.OkW` 49/53, `RkGeo.OkW`
384); `RtOpen.opA_epsW` 171 gives `2^-111` against `2^-110` (stronger, from `h ≤ 15`); `rtK_formsW` 318 uses 111/113 against
110/126. `nine_lin_w16u1` 534-539: `KB.PowForm 1 113` with constant `2^13`, against `nine_lin_r13` 218-221 with `1 105` and
`2^21`. `eb_bud_w16u1` 555-558 fixes the extra event at `2^16 + 2^18` and drops `eb_bud_r13`'s parameter `cy` with `hcy`
(RunEpBInc 293-297); its kind list equals `nine_lin_w16u1`'s list, and its docstring total of 55,828,314 matches
55,525,211 − 2^15 + (2^13 − 1) + 327,680. `rcPcsAt_w16` 577 uses `pcsAt tag logN 1 280` (rate 1/2) against
`rcPcsAt_bnd_r13` with `2 256`. RunBlkU1RkD: all 20 matched statements (`shdU1_RkBaseX` ... `shdU1_RkD_valid`) equal their
RunBlkPinsHd twins after mapping `ShieldU1RunAtD`/`ShieldRunAtD`, `rkW16`/`rkR13`, `RkPcsAt U tag ogW16`/`RkPcsR13 U tag`
and `rxDblkW16`/`rxDblk`; `rxDblkW16` (36) has the body of `rxDblk` (RunExtractParts 64) with `rkW16`.
RunBlkU1Alive versus the D variants: block rows `2504`/`2606` against `4577`/`4390` (`hbpRows`, 775); the event
geometry `280 280 256 15 15 12` against `256 256 256 16 16 12` (817); the profile's helpers `blkR0_u1` ... `blkLU_u1`,
`mlkU1B`, `TU1` take fewer arguments than the R13 ones (no `.1.hsl` argument for `blkH1`, no `.exp ... .act`, no
geometry numerals). These signature changes are in the definitions file, outside this scope.

F4 (item 3). After mapping `shdU1_*`→`shdP_*`, `ShieldU1Run`→`ShieldRun` and `shdU1_bndOpen`→`cbBndOpen`, the
statement of `sshU1_productionReadyL_epP_openShell` (OpenShell 631-701) is token-for-token the statement of
`sshC_productionReadyL_epP_openShell` (main RunShieldOpenShell 693-763). The same holds for `_okPre` (708 vs 785) and
`shieldU1_classifyOpenP` (69 vs RunShapeShieldOpen 42). Hypotheses kept: `hV131072`, `hweights`, `hinPub`, `houtPub`, `hpol`,
`hsegIn`, `hsegBlk`, `hsegOut`, `hk`, `hδ`, `hcover`, `hzk` at `refErr RunK.kinds`. None is new and none is gone.
The `_zg` form (461-533) generalises `hzk` to any `εzk` and adds `hzkB : εzk ≤ εzkTarget` on `q, R' ≤ 2^64` (521). The
specialisation discharges it with the main tree's proved `shdP_hzk` (OpenShell 704; RunShieldBlkInst 89). Conclusion:
the same `ProductionReadyL (classifyModelP Rp) (classifyArithP Rp) (classifyProtocolUExecP Rp Lq 26 ...) (classifyLeakP
Rp) εcTarget εsTarget εsTarget εzkTarget`. Only the profile's verifier pieces inside it differ. `shdU1_runV`
(Spec 1091) has the body of `shdP_runV` (RunShieldInstP 624). `shdU1_outcV` (Spec 955) uses blowup `1` and boundary queries
`280` against `2` and `256`. `shdU1_sgeom` (577) is written out by hand instead of calling `R13.segGeom`. `shdU1_Pk0` (619)
has layer constants `7 ... 20` against `8 ... 19`. Whether these match the code is scope A. The blkEF links
(OpenShell 274/381 vs RunStgShieldClTopEF 185/215) differ only by local notations.

F5 (item 4). Confirmed identical statements: the six private lemmas at Alive 1762-1808 (`(DI).r1/h0/h1` at 0 and 27
are `[]`) are the components of the conjunctions `shdU1_RkDU_nil0`/`nil27` (Run 425/437). `DI` (Alive 1724) and `RkDU`
(Run 311) are the same term `shdU1_RkD_inst U hbij Lq hL20 ... bndCheck`, and both use `shdU1_hb0`/`shdU1_hbL`.
`shdU1A_inst_vd_hW_of_E` (Alive 1739-1747) states what `shdU1_hW_of_E` (Run 108-128) states, with section variables
instead of `let`s. `bin_radius_w16` (Kinds 44) and the private copy in InAlg 39 are the same text
(`2 * 8052 < 2 ^ 15 - (2 ^ 14 + 280 - 1)`). Further duplicates: `0 < 26` three times (RkD 1760, Alive 1696, Run 54);
`2^20 ≤ Lq → 64 ≤ Lq` twice (RkD 1761, Alive 1694).

F6 (item 5). Sampled docstrings that match their statements: Kinds `ogW16_radius` 38, `bin_radius_w16` 43,
`RtOpen.opA_epsW` 169, `RtKData.ValidW` 214, `nine_lin_w16u1` 531, `eb_bud_w16u1` 554, `rcPcsAt_w16` 571; RkD
`shdU1_RkD_r0_zero` 1618, `shdU1_RkD_sls_out` 1719, `shdU1_RkD_opX_succ_geo5` 866, `shdU1_RkD_valid` 1516; Alive
`shdU1_hR0_blk` 757, `shdU1_hblk` 1573, `shdU1_inst_hdblk_E` 2460, `shdU1_inst_hdblk` 2543. The one that does not match:
`shdU1_inst_KslW_al` (1949-1950) says it "takes ONLY stage 0 and stage 27 slot aliveness", but the statement (1952-1965)
also takes `hD`, `hE`, `hBad`, `hA` and `hM`. On the earlier finding: above `shdU1_RkD_inst_valid` (RkD 1808-1809), the
statement (1810-1827) also takes `hd0 : Hdr` and `hL20`, besides the `hU`, `hbij`, `hs`, `hL` and `hhdrFit` already reported.

## Not covered
- The new declarations with no original (29 in RkD, e.g. the GeoU1 section 781-960 and `shdU1_RkD_inst`; 26 in Alive
  1694-2582) were read only for items 4 and 5. Proofs were not compared, only statements.
- Bodies of the profile's definitions (`ShieldU1RunAtD`, `blk*_u1`, `mlkU1B`, `shdU1_Pk0`, `shdU1_outcV`, `shdU1_sgeom`,
  `ShieldU1Run`) against the code: not determined here. A trace of each numeral to the Rust settles it (scope A).
- Whether `ogStage_okW`'s docstring bound `2^-169` (Kinds 73) is right: not checked. Reading `opB_eps_stage` settles it.
