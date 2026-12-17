# ZK-NV lane record: honest-run non-vacuity of piece [D]'s good branch (J v2)

Branch `claude/seal-zknv` (from `claude/seal-zkd2` @ f9ac29a6c; main line already merged, 0 commits behind).
Files owned: `formal/ZK60Formal/Lib/SegmentRun/JPrivacy/ZkSNV*.lean`, this record, untracked `drafts/`.

## Target

The good branch of the piece-[D] construction (`jAccepts .. v`, used by `ZkSDTowAt.towSideAt`, `ZkSD2Asm.d2At`,
`SolB1DRefusal` / `nativeEndpointsTotal`) is inhabited at the configuration of `FinSl10.pubSatAdm`:
`Lq = 2^20`, `R := admRunS`, `cfg := jDeployedConfigS admRunS`, admissible input `admTokS` (verdict 0).

## Route (as built)

1. `ZkSNVAcc.exists_of_prHC`: `1 - ε ≤ prHC E`, `ε < 1` give `∃ H c, E H c` (empty event has outer measure 0).
2. `SolCompClosedJ.jDeployedSV_complete_adm` (completeness of the SV protocol at the admitted run, `εcTarget`) with
   `InstalledRefusalBound.epsCTarget_lt_one` gives an oracle `G` and coins `c` where the SV verifier accepts the
   honest receipt; `svVerify_isOk`: SV accepts only an `.ok` receipt.
3. `jDeployedSV_prove` (SV prover = S prover) and `B1FSModel.jB1FM_prove` (jB1FM's honest prover = S prover; needs
   `hPins`, `hdom`, `hfit`, all discharged at the admitted run) turn that into
   `((jB1FM ..).out x c (chainVals ((jB1FM ..).pts x c G) G)).2.isOk = true` (`FSModelD.prove` is that `out`).
4. `SolB1DRefusal.model_accepts_iff` (from `jAccepts_iff`) gives `jAccepts .. v` at `v := chainVals (..pts x c G) G`,
   the honest answers at the accepting oracle.

No premise beyond the public objects; every public premise is the one `pubSatAdm` uses (`jConfigPinsS_adm`,
`admRunS_*`), the sizes from `jDeployedConfigS_dom` / `jDeployedConfigS_hdr`. One-sided bridges only (no v1 object).

## Results

| theorem | file | statement |
|---|---|---|
| `exists_jAccepts_of_complete` | ZkSNVAcc | generic: pins, sizes, admissible `x`, `Complete .. SV εc`, `εc < 1` give `∃ v, jAccepts .. v` |
| **`exists_jAccepts_adm`** | ZkSNVAcc | `∀ dBase rJ tJ rB tB hx0, ∃ v, jAccepts (2^20) le_rfl admRunS admRunS_shieldU1 admRunS_weightsValid admRunS_inValid admRunS_outValid (jDeployedConfigS admRunS) admDom admSh dBase hx0 rJ tJ rB tB v` |
| `goodAt_castV`, `goodBranches`, `exists_goodBranches_of` | ZkSNVGood | generic: accepted `v0` gives `goodAt B .. W (castV (B.hk W).symm v0)` and the three `_pos` equations (`GoodBranches`) |
| **`exists_goodBranches_adm`** | ZkSNVGood | at the admitted run, for every piece-[B] input `B` and `W`: `∃ v (h : goodAt B admDom admSh hx0 W v), GoodBranches B admDom admSh hx0 jConfigPinsS_adm W v h` |
| `exists_goodBranches_bPartAdm` | ZkSNVGood | the same at the constructed `ZkSAInst.bPartAdm` (jB1FM) |

`GoodBranches` = `towSideAt_J_pos` (every verdict), `towSideAt_Bk_pos` (every verdict and block), `d2At_pos`
(every verdict and segment).

Non-vacuity: ZkSNVAcc at `admX` (premises: `admTokS`, verdict 0, sizes; honest: `exists_jAccepts_adm`); failure
controls: `oobTokS` is no admissible input, and at `ε = 1` the bound holds for the empty event; `prHC_fixture`. ZkSNVGood at `admX`
with `bPartAdm`; failure controls: `oobTokS`, `castV` swap.

## Gates

- szknv-g1 (PASSED): ZkSNVAcc + ZkSNVGood + root imports; commits 63fa33896 (files), 5019c9869 (root imports).
- szknv-g2 (PASSED): ZkSNVAcc non-vacuity adds `prHC_fixture` (sure event probability 1, `εcTarget < 1`); commit
  fcd7434e9. J10 audit f9ac29a6c..fcd7434e9: PASS, ZkSNVAcc=STRONG, ZkSNVGood=STRONG, axioms propext /
  Classical.choice / Quot.sound only.

## Remaining

Nothing for this item. Sol's final seal can cite `exists_jAccepts_adm` / `exists_goodBranches_adm` (any `B`, so it
also covers Sol's final piece-[B] input) for the good-branch non-vacuity at the deployed run.
