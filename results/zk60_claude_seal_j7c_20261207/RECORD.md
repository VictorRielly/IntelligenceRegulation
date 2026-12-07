# J7c lane (D108, S bundle items 4-6): record

Branch `claude/seal-j7c`, base `447386322` (J7's head). Brief: items 4-6 of the S bundle, each stated exactly at
`BundleLG.J7DataTQG`'s fields at `LC := laterChainR lrV2` and S's families `aF (s*S cfg) (aProj s0 A)`: (4) the IN-C
covers `hcInLk` / `hcInSd` at `InSat := FinalSJ.InSatA`, `Ics := FarDepSJ.icsDS hL20 cfg`; (5) the bundle-side census
fields `Xw` / `hSide` (the census data `cd` and the pin `hXf` were reassigned to the reduction lane); (6) the replay
listings `hR_hd` / `hT_hd` with `hrep` / `hposN` at the S pass.

## Commits

| Commit | Files | Gate | Gate output SHA-256 |
|---|---|---|---|
| `7ce2b78f5` | merges of `claude/seal-red` (`827ca3965`), `claude/seal-j7b`, `claude/seal-j7` (root-import conflicts kept both sides) | | |
| `4c5d6d0fc` | `JRunSoundClosure/SWSide.lean`, `JRunSoundClosure/SWInC.lean` | sj7c-g1 PASSED (743 witnesses, AXIOMS OK 1476 modules / 52,533 declarations) | `e433f3276cb24b6e46cdf6b21b9ce09ff02382c79befd3df51a17e0566f1d634` |
| `7c0f50b11` | root imports of `SWSide`, `SWInC` | root builds (sj7c-b1, 4908 jobs) | |

## Session 1

### FINDING J7c-1 (logged 16:21:38Z): `hSide` is q-independent, the side events are not

`J7DataTQG.hSide : Σ_{w ≠ census} prH (Xw w) ≤ sideN·uJ` (`sideN = 52,416,478` units, about `2^-102.4`) has no
query-count term, while the bundle is required for every prover with `q < 2^100`, and no cover field has a guess or
collision premise (only `hcovL` does). The covers' natural side events grow with the prover's query count:

* `hcFirst` (v1 `FirstCtAsm.hcFirst_jB`) lands in `XwF = FreshHitQ guessTgtJ ∨ ¬ NoCollL ∨ X0`; a `2^100`-query
  prover collides with probability about `2^-57`;
* `hcLater`'s `LaterSide.XwL` is bounded only by `4·(collBound T Dig + (2T² + 2T)/|Dig|)`;
* IN-C's opening side event `CBOpen.CbInX` is bounded by `StageOpen.BndI.jso_bndI` at `jsoEpsIn q = (q + 1)·4,259,841
  /2^126` for `q ≥ qa + 1 + |hdr| + 2 + inLen`, but `ConstJ.sideN` charges `jsoEpsIn 0` and `jsoEpsOut 0`.

Options: (a) a per-query allowance in `hSide` (reduction lane: `RunLG`, `BundleLG`, `FinalCSJ`'s fold); the openings'
per-query units `17,039,364 + 15,728,644` bring the per-query term to about `76.2M ≤ 2^28` units, inside `2^-100`;
(b) the cover fields take `¬ FreshHitQ … → NoCollL … →` as `hcovL` does (guess and collision are charged once already,
by `Xg` and the two `collBound` terms); (c) the openings' replay offset `1 + |hdr| + 2 + inLen` multiplies `17,039,364`
units into the constant: FOR VICTOR only if, at S's `inLen`, the constant passes `2^33` units (not yet computed; S's
IN-C side event may also differ from v1's `CbInX`). Recommendation (b) + (a). Awaiting the coordinator's ruling.

### Item 5, part 1 (`SWSide`): the side-event family and `hSide` at any allowance

* `xwJ xS xB : JWin5 → (Q → D) → Prop` (stage windows' events `xS`, per-block events `xB k j`); `xbJ xF xL` (block
  events at the first and later rungs only);
* `sum_xwJ_le` (the sum off the census splits into stage part and block part), `sum_xbJ_le`;
* **`hSide_xwJ`** (any allowance `c`), **`hSide_xwJ_J`** (`c := sideN·uJ`: the field `hSide` exactly as typed).

The allowance is a parameter so the combinator serves FINDING J7c-1's ruling unchanged.

### Item 4, part 1 (`SWInC`)

* **`hcInSd_A`**: covers on a refused `jcsInRel … tokA …` and on a refused `ZA`, both at `ClA`, give the field
  `hcInSd` at `InSatA` (`ZeroClJ.hcInSd_clZ` at S's three relations);
* **`sIS_inC`**: an accepted IN-C step of `aF (sIS cfg) P` at `G` is an accepted `jIncVerify` at
  `(cfg.pubAt (P.run G).1).input` / `.tokenRoot` (the S counterpart of `JRunInst.jStageStepsS_inC`).

### Survey: what the two remaining covers and the listings need at S

* Item 4 (the covers themselves). The v1 covers (`StgClJ.cbInSd_coverC`, `ZeroClJ.cbInSd_coverZ`,
  `FinJ4F.hcInLk_of_cbStg`) are stated at v1's stage family `jStageStepsS (liftH G) Vi p epRoot Vo`; S's is
  `aF (sIS cfg) P = iI (cfg.pubAt s)` (`adaptI` of the installed `stageSteps`: IN-C is `jIncVerify` at `V.input`,
  `V.tokenRoot`, bind root `s.bRoot` rather than `none`). The chain to twin at a generic stage family with an
  "accepted IN-C step is `jIncVerify`" hypothesis: `WinCvSt`, `WinCvStU`, `WinCvStL.stInSDCover`, `CBOpen` (`CbInX`),
  `CBStg`, `StgClJ`, `ZeroCovJ` (35 files mention `jStageStepsS`; the cover stack is about 2,900 lines). S's run
  schedule exists (`WireVerifyH.jRtI` at `Vi := V.input`; `FarDepSJ.jRtIVL` at the leaf rule), so the twins can take
  `Rt` from there with `Vi` pinned to `(cfg.pubAt s).input` (to check against `viDS cfg`). The side event's bound
  (IN-C's opening at S) is FINDING J7c-1 (c).
* Item 6 (listings). The S pass is `VSingT.vOCJsTG` (leaf-generic). The v1 route: `hR_hd G := trI Stp ℓ (runHd …)`,
  `hT_hd G k := trI Stp ℓ (hTfA (out G) k)` (J7 sessions 12, 18), `hposN` by `InvR.hposN_JR` (open there: `hc`,
  `hcst`, `hlH`, `hlIn`, and `hB`: every block computation keeps the invariant on `VSingG.PathF`), `hrep` by
  `FinJ4F.hrep_port`. At S the statement is read by the pass (`vOC` reads `cfg.pubAt o.1`), so the listings are per
  statement.

## Plan for the next session

1. FINDING J7c-1's ruling; then `Xw` at S concretely (`xwJ` with the covers' side events) and its `hSide`.
2. Item 4: the generic-stage-family twin of `WinCvStL.stInSDCover` (hypothesis: accepted IN-C step is `jIncVerify` at
   `Vi`, `epRoot`), then `cbInSd_coverC` / `cbInSd_coverZ` at `aF (sIS cfg) P` with `sIS_inC`, then `hcInSd_A`; the
   LogUp cover `hcInLk` is already generic: `FinJ4F.hcInLk_of_cbStg` at `Ap := AsmInst.runP Adv vOC`,
   `w := .inl .inLk`, `Pre := RunAcc …`, with the free field `lkIn G := EvStLkJ … (Ap.bind (ret ∘ f)) ops G`, given
   `IsStLkWin` of the bundle's window `Wd (.inl .inLk)` (the window family's owner supplies it).
3. Item 6: `hposN_JR`'s open premises at `vOCJsTG`, then `hrep`.
