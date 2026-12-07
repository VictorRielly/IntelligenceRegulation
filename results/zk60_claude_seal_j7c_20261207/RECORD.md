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
| `70a99641f`, `a9f2e0fce` | merges of `claude/seal-j7` (`7811c6082`), `claude/seal-j7b` (`14a3f6b4c`) | | |
| `c834a4b4b` | `JRunSoundClosure/SWExt.lean` | sj7c-g2 PASSED (750 witnesses, AXIOMS OK 1483 modules / 52,627 declarations) | `64b185deaeb73efb0ad6419ab8a3de1c6f1a4232c76090847d35efbaf49e884a` |
| `988c6b701` | `JRunSoundClosure/SWOpen.lean` | sj7c-g3 PASSED (751 witnesses, AXIOMS OK 1484 modules / 52,636 declarations) | `96f23eeacef97d694b50674f3a962134d5b5b35c0f67dc0a510aac3981fb821d` |
| `ed1b0193f` | root imports of `SWExt`, `SWOpen` | root builds (sj7c-b2, 4912 jobs) | |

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

## Session 2

Merged `claude/seal-j7` (`7811c6082`, gate sj7-g47) as `70a99641f` and `claude/seal-j7b` (`14a3f6b4c`, gate sj7b-g5) as
`a9f2e0fce`; the main line and `claude/seal-red` had nothing new. Ruling J7c-1 received (reduction lane owns the fix;
covers stated against the restated fields, guess / no-collision premises as hypotheses until it posts). Item 6 moved
to J7.

### FINDING J7c-2: the v1 IN-C cover stack is pinned to v1's two-query leaf; S needs it at the salted extraction

The v1 IN-C covers (`WinCvSt*`, `CBOpen`, `CBStg`, `StgClJ`, `ZeroCovJ`, `ZeroClJ`) and everything they stand on read
the stage's `A`/`H`/`M` tables and the input endpoint through v1's leaf (`Link.colXc` at `merkleEncV`, two queries):
`ProtocolClassify.stgCsv` / `stgMsv` / `stgRv`, hence `sshΦIC`, `stgFstIC` (the windows' `Φ`, slot polynomial),
`InCSat.jcsi_ΛI` (through `stgPlK`, the LogUp `Λ`), `OpenEv.JcsOpenInOk`, `WinCvStU.StInOpenFail`, `CBOpen.CbInX`
(the side event), and `RunEp.endpointClaim` (`epxAt`). At S every IN-C opening is checked at rule `lrV2`
(`LeafRuleExec.incVAtR`: `pcsAtR`, `maskFieldR`; `epVerify` by `pcsAtR`), one salted query per leaf, so v1's extraction
returns no column at S's roots. Twinning only the stage family and trace (the briefed route) would therefore land every
refused IN-C relation in a v1 side event (`StInOpenFail`: claims true of v1-extracted tables) that holds on essentially
every accepted S run: an unboundable side event, i.e. a vacuous cover. The windows' event definitions
(`WinStL`/`WinStU`/`WinStS`) are generic in `Φ`/`Λ`, so the fix is instantiation there, but the J-level IN-C stack
(`InCSat` 1,293 lines, `PerInC`, `ComposeI` 779, `OpenEv`, `RunEp`, the IN-C parts of `RunRd`/`RunPv`, then the
2,900-line cover files) must be restated generic in the extractor: about 7,500 lines, not 2,900. Consequences outside
this lane: J7's `Wd` at S must take IN-C's windows at the salted `Φ`/`Λ` (`SWExt.sshΦICG` / `stgFstICG` at `cxS`, `Λ`
to come), not v1's `sshΦIC`; the IN-C opening bound at S (`StageOpen.BndI`/`BndIH` twins, at `StInOpenFailG … cxS`) is
part of ruling J7c-1 (c). No constant moves by this finding alone.

Route taken (option (a), "generic in the leaf" per D109): every twin is generic in a column extractor `cx : ColEx L`
and an endpoint semantics `epX`; v1 is the instance `cxV1` / `endpointClaim` (cross-checked by unfolding), S is
`cxS` / the salted endpoint reader.

Coordinator note (after the finding): J7c also owns the OUT-C covers `hcOutLk` (via `FinJ4F.hcOutLk_of_cbOut`) and
`hcOutSd` (twin of the IN-C side cover), at S's families, with the bundle's pass `vOC := SBVd.vOCS` (sj7b-g6). FINDING
J7c-2 applies to OUT-C too: at S OUT-C's openings are at `lrV2` (`LeafRuleExec.outcVAtR`), and `StOutOpenFail` /
`sshΦO` read v1's extraction.

### Proved (gates sj7c-g2, sj7c-g3)

* `SWExt` (namespace `…JRunSoundClosure.SWExt`): **`ColEx L`** (a column extractor: depth, rows, cut log, root bytes,
  position ↦ words), `cxV1`, **`cxS`** (salted `sOpenX` at `saltedMerkleEncB tag L rows`), `uxG`, **`stgCsvG`**,
  `colsG`, **`stgMsvG`**, **`stgRvG`**, **`sshΦICG`**, **`stgFstICG`** (v1 originals with `tag h64` replaced by `cx`);
  v1 cross-checks `uxG_v1`, `stgCsvG_v1`, `colsG_v1`, `stgMsvG_v1`, `stgRvG_v1`, `sshΦICG_v1`, `stgFstICG_v1`;
  `stgCsvG_value`, `stgMsvG_mlin`; `cxS_nil`, `cxS_two` (NV).
* `SWOpen` (namespace `…JRunSoundClosure.SWOpen`): **`JcsOpenOkG`**, **`JcsOpenInOkG`** (extractor `cx`, endpoint
  semantics `epX`), **`StInOpenFailG`** (the IN-C side event at S is this at `cxS`); `jcsOpenOkG_v1`,
  `jcsOpenInOkG_v1`, `stInOpenFailG_v1`; `jcsOpenInOkG_nil` (NV).

## Plan for the next session (item 4 port, generic in `cx` / `epX`, S at `cxS`)

1. `Λ`: twin of `InCSat.jcsiDataK` / `jcsi_ΛI` (its `stgPlK … 41 iA` at `cx`); then `jcsi_doom_of_not_rel` at
   `sshΦICG` (check which W16R2 lemmas below it are generic in `csv`; they take `csv`/`msv` as arguments).
2. S's endpoint semantics `epXS` (salted, from `SaltEpxJ.exUxS` at the input root) and `hXI` from `CloseInJS`
   (twin of `RunEp.hXI_at_stage_prefix`), matching `FinalSJ.tokA` / `ClA`.
3. Trace layer: `jcsr_inc_rd` / `jcsr_inc_doom_run` at a generic stage family (hypothesis: an accepted IN-C step is
   `jIncVerify` at `Vi`, `epRoot`; at S `SWInC.sIS_inC`) and at `JTraceG`.
4. `PerInC`, `ComposeI`, `WinCvSt`/`U`/`L`, `CBOpen`, `CBStg`, `StgClJ`, `ZeroCovJ`, `ZeroClJ` twins; then
   `hcInSd` via `SWInC.hcInSd_A`, `hcInLk` via `FinJ4F.hcInLk_of_cbStg` (`IsStLkWin` from J7's `Wd` at S, which must use
   `sshΦICG`/`stgFstICG` at `cxS`).
5. OUT-C covers (same route, `outcVAtR`), then `Xw`/`hSide` after the J7c-1 restatement.
