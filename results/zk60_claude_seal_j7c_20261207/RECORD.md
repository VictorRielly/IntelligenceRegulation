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
| `9b7683175`, `4c39b1bfa`, `ccf7d86a6`, `86c767620` (ff) | merges of `claude/seal-red` (sred-g40, then sred-g41), `claude/seal-j7`, `claude/seal-j7b` | | |
| `6fc8b46c4` | `JRunSoundClosure/SWLam.lean` | sj7c-g4 PASSED (767 witnesses, AXIOMS OK 1502 modules) | `ec9500eb38069ca1eeef43d18a3b4754cfee10afadf6824807d577702c8804ae` |
| `f2420dbdf` | `SWBaseA.lean`, `SWBaseB.lean`, `SWSatA.lean`, `SWSatB.lean` | sj7c-g5 PASSED (771 witnesses, AXIOMS OK 1506 modules) | `7448b7164875c769ed2a7d77bada942463efe2eaf784d09963e59cb97bafb48e` |
| `ce7ebab88` | root imports of `SWLam`, `SWBaseA`, `SWBaseB`, `SWSatA`, `SWSatB` | root builds (sj7c-b8, 4936 jobs) | |
| `340d68f91` | `SWRun.lean` | sj7c-g6 PASSED (772 witnesses, AXIOMS OK 1507 modules) | `c61062afc6e49c0a4d75948523ed90b5f13e5cd80c264bad4ed74c2d58e146c0` |
| `16e570bfe` | `SWRd.lean`, `SWCvU.lean` | sj7c-g7 PASSED (774 witnesses, AXIOMS OK 1509 modules) | `c2a15b33f2b87d31932492a82b170cde0cad8cdf679b893c9b445136287ab9c4` |
| `cb48f7484` | `SWCvL.lean` | sj7c-g8 PASSED (775 witnesses, AXIOMS OK 1510 modules) | `441bdf5e0ef473b170cbd42b7cbd12aeb5c298046a77b212c9112307b1c727fa` |
| `ee72adba1` | root imports of `SWRun`, `SWRd`, `SWCvU`, `SWCvL` | root builds (sj7c-b10, 4940 jobs) | |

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

## Session 3

Merged the main line (nothing new), `claude/seal-red` (sred-g40 `a84c439f9`, then sred-g41 `86c767620`: the bundle is
now `BundleSG.J7DataTQS … εS`; every cover may assume `hcovL`'s no-guess / no-collision premises; `hSide ≤ sideN·uJ +
εS`), `claude/seal-j7` (`0376e7f7a`), `claude/seal-j7b` (`26723dda6`); root-import conflicts kept both sides.
Coordinator ruling on FINDING J7c-2: restate the IN-C stack generic in the extractor (done below for the stack through
the union and split covers).

### Method

Twins are produced mechanically (scratch tool `twinG.py`: each declaration copied with its v1 name + `G`, the pair
`tag h64` replaced by an extractor `xE : SWExt.ColEx L`, the v1 binders `(tag : MTag) (h64 : 64 ≤ L)` by `(xE : ColEx L)`,
every already-twinned name renamed), proofs unchanged; hand edits only where the v1 statement is pinned to v1's stage
family or v1's input endpoint (listed per file). The extractor-dependent closure of the IN-C covers was computed first
(83 declarations, about 3,500 lines, in 32 files).

### Proved (gates sj7c-g4 to sj7c-g7)

* `SWLam` (g4): `stgIOXG` (decoded stage matrix), `stgPlBG`, `stgPlKG`, `stgPlKG_eq_alg`, `stgIOXG_loc`,
  `stgIOXG_head`, `jcsiDataG`, `jcsiDataKG`, **`jcsi_ΛIG`** (IN-C's LogUp `Λ`), `jcsi_not_lk_nilG`, `jcsiLayG`; v1
  cross-checks by `rfl` (`jcsi_ΛIG_v1` etc.).
* `SWBaseA`, `SWBaseB` (g5): the W16R2 stage lemmas below the cover (`stgSpT_eval_and_degG`, `stgΦBC_sa_evalG`,
  `inc_qzc_clausesG`, `inc_tzc_clausesG`, `shdIncHdG`, `stgΦBC_sa_evalTG`, `ssh_inc0_Φ_boolG`, `stg_inc_def_zero_alG`,
  `ShdIncSumAtG`, `shd_incSum_of_lscG`, `vwLoc_stg*G`).
* `SWSatA`, `SWSatB` (g5): `InCSat` sections 3-7, through **`jcsi_doom_of_not_relG`**.
* `SWRun` (g6): `RunFSJ` / `PerInC` / `ComposeI` twins; `jcsci_inc_sumG` reads `SWOpen.JcsOpenInOkG xE epX`;
  `jcsci_inc_qtAtG` takes the input endpoint `epX`, its matrix `XI` and `hepX` as parameters.
* `SWRd` (g7): **`jcsr_inc_rdG`**, **`jcsr_inc_doom_runG`** at ANY stage family `I` with `hIv` (an accepted IN-C step
  of `I G` is `jIncVerify (liftH G) Vi e` for some `e`; v1 `jStageStepsS_inC`, S `SWInC.sIS_inC`); `hIv_v1`.
* `SWCvU` (g7): **`stInUCoverG`** (union cover) at a generic stage family, extractor and endpoint: parameters `I`,
  `hIv`, `xE`, `epX`, `XI`, `hepX`, `hepL`, `tokX`, and `hXI` (token words = endpoint matrix entries at the window view;
  v1 derives it from `CloseIn` by `RunEp.hXI_at_stage_prefix`, S must derive it from `SaltEpxJ.CloseInJS`).
* `SWCvL` (g8): **`stInSCoverG`**, **`stInSDCoverG`** (split covers; the split is v1's `evStU_split`).

No finding this session; no constant moves.

## Plan for the next session

1. Item 2 at S: the salted input-endpoint reader at the view (twin of `RunStgShieldIOPin.epUxV` over
   `SaltEpxJ.epxAtS` / `exUxS`), its `hepX` / `hepL`, the token words `tokX` (salted `decodeIn`), and `hXI` from
   `SaltEpxJ.CloseInJS` (twin of `RunEp.hXI_of_closeIn` / `hXI_at_stage_prefix`: needs the salted twins of
   `ssh_ebUxW_view`, `ssh_ep_bridge`, `epUxV_tokW` and of the commitment's `agree_of_closeIn`). These instantiate the
   parameters `epX`, `XI`, `hepX`, `hepL`, `tokX`, `hXI` of `SWCvU` / `SWCvL`.
2. The remaining IN-C cover twins over `stInSCoverG` / `stInSDCoverG`: `CBOpen.CbInX` (side event at `cxS`, probably
   `StInOpenFailG` directly), `StgClJ.cbInSd_coverC`, `ZeroDoomJ` (3), `ZeroCovJ` (2), `ZeroClJ.cbInSd_coverZ` (about 670
   v1 lines), then `hcInSd` via `SWInC.hcInSd_A` and `hcInLk` via `FinJ4F.hcInLk_of_cbStg` at S's families against
   `BundleSG.J7DataTQS`'s fields (guess / no-collision premises available), `vOC := SBVd.vOCS`, `I := iI V`, `hIv` from
   `SWInC.sIS_inC`, `Rt := FarDepSJ.jRtIVL lrV2 …`.
3. OUT-C (`outcVAtR`), then `Xw` / `hSide` at `εS`.

Scratch tools (outside the repository): `twinG.py` (twin generator, renames list), `closure.py` (extractor-dependent
closure of a target set).

## Session 4

Merged `claude/seal-red` (sred-g42 `b79b2fb24`/`3fea46c49`, which carries sj7-g50 and sj7b-g7) as `d668074e0`, no
conflict; the main line had nothing new.

### FINDING J7c-3 (no constant moves, no premise added): the IN-C trace layer was pinned to v1's run type

`SWRd`/`SWCvU`/`SWCvL` read a trace of `JRunBridge.JTrace` (block tower `jBlockTower`, a fixed first rung) and
`JRt.preOps mS T 0`. S's run is `SBTrace.JTraceG` at `laterChainR lrV2` (block tower `FamLJ.iBTL`). IN-C reads only the
prefix before block `0`, so the layer is restated at any `ZK60.J.RunTrace` block stage `Bk` and tower `BT` (`SWTr`, then
`SWRdT`/`SWCvUT`/`SWCvLT`, proofs unchanged apart from three trace facts).

### Written this session (ALL UNCHECKED: the guard refused every check, disk 39.4 GiB < 40 GiB floor)

Drafts are in the lane scratch subdirectory `sj7c/` and, durable, in the coordinator's private folder `sj7c-drafts-s4/`
(never under `formal/`). About 1,800 draft lines past the last checked state (`ee72adba1`).

* `SWEp`: S's salted input endpoint at the view: **`epUxVS`** (checked salted extraction `SaltEpxJ.exUxS` at the cut the
  header's position `1` shows, decoded at `encGL 8 11 256`, radius `768`), **`endpointClaimS`**, `endpointClaimS_spec`
  (`hepX`), `vwLoc_epUxVS`, `endpointClaimS_loc` (`hepL`), `exUxS_view`, `exUxS_of_epxAtS`, **`sep_bridge`**,
  `epUxVS_tokW`, `epWOf_ep`, `epUxVS_tokWO`, `epUxVS_nz`, **`hXIS_of_closeIn`**, **`hXIS_at_pre0`** (`hXI` at
  `XI := epUxVS … 6`, `tokX := FinalSJ.tokA`'s `jEpW … (jOpsS … lg s)`, from `CloseInJS`).
* `SWTr`: `bindPreT`, `pre0T`, `pre0T_v1`, `pre0T_G`, `jInHead_opsT`, `jcsr_hXT`, `jcsp_fit0T`.
* `SWRdT`, `SWCvUT`, `SWCvLT`: `jcsr_inc_rdT`, `jcsr_inc_doom_runT`, `stInUCoverT`, `stInSCoverT`, `stInSDCoverT`.
* `SWStg`: **`CbInXG`** (IN-C's side event at `xE`, `epX`, closeness `Cl`, any `B`/`BT`), **`cbInSd_coverT`**
  (`StgClJ.cbInSd_coverC`'s twin; `hXIp` under `Cl`).
* `SWZd`: `jz_hdzW_genG`, `jz_hdzW_opsS`, `jz_hrootT`, **`jz_doom_runT`** (zero-padding doom at S's endpoint, word read
  from `jOpsS`).
* `SWCvD`: `stInUCoverD`, `stInSCoverD`, `stInSDCoverD` (the covers from a given reading and doom `hRD`).
* `SWZc`: **`cbInSd_coverZS`** (zero cover at S: refused `ZeroInJS` at the window log lands in the same side event).

Hazard noted: an equation stated directly between `jEpW tag (jOpsS …) t` and `(shdP_cin Hdr tag).decodeIn …` ran out of
memory (32 GiB) even after `unfold`; `jEpW tag ops = epWOf (shdP_cin Hdr tag) shdP_epPos ops 768` and a generic
`epWOf C pos ops e t = …` are cheap, so the token word is carried in `epWOf` form (`epUxVS_tokWO`).

## Plan for the next session

1. Check, then gate, the unchecked drafts in this order (each line: file, lines, what it imports among the drafts):
   1. `SWTr` (182): `Stages.RunPv`, `SBTrace` only.
   2. `SWEp` (409): `SaltEpxJ`, `JEpLinkSU`, `RunStgShieldEpBridge`, `SWTr`. First single-file attempt failed on two
      points, both since rewritten and not re-checked: rows generalized to `R` (recursion depth at `R = 6`), token word
      carried as `epWOf` (`epWOf_ep`, `epUxVS_tokWO`). A side test of `epWOf_ep`'s rfl and of
      `jEpW … = epWOf (epTokenCommit …) …` (`T1.lean`, `tD`/`tF`) is also unchecked.
   3. `SWRdT` (224): `SWRd`, `SWTr`.
   4. `SWCvUT` (231): `SWRdT`, `SWCvU`.
   5. `SWCvLT` (232): `SWCvUT`, `SWCvL`.
   6. `SWStg` (212): `SWCvLT`, `StgClJ`.
   7. `SWZd` (322): `SWEp`, `SWRdT`, `ZeroDoomJ`.
   8. `SWCvD` (425): `SWCvLT` (copies `SWCvUT`'s proof with `hRD` in place of the doom call).
   9. `SWZc` (196): `SWStg`, `SWZd`, `SWCvD`.
   Then root imports (separate commit).
2. `hcInSd` at `BundleSG.J7DataTQS`'s field at S's families, per oracle at the statement `σ G` (`FinASJ.aF`): both
   covers at `Es (σ G)`, `Rt (σ G) := FarDepSJ.jRtIVL lrV2 …`, `hIv` from `SWInC.sIS_inC`, `Cl := ClA`, `XI := epUxVS`,
   `hXIp` from `hXIS_at_pre0`, `hhdr` `rfl`, `(Rt s).hdr.length = 8` (`clsHdrOps_length`) to make the window
   parameters statement-free; combine by `SWInC.hcInSd_A`. Then `hcInLk` via `FinJ4F.hcInLk_of_cbStg`. Window facts
   (`IsStSDWin`, `IsStLkWin` of `Wd` at S at `sshΦICG cxS`/`jcsi_ΛIG cxS`) are J7's.
3. OUT-C (`outcVAtR`) on the same layer, then `Xw`/`hSide` at `εS`.

## Session 5

### 5.1 Nine IN-C trace / salted-endpoint / zero-cover modules gated (`agy-j7c-g1`)

Checked and built all nine files in dependency order (`SWTr` fixed two minor elaboration/linter lines: `simp [Op.len]` and `(2 ^ 20 : ℕ)` in `nonVacuity`; the other eight compiled unchanged, zero cross-worktree name collisions, zero v1 object references):

| File | Lines | Key exports |
|---|---|---|
| `SWTr.lean` | 182 | `bindPreT`, `pre0T`, `pre0T_v1`, `pre0T_G`, `jInHead_opsT`, `jcsr_hXT`, `jcsp_fit0T` |
| `SWEp.lean` | 409 | `epUxVS`, `endpointClaimS`, `endpointClaimS_spec`, `endpointClaimS_loc`, `epUxVS_tokWO`, `epUxVS_nz`, `hXIS_of_closeIn`, `hXIS_at_pre0` |
| `SWRdT.lean` | 224 | `jcsr_inc_rdT`, `jcsr_inc_doom_runT` |
| `SWCvUT.lean` | 231 | `stInUCoverT` |
| `SWCvLT.lean` | 232 | `stInSCoverT`, `stInSDCoverT` |
| `SWStg.lean` | 212 | `CbInXG`, `cbInSd_coverT` |
| `SWZd.lean` | 322 | `jz_hdzW_genG`, `jz_hdzW_opsS`, `jz_hrootT`, `jz_doom_runT` |
| `SWCvD.lean` | 425 | `stInUCoverD`, `stInSCoverD`, `stInSDCoverD` |
| `SWZc.lean` | 196 | `cbInSd_coverZS` |

Gate `agy-j7c-g1`: `zk lean: PASSED` (1,607 source modules, ZKLEAN NONVACUITY OK 790 witnesses, AXIOMS OK 1,523 modules / 53,441 declarations + J4/J5; `zk_agy-j7c-g1.out` SHA-256 `a272b49a8fd78881c90e9c9a41178ebcae801bfed2d8be8ddba80fd431ed20dd`).


## Session 6 (lane handed back to the coordinator's lane after the batch-1 review)

Branch `claude/seal-j7c` moved to `agy/j7c` (`f4f7d2dcc`); merged `claude/seal-red` `601a3007f` (sred-g59: `DeployedV2V`,
`OpnIS` interface, `BndTwS`) as `1ef8cc0fa`; the main line and `agy/priv` `41dc11657` were already contained.
Disk wait: the guard refused one check for about two hours (VM volume 39.5 GiB < 40 GiB floor); nothing deleted.

### Batch-1 review fixes (PASS_WITH_FIXES)

Gate **sj7c-g9 PASSED** (1,789 source modules, NONVACUITY OK 972 witnesses, AXIOMS OK 1,705 modules / 57,273
declarations; `zk_sj7c-g9.out` SHA-256 `ddc4e60fc46432fd78521786aac1d5a57224b8c279d0b73ee482125fb680aae4`).

1. Non-vacuity at S's own objects in all nine modules (no v1 re-export left). Shared fixtures in `SWTr`: **`fxCfgS`**
   (`DeployedV2Inst.jDeployedConfigS jZeroRun`), **`fxRtS`** (`FarDepSJ.jRtIVL lrV2` there, query bound `2^20`),
   `fxRtS_hdr` (`8`), `fxRtS_inLen` (`602`), **`hIv_cfgS`** (`hIv` at any deployed configuration; stated generic because
   the same statement at the concrete configuration hit maximum recursion depth), `fx_hIvS`. Per module: `SWTr.fx_pre0S`
   (prefix count `614` and fit on every S trace; control: `L = 0`), `SWEp` (`endpointClaimS` local, salted extraction
   zero at the empty log, `CloseInJS` fails there), `SWRdT.fxRdAt`/`fx_rdS` (IN-C's reading on every S trace), `SWCvUT`
   (start bound `612`, not `613`), `SWCvLT` (`34`, not `35`), `SWCvD` (`fx_rdS` and the start bound), `SWZd` (`hhdr` by
   `rfl`, word `(0,128)` off, `(0,0)` on), `SWZc` (`33`, not `34`), `SWStg.fxCbS`/`fx_cbS_ret` (S's side event is empty
   at a prover that asks no query).
2. `SWCvD`'s three covers drop `hPV hE hIv hin cx0 hm hd0 hbosP hTP hkP hep hpow hlw8 hcan`; `SWZc.cbInSd_coverZS` drops
   `hPV hE hd0 hbosP hTP hkP` (none read).
3. **`SWStg.CbInXG_v1`**: `CbInXG` at `cxV1`, `endpointClaim`, v1's `CloseIn` and v1's families is `CBOpen.CbInX`.
4. Stale "(under `CloseIn` there)" in `SWCvUT` replaced.

### New

* `SWTru` (answer to the reduction lane's question: `SWRun` had no census-to-`StgTrueAtC` step):
  **`jcspi_inc_trueAtCG`**, `PerInC.jcspi_inc_trueAtC` at an extractor `xE` and endpoint `epX` (premise `hcI` against
  `epX`; `hok : SWOpen.JcsOpenInOkG …`; conclusion `StgTrueAtC … (stgCsvG U xE …) (stgMsvG U xE …)`).
* `SWInCP`: **`cbInSd_coverTP`**, **`cbInSd_coverZSP`**: the two IN-C side covers POINTWISE in the oracle (prover
  premises `hcanT`, `hopsA`, `hsqA`, `hlabA`, `hXIp` at the oracle `G` only). Needed because S's schedule `Rt` is a
  statement's (`jRtIVL`, header `clsHdrOf hw s`) while the bundle's families read the prover's statement at each
  oracle (`FinASJ.aF`); the originals' premises quantify over every oracle at one schedule.

### Findings for the next steps (no constant moves)

* (b) LOG TRANSFER is available: `OwnLogSJ.own_closeInJS`, `own_zeroInJS`, `own_epxOpsS` (at every log extending the
  common replay log `jcLg4 … Adv G`, `CloseInJS`/`ZeroInJS`/`epxOpsS` equal the adversary's own log's; premises
  `KeySep tag key`, `143 ≤ L`). What is missing is the window side: the IN-C window prover's log
  `wLog (Ap.bind (ret ∘ f)) G` must be `jcLg4 … ++ Rx` (J7's window), and `jcLg4` takes a segments adversary
  (`OC … (List (List UInt8))`) while the bundle's `Adv` at S is `aProj s0 A`.
* (c) The covers' census matrix is `jcXW xJ absOf Ap E R segs` (cut `Block.cutO absOf` at the run's root
  `jcRoot`); `CenFirstAS.xJS` reads `cutAt absAny (rootX (M.run G))` at the composed computation's root. They are not
  of the same form, so `xJ := xJS` does not type; the bundle's `X` must be fixed as `jcXW xJ …` for some extractor
  `xJ` of that shape, or a bridge `X G = jcXW xJ … G` proved. To agree with the census lane.
* (d) Interface asked of J7 for the window `(.inl .inSd)`: `Ap := AsmInst.runP Adv vOC`, `f`, `ops` with, at each
  oracle `G` and S trace `T` at the statement `σ G`: `ops (…run G) = pre0T (Rt (σ G)) T ++ rest` (fit), `sqN ≤ cIn +
  822`, labels never rekeyed, and `IsStSDWin … P0 15 12 stgHostIn (sshΦICG U hbij (cxS …) P0 (viDS cfg) n0 12 15 …
  (jCsIOI U jcsEv xJ rootPos (endpointClaimS …))) sshDgI (stgFstICG …) s1 emax Wd Ap f ops (.inl .inSd)` with
  `s1 < 34`; the LogUp window `(.inl .inLk)` at `jcsi_ΛIG U (cxS …) …`.

## Plan for the next session

1. `hcInSd` at `BundleSG.J7DataTQS`'s field: at each `G`, `s := (aProj s0 A).run G).1`, `Rt := jRtIVL … s`, both
   pointwise covers at `Cl := ClA` (transfer by `own_closeInJS` once (b)'s window log is fixed), combine by
   `SWInC.hcInSd_A`; the verifier premises at `viDS cfg` (twins of `RunStgShieldIncNum`'s `shdN_*` at `shdP_incVR`).
2. `hcInLk` via `FinJ4F.hcInLk_of_cbStg`; (f) the opening bound from `OpnIS.cbInS_open_bound` with `jcspi_inc_trueAtCG`.
3. OUT-C covers, then `Xw` / `hSide`.

## Session 7

Merged `claude/seal-red` `113c906a0` (sred-g60) and `claude/seal-j7b` `0fb2ec19d` (sj7b-g10r), no conflict.

1. **J7's window interface answered on the log** (exact `IsStSDWin` / `IsStLkWin` arguments my covers consume at S:
   `Rm := fun _ => false`, `o := 0`, `Wf := WinSWf.WfS … = wRunJ cIn (tlWS …)`, `off := offS kO cIn gO`,
   `P0 := SWNum.P0S cfg`, `m := 15`, stage header `12`, root position `9`, `rA := 41`, `csIO := jCsIOI U jcsEv
   (SBX.xJB …) 9 (endpointClaimS …)`, start `s1 < 34`, LogUp start `s2 < 16`).
2. **FINDING J7c-4 resolved by existing gated work**: J7b's `SBX.hX_XfS` (sj7b-g7) equates the bundle's matrix
   `XfS … (PreOCS kc) s0 A` with `jcXW (xJB …) …` at the window prover `(aProj s0 A).bind (vOCS …)` on every accepted
   run; `CensusOK` reads `X G` only. Condition for the reduction lane: instantiate `FinalCSJ3` at `PreOC := PreOCS kc`,
   `vOC := vOCS …`.
3. **`SWLog`** (gate sj7c-g10, commit `a8b9eff7f`): log transfer (b). `advSg`, `jcPreR_none_log`, `inPreD_log_pre`,
   `win_log_S` (the window prover's log is `jcLg4 … (advSg s0 A) G ++ Rx` at the decoder `decNone`), `closeIn_win`,
   `zeroIn_win`, `jOpsS_win`, `tokA_win`.
4. **`SWNum`**: the IN-C verifier's numbers at `viDS cfg` (twins of `shdN_*` / `InstJ`), via generic `rfl` lemmas
   (`bpI_draws`, `bpI_geom`, `stgSame_bp`, `P0S_same`). Hazard: `⟨rfl, rfl⟩` for `StgSame` between `(viDS cfg).bp` and
   v1's `shdP_P0in` hit kernel deep recursion; go through `bpI_draws` / `bpI_geom` and the `pub`/`geo`/`blk` rfl lemmas.
5. **`SWInCS.hcInSd_S`**: the bundle's `hcInSd` at S (families `aF … (aProj s0 A)`, `X := XfS … (PreOCS kc)`,
   `InSat := InSatA … (piB K)`, `lkIn := lkInS`, `Xw (.inl .inSd) := XinSdS`); both branches (`¬ jcsInRel` by
   `cbInSd_coverTP`, `¬ ZA` by `cbInSd_coverZSP`). Hazards: `exact` across `aF` families and fixed-statement families
   timed out at whnf twice; convert with the generic `runAcc_aF` and `jcXW_congr … rfl rfl` instead.
6. **`SWInCL.hcInLk_S`** (drafted): `lkInS` gives the LogUp window's event (`stLkPlug_ev`), no side event.

Gates: **sj7c-g10 PASSED** (NONVACUITY OK 987, AXIOMS OK 1,720 modules / 57,495 decls; `zk_sj7c-g10.out` SHA-256
`5e6a5636cf3c41b5864a008f9ce68a947ad7dd516cb94519f2c5c061d683e05c`), commit `a8b9eff7f` (`SWLog`).
**sj7c-g11 PASSED** (NONVACUITY OK 989, AXIOMS OK 1,722 modules / 57,560 decls; `zk_sj7c-g11.out` SHA-256
`f6aeb6ce3f3116c891a005180f3af7a6e226ce70fa81c028611e6eed0f7089e3`), commit `b335a62ff` (`SWNum`, `SWInCS`).

**sj7c-g12 PASSED** (NONVACUITY OK 990, AXIOMS OK 1,723 modules / 57,564 decls; `zk_sj7c-g12.out` SHA-256
`974dc153955886efa47e8cf25450de6af19578bd4a298ed9e42d6b1f6f14258b`), commit `aeb4c20db` (`SWInCL`). Root imports
`6ce90d061` (root builds, sj7c-b17, 5,155 jobs).

Inputs still owed by the window system (J7) to `hcInSd_S` / `hcInLk_S`: `hwd` (`IsStSDWin`), `hwl` (`IsStLkWin`), `hopsA`,
`hsqA` at S's objects (arguments in the 08:32Z log entry); the bundle's `Wd`, `chs`, `off`, `Wf` are J7's.

## Plan for the next session

1. (f) the opening bound for `XinSdS` from the reduction lane's `OpnIS` once posted (with `SWTru.jcspi_inc_trueAtCG`).
2. OUT-C covers at S (`hcOutLk`, `hcOutSd`): the twin of the IN-C stack for `outcVAtR` (S's `shdP_outcVR`), at the
   bundle's `OutSatA`, with the verdict refusal from `DeployedV2V` (ii).
3. `Xw` / `hSide`: `Xw (.inl .inSd) := XinSdS`, `Xw (.inl .inLk) := ⊥`, OUT-C's, and for each block `k`
   `Xw (.inr (k, .later)) ⊇ CenSrcSJ.XwLS` (J7b's), `hSide ≤ sideN·uJ + εS`.

## Session 8

Merged `claude/seal-red` (`a60bd9c9b`, then `ba906d3ee`: OpnIS / OpnISp sred-g67), `claude/seal-j7b` (`bc84ec90f`,
sj7b-g14); `claude/seal-j7`, `claude/seal-j8` and the main line were already contained. No conflict.

### Gated

| Commit | Files | Gate | Gate output SHA-256 |
|---|---|---|---|
| `56b857547` | `SWOutA`..`SWOutF` | sj7c-g13 PASSED (1,853 modules, NONVACUITY OK 1036, AXIOMS OK 1769 / 58,136) | `2a9b3e7c006a651215617692bfd6e5273636e062acb7976c12d69501ef4e544b` |
| `adb2a491e` | root imports of `SWOutA`..`SWOutF` | root builds (sj7c-b23, 5,203 jobs) | |
| `fc56faf9b` | `SWTruS` | sj7c-g14 PASSED (1,857 modules, NONVACUITY OK 1040, AXIOMS OK 1773 / 58,177) | `c3e7e09df1748c98283ecdbdda194dd9b20c929dc8e89082ab1c045221e230ef` |
| `b35b65f7b` | `SWOutRd`, `SWOutCv` | sj7c-g15 PASSED (1,859 modules, NONVACUITY OK 1042) | `b0f1c1283f11dc94bbfc958927af19aeb97b012fe9692dd3440d7d55833066b6` |
| `347f7a0ff` | `SWOutX` | sj7c-g16 PASSED (1,860 modules, NONVACUITY OK 1043) | `933034a012f512345a5a02e06313e16c1489a57822fb4885b8025c7b5fde41fd` |
| `bc8082a48` | `SWOutSat` | sj7c-g17 PASSED (1,861 modules, NONVACUITY OK 1044) | `671172862e241a21266c597b468dae2cdca584adeb33fc846a20ff7d51e70d91` |
| `06b195ec0` | root imports of `SWTruS`, `SWOutRd`, `SWOutCv`, `SWOutX`, `SWOutSat` | root builds (sj7c-b31) | |

1. **OUT-C stage layer generic in the extractor** (`SWOutA`..`SWOutF`, 3,900 lines, generated by `mkTwin.py` from the
   OUT-C closure of `cbOutSd_cover` minus already-twinned names): `shd_ΛOG`, `sshΦOG`, `stgFstOG`, the outc clause
   twins, `JcsOpenOutOkG`, `StOutOpenFailG`, `jcso_doom_of_not_relG`.
2. **Coordinator item 1 (InTrueStepG at S) and (f)** (`SWTruS`): `jrun_io_inT`, `jio_in_viewT`, `jcsci_inc_rdWT`,
   `cbIn_trueAtCT`, `inTrueStepT` (generic trace / stage family / extractor); **`inTrueStepS`** (the step at every
   oracle at `XinSdS`'s objects), **`xinSdS_mem`** (OpnISp.cbInG_mem), **`xinSdS_bound`** (`Pr[XinSdS] ≤ ε` from the
   opening event's bound at the objects read at each oracle: (f) done modulo the reduction lane's part (C)). Inputs:
   `hcan`, `hopsA` (the same as `hcInSd_S`'s).
3. **OUT-C trace layer at the generic block tower** (`SWOutRd`, `SWOutCv`): `HOvO I Vo` (at S `OutShS.stagePub_outCS`),
   `preOpsG_bindPre`, `jcsr_outc_rdT`, `jcsr_outc_doom_runT`, `stOutUCoverT`, `stOutSCoverT`, `stOutSDCoverT`
   (trace `SBTrace.JTraceG`, `preOpsG`, `jBlkOpsG`, `hM : MaskOps J mS` for v1's `hPm`).
4. `SWOutX` (`CbOutXG`, `cbOutXG_nil`, `cbOutSd_coverT`). `CBOut.cbOutLk_cover` is generic in `Λ` and needs no twin.
5. `SWOutSat` (ruling (b) on J7c-5): **`OutSatVS Lq R π s0 A X G := (sOfA Lq s0 A G).verdict ≤ 1 → OutSatA Lq R π s0 A X
   G`**, `outSatVS_iff`, `outSatVS_of_gt`, `not_outSatVS`.

### FINDING J7c-5 (posted 09:27Z; reduction lane; no constant moves)

`hcOutSd` at S's families with `OutSat := FinalSJ.OutSatA` cannot be discharged on accepted S runs with verdict ≥ 2:
`FinASJ.sES` uses `entryAt`, not `entryAtV`, so `RunAcc` does not carry `s.verdict ≤ 1`, which every OUT-C cover needs
(`hb`). Coordinator ruling: option (b) (`SWOutSat.OutSatVS`), internal to the bundle; the final theorem at SUV keeps the
unweakened relation (the reduction lane closes the gap by DeployedV2V (ii)). Option (a) declined.

## Plan for the next session

1. Twin `CBOutS.cbOutSd_coverS` (start `s ≥ sI`, FINDING 19) over `SWOutX.cbOutSd_coverT`, or restate it directly at
   `JTraceG`; check the start J7's OUT-C windows use.
2. OUT-C's numbers at S (`OutShS.voS cfg v` = `outcVAtR lrV2 …`, `P0` with `StgSame P0 (voS ..).bp`): the ~35 numeric
   premises of `stOutUCoverT` (hP, hgt, hgeomO, h7, hN, hN64, hhost, hGb, hOL, hllo, hldo, hltab, hdB, hlift, htB, hbo,
   hdPad, hlt, hlt12, hlc, hO*, hPv, hverd, hrowR, hcc, hlim, hdd, hwl, hwD, hg0, hcn, htn, hceps). Bridge via
   single-sided field lemmas (FINDING 13 hazard; SWNum's pattern).
3. `hcOutSd_S` / `hcOutLk_S` at the bundle fields (`OutSat := SWOutSat.OutSatVS`, `lkOut := ` LogUp event at
   `shd_ΛOG cxS`, `Xw (.inl .outSd) := CbOutXG` at S's objects at the prover's statement), S trace as `JTraceG` at
   `laterChainR lrV2` (`SBBr.iBTL_eqG`, rfl), `hM` from `SBTrace.maskOps_of_maskFieldR` + `SBPar.jPkR_hPm`.
4. Item 8: `Xw` at S (IN-C `XinSdS`, `inLk` empty, OUT-C's, the 26 `XwLS`) and `hSide ≤ sideN·uJ + εS`.
5. The OUT-C opening bound (side event `CbOutXG`'s, analog of `xinSdS_bound`) once the reduction lane posts OUT-C (C).

## Session 9

Merged `claude/seal-red` (through KcSB, sred-g69), `claude/seal-j7b` (sj7b-g19: SBPo2, SBPo3), `claude/seal-j7`
(sj7-g62: BatSW) and `claude/seal-j8` (sj8-g89) as `28b273af4`; no conflict, no existing Lean file changed.

### Gated

| Commit | Files | Gate | Gate output SHA-256 |
|---|---|---|---|
| `1bb56c363` | `SWOutXS` | sj7c-g18 PASSED (1,889 modules, NONVACUITY OK 1072) | `6e21d147efc558a694bf10b0231b25ec9f1fed83d7101c3279ac315bd24c96d5` |
| `98d37c7d6` | `SWNumO` | sj7c-g19 PASSED (1,890 modules, NONVACUITY OK 1073) | `45d3e5164040dd1465a58ec79816c46d1712f0ecf3d8befe3e85e1dcba4d04f0` |
| `fd0f66ac3` | `SWOutLS`, `SWXw` | sj7c-g20 PASSED (1,892 modules, NONVACUITY OK 1075) | `138eb63687f29c16dbc6d670b9be8b29031644f17c20213e18d906eafc29f0a9` |
| `fbfa0e52e` | root imports of `SWOutXS`, `SWNumO`, `SWOutLS`, `SWXw` | root builds (sj7c-b32, 5,237 jobs) | |

1. **`SWOutXS.cbOutSd_coverST`** (item 1): `SWOutX.cbOutSd_coverT` at a window start `sI ≥ sB` (`sB = |P0ops ++
   blocks|`, head count `sH = |zhOut| + (sI − sB)`, LogUp start `sL ≤ hdrO + 9` separate), the twin of
   `CBOutS.cbOutSd_coverS` (FINDING 19). `CBOutS.cbOutLk_coverS` is generic in `Λ`: no twin. J7's OUT-C windows are not
   built yet (no `IsOutSDWin` / `IsOutLkWin` instance in the `Bat*` files), so any start `≥ sB` is served.
2. **`SWNumO`** (item 2): `P0OS cfg := (voS cfg 0).bp`; `P0OS_same` (StgSame with v1's `shdP_P0out` through the generic
   single-sided field lemmas `bpO_draws`, `bpO_geom`, `geomO_eq`; no v1 / rule-lr record meet); 37 numeric premises
   `hP_O` … `hceps_O` at `Vo := voS cfg v`, `O := oPubS cfg`, `Rp := cfg.P₀.statement`. Left named: `hPv` (public,
   `jZeroRun_outValid` meets it) and `hb : v ≤ 1` (from `OutSatVS`).
3. **`SWOutLS`** (item 3, LogUp half): `lkOutS` (the bundle's `lkOut`: `EvStLkJ` at the statement's `voS`, `m = 2`,
   header `hdrO`, `shd_ΛOG` at `cxS` and `oPubS`, start `sL`), `XoutSdS` (the bundle's `Xw (.inl .outSd)`: `CbOutXG` at
   S's objects at the prover's statement), **`hcOutLk_S`** (via `cbOutLk_coverS`; window inputs `hw`, `hopsO`, `hfit`,
   `hnr`, `hN`, `sL < hdrO + 4`, `sB ≤ sL`).
4. **`SWXw`** (item 4): `xSS`, **`XwS xI xO xF xL`** (`Xw` at S: IN-C sd, OUT-C sd, per block first `xF k` and later
   `xL k`; the LogUp windows and census empty), `sum_xSS_le`, **`hSide_S`** (sum `≤ Pr[xI] + Pr[xO] + Σ_k (Pr[xF k] +
   Pr[xL k])`), **`hSide_S_le`**, **`hSide_S_SG`** (the field at allowance `sideN·uJ + εS` from `εI + εO + blocks·(εF +
   εL) ≤ sideN·uJ + εS`).

### FINDING J7c-6 (posted 09:43Z; window lane; no constant moves; not FOR VICTOR)

The OUT-C slots/define cover chain (`SWOutRd.jcsr_outc_doom_runT`, `SWOutCv.stOut{U,S,SD}CoverT`, `SWOutX` /
`SWOutXS`, and the `SWOutF` lemmas `jcspd_outc_termAtG`, `jcspd_outc_defAtG`, `jcsc_outc_slotsG`, `jcsc_outc_sumG`)
fixes the verifier reader to a constant `fun _ => Vo` (as v1's `CBOut` did). At S, `Vo = voS cfg s.verdict` depends on
the prover's statement, which varies with the oracle, and OUT-C's define reads the verdict, so no fixed bundle window
meets `IsOutSDWin … (sshΦOG … (fun _ => Vo)) …` at every oracle: `hwd` is unsatisfiable for an adversary whose verdict
varies. The model already has the reader: `vdWout F` reads the header's verdict byte (absorb 6 of `clsHdrOps`;
`RunVerdictW.vdByte_eq`, `RunAbsHdr.ab_absAt_hdr`), and `SWOutF.jcso_doom_of_not_relG` is already generic in `F` with
`hW : vdWout F (τ.take n0) = F b`. Fix (option (a), mine): the SD cover generic in `F` (window at `sshΦOG … (voS cfg)
…`, `stgFstOG … (vdWout (voS cfg)) …`, `6 < n0`), `hW` from `RtSS`'s header (`hhdr := rfl`) and `b ≤ 1`. Cost: the
four `SWOutF` lemmas above, `jcsr_outc_doom_runT`, the three `SWOutCv` covers and `cbOutSd_coverT/ST` twinned at `F`
(`Vo := F b`); or one congruence lemma `EvStSDJ` at `Φ_F` from `Φ_const` on views whose prefix carries the verdict
byte (needs `gSt`'s view structure). Until then `hcOutSd_S` is not stated.

## Plan for the next session

0. NEW ASSIGNMENT (coordinator, about 09:50Z): the IN-C and OUT-C stage window facts at my posted arguments, in new
   `WinS*` files: `hwd` (`IsStSDWin` at `sshΦICG … cxS …`), `hwl` (`IsStLkWin` at `jcsi_ΛIG`), `hopsA`, `hsqA`, and the
   OUT-C ones (`IsOutLkWin`, `IsOutSDWin` at `F := voS cfg` per J7c-6, `hopsO`, `hfit`, `hnr`, `hN`). Route: the window
   predicates hold by construction with v1's generic one-window families (`WdStgJ.wStLk`/`wStSD`/`wOutLk`/`wOutSD`
   and `wStLk_is` … `wOutSD_is`, transfers `isSt*Win_wdOf`) at S's arguments and `Wf := WinSWf.WfS …`,
   `off := WinSWf.offS kO cIn gO`; `hopsA`/`hsqA`/`hopsO` need the ops reader of the window prover
   `AsmInst.runP (aProj s0 A) (SBHBr.vOCS …)` (output `SBHBr.OutS`: its `List (List Op) × List Op` components are the
   recorded per-segment operations; probably guarded by `CBGrd.gOps … N`), with the run's prefix `pre0T (RtSS s) T`
   from the replay (`SBRep` / J7b's `ReplaysG`). First merge J7's WfS generic window lemmas when announced.
1. FINDING J7c-6 fix: the `F`-generic OUT-C SD cover (start with `jcsr_outc_doom_runT` at `F`, then the four `SWOutF`
   lemmas, then `SWOutCv`), then `hcOutSd_S` at `OutSat := SWOutSat.OutSatVS` with `SWNumO`'s numbers, the trace as
   `JTraceG` at `laterChainR lrV2` (defeq: `sBS`/`sBTS` are `jBlockSteps`/`jBlockTowerG` by `SBBr.iBTL_eqG`), `hM` from
   `SBTrace.maskOps_of_maskFieldR` + `SBPar.jPkR_hPm`, `hgeom`/`hdecS` from J7b's `SBPo3`, `hshO` from the decoder
   (as `OutShS.hOutS`), window inputs as named inputs.
2. `hSide` at S's objects: `XwS (XinSdS …) (XoutSdS …) xF (fun k => XwLS … k)` once J7 / J7b post `xF` and the
   per-block `XwLS` arguments; the bounds `εI` (`xinSdS_bound` after OpnIS (C)), `εO` (OUT-C (C)), `εL`
   (`xwLS_bound`: `4·(collBound T Dig + (2T² + 2T)/|Dig|)`).
3. The IN-C and OUT-C opening bounds once the reduction lane posts (C) for each.

## Session 10

Merged `claude/seal-j7` (sj7-g64..g67: BatSZ, BatWS, BatWR, BatSO), `claude/seal-j7b` (sj7b-g22..g23: SBFl, SBIa..SBIc),
`claude/seal-j8` (sj8-g91..g93); no conflict, no existing Lean file changed.

### Gated

| Commit | Files | Gate | Gate output SHA-256 |
|---|---|---|---|
| `8ebaa5b7f` | `SWOutFF`, `SWOutCvF`, `SWOutXSF` | sj7c-g21 PASSED (1,823 modules / 58,822 decls, NONVACUITY OK 1090) | `32e0d630b6075c1fcb35417e856aa45e907744b9d2e3755f515921d641383317` |
| `919960039` | `SWOutSdS` | sj7c-g22 PASSED (1,832 modules / 58,941 decls, NONVACUITY OK 1099) | `0670f9c563dbea81f31e6ae9ae83e3900e12f22faf7d0df43ffe669f2772ce0c` |

1. **FINDING J7c-6 fix, option (a)** (`SWOutFF`, `SWOutCvF`, `SWOutXSF`): the OUT-C slots/define chain at a per-verdict
   verifier family `F : ℕ → OutcV` (define polynomial `sshΦOG … F …`, slot polynomial `stgFstOG … (vdWout F) …`, opening
   failure `StOutOpenFailF … F Vo …`), the reading's schedule `fun _ => Vo.bp` unchanged. Only two premises added, both
   instance facts: `hFb : F b = Vo` and the read-back `hW`/`hVd : vdWout F (τ.take n0) = Vo` at the window prover's
   transcript. The underlying `ssh_defAtV`, `ssh_defAllB`, `stgFR_termAt` were already generic in the view reader, so only
   `jcsc_outc_slotsF` needed the read-back inside. `cbOutSd_coverSF` (start `sI ≥ sB`) subsumes `coverT` (`sI = sB`), so
   no `coverT` twin.
2. **`hcOutSd_S`** (`SWOutSdS`) at `OutSat := SWOutSat.OutSatVS`, `lkOut := SWOutLS.lkOutS`, `Xw (.inl .outSd) :=
   XoutSdF` (supersedes `SWOutLS.XoutSdS`). Discharged inside: SWNumO's numbers, `hM`/`hgeom`/`hdecS`/`hfitB` (SBPar at
   `SBInst.jpS`), `HOvO`, `hb` (from `not_outSatVS`), `hFb` (`rfl`), `hVd` (`vd_clsHdr`: header absorb 6), the refused
   relation (`SBX.hX_XfS`, `CBStg.cbX_ret`, `cfg.hStmt₀`), the trace (`ZK60.J.accept_trace` at `TrOS`), `hpos8`. Named
   inputs: `hPv` (public), `hdecO` (OUT-C decoder: canonical core of the stage slot shape; analog of IN-C's `hcan`, owed),
   and the window system's (`hwd`, `hws`, `hwk`, per oracle/trace `hopsO`, `hfit`, `hnr`, `hN`).
3. Root position at S is `9` (`JRt.rootPos = hdr.length + 1`, header 8): the window uses the literal `9`, defeq to
   `(RtSS … s).rootPos` at every statement.

Also gated: `13ce889b7` `WinSOut` sj7c-g23 PASSED (1,833 modules / 58,947 decls, NONVACUITY OK 1100; SHA-256
`5659e9ce2e2c87d2728f90d785c47d058cd91f1d7beb1f45383685d8f9adb7ee`); root imports of `SWOutFF`, `SWOutCvF`, `SWOutXSF`,
`SWOutSdS`, `WinSOut` committed separately (root builds, sj7c-b37, 5,265 jobs).

### WinSOut

- sj7c-g23: `WinSOut` (OUT-C window components at S `wOutSdS`, `wOutLkS`; `isOutSd_S`, `isOutLk_S`: the bundle family
  `wdJT gS gB` meets `hcOutSd_S`'s `hwd` / `hcOutLk_S`'s `hw` when `gS .outSd` / `gS .outLk` are these, at J7's
  `WfS cIn gO kr m2 wB lat` (= `wRunJ cIn (replicate gO 1 ++ twS …)`), `offS kO cIn gO`, root `.run`).

## Plan for the next session

1. (done this session: g23 commit and root imports.)
2. `WinOK` of the OUT-C components (J7's `hSok` at `fS`/`stpS`): `WdStgJ.wOutSD_ok` / `wOutLk_ok` need at S: `hR`
   (`stgDefsV … Rbr`; v1's `CBOut`/`CapStgJ` route), `he` (`sx.e ≤ emax`, OUT-C `emax = 12`, cap `capOutSd_J`), `hd`
   (slot degrees `< gP`, `≤ emax`), `hoff` (`offS_key`, `key ≠ some kO`), `hΦ`/`hF` (`VwLoc sI`: `vwLoc_sshΦOG` needs
   `sI ≥ hdrO + 9`?? check: `wOutSD_ok` asks `VwLoc sI`, `vwLoc_sshΦOG` gives `VwLoc (hdrO + 9)`; at `sI = hdrO + 8`
   prove a `VwLoc (hdrO+8)` variant (n0 ≤ hdrO+8, rootPos 9 ≤ …) or start at `hdrO + 9`; FINDING 19's `GsOkJ` says slots +
   define at `hdrO + 8`), `hws`, `hwk` (static, from `P0OS cfg`'s geometry: `stgDefPos`, draws). `hgS` caps:
   `2·scEps 12 ≤ 25·uJ` (`WdStgJ.capOutSd_J`), `scEps 2^16 ≤ (2^16+1)·uJ` (`capOutLk_J`).
3. IN-C components the same way (`WinSIn`: `wStSD`/`wStLk` at `P0S cfg`, `15`, `12`, `stgHostIn`, `sshΦICG … cxS …`,
   `jcsi_ΛIG`, `Wf := WfS …` as `wRunJ cIn tl`), `isStSDWin_wdOf` / `isStLkWin_wdOf`; `hopsA`/`hsqA` from the window
   prover's operations reader (`AsmInst.runP (aProj s0 A) (vOCS …)`, J7b's replay `pre0T`).
4. OUT-C `hopsO` (the operations split at S) and `hdecO` (OUT-C decoder shape: `OutWire.decodeJointOut`).
5. `hSide` at S's objects (`SWXw.XwS (XinSdS …) (XoutSdF …) xF (XwLS …)`), then the opening bounds after (C).

## Session 11

Merged `claude/seal-red` (sred-g74), `claude/seal-j7b` (sj7b-g25), `claude/seal-j7` (sj7-g74), `claude/seal-j8`
(sj8-g95); one root-import conflict (kept both sides), no existing Lean file changed.

### Gated

| Commit | Files | Gate | Gate output SHA-256 |
|---|---|---|---|
| `4593be6df` | `SWDecO` | sj7c-g24 PASSED (1,853 modules / 59,289 decls, NONVACUITY OK 1120) | `c292f224eb50a1e136f00a6efcbab2df5cbe74c04efb047e2b0a1cdfa3df1710` |
| `85964bc91` | `SWRbrA`, `SWRbrB`, `SWRbrI`, `WinSOk`, `WinSIn`, `WinSRb` | sj7c-g25 PASSED (1,859 modules / 59,347 decls, NONVACUITY OK 1126) | `4ff5d30cd7911342193b879ad11fcd1ea3aeddfbd632d2a7d5b345f9e3ac34fb` |
| `ecba0eda4`, `ea3fafdf5` | root imports of `SWDecO`; of the six g25 files (committed before `85964bc91`) | root builds (sj7c-b41) | |

Disk: every guard job waited at the 40 GiB floor about 12:19Z-13:00Z (one check refused after 30 min); space returned about 13:00Z.

1. **`hdecO` discharged** (`SWDecO`): `decodeJointOut_canon` (an accepted `OutWire.decodeJointOut` gives a canonical core
   of the geometry's shape: `decodeJointOut_spec` + `RunPvO.jcspo_dec_shape`), `decOutS_canon` (S's decoder by queries,
   through `DecOutS.decOutS_run`), `sRS_decodeOut_canon`, **`hdecO_S`**: `SWOutSdS.hcOutSd_S`'s `hdecO` exactly as typed,
   no premise.
2. **OUT-C windows `WinOK`** (`WinSOk`, `SWRbrA`, `SWRbrB`, `WinSRb`). THE START: the slots/define window starts at
   `hdrO + 8`. Its polynomials read `hdrO` (A), `hdrO + 3` (M), `hdrO + 6` (H), byte 6 (verdict) and J's root `9`, all
   below `hdrO + 8` once `2 ≤ hdrO`; every define window starts at `≥ hdrO + 9`, so `hdrO + 9` fails `hws`. New generic
   locality `vwLoc_ΦOG_at` / `vwLoc_FstOG_at` at any `n > hdrLen + 6` (any `n0`), `vwLoc_ΛOG`. `wOutLkS_ok` (cap
   `scEps 2^16`, start `hdrO + 1`, `e = shdP_eO`) with no premise beyond `cfg.key ≠ some kO`; `wOutSdS_okR` (cap
   `2·scEps 12`). `hR` needed a twin of W16R2's OUT-C define-draw Rbr chain at the salted extractor:
   `SWRbrA` (`offZero_standalone_drawG`, `offZero_host_drawG`, `ssh_rbrO_canonG`, `outc_slot0/2_offZeroG`), `SWRbrB`
   (`outc_slot4/5/6_offZeroG`, `ssh_outc_rbrG`); mechanical (the v1 proofs read the extracted matrix only through
   `claimSem`), generated by substitution `stgCsv … tag h64 → stgCsvG … xE`.
3. **IN-C windows** (`WinSIn`, `SWRbrI`, `WinSRb`): `wInSdS`, `wInLkS` (at the guarded operations `CBGrd.gOps … N ops`),
   `isInSd_S`, `isInLk_S`, `wInLkS_ok` (cap `scEps 2^19`, start 13; public `V ≤ 2^17`), `wInSdS_okR` (cap `2·scEps 4`,
   start 32; `SWRbrI.ssh_inc_rbrCG`).

## Plan for the next session

1. `hopsA` / `hsqA` (IN-C) at the guarded operations: `gOps … N ops = ops` when `hdCnt ≤ N` (`CBGrd.gOps_of`), then the
   window prover's operations start with `pre0T (RtSS s) T` (J7's `BatOp.vOCS_recP` / `vOCS_ops` route for the recorded
   operations; the stage windows' `ops` reader must be fixed with J7).
2. OUT-C `hopsO` (same reader, through OUT-C).
3. `hSide` at S's objects (`SWXw.XwS (XinSdS …) (XoutSdF …) xF (XwLS …)`).
4. Opening bounds: IN-C from `jcsOpenBndInS`; OUT-C when `jcsOpenBndOutS` is posted.

## Session 12

Merged `claude/seal-red` (sred-g76: `OpnOutBS`, `OpnOXS`), `claude/seal-j7b` (sj7b-g28), `claude/seal-j7` (sj7-g75),
`claude/seal-j8` (sj8-g97); root-import conflicts only (kept both sides), no existing Lean file changed.

### Gated

| Commit | Files | Gate | Gate output SHA-256 |
|---|---|---|---|
| `6a21ec592` | `SWInBd` | sj7c-g26 PASSED (1,870 modules / 59,549 decls, NONVACUITY OK 1,137) | `60616fa33734152af87b6f0df878fbc89ed65ede2369b91d36094d10107b93c0` |
| `9f107f12f` | `SWPassE` | sj7c-g27 PASSED (1,878 modules / 59,723 decls, NONVACUITY OK 1,145) | `6505e2e83c166edbb66542da73b26f934728a7d1ce802d2c97a4efa97c0ca9b8` |
| `a66c21171` | `SWOpsI` | sj7c-g28 PASSED | `50637645c314d28cfe718e3e63dae7e13ec7fe5ecf0e7786d991aa5787d46ad5` |

Root imports: `9357e2c01` (SWInBd, built in g27), `4185be322` (SWPassE), and `cb9821b5b` (SWOpsI; next gate).

1. **Item (f) closed** (`SWInBd.xinSdS_boundS`): `Pr[XinSdS … (icsDS hL20 cfg sJ0).pH.rows (pDS cfg).S …] ≤
   OpnInBS.epsInS … qa`, `SWTruS.xinSdS_bound` at the reduction lane's gated `OpnInBS.jcsOpenBndInS`. Inputs: public
   facts, `hcan` in (C)'s form (CoreCanon ∧ HidingCanon; the reduction lane's), `hopsA` (now `SWOpsI.hopsA_SE`, at the
   reader below).
2. **FINDING J7c-7** (posted 13:21Z; ruled 13:22Z, option (a), owner J7c): S's pass `vOCS` stops at OUT-C's decode, so
   J7's v1 OUT-C reader (`.2.2`, the run's operations through the blocks) has no OUT-C operation and both OUT-C covers'
   `hopsO` were false on every accepting trace; a pure reader appending OUT-C's operations breaks `hrep` (the pass never
   queries OUT-C's transcript). Fix (`SWPassE`): `vOCSE` = `vOCS`, then a fresh keyed transcript and the first `nE` of
   `opsE = out.1.2.2 ++ outcOpsS cfg v out.1.1.2` (`outcOpsS` = OUT-C's part steps `stpsOps (rtPartStps (jIncPart (pOS
   cfg)) (rtOutcData (voS cfg v) seg))`, `v` = the statement's verdict), returning `outE` (operations replaced, every
   other field unchanged). Prefix lemmas `vOCSE_run`, `vOCSE_log`, `vOCSE_logPfx`, `outE_*`, `opsE_pfx`, `apSE_run`,
   `apSE_log`, `apSE_logPfx`; `vOCSE_tr`, `vOCSE_bounded` (`bV + ((1 + nE) + 0)`); reader `ropsS := out.1.2.2`.
3. **IN-C reader (confirmed by J7 13:25Z)** `SWOpsI.opsIS M cIn out := gSq cIn ((ropsS out).take M)`,
   `M = 10 + (jIncPart (pDS cfg)).len`: `hsqA_SE` (any output), `hopsA_SE` (every trace at the extended prover `ApSE`,
   `rest = []`; inputs `cfg.key ≠ some kO`, `cIn + 1091 < 2^64`, `(jIncPart (pDS cfg)).sq ≤ cIn + 822`, `M ≤ N`; all
   public counts), from `spLoopT_ops`, `vSingOCT_ops`, `ropsS_pre0T`, `ropsSE_pre0T`, `pre0T_len`, `pre0T_sq`,
   `pre0T_fit`.

## Plan for the next session

1. `hopsO` at `ApSE` (reduction's form, `rest = []`): on a trace `T : TrS`, `ApSS`'s operation state is `W0S T`
   (`VSingT.spLoopT_proj` + `VSingF.spLoopF_run` to `jcLoopOC`, then `OutCntS.loopS_trace` / `blkS_eq` as in
   `OutAgTS.sOutRepTS_agree_trace`) and its OUT-C decode is `some (T.outSeg, …)` (`T.hdecOut`, `iRL_pos`,
   `DecOutS.decOutS_run`); then `ropsS (ApSE run) = W0S T ++ outcOpsS … (some …)` by `apSE_run`. Then the
   `SWOutSdS.hcOutSd_S` form (`preOpsG` split into `P0ops ++ bs`, J7's `BsJ`).
2. Restate the stage windows / covers at `ApSE` (the final prover) where they read the prover (`hcInSd_S`,
   `hcOutSd_S`, `XinSdS`): transfer through the prefix lemmas.
3. OUT-C's side-event bound from `OpnOutBS.jcsOpenBndOutS` (needs `OutTrueStepF` at S, the OUT-C twin of
   `SWTruS.inTrueStepS`) once the reduction lane settles the cut to the extended log (its 13:23Z note).
4. `hSide` at S's objects once J7/J7b post `xF` and the `XwLS` arguments.

## Session 13

Merged `claude/seal-red` (sred-g78: `PfVS`), `claude/seal-j7` (sj7-g77: `RDJp`, `RDRn`), `claude/seal-j7b` (sj7b-g29..g30:
`SBCf`, `SBCp`, `SBCoP`, `SBLwP`, `SBRw`, `SBOf`), `claude/seal-j8` (sj8-g98..g99); no conflict, no existing Lean file
changed.

### Gated

| Commit | Files | Gate | Gate output SHA-256 |
|---|---|---|---|
| `c3165eb81` | `SWOpsO` | sj7c-g29 PASSED (1,893 modules / 60,024 decls, NONVACUITY OK 1,160) | `0f29ad3c5b4b5cfad4eaf1aa31ef7687ac91751596cc6354e4d1d93257cc6123` |
| `a6b337210` | `SWInSE`, `SWOutSE` | sj7c-g30 PASSED (1,895 modules / 60,044 decls, NONVACUITY OK 1,162) | `77f8b2216b3f337d85f3dc2c7b193f0dbf4e9074b8f24b764b4b897d341ccb83` |
| `5f3906c73` | `SWOpsOS` | sj7c-g31 PASSED (1,896 modules / 60,050 decls, NONVACUITY OK 1,163) | `f232aec42000815724c93adc2e890ebf6c9230c385e2f360c08190d34c29fc07` |

Root imports: `e8487839e` (SWOpsO, built in g30), `83a0b72b2` (SWInSE, SWOutSE, built in g31), `04198a6b3` (SWOpsOS; next gate).

1. **`hopsO` at `ApSE`, reduction lane's form** (`SWOpsO`): `apSS_traceO` (on every trace `T : OutCntS.TrS … sJ (sOfA …)
   blocks (aSg …) G`, any trace parameter statement `sJ`, `ropsS (ApSS … (decOutS Lq cfg) …).run G = W0S T` and the OUT-C
   decode is `some o` with `o.1 = T.outSeg`; route of `OutAgTS.sOutRepTS_agree_trace`: generic `spLoopT_fst` (recording
   loop state = `jcLoopOC`) and `vSingOCT_runT`, then `OutCntS.loopS_trace`, `DecOutS.decOutS_run`; S's block
   parameters at `sJ0` vs the trace's `sJ` meet by `rfl`), `hopsO_SE` (by `apSE_run`: `ropsS (ApSE … .bind (ret ∘ id))
   = W0S T ++ stpsOps (rtPartStps (jIncPart (pOS cfg)) (rtOutcData (voS cfg v) T.outSeg)) ++ []`; exactly
   `OpnOutBS.jcsOpenBndOutS`'s `hopsO` at `ApSE`).
2. **Restated at `ApSE`** (`SWInSE`, `SWOutSE`): `jcXW_ext` (J's matrix is read at the log cut at the decoded root, so a
   longer log reads the same matrix once the shorter one absorbs the root, `cutAt_append`), `vOCS_rootMem` (the pass's
   log absorbs the decoded root on every accepted run), **`hX_XfSE`** (hX at `vOCSE`), `win_log_SE`, `closeIn_winE`,
   `zeroIn_winE`, `jOpsS_winE`, `tokA_winE`, `wLog_ApSE`; **`lkInSE`, `XinSdSE`, `hcInSd_SE`**; **`lkOutSE`, `XoutSdFE`,
   `hcOutSd_SE`** (proofs are `hcInSd_S`'s / `hcOutSd_S`'s through the transfers; same named inputs, at `ApSE`).
3. **`hcOutSd_SE`'s `hopsO` discharged** (`SWOpsOS.hopsO_SdSE`, `ops := ropsS`, `f := id`, decoder `decOutS`): `w0S_split`
   (`W0S T` = the prefix before block 0 (squeezes `inSq`) ++ EXACTLY 26 blocks of J's shape `BsJ`: `BatHd.spLoopF_hdF` with
   `BatHd.blkS_bSh` on the loop, count 26 from `w0S_sq` + `SBHs2.jpS_blk` (1091 per block) + `CBHdrJ.flatMap_sq_J`),
   `ropsSE_trace`; the window constants are public: `cIn = (jIncPart (pDS cfg)).sq`, `hdrO = hlS + 2`, `sB = hlS`,
   `sH + 6890 = hlS + (sI - sB)` (`CBOut.zhOut_len`), `(jIncPart (pOS cfg)).sq ≤ gO`; `hd0` (default source lengths
   111/45, met by `SBHs2.d0F`). Satisfiable: `hlS = 40,990 ≥ 6890`; `hcOutSd_SE`'s `sB ≤ sI ≤ hdrO + 9` allows
   `sI ∈ [hlS, hlS + 11]`.

## Plan for the next session

1. **OUT-C side event bound** (item 3): `OpnOS.OutTrueStepF` at S at the window prover `ApSE` (the OUT-C twin of
   `SWTruS.inTrueStepS`: generic OUT-C IO bridge at a generic stage family, `jcspd_outc_trueAt` at `cxS` / family
   `voS cfg`, hops from `SWOpsOS.ropsSE_trace` / `hopsO_SdSE`), then `Pr[XoutSdFE] ≤ ε` from (C) at `ApSE` once the
   reduction lane posts its cut decision (not posted by 13:55Z).
2. **`Pr[XinSdSE]`**: `SWTruS.xinSdS_bound`'s route at `ApSE` (`inTrueStepS` is generic in the prover; needs
   `jcsOpenBndInS` at `ApSE`, the reduction lane's).
3. **`hSide`** (item 4) once J7 / J7b post `xF` and the per-block `XwLS` arguments (asked on the log 13:55Z).

## Session 14

Merged `claude/seal-red` (sred-g80..g84: `PredW`, `OkOApp`, `OpnOutW`, `EpsUnS`, `HcanS`), `claude/seal-j7` (sj7-g80..g84:
`RDHr`, `RDSe2` (vOCSE2), `BatWX`, `BatTwS`), `claude/seal-j7b` (sj7b-g31..g33: `SBLr`, `SBLj`, `SBCl`), `claude/seal-j8`
(sj8-g101..g105); no conflict, no existing Lean file changed.

### Gated

| Commit | Files | Gate | Gate output SHA-256 |
|---|---|---|---|
| `546b2bf22` | `WinSOutE`, `SWFitO` | sj7c-g32 PASSED (AXIOMS OK 1,912 modules / 60,306 decls) | `1674b73909202bb9510a4a03fbbba77825aff0e283b75515f01b04ada4d1f977` |
| `777561dbe` | `SWOutW` | sj7c-g33 PASSED (AXIOMS OK 1,913 / 60,309; NONVACUITY OK 1,180) | `5085a73a2d1e5125f2ffff645773d654f9c99fd6748273f11c07de68df3f4c76` |
| `4daecc2c6` | `SWTruO` | sj7c-g34 PASSED (AXIOMS OK 1,925 / 60,526; NONVACUITY OK 1,192) | `1f5d01c4c9062157a13dba02dec8fe861478f632250ce1bea8bfa36510661cc6` |
| `9ff369039` | `SWBndO` | sj7c-g35 PASSED (AXIOMS OK 1,926 / 60,531; NONVACUITY OK 1,193) | `179acd3796fb108ceb0dc360093d8d52dbc5efd792ce62843bc690a2e80bf264` |

Root imports: `6d84f71ec` (WinSOutE, SWFitO; built in g33), `c60f9f7a6` (SWOutW; built in g34), `91641a467` (SWTruO; built
in g35), and SWBndO's (next gate).

1. **Item 1 done: `hcOutSd_SE`'s window inputs.** `WinSOutE`: WinSOut's OUT-C windows at `ApSE` (`wOutSdSE`, `wOutLkSE`),
   `isOutSd_SE` / `isOutLk_SE` (the `hwd`), `wOutSdSE_okR` / `wOutLkSE_ok` (`WinOK`), `hws_SE` / `hwk_SE` (start
   `hdrO + 8`). `SWFitO`: `hfit` / `hN` are asked at EVERY oracle, but the pass's operations only fit and parse
   well-stepped on traces, so the OUT-C reader is GUARDED: `opsGd` (operations under `FitO` = fit and item count `≤ N`,
   else `[]`), `opsGS := opsGd … (ropsS ·)`; `hfit_GS`, `hnr_GS` (rekey predicate `fun _ => false`), `hN_GS` hold at
   every output; `opsGS_pfx` (a prefix of `ropsS`, so J7's `RDHr.hpfx_SE` still applies); `fitO_trace` (the guard holds
   on traces at `N ≥ hlS + 860 = 41,850`: `w0S_fit`, `hOutS`, `CBOut.out_parse_eq`, `cntO_le` via `RDHr.liftF_pfx_items`);
   `hopsO_GS`. `SWOutW.hcOutSd_SW`: `hcOutSd_SE` with every window input discharged (public premises only).
2. **Item 2 done: `OutTrueStepF` at S** (`SWTruO`, prover-generic so it serves `ApSE` and the vOCSE2 prover):
   `jcspd_outc_trueAtF`, `jio_out_viewT`, `cbOut_trueAtF`, `outTrueStepT`, `outTrueStepS`, `xoutSdF_mem`. Needs the
   verdict below 256 (the header carries it as one byte; `vd_clsHdr`): the bundle's OUT-C side event is taken where the
   verdict is at most 1 (a refused `OutSatVS` gives it).
3. **Item 3, OUT-C half** (`SWBndO`, sj7c-g35): `XoutSdFV` (`XoutSdFE` at S's window
   system, `rH = 38`, `S = 8`, the guarded reader, `verdict ≤ 1`), `xoutSdFV_bound` (`Pr ≤ OpnOutBS.epsOutS … qa` via
   `OpnOutW.jcsOpenBndOutW` at the same prover and reader; constant unchanged), `hcOutSd_SV` (the cover with `XoutSdFV`).
4. **vOCSE2 (J7-rep1)**: my gated `ApSE` pieces state the prover explicitly and need restating at the vOCSE2 prover; all
   mechanical (output unchanged by `RDSe2.vOCSE2_run`, log grows by `vOCSE2_logPfx`). Posted 14:11Z.

## Plan for the next session

1. Restate at the vOCSE2 prover (one generic restatement at any window prover whose run equals `ApSE`'s and whose log
   extends `ApSS`'s): SWInSE, SWOutSE, SWOpsI.hopsA_SE, SWOpsOS, WinSOutE, SWFitO, SWOutW, SWBndO; `hlogE` at vOCSE2
   needs `kO` off the stage tag's leaf/node keys (the reduction lane's).
2. Item 3, IN-C half: `Pr[XinSdSE]` once the reduction lane posts IN-C (C) at `ApSE` (its next item).
3. Item 4, `hSide`: `SWXw.hSide_S_SG` at `xI := XinSdSE`, `xO := XoutSdFV`, `xF k := BatRE.EvFirstAHS …` (J7, posted
   13:55Z), `xL k := CenSrcSJ.XwLS …` (J7b, posted 13:55Z; its `rW`/`r3f`/`rBf`/`rMf`/`V` still bundle parameters), with
   `EpsUnS.epsOutS_units` / `epsInS_units` and the comparison into `sideN·uJ + εS`.

## Session 15

Merged `claude/seal-red` (sred-g86: `OpnOutE2` (ApSE2, apSE2_run/log, hlogE_SE2, kO_offS), `OpnInW` (jcsOpenBndInW,
jcsOpenBndInSE2)) and `claude/seal-j7b` (sj7b-g34: `SBCx`); no conflict, no existing Lean file changed.

### Gated

| Commit | Files | Gate | Gate output SHA-256 |
|---|---|---|---|
| `7b130392e` | `SWGnI`, `SWGnO`, `WinSGnO`, `SWGnW`, `SWGnE` | sj7c-g36 PASSED (AXIOMS OK 1,936 modules; NONVACUITY OK 1,201) | `18fe261197b93b382840e4402fcd3382d42ac8c3f0daf52f7898bc127ca4a6e8` |
| `13064ca6a` | `SWLkG` | sj7c-g37 PASSED (AXIOMS OK 1,937; NONVACUITY OK 1,202) | `6f6ebbdbacf3e0c6bb8b3d096694a844b8eb9b86cf4e715343379120fc1341a7` |
| `8e674a18b` | `SWSdS` | sj7c-g38 PASSED (AXIOMS OK 1,938; NONVACUITY OK 1,203) | `cc65fc26245fa5a3344fc8150ec97d8837dc53d51a2fb7eb99405869df79bdfb` |

Root imports: `68ebd415c` (SWGn*, built in g37), `b1fd182fa` (SWLkG; built in g38), SWSdS's (next gate).

1. **Item 1 (ruling J7-rep1, generic restatement).** The `ApSE` pieces are restated ONCE at a window prover
   `Ap : OC (QB Lq) Dig OutS` with prover facts `hAl` (log = `ApSS`'s ++ V), `hAr` (run = `ApSE`'s), `hAk` (`hAl` with
   `KeyOff` tail): `SWGnI` (IN-C: `hX_XfG`, transfers, `lkInG`, `XinSdG`, `hcInSd_G`, `hopsA_G`, `inTrueStepG`,
   `xinSdG_bound`), `SWGnO` (`lkOutG`, `XoutSdFG`, `hcOutSd_G`), `WinSGnO` (windows `wOutSdG`/`wOutLkG`, `isOut*_G`,
   `WinOK`), `SWGnW` (`hcOutSd_SWG`, `XoutSdFVG`, `xoutSdFVG_bound`, `hcOutSd_SVG`); instances `SWGnE` (`hAl_SE`,
   `hAl_SE2`, `hAr_SE2`, `hAk_SE`, `hAk_SE2`).
2. **Item 3, IN-C half**: `SWGnE.xinSdSE_bound` / `xinSdSE2_bound` (`Pr[XinSdG … ApSE(2) …] ≤ epsInS … qa` at the IN-C
   reader `gOps … (opsIS M cIn)`); OUT-C at `ApSE2`: `SWGnE.xoutSdFVE2_bound`.
3. **Item 2, `hcOutLk` at `opsGS`** (`SWLkG.hcOutLk_SWG`): `SWOutLS.hcOutLk_S` asked the operations' split at EVERY
   oracle, which the guarded reader lacks off traces; the bundle's field is conditioned on `RunAcc`, so the split is
   taken on the accepted run's trace. `Xw (.inl .outLk)` empty.
4. **Item 4, `hSide` at S** (`SWSdS`, sj7c-g38): `hSide_units` (exact unit sum), `xFS`/`xLS` (per-block
   `EvFirstAHS` / `XwLS`), `xFS_units`, `xLS_units`, `hSide_SS`, `hSide_SE2` (xI/xO at `ApSE2`): allowance
   `sideN·uJ + (sQ3·qa + sF3)·uJ`, `sQ3 = 8,913,632`, `sF3 = 297,543,202` (SideFitS3.fixS3_final, about `2^-95.20`).
   Per-block parameters stay bundle parameters (J7: `BatSF.FstBatS`'s `(b4 k).A`, `aRoot`/`hRoot`, `firstVJS`; J7b:
   `XwLS`'s roots and replay), each needing `(A.bind V).Bounded T`, `T ≤ qa + 2^63`.

## Session 16

Merged at start: `claude/seal-red` @ `2f57a3f9c` (BatHdS, FinSUV, PreWG), `claude/seal-j7b` @ `9c0e9664d` (SBX*); later
`claude/seal-j7` @ `2798d6288` (BatPin sj7-g88, RDOc) and `claude/seal-j7b` @ `82d7ceda0` (SBVl sj7b-g36, RootFS). No
conflict; no existing Lean file changed.

### Gated

| Commit | Files | Gate | Gate output SHA-256 |
|---|---|---|---|
| `248b407c2` | `SWIo4`, `SWIoS` | sj7c-g39 PASSED (AXIOMS OK 1,961 modules / 60,887 decls; NONVACUITY OK 1,228) | `5c8451b8b68b7d5c326b28c8ed16d5fe82c1dee0016c3c52638c693bf4e730bc` |
| `eaf4d4c12` | `SWSdP` | sj7c-g41 PASSED (AXIOMS OK 1,971 modules / 61,096 decls; NONVACUITY OK 1,238; also built root `451fb0c69`; sj7c-g40 passed on the same tree before a doc-only fix) | `e0b18354e48e69c6e434d57752c91fa918e1780626441a5096290bc26f9754fd` |

Root imports: `451fb0c69` (SWIo4, SWIoS; built in sj7c-g40/g41), `SWSdP`'s (next gate).

1. **Ruling J7-io1 (a), the log-read IO schedule** (`SWIo4` generic, `SWIoS` at S). `SBIf.hcIO_SS`'s `hw` was at
   `ioSchS … k G` (endpoint planes at `G`'s fourth cut): no fixed window meets it for every `G`. The window's
   sub-protocols are now `SWIo4.ioSq4 := [21, 22].map (FourCut.Def.defSqJ4 … (ioPhi4 …) (fun _ => 1))`: each state reads
   the fourth cut and J's root bytes off its own log and header (entry `jpos`), as `blockSchedXR4` does. Generic:
   `defJ4_win`, `defJ4_event` (twin of `WinSq.defJ_event`), `cbDef4_ev` (twin of `CBKind.cbDef_ev`), `ioDefSchedJ_at4`
   (rfl), `cbIO_coverG4` (twin of `SBRk.cbIO_coverG`, extra `hjpos : jpos < pr.hdrLen`). At S: `ioSqS` (`jpos = 9`,
   endpoint planes `bInS`/`bOutS` as functions of the cut), window inputs `ioSqS_rbr`, `ioSqS_stab` (frozen at
   `hdrLen + 11` entries), `cbIO_coverS4`, **`hcIO_SS4`** (`hcIO_SS` with `hw : ∀ k, IsBUWinRB … 1 (fun _ => sqAt U
   (ioSqS … k) (Ap.bind (ret ∘ fk k))) …`, no oracle). Posted 15:01Z.
2. **`hSide_SE2`'s public premises** (`SWSdP.hSide_SE2P`): at `kO := cfg.P₀.blockKey`, `cIn := |IN-C|.sq`,
   `gO := |OUT-C|.sq` (708), `M = NI := 612`, `nO := 7`, `NO := hlS + 860`: `hv` (PfVS.hvIS), `hcan` (HcanS.hcanS), `hkey`
   (BatWX.hkeyS), `hkO` (OpnOutE2.kO_offS), `hcIn`, `hgO`, `h64c` (`h64cS`), `hM`, `hNI`, `h6`, `hNO`, `hqI`/`hqO` (from
   `qa < 2^100`), `hhf` (from `hp`) discharged. Left: `hp`, `hs`, `hL` (all three hold at the concrete
   `DeployedV2Inst.jDeployedConfigS R`: `hpS_deployed`), `hd0` (`d0S_len`), `hW`/`hW64` (`WinSWf.hWf_S`/`hW64_S` at
   `0 < m2`, `0 < wB`, positive `lat`, all `≤ 2^64`), the field facts, the adversary's budget.
3. **Per-block pins at the shared `T := BatPin.TS qa = qa + 2^63`** (`SWSdP.hSide_SE2B`): first rung at J7's `BatPin`
   (`absOfS`, `GfS` lanes 36/42, `AfS`, `rAS`, `rHS`, `VfS`; `pinF_bounded`), later rungs at J7b's `SBVl` (`AfS`, `rWB`,
   `r3fB`, `rBfB`, `rMfB`, `VB laterV2` at `laterV2`'s shapes, `hLwS`; **`pinL_bounded`**: `qa + qPreS + nVL ≤ qa +
   2^63`), tags `(cfg.pubAt sJ0).tags`. `hSide` at S is now unconditional beyond the public facts above and
   `P0.Bounded qa`, `A.Bounded qa`, `qa < 2^100`. Constant unchanged (`sideN·uJ + (sQ3·qa + sF3)·uJ`).

No finding this session. No premise carries a conclusion.

## Plan for the next session

1. Check J7's IO twin window against `hcIO_SS4`'s `hw` when posted (its `St` must be `ioSqS`'s, stability by
   `ioSqS_stab`, rounds by `ioSqS_rbr`).
2. Check that the cover side (J7's `FstBatS`, J7b's later cover) uses the SAME pins as `hSide_SE2B` (tags, `absOfS`,
   `AfS` with `decOutS`, `VB laterV2`), and that `P0` is the bundle's prover (`aProj s0 A`).
3. Remaining premises of `hcOutLk_SWG` / `hcInSd_G` satisfiable at an accepting run.

## Session 17

Merged at start: `claude/seal-red` @ `9ad2518c4` (NoTrG), `claude/seal-j7b` @ `9bd2e4b5e` (SBHrC, SBXr), `claude/seal-j7`
@ `b86cdad00` (RDTw), `claude/seal-j8` @ `893661352` (FreshSlotJ); later `claude/seal-red` @ `d8b84b0d2` (NoTrK/S/P,
with j7 @ `d44b21d70`: RDPa, BatIo; j7b: SBXz, SBRz, SBRb). Root-import conflicts only (kept both sides, no duplicate);
no existing Lean file changed.

### Gated

| Commit | Files | Gate | Gate output SHA-256 |
|---|---|---|---|
| `aeb5ee051` | `WinSGnI`, `SWDryO`, `SWDry` | sj7c-g42 PASSED (2,063 source modules; AXIOMS OK 1,981; NONVACUITY OK 1,246; also built root `261f18434`) | `73f30fe1da7bbcb9c3287cfb679802ef9fedce7429658b005a67002fac5f329f` |

Root import: `9b32f6031` (WinSGnI, SWDryO, SWDry; built in sj7c-g43 on the merged tree).

1. **Item 1, the integration dry run.** `SWDryO.J7OthS`: `BundleSG.J7DataTQS`'s fields minus this lane's eight, the
   window-system data as parameters (declarations copied verbatim). `SWDry.vdDry`: a `J7DataTQS` at the FINAL
   INSTANCE (`vOC := vOCSE2` at `decOutS`, `kO := cfg.P₀.blockKey`, prover `ApSE2`, `π := piB K`, `ix := jcIxJ`,
   `ev := jcsEv`, `X := XfS … (PreOCS kc)`, `InSatA`, `OutSatVS`, `εS := (sQ3·qa + sF3)·uJ`; window system
   `Rm := fun _ => false`, `KsT`, `offS`, `WfS (cInS) (gOS) …`, `JRootT`, `stT`, `Wd := HdisJ.wdB gS gB hi`) from `O`
   and `lkIn := lkInG … ApSE2`, `lkOut := lkOutG … ApSE2`, `Xw := XwFin` (`hSide_SE2B`'s family, `P0 := aProj s0 A`),
   `hSide := hSide_SE2B`, `hcInLk := WinSGnI.hcInLk_G`, `hcInSd := SWGnI.hcInSd_G`, `hcOutLk := SWLkG.hcOutLk_SWG`,
   `hcOutSd := SWGnW.hcOutSd_SVG` (all at `ApSE2` via `hAl_SE2` / `hAr_SE2`; `wdB` vs `wdJT` by `evWin_bndW`).
   **`dry_badSUV`**: `FinSUV.badSUV_leS` at `vd := vdDry …` TYPE-CHECKS (axioms propext, choice, Quot.sound).
   `WinSGnI`: `WinSIn`'s IN-C windows at a generic prover (`wInSdG`, `wInLkG`, `isInSd_G`, `isInLk_G`, `wInSdG_ok`,
   `wInLkG_ok`) and `hcInLk_G`.
2. **Item 2.** `gSS gc` / `gSS_pins` (the four stage-component pins hold together for any census component),
   `pubSatS` (hPV, hVV, hEF, hPv at `jDeployedConfigS jZeroRun`); every other premise of `hcInSd_G` / `hcOutLk_SWG`
   is discharged inside `vdDry` (`hAl_SE2`, `hAr_SE2`, `HcanS.hcanS`, `offS_key`, `h64cS`, `hopsA_G`, `hsqA_SE`,
   `isInSd_G`), or by `SWSdP.hpS_deployed` / `d0S_len`.
3. **Mismatches (posted 15:29Z; no constant moves; not FOR VICTOR).**
   * M1 (J7b / coordinator): `SBVa.vdSS3wS`, `J7WinSS`, `SBVw.vdSS3w`, `SBVdS.vdS3` fix `vOC := vOCS` (`hX` and
     `hcsIOS`'s `hlogA` at `P.bind vOCS`): `vd := vdSS3wS` does not type at the ruled `vOC := vOCSE2`.
   * M2 (this lane): `SWIoS.hcIO_SS4` (like `SBIf.hcIO_SS`) asks `hlog : (bSS k).A log = Ap log`; at `ApSE2` the log
     is `ApSS`'s ++ V with V nonempty, so `hlog` is UNSATISFIABLE at the final instance. Used twice in
     `SWIo4.cbIO_coverG4`: `cbDefF_mv` (equal logs) and `hc4` (`cutO` at the run's log). `hrun` holds at `ApSE2`
     with `fk k := fOutT o0 k` (`outE` keeps `.1.1.1`).
   * M3 (J7): the family's `gS` must be `SWDry.gSS gc` (all four stage windows at `ApSE2`).
   * M4 (J7): `hcFirst` must conclude `Xw (.inr (k, .first))` = `XwFin`'s `xFS` at BatPin's pins and
     `P0 = aProj s0 A`; BatPin's objects are those. Reader, OutSat, `T := TS qa` and `kO` agree.
4. **Item 3**: J7's `BatIo.hwIO_BJ` (sj7-g91) is posted as `hcIO_SS4`'s `hw` verbatim (window `wIOS` at
   `ioSqS`, stability `ioSqS_stab0`, rounds via `wIO1_ok`); not re-instantiated here, because M2 blocks `hcIO_SS4` at
   `ApSE2` anyway. J7b's later cover uses SBVl's objects (its 14:58Z note), the same as `hSide_SE2B`.

No premise carries a conclusion. No finding for Victor.

## Plan for the next session

1. **M2**: restate `hcIO_SS4` at a window prover whose log EXTENDS the block prover's (`hAl`-style): a prefix twin
   of `cbDefF_mv` (the define event reads cuts absorbed in the prefix) and of `hc4` (`cutO` stable under extension
   once the root `jr` is in the prefix, as `SWInSE.jcXW_ext`); then instantiate with J7's `hwIO_BJ` at `ApSE2`.
2. Re-run the dry run when J7b restates `vdSS3wS` at `vOCSE2` (M1), and when J7 posts `hcFirst` at S (M4).

### Session 17, continued (coordinator rulings 15:29:50Z: M1 and M2 are this lane's; M2 first)

sj7c-g43 PASSED on the merged tree (2,071 source modules; AXIOMS OK 1,989; NONVACUITY OK 1,254; out SHA-256
`afbcccebf8d95b38f85ac353a73dd6c43d9d8325546cc7455e5761b00b5069f4`; built root `9b32f6031`).

| Commit | Files | Gate | Gate output SHA-256 |
|---|---|---|---|
| `dfce0a261` (root `7e00ea2d4`) | `SWIoP` | sj7c-g44 PASSED (2,072 source modules; AXIOMS OK 1,990; NONVACUITY OK 1,255) | `db242ad0441b717266e1c4f98a28ecef1938cfea34c263e5442ef05421a31010` |

**M2, generic part** (`SWIoP`): `RtAbs absOf Lg rt` (each root the core shows is absorbed in `Lg`), `cutO_ext`,
`cuts3_ext` (`cutAt_append`), `evDefF_ext` (twin of `cbDefF_mv` for an EXTENDED log), **`cbIO_coverG4P`**
(`cbIO_coverG4` with `hlog : Ap log = bi.A log ++ V` and the absorption facts `hRt` (block core's three roots) and
`hJr` (J's root at `jpos`) in the block prover's log). A bare prefix premise is NOT enough: a cut at a root that the
shorter log never absorbs is the whole log and moves under extension (the NV failure control); so `hRt`, `hJr` are
needed, facts of the verifier's own run.

## Plan for the next session (replaces the one above)

1. **M2 at S**: `hRt`, `hJr` on accepted runs at block `k`'s prover `(P.bind vOCS).bind (ret ∘ fOutT o0 k)` (the
   pass replays block `k`'s header, absorbing the core's `aRoot`, `maskRoot`, `hRoot` and J's root at entry `9`;
   route of `SWInSE.vOCS_rootMem` per block, from the accepted trace); then `SWIoS.hcIO_SS4`'s twin through
   `cbIO_coverS4`'s twin to `cbIO_coverG4P` at `Ap := ApSE2` (`hlog` from `hAl_SE2`, `V` from it; `hrun` with
   `fk k := fOutT o0 k`, `outE` keeps `.1.1.1`); post for J7 (BatIo re-check).
2. **M1**: an SW* twin of `SBVa.vdSS3wS` / `J7WinSS` at `vOC := vOCSE2` (runs by `vOCSE2_run`, logs by prefix,
   every log-equality premise (`hcsIOS`'s `hlogA`, …) a prefix premise, the same absorption facts); J7b reviews.
3. Re-run the dry run with the M1 twin and J7's `hcFirst` at S.

## Session 18

Merged at start: `claude/seal-j7b` @ `71c0a40e8` (SBNs), `claude/seal-j8` @ `e92e6fb18` (FreshOpenJ, FreshIncJ,
FreshIncSJ, FreshBlkSlotJ). Root-import conflicts only (kept both sides, no duplicate); no existing Lean file changed.

### Gated

| Commit | Files | Gate | Gate output SHA-256 |
|---|---|---|---|
| `7a63336a0` (root `b5944e37c`) | `SWRtA`, `SWRtS`, `SWIoE` | sj7c-g45 PASSED (2,080 source modules; AXIOMS OK 1,998; NONVACUITY OK; also built root `7e00ea2d4`) | `d1db967790b9d673ce3bff82dfb5ff62b2103c9544573addd9b12a528e125808` |

1. **M2 at S (done, no finding).** `SWRtA` (generic): `JoK` (a collected `JOut` is the default, or a decoded frame's
   core whose block computation, from a transcript under the run key, has its log in the pass's), `spStepT_jo`,
   `spLoopT_jo`, `inPre_casesK`, **`vSingOCT_jo`**; `jcBlkOCT_key`, `jcBlkOCT_preSub`, **`jOpsOC_absMem`**,
   **`jcBlkOCT_rtAbs`** (cap `≥ 16` = `|jRootOps|`: the three core roots are absorbed). `SWRtS` (at S): `nBS_16`,
   `vOCS_jo`, **`hRt_S`** (the default `JOut` is excluded on accepted runs: the replay gives it operations, `h0` says
   the default has none), **`hJr_S`** (`opAbs_preOpsG` + `vOCS_rootMem`). `SWIoE`: `cbIO_coverSE` (through
   `cbIO_coverG4P`), **`hcIO_SE`** (the restated field: `hcIO_SS4` with `hlog` a PREFIX premise; `hRt`, `hJr`
   discharged inside, no new premise), **`hrun_SE2`**, **`hlog_SE2`**, **`hcIO_SE2F`** (the field at `ApSE2`,
   `P := aProj s0 A`, `fk k := fOutT o0 k`, both discharged). Hazard met: `SBIO.hopsA_of_replays` with an
   explicitly typed trace timed out at whnf (the trace from `accept_trace` on the `aF`-unfolded run differs from the
   replay's by beta); `rw [hrep]` then `exact SBIO.opAbs_preOpsG _ _ _ _ _` is instant.
2. **M1 (gated in sj7c-g46, see below).** `SWVdE`: the proofs of `SBVdS.vdS3`, `SBVw.vdSS3w`, `SBVa.J7WinSS`/`DSS`/
   `vdSS3wS` never read the window pass: `hBr` (`hBrS`), `hcsIO` (`hcsIOS`) and `hX` read the block provers and the
   RECORDING pass `vOCS`; `hcsIOS`'s `hlogA` equates the block provers' log with `P.bind vOCS`'s (`b4SSw_log`, by
   definition), not with the window prover's. So the twins take `vOC` as a parameter with the same proofs:
   **`vdS3E`**, **`vdSS3wE`**, **`J7WinSE`**, **`DSSE`**, **`vdSS3wSE`**, and **`vdSS3wSE2`** (at `vOCSE2`);
   **`hX_fin`** (`hX` holds at the final `X := XfS … (PreOCS kc)`, `P := aProj s0 A`, `xJ := xJB …`: `SBX.hX_XfS`).
   No log-equality premise against a prover log remains; no prefix premise was needed for M1.

| Commit | Files | Gate | Gate output SHA-256 |
|---|---|---|---|
| `58f7ef1f5` (root `b06560673`) | `SWVdE` | sj7c-g46 PASSED (2,081 source modules; AXIOMS OK 1,999; NONVACUITY OK 1,264; also built root `b5944e37c`) | `fad7291f1d4188fca9988e48b3cd32d66e7e062e751d0cd277320077e6d8a0f8` |

No premise carries a conclusion. No finding for Victor. Item 3 not started: J7's "HCFIRST AT S READY" is not posted
(15:56Z: `BatHcS.hcFirst_SGL` gated, M4's `X0 := xFS` pending).

## Plan for the next session

1. **Item 2b** (coordinator, before the dry-run re-run): the 26 tower records' `hpar` / `hfit` at the tower rule, in a
   new SW* file (twin of J7's `RDTw.vOCS_towLen`, at every adversarial oracle; `hfit` from the tower code's length
   checks, the base rung's width check first; `hpar` including a refused rung's recorded prefix), reusing
   `RDPa.hpar_S`, `RDPb.hfit_SR` pieces (`opsE_fitS`, `rtPart_fitD`, `vSingOCF_fitP`, `spLoopF_fitP`; merge J7 first,
   `RDPb` was not on this branch); together they give `RepSRoot`'s `(hpar, hfit)`. FINDING if a rung can record an op
   that does not fit at some oracle.
2. **Item 3**: re-run the dry run with `vd := SWVdE.vdSS3wSE2 W (hX_fin …) …` (build `W : J7WinSE … vOCSE2` from
   `SWDryO.J7OthS`-style other fields plus this lane's eight, `hcIO` from `SWIoE.hcIO_SE2F`, adapted to the field's
   extra `FreshHitQ`/`NoCollL` hypotheses), and with J7's `hcFirst` at S once "J7 HCFIRST AT S READY" is posted;
   switch the prediction event to `PredWR'` when gated.

## Session 19

Merged at start: `claude/seal-red` @ `0736bc7e5`, `claude/seal-j7b` @ `c636a2bf6` (SBUz, SBCz: co), `claude/seal-j7` @
`a6d10da25` (BatGL, BatHcS). Root-import conflict only (kept both sides, no duplicate); no existing Lean file changed.

### Gated

| Commit | Files | Gate | Gate output SHA-256 |
|---|---|---|---|
| `b4025b7a4` (root `908a842bf`) | `SWVdF` | sj7c-g47 PASSED (2,096 source modules; AXIOMS OK 2,012; NONVACUITY OK 1,279; also built root `b06560673`) | `fcedc03947776951a4558889f91f07ccd3a74d8148b3327be785b3c3ca3e82ca` |
| `d885848dd` (root `8162352f9`) | `SWTwA`, `SWTwB`, `SWTwS` | sj7c-g48 PASSED (2,099 source modules; AXIOMS OK 2,017; NONVACUITY OK 1,282; also built root `908a842bf`) | `ce108fb2167234f255870a5f6a5dc0b75344e688ec55d8e11c2542006ea02753` |

1. **Item 0 (`hlogA` at the final instance): no finding.** `hlogA` is not a premise of `vdSS3wSE2`: `SWVdE.vdSS3wE`
   discharges it inside by `SBLs.b4SSw_log` (definition of `b4SSw`), with `hrun` (`b4SSw_run`), `hjp`/`hhl`/`hjpos`
   (`rfl`) and `hcs` (`jcCsAHR`). It equates the block provers' log with the RECORDING pass's, never with `ApSE2`'s.
   `SWVdF`: **`hlogA_fin`**, **`hrun_fin`** (at `P := aProj s0 A`, every oracle, no hypothesis); **`vdFin`**
   (`vdSS3wSE2` at the final instance with `hX := hX_fin`: what remains is `W : J7WinSE … vOCSE2` and the six window
   fields); **`statSatF`** (`∃ R, ShieldU1Run R ∧ R.Valid ∧ ∀ Lq ≥ 2^20`, `hhf`, `hs`, `hL`, `h64`, `hL2` together at
   `jDeployedConfigS R`).
2. **Item 2b (the 26 tower records' `hpar`/`hfit` at every oracle): no finding.** `SWTwA` (run shapes `ShR`/`PfxR`,
   `stpOK_of_pfxR`, twin combinators `FullR`/`OkR`, `idx_rec`: the index loop records ONE run of `idxN n n`
   squeezes; `draws_rec`: with zero draws allowed, the label absorb then ONE run of `1 + 2·|gens|`), `SWTwB`
   (`okR_first`, `okR_replay`, `okR_base`, `okR_later`; `|gens| = checks` from the column loops' lengths and the cols
   guard; batches keep `allowZero = true`; `pr_term`, `pr_blk`, `vOCJsTG_pr`), `SWTwS` (`rsS = twS 7 69 551 (rsLat
   laterV2)`, `vOCS_towShape`, **`hparT_S`**, **`hfitT_S`**, **`hparT_SE2`**, **`hfitT_SE2`**; public premise
   `cIn + 28366 + gO + 2866 < 2^64`). A refused guard or primitive stops between two runs at every oracle.

No premise carries a conclusion. No finding for Victor. Constant unchanged.

| Commit | Files | Gate | Gate output SHA-256 |
|---|---|---|---|
| `df0f93777` (root `73927ec59`) | `SWDryW`, `SWCenZ`, `SWDry2` | sj7c-g49 PASSED (2,102 source modules; AXIOMS OK 2,020; NONVACUITY OK 1,285; also built root `8162352f9`) | `fe66ef7e13ef09d9712e95dae52b0cc6abd423bb444bec32061b99b1b1353d67` |

3. **Item 2, the dry-run re-run: `FinSUV.badSUV_leS` type-checks at the window-pass bundle.** `SWDryW.J7OthW`
   (`SBVa.J7WinS` minus this lane's eight, window system as parameters, `hcFirst` kept); `SWCenZ.cenSU_leZ`
   (`cenSU_le2` for `co := SBCz.J7CenOpZ`, `1 ≤ q`, constant unchanged); `SWDry2.toWinF` (`J7WinSE … vOCSE2` from `O`
   and the eight), **`dry2_badSUV`** (a def whose type is the theorem: `vd := vdFin … (toWinF …)` with `hcIO :=
   hcIO_SE2F`, `hCen := cenSU_leZ … co`; `hPb` (`rfl` at `b4SSw`), `hX`, `hRw`, `hk'` discharged). Public premises
   jointly satisfiable at `R := jZeroRun`. Punch list and open mismatches (M4; J7b-hd1; the five other window fields
   at `ApSE2`; the tower-rule pin `kr = 7, m2 = 69, wB = 551, lat = rsLat laterV2`) posted 16:38Z.

## Plan for the next session

1. Re-check `dry2_badSUV` when J7 posts "J7 HCFIRST AT S READY" (M4) and J7b restates co's `hFCen` (J7b-hd1) and the
   five window fields at `ApSE2`; replace the matching binders.
2. Pin `kr m2 wB lat` in the dry run to `7, 69, 551, rsLat laterV2` (then `hW`, `hW64` from `WinSWf.hWf_S`/`hW64_S`).

## Session 20

Merged at start: `claude/seal-j7` @ `a51fff31e` (contains `claude/seal-red` @ `c8b761189`, `claude/seal-j7b` @
`bccfea662`, `claude/seal-j8`); root-import conflicts none; no existing Lean file changed.

### Gated

| Commit | Files | Gate | Gate output SHA-256 |
|---|---|---|---|
| `74c211460` (root `214cf9a0a`) | `SWDry3`, `SWOthP`, `SWRepS` | sj7c-g51 PASSED (2,131 source modules; 2,049 in the axioms scope, AXIOMS OK; NONVACUITY OK 1,314) | `219443c2ac4caa965203284b3174332bd5ead9e3835c7fc77d9e43366967929b` |

1. **Item 1 (the tower-rule pin in the dry run): done.** `SWDry3`: `rsLat_pos`, `rsLat_le` (decided on `laterV2`),
   **`hW_S`**, **`hW64_S`** (`WinSWf.hWf_S` / `hW64_S` at `7, 69, 551, rsLat laterV2`, every `cIn`, `gO`),
   **`dry3_badSUV`** (`dry2_badSUV` with `kr m2 wB lat` pinned, `hW`, `hW64` discharged).
2. **Item 2 (O's `hR_hd` … `hrep` at S): seven of the eight done; `hposN` open.** `SWOthP`: `J7OthP` (J7OthW minus
   the listings `ℓ hR_hd hT_hd hA_hd hP_hd`, now parameters, and minus `hpfx hℓr hposN hrep`), `J7OthP.toW`.
   `SWRepS`: **`othS`** (`J7OthW` at S's objects: `vOCSE2 … NRS kO NRS towerDom anchorDom planDom`,
   `Adv := aProj s0 A`, `stT`/`KsT`, the pinned rule, `Wd := wdB gS gB hiSJ`, `chs := chsW Wd`; listings
   `hRSE2`/`hTSE2`/`[]`/`[]`, `ℓ := NRS`; `hℓr := hlr_SE2`, `hrep := hrep_SE2` (starts by `rfl`, `ℓ ≤ nE`, `ℓ ≤ nT`
   with equality), `hpfx := hpfx_SE2` (root map `O'.hroot`)); **`dry4_badSUV`** (`dry3` at `nE = nT := NRS`, the
   three domains, `chs := chsW …`, `O := othS …`). Named inputs of `othS`: root pins `O'.cR = .run`, `.cT = .tower`,
   `.cA = .anchor`, `.cP = .plan` (J7's values, `BatWS.hroot_WS`); the windows' head facts `hS hSi hB hBi hBT` (at
   `vOCSE … NRS`, the run heads `runHd … (ropsS …)`, within `NRS` items; tower kinds below `hTSE2`); `hposN` at the
   four roots.

No premise carries a conclusion. No finding. Constant unchanged.

## Plan for the next session

1. **`hposN` at S** (`PosN 56` of `vOCSE2`'s log after the adversary's, listing `repJ .run .tower .anchor .plan
   (hRSE2 G) (hTSE2 G) [] []`): split the log `vOCS ++ (run replay ++ opsE) ++ repL` (`RDSe2.vOCSE2_log`,
   `SWPassE.vOCSE_log`); `vOCS`'s part by `RepSRoot.root_passT` (needs `hBlk`: each block's tower / anchor / plan
   transcripts' queries RepAt the tower listing or not chain links; hpar/hfit from `RDPa.hpar_S`, `RDPb.hfit_SR`,
   `SWTwS.hparT_SE2`, `hfitT_SE2`); the listing mismatch `hdsRA` (root_passT) vs `hRSE2` (`trI NRS (runHd … ropsS)`)
   to bridge (both are the run heads of the same operations; `RDLn.vOCS_opsELenS` keeps the cut from biting); the
   replays RepAt their own listings (`rootQ_replay` gives membership, PosOK needs the step order too).
2. **Item 3**: the five window fields at `ApSE2` / `vOCSE2` from J7b's `SBLwG.hcLater_jBSPG` and the SBFm / SBIc /
   SBFl providers at `wdB gS (BatWB.gBJS …) hiSJ` (J7's `hwM_BJ`, `hwLk_BJ`, `hwSc_BJ`, `hwRel_BJ`).
3. **Item 4**: block D data `RD RmB msX e2` + `hlin`.
4. Reuse check for `hposN`: the reduction lane's `PosBlkS` / `PosCh` per-block accounts (route (3)) count only the
   run key; ours (`forestJ` at `KsT`) also lists the `K_open` chains, so block tower queries need RepAt witnesses at
   `(cT, hTSE2 G k)`.
5. `hpfx`'s window-head facts at J7's pinned `gS = gSS`, `gB = gBJS` (ask J7 whether its window analysis gives them).

## Session 21

Merged at start: `claude/seal-j7b` @ `6ea584e46` (SBPq, SBCz2, SBCoT, SBCzS); no conflict; no existing Lean file changed.
`claude/seal-red`, `claude/seal-j7`, `claude/seal-j8`: nothing new.

**FINDING J7c-pos1 (against this lane's own gated `SWRepS.othS`, posted 16:58Z; coordinator ruling: option (a)
accepted, (b) declined, constant unchanged).** `othS`'s listings `hA_hd = hP_hd := []` make `hposN` unsatisfiable at
any run whose blocks reach the bind: S's block config is `jCfgV2 (cfg.pubAt sJ).blockKey ..`, so `kOpen = kO`
(`KeyTailS.pubAt_blockKey`); the terminal part (`TwTerm` lines 90-91) asks the anchor's three absorbs
(`TermPos.anchorOps key r.1`) and the plan's three (`TermPos.ctxOps cfg.later r.2.1`) under `some kO ∈ KsT`: forest
links of the roots `cA` / `cP` that no listed chain covers; 26 x 6 = 156 > 56. `RepJ.hBR_repJ` (no window rooted at
`cA` / `cP`) confirms that listing them does not move the forest charge.

### Gated

| Commit | Files | Gate | Gate output SHA-256 |
|---|---|---|---|
| `b441fef6d` (root `59e88db7e`) | `SWPosR` | sj7c-g52 PASSED (2,136 source modules; AXIOMS OK 2,052 / 62,874; NONVACUITY OK 1,319; also built root `214cf9a0a`) | `56f861dab926ab859ee487fc0a5078eefb84ff603f01d9db9c97dddb0eb07c49` |

1. **Item 1, fix-independent parts of `hposN` at S: done.** `SWPosR`: `ExtL`, **`repAt_ext`**, **`posOK_ext`**,
   **`posN_ext`** (the bridge from the recording pass's own run listing `hdsRA` to `hRSE2`: RepAt transfers along an
   item-prefix extension of a listed chain of the same root), **`posN_append`**; on J's forest **`rep1_posN`**,
   **`repL_posN`**, **`pfx_trI_runHd`** (parse + fit + `|ops| ≤ ℓ` give the items of every prefix inside the cut
   heads); at the final pass **`ropsS_SE2`**, **`repE_posN`** (run replay `PosN 0` at `(cR, hRSE2 G) ∈ rep`),
   **`towR_posN`** (tower records `PosN 0` at `(cT, hTSE2 G k) ∈ rep`; the anchor/plan starts at ANY listed chain of
   their roots, so independent of the anchor/plan listing choice), **`hposN_red`** (`PosN n` of `vOCSE2`'s log after
   `P` from `PosN n` of `vOCS`'s log and the two replay parts). Premises: parse/fit/length of the run and tower
   records (S: `RDPa.hpar_S`, `RDPb.hfit_SR`, `RDOc.vOCS_opsELenS`, `SWTwS.hparT_SE2`, `hfitT_SE2`; the tower records'
   length `≤ NRS` still to cite or prove), starts (`stT`, `rfl`), memberships (`repJ_mem*`).

## Plan for the next session

1. **The anchor/plan listings (ruling (a)).** Design note found this session: `RepSRoot.root_passT`'s `hBlk` is
   quantified over EVERY `(P, j, fr, t, pre)` meeting `AtP` and the listing prefix, so a per-block anchor listing
   indexed by block can only be matched if the block's bind end is an actual one (label-uniqueness over the run's
   operations). Use instead `RepSRun.vSingOCR_trp` directly (its `hB` is PATH-PINNED: the block runs from the pass's
   own state `sA H .. x j`, on `VSingG.PathF`), i.e. a twin of `RepSRoot.root_trpR` with the path-pinned block
   premise. Then `hA_hd G j` / `hP_hd G j` := `liftF (some kO) (opItems 0 (anchorOps key r1_j))` /
   `liftF .. (ctxOps laterV2 child_j)`, read either from the recording twin's output (ruling) or defined directly
   from `sA G .. j` and the frame decoder at `G` (same listing, maybe less code: raise with the coordinator).
2. `othS2` / `dry5_badSUV`: `othS` at those listings; `hrep` for the anchor/plan chains from the recording pass's own
   log; `hpfx` unchanged (no window at `cA` / `cP`).
3. `hBlk` at S on the path: `PosBlkS` for the run-key part, `TermPos.jcTermOCH_posOK` for anchor/plan (its `hpfxA`,
   `hplan`), the tower chain's `TailPos` at `(cT, hTSE2 G j)`.
4. Then the five window fields and block D data (session-20 plan items 2-3).

## Session 22

Merged at start: `claude/seal-red` @ `4fc6ce8c6` (contains `claude/seal-j7` @ `2d219162d` and `claude/seal-j8` @
`5ec13058a`; NoTrB, RedSl, RedSt, BatPr, SiteAtJ); no conflict; no existing Lean file changed. `claude/seal-j7b`: nothing
new.

### Gated

| Commit | Files | Gate | Gate output SHA-256 |
|---|---|---|---|
| `c984a6358` (root `9b2bcb608`) | `SWTmG`, `SWTrpP` | sj7c-g53 PASSED (AXIOMS OK, NONVACUITY OK; also built root `59e88db7e`) | `bd8ce7e9cd2caa78e2c0dd45246fe54748d9cf6de227d1110f8d407697e9360f` |
| `5fc4ad105` (root `cb54a556b`) | `SWAnL` | sj7c-g54 PASSED (AXIOMS OK 2,063 / 63,075; NONVACUITY OK 1,330; also built root `9b2bcb608`) | `b8728f22e0afd1b2f16dcdd07145153dbc9015409f63fad214d3d7f73030dd31` |

1. **Item 1, the path-pinned twin: done.** `SWTrpP.root_trpRP`: `RepSRoot.root_trpR` with `hBlk` asked only at the
   pass's own states (`x1A … = some x`, block `j`'s `VSingG.PathF` at `sA H … x j`, `AtP` there, the block's items
   inside the run listing), returning `AtP ∧ Aq j`; post-condition `RootQ ∧ FnP` (every block that ran has `Aq`).
   `Aq` is a free monotone per-block fact: at S it will carry the block's anchor/plan chain queries into the log
   (`hrep`). Extra premise `hne` (a block's value operations are non-empty; at J the stage absorbs come first).
   Generic support: `RanP`, `sA_lt`, `sA_npfx`, `ExP`, `FnP`, `exP_mono`, `fnP_mono`, `fnP_none`, `exP_init`,
   `exP_step`, `exP_fin`.
2. **The guarded terminal part.** `TermPos.jcTermOCH_posOK` asks the anchor prefix fact unconditionally, which a listing
   pinned to the run cannot meet where the anchor is never asked. `SWTmG.jcBindBlockOC_posOKG` /
   `jcTermOCH_posOKG`: the same with the anchor and plan facts guarded by a decoded tower wire and an accepting bind
   run (exactly where the code asks those chains), the anchor over `anchorOps key r.1`.
3. **Item 1, the listings (direct definition, ruling J7c-pos1 (a) variant): done.** `SWAnL`: `tmA` (block `j`'s
   source claims and transcript entering the terminal part, from the state `t`), `bndA` (the accepted bind under the
   cap and a decoded wire, else `none`), `ancA` / `plnA` (the lifted items of `anchorOps key r.1` / `ctxOps cfg.later
   r.2.1` under `some cfg.kOpen` at an accepting `r`, else `[]`), `frmA` (block `j`'s frame and state on the pass's
   path), **`ancP` / `plnP`** (the pass's listings: functions of the oracle only, pinned to the actual run; `[]` off
   the path); `frmA_path`, `ancP_path`, `plnP_path`, `bndA_eq`, `ancA_some`, `plnA_some`; `anc_items`, `ctx_items`,
   `anc_pfx`, `ctx_pfx` (the listed items ARE the operations' items, `RunHd.heads_items` with `RungFitJ` fits);
   **`term_posOK_lst`** (block `j`'s terminal part at `tmA` meets `PosOK` with no counted position when `ancA` /
   `plnA` are listed: the per-block anchor/plan part of `hBlk`).

No premise carries a conclusion. No finding. Constant unchanged.

### Punch list (dry run, unchanged binders except as noted)

`dry4_badSUV` still carries `O' hcR hcT hcA hcP hS hSi hB hBi hBT hposN` and the window / block-D binders; `hposN` is now
satisfiable in principle once `othS2` lists `ancP` / `plnP` (FINDING J7c-pos1 fixed by construction). Open for
`hposN`: `hBlk` at S on the path (run-key part, terminal part via `term_posOK_lst`, the tower chain's `TailPos`),
`hne` at `blkOCJT`, the decoders' `PosN 0` (`hI hF hO`), and `hrep` for the anchor/plan chains via `Aq`.

## Plan for the next session

1. **`othS2` / `dry5_badSUV`**: `othS` with `hA_hd G k := ancP … G … k`, `hP_hd G k := plnP …` at S's pass inside
   `vOCSE2` (`b := (aProj s0 A).run G`: `cfg.domain`, `cfg.key`, `clsHdrOf cfg.hw b.1`, `inOpsJ (viDS cfg) (pDS cfg)
   rcCx0`, `decOS Lq cfg b.1`, `decFrameOCA lrV2OC (cfg.pubAt b.1)`, `jpS cfg sJ`, `(cfg.pubAt b.1).blockDigest`,
   `nBS cfg sJ`, `d0`, `jCfgV2 (cfg.pubAt sJ).blockKey …`, `(firstOCTA lrV2OC (cfg.pubAt b.1)).toFirstOC`, `b.2`;
   `hkO` from `KeyTailS.pubAt_blockKey`). `hℓr` for the new chains (3 items ≤ NRS). `hrep`: `(cA, [])` / `(cP, [])` by
   the old route (towRecs start replays), non-empty listings from `root_trpRP`'s `FnP` with `Aq k P := ∀ z ∈ queries
   of the anchor/plan chain of block k, z ∈ P` (RungChJ.`jcBindBlockOC_chains`, `jcContextOC_chain`).
2. **`hBlk` at S on the path**: per block, the run-key pieces (`PosBlkS` / `PosCh` style for the forest), the terminal
   part by `term_posOK_lst`, the tower chain's `TailPos` at `(cT, hTSE2 G j)`; `hne` at `blkOCJT` (first component
   starts with `jStageOps`; checked draft for the generic part: `jcBlkOC_ne` by `unfold jcBlkOC; simp only [OC.run_bind];
   exact List.append_ne_nil_of_left_ne_nil (List.cons_ne_nil _ _) _`, then `prj_blkOCJT` / `run_of_prj`).
3. Then the five window fields and block D data (session-20 plan items 2-3).

## Session 23

Merged at start: `claude/seal-j7` @ `0a6c97704` (contains `claude/seal-j7b` @ `1e7565abc` and `claude/seal-j8` @
`c9d00c44d`: SBRec, BatTwT, BatTwH, BatSrcT, BatSrcS, SiteNoneJ, SiteHeadsJ, SiteInHeadJ); no conflict; no existing Lean
file changed. `claude/seal-red`: nothing new.

### Gated

| Commit | Files | Gate | Gate output SHA-256 |
|---|---|---|---|
| `3b42ad370` (root `57cf0b25d`) | `SWRepA`, `SWRepB` | sj7c-g55 PASSED (2,157 source modules; AXIOMS OK 2,073 / 63,227; NONVACUITY OK 1,340; also built root `cb54a556b`) | `a16e15f8e3d34105955627fd5596981e6721c5c46f64a8fa39c3aca24c3029dc` |
| `0529fcc18` (root `2db30eb99`) | `SWLpA` | sj7c-g56 PASSED (2,158 source modules; AXIOMS OK 2,074 / 63,235; NONVACUITY OK 1,341; also built root `57cf0b25d`) | `94bfc9f1aace478bf9623839883c764689ee08ebda0988e554d5ea535685914e` |

1. **Item 1, `othS2` / `dry5` at the pass's own listings: done.**
   - `SWRepA` (generic): `frmA_ran`, **`ancP_ran`**, **`plnP_ran`** (a non-empty anchor or plan listing belongs to a block
     that runs, `RanP` after the entry); `ancA_len`, `plnA_len`, **`ancP_len`**, **`plnP_len`** (at most 3 items);
     **`AqAP`** (block `k`'s anchor and plan chains' queries in a log), `aqAP_mono`; **`hne_JT`** (`root_trpRP`'s `hne`
     at `blkOCJT`, every authenticator: discharged); **`root_passTP`** (`root_passT`'s path-pinned twin at
     `vOCJsTG`: `PosN 56 ∧ RootQ ∧ FnP`).
   - `SWRepB` (at S): `ancQ_of_fn`, `plnQ_of_fn` (generic); `blkSP` (S's block computation as `vOCS` runs it),
     **`ancS`**, **`plnS`**, **`ancF`**, **`plnF`** (the listings at `(aProj s0 A).run G`), **`FnS`**, `ancS_q`,
     `plnS_q`, `ancF_len`, `plnF_len`, `logS_lift`; **`othS2`** (`J7OthW` at S from `O'` at listings `hRSE2` / `hTSE2`
     / `ancF` / `plnF`: `hℓr` by `repJ_hℓ` + `ancF_len` (3 ≤ NRS), `hrep` by `hrep_SE2` for run/tower/empty
     anchor-plan and `FnS` + `logS_lift` for non-empty ones, `hpfx` by `hpfx_SE2`); **`dry5_badSUV`**.
2. New named input `hFn : ∀ G, FnS … G (adv log ++ vOCS log)`: `root_passTP`'s third conclusion at S, to be
   discharged together with `hposN` from the path-pinned `hBlk` at S (item 2). Satisfiable: `Aq` is what
   `RungChJ.jcBindBlockOC_chains` (anchor, `anchorDom` = its domain) and `jcContextOC_chain` (plan) give for the
   listed items (`SWAnL.anc_items` / `ctx_items`), at the actual run's log.
3. **Item 2, first piece: the bridge's generic algebra.** `SWLpA`: **`spLoopT_sA`** (the recording loop
   `VSingT.spLoopT`'s transcript and operations after `n` blocks ARE `RepSRun.sA` at the projected block computation:
   the state `root_passTP` speaks about is the state `vOCJsTG` carries), `map_prefix_inj`, `itF_inj`,
   **`items_pfx_of_map`** (two forest listings compare by their `.1.1` items: turns `hdsR_items` + `pfx_trI_runHd`
   into the `ExtL` prefix).

No premise carries a conclusion. No finding. Constant unchanged.

### Note for item 2 (proof route, not a finding)

`root_passTP` gives `PosN 56` at a listing containing `(run, hdsRA)` (`hdsRA` = heads of `opsA … blocks`); the bundle's
listing has `hRSE2` (heads of `opsE` of the output). The `SWPosR.posN_ext` bridge needs `hdsRA`'s items to be a prefix
of `hRSE2`'s. When IN-C decodes (`x1A = some x`), the output's operations are `(sA … x blocks).2 = opsA` (to prove
from `SWOpsI.spLoopT_ops`-style induction), so the bridge holds (`hdsR_items`, `pfx_trI_runHd`, and an injective-map
prefix lemma on `.1.1`). When IN-C is absent or refused, `RDPa.RopsF` says the output's operations are `[]`, so
`hRSE2 = []` while the log holds the header's 8 absorbs (`clsHdrOps`): that case needs a direct count (8 ≤ 56), not
the bridge.

### Punch list (dry5)

`dry5_badSUV` carries `O' hcR hcT hcA hcP hS hSi hB hBi hBT hposN hFn` and the window / block-D binders. Open for
`hposN` + `hFn`: `hBlk` at S on the path (run-key part, `term_posOK_lst`, tower `TailPos`, `Aq` via
`jcBindBlockOC_chains` / `jcContextOC_chain`), the decoders' `PosN 0` (`hI hF hO`), `hpar`/`hfit` at `opsA`, the
ExtL bridge (IN-C decodes) and the header count (IN-C absent or refused). `hne` is discharged (`hne_JT`).

## Plan for the next session

1. `posFn_S`: `hposN ∧ hFn` at S from `root_passTP` at S's objects (rep0 := `(run, hdsRA) :: repJ …`), `posN_ext`
   (IN-C decodes: the output's operations `(vOCS ..).run G).1.2.2 = opsA … blocks`: `SWOpsI.vSingOCT_ops`'s route
   (`SBX.inPre_eqD`, `OpnICg.inPreD_runE`, `RepSRun.x1A_some`; needs `t0A G domain key hdr = runOps (liftH G)
   (Tr.newKeyed (liftH G) domain key) hdr`, then `SWLpA.spLoopT_sA` at `nb = blocks`, then `outOCT` keeps `.1.1.2`),
   the ExtL prefix by `RunHd.hdsR_items`, `SWPosR.pfx_trI_runHd` (pre := `opsA`, ops := `opsE`), `SWLpA.items_pfx_of_map`),
   the header count (IN-C refused), then
   `SWPosR.hposN_red` with `repE_posN` / `towR_posN` (tower records' length ≤ NRS still to cite or prove).
2. `hBlk` at S on the path (as in the punch list), including `Aq` for the anchor and plan chains.
3. The five window fields `hcLater hcM hcSc hcRel hcLk` at `ApSE2` / `gBJS` from J7b's `SBLwG.hcLater_jBSPG` and the
   SBFm / SBIc / SBFl providers; J7's hcFirst when "J7 HCFIRST AT S READY" is posted.

## Session 24

Merged at start: `claude/seal-j7` @ `bd70f6cb1` (contains `claude/seal-red` @ `0cee6fae2`: BatHgG, BatHgS, RedDcI, RedFin,
RedMs, RedOq, RedTwP, RedTwS, SBNtW, SBZc, SBZo) and `claude/seal-j7b` @ `d949e3ee3` (SBGd); no conflict; no existing
Lean file changed. Coordinator: the five window fields moved to J7b; the gS/gB pins moved to the reduction lane
(session 54). This lane's scope: `hS hSi hB hBi hBT`, `hposN`, `hFn` (the final theorem is `RedFx.soundSUV` on
`claude/seal-red`, built on `SWRepB.dry5_badSUV`).

### Gated

| Commit | Files | Gate | Gate output SHA-256 |
|---|---|---|---|
| `2b001810a` (root `dc71e0972`) | `SWPosF`, `SWPosS` | sj7c-g57 PASSED (2,172 source modules; 2,090 in the axioms scope, AXIOMS OK; NONVACUITY OK; also built root `2db30eb99`) | `9edf3ae8694e7e61ef8902f29bdb8957244301a6d54103c333c9e6903a50eb34` |
| `2a94e75e5` (root `0733c6374`) | `SWPosD` | sj7c-g58 PASSED (2,173 source modules; 2,091 in the axioms scope, AXIOMS OK; NONVACUITY OK; also built root `dc71e0972`) | `864153d060ae6c7cd1443de2fa5c1c38fb2b92e607509ee97fe0f6692bedc4f8` |

1. **Item 1, `hposN` and `hFn` at S: reduced to one block premise.**
   - `SWPosF` (generic): `posN_len`, `jOpsOC_log_le`, `t0A_eq`, **`vSingOCT_opsA`** (IN-C decodes: the pass's final
     operations are `(sA … x nb).2`), **`vSingOCT_posN_none`** (segment 0 absent or IN-C refused: `PosN (|hdr| + 2)`),
     `extL_cons`, `extL_sub_cons`, **`BlkP`** (root_passTP's path-pinned block premise, named), **`passPF`**
     (`PosN 56` at a TARGET listing holding the run root at `hR`, and `FnP`: decoded case by `root_passTP` at
     `(cR, hdsRA …) :: rep` and the bridge; refused case by the header count `8 + 2 ≤ 56`, `FnP` vacuous).
   - `SWPosS` (at S): `hparO_S`, `hfitO_S` (S's output operations parse and fit: `RDPa.vOCS_ropsF` + `runParseJ`
     with an empty tail; `RDPb.hfit_SR` on a prefix), **`vOCS_opsA`**, `h64TS`, **`posFn_S`** (`dry5_badSUV`'s
     `hposN` and `hFn` exactly; the bridge `hdsRA` → `hRSE2` via `RunHd.hdsR_items`, `pfx_trI_runHd` at `opsE`,
     `items_pfx_of_map`; the replay parts by `repE_posN` (`hpar_S`, `hfit_SR`, `vOCS_opsELenS`) and `towR_posN`
     (`hparT_SE2`, `hfitT_SE2`, `RDTw.vOCS_towLen_NRS` CITED)).
2. **The decoders' `PosN 0` at S: discharged** (`SWPosD`): `posN0_keys` (queries outside `Ks` are no forest link),
   `tagS_ne_blk` (stage-tag Merkle keys ≠ `K_open`, decided on the pinned literals), `tagS_notKs`, `hIS_S`, `hFS_S`,
   `hOS_S` (from `KeyDecS.decOS_keysQ`, `KeyFrS.decFrS_keysQ`, `KeyFrS.decOutS_keysQ`), **`posFn_SD`** (`posFn_S`
   with them plugged in; binders `hd0` and `hBlkS` only).

No premise carries a conclusion. No finding. Constant unchanged.

Satisfiability of what remains of `hposN` / `hFn`: `hd0` is public (met by `SBHs2.d0F`); `hBlkS` is
`root_passTP`'s block premise at the actual run (same form as `RepSRoot.root_passT`'s `hBlk`, whose at-J content
is the per-block analysis below); it is asked only on the pass's own path (`PathF`) at the pass's own state, so it is
not quantified over unpinned values.

### Punch list (dry5)

`dry5_badSUV` binders of this lane: `hS hSi hB hBi hBT` (window head facts; need the reduction lane's gS/gB pins),
`hposN` + `hFn` = `SWPosD.posFn_SD hd0 hBlkS` (open: `hBlkS`).

## Plan for the next session

1. **`hBlkS` at S** (`SWPosF.BlkP` at S's objects, listing `(run, hdsRA …) :: repJ …`, `Aq := AqAP … (ancF ..) (plnF ..)`).
   Block `j` = `jcBlkOC` (BlkRep): stage absorbs (`jcOpsN 2`, run key: `InvR.trp_opsP` on `hdsRA` from the BlkP
   prefix premise), the source part (`SrcSkip.jcSrcOCs_log`: re-asks a prefix of `jcPreOps` from `t0` → trp_opsP,
   then keep `AtP` at `t0` by `atP_mono`), the frame (`jcOpsN (nB j) t0 (jcPreOps …)`: trp_opsP), the terminal part
   (`SWAnL.term_posOK_lst` at `tmA`, with `ancP_path`/`plnP_path` so `ancA`/`plnA` are `ancF G j`/`plnF G j`; `hdec`
   from `KeyFrS`-style keys; `htail : TermPos.TailPos` at the tower root `(tower, hTSE2 G j)`; `Aq j` from
   `RungChJ.jcBindBlockOC_chains` / `jcContextOC_chain` and `SWAnL.anc_items` / `ctx_items`), then the tower
   operations (`jcOpsN (nB j) tM (jTowerOps …)`: trp_opsP). Compose with `trp_bind`; the `prj`/`blkOCJT` wrapper by
   `TwTerm.prj_jcBlkOCT` (as in `SWRepA.hne_JT`).
2. `hS hSi hB hBi hBT` once the reduction lane posts the gS/gB pins (window heads `<+: rHdR (ropsS …)` at `vOCSE`).

## Session 25

Merged at start: `claude/seal-red` @ `a8f1b15a3` (RedGs, RedD7, RedPn, RedFx, SBOk and their dependencies), `claude/seal-j7`
@ `fe82c19b1` (BatXIn), later `claude/seal-j7b` @ `cd7877e39` (SBFa, SBPe, SBWb); no conflict; no existing Lean file
changed (root import lines only).

### FINDING J7c-fn1 (posted to the coordinator; against my own gated FnS / posFn_S / posFn_SD)

`SWRepB.FnS` asks `SWRepA.AqAP` for EVERY block that ran. When a block's bind is not reached or refuses (cap, tower
wire decode refused, refused draw), `ancF G j = plnF G j = []`, and `FSChain.chainOC [] = ask C.start`: AqAP then
demands the anchor and plan roots' START queries in `adv log ++ vOCS log`, which an adversary can avoid (no bind ever
reaches the anchor). So `hFn` (and `hBlkS`, which implies it) is unsatisfiable at such A: `soundSUV7` cannot be
instantiated for every A. Consumers use only the non-empty case (`ancS_q`, `plnS_q`). Recommended option (a): guarded
`AqAPg` (each clause only for a non-empty listing), `FnS2`, twins `posFn_S2`, `posFn_SD2`, `othS2g`, `dry5g_badSUV` in
this lane's files; the reduction lane re-points on `dry5g_badSUV`. Awaiting the ruling.

### Second observation (not a finding): the terminal part at S

S's pass runs `blkOCJT (auLeaf lrV2OC.oc) …`: its terminal part is the twin `jcTermOCHT au …`, whose projection is
`jcTermOCH` only at `jcAuthOC` (`TwTerm.prj_jcTermOCHT`). So `TermPos.TailPos` and `SWAnL.term_posOK_lst` do not apply
to S's block; this session's `SWBkT.termT_posOK` is the twin at any `au`, with the tail's `PosOK` named `TailPosT`.

### Gated

| Commit | Files | Gate | Gate output SHA-256 |
|---|---|---|---|
| `4da69d94b` (root `8a4815504`) | `SWBkT` | sj7c-g59 PASSED (2,186 source modules; AXIOMS OK 2,102 / 63,713; NONVACUITY OK 1,369; also built root `0733c6374`) | `4b2e5d5d13f56b88145362e74886c0ba288318a307d0a5b55e554cb76268d5c2` |
| `44eda28ca` (root `c0488353c`) | `SWBkS` | sj7c-g60 PASSED (2,187 source modules; AXIOMS OK 2,103 / 63,717; NONVACUITY OK 1,370; also built root `8a4815504`) | `36edc1c3780d7581d86b08668d8b1c6bb62f5374f6ea92667cda7187de207515` |

1. `SWBkT` (generic, fix-independent): `opItems_pfx_app`, `trp_opsN`, `trp_srcS`, **`blk_trpT`** (one block of the
   recording pass on the run chain: from `AtP` at its start to `AtP` after its operations plus a monotone `Aq` supplied
   by the terminal part; premises the two caps at the run's values, the block's operations a prefix of the listed
   items, and the terminal premise `hT`), **`prj_termT_eq`**, **`TailPosT`**, **`termT_posOK`** (`SWTmG.jcTermOCH_posOKG`'s
   twin for `prj (jcTermOCHT au …)` at any `au`, the tower tail's `PosOK` named).
2. `SWBkS` (at S): `blk_val` (the block's value at the run's `tmA` values), **`capsBlkS`** (both caps at S on every
   decoded frame, from `SBHs2.blkS_count` and `nBS_c`; `blk_trpT`'s `hcap1` / `hcap2`).

No premise carries a conclusion. One finding (J7c-fn1, above). Constant unchanged.

## Plan for the next session

1. Act on the ruling on J7c-fn1 (option (a): `AqAPg`, `FnS2`, `posFn_S2`, `posFn_SD2`, `othS2g`, `dry5g_badSUV`).
2. `TailPosT` at S: a first-rung `RecW` for `jcFirstReplayOCT (auLeaf lrV2OC.oc)` (J7b's `SBFa` framework; `recW_chT`
   for the later chain), so the tail's `Ks` log is the fresh start's plus the replay of its record; identify block `j`'s
   tail record with `hTSE2 G j`'s record (`RungLogJ.jcBlkOCT_term`, `recOC_cases`), items by `RunHd.heads_items` with
   `hfitT_SE2`, the cut by `RDTw.vOCS_towLen_NRS`; then `PosOK` on the tower root.
3. The S assembly of `hBlkS`: `blk_trpT` at `blkOCJT (auLeaf …)` (unfold), `capsBlkS` from `PathF`, `hl` from `BlkP`'s
   prefix and `blk_val`, `hT` from `termT_posOK` (`hdec` from `KeyTailS`/`KeyFrS` keys, `hs`/`hpre` from `AtP`, `hpfx1`/
   `hpfx2` from `hl` and `GBlkS.tower_split`, anchor/plan listings by `ancP_path`/`plnP_path`, `anc_pfx`/`ctx_pfx`) and
   `Aq` from `RungChJ.jcBindBlockOC_chains` / `jcContextOC_chain` and `RungLogJ.jcTermOCHT_sub` (non-empty listings).
4. Item 2 (`hS hSi hB hBi hBT` at `gSF` / `gBF`): the four stage windows' heads (`SWDry.gSS`), the block family's
   (`BatWX.gBJSS`, IO window `wIOS`); `hBT` concerns J7's `gT`, so it is stated from J7's tower-window head fact.

## Session 26

Merged at start: `claude/seal-j7` @ `a6be7cad3` (contains `claude/seal-red` @ `777305035`: FinD111, RedKs, RedHk, RedD8,
FinSeal; `claude/seal-j7b` @ `9f6fd1c07`; `claude/seal-j8` @ `0704157a0`); no conflict; no existing Lean file changed
(root import lines only).

### Gated

| Commit | Files | Gate | Gate output SHA-256 |
|---|---|---|---|
| `7b113e6b2` (root `88ea08748`) | `SWFnA`, `SWFnB` | sj7c-g61 PASSED (2,199 source modules; AXIOMS OK 2,115 / 63,908; NONVACUITY OK 1,382; also built root `c0488353c`) | `afae32866d5303a476604f140516cca2394b610f0652f7e84d8e3d9605863a8b` |
| `c3a9f9672` (root `40f06e61b`) | `SWTlA`, `SWTlS` | sj7c-g62 PASSED (2,201 source modules; AXIOMS OK 2,117 / 63,933; NONVACUITY OK 1,384; also built root `88ea08748`) | `42fac8e4492f2b71beea69f0d8785765f5d374c765fab007b7a43aff9d548f52` |

1. **Ruling J7c-fn1 (a): done.** `SWFnA`: **`AqAPg`** (each anchor / plan clause only when its listing is non-empty),
   `aqAPg_mono`, `aqAPg_of`, **`aqAPg_nil`**, `ancQ_of_fng`, `plnQ_of_fng`; at S **`FnS2`** (`FnS` at `AqAPg`), `fnS2_of`,
   **`fnS2_nil`** (FnS2 at every log when every block's listings are empty: the adversary of the finding), `ancS2_q`,
   `plnS2_q`, **`othS2g`**, **`dry5g_badSUV`** (same binders and order as `dry5_badSUV`; only `hFn`'s type changes).
   `SWFnB`: **`posFn_S2`**, **`posFn_SD2`** (`hBlkS` at `AqAPg`). Interface posted on the log.
2. **`TailPosT` at S: done up to the record's listing.** `SWTlA` (generic): **`RecF`** (a record faithful from its own
   fresh start: refused with nothing keyed and the empty record, or the `Ks`-keyed log is the fresh start's log then the
   record's replay from the fresh transcript), `recF_none`, `recF_oGuard`, `jcNewOC_key`, `recF_key`, **`recF_bind`**,
   `recF_oBind`, `recF_new`, `recF_t0`; `recW_chFp2`, `allQ_oldCols`; **`recF_firstT`** (the recording first rung
   `jcFirstReplayOCT`, every run), **`recF_tailT`** (the tower tail: first rung, then J7b's `SBFa.recW_chT`);
   **`posOK_recF`**, **`tailPosT_of`**. `SWTlS` (at S): `roleK_ne_open`, **`auK_S`** (`AuK (KsT cfg.key
   cfg.P₀.blockKey) (auLeaf lrV2OC.oc) tags` at S's tower tags, from `KeyTailS.hauS`, `twK_ne_key` and the pinned keys),
   **`tailPosT_S`** (`TailPosT` at `stT`, `auLeaf lrV2OC.oc`, `(cfg.pubAt sJ).tags`, `jCfgV2 ..`, `firstOCTA lrV2OC
   (cfg.pubAt s)`; S's first rung IS `jcFirstReplayOCT` by definition).
   - Remaining premise `hlist`: at every decoded tower wire `d` and accepted bind `r`, `(JRootT.tower, hdsT) ∈ rep` with
     the tail's record's items a prefix of `hdsT`'s. To discharge in the `hBlkS` assembly with `hdsT := hTSE2 G j`:
     the record list's entry `j` is the tail's record (`VSingTR.vOCJsTG_rec`, `RungLogJ.inPre_cases` / `recOC_cases`
     on the path, `jcBlkOCT_term`, `prj_termT_eq` with the cap), then `RunHd.heads_items` with `SWTwS.hparT_SE2` /
     `hfitT_SE2` and no cut (`RDTw.vOCS_towLen_NRS`).

No premise carries a conclusion. No finding. Constant unchanged.

## Plan for the next session

1. `hlist` at S as above (a lemma `recJ_tail`: on the path at block `j`, with decode `d` and bind `r` at the block's
   `tmA` values, `((vOCS ..).run G).2.getD j [] = ((tailT ..).run G).2`), then `TailPosT` at S's actual block values.
2. The S assembly of `hBlkS` (`SWPosF.BlkP` at `AqAPg`): `SWBkT.blk_trpT` at `blkOCJT (auLeaf ..)`, `SWBkS.capsBlkS`,
   `hl` from BlkP's prefix and `blk_val`, `hT` from `termT_posOK` + `tailPosT_S` (+ `hdec`, anchor / plan listings via
   `ancP_path` / `plnP_path`), the guarded `Aq` from `RungChJ.jcBindBlockOC_chains` / `jcContextOC_chain` and
   `RungLogJ.jcTermOCHT_sub` (a non-empty listing means the bind accepted).
3. `hS hSi hB hBi hBT` at `RedGs.gSF` / `gBF` (J7's tower-window head fact for `hBT`).
