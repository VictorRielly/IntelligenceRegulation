# J7 instance lane (D108): record

Branch `claude/seal-j7`, base `aafaeb40c`. Brief: put the census bound on the deployed J7 path with tight constants
(target: constant at most `2^-95`), then build `J7FixedStmtVerifyData` at J piece by piece, then derive the LogUp size.

## Commits

| Commit | Files | Gate | Gate output SHA-256 |
|---|---|---|---|
| `9c837baba` | `JTowerSound/FirstJointJT.lean` | sj7-g1 PASSED | `e6e58624a20efe2168f28fa5745bfe6e766498d18f1675c9d67aaae4ae3c3b23` |
| `d58522924` | `JRunSoundClosure/ConstJT.lean` | sj7-g2 PASSED | `45fcf3487ee9244d150455c054569d6037ab4bcccb34f04639e75fde34554477` |
| `bdca4f8a2` | `JRunSoundClosure/Stages/KnowJT.lean`, `Stages/KnowJTD.lean` | sj7-g3 PASSED | `72d0b9f75d47be3ab9a7b62cbf215efc22709105ed430244aaaa9193f49a9782` |
| `db19c0413` | `JRunSoundClosure/LaterCodeJ.lean` | sj7-g4 PASSED | `71d8fbf01cb25c00147d0c3b856237eef97fe2783f9ffa5d219b98e44398bd21` |
| `7949d3117` | root imports of the five files above | root builds | |
| `3684d2845` | merge of `claude/seal-red` (`QRangeJ`, `RunQ100J`, `KnowQ100J`, `DeployedQ100J`; gated sred-g1, sred-g2) | | |
| `bde493f81` | `JRunSoundClosure/Stages/CenDataJT.lean`, `JRunSoundClosure/TwinJT.lean` | sj7-g5 PASSED | `85a6d60af30dbecc23c8fe48c64a66e60204061e508fcea192820de8ce5ef7ba` |
| `a7637ce87` | root imports of `CenDataJT`, `TwinJT` | root builds | |
| `c00c7fe55` | `JRunSoundClosure/LkSizeJ.lean` | sj7-g6 PASSED | `0727623d810c1d621b66cce3b643030dcfad14eaded6e3dd2c06a252a53992b1` |
| `8ae94f82b` | root import of `LkSizeJ` | root builds | |

## 1. The constant (done)

`KnowJTD.jrun_JH4F_closed_JT`: the closed J7 run soundness with the census bound on the path. `εCen`, `hCen` and
`hCenLe` are gone. The bound is `ConstJT.εJT qa + εXo`, with `εXo = 0` at `Xo := ⊥` (`KnowJTD.prH_bot_le`), and
`ConstJT.εJT_le_d105`: `εJT q ≤ q·2^-100 + 2^-95`.

Breakdown, in units of `2^-128` (exact, from the definitions):

| Part | Per query | Constant |
|---|---|---|
| Run, `CBSegL` 1x `c_T` (`ConstJT.rhsJ_units`) | `41545237` | `6281884127` = `56·41545237` + replay budget `3902934374` + collisions `2` + side events `sideN = 52416478` + guess `1` |
| Joint first rung (`FirstJointJT.jointFirst_tight_le`) | `2^20 + 4` | `680·(2^20 + 3) + 1 = 713033721` (about `2^-98.59`) |
| Joint later rungs (`ConstJT.laterJ_units`) | `capLJ = 831351` | window allowance `bLJ = 2^25` + collisions `2` + root terms `16` = `33554450` |
| **Total `εJT`** | **`43425168`** (about `2^-102.63`, `< 2^28`) | **`7028472298`** (about `2^-95.289`, `< 2^33`) |

Margin under `2^-95`: `1561462294` units (about `2^-97.46`).

Evaluated per-query errors at J (`|K| = p²`): `εFirst ≤ (2^20 + 1)` (fold line `2^20/p²`; positions
`(786569/2^20)^275 ≤ 2^-114`), `εBind ≤ 2`. Later rungs at their unique-decoding radii (`ljRad`: W2 `122820`, W3 `7620`,
BASE `15300`) and `B = A = N`: W2 `max(2^18 + 1, 388855)`, W3 `max(2^14 + 1, 831351)`, BASE `max(2^15 + 1, 554685)`.
The positions terms dominate (`((N − e − 1)/N)^120`); `ljCapL_J_le` proves the cap `831351`.

What stays a premise for the constant (all public instance facts, none carries a conclusion):
- `hBle : BCen ≤ 2^25·2^-128`, the joint later window's charge (like `hTwL`). Honest estimate: about `3.5·10^6` units
  (W2 9 rounds, W3 8, BASE 2 at their own errors) or `19·capLJ ≈ 1.6·10^7` at the uniform cap.
- `hqL : qaLater ≤ qa`, `hqL64`, `hTV : TV ≤ 2^64`; the pins `hev : ev = jcsEv`, `hX : X = <census source>`.
- At `Xo := ⊥`, `hFCen` must produce `LaterFactsE` on every accepting run with `¬ W2GoodJ` (its fields are decode
  and query-coverage facts; their construction is part of item 2).
- The run part still contains `ConstJ`'s `2^20` allowances (Sc, Rel, IO, two stage slot windows) through `hRbud`.

## 1b. The twin (done, gate sj7-g5)

- `Stages/CenDataJT.J7CensusT`: the census premises of `KnowJTD.jrun_JH4F_closed_JT` as one structure, with the later
  rungs' side event at probability `0` (`hXoB : prH XoCen ≤ 0`; so the bound has no `εXo`), the pins `hev`, `hX` and
  J's numbers. `jrun_JH4F_closed_JTc`: the closed run at `εJT qa` from it.
- `TwinJT.J7FixedStmtVerifyDataT`: `J7FixedStmtVerifyData` minus `εCen`, `hCen`, `hCenLe`, plus `hcardK`, `hbij`,
  `h64`, `hL384`, `hLJ`, `hEv` and `cen : J7CensusT …`. No field states a soundness bound.
- `TwinJT.jDeployed_verifyH_closed_JT_le`: per statement, `Pr[verify accepts s ∧ ¬ JRelD] ≤ εJT qa`. This is the
  piece the adaptive lift consumes; its interface is the old one's (same `JDeployedStmtRelParams`, same `JRelD`).
- `TwinJT.εJ95 q = q·2^-100 + 2^-95` and `jDeployed_knowledgeSound_JT` (`KnowledgeSound … εJ95`) under the UNCHANGED
  `hStmtReduce` / `hExtractSound`. Interface only: those two premises are the reduction lane's items (the first
  carries the adaptive conclusion, the second is unsatisfiable as stated). `hq64` also stays (`qa < 2^64`); the
  reduction lane's `q < 2^100` twins replace it.

**Finding (for the reduction lane's strengthened relation).** The census pins the relation's `X` to the joint
source read from the log of `Adv.bind PreOC` (`hX`). So `JDeployedStmtRelParams.X` (adversary-free, per statement)
can equal it for one adversary only: `stmtRel` cannot be adversary-free. The strengthened relation should take `X`
(and the census source) from the transcript log, like the log-reading extractor.

## 2. `J7FixedStmtVerifyDataT` at J: field status

Constructed at J: the 15 census code premises and `hcap` (`LaterCodeJ`, sj7-g4); `hεmax` and the later caps
(`ConstJT`). Pinned by the twin: `hev`, `hX`, `XoCen`.

Not yet constructed. The central gap: **the window family `Wd : RunFS.Wins JWin5 …` has no concrete definition
anywhere in the tree** (only the fixtures `CBSegL.fxWdJ`, `FinJ4F.fxWd2`). Every lane lemma takes the window's data
equations as a premise (`CBBRB.IsBWinRB`, `CBBURB.IsBUWinRB`, `WinStL.IsStLkWin`, `WinStS.IsStSWin`,
`WinStU.IsStUWin`, `CBOut.IsOutLkWin` / `IsOutSDWin`, `AsmInst.IsCenWin`, `JTowerSound.LaterKWin.IsLWinK`,
`LaterKWin2.IsLWinK2`). So `he`, `hround`, `hstab`, `hdis`, `hwin`, `hpfx`, `hcovL`, the twelve covers, `hRw`,
`hRbud`, `heFst` / `heLat`, `hTwF` / `hTwL` all wait on one construction. Also open: the forest data (`ι`, `st`,
`hinj`, `hst`, `cR cT cA cP`, `cr`), the replay heads (`hR_hd …`, `hposN`, `hrep`), `hBr`, `hcsIO`, `hSide`, and the
census structure's `PreOC` facts, `Jc`, `ArCen` / `WdCen` (an `IsLWinK2` window) and `hFCen`.

Allowances (estimates; a proof needs the windows' round lists):
- `hRbud` (`2^20` units each for `Sc`, `Rel`, `IO` and the two stage slot-and-define windows): `Sc` about
  `443 rounds · 6 = 2658` units (the recount's 23 + 3 slots, `dmax 5`); `Rel` and `IO` are of the same order or
  smaller; all below `2^13` (`ConstJ`'s header). Far inside `2^20`; no constant change expected.
- `hBle` (`BCen ≤ 2^25` units): about `3.5·10^6` (W2 9 rounds, W3 8, BASE 2 at their own errors) up to
  `19·capLJ ≈ 1.6·10^7`, below `2^25 ≈ 3.36·10^7`.

## 3. LogUp size (derived, `LkSizeJ`, gate sj7-g6)

From J's installed shape (`shShieldW16U1`) and the shape corpus's `LOOKUPS L:2,D:19,F:7,Q:6,Kv:6,S:7`:
`N = |ι| + 2|π| = 32276480` range tuples `+ 2^19` exp `+ 2^21` ACT `= 34897920` (`nLkJ_eq`), and with
`M = T_d = 127668` (an input: J's tables are not modelled), **`N + 2M = 35153256`** (`lkSizeJ`), the bound every
W16R2 block statement already takes.

**Finding.** `37774696` (ConstJ's `capB .lk − 1`, from the cost analysis) counts the exp and ACT queries twice
(`N = 32276480 + 2·(2^19 + 2^21)`, `lkSizeJ_double`). LogUp's `N = |ι| + 2|π|` is the number of looked-up TUPLES;
`π` is a helper pairing, not a two-tuple query (`CircuitHelpers`). The cap is therefore valid but loose by `2621440`
units per round (`capLk_slack`, `lkSizeJ_cap`). Using the exact cap `35153257` would lower `Σ budN` by
`26·3·2621440 = 204472320` and `runQ` by `2621440` (`56×` in the constant): `εJT`'s constant about `6677199338`
units (`2^-95.36`) and per-query `40803728`. Not applied: ConstJ is an existing file.

## Session 3

Merged `claude/seal-red` (`JExtractX`, `JConfigPin`, gated sred-g3) at `d19bf3d34`; the main line had nothing new.

| Commit | Files | Gate | Gate output SHA-256 |
|---|---|---|---|
| `835ccbed6` | `JRunSoundClosure/ForestJT.lean`, `JTowerSound/CtInWR.lean` | sj7-g7 PASSED (1313 modules, 499 witnesses) | `f0545286eaef9126669fbb4bb4c22fd6e2a18579e6ce983128c4f44cad425b71` |
| `84a686315` | root imports of `ForestJT`, `CtInWR` | root builds | |
| `fb5d54ee3` | `Stages/KnowJTR.lean`, `Stages/KnowJTDR.lean`, `Stages/CenDataJTR.lean`, `TwinJTR.lean` | sj7-g8 PASSED (1317 modules, 503 witnesses) | `0ccf789586516c135df87f6663f738e04db8dff6a270eb84e31371c5f6a71e21` |
| `0b4b3c48f` | root imports of the four twins | root builds | |

### Finding (05:15Z): `hcovL` at `ctInW … (cr k)` cannot be supplied at J

`RunFSLog.parRoot` returns the ROOT of the traced run chain. J's run is one transcript (`vOCJsF = vSingOCF`, one start;
`rtJ` puts every block's run kinds on `cR`), so `parRoot = some cR` for every block, and `ctInW … (cr k)` with
injective `cr` fails for the 25 blocks with `cr k ≠ cR` whenever their tower chains have a covered step. Affected:
`J7FixedStmtVerifyData`, my `J7FixedStmtVerifyDataT`, `FinJ4F`'s `ctInW` variants, `KnowJT` / `KnowJTD` / `CenDataJT`'s
closed theorems. Option (b) (no split) would raise the replay charge on the 26 tower chains about 26-fold (about
`1.5·10^10` units, above `2^33`), breaking the `2^-95` budget. The coordinator ruled option (a).

### Option (a), done (gate sj7-g8)

- `CtInWR.ctInWR C toT iP iA f lbl cR lo hi k`: the traced run chain has root `cR` and length in block `k`'s span
  `[lo k, hi k)`. `ctInWR_disj` / `ctInWR_wdCT_disj` from the ordering `hrg : k₁ < k₂ → hi k₁ ≤ lo k₂`;
  `ctInWR_cov` is `ctInW_cov` at `cR` with the one added premise `lo k ≤ |τr| < hi k`.
- Twins through `FinJ4F.jrun_JH4F` (generic in `ctP`): `KnowJTR.jrun_JH4F_closed_cen_unitsR`,
  `KnowJTDR.jrun_JH4F_closed_JTR`, `CenDataJTR.jrun_JH4F_closed_JTcR`, `TwinJTR.J7FixedStmtVerifyDataTR` (fields `lo`,
  `hi`, `hrg` for `cr`, `hcr`; `hcovL` at `ctInWR`), `TwinJTR.jDeployed_verifyH_closed_JTR_le` (`≤ εJT qa`, the
  constant unchanged at `2^-95.289`), `TwinJTR.jDeployed_knowledgeSound_JTR` (same `hStmtReduce` / `hExtractSound`).
- The reduction lane should consume `TwinJTR.J7FixedStmtVerifyDataTR` and `jDeployed_verifyH_closed_JTR_le` instead of
  the `TwinJT` ones (same interface otherwise).

### `ForestJT` (gate sj7-g7)

`JRootT` = `run | tower | anchor | plan`; `stT key domain hL kO h64` (run `(key, startMsg domain)`, tower
`(some kO, startMsg firstOpeningProfile)`, anchor `(some kO, startMsg "b6b-source-bat-outer-anchor")`, plan
`(some kO, startMsg "b6b-native-tower-plan")`); `stT_inj` (needs `key ≠ some kO`; at J `keyJ_ne`), `stT_hst` (needs the
run domain's `hs`, which `JDeployedStmtRelParams` carries), `KsT key kO` (run key and `K_open`; `ksT_J`: inside
`KeySepJ.jKsJ` at J's pins), `forestJT`, `rootT_*` (the five distinctness facts). No block root exists.

## 2'. `J7FixedStmtVerifyDataTR` at J: field status

Constructed or constructible from gated pieces: `ι := JRootT`, `st`, `hinj`, `hst`, `Ks` (with `key = some litRunJ`,
`kO = litOpenJ`), `cR cT cA cP` and `hRT hAR hAT hPR hPT` (`ForestJT`); `hrg` for any ordered spans; the census code
premises and `hcap` (`LaterCodeJ`); `hεmax` and the later caps (`ConstJT`).

Open:
- `lo`, `hi` at J: block `k`'s run-chain span, and for `hcovL` the fact that block `k`'s bind state (the anchor's
  absorbed run state) is reached at a run-chain length in `[lo k, hi k)` (from the run's operation counts:
  `vSJ_ops_length`, the header and slot counts per block).
- `Wd` (WdJT) and everything reading it: `he`, `hround`, `hstab`, `hdis`, `hwin`, `hpfx`, `hcovL`, the twelve covers,
  `hRw`, `hRbud`, `heFst` / `heLat`, `hTwF` / `hTwL`. Note: the stage windows' `IsStLkWin` / `IsStSDWin` read the run
  prover `Ap`, so `Wd` is built per adversary (as the bundle already is).
- the replay heads (`hR_hd …`, `hposN`, `hrep`), `hBr`, `hcsIO`, `hSide`, the census structure's `PreOC` facts, `Jc`,
  `WdCen`, `hFCen`.

## Plan for the next session

1. `WdJT` by kind group, each sub-file at most about 800 lines: (i) census and the run-root block kinds (`M`, `Lk`, `Sc`
   via `CBBRB.IsBWinRB`; `Rel`, `IO` via `CBBURB.IsBUWinRB`) at `cR` with `kB := key`, `domain := cfg.domain`; (ii) the
   stage windows (`WinStL.IsStLkWin` / `IsStSDWin` at `CBGrd.gOps`, OUT-C's `CBOut`); (iii) the tower kinds at `cT`
   (`LaterKWin.IsLWinK` with `kB := some kO`, `domain := towerDom`; the first-rung and bind windows from
   `FirstCtAsm` / `BindWin`). Each kind's `WinOK` from `CBWd.winOK_*` gives `he` / `hround` / `hstab`.
2. `lo` / `hi` at J and the bind-position fact, then `hcovL` from `CtInWR.ctInWR_cov`.
3. The covers and charges (`hRbud`, `hBle`) from the windows' round lists.

## Session 4

Merged `claude/seal-red` (`AdaptRelJ`, `QUnitsJ`, `AdaptRunJ`, `AdaptDataJ`, `AdaptDeployedJ`; gated sred-g4, sred-g5)
by fast-forward to `38d8c1fc6`; the main line had nothing new.

| Commit | Files | Gate | Gate output SHA-256 |
|---|---|---|---|
| `87638fcbd` | `JRunSoundClosure/WdRunJ.lean`, `JRunSoundClosure/WdStgJ.lean` | sj7-g9 PASSED (1324 modules, 510 witnesses) | `15e4eb3db5ad6871a061ac057eecafadb585cf0ee93837b9fccb87cd4c0d0c76` |
| `8de3d171e` | root imports of `WdRunJ`, `WdStgJ` | root builds | |
| `c335776f7` | `JRunSoundClosure/WdTwJ.lean` | sj7-g10 PASSED (1325 modules, 511 witnesses) | `9c6fe951ae5106085570be0505c8294f40f1e2014a02a01ab51e1f9288167923` |
| `829edc48a` | root import of `WdTwJ` | root builds | |
| `cc3a50740` | `JRunSoundClosure/WdAsmJ.lean` | sj7-g11 PASSED (1326 modules, 512 witnesses) | `96def89ad041c36acdf781b5dbd024cb6e0e041ef7bce6bc18afce09121ea321` |
| `a4a5db7cc` | root import of `WdAsmJ` | root builds | |

### The window family `WdJT` (item 1)

- `WdRunJ.wdOf g`: the family whose window `w` is the one-window family `g w`; `WinOK`, `IsBWinRB`, `IsBUWinRB`,
  `IsCenWin` transfer (`WdStgJ`: `IsStLkWin`, `IsStSDWin`, `IsOutLkWin`, `IsOutSDWin`; `WdTwJ`: `IsLWinK2`), so
  `CBWd.wd_*` and the kinds' covers (`CBKindJ`, `CBStg`, `CBOut`, `FirstCtAsm`, `LaterCovW`) apply to it.
- One-window families with their data equations by construction and `WinOK` with every `winOK_bRB` / `winOK_bURB`
  premise discharged from the window cores (only public instance facts stay): `wM`, `wLk`, `wSc`, `wDef` (`Rel`, `IO`)
  on the run prover's block projection; `wCen`, `wStLk`, `wStSD` (IN-C at `CBGrd.gOps`), `wOutLk`, `wOutSD`; `wK2`
  (bind, first rung, later rungs: `CBTw.winOK_bindJ` / `winOK_ct` / `winOK_lj` apply at `wK2_is`).
- `WdAsmJ.wdJT gS gB` (213 windows from stage and per-block components), `wdJT_root` (`hroot`), `wdJT_ok`, `wdJT_he`
  (`he` at `εJ`), `wdJT_round`, `wdJT_stab` (`hround`, `hstab` in the bundle's form); per-kind caps at `εJ`.

Caps proved against `ConstJ` (units `2^-128`): `M` `maskEps 34 23 ≤ 3245831` (binding term `(3071/4096)^256 =
3245830.04`), `Sc` `scEps 5 ≤ 6`, `Rel` `5·scEps 80 ≤ 401`, `IO` `scEps 1 ≤ 2`, `Lk` `scEps 35422208 ≤ 37774697`,
later rungs at the BLOCK shapes `ljCapL ≤ 2^18 + 1` (`laterV2`: W2 `2^15` wide, `138` checks, radius `114619`;
positions terms about `11923`, `15617`, `12672`); stage: `2^19 + 1`, `2·scEps 4 ≤ 9`, `2^16 + 1`, `2·scEps 12 ≤ 25`.

**Finding (Lk cap).** `WinCapLS.jLkCap = scEps 2^26` is `67108864` units, ABOVE `capB .lk = 37774697`. The exact
`export_u1` count (`WdRunJ.lkE_u1J`: `5767168 + 2·14565376 + 2·262144 = 35422208`) is needed; with it the cap holds.
No budget change.

**Note (later rungs).** `ConstJ`'s per-block later cap `2^18 + 1` was the fold line only; the positions terms at the
block shapes are below it (`WdTwJ.ljCapL_blk_le`), so the cap and the later budget stand. (The joint tower's
`capLJ = 831351` is the census tower's W2 at `120` checks, a different shape.)

**Reduction lane's request (05:26Z, 05:30Z).** When building the census data: state `hPre_match` / `hPre_w2` uniformly
in the statement (every `s` and every frames with a `RunTrace` at `s`), and let `PreOC` read `(statement, frames)`.
The window constructions here are generic in the adversary, the run prover and the statement.

### `J7FixedStmtVerifyDataTR`: field status after session 4

Constructed or derivable from gated pieces: `ι`, `st`, `hinj`, `hst`, `Ks`, the four roots and their distinctness,
`hrg`, the census code premises, `hcap`, `hεmax`; `Wd := wdJT gS gB` with `hroot`, `he`, `hround`, `hstab` once the
components' `WinOK` premises are met (all component `WinOK` lemmas exist; caps at `εJ` proved for every kind except
`first` and `bind`).

Open:
- the components' instance data per block `k`: the `M` profile (`hdrLen_k`, `hdrSq_k`; `InstGeo.jcInst_pr`),
  `Zh_k`, `sH_k`, `eI_k`, `f_k := projOut o0 k ∘ Prod.fst`, LogUp's readers, the `Rel` / `IO` schedules, `jpos`, `F4`
  (all from `d.b4 k` and the run layout) and their public facts (`34 > 0`; slot degrees `≤ 5` by `WinCapJ.jPk_dmax`;
  define degrees `≤ 80`; `hN_u1`; `jpos < hdrLen`);
- the tower kinds' schedules and `CBTw`'s named code premises; the caps `εJ_first` (`2^21 + 1`), `εJ_bind` (`2`) at
  J's block first-rung geometry;
- `hdis`, `chs` / `hwin`, `hpfx`, `lo` / `hi` and the bind-position fact, `hcovL`, the covers, `hRw`, `hRbud`, `hBle`,
  `heFst` / `heLat`, `hTwF` / `hTwL`, the replay heads, `hBr`, `hcsIO`, `hSide`, the census data.

Round counts for `hRbud` (J100's `Rest100`, not yet tied to the windows): `Sc` `370` rounds `·6 = 2220`, `Rel` `426`
draws `·401 = 170826`, `IO` `38` draws `·2 = 76` units, all below `2^20`.

## Plan for the next session

1. `εJ_first`, `εJ_bind` at J's block first-rung geometry (`TowerBackend.blockFirstGeometry`), as `FirstJointJT`'s
   `εFirst_le_u` / `εBind_le_u` at the joint geometry.
2. The per-block instance data (`gB k j` at `d.b4 k`, the run layout's header counts) and the public facts, so
   `wdJT_ok` holds for every window; then `hdis` (bind windows' ranges), `chs := repJ` chains and `hwin`.
3. `lo` / `hi` and the bind-position fact; `hcovL` by `ctInWR_cov`.
4. Covers and charges (`hRbud` from the round counts above, `hBle`), then the census data with the reduction lane's
   statement-uniform form.

## Session 5

Merged the main line (nothing new) and `claude/seal-red` (fast-forward to `3066f8115`: `CenA`, `EvJointA`, `CenFirstA`,
`CenLaterA`, `FoldXJ`, `JrelLogJ`).

| Commit | Files | Gate | Gate output SHA-256 |
|---|---|---|---|
| `ed087c33a` | `JRunSoundClosure/CapFbJ.lean` | sj7-g12 PASSED (1335 modules, 521 witnesses) | `43997d1986b03b9b3005afc24a5f230fc9777ca7ac5c679a4180e83f46bf4556` |
| `dd0db910a` | root import of `CapFbJ` | root builds | |
| `2d6685fca` | `JRunSoundClosure/WdBlkJ.lean` | sj7-g14 PASSED (1336 modules, 522 witnesses; sj7-g13 passed before the `fxT` rename) | `c572029347e8836498bb00339af376aabaf7277dddd3b4b15d00b824443d7a6a` |
| `4175613ba` | root import of `WdBlkJ` | root builds | |

### Item 1 (done): the block first-rung and bind caps (`CapFbJ`)

J's block first rung (`firstRungV2`; the shapes `shpAV2`, `shpHV2`: width `2^20`, `275` checks, code `2^21`, radius
`524150`): `errR_le_first` / `errR_jfJL_le`: `errR ≤ εJ (.inr (k, .first)) = (2^21 + 1)·2^-128` (fold line binds;
positions `(1573001/2^21)^275 ≈ 2^-114.1`); `errB_le_bind` / `errB_jfJL_le`: `errB ≤ 2·2^-128` for `wT ≤ 2^60`. So
`CBTw.winOK_ct`'s and `winOK_bindJ`'s `hε` hold at `εJ`; ConstJ's caps stand; the constant is unchanged (`2^-95.289`).

### Item 2 (part): one block's eight windows (`WdBlkJ`)

`gRunJ` (block `k`'s windows: `M` `wM`, `Lk` `wLk` at export_u1's index types and escape count `35422208`, `Sc` `wSc`
at `dmax 5`, `Rel` `wDef` over `w16r2RelH` (4 + 1 layers, escape `80`), `IO` `wDef` over one `ioDefSchedJ` (escape
`1`); tower kinds given), **`gRunJ_ok`** (every window `WinOK`: `hN_u1`, `lkE_u1J`, slot degrees, `jcR4_hdeg` /
`jcH4_hdeg`, `w16r2RelH_dg`, `ioDefSchedJ_indDeg` discharged), **`gRunJ_cap`** (every cap `≤ εJ (.inr (k, j))`),
`gRunJ_root`, `hdm_jPk` (slot degrees at `jPk`). With `WdAsmJ.wdJT gS (fun k => gRunJ … (data k) (gT k))`,
`wdJT_ok`/`wdJT_he`/`wdJT_round`/`wdJT_stab` follow once the tower kinds' `WinOK` (item 3) are supplied.
Remaining public premises per block: the root start `hc`, `off kB = o`, `0 < nFunctionals` (at J `34`, `jPk_nFun`),
`jpos < hdrLen`, the certified relation/helper degrees `≤ 80` (`algSp_dg`, `helperU1_dg`), `S = 23` (`jcInst_pr`).

### FINDING (session 5): `b4.A` cannot be the same for every prover (finding 8 vs the covers)

`BlkInst4` carries the block prover `A`; `BlkInst4.atG` keeps it, and every block cover (`CBKindJ.cbM_cover`,
`cbRel_cover`, `cbLk_cover`, `cbIO_cover`, `cbSc_cover4`; `FirstCtAsm`, `LaterCovW`) needs, at the bundle's
`bi := jb4At … d.b4 G k`, `hrun : bi.A.run G = f (Ap.run G)` and `hlog : (bi.A.runLog G).2 = (Ap.runLog G).2` for
the adversary's run prover `Ap`. `JRelD` also reads `bi.A` (`BAcc`, `BSat`, `bcu`, `brt` via `cutsOf … bi.A G`). If
`b4` is fixed before the prover (reduction finding 8), two adversaries with different block outputs at one `G` cannot
both meet `hrun`, so the covers are unprovable for all but one prover. The windows themselves (item 2) read the run
prover, not `bi.A`, and are not affected. Options:
(a) `JrelJ` takes `bi` as a function of the transcript `(log, statement, frames)`, with `bi.A` the log-replay prover
    (queries the run log's questions in order, returns the logged output); then `hrun`/`hlog` hold at `G` and the
    covers' `∀ G'` premises (`hdec`, `hsq`) are about accepted outputs only;
(b) keep `b4` per prover and have `Jrel` read only what `JRelD` uses of `A` (its log and output at `G`) from the
    transcript: the same as (a) in effect, done in `JrelLogJ`;
(c) change `RelInst.JRelD` to read the block cuts from the frames instead of `bi.A` (edits existing files).
Recommendation: (a)/(b), in the reduction lane's `JrelLogJ`. Not FOR VICTOR (no constant change).

### `J7FixedStmtVerifyDataTR`: field status after session 5

New since session 4: the first-rung and bind caps (`CapFbJ`); every run-root block window `WinOK` at J's schedules
with caps `≤ εJ` (`WdBlkJ`). Still open, in order: (2b) the assembly `wdJT gS (fun k => gRunJ … (data k) (gT k))`
with the per-block data from `d.b4 k` (`jp`, `jpos`, `F4`) and `InstGeo.jcInst_pr`; (3) the tower kinds' `WinOK`
(`winOK_ct`: `henc`, `hdm`, `h2`, `hmca` from `B6bFirstSound.firstCode_facts` at `firstRungV2` with `ptsK` injective,
`LaterCodeJ.ptsK_inj_of`; `winOK_bindJ`; `winOK_lj`'s `hRl`); (4) `hdis`, `chs`/`hwin`, `hpfx`; (5) `lo`/`hi`,
`hcovL`; (6) the covers (blocked in form by the session-5 finding on `b4.A`); (7) `hRw`/`hRbud`; (8) `hBle`;
(9) the census data in the statement-uniform form (`CenA.J7CensusA`: `PreOC` on `(statement, frames)`, `hPreM`, `hPreW`).

## Plan for the next session

1. Item 2b: the assembled family at J (a file `WdJ`): `gB k := gRunJ … ((d.b4 k).jp-data) (gT k)`, `wdJT_ok`, `wdJT_he`,
   `wdJT_round`, `wdJT_stab`, `wdJT_root` at `rtJ cR cT`, with the stage components `WdStgJ`.
2. Item 3: `winOK_ct` at `jfJL` on `shpAV2` (`firstCode_facts firstRungV2`, `ptsK_inj_of`), `winOK_bindJ`, `winOK_lj`.
3. Items 4-5, then 7-8; item 6 after the reduction lane answers the `b4.A` finding; item 9 last.

## Session 6

Merged the main line (nothing new) and `claude/seal-red` (fast-forward to `b62933dba`: `JrelLogLJ`, `JDeployedU`; then
`b80080145`: `JrelLogBJ`, the log-replay block instances `b4Prv` / `b4Log`, gate sred-g10).

| Commit | Files | Gate | Gate output SHA-256 |
|---|---|---|---|
| `a8c70d577` | `JRunSoundClosure/WdJ.lean` | sj7-g15 PASSED (525 witnesses) | `09df437eeda3f5f749233a98820e9684801bf118d5604bcc1ba890919a916f90` |
| `021fd8cfe` | root import of `WdJ` | root builds | |
| `63768913f` | `JRunSoundClosure/TwOkJ.lean` | sj7-g16 PASSED (527 witnesses) | `e897782f09a530cdc170c4eee7b694e426f7d05eff3f118b76e085a6284809f9` |
| `f4d7ff4b5` | `JRunSoundClosure/HdisJ.lean` | sj7-g17 PASSED (528 witnesses) | `57d6c42da24608cb5759d0966020d6a5969fdcce37bb0a68a6301754a0c329c9` |
| `654eb6411` | root import of `TwOkJ` | in sj7-g17 | |
| `cacc49ff3` | `JRunSoundClosure/ChgPotJ.lean` | sj7-g18 PASSED (529 witnesses) | `62dd7ab84a4272c323b4a4b2433ccff076379698df5a07ab1d4dcf2e7e032a31` |
| (next) | root imports of `HdisJ`, `ChgPotJ` | root builds | |

### Item 2b (done): the assembled family (`WdJ`)

`wdJ = WdAsmJ.wdJT gS gBJ`, block `k`'s windows `WdBlkJ.gRunJ` at `J := (b4 k).jp`, `(b4 k).jpos`, `(b4 k).F4`, the `M`
profile `prJ` (`S = 23`, `hdrLen := (b4 k).hdrLen`), relation layers `algSp`, helper layer `spHU1`, on J's forest
`ForestJT.stT` at root `JRootT.run`. `gBJ_ok` discharges every per-block public fact: root start (`stT_run`), offset
(`o := off key`), `34` functionals (`jPk_nFun`), `jpos < hdrLen` (`jpos_lt_hdrLen` from the run engine's pins
`hjpos : (b4 k).jpos = Rt.hdr.length + 1`, `hhl : (b4 k).hdrLen = Rt.hdrLen bl k`), slot degrees `≤ 5`, relation and
helper degrees `≤ 80`, `S = 23`. Pins kept: `hP : (b4 k).jp.P = jPk … k`, the header bounds of `jcInst_pr`.
`wdJ_root`/`wdJ_ok`/`wdJ_he`/`wdJ_round`/`wdJ_stab`: the bundle's `hroot`, `he`, `hround`, `hstab`.

### Item 3 (done): the tower kinds' `WinOK` (`TwOkJ`)

`winOK_ctJ` (first rung on `cT`, `csT` at `jfJL` on a source shape of code `2^21`, `275` checks, radius `ljRad`:
`henc`/`hdm`/`h2`/`hmca` from `ljCode_facts` with `ptsK` injective by the existing `FourCut.D4RX.twoAdicRoot21_toGF`,
`hε` from `CapFbJ`, `hgy` from `FirstCtStab.gyF_fam` at `jfJL`'s reader, `jfLab_w2`); `winOK_bindV` (`errB`);
`winOK_ljV` (block later rungs at `laterV2`: `hRl` from `LaterRbrJ.ljCsF_rbr` with `ljCodeV`, new
`twoAdicRoot16_toGF`; cap `ljCapL_blk_le`). `jfShp_A`/`jfShp_H`: J's source shapes meet the premises. Left per window:
root start, head shape, heads bound, `0 < sHd`, `1 ≤ sEnt`, position order, the bind's root-reader positions.

### Item 4 (part): `hdis` (`HdisJ`)

FINDING (resolved by `CBSeg`'s existing ruling): the bind window `wK2` has range `csIn sEnt` (unbounded above) and
`sgJB` puts it in block `k`'s segment, so `hdis` fails on the unbounded family. The bundle's `Wd` must be
`wdB := bndW (wdJT gS g) (ubJ hi)` (bind window cut at `hi k`). `wdB_ok` (WinOK when the bind heads carry fewer than
`hi k` items), `hdisJ` / `wdB_hdis` (from ranges, OUT-C as the unbounded top segment, the bundle's own `hrg`),
`gBJ_rg` (J's run-root kinds inside `[lo k, hi k)` from `lo k ≤ hdrLen_k`, `eI k ≤ hi k`). The same `lo`/`hi` serve
`hcovL`'s `ctInWR`. Natural choice: `lo k := Rt.hdrLen bl k`, `hi k := lo (k+1)`, OUT-C from `hi 25`.

### Item 7 (part): `hRw` (`ChgPotJ`, gate sj7-g18)

`cW_le_pot` / `cW_le_potU`: a window's charge on any listed chain is at most its skeleton's round potential
`potSk sk = Σ n_k·ε_k` (`CountW16Chain.vSumFrom_chargeC_nil_le`), for single and union (`Σ_{i<n}`) skeletons. So `hRw`
holds at `bR w := potSk (skeleton of w)`; `hRbud` is the numeric comparison per kind (`RelW16Pos.sqSk_charge` gives
`potSk (sqSk sxs) = sqND sxs·fibC/|Dig|` for `Lk`, `Rel`, `IO`; `Sc` via `slotSubs`; `M` via `maskCSubX`).

### Coordinator notes received (06:55Z)

- Stage covers: `hcl : ∀ G, CloseIn …` is unsatisfiable; restate in twins as `CloseIn G → …` at each oracle; the mass
  of `Pr[accept ∧ ¬CloseIn]` goes to the reduction lane's `εX`.
- Covers (item 6) at `JrelLogBJ.b4Prv` (`b4Prv_run`, `b4Prv_log` give `hrun`, `hlog`).
- D109: J v2 changes only the Merkle leaf (salted `H(salt ‖ column)`); keep statements generic in the leaf hash.

### Field status after session 6

Constructed: `ι`, `st`, `hinj`, `hst`, `Ks`, roots and distinctness, `hrg`, `Wd := wdB …` with `hroot`, `he`, `hround`,
`hstab` (given the stage windows' WinOK and the tower windows' positional premises), `hdis` (given the range facts),
`hRw` (at `bR := potSk`), census code premises, `hcap`, `hεmax`.
Open, in order: (7b) `hRbud` per kind (skeleton round counts vs `budN`); (8) `hBle`; (4') `chs`/`hwin`, `hpfx`;
(5) `hcovL` at `ctInWR`; (6) covers at `b4Prv`, stage covers with `CloseIn G → …`; the stage windows' assembly `gS`
(WinOK premises of `WdStgJ`); (9) census data; replay heads, `hBr`, `hcsIO`, `hSide`, `heFst`/`heLat`, `hTwF`/`hTwL`.

## Plan for the next session

1. `hRbud`: per kind, `potSk` of the skeleton ≤ `budN` (`sqSk_charge` + `sqND` of `lkSxB` / `defSx` at J; `Sc` slot
   rounds `370·6`; `M`: one mask sub-protocol, `n` rounds · `maskEps`); then `hBle`.
2. The stage windows' assembly `gS` (`WdStgJ`'s WinOK premises at IN-C/OUT-C's parameters).
3. `chs`/`hwin`/`hpfx` and `hcovL` at `lo k := Rt.hdrLen bl k`.
4. Covers at `JrelLogBJ.b4Prv` (stage covers with `CloseIn G →`), then the census data.

## Session 7

Merged the main line (`ZK60_D109_SALTED_LEAF_BRIEF.md`, D109 in the decisions register) and `claude/seal-red`
(`JDeployedUX`, gated sred-g12).

| Commit | Files | Gate | Gate output SHA-256 |
|---|---|---|---|
| `9917a36b5` | `JRunSoundClosure/StgClJ.lean` | sj7-g19 PASSED (531 witnesses) | `5b7aec73a5d19c8033f1913600392f4e95fc8e28f40127acd068da07e163af0a` |
| `3b212a0b2` | root import of `StgClJ` | root builds | |
| `2ecf41e6c` | `JRunSoundClosure/RbudJ.lean` | sj7-g20 PASSED (532 witnesses) | `f4f716c27b6f9f31260f40e41cb50341a3d54b94781f997e30b6cc508fb644e1` |

### Item 1 (done): IN-C's input closeness per oracle (`StgClJ`)

`CloseInJ Hdr tag L h64 key domain hs hL s lg` (posted to the reduction lane 07:11Z): `CloseIn` of IN-C's input code
at radius `768` inside `exX eo`, rows `exU eo`, `eo := epxOps tag L h64 key domain hs hL abRdIn 11 6 lg s`; the term of
`cbInSd_cover`'s `hcl` and `CbInX`'s third conjunct, read on a log. `closeInJ_ret` (window prover's log = run prover's);
`cbInSd_coverC` (the cover with `CloseInJ … →` per oracle); `hcInSd_cl` (such a cover is the bundle's `hcInSd` at
`InSat' := InSat ∨ ¬ Cl`); `jrelD_cl`; `prH_split_cl` (`Pr[acc ∧ ¬Rel] ≤ Pr[acc ∧ ¬Rel'] + Pr[acc ∧ ¬Cl]`). No twin
of the closure chain is needed for the closeness: the reduction lane instantiates `d.InSat` at `InSat'` and splits.

### Item 2 (done): `hRbud` (`RbudJ`), FINDING 16 and the budget-generic chain

Potentials at J (units `2^-128`, `scEps d ≈ d` units): `M` `3·maskEps 34 23 ≤ 3·3245831`; `Lk` `scEps(3·35422208)`;
`Sc` `≤ scEps 1850` (J's slot list, decided); `Rel` with helpers `≤ scEps 170400`; `IO` `scEps 38`; bind one round at
`errB ≤ 2`; OUT-C LogUp `scEps(2·2^16)`; the two stage slot-and-define windows `≤ scEps Nd` from their counts.
`bRJ NdI NdO`, `hRbudJ` (every window within `budNC` for `NdI, NdO ≤ 1048000`).

FINDING 16 (ruled option (b)): IN-C's LogUp window has `m = incHeadDraws = 15` rounds at `2^19`, not the `3`
`ConstJ.budS .inLk` counted. `RbudJ.budNC` corrects that entry to `15·(2^19 + 1)`; `Σ budNC = 3909225842`.
Budget-generic chain: `ConstJB` (`hBRL_J_CTB`, `rhsJ_unitsB`, `runCB`, `totCB`, `εJB`, `totJB_le`, `εJB_le_d105`;
`totCB_NC`: `7034763766` units = `2^-95.2877`, margin `1555170826`), `Stages/KnowJTB.jrun_JH4F_closed_cen_unitsB`,
`Stages/KnowJTDB.jrun_JH4F_closed_JTB`, `Stages/CenDataJTB.jrun_JH4F_closed_JTcB` (all generic in `bud`, `Bd`,
`hbud`, `hbT`), `TwinJTB.J7FixedStmtVerifyDataTB` (`hRbud` against `budNC`),
**`TwinJTB.jDeployed_verifyH_closed_JTB_le`** (`≤ εJB 3909225842 qa`), `jDeployed_knowledgeSound_JTB`.
The reduction lane should switch from `TwinJTR` to `TwinJTB`.

| Commit | Files | Gate | Gate output SHA-256 |
|---|---|---|---|
| `d4c9c1ec6` | `ConstJB.lean`, `Stages/KnowJTB.lean`, `Stages/KnowJTDB.lean`, `Stages/CenDataJTB.lean`, `TwinJTB.lean` | sj7-g21 PASSED (537 witnesses) | `3a66c4c01a654ac5eaabb061ce806a943caf70751590c633f910bae50698a5e1` |
| `13b570691` | root imports of `RbudJ` and the five files above | root builds | |

### Field status after session 7 (bundle `TwinJTB.J7FixedStmtVerifyDataTB`)

Constructed or derivable: as after session 6, plus `hRbud` at `bR := bRJ NdI NdO` (`RbudJ.hRbudJ`), given the stage
slot-and-define counts `NdI, NdO ≤ 1048000`; `hcInSd` in its closeness-per-oracle form (`StgClJ`).
Open, in order:
1. `hRw` at `bR := bRJ`: `ChgPotJ.cW_le_pot` / `cW_le_potU` through the family wrappers (`wdB_e`, `wdJT`, `wdOf`) to each
   component window's `e`, then the per-kind potentials of `RbudJ` (pins: `hP`, `jPk_slots`, `jPk_draws`, `lkE_u1J`).
2. `NdI`, `NdO` closed at J (IN-C and OUT-C stage geometry, `WinStS.stSch` and `stgDefsV` at J's `IncPub`/`OutcPub`;
   the define parts are `≤ 4·80·451`, `≤ 8·80·451` by `Rest100.stgDefIn_le`/`stgDefOut_le`).
3. `hBle` (`≤ 2^25`): needs the census tower window `WdCen` (with item 9).
4. `gS` (the stage windows' WinOK premises of `WdStgJ`), `chs`/`hwin`/`hpfx`, `hcovL` at `ctInWR` with
   `lo k := Rt.hdrLen bl k`, `hi k := lo (k + 1)`.
5. Covers at `JrelLogBJ.b4Prv` (the IN-C cover through `StgClJ.cbInSd_coverC`), census data (statement-uniform), the
   replay heads, `hBr`, `hcsIO`, `hSide`, `heFst`/`heLat`, `hTwF`/`hTwL`; then the bundle at J.

## Plan for the next session

1. `hRw` for `wdB` at `bRJ` (a file `RwJ`), then `NdI`/`NdO` at J.
2. `gS`, `chs`/`hwin`/`hpfx`, `hcovL`.
3. Covers at `b4Prv`; census data; `hBle`; the remaining fields; the bundle `J7FixedStmtVerifyDataTB` at J.

## Session 8

Merged the main line (nothing new) and `claude/seal-red` to its gated root import `a4747b52c` (sred-g16: `FarClJ`,
`ZeroDoomJ`, `ZeroCovJ`, `ZeroCostJ`).

| Commit | Files | Gate | Gate output SHA-256 |
|---|---|---|---|
| `2f9045847` | `JRunSoundClosure/RwJ.lean`, `JRunSoundClosure/NdJ.lean` | sj7-g22 PASSED (549 witnesses) | `684ea9e9b685ffaecfac478211c55793bd40cb7540c7edcac68a32b9db5aefad` |
| `9fd5ff929` | root imports of `RwJ`, `NdJ` | root builds | |
| `9ac5ef78c` | `JRunSoundClosure/GsJ.lean` | sj7-g23 PASSED (550 witnesses) | `278ce58c46130acbbcd6c743514fa70345fecab8fd931fa93789c31729511274` |
| (next) | root import of `GsJ` | root builds | |

### Item 1 (done): `hRw` at `bR := bRJ` (`RwJ`)

`EPot Wd w b`: window `w`'s error is `Σ_{i<n} csE Wr (sk i) εmax toT` with `Σ potSk (sk i) ≤ b`. `cW_le_ePot`
(`ChgPotJ.cW_le_potU`), `hRw_of_ePot` (the bundle's `hRw` from `EPot` at every run-root window), `ePot_wdB` (through
`HdisJ.wdB`: `bndW` cuts only ranges, `wdOf` reads components at `()`). Block kinds at J: `ePot_wM`, `ePot_wLk`
(exact count `lkE_u1J`), `ePot_wSc`, `ePot_wRel`, `ePot_wIO`, `gRunJ_ePot`, `gBJ_ePot` (pins `hP`: `34` functionals,
`jPk_slots`, `drwJ`). Bind: `ePot_bindK2` (`wK2` with `[⟨a, Jf.R₁, Jf.errB⟩]`, one round, `CapFbJ.errB_le_bind`).
Stage windows: `ePot_wCen`, `ePot_wStLk`, `ePot_wOutLk` (`scEps (m·e)`), `ePot_wStSD`, `ePot_wOutSD` (`scEps Nd`).
**`RwJ.hRwJ`**: the bundle's `hRw` for `wdB gS (gBJ …) hi` at `bRJ NdI NdO`, given each stage component's `EPot` at
`bRJ (.inl s)` (from the stage lemmas once `gS` is fixed), each block's bind `EPot` at `2·uJ` (`ePot_bindK2`) and the
`first`/`later` windows off the run root.

### Item 2 (done): `NdI = 267`, `NdO = 666` (`NdJ`)

`ndSD_eq`: a stage slot-and-define window's count is `Σ_{k<slots} stgN k·d_k + Σ_{k drawing} draws k·dg k`.
`ndI_J` (IN-C at `clog2 inEpWords = 8`, `tiLog = 12`, `vocLog = 17`, `lt = 12`: slots `177` + defines `90` = **267**),
`ndO_J` (OUT-C at `dBits = llo = ldo = ltab = lt = 12`: slots `292` + defines `374` = **666**), premises exactly the
covers' (`StgSame P0 …`, the stage numbers). `ndI_J_le`: `≤ 2^20`, so the reduction lane's zero-event cost assumption
holds (CONFIRMED, with margin: 267 vs 1,048,576). `hRbudJ_J`: `hRbudJ 267 666`.

### Item 4 (part): the stage components `gSJ` (`GsJ`)

`gSJ`: census `wCen`; IN-C LogUp `wStLk` (`m = 15`, `e = emax = 2^19`), IN-C slots-and-define `wStSD` (`m = 15`,
`dg = sshDgI`, `emax = 4`), both on the guarded operations `gOps N`; OUT-C LogUp `wOutLk` (`m = 2`, `e = emax = 2^16`),
OUT-C slots-and-define `wOutSD` (`dg = sshDgO`, `emax = 12`). `gSJ_root`; **`gSJ_ePot`** (every stage window within
`bRJ 267 666`: this is `RwJ.hRwJ`'s `hS`, so the bundle's `hRw` holds at `bRJ 267 666`, within `budNC` by
`NdJ.hRbudJ_J`); `εSJ`, `nSJ`, `gSJ_cap` (against `εJ`); **`gSJ_ok`** (`WinOK` at `(εSJ s, nSJ N s)`, the define
escape counts `defE_I`/`defE_O` and slot degrees `slDeg` discharged at J from `StgSame` and the stage numbers).
Left in `gSJ_ok` (public stage facts): root start, `off kS = o`, the head runs' and define runs' `Rbr`, the readers'
`VwLoc`, the positions `hws`/`hwk`. The stage parameters (`hdrI`, `ΛI`, `s0I`, `P0I`, `hostI`, `ΦI`, `FI`, `s1I`, and
OUT-C's) are to be taken from the covers' instantiation at J (item 6): `CBStg.cbInSd_cover` (`P0`, `15`,
`Rt.hdr.length + 4`, `stgHostIn`, `sshΦIC …`, `stgFstIC …`, `s1`), `CBOut.cbOutLk_cover` / `cbOutSd_cover`.
Consistency note: the family has ONE step rule `Wf`; IN-C's covers take `wRunJ cIn tl` for any `tl`, OUT-C's
`wRunJ cIn (replicate gO 1 ++ tl)`, so choose `Wf := wRunJ cIn (replicate gO 1 ++ tl0)` for both.

### Field status after session 8 (bundle `TwinJTB.J7FixedStmtVerifyDataTB`)

Constructed or derivable: as after session 7, plus `hRw` at `bR := bRJ 267 666` (`RwJ.hRwJ` with `GsJ.gSJ_ePot` and
`RwJ.ePot_bindK2`), `hRbud` at the same `bR` (`NdJ.hRbudJ_J`), the stage components `gS := gSJ …` with roots, caps and
`WinOK` up to the public stage facts listed above.
Open, in order:
1. `hBle` (`BCen ≤ 2^25`): needs the census tower window `WdCen` (census data).
2. `gSJ_ok`'s public stage facts at the covers' parameters; then `wdB_ok` / `hround` / `hstab` / `he` for the whole
   family at `gS := gSJ`.
3. `chs`/`hwin`/`hpfx` (FINDING 15 option (a): `CBChs.lpParse`, `headsRB_pfx`), `hcovL` at `ctInWR` with
   `lo k := Rt.hdrLen bl k`, `hi k := lo (k + 1)`.
4. Covers at `JrelLogBJ.b4Prv`; census data; replay heads, `hBr`, `hcsIO`, `hSide`, `heFst`/`heLat`, `hTwF`/`hTwL`;
   the bundle.

## Plan for the next session

1. Fix the stage parameters from the covers (`cbInSd_cover`, `cbStLk_cover` at IN-C, `cbOutLk_cover`,
   `cbOutSd_cover`) and discharge `gSJ_ok`'s `Rbr`/`VwLoc`/position facts there (look for the covers' own proofs of
   them in `CBStg`, `CBOut`, `WinStL`, `RunStgAlgList`); assemble `wdB gSJ gBJ hi`'s `WinOK` (`HdisJ.wdB_ok`).
2. `chs`/`hwin`/`hpfx`, `hcovL`.
3. Census data with `WdCen` and `hBle`; covers at `b4Prv`; the remaining fields; the bundle at J.
   Leads: `RunStgShieldLu.stgLkSqV_rbr` (Rbr from per-round `EscapesWithin`); the J-level `hLuStg` premise of
   `RunStgShieldTopSJ` / `RunStgShieldClSJ` (IN-C `stgLkSqV 15 (pf.off 0 + 5) eI AbsS ΛI`, OUT-C
   `stgLkSqV 2 (pf.off 27 + 2) eO AbsS ΛO`); reconcile its `hdrLen` with the covers' `Rt.hdr.length + 4`.
   Reduction lane 08:57Z (sred-g17, `bec936d59`, FINDING 17): build the bundle's `hcInSd` with
   `ZeroClJ.hcInSd_clZ` from a `cbInSd_coverC`-shaped cover and a `ZeroClJ.cbInSd_coverZ`-shaped cover; the
   reduction lane takes `d.InSat := (InSat ∧ ZeroInJ …) ∨ ¬ CloseInJ …`. Merge `claude/seal-red` once its root import
   is announced gated.

## Session 9

Merged the main line (nothing new) and `claude/seal-red` (`e0e1839f4`, root import of `ZeroClJ`, `OwnLogJ`,
`SplitJTZ`, gate sred-g17; then its record `c9ee1cac8`). The session was cut once by a Claude Code restart (the first
check of `GsOkJ` was killed, exit 143; re-run clean).

| Commit | Files | Gate | Gate output SHA-256 |
|---|---|---|---|
| `8fff3fecd` | `JRunSoundClosure/GsOkJ.lean` | sj7-g24 PASSED (554 witnesses) | `66ce632d243b59a85f6601854cab363e30e46c23153f37d6f03f248a1111fbc8` |
| `4f13f77c9` | root import of `GsOkJ` | root builds | |
| `7f27bbd75` | `JRunSoundClosure/CBOutS.lean` | sj7-g25 PASSED (555 witnesses, 1287 modules) | `6fa879fe5c78ee345e782783473bf36afc93ced716ec11d07e52d09823ac7a71` |
| `09158d972` | root import of `CBOutS` | root builds | |

### Item 1 (done for the stage windows): `gSJ_ok`'s premises at the covers' stage parameters (`GsOkJ`)

`gSJc`: `GsJ.gSJ` at offset `0` and the covers' stage data: IN-C at header `H` (at J `Rt.hdr.length + 4`), LogUp
`jcsi_ΛI … H xJ pos` from start `H + 1`, `sshΦIC` / `stgFstIC` (`jCsIOI … endpointClaim`, `ogStage`) from `H + 20`,
`stgHostIn`; OUT-C at header `hdrO`, LogUp `shd_ΛO … hdrO` from `hdrO + 1`, `sshΦO` / `stgFstO` (`jCsIOO`) from
`hdrO + 8`, `stgHostOut`. **`gSJc_ok`**: every stage window `WinOK` at `(εSJ s, nSJ N s)`, with every `Rbr`, `VwLoc` and
position premise discharged by `WinStJ` (`stInLk_hR`, `stOutLk_hR`, `stInSD_hR`, `stOutSD_hR`, `stInLk_hΛ`,
`stInSD_hΦ`, `stInSD_hF`, `stOutLk_hΛ`, `stOutSD_hΦ`, `stOutSD_hF`, `stLk_ws`, `stDef_ws`, `stDef_wk`). Left: public
facts (`st c = (kS, …)`, at J `ForestJT.stT_run`; `off kS = 0`; `pos < H + 1`, at J `WinStJ.stIn_rootPos`;
`pos < hdrO + 8`, the OUT-C cover's `hpos8`; `n0 ≤ H + 20`, `n0 ≤ hdrO + 8`; `StgSame`; `lt ≤ ogStage.lc`;
`V ≤ 2^17`; `U² = 7`; the stage numbers). `gSJc_root`, `gSJc_ePot` (within `bRJ 267 666`), `gSJc_cap`.

### FINDING 19 (09:25Z): the OUT-C covers' window start is before OUT-C's root

`CBOut.cbOutLk_cover` and `cbOutSd_cover` fix both OUT-C windows' start at `sI = |(Rt.preOps … 26)| = hdrO − 2`
(their `hsI`, and `hO : |preOps| + 2 = hdrO`). OUT-C's `A` root is absorbed at `hdrO`; `shd_ΛO … hdrO` reads it
(`RunFSO.jcsf_vwLoc_ΛO` needs `hdrO < n`) and the define polynomials read up to `hdrO + 6`. So `VwLoc sI`, the
`hstab` premise of `CBOut.winOK_outLk` / `winOK_outSd`, has no proof at `sI = hdrO − 2`: windows placed where the
covers cover them are not `WinOK`, and windows that are `WinOK` (`GsOkJ`, at `hdrO + 1` / `hdrO + 8`) are not covered
by the existing covers. `WinCvStL.stOutSDCover` itself allows any `s1, s2 ≤ hdrO + 9`; only the `CBOut` wrappers pin
`sI`. Constant unchanged. Options:
(a) twins `cbOutLk_coverS` / `cbOutSd_coverS` in a new file of mine at a start `s ≥ sI` with head count `sH'`
    (`OKOut … sH' s N`): the proofs reuse `outF_ev`, `bR_start`, `out_parse_eq` (public) and `everSt_from_aux`,
    `out_w1_to_wRunJ` (private, via `open private`; `out_w1_to_wRunJ`'s `hca` only needs `|pre| ≤ c.a`, which
    `s ≥ sI` gives); the new piece is the head count: past `zhOut` every OUT-C operation is a one-item head, so
    `sH' := |zhOut| + (s − sI)` gives `s` items (estimate about 300 lines);
(b) the same twins with the head-count fact `(heads.take sH').items.length = s` as a named per-output premise (an
    instance fact, like `hsI`), proved later.
Recommendation (a). Not FOR VICTOR.

**Ruled option (a) (coordinator, 09:50Z); done (`CBOutS`, gate sj7-g25).** `cbOutLk_coverS` / `cbOutSd_coverS`: `CBOut`'s
covers with the start `sI` free above the boundary `sB = |P0 ++ blocks|` and the head count `sH = |zhOut| + (sI − sB)`;
`cbOutSd_coverS` takes the LogUp start `sL` separately (both `≤ hdrO + 9`). The head count is proved
(`out_head_len_s`, from `itemsAll_len`: a well-stepped parse's lifted heads carry `|stpsOps Z|` items, and `liftF_len`);
the bound `sI ≤ |ops|` it needs comes from the window's event (`EvStLkJ` / `EvStSDJ`'s `s0 ≤ |ops|`). `CBOut`'s private
helpers are reached by `open private`. At J: `sI := hdrO + 1` (LogUp), `hdrO + 8` (slots + define), as in `GsOkJ`.

### Field status after session 9

New: the stage components' `WinOK` with every window premise discharged (`GsOkJ.gSJc_ok`). Open, in order:
1. The whole family's `WinOK` (`HdisJ.wdB_ok` over `WdJ.wdJ_ok` at `gS := gSJc …`, root `JRootT.run`): needs the tower
   kinds' `WinOK` (`TwOkJ`; left per window: root start, head shape, heads bound, `0 < sHd`, `1 ≤ sEnt`, position
   order, the bind's root-reader positions) and `nT k .bind < hi k`.
2. The OUT-C cover twins (FINDING 19): done (`CBOutS`).
3. `hBle`: no concrete census window `WdCen` exists in the tree (only `J7CensusT`'s field); the bound needs `WdCen`
   (`IsLWinK2` at `ljCsF`), then `RepJ.vTotF_le_win` with `ChgPotJ.cW_le_potU` over `ljCsF`'s skeletons (W2, W3,
   BASE rounds at their errors; estimate about `3.5·10^6` units against `2^25`).
4. `chs`/`hwin`/`hpfx` (run chain `CBChs.runHd`; IN-C's single steps are well stepped by `CBStg.cbIn_hok`, so
   `heads_lp_pfx` applies once IN-C's operations are a prefix of the run's; OUT-C's `headsOut` is well stepped by
   `OKOut`), then `hcovL`.
5. Covers at `b4Prv` (`hcInSd` via `ZeroClJ.hcInSd_clZ`), census data, replay heads, `hBr`, `hcsIO`, `hSide`,
   `heFst`/`heLat`, `hTwF`/`hTwL`; the bundle.

## Plan for the next session

1. (done: `CBOutS`.)
2. `wdB`'s `WinOK` at `gSJc` (a file `WdOkJ`), with `TwOkJ`'s positional premises discharged where J fixes them.
3. `chs`/`hwin`/`hpfx`, `hcovL`; then `WdCen` and `hBle`; then the covers and the remaining fields.

## Session 10

Merged the main line (nothing new) and `claude/seal-red` (`ce4243c72`, root import of `InLenJ`, `FarTightJ`, `FarOwnJ`,
`FarFoldJ`, `AdaptRunJRB`, `AdaptDataJRB`, gate sred-g18; record `a6c395a25`) as `9a8ecbedc`.

| Commit | Files | Gate | Gate output SHA-256 |
|---|---|---|---|
| `d620f3c16` | `JRunSoundClosure/WdOkJ.lean` | sj7-g26 PASSED (562 witnesses) | `475c78ebc82d2cc8134cf46ef5be86f5c4b385514e9a0482bb8e92e6cafeb5b4` |
| `f4bf649d5` | root import of `WdOkJ` | root builds | |
| `0a81db737` | `JRunSoundClosure/CenWinJ.lean` | sj7-g27 PASSED (563 witnesses, 1295 modules) | `6bc7eba96b6b18e38d3f520b0b25c41f76a06fdc36ee101c532152f932a34913` |
| `5e45abdfe` | root import of `CenWinJ` | root builds | |

### Item 1 (done): the whole family's `WinOK` (`WdOkJ`)

`wdBJ` (the bundle's `Wd`): `HdisJ.wdB (GsOkJ.gSJc …) (WdJ.gBJ … gT) hi`, the stage components on `JRootT.run` at stage
key `key` (`Or.inl rfl : KsT key kO key`). **`wdBJ_ok`**: every window `WinOK` at
`(εOfJ εSJ (εBJ … εTJ), nOfJ (nSJ N) (nBJ eI nT))`, `εTJ k j := εJ (.inr (k, j))`, from `gSJc_ok`'s public facts,
the pins `hjpos`/`hhl`, the tower kinds' `WinOK` at `εTJ` (exactly what `TwOkJ.winOK_ctJ` / `winOK_bindV` /
`winOK_ljV` prove for `wK2` windows) and the cut `nT k .bind < hi k`. **`wdBJ_round`**, **`wdBJ_stab`**, **`wdBJ_he`**
(at `εJ`, `|K| = p²`, caps `gSJc_cap`), **`wdBJ_root`** (`rtJ JRootT.run JRootT.tower`, given the tower windows'
roots): the bundle's `hround`, `hstab`, `he`, `hroot`. The cut: `nTB nT hi` sets the bind window's heads bound to
`hi k − 1` (`nTB_bind_lt`, from `0 < hi k`); that bound is the `hhb` premise `winOK_bindV` takes at `n := hi k − 1`
(the bind window's heads stay in block `k`'s span). Spans: `loJ k := Rt.hdrLen bl k`, `hiJ k := Rt.hdrLen bl (k + 1)`,
`hiJ_pos`, **`hrgJ`** (the bundle's `hrg`, from `jBlksLen_mono`).

### Item 3 (done, numeric part): census window and `hBle` (`CenWinJ`)

`wCenJ` (`WdCen`: `WdTwJ.wK2` at `LaterFamJ.ljCsF`, root `c`, start `a2 − 1`; `wCenJ_is` is the census bundle's
`hwinCen`), `chsCenJ o := [(c, hd o)]` (one chain; `chsCenJ_heads` = `hchsCen`, `chsCenJ_len` = `hℓCen` at `nH`,
`chsCenJ_fLen` = `hnVCen` at `nH + 1`). `ljCsF_ns`: the six members' rounds are `r₂+2, 1, r₃+2, 1, 1, 1` (rungs `k + 3`,
BASE `2`), so `ljCsF_rounds = r₂ + r₃ + 8`; `potSk_le` + `LaterPlug.ljSix_eps` give `potSk ≤ (r₂ + r₃ + 8)·εmax`
(`potSk_ljCsF_le`); `vTotF_one_le` + `wCenJ_bnd`: the bundle's `hBCen` at `BCen := bCenJ s2 s3 εmax`. **`hBle_J`**: at the
joint shapes (`rowVars` 6 and 5, `jointRounds = 19`) and `εmax ≤ capLJ` units (the bundle's `hεmax`),
`BCen ≤ 19·831351 = 15795669 ≤ 2^25` units. The earlier 3.5·10^6 estimate was per-rung; the uniform-cap bound used
here is looser but within `bLJ` with margin 17758763 units. Constant unchanged.

### Field status after session 10

Constructed or derivable, new: `Wd := wdBJ …` with `hroot`, `he`, `hround`, `hstab` (`WdOkJ`), `hrg` at `loJ`/`hiJ`;
census `WdCen`, `chsCen`, `hchsCen`, `ℓCen`/`hℓCen`, `nVCen`/`hnVCen`, `BCen`/`hBCen`, `hBle` (`CenWinJ`).
Open, in order:
1. The tower windows `gT` at J's block tower data (`wK2` with `FirstCtSub.csT` / `BindWin.bindCs` / `ljCsF` at the
   instance's `jfJL` parameters, as `FinJ4F.hcFirst_of_bat_jB` instantiates them), with `TwOkJ`'s window-level
   position facts; `hdis` via `HdisJ.wdB_hdis` + `gBJ_rg` at `loJ`/`hiJ`.
2. `chs`/`hwin`/`hpfx` (`CBChs.runHd`, `headsRB_pfx`, `heads_lp_pfx`; IN-C via `CBStg.cbIn_hok`, OUT-C via `OKOut`),
   then `hcovL` at `ctInWR`.
3. Covers at `b4Prv` (`hcInSd` via `ZeroClJ.hcInSd_clZ`), the rest of the census data (statement-uniform), replay
   heads, `hBr`, `hcsIO`, `hSide`, `heFst`/`heLat`, `hTwF`/`hTwL`; the bundle `J7FixedStmtVerifyDataTB` at J.

## Plan for the next session

1. `gT` concrete at J's block tower (a file `GtJ`), `hdis` at `loJ`/`hiJ`.
2. `chs`/`hwin`/`hpfx`, `hcovL`.
3. Census data fields beyond the window (`hFCen`, `Vx`, roots), covers, remaining fields, the bundle.

## Session 11

Merged the main line (nothing new) and `claude/seal-red` (`cce576a20`, `JPrivacy/JDeployedRB.lean`, gate sred-g19) as
`5d29bc93f`.

| Commit | Files | Gate | Gate output SHA-256 |
|---|---|---|---|
| `8787e042d` | `JRunSoundClosure/GtJ.lean`, `JRunSoundClosure/WdHdisJ.lean` | sj7-g28 PASSED (566 witnesses, 1298 modules) | `cd7a6a207737ba7daf360c71ee0d070f0fde4bb63b3a961d4eb614c0e5ae5f96` |
| `1295e72f5` | root imports of `GtJ`, `WdHdisJ` | root builds | |

### Item 1 (done): the tower windows `gT` at J's block tower (`GtJ`) and `hdis` (`WdHdisJ`)

`GtJ.winOK_ctJR`: `TwOkJ.winOK_ctJ` with the window's reader oracle `A'` separate from the rung's `A`
(`FinJ4F.hcFirst_of_bat_jB` instantiates the rung `jfI` on `(b4 k).A` and the window `csT` on `runF … chs`; `winOK_ctJ`
forced the two equal). **`gTJ`**: per block `k`, the first-rung window (`wK2` on `JRootT.tower`, key `some kO`, `csT` at
`jfJL` with radius `ljRad sA`, `B = 2^codeLog`, BAT label `jfBatLab kk`, reader `A'`), the bind window (`wK2` on
`JRootT.run`, key `key`, `bindCs` at the same rung, entry start `a₁ k − 1` as `hcFirst_of_bat_jB`'s `hwB`), the
later-rungs window (`wK2` on the tower root, `ljCsF` at `w2V`/`w3V`/`bV` with radii `ljRad`, `B = A = N`, the block
prover's log `A k`, extractors `xLat`/`xLatU`/`xPair0` exactly as `hcLater_of_facts_jB`'s `hwin`). The rung's data
per block: `a₁ a₂ xOf A Pb : Fin blocks → _` (at J: `i0J pr o`, `n1J pr P o + 1`, `xOfJP …`, `(b4 k).A`, `jPk … k`);
uniform: `sA` (at J `shpAV2`, `TwOkJ.jfShp_A`), `mw kr wT kk tags nA dA dH posT rows coef xW2`. **`gTJ_first_ok`**,
**`gTJ_bind_ok`**, **`gTJ_later_ok`**: `WdOkJ.wdBJ_ok`'s `hTf`/`hTb`/`hTl` at `εTJ`; `gTJ_root_*`: `wdBJ_root`'s root
premises (rfl); `gTJ_bind_rg`: the bind's entries start at `a₁ k − 1`.
`WdHdisJ.wdBJ_hdis`: the bundle's `hdis` for `wdBJ … gT … (hiJ Rt bl)` on `JRootT.run`, from `HdisJ.wdB_hdis` with
`gBJ_rg` at `loJ`/`hiJ` (via the pin `hhl`), OUT-C's windows from `hdrO + 1` on (`hgO_J`), the spans ordered (`hrgJ`)
and below `hdrO + 1` (`htopJ`). Premises: `eI k ≤ hiJ k`, the bind's entries from `loJ k` on (at `gTJ`:
`gTJ_bind_rg` with `loJ k ≤ a₁ k − 1`), `Rt.hdrLen bl blocks ≤ hdrO + 1`. Constant unchanged; no new probability bound.

Left at `gTJ` (public facts, none carrying a conclusion): per window the heads `hdF`/`hdB`/`hdL`, their `HdShape`,
their bounds `nT`, `0 < sHd`, `1 ≤ sEnt`; the positions' order; `haR`/`hhR`; `hasMsgB 0`; `wT ≤ 2^60`.

### Design note for item 2 (`chs`/`hwin`/`hpfx`), not yet a finding

Lead: `CBFor2.chsW Wd o` (one chain per window, `(Wd.root w, Wd.heads w o)`) gives `hwin` outright (`chsW_hwin`), `hℓ`
from the windows' heads bounds (`chsW_hℓ`, at `ℓ := max nT`), `hnV` from `chsW_fLen`. The comparability question then
sits only in `hpfx`, at actual runs `G`: every run-root window's heads on `Adv.run G` (block windows `CBBRB.headsRB`,
the stage windows, the bind) must be an item prefix of ONE run chain `hR_hd G`, e.g. `CBChs.runHd … (ops of the run)`.
`headsRB_pfx` gives this when the block's parse operations are a prefix of the run's (`hpre`), which `OKRB` does not
contain; whether `vOCJsF` builds the block outputs and the run's operations so that `hpre` holds on every run (not
only accepting ones) is the first thing to check next session. If it does not, options: (a) twin block windows whose
guard adds `hpre`; (b) `hpfx` on the windows' guarded heads with a run chain chosen per run among comparable heads.

### Field status after session 11

New: `gT := GtJ.gTJ …` with `hTf`/`hTb`/`hTl` and roots; `hdis` (`WdHdisJ.wdBJ_hdis`). Open, in order:
1. `chs`/`hwin`/`hpfx`/`hℓ`/`hnV`/`hℓr` (design note above), then `hcovL` at `ctInWR`.
2. The rest of the census data (`hFCen`, `Vx`, roots).
3. Covers at `b4Prv`, replay heads, `hBr`, `hcsIO`, `hSide`, `heFst`/`heLat`, `hTwF`/`hTwL`; the bundle at J.

## Plan for the next session

1. `chs := chsW wdBJ` (`hwin`, `hℓ`, `hnV`); check `hpre` on every run for `hpfx` (design note); replay heads.
2. `hcovL` at `ctInWR`; then the census data; then the covers and the remaining fields.

## Session 12

Merged the main line (nothing new) and `claude/seal-red` (`2df6721f8`, `FarDecJ`, gate sred-g20). Coordinator check on
FINDING 20 (10:39Z): no J7 bound replays IN-C with a constant decoder or position tag (`cbInSd_cover` /
`cbInSd_coverC` read the window prover's own log; census and budgets are potential units; the only replay query count
is `hq64`'s `bVJ`, which sums the deployed decoder's `inB`); logged 10:41Z, no finding.

| Commit | Files | Gate | Gate output SHA-256 |
|---|---|---|---|
| `aa4c84d36` | `JRunSoundClosure/RunOpsJ.lean`, `RunHdJ.lean`, `ChsJ.lean` | sj7-g29 PASSED (570 witnesses, 1302 modules) | `5085ce5591b9cffab7b442f5721b6eb0ef5e5d32218be4679b869c5351f67135` |
| `dc1cdbdf7` | root imports of `RunOpsJ`, `RunHdJ`, `ChsJ` | root builds | |
| `3938ddc6d` | `JRunSoundClosure/HpfxJ.lean` | sj7-g30 PASSED (571 witnesses, 1303 modules) | `99281cade60f3b3f8db675a85184b764bdbb47d2221208e12552628b9add7f8b` |
| `29f8a69ee` | root import of `HpfxJ` | root builds | |

### Item 1 (done for `chs`/`hwin`/`hℓ`/`hnV`/`hpfx`/`hℓr`): the design note settled, no finding

**Answer: yes.** `vOCJsF` makes `headsRB_pfx`'s `hpre` hold on every run that reaches a block window.
`RunOpsJ.vOCJsF_rec`: on every oracle every recorded `JOut` is `o0` or `jo.1.1 ++ jcPreOps J (fun _ => 23) i (jo.2,
none)` is a prefix of the pass's final operations `.2.2` (the loop's operations only grow; a decoded block appends
`jStageOps ++ jcPreOps ++ tower`). `hok` is not in `OKRB` (it needs `CBBR.ownOK`'s slot squeeze count `hsh`), but
`RunHdJ.goodOJ_hsh` derives `hsh` from `GoodOJ` (`pr.W` reads `M`'s width `2S + 2` only at `cM + 1`; `S = 23`).
`RunHdJ.headsRB_run` / `HpfxJ.headsRB_runG`: the block window's heads are a prefix of `CBChs.runHd` of the run's
operations. Constant unchanged.

Instance choices (J): `chs := chsW wdBJ` (`hwin`/`hℓ`/`hnV` by `CBFor2.chsW_hwin`/`chsW_hℓ`/`chsW_fLen`);
`fK k a := joAt o0 (gRec P o0 a.1.1 a.2.2) k` (`HpfxJ.gRec`: the record kept when `RecOK` holds, so the property holds
for EVERY output; `gRec_eq` + `vOCJsF_rec` make it the pass's record on real runs); `o0.1.1 = []`; IN-C
`opsI ∘ fI := ChsJ.gSq cIn` of block `0`'s header operations (prefix by `RunOpsJ.recOK_hdr`, well stepped by
`CBStg.cbIn_hok`); OUT-C `opsO ∘ fO := (·.2.2)`; bind heads `ChsJ.gHdG … (runHd … a.2.2)` (`HdShape`, bound and
prefix by construction); rung heads `gHdG …` of a per-block tower chain `hTf k`; `hR_hd G := trI Stp ℓ (runHd …
(run G).2.2)`, `hT_hd G k := trI Stp ℓ (hTf k)` (`ChsJ.pfx_trI`, `repJ_hℓ` give `hℓr`). **`HpfxJ.wdBJ_hpfx`**: the
bundle's `hpfx` at `wdBJ` for every output.

Premises left (instance facts, none carrying a conclusion): `hWr` per block (`CBRun.wRun_hWr` at J), the profile's
`srcA`/`srcH`/`P` = the pass's `J k` (choose `J k := (b4 k).jp`'s), `o0`'s header length ≠ `(b4 k).hdrLen`,
`off key = 0`, `hInOk` (`cbIn_hok` after `gSq`), the roots (`WdOkJ.wdBJ_root`), the heads within `ℓ` (`WinOK.hh` of
`wdBJ_ok` with `ℓ` the max of `nOfJ`), the tower chain `hTf k` (fixed with the covers).

### `hcovL` (open)

Non-tower windows: `wdCT`'s `inW` is `Wd.inW`, given by `WinOK.cov` of `wdBJ_ok`. Rung windows (`first`, `later`) add
`ctInWR … cR lo hi k P τ`: `CtInWR.ctInWR_cov` with the plan / anchor / run trace-back chains (`cP`, `cA`, `cR`;
`hA_hd`, `hP_hd` in `repJ`), their indices `iP`, `iA`, `f`, and `hn` (the run chain's length at block `k`'s bind in
`[loJ k, hiJ k)`). Needs the tower chain `hTf k` and the trace-back chains fixed first.

## Plan for the next session

1. `hcovL`: the non-tower part from `WinOK.cov`; fix `hTf k`, `hA_hd`, `hP_hd` (tower, anchor, plan chains of block
   `k`) and discharge `ctInWR_cov`'s premises for the rungs.
2. The rest of the census data (`hFCen`, `Vx`, roots).
3. Covers at `b4Prv`, replay heads, `hBr`, `hcsIO`, `hSide`, `heFst`/`heLat`, `hTwF`/`hTwL`; the bundle at J.

## Session 13

Merged the main line (`43febdd6b`, D110 note only) and `claude/seal-red` (`b20de783d`: `FarDepJ`, `JDeployedRD`,
`FarAdJ`, gate sred-g22; record) as `2312c0858`; no conflict.

| Commit | Files | Gate | Gate output SHA-256 |
|---|---|---|---|
| `b141b420b` | `JRunSoundClosure/HcovJ.lean` | sj7-g31 PASSED (575 witnesses, 1307 modules) | `ed27f3c8df756451f700c6947f4872dc2d7e8ef89e2b3a6f11519a9b75e877bf` |
| `0f409dc58` | root import of `HcovJ` | root builds | |

### Item 1 (done in the generic form; the rung part blocked by FINDING 21): `hcovL` (`HcovJ`)

**`HcovJ.hcovL_of`** (generic in the forest, steps, composite `A`, hit predicate): the bundle's `hcovL` from `WinOK.cov`'s
form on every window plus a rung premise `hR` (`ctP` at `.first`/`.later` under `hcovL`'s own hypotheses);
`wdCT_inW_of` (non-rung kinds read `Wd.inW` only; `ChainEnc.chainFrom_nil_map_fst` turns `τ` into the heads' items).
**`HcovJ.rung_of_tr`**: `hR` at `ctP k := ctInWR … k.1` from **`RungTr`** (per block, rung kind and oracle: when the
heads reach past the start, the chain of their prefix absorbs at position `0`, under `lbl`, a plan chain's digest; plan
at `iP` the anchor's; anchor at `iA` the run chain's; the three chains' queries in `A`'s log; fuel; the run chain's
length in `[lo k, hi k)`), by `CtInWR.ctInWR_cov` with `OC.runLog_answer` and `OC.runLog_bind` (`A`'s log is a prefix
of `runF … A chs`'s, `log_sub_runF`). **`HcovJ.hcovL_J`**: the two combined at J's forest; at `wdBJ` the `hok` is
`WdOkJ.wdBJ_ok`. `RungTr` is a fact of the verifier's deterministic computation at one oracle; no premise carries a
conclusion. Constant unchanged; no probability bound.

### FINDING 21 (logged 12:05:01Z): the rung windows' heads are not definable at `vOCJsF`'s output (T11 at the instance)

The tower lane's FINDING T11 (2026-12-04, `zk60_claude_lean_j7_tower_20261204/RECORD.md`, session 37) stands at the
J7 instance and was not resolved by the D108 `ctInWR` ruling (that ruling settled block disjointness, not the heads).
`Wd.heads w : α → List ItF` reads only the output of `Adv.bind vOCJsF`: per block the `JOut` (run operations prefix,
tower wire bytes `jo.1.2`, core), the per-block run operations, the final run operations. Block `k`'s tower chain
(root `JRootT.tower`, key `some kOpen`) absorbs at position `0` the plan digest `cx` (`jcContextOC`, an oracle answer
of the terminal part never absorbed on the run transcript), and later absorbs further oracle-derived values (e.g.
`jcBlockT3Ops`' `ptarget`, from the fold's squeezed challenges). The output carries only the tower's terminal state
(`jTowerOps`' `b6b-checked-tower-terminal`). So no output function gives the rung heads with the correct position-`0`
item: `RungTr` (hence `hcovL`'s rung part), `FirstCtAsm.GdLen` (hcFirst's heads past `a₃`), `hcLater`,
`heFst`/`heLat` and `hTwF`/`hTwL` all need them. (Session 12's `HpfxJ.wdBJ_hpfx` took the rung heads below a FIXED
`hTf k`; that premise only holds for heads independent of the output, e.g. empty, and is to be retaken
output-dependent once the heads are fixed; `ChsJ.wdB_hpfx` is already per output.)

Options:
- (a) RECOMMENDED: a twin of the block terminal part that also returns block `k`'s tower operation list (as `VSingF`
  did for the run operations: same queries, same log, richer output), recorded in the twin pass's output; the rung
  heads are then `liftF … (stpHeads 0 (opsStps towerOps))` under `some kOpen` (as `CBChs.runHd`), and `RungTr` follows
  from the terminal part's run (`jcContextOC_eq`, `jcBindBlockOC_eq`). Needs a twin bundle over the new output type;
  `FinJ4F`'s port lemmas carry over (log unchanged). Cost: twins of `jcFirstReplayOC`, `jcLaterChainOC`,
  `jcTermTowerOCH` with value/log lemmas, about 600-1000 lines; the reduction lane instantiates the twin bundle.
- (b) Log-reading heads: trace the tower chain back from the recorded terminal state in the run's log (a `RunFS`
  change: heads reading `(output, log)`); larger change to the engine.
- (c) Empty rung heads in `Wd` (then `hcovL`'s and `hpfx`'s rung parts are vacuous) and the rung bad events moved to
  `Xw`, charged in `hSide`; needs a separate per-block tower bound inside `sideN·uJ`; may move the constant (FOR VICTOR
  if it would exceed `2^-95`).

### Field status after session 13

New: `hcovL` reduced to `WinOK.cov` (from `WdOkJ.wdBJ_ok`) plus `RungTr` on the rung windows (`HcovJ.hcovL_J`).
Blocked by FINDING 21 (awaiting a ruling): the rung heads `hdF`/`hdL` at `vOCJsF`'s output, hence `RungTr`, `hcFirst`,
`hcLater`, `heFst`/`heLat`, `hTwF`/`hTwL`, and the output-dependent retake of `HpfxJ`'s `hTf`. Not blocked, open:
census data (`hFCen`, `Vx`, roots `rW`/`r3f`/`rBf`/`rMf`, `TV`), covers at `b4Prv` (`hcInSd` via `ZeroClJ.hcInSd_clZ`),
`hBr` (`BridgeH.Run.JcBrH`: no producer in the tree yet), `hcsIO`, `hSide`, the bundle.

## Plan for the next session

1. FINDING 21's ruling. Under (a): the twin terminal part recording each block's tower operations, the twin pass and
   bundle, the rung heads from those operations, `RungTr` from `jcContextOC_eq`/`jcBindBlockOC_eq`, `HpfxJ`'s twin
   with output-dependent `hTf`.
2. Independent of the ruling: `hBr` (a `JcBrH` producer at `jb4Base d.b4`), `hcsIO`, `hcInSd` at `b4Prv`.
3. Census data (`hFCen` from `LaterEvW.LaterFactsE` at the census window, `Vx`, roots); `hSide`; the bundle.

### FINDING 21 ruled (coordinator): option (a); design for the next session

Ruling received after the session-13 report: (a) APPROVED, (b) and (c) not taken. Design (checked against the tree):

* Block `k`'s tower chain is ONE chain: `jcFirstT0OC` starts it fresh (root `JRootT.tower`, key `some kOpen`); the
  later rungs continue the same transcript through `Batch.tr` (`jcReplayOC`, `jcVerifyBaseOC`: no fresh start, no
  rekey). So one operation list per block suffices; rung heads `liftF … (some kOpen) (stpHeads 0 (opsStps ops))` as
  `CBChs.runHd`, both rung windows reading prefixes of it.
* Twins (value, ops) with `_fst` (value = the original's) and `_log` (same `runLog`) lemmas, bottom up: the Tr
  primitives used on the tower transcript (`jOpsOC`, `jcAbOC`, `jcSqOC`, `jcChFp2OC`, `jcAdvanceOC`/`jcFoldRoundsOC`,
  `jcIdxLoopOC`/`jcChIdxOC`, `jcDrawFieldOC`/`jcDrawsOC`), then `jcFirstT0OC`, `jcFirstReplayOC`, `jcReplayOC`,
  `jcVerifyBaseOC`, `jcLaterChainOC`, `jcTermTowerOCH`, `jcTermOCH`, `jcBlkOC`/`blkOCJ`, the pass `vSingOCF` →
  `vOCJsT` recording per block the tower operations (an extra `List (List Op)` component). `FirstOC.rep` is a field;
  the twin takes a `FirstOCT` (a `FirstOC` plus `repT` with `repT_fst`, `repT_log`), instantiated at `jcFirstOC`.
* `RungTr` from the terminal part's run: the plan digest by `TermPos.jcContextOC_eq`, the anchor by `jcBindBlockOC_eq`,
  the run chain by `CBChs.runHd` of the run operations up to the bind (span from the block's header length).
* The twin bundle `TwinJTT.J7FixedStmtVerifyDataTT` (same fields as `TwinJTB.J7FixedStmtVerifyDataTB` with
  `vOCJsF` replaced by `vOCJsT` and the output type extended), its closed theorem by porting through `_log`.
  Estimate 800-1200 lines over several files.

## Session 14

Merged the main line (nothing new) and `claude/seal-red` (`d80a11259`: seal-priv's query-log model parts 1-5, J8,
tower completeness) as `f17e8e2d1`; no conflict. Coordinator notes received (Neon code readings 12:08:22Z, 12:27:34Z):
build the twin generic in the leaf rule, with the wire decoders parameters, and keep `nonVacuitySpec` premises
non-trivial (no `_ := True`). Both are done below. `JDeployedSU` (seal-red worktree, uncommitted) changes only `opensIn`;
the twin pass does not touch it, so there is nothing to align beyond the leaf and the decoders.

| Commit | Files | Gate | Gate output SHA-256 |
|---|---|---|---|
| `b6f0b30f6` | `JRunSoundClosure/TwPrim.lean`, `TwRung.lean`, `TwTerm.lean`, `VSingT.lean`, `VSingTR.lean` | sj7-g32 PASSED (656 witnesses, axioms over 1389 modules) | `b70f834cbb38fc0691fe33fa34528e4f6a3547cb5c027f705986fc4b012bea61` |
| `218455b54` | root imports of the five files | root builds | |
| `af33bf99a` | merge of `claude/seal-priv` (`b2a09e3c8`: `LeafRuleRunC`, QL query-log parts 6-8; coordinator request for `LeafRuleRun`) | root builds | |
| `a225217db` | `JRunSoundClosure/TwHead.lean` | sj7-g33 PASSED (662 witnesses, axioms over 1395 modules) | `79d1e5673b9073abe56193d438c5096bfe7d5190d221aa52f6872bf0448382d5` |
| `8d97cd8e2` | root import of `TwHead` | root builds | |

### Item 1 (done): the FINDING 21 twin, bottom up

Design: a twin of `A : OC (QB L) Dig α` is `AT : OC (QB L) Dig (α × List Op)` with the same queries, returning also the
operations it applied to the block's tower transcript. ONE equation ties them, `prj AT = A` (`prj` = bind with
`ret ∘ fst`), an equation of oracle computations: it gives "same value" (`TwPrim.prj_run`, `run_of_prj`) and "same
log" (`prj_log`, `log_of_prj`) at every oracle at once, as `VLogF` did for `vOCJsF`.

* `TwPrim`: writer combinators `prj`, `wRet`, `wLift` (off-record computations: decode, bind, plan digest, column
  checks), `wBind`, `wOBind`, `wOGuard`, `wOps` with their `prj_` equations; the transcript primitives `jcAbOCT`,
  `jcSqOCT`, `jcChFp2OCT`, `jcDrawFieldOCT`, `jcAdvanceOCT`, `jcFoldRoundsOCT`, `jcIdxLoopOCT`, `jcChIdxOCT`,
  `jcDrawStepOCT`, `jcDrawFoldOCT`, `jcDrawsOCT`, `jcFirstT0OCT` (the fresh start not recorded; `jcFirstT0OCT_rec`:
  its record is the five absorbs `jcFirstT0Ops`).
* `TwRung`: leaf-generic. `AuOC L` (column authenticator), `auLeaf lf` (from any leaf computation `lf : MTag → Dig →
  List UInt8 → OC …`, the type of `JPrivacy.QLTree.LeafOC.oc`), `lfV1`, **`auLeaf_v1 : auLeaf lfV1 = jcAuthOC`**; the
  column loops at an authenticator (`jcOldColsOCA`, `jcLaterColsOCA`, `jcBaseColsOCA`, each `= installed` at
  `jcAuthOC`); twins `jcReplayOCT`, `jcVerifyBaseOCT`, `jcLaterChainOCT`, `jcFirstReplayOCT` (parameter `au`) with
  `prj_… : prj (… jcAuthOC …) = installed`.
* `TwTerm`: **`FirstOCT`** (`FirstOC` + `repT` + `repT_prj`; `repT_fst`, `repT_log` derived), **`jcFirstOCT`** (J's
  installed first rung, `repT := jcFirstReplayOCT jcAuthOC`); `jcTermTowerOCHT`, `jcTermOCHT`, `jcBlkOCT`, `blkOCJT`
  with `prj_jcTermTowerOCHT`, `prj_jcTermOCHT`, `prj_jcBlkOCT`, **`prj_blkOCJT`** (projection = `VInJ.blkOCJ` at
  `F.toFirstOC`).
* `VSingT`: `spStepT`/`spLoopT`/`outOCT`/`vSingOCT`, **`vSingOCT_proj`** (generic); at J **`vOCJsTG au … decIn decF
  decOut …`** (authenticator AND the three wire decoders parameters: J v2 instantiates the same pass), `vOCJsT` (J's
  installed decoders); at `jcAuthOC`: **`vOCJsT_proj`**, **`vOCJsT_fst`** (first component = `vOCJsF`'s value at
  `F.toFirstOC`), **`vOCJsT_log`** (log = `vOCJsF`'s), `vOCJsT_log_vOCJs`, **`vOCJsT_bounded`** (`bVJ`), `runPT_proj`,
  **`runPT_log`**, `runPT_run`. Output: `vOCJsF`'s output paired with a `List (List Op)` (per block the tower record,
  `[]` for a block not decoded).
* `VSingTR`: `recOC`, `spLoopT_rec`, `jcRecOC`, **`vSingOCT_rec`**, **`vOCJsTG_rec`** / `vOCJsT_rec` (block `k`'s
  record = the replay of the run before block `k`, then block `k`'s record; the analogue of `vSingOCF_fin`).

Constant unchanged (no bound touched; the log equality is exact). No premise; every `nonVacuitySpec` has a concrete
premise and a failure control.

Interface for the reduction lane (gated in sj7-g32): `VSingT.vOCJsT (au : AuOC L) domain key hdr Vi p cx0 V J nB d0
tags cfg (F : TwTerm.FirstOCT L BlockSrc FPj) o0 segs : OC (QB L) Dig (((List JOut × Option (StageSeg ×
OutWire.DecodedOutAttachment × Dig)) × List (List Op) × List Op) × List (List Op))`, and `vOCJsT_log G segs :
((vOCJsT jcAuthOC … segs).runLog G).2 = ((vOCJsF … F.toFirstOC … segs).runLog G).2`; leaf-generic form `vOCJsTG`.
`TwinJTT.J7FixedStmtVerifyDataTT` is NOT built yet (item 3).

### Item 2 (part): the record's head (`TwHead`)

`HdP` (refusal with the empty record, or a record starting with `parentOp cx = absorb "b6b-native-rung-parent" cx`),
**`jcFirstReplayOCT_hd`**, `FirstOCTH` (+ `repT_hd`), **`jcFirstOCTH`** (J's installed first rung), and
**`jcTermOCHT_hd`**: block `j`'s terminal twin records `[]`, or the wire decodes to `d`, the bind accepts with `r`, and
the record starts with the absorb of `jcContextOC kOpen later r.2.1`'s value (the tower plan's digest). This is the
position-`0` fact of `RungTr`; the chains' query membership in `A`'s log is next.

### Field status after session 14

Unblocked by the twin: the rung heads can now be defined at the output (`liftF … (some kOpen) (stpHeads 0 (opsStps
(a.2.getD k [])))`). Open: `RungTr` (item 2), the twin bundle (item 3), `HpfxJ`'s twin (item 4), and the session-13
list (census data, `hBr`, `hcsIO`, `hcInSd` at `b4Prv`, `hSide`).

## Plan for the next session

1. `RungTr` from the record: the plan chain (`jcContextOC_eq`, `iP = 0`), the anchor chain (`jcBindBlockOC_eq`,
   `anchorOps`, `iA = 1`), the run chain to the bind (`CBChs.runHd` of the run operations), and "queries in `A`'s
   log" by `SoundRO.runLog_bind` down `vOCJsT`'s structure (`vOCJsTG_rec`'s replay: `inPre`, `jcLoopOC` to `k`, the
   block step, `jcBlkOCT`, the terminal part). The same record also discharges `TermPos.TailPos` (the tower chain's
   query-level replay) once a faithfulness lemma (`runOps` of the record = the tower transcript) is added.
2. `TwinJTT.J7FixedStmtVerifyDataTT` at `runP Adv vOCJsT`, per the reduction lane's request (coordinator note after
   12:59Z): state the bundle and its closed theorem GENERIC in `lr : LeafRule` / `LeafOC` and the verifier families
   (`LeafRuleRun.runStepsR lr`, `wireBlockTowerR`, `wireJointTowerR`), with the v1 instance equal to today's by
   per-piece `_eqV1` lemmas (no whole-run `rfl`) and an `lrV2` instance. Today the chain `FinJ4F` → `CenDataJTB` →
   `TwinJTB` is fixed to the v1 families (`FinJ4F` alone names `vOCJsF` 114 times), so this is a multi-session port;
   the twin pass is already leaf-generic (`vOCJsTG`). Post the generic signature to the reduction lane when gated.
3. `HpfxJ` twin; then the session-13 list.

## Session 15

Merged the main line (nothing new) and `claude/seal-red` (`71695c8e0`: `PcsOkLJ`, `RtIncLJ`, `AliveSJ`, `SaltXJ`,
`SaltEpxJ`, `JDeployedSU`; gates sred-g24, sred-g25) as `2385cb717`; no conflict. Coordinator relay (code reading
13:18:25Z): four older files had `premises _ := True` (NV_TRIVIAL); fixed below, statements unchanged.

| Commit | Files | Gate | Gate output SHA-256 |
|---|---|---|---|
| `1194fb572` | `JRunSoundClosure/RunG.lean`, `TwinJTT.lean`; NV fixes in `ChsJ.lean`, `HpfxJ.lean`, `RunHdJ.lean`, `RunOpsJ.lean` | sj7-g34 PASSED (670 witnesses, axioms over 1403 modules) | `b5f298e4f5c3b8161e6fc57b58d72862be0e2311f8342a3bfa77442cf9f915a6` |
| `ae397a1e7` | root imports of `RunG`, `TwinJTT` | root builds | |
| `1f84a8b5a` | `JRunSoundClosure/TwinJTTV1.lean` | sj7-g35 PASSED (671 witnesses, axioms over 1404 modules) | `143200db6caf793f010ad2bec1238d4d71dfa16bfe5e0dad3c7b765688436473` |
| `d53ee389c` | root import of `TwinJTTV1` | root builds | |

### Item 1 (type, closed theorem and v1 instance done; lr families open): the generic bundle

Design: the closed chain's proofs read the v1 records only through (i) acceptance implies `RunAcc` at the records
(`verifyReceiptH_adapt`) and (ii) the pass's query bound. So the chain is stated over ANY signature `Sg`, families
`E R B I BT JT`, acceptance `Acc` with `hAcc : Acc G → RunAcc …`, and pass `vOC` (any output `α`, bound `bV`). This is
strictly more generic than "generic in `lr`": a leaf rule enters only through the families (`runStepsR lr`,
`wireBlockTowerR lr`, `wireJointTowerR lr`) and the pass (`VSingT.vOCJsTG`), and the constant does not depend on it.

* `RunG`: `haccJG` (`haccJH4`'s case split), `jrunRelG` (`jrun_rel_inst5H4L`), **`jrunClosedG`** (the closed bound
  `qa·runQ·2^-128 + runCB Bd·2^-128 + Pr[RunAcc ∧ ¬ CensusOK]`: the census term is EXPLICIT, so no premise states a
  bound), `εCenJ` (v1's census part), `runCen_le_εJB` (run + census = `εJB Bd`).
* `TwinJTT`: **`J7FixedStmtVerifyDataTT`** (TB's run fields over the parameters; census not a field; `hU`, `bV`, `hv`
  added), **`jrunTT_le`**, **`jrunTT_le_εJB`** (census `≤ εCenJ qa` gives `εJB 3909225842 qa`, TB's constant).
* NV fixes: `ChsJ`, `HpfxJ`, `RunHdJ`, `RunOpsJ` now take a concrete fixture with a pinning premise and keep their
  failure controls.

* `TwinJTTV1`: `cenJ_le` (v1's census data bounds the census term by `εCenJ qa`), **`ofTB`** (every
  `J7FixedStmtVerifyDataTB` IS a `J7FixedStmtVerifyDataTT` at v1's records and `vOCJsF`; `hposN`/`hrep` ported by
  `vOCJsF_log`, no whole-run `rfl`), **`jDeployed_verifyH_closed_TTv1_le`** (TwinJTB's exact statement and constant
  proved through the generic chain).

Constant unchanged. No finding.

### Field status after session 15

Unchanged from session 14 for the instance fields. The generic type, its closed theorem and the v1 instance are gated.

## Plan for the next session

1. Families at a leaf rule: `iRL lr V Ic` (needs a `jDecInI` twin at `decodeInstalledJInBytesR lr` and the IN-C
   contract `RtIncL lr` from the reduction lane), `iBTL`, `iJTL`; their `_eqV1` lemmas from `LeafRuleV1Eq`
   (`runStepsR_eqV1`, `wireBlockTowerR_eqV1`, `wireJointTowerR_eqV1`); the acceptance link `verifyReceiptHR lr →
   RunAcc` by `AccT.accept_adapt` with the decoder link at `lr`; then the `lrV2` instance of the type.
   The census term at `lr` (joint tower at `jointVerifyR lr`) is OPEN: v1's `cenJ_le` reads v1's `replay`/`verifyBase`.
2. `RungTr` from the record (session-14 plan item 1), then `HpfxJ`'s twin, then the session-13 list.

## Session 16

Merged `claude/seal-red` (`81d493816`: `JEpLinkSU`, `CloseExtJ`, `JDeployedSUX`, `OwnLogSJ`, `FarTSJ`, `FarAdSJ`, gate
sred-g27) and `claude/seal-priv` (`44c107ecf`: comment rewording, gate spriv-g24) as `69e9cc976`; the main line had
nothing new; no conflict. Ownership: the reduction lane did NOT start S's record families (its record, session 16
plan item 2: left to this lane), so they are built here. Coordinator ruling (after sred-g27): the census term at a
leaf rule (former item 2) moves to the reduction lane; this lane keeps item 1 (families) and item 3.

| Commit | Files | Gate | Gate output SHA-256 |
|---|---|---|---|
| `4c43de242` | `JRunSoundClosure/FamLJ.lean`, `TwinJTTS.lean` | sj7-g36 PASSED (685 witnesses, axioms over 1418 modules) | `4c626bbc90324b807cc2430d4b2dc22ec68ff4c77d429f93f41dfefad4ba79e0` |
| `82131fcd8` | root imports of `FamLJ`, `TwinJTTS` | root builds (sj7-b16c) | |

### Item 1 (done): the families at a leaf rule and the `lrV2` instance

* `FamLJ` (leaf-generic, no premise): the shaped IN-C decoder under `RtIncLJ.RtIncL lr` (`decodeJointIn_shapedL`,
  **`jDecInL`**, `jDecInL_eq`: equal to `jDecIn` at any two contracts, `jDecInOC_runL`); at `runStepsR lr`:
  **`jDecInIL`**, **`jDecInIL_map`**, **`decodeOutR_joint`**; the families **`iRL lr V Ic`**, **`iBTL lr V`**,
  **`iJTL lr V`** (with v1's `iB`, `iI`, `iEH`, which read no leaf); the acceptance link **`verifyReceiptHR_adaptL`**
  (`AccT.accept_adapt`, no premise); at `lrV1`: **`iRL_eqV1`**, **`iBTL_eqV1`**, **`iJTL_eqV1`**, `jDecInIL_eqV1`
  (per piece, from `LeafRuleV1Eq`; no whole-run `rfl`).
* `TwinJTTS`: **`jcIxJ`** (native packed index) with **`jcIxJ_hix`** (`rfl`: `CloseExtJ.planesOk_of_jrelD`'s `hix`, so
  `ix` is PINNED, not a field); **`JDeployedStmtRelParamsS`** (S's relation parameters: `Ic : RtIncL lrV2`, J's cell
  types, shapes `shieldShape (jcLyJ k)` and layouts `jcLayJ k` pinned); **`jDeployedSU_verify_runAcc`**;
  **`jDeployedSU_verifyH_closed_TT_le`** (any generic bundle at S's families: `Pr[S verifies ∧ ¬ JRelD] ≤
  qa·runQ·uJ + runCB 3909225842·uJ + census term`), **`jDeployedSU_verifyH_closed_TT_εJB`** (with the census term
  `≤ εCenJ qa`: `εJB 3909225842 qa`, unchanged).

Constant unchanged. No finding.

Reduction-lane points (coordinator relay this session), status (posted on the log 13:55:31Z):
* `hix`: DONE by pinning (`jcIxJ_hix`).
* `hPb : (jb4Base d.b4 k).Pb = jcPbJ hR k`: `b4` is still a field of `JDeployedStmtRelParamsS`; holds by `rfl` once
  `b4` is built at `jcBi4R` (instance work, open).
* `hJ` (IN-C token words `jEpW` at `jOpsS`) and the IN-C covers `cbInSd_coverC` / `cbInSd_coverZ` at `epxOpsS`: these
  are the bundle's `hcInLk` / `hcInSd` fields at S (`InSat := (jcsInRel … ∧ ZeroInJS) ∨ ¬ CloseInJS`); `InSat` is a
  free field today. Open with the field instances (item 3 list).
* NOT built: an oracle form of the rule-`lr` IN-C opening reader (twin of `DecIO.groupReadOC` at `groupReadR lr`,
  i.e. `expandOC` at the rule's leaf), needed for `jfa_far_adaptS`'s `hdi`/`nD` at `iRL lrV2`. `jDecInOC_runL` is the
  decoder half; the reader half is open (owner to settle with the reduction lane).

### Field status after session 16

The bundle TYPE and its closed theorem are now instantiated at S's families. The instance fields are as after
session 14 (open: `RungTr`, `HpfxJ`'s twin, `hBr`, `hcsIO`, `hcInSd` at `b4Prv`, census data, `hSide`).

## Plan for the next session

1. `RungTr` from the record (session-14 plan item 1): sub-piece order (a) the plan chain at one oracle from
   `jcContextOC_eq` (fresh root `st cP`, `ctxOps`, position `iP = 0` absorbs the anchor's state), (b) the anchor chain
   from `jcBindBlockOC_eq` (`anchorOps`, `iA = 1` absorbs the run transcript's state), (c) the run chain (`CBChs.runHd`
   of the run operations up to the bind; length in block `k`'s span), (d) "queries in `A`'s log" by `runLog_bind`
   down `vOCJsTG_rec`.
2. The rule-`lr` reader OC (if the reduction lane does not take it), then `HpfxJ`'s twin, then the session-13 list at
   S's families.

## Session 17

Merged `claude/seal-red` (`302098759`: `InNdSJ` with the leaf-rule IN-C reader, `CenXSJ`; gate sred-g28) as
`24127330c`; the main line had nothing new; no conflict.

| Commit | Files | Gate | Gate output SHA-256 |
|---|---|---|---|
| `4870ad71d` | `JRunSoundClosure/RungChJ.lean`, `RungTrJ.lean` | sj7-g37 PASSED (689 witnesses, axioms over 1424 modules) | `6296b18b77db07fa33584e30f139d1cf727a7438e62608e65a3386f9d5f342c0` |
| `7d54b0809` | root imports of `RungChJ`, `RungTrJ` | root builds (sj7-b17) | |
| `cb7640cbe` | `JRunSoundClosure/RungLogJ.lean` | sj7-g38 PASSED (690 witnesses, axioms over 1425 modules) | `a626a2a92a7ab98d46e9ad49dafb5b234f490e95b0e768b75a3595dc715fa8a2` |
| `91a53a468` | `JRunSoundClosure/RungHdJ.lean` | sj7-g39 PASSED (691 witnesses, axioms over 1426 modules) | `edfdc75c24b78c79ceacec6fa1476cf5bdaf4c33f975d49072feebb51dfe9c4a` |
| `013ac6944` | root imports of `RungLogJ`, `RungHdJ` | root builds (sj7-b18) | |

### Item 1 (in progress): `RungTr` (`HcovJ.RungTr`)

Bottom up, four files (all gated):

* `RungChJ` (the three chains at one oracle, generic on J's forest): `liftF_full`, `chain_full`, `absAtR_std`,
  `ctMsg_std`, `jOps_chain` (a replay from position `m` of a chain, at one-item steps), `newOps_chain` (a fresh
  transcript and its operations), **`jcContextOC_chain`** (the plan chain on `cP`: last digest = the plan digest, its
  queries in `jcContextOC`'s log, position `0` absorbs the parent; 3 items), **`jcBindBlockOC_chains`** (when the bind
  accepts with `r`: the run chain `4 + n` items past `m` ends at `r.1`'s state; the anchor chain on `cA` ends at `r.2.1`,
  position `1` absorbs `r.1`'s state; queries in the bind's log).
* `RungTrJ`: **`TermW`** (the terminal part's witness per rung window and oracle: the heads' first item is the parent
  absorb of `jcContextOC kO Gm r.2.1`'s value, the bind accepted from `outer` at position `m` of the run chain on `cR`
  with the bind's items next, the chain so far / the bind / the plan logged in `A`'s log, the plan's and the anchor's
  items fit, `lo k ≤ m + 4 + n < hi k`) and **`rungTr_of_termW`**: `TermW` gives `RungTr` at `iP = 0`, `iA = 1`,
  `lbl = keyBytes (some kO) ++ "b6b-native-rung-parent"`, `4 ≤ f`, `hi k ≤ f`.
* `RungLogJ`: `Sub` (log inclusion) and its combinators; `spLoopT_log`, `loop_log_pfx`, `inPre_sub`, `inPre_cases`,
  **`jcRecOC_sub`** (block `k`'s record computation is logged in the pass), `recOC_cases`, `jcBlkOCT_term`,
  `jcTermOCHT_sub`, **`vOCJsTG_recHd`** (block `k`'s record in `vOCJsTG`'s output is `[]` or starts with the plan
  digest's absorb, the bind accepted with `r` from `tM` = the transcript after block `k`'s stage and pre-operations from
  a loop state `t`, the bind's and the plan's queries in the pass's log).
* `RungHdJ`: `flatMap_items_head`, `runHd_nil`, **`runHd_head`** (lifted step heads of operations starting with a fitting
  absorb start with it), **`rungHd`** (block `k`'s rung heads: `ChsJ.gHdG` of `CBChs.runHd … (some kO) … (o.2.getD k [])`)
  and **`rungHd_recHd`** (at J's pass, a nonempty prefix of the rung heads starts with the parent absorb of the plan
  digest; bind accepted from `tM`; bind and plan logged in the pass). Premise: the parent absorb `Fits` (an `Rm`/`L`
  pin). Fixture names repeat across namespaces as elsewhere in the tree (`fxHd_ok` also in `RunHd`).

Constant unchanged (no bound touched). No finding.

### `TermW` clause status (towards `RungTr` at the instance)

DONE at the pass: the head (`RungHdJ.rungHd_recHd`, rung heads `rungHd … k o`), the bind's acceptance, the bind's and
the plan's log (lift from the pass to `Adv.bind vOC` by `RungLogJ.sub_bind_r`). OPEN:
1. The run chain at `tM`: `tM.key = some key`, `tM.state` = last digest of the run chain on `cR` at position `m`, the
   chain's next items `bindOps ++ squeezes` (checked: `jTowerOps = bindOps ++ replicate (|va| + |vh|) squeeze ++ [two
   absorbs]`, exactly `TermW`'s `hpfx` shape), the chain so far in the pass's log. Needs the run
   transcript's faithfulness through `inPre` (fresh start, header, bind/IN-C), the loop's blocks (`jcOpsN 2` stage,
   `jcOpsN (nB j)` pre-operations and tower operations) and the run heads `hR_hd` as the lifted step heads of the run
   operations (`CBChs.runHd`); `jcOpsN n t ops = jOpsOC t (ops.take n)`, so it replays fully when `|ops| ≤ n`.
2. The span: `loJ k ≤ m + 4 + n < hiJ k` (`WdOkJ.loJ k = Rt.hdrLen bl k`): the run operations' count before block
   `k`'s bind.
3. The fits (`Fits Rm L`) of `ctxOps`'s and `anchorOps`' items and of the parent absorb: instance pins on `Rm` (none
   of `b6b-tower-parent`, `b6b-outer-profile-key`, `b6b-outer-state`, `b6b-native-rung-parent` a rekey label) and `L`.
4. Then the rung part of `hcovL` by `HcovJ.hcovL_J` with `hTr` from `rungTr_of_termW`.

## Plan for the next session

1. `TermW`'s run-chain clauses (1, 2 above): the run transcript's faithfulness at `tM` and the span; then the fits at
   S's `Rm`; assemble `RungTr` and the rung part of `hcovL` at `rungHd`.
2. The `HpfxJ` twin (rung heads `rungHd` are output-dependent: `hT_hd G k` from the record).
3. At S's families: `b4` at `jcBi4R` (gives `hPb`), `hcInLk`/`hcInSd` at `epxOpsS` with `InSat` stated (gives `hJ`;
   the leaf-rule reader `InNdSJ.groupReadOCR` is available), `hBr`, `hcsIO`, census data, `hSide`; then the bundle at S.

## Session 18

Merged `claude/seal-red` (`7a93d32f0`: `CenVerSJ`, `CenLatSJ`, `CenLat2SJ`, `CenLat3SJ`, gate sred-g30) as
`4a2230580`; the main line had nothing new; no conflict.

| Commit | Files | Gate | Gate output SHA-256 |
|---|---|---|---|
| `12bfbf3cc` | `JRunSoundClosure/RungFitJ.lean`, `RunFaJ.lean` | sj7-g40 PASSED (698 witnesses, axioms over 1433 modules) | `adb90452aa0d8780950c637166da4616c2d92c3628e5e48964eb87eb593344df` |
| `87a1700da` | `JRunSoundClosure/RunPassJ.lean`, `RungGJ.lean` | sj7-g41 PASSED (700 witnesses, axioms over 1435 modules) | `fffcd0b66d16d075a33258cd1dc09e909df9abc5b7854014ab3d54751e11b7cf` |
| `7b6e4e9f5` | `JRunSoundClosure/HpfxTJ.lean` | sj7-g42 PASSED (701 witnesses, axioms over 1436 modules) | `e8bd6b40adb800b3659ef5efb5ffa509b4f7d0d1c9e622ad35c4e80a0cbb4e4f` |
| `e2e1b12e7` | root imports of the five files | root builds (sj7-b19) | |

### FINDING 22 (resolved in lane; logged 14:47:54Z): `TermW`'s span clause is false at ungated rung heads

`RungHdJ.rungHd` is nonempty whenever block `k`'s terminal part records, whatever happened before block `k`. When an
earlier block's segment is missing or its frame does not decode, the loop keeps its state, so block `k`'s operations
start before `lo k` and its bind sits below `lo k`; when an earlier block's frame or tower operations exceed the cap
`nB j`, the replayed transcript is not the replay of the recorded operations. At such runs, for an oracle without
collisions, no run chain of length in `[lo k, hi k)` ends at the bind's state, so `TermW` (and `RungTr`) cannot hold.
Fixed spans cannot repair it (with skipping, block `k + 1`'s bind can sit where block `k`'s does).

Fix taken (a construction choice of this lane, no premise, no bound touched): the rung heads are GATED on a fact of the
pass's own output, as the block windows are gated by `OKRB` on their header length (`RungGJ.GateR`): block `k`'s
`JOut` carries at least `lo k` operations, no earlier decoded block was cut (`RunPassJ.NBo`: frame operations within
`nB j`, per-block operations within `|JOut| + |frame| + nB j`), block `k`'s frame operations are within `nB k`, its
per-block operations plus 2 end within `hi k`, and every item of them fits the forest under the run key. On an honest
run every clause holds with `lo := loJ`, `hi := hiJ` (equalities). Gating only empties heads (window bounds, `hdis`,
`hpfx` are prefix-closed). Alternative not taken: a different span notion (not available with fixed `lo`, `hi`).
Coordinator to confirm.

### Item 1 (done): the rest of `TermW`, and the rung part of `hcovL`

* `RungFitJ`: **`RmPins R`** (`b6b-tower-parent`, `b6b-outer-profile-key`, `b6b-outer-state`, `b6b-native-rung-parent`
  not rekey labels; met by `fun _ => false`, NOT by the code's `rekeyR`, which accepts three of them), **`ctx_fits`**,
  **`anchor_fits`**, **`parent_fits`** at `256 ≤ L`.
* `RunFaJ`: **`Fa`** (a loop state's transcript is the fresh replay of its operations, whose queries are in `B`'s log),
  `fa_step`, `frOC_key`, `frOC_counter`, **`inPre_fa`** (premise `hIn`: IN-C's operations within `2 + inLen`;
  `VInJ.jcIn_full` at J), `blkT_fst`, `blkT_snd`, **`blk_fa`**.
* `RunPassJ`: `tail_dec`, `loop_dec`, `rec_dec`, `rec_nil`, `NBj`, **`loop_fa`**, **`NBo`**, `out_lists`,
  **`pass_blk`** (block `k` in `vSingOCT` at `jcBlkOCT`: record `[]`, or its `JOut`, per-block operations, record and
  a faithful `tM`, all from the pass's output).
* `RungGJ`: **`GateR`**, **`rungHdG`**, `rungHdG_of`, **`runChain_of_fa`**, `log_lift`, **`termW_J`** (`TermW` at
  `Adv.bind (vOCJsTG … (some kR) …)` for heads `rungHdG` with start `≥ 1`), **`rungTr_J`**, **`hcovL_JG`** (the
  bundle's `hcovL` from `WinOK`, the rung roots `cT`, heads gated; `iP = 0`, `iA = 1`, label
  `keyBytes (some kOpen) ++ "b6b-native-rung-parent"`).

Premises of `hcovL_JG` (public facts or family choices, none carrying a conclusion): `hcR` (run root's start query,
`ForestJT.stT` at `JRootT.run`), `Ks (some kR)`, `Ks (some kOpen)`, `RmPins Rm`, `256 ≤ L`, `hIn`, the plan and anchor
roots' start queries (`ForestJT.stT_plan`, `stT_anchor`), `4 ≤ f`, `hi k ≤ f`, rung heads `rungHdG` with start `≥ 1`
(`GtJ`'s `0 < sHdF k`), `WinOK` on every window, rung roots `cT`. Note: `GateR`'s fit clause needs the run's labels
(including `b6b-checked-tower-terminal`) not rekey labels of `Rm` for honest runs to pass the gate: `Rm := fun _ =>
false` gives that (completeness of coverage only; soundness does not need it).

### Item 2 (done, gate sj7-g42): the `HpfxJ` twin

`HpfxTJ`: **`rungHdG_pfx`** (gated heads a prefix of the record's lifted step heads), **`rungHdG_shape`**
(`HdShape`: `GtJ.gTJ_first_ok`'s `hsh`), **`rungHdG_bnd`** (its `hhb`), **`wdBJ_hpfxT`** (`HpfxJ.wdBJ_hpfx` with block
`k`'s tower chain `hTfA a k` read from the output; at J `hTfA a k := runHd … (some kOpen) … (a.2.getD k [])`, so
`hTt` is `rungHdG_pfx` and `hT_hd G k := trI Stp ℓ (hTfA ((Adv.bind vOC).run G) k)`).

Constant unchanged (no bound touched).

### Field status after session 18

Done at J's pass (generic in the leaf, so at S's `vOCJsTG` too): `RungTr` and the rung part of `hcovL` (`hcovL_JG`),
`hpfx` with output-read tower chains (`wdBJ_hpfxT`), the rung heads' `HdShape` and bounds. Open (item 3): `b4` at
S's `jcBi4R` (gives `hPb` by `rfl`; needs S's counterpart of `AsmJR.jInstJ` with all `jcBi4R` arguments: `jp`, the
window prover `A`, `RD`, `rE`/`QE`/`XE4`, `Rm` rows, `ev`, `Xc4`, `msX`, `Pb := jcPbJ hR k`, `Bp`), the IN-C covers
`hcInLk`/`hcInSd` at `epxOpsS` with `InSat` stated (gives `hJ`), `hBr` (`JcBrH`: block provers accept on every run
trace and their IO records match), `hcsIO` (`JcCsIO4`), census data, `hSide`, then the bundle at S. Also open from the
bundle: `hR_hd`/`hT_hd` listings' `hrep`/`hposN` (the tower listing is now `runHd` of the output's record).

## Plan for the next session

1. FINDING 22: get the coordinator's confirmation of the gating (`RungGJ.GateR`).
2. `b4` at S (`jcBi4R` at S's instance data; `hPb` by `rfl`), then `hBr` and `hcsIO` at that `b4` (FinJ4's `JcBrHAt`,
   `CBIO.cbHcsIOW`).
3. The IN-C covers at `epxOpsS` with `InSat := (jcsInRel … ∧ ZeroInJS) ∨ ¬ CloseInJS` (gives `hJ`), census data,
   `hSide`; then the bundle at S with its constructor posted.

## Session 19

Merged `claude/seal-red` twice (first as `96812cb79`: `CenVerSJ`, `CenLat*SJ`, `hLaterJ_instS`, `CenAuSJ`, `CenFjOCSJ`,
`CenFjChSJ`, `CenFjBadSJ`; then fast-forward to `7b81ed0b9`: `CenFjEvSJ`, `CenFjSubSJ`, `CenFjInstSJ`, `CenCenSJ`,
`CenCenTSJ`, gate sred-g34); the main line had nothing new; no conflict. No Lean file added this session (both
coordinator checks first, as briefed; check (B) stops the construction).

### Check (A): FINDING 22's gate does not make the cover vacuous where it matters (by argument; Lean pending)

Where empty rung heads are harmless: `hcovL`, `hpfx`/`HpfxTJ`, `hdis` are prefix-closed (empty heads satisfy them
trivially and only drop chains); `heFst`/`heLat`, `hTwF`/`hTwL`, `hℓr` are upper bounds (empty heads only lower the
sums). Where they are NOT harmless: the bundle fields `hcFirst` and `hcLater` (`TwinJTT.J7FixedStmtVerifyDataTT`) must
produce the rung window's event on `RunAcc ∧ bad`; their constructors read the rung heads (`FirstCtAsm.hcFirst_jB`'s
`GdLen` asks `a₃ < |chain of the .first heads|`, its `hbat` and `MsgIn` read that chain; `LaterEvW.hcLater_jB` reads the
`.later` heads). So the gate must hold on every run the bound counts (route 1); route 2 does not apply.

Route 1 holds, by the run's FIXED operation counts (`JRunHdr`), given the pass-to-trace bridge that the `hBr` producer
needs anyway (on a `JTrace T` of an accepted run the pass decodes T's frames and its loop state before block `k`
carries `Rt.preOps mS T k`; no producer in the tree yet, as recorded in session 13). At `lo := WdOkJ.loJ`,
`hi := WdOkJ.hiJ`, `nB k ≥ jBlkLen … k`, `R := fun _ => false`:
1. `lo k ≤ |JOut_k|`: `jpre_length` (equality, `= JRt.hdrLen bl k`);
2. `NBo j` for `j < k` and 3. frame operations `≤ nB k`: block `j` decoded (`JOut_j` nonempty), its frame and tower
   operations are a part of `jBlkOps j`, whose count is `jBlkLen j` (`blockRun_ops_length`);
4. `|per-block_k| + 2 ≤ hi k`: `|per-block_k| = |preOps (k+1)|`, so `+ 2 = hdrLen (k+1) = hiJ k` (`jpre_length` at
   `k + 1 ≤ blocks`, the last block included);
5. fits: every operation within `L` (`jpre_fit` with `hfitB`) and nothing rekey-shaped at `fun _ => false`.
Planned Lean form: `gateR_of_trace` next to the `hBr` producer, with the accepted-run fixture (`rungHdG ≠ []`) and the
honest-run evaluation at `loJ`/`hiJ`. Not built this session. No finding; the conditional is the `hBr` bridge.

### Check (B): FINDING 23 (logged this session): no single rekey predicate serves the bundle

The bundle has ONE `Rm` (`J7FixedStmtVerifyDataTT.Rm`, the forest `ForestJ.forestJ Rm Ks L`, every window, `GtJ`).
A 32-byte absorb under label `l` fits the forest as a plain item only if `Rm l = false` and as a hand-off link
(`NIt.rekey`) only if `Rm l = true`. Two parts of the planned bundle need opposite values on the same three labels
`b6b-outer-state`, `b6b-tower-parent`, `b6b-native-rung-parent`:
- **false needed**: the rung heads (`RungHdJ.rungHd`/`rungHdG`: the record's first item is the plain absorb
  `b6b-native-rung-parent` of the plan digest; `liftF` stops at the first item that does not fit, so under `rekeyR`
  the heads are `[]` on EVERY run, `RungFitJ.fxPar_fail`), `RungTr`/`hcovL` (`ctx_fits`, `anchor_fits`), `MsgIn`
  (`absAtR` reads only plain absorbs), and `hcFirst_jB`'s `GdLen` (heads past `a₃`).
- **true needed**: `hcFirst_jB`'s `hbat` (the `c_T` BAT member alive) as produced by `FirstCtBat.hbat_jB` →
  `FirstCtCarry.batCt_carry` on `LaterChainA.batChain_JVA`, which carries aliveness from v1's NEST chain (the run
  through the bind, then the three hand-offs as `rekey` links, then the tower): premises `hfA`/`hfC`/`hfF`
  (`NIt.Fits R L (.rekey (some kOpen) _ l)`), restated in `FinJ4F.hcFirst_of_bat_jB`'s `hBatData`. These are only
  demanded on `RunAcc ∧ evFirst ∧ ¬ bndOf ∧ ¬ XwF`, which is not contradictory, so they cannot hold vacuously.
So `hcFirst_of_bat_jB` cannot be instantiated at the twin pass under any single predicate (its own `hgl`/`hmsg` need
false, its `hBatData` true). Elsewhere: `rekeyR` is used only in `JTowerSound/FitJ.lean` (no downstream user; its
`fits_opItems`/`fits_stps` are generic and hold trivially at `fun _ => false`, `rk_fits` fails there and is needed only
by the nest route); `hcLater`'s route (`LaterEvW`, `LaterCov*`) has no rekey premise; the joint census forest uses its
own `R_J := fun _ => false`. Constant untouched. Options:
- (a) RECOMMENDED: `Rm := fun _ => false` everywhere (`RmPins` holds, the gate's fits hold on honest and accepted runs);
  replace `hbat`'s producer by a forest-native one: `rdAlive` of `batCt` on the tower root `cT` read from the twin
  pass's tower record (the tower is ONE fresh chain on `cT`, FINDING 21's design), i.e. twins of `LaterChainA.batChain_JV(A)`
  and of `hbat_jB` without the nest prefix, and `hcFirst_of_bat_jB`'s `hBatData` without the three rekey fits and the
  nest head count. Estimate 600-1200 lines (`LaterChainA` 373, `FirstCtCarry` 237, `FirstCtBat` 491 lines today).
- (b) Keep `rekeyR`: rung heads as nest continuations with `rekey` items and the plan/anchor trace-back read through
  rekey links; changes `CtInWR.ctInWR` (the D108 ruling's predicate, a bundle field shape), `RungTr`, `TermW`,
  `MsgIn`; larger, and reopens a ruled design.
- (c) Two forests (one per predicate) in one bundle: the bundle has one `Rm` and one chain encoding; a new bundle
  shape and new port lemmas; not recommended.

## Plan for the next session

1. FINDING 23's ruling. Under (a): the forest-native `hbat` (twins of `batChain_JVA`, `hbat_jB`, `hcFirst_of_bat_jB`
   at `Rm := fun _ => false`).
2. Check (A)'s Lean form with the `hBr` bridge: `gateR_of_trace`, the accepted-run fixture, the honest evaluation.
3. Then the briefed list: `b4` at S's `jcBi4R` (`hPb`), `hBr`/`hcsIO`, IN-C covers with `InSat`, census data (the
   reduction lane's `CenCenTSJ.J7CensusTS`/`cenJL_le` is gated), `hSide`, the tower listing's `hrep`/`hposN`, the bundle.

## Session 20

Ruling on FINDING 23 (coordinator): option (a), `Rm := fun _ => false` everywhere, forest-native `hbat` producer.
Merged the main line (root-import conflict resolved keeping both sides, `be9459a64`), `claude/seal-red` (`a571d1dd6`)
and `claude/seal-j7b` (`c4918a3fe`).

| Commit | Files | Gate | Gate output SHA-256 |
|---|---|---|---|
| `a19861aea` | `JRunSoundClosure/BatAlCt.lean`, `BatTwA.lean`, `BatTwJ.lean` | sj7-g43 PASSED (715 witnesses, axioms over 1448 modules) | `11c020bd30030a6843484f45686aefd6d9fa664731a25e2a271a0331f1593a16` |
| `e19d9961c` | `JRunSoundClosure/BatFstJ.lean` | sj7-g44 PASSED (723 witnesses, axioms over 1456 modules) | `d45b0ff5a71d3e1ea6a11bf42c6132089124fdce648b8b6739aeab141e77a915` |

### What is proved (no rekey fit anywhere)

* `BatAlCt.batAlive_Ct`: the `c_T` BAT member `FirstCtSub.batCt` (statement read along the parent message, `stM`) is
  alive on `hd ++ es ++ ins ++ (bat ++ Z)`, given the statement bridge (`stM … m = J.childX hN`, `J.childX hN = (x, θ)`,
  cut agreements of `datB`/`uB` at `x`); `HalJ.batFin_JA` at `hN`, moved to `childT` by `FirstCtCarry.childT_St_of`.
* `BatTwA`: `win_execF` (`win_execX` without `WinC`), `towPre`/`towStps` (the single tower chain on `c_T` through the
  BAT: parent absorb, `firstT0` geometry, `firstStartT` shape/roots, segment 2, `blockT3`, BAT), `pre_seg1`,
  `towT_split`, `towCut`, `len_s2`, `towT_forest` (a forest reading of a keyed std run is its keyed trace, any `R`),
  `hcx_forest`, `hx_forest`, `roots_forest`, `tRem_bind_forest` (bind window's forest reading).
* `BatTwJ.batTow_J`: twin of `LaterChainA.batChain_JVA`: on `JAccW`, `W2GoodA`, the installed first rung's ties, the
  bind window's heads and `TowHd` at every executable value `TowV`, for every log extension `Rl` outside `EvFirstAH`
  and every parent message with the statement bridge, `rdAlive (batCt (jfI … (i0J pr o) a₂ …) … 10 (9 + n2J + wB) …)`
  on the `c_T` reading. Dropped vs. `batChain_JVA`: `hfA`/`hfC`/`hfF`, `hcnt`, `hctx`, `hgeo`, `h2ok`/`h2fit`,
  `h3ok`/`h3fit`, `hl`, `hpA`/`hpC`/`hpF`.
* `BatFstJ.hbat_jBF`: twin of `FirstCtBat.hbat_jB` (no nest shift `hdrop`/`hdl`/`hd0`, no rekey fits, header `o` per
  oracle). `BatFstJ.towHd_rungHdG` (with `gHdG_towHd`, `liftF_valN`): `TowHd` at the bundle's gated `.first` heads
  `rungHdG … (some kOpen) … k out`, `r` = the next `mH − |nHeads (towStps …)|` record heads, from `GateR`, the guard,
  `mH ≥ |nHeads (towStps …)|` and the record prefix `stpsOps (towStps … tgt pt gens) <+: out.2.getD k []`.

### Coordinator's TowHd check (note after sj7-g43)

1. Heads: `hdF k o := RungGJ.rungHdG Rm Ks S kOpen hk (fun c => Wf (c + off (some kOpen))) sHd sEnt nH mH key J nB
   loJ hiJ o0 k o` (the same heads `RungTr`/`hcovL_JG`/`HpfxTJ` use), with `sHd = sEnt = 1` (the parent absorb),
   `mH = |nHeads (towStps …)|` (a constant at J: `rounds = G.k`, `|gens| = checks`), so `r = []`.
2. `TowHd` for those heads: `towHd_rungHdG` (gated with BatFstJ), reducing it to (i) `GateR` (J7b's
   `SBGate.gateR_of_ops`/`gateR_of_trace`, S twin under ruling J7b-1), (ii) the guard (item counts), (iii) the RECORD
   PREFIX `stpsOps (towStps … cxJ tgt pt gens) <+:` block `k`'s tower record at the accepted run's values, with whole
   steps and fits at `Rm := fun _ => false`. (iii) is a fact of the twin pass's deterministic computation
   (`TwRung.jcFirstReplayOCT`'s record; head already `TwHead.jcFirstReplayOCT_hd`), NOT yet proved: next item.
   Also needed there: `cxJ` (my plan digest via `ctxTr`) equals `jcContextOC … r.2.1`'s value (`TermPos` lemmas).
3. Agreement: `RungTr`/`hcovL` and `MsgIn`'s `ctMsg` read position `0` = the parent absorb (`RungHdJ.rungHd_recHd`),
   which is `towStps`'s first step; `GdLen`'s `c_T` part (`a₃ < |τT|`, whole steps at `aT = 10`, `a₃`) holds on
   `towStps`'s trace (`BatTwA.towCut`) when `mH` covers `towStps`. One choice of heads serves all; no finding.

### Ruling J7b-2 (tower-generic block verifier)

`Bat*` reads the tower only through `JAccW` → `towerVerify` acceptance (`W2HandJ.jAccW_tv`/`jAccW_w2`) and then only the
decode, the bind and the FIRST rung's replay (`towerVerify_ok_iff`; the later-chain conjunct is discarded). A thin
restatement at `evFirstG` / `JAccWG` (lc := `laterChainR lrV2`) needs J7b's `JAccWG → towerVerifyG` hand-off; to do
once J7b posts the signatures.

## Plan for the next session

1. The record prefix (iii) for block `k` at the twin pass (`jcFirstReplayOCT` record content on acceptance; `cxJ`
   agreement), then `TowHd` at `hdF` closed.
2. The `hcFirst` wiring at the bundle's form (`FirstCtAsm.hcFirst_jB` + `hbat_jBF`) and the `evFirstG` restatement.
3. SW* items (coordinator assignment): IN-C covers `hcInLk`/`hcInSd` at `FinASJ.aF`, `InSatA`, `Ics` = `shdP_IinR`;
   census data (`J7CensusTS`, `cenJL_le`, `Xw`, `hSide`); replay listings `hR_hd`/`hT_hd` with `hrep`/`hposN`.

## Session 21

Merged: nothing new at start; after sj7-g45, `claude/seal-red` (sred-g38, the lc-generic bundle `BundleLG.J7DataTQG`)
and `claude/seal-j7b` (SBVer, SBBr, SBTrace, SBGateS, SBFix; root-import conflict kept both sides, `7c43219f8`).

| Commit | Files | Gate | Gate output SHA-256 |
|---|---|---|---|
| `f7a8671cf` | `JRunSoundClosure/BatRecJ.lean`, `BatRecT.lean` | sj7-g45 PASSED (AXIOMS OK, NONVACUITY OK) | `8823c7ef6680bb3defc9bbf509f2017b896b255f862f6c171ec2fdbdaf33b3f9` |
| `d4b1066c0` | root imports of BatRecJ, BatRecT (root builds, sj7-b24) | | |
| `47b84ef2d` | `JRunSoundClosure/BatAccG.lean` | sj7-g46 PASSED (AXIOMS OK) | `c9bd90a1e80f338b678a34f79a73ddf89500cd47b4bc664dfcd04609174e2243` |

### Item 1 (done): the record prefix and the `cxJ` agreement

* `BatRecJ.frT_rec` (any column authenticator `au`, so D109's salted leaf too): an accepting first-rung twin
  `jcFirstReplayOCT au …` records exactly `stpsOps (towStps P o parent tgt pt gens)` at its own values, which are the
  executable's (`claimBatch`, `firstStartT ∘ firstT0` then `challengeFp2`, `foldRounds`, `challengeIndices`, the column
  loop at `au`); premises `hm2`, `hwB` only. `frT_recV` (v1): the same record for EVERY `TowV`-style triple.
  Supporting: twin-combinator inversion (`wOGuard_some`, `wOBind_some`, `wBind_eq`), records of the loops on success
  (`foldT_rec`, `idxLoopT_rec`, `chIdxT_rec`, `drawStepT_rec`, `drawFoldT_rec`, `drawsT_rec`), `jcOldColsOCA_len`,
  `towStps_ops` (the step list as the twin's operations).
* `BatRecT.ctx_cxJ`: `jcContextOC P.kOpen P.Gg r.2.1` runs to `BatTwJ.cxJ` at an accepting bind of the transcript after
  `vSJ` (`bind_parent`, `context_ctx`); `bind_ws`; `termT_pfx` (terminal twin record starts with the first rung
  twin's); `acc_of_tv`; `termT_tow` (for every `TowV` triple the prefix holds at block `j`); `towHd_term` (`hTow` of
  `hbat_jBF` at `rungHdG … k out` from `GateR`, the guard, `pass_blk`'s record equation).
* OPEN, as named premises (facts, not conclusions): the HEADER IDENTIFICATION at block `k` (decoded rung `= o.rung`, roots,
  `sc = (o.src, o.va, o.vh)`, `tM` = transcript after `vSJ pr o.jo`) is the pass-to-header bridge `hBr` (plan item);
  `hok`/`hfit`/`hm` are profile facts at the bundle's `W` (`StpOK` widths of `towStps`: `W` at `K_open` counters `0..`
  is `1` (ε), `1` per round, `m2`, `wB`; fits at `Rm = false` are length bounds).

### Item 2/3 (started): `hcFirst` at `BundleLG.J7DataTQG`'s field (`SBVer.evFirstG LC`, `LC := laterChainR lrV2`)

Coordinator note 16:08Z: state `hcFirst` exactly at the `J7DataTQG` field. Dependency scan of the v1 chain
`FirstCtAsm.hcFirst_jB` + `BatFstJ.hbat_jBF`: `evFirst`/`JAccW` (v1, later chain inside `towerStep`) is consumed at
(i) `W2HandJ.jAccW_tv` (towerVerify acceptance), (ii) `W2HandJ.jAccW_w2` (via `towerStep_w2`, W2's batch),
(iii) `BatTwJ.batTow_J` (header length `hWa.1.1`, slot loop for `hal`, `hx_forest`), (iv) `BatTwA.win_execF`
(`towerVerify_ok_iff`, first three conjuncts only), (v) `FirstCtSt.bindSt_false`/`bindDoom_st` via
`InclJ.evFirst_atG_src` and `stmt_J` (header, slots, `¬ TowerTrue`), (vi) `hn'` (claims count on `JAccW`).
Every one reads only the decode, the bind, the first rung's replay, the header and slot/mask checks; none reads the
later chain's value. `W2GoodB` itself has no later chain (it is stated at `w2HandOf`). So the thin restatement is a
set of G twins, no semantic change. Done this session (`BatAccG`, gate sj7-g46): `towerVerifyG_first` (decode/bind/first
replay of an accepting `towerVerifyG lc`, any `lc`), `jAccWG_tv` (twin of (i)), `acc_of_tvG` (the `hacc` of
`termT_tow` at every `lc`).

## Plan for the next session

1. G twins, in order: `towerStepG_w2` + `jAccWG_w2` (ii); `win_execFG` (iv, copy of `win_execF` from
   `towerVerifyG_first`); `hx_forestG`/`roots_forestG` and `batTow_JG` (iii) in a new `Bat*` file; `hbat_jBFG`;
   `evFirstG_atG_src` + `stmt_JG` + `bindDoom_stG` (v), then `hcFirst_jBG` (twin of `FirstCtAsm.hcFirst_jB` with
   `hBad` at `evFirstG LC`), then the field form at `BundleLG.J7DataTQG` with `LC := laterChainR lrV2`, `Xw (.inr (k,
   .first)) := XwF … X0`, per-oracle header `o` with `i0J pr o = a₁` (constant). Estimate 700-1200 lines.
2. SW* items 4-6 at `J7DataTQG`'s fields (`hcInLk`/`hcInSd`, census, `hR_hd`/`hT_hd` with `hrep`/`hposN`).
3. The `hBr` header identification for `termT_tow`/`towHd_term`; the profile facts `hok`/`hfit`/`hm` at J's `W`.

## Session 22

Merged: `claude/seal-red` (sred-g39, FinalCSJ/CenAS/CenLaterAS) and `claude/seal-j7b` (root-import conflict kept both
sides, `a8f01d07b`).

| Commit | Files | Gate | Gate output SHA-256 |
|---|---|---|---|
| `7811c6082` | `JRunSoundClosure/BatW2G.lean`, `BatTwG.lean`, `BatDoomG.lean`, `BatFstG.lean` | sj7-g47 PASSED (AXIOMS OK, NONVACUITY OK) | `a13d7d977b318113fac02a7f4fae1a6c4eb8b1a80c87cfa225dd6d53fb1bd8df` |
| `933e0581c` | `JRunSoundClosure/BatFldG.lean`, `BatFldS.lean` | sj7-g48 PASSED (AXIOMS OK, NONVACUITY OK) | `c67b68c5214170d0d5770b59f119437983c6e00e5e20aa8704ddbe87af6cb636` |
| `309bb84df` | root imports of the six files above (root builds, sj7-b30) | | |

### Item 1 (done): generic-chain twins, every later chain `LC`

No step reads the later chain's value; no premise added or dropped relative to v1.
* `BatW2G`: `towerStepG_w2` (hand-off of an accepting generic tower step), `jAccWG_w2` (twin of `W2HandJ.jAccW_w2`),
  `jAccC_of_WG` (core `StmtJ.JAccC` of `JAccWG`), `clJC_runC` (`clJC_run` from the core), `win_execFG`, `hx_forestG`.
* `BatTwG.batTow_JG` (twin of `BatTwJ.batTow_J`); `BatFstG.hbat_jBFG` (twin of `BatFstJ.hbat_jBF`).
* `BatDoomG`: `evFirstG_atG_src`, `stmt_JC` (stmt_J on the core, LC-free), `bindSt_falseG`, `bindDoom_stG`,
  `hcFirst_jBG` (twin of `FirstCtAsm.hcFirst_jB`, `hBad` at `evFirstG LC`, `hn'` at `JAccWG LC`).

### Item 2 (done): the field form

* `BatFldG.hcFirst_fldG`: conclusion = `J7DataTQG.hcFirst`'s body at `Rm := fun _ => false`,
  `Xw (.inr (k,.first)) := XwF … X0`, for every `LC`, families, `Adv`, `vOC`; per-oracle data `FstBatG` (header `o`
  per oracle, `i0J pr o = a₁`, `aT = 10`, `a₃ = 9 + n2J P o + wB`). `BatFldS.hcFirst_fldS`: the S instance
  (`LC := laterChainR lrV2`, `aF (s*S cfg) (aProj s0 A)`, `Adv := aProj s0 A`, `key := cfg.key`). Posted on the log.
* Stated at J7DataTQG's CURRENT type. Ruling J7c-1 (b) may add guess / no-collision premises to the covers: then
  XwF's guess and collision disjuncts are contradicted and `Xw` can shrink to `X0`; adapt once the reduction lane
  posts the type.

### Item 3 (done): open premises of `hcFirst_fldG` and owners

* J7b, `hBr`: the header identification in `FstBatG` (`hA`, `hoA`/`hoH`, `hva`/`hvh`, `hse`/`hf`, `hdec`, `hsq`)
  and `towHd_term`'s record facts (`hrec0`, `hd`, `hr`; `hacc` from `BatAccG.acc_of_tvG` + `jAccWG_tv`), which give
  `hTow` through `BatRecT.towHd_term`.
* J7 (me), once J7b fixes `Wf`: `hok` (StpOK of `towStps` under K_open: width 1 at counter 0 and at each fold round
  `1 + j`, `m2` at `1 + rounds`, `wB` at `1 + rounds + m2`; `towPre` and `t3Stps ++ [batLb]` are absorb-only, use
  `Widths.stpOK_ab`, `Widths.stpOK_folds`, an append lemma), `hfit` (item lengths at `Rm = false`), `hm`
  (`mH ≥ |nHeads (towStps …)|`), `h1ok`/`h1fit` (block run + bind steps), from `JDeployedConstsJ`.
* Windows / heads owners (J7b): `hwT`, `hwB`, `hshT`, `hshB`, `GdLen`, `BindHd`, `MsgIn`.

### Item 6 (coordinator, moved from J7c): replay listings at S's pass, `RepS*` files

* `RepSPos`: `vOCJsTG_log` (log of the recording pass at any `au`/decoders = log of `VSing.vSingOC` at the same
  decoders and `prj ∘ blkOCJT au`), `hposN_JTG` (`PosN 56` from `vSingOCG_trp`'s premises; decoders' `PosN 0` named),
  `hposN_JT` (J's installed decoders, discharged under `hsep`, any `au`).
* `RepSInv`: `jcInC_countL`, `jcIn_fullL` (IN-C count/cap at `RtIncL lr`), `hposN_JRTG` (twin of `InvR.hposN_JR` at
  `vOCJsTG` and `RtIncL lr`; left: `hc`, `hcst`, `hlH`, `hlIn`, `hI`/`hF`/`hO`, `hB`).
* Commit `8c6d166b3` (`RepSPos.lean`, `RepSInv.lean`), gate sj7-g49 PASSED (AXIOMS OK, NONVACUITY OK), output SHA-256
  `7138ea24d1918df1170a389ea70b070548546ae4d45d3d4af59ae206e7b13777`; root imports `9f912e731` (root builds, sj7-b32).

## Plan for the next session

1. Item 6 continued: (a) S's decoders' `PosN 0` facts (`hI`/`hF`/`hO`; at S's decoders, the KeysQ route if they are the
   installed wire decoders; check what S's pass uses, which is still a free `vOC` in `FinalCSJ`); (b) `hB` (each block
   on its guarded path keeps `AtP` at `prj ∘ blkOCJT au`, au := the lrV2 authenticator); (c) `hlH`/`hlIn` from the
   run root listing `hR_hd G := trI Stp ℓ (runHd …)`; (d) `hrep`: NO v1 producer exists (`FinJ4F.hrep_port` only
   ports). For the run root it should follow from the final `AtP` invariant (its last conjunct: the chain's queries up
   to `pre` are in the log); for the tower chains `hT_hd G k` from block `k`'s recording computation. Estimate
   800-1500 lines.
2. `hok`/`hfit`/`hm` once J7b posts `Wf`.
3. Adapt `hcFirst_fldG` to the reduction lane's J7c-1 restatement when posted.

## Session 23

Merged: `claude/seal-j7b` (with J7c's SWSide/SWInC; root-import conflict with `claude/seal-red` kept both sides,
`0376e7f7a`), `claude/seal-red` (sred-g40, then sred-g41: `BundleSG.J7DataTQS`, the guarded bundle).

| Commit | Files | Gate | Gate output SHA-256 |
|---|---|---|---|
| `7372036cf` | `JRunSoundClosure/RepSRun.lean`, `RepSRoot.lean`, `BatFldSG.lean` | sj7-g50 PASSED (AXIOMS OK 1502 modules, NONVACUITY OK 769) | `0698d8b431d2b172cc9f045089c5912cca1dd34a3dc8a4501938a74042575364` |
| `45e23de9c` | root imports of the three files above | root builds (sj7-b36) | |

### Item 6 (run root done; the rest moves to the J8 lane)

* `RepSRun` (generic in the chain encoding, components and invariant): the pass's actual values at `H` (`tnA`,
  `t0A`, `x1A` = the state entering block 0 or `none` on an early exit, `sA … x j` = `jcLoopOC`'s state after `j`
  blocks, `opsA … n` = the run's operations after `n` blocks, the header on an early exit), the loop's step equations
  (`sA_succ_none`, `sA_succ_ref`, `sA_succ_blk`) and `sA_pfx` (operations after `j` blocks a prefix of those after
  `n ≥ j`); **`vSingOCR_trp`**: `Trp (2·(nb + 2))` of `VSing.vSingOC` with a FINAL post-condition `Fn`, the block
  fact asked only at the actual state `sA … x j` on block `j`'s path (no skip premise; unindexed invariant).
* `RepSRoot`: **`hdsRA`** := `RunHd.hdsR … key hk (opsA … blocks)` (THE RUN ROOT'S LISTING `hR_hd G` at `H := G`);
  `RootQ` (every query of a listed chain in a log), `hdr_pfx_opsA`, `len_hdsR`, `rootQ_of_atP`; **`root_trpR`**
  (`Trp` with post-condition `RootQ` at `InvR.AtP`; `hNew`, `hHdr`, `hIn` (IN-C uncapped by `jcIn_fullL` at
  `RtIncL lr`), the position tags and EVERY listing premise discharged); **`root_passT`**: at `vOCJsTG au …` (any
  authenticator, decoders, first rung) `PosN 56` of the pass log after `P0` (THE `hposN` FIELD) and `RootQ` at
  `P0 ++` the pass log (THE `hrep` FIELD AT `q = (cR, hR_hd G)`).
* Open premises of `root_passT` (none carrying a conclusion): `hpar`/`hfit` (the run rule `Wf (c + off key)` parses
  `opsA … blocks` and its items fit; from `Wf`), `hc`/`hcst` (`(cR, hdsRA …) ∈ rep`: `RepJ.repJ_memR`; `st cR` the
  run's start), the decoders' `PosN 0` (`hI`, `hF`, `hO`; at S's salted-leaf decoders the KeysQ route needs every
  decoder query outside `Ks`, FINDING J7c-2 context), and **`hBlk`**: from `AtP … P t pre` and the listing condition
  `(opItems 0 (pre ++ block ops)).map (std key) <+: hdsRA items`, the block computation
  `prj (blkOCJT au …) j fr t` keeps `AtP` at `pre ++ z.1` with `PosN 0`.

### HAND-OFF TO THE J8 LANE (item 6, coordinator 17:01Z): exactly where it stopped

1. `hBlk` (the block computation, per block): parts of `TwTerm.jcBlkOCT` in order: (a) `jcOpsN 2 t (jStageOps …)`,
   (b) `jcSrcOCs` (check its queries: slot reads on the run transcript?), (c) `jcOpsN (nB j) t0 (jcPreOps …)`,
   (d) the terminal part `jcTermOCHT au …`, (e) `jcOpsN (nB j) tM (jTowerOps …)`. (a), (c), (e) are run-chain replays
   by `InvR.trp_opsP` once the caps do not cut (cap facts: `SBRep.JcLenRepG` shape, but needed at EVERY oracle on the
   path, not only accepting traces; `RepSInv.jcIn_fullL` is the IN-C model). (d): v1 model
   `TermPos.jcTermOCH_posOK` (bind on the run chain, anchor chain `cA`, plan chain `cP`, wire decode outside `Ks`,
   tower chain via `TailPos`); a twin at `jcTermOCHT au` is needed (log equal through `prj`). `TailPos` (the tower
   chain `cT`): from the RECORD (`TwPrim` twins record exactly the operations applied to the tower transcript, also
   on failure); planned listing `hT_hd G k := trI Stp ℓ (hTfA ((Adv.bind vOC).run G) k)` (session-16 design,
   `HpfxTJ`), i.e. the lifted heads of block `k`'s record under `off (some kOpen)`. Needed: a generic lemma "a twin
   computation from a transcript at position `pre` of chain `c` asks only `RepAt` steps and ends at `pre ++ record`"
   (by the twin combinators: `wRet`, `wLift` (no link query), `wBind`, `wOps` via `VPos.jOpsOC_posOK`, `jcSqOCT`).
   Partial-step caution: `hrep` needs ALL listed queries in the log, so the record must end on a whole step of `Wf`;
   at J `allowZero = true` (`JGeom`), so `jcDrawFieldOCT` never aborts inside the `wB` step; check every other
   multi-squeeze step (`m2`, the index loop: fixed `ceil(n/4)` squeezes, no abort).
2. `hT_hd`, `hA_hd`, `hP_hd` and their `hrep`: the tower chain from the record (as above), anchor/plan chains from
   `TermPos.anchorOps`/`ctxOps` (fresh `kOpen` transcripts, three absorbs).
3. `hpfx`, `hℓr`: `HpfxTJ.wdBJ_hpfxT` (v1 at J's pass, generic in the leaf) and the bound `ℓ`.
4. Bundle form: `hposN`/`hrep` at `vOC := S's pass` = `(root_passT …).1`/`.2` with `P0 := (Adv.runLog G).2`, then
   the three non-root chains' `hrep`.

### Item 3 (done): `hcFirst` at the guarded bundle (`BundleSG.J7DataTQS`, sred-g41)

`BatFldSG.xwF_guard` (generic: under `¬ FreshHitQ` and `NoCollL` of the run log, `Y ∨ XwF … X0` gives `Y ∨ X0`);
**`BatFldSG.hcFirst_fldSG`**: `hcFirst_fldS`'s premises, conclusion = `J7DataTQS.hcFirst`'s body at block `k` with the
two guards after `RunAcc` and **`Xw (.inr (k, .first)) := X0`** (the guess and collision disjuncts are gone, as the
ruling allowed).

### hok / hfit / hm

Not started: J7b has not posted `Wf`. Per the coordinator (17:01Z), state them next with `Wf`'s per-counter values as
named instance premises.

## Window-system survey (new ownership from the next session, coordinator 17:01Z)

Fields: `Rm := fun _ => false`, `Ks`, `off`, `Wf`, `hWf`, `hW64`, `ι`, `st`, `hinj`, `hst`, `Wd`, `cR`, `cT`, `cA`,
`cP`, the five distinctness facts, `hroot`, `he`, `hdis`, `hround`, `hstab`, `chs`, `hwin`, `ℓ`, `hℓ`, `eFst`,
`eLat`, `heFst`, `heLat`, `bR`, `hRw`, `hRbud`, `hTwF`, `hTwL`, `hcovL`.

### Windows (`JWin5 = JStW4 ⊕ (Fin 26 × JBW8)`, 213) and their squeeze counters

Counters move only on squeezes (`Exec.opsCtr`). Two keys are in the forest: the run key (`off = 0`) and `some kOpen`
(`ForestJT.KsT`, `ksT_J`); every other query (Merkle, salted leaf) must be outside `Ks`.
* Run transcript (run key, counters from 0): header, `bind_root` + IN-C (`cIn` squeezes, the first gap of
  `CBHdrJ.gsJ cIn = (cIn + 822) :: replicate 25 822`), then per block `segJ 23 156 g = replicate g 1 ++ [1, 48, 64,
  156]` (stage, `2·23 + 2`, 64, the tower ops `wT = 156`), then OUT-C and the tail `tl`. Rule `CBHdrJ.wRunJ cIn tl`
  (`CBRun.wRun`); IN-C covers take `wRunJ cIn tl` for any `tl`, OUT-C's `wRunJ cIn (replicate gO 1 ++ tl)`:
  choose `Wf := wRunJ cIn (replicate gO 1 ++ tl0)` (session-8 note).
* Stage windows (`.inl`): `census` (`WdCen`, census data, reduction lane), `inLk` (IN-C LogUp, from header `H + 1`,
  `H = Rt.hdr.length + 4`), `inSd` (slots/define from `H + 20`), `outLk` (from `hdrO + 1`), `outSd` (from
  `hdrO + 8`); v1 instance `GsJ.gSJ` / `GsOkJ.gSJc` / `gSJc_ok` (WinOK, roots, `ePot` within `bRJ 267 666`). AT S:
  IN-C's must use J7c's `SWExt.sshΦICG` / `stgFstICG` with `cx := cxS` (FINDING J7c-2), not v1's `sshΦIC`.
* Block windows (`.inr (k, ·)`): `bind` (run key, guard at `a₁ - 1`, `a₁` the bind window end), `first` (tower key
  `kOpen`, heads `RungGJ.rungHdG … k o` with `sHd = sEnt = 1`, `c_T` window from `aT = 10` to `a₃ = 9 + n2J P o + wB`),
  `later`, `m`, `sc`, `rel`, `lk`, `io` (run key, block `k`'s segment `[lo k, hi k)` with `lo k := Rt.hdrLen bl k`).
* Tower key rule: the record's steps `BatTwA.towStps = towPre (absorbs) ++ s2 (1 per fold round) ++ t3Stps ++
  batStps wB`, i.e. widths `1` at counter `0` (ε) and each round `1 + j`, `m2` at `1 + rounds`, `wB` at
  `1 + rounds + m2` (record, session 22). One `Wf` serves both keys only through `off`: put `off (some kOpen)` past the
  run's runs, on a dedicated segment of `tl0` holding `[1, 1 × rounds, m2, wB, …]` (`wRun`'s docstring: "past the
  tail's unit runs, the tower key"). Then `hok`/`hfit`/`hm` follow from that segment.

### What exists (gated, this lane)

`WdOkJ.wdBJ_ok`/`wdBJ_root` (block windows' WinOK and roots), `HdisJ.wdB_ok`, `RwJ.hRwJ` + `NdJ.hRbudJ_J` (`hRw`,
`hRbud` at `bRJ 267 666`), `HcovJ.hcovL_J` and `RungGJ.hcovL_JG` (the rung part of `hcovL` via `RungTr`/`TermW`,
heads `rungHdG` gated by `GateR`), `HpfxTJ` (`rungHdG_pfx`, `rungHdG_shape`, `rungHdG_bnd`, `wdBJ_hpfxT`), `CBChs`
(`lpParse`, `headsRB_pfx`, chs/hwin design, FINDING 15 (a)), `ForestJT` (`stT_run`, `stT_plan`, `stT_anchor`,
`KsT`), `WinStJ` (stage `Rbr`/`VwLoc`/positions), `BatFst*`/`BatFld*` (first-rung windows' facts).
Open: one `Wf`/`off` at S, the census window, `he`/`hround`/`hstab` for the whole family at S's stage windows
(J7c-2 generic forms), `eFst`/`eLat` with `heFst`/`heLat`, `hTwF`/`hTwL`, and `hcovL` beyond the rung part.

## Plan for the next session

1. Window system at S (new ownership): fix `Wf`/`off` (run rule plus the tower segment; post the exact definitions
   for J7b); assemble `Wd` from `gSJc` at J7c's generic IN-C forms and `wdBJ`; `he`, `hdis`, `hround`, `hstab`,
   `chs`/`hwin`/`ℓ`/`hℓ`, `bR`/`hRw`/`hRbud`, `eFst`/`eLat`, `hTwF`/`hTwL`, `hcovL`.
2. `hok`/`hfit`/`hm`/`h1ok`/`h1fit` at that `Wf` (or with `Wf`'s per-counter values as named premises meanwhile).

## Session 24

Merged: `claude/seal-j7c` (sj7c-g4, `SWLam`). Window system at S (sole owner since the coordinator's 17:01Z
assignment).

| Commit | Files | Gate | Gate output SHA-256 |
|---|---|---|---|
| `92e464a53` | `JRunSoundClosure/WinSWf.lean`, `WinSEf.lean` | sj7-g52 PASSED (AXIOMS OK 1507 modules, NONVACUITY OK 772) | `f01a549eae6e512998ded418fd8a6492db383462481741c28074141ec010a78b` |
| `91b156c62` | root imports of the two files above | built in sj7-g52 | |

### Item 1 (done): `Wf` and `off`, POSTED

`WinSWf` (namespace `ZK60.Lib.SegmentRun.JRunSoundClosure.WinSWf`):

* `twS kr m2 wB lat := replicate (kr + 1) 1 ++ [m2, wB] ++ lat` (the tower key's runs: the first rung's `ε` and `kr`
  fold rounds, `m2` positions, `wB` BAT draws; then the later rungs' `lat`, at J `LaterWidths.nsLat k₂ m₂₂ wB₂ k₃ m₂₃
  wB₃ m2B`: W2, W3, BASE continue on `K_open`);
* `tlWS gO kr m2 wB lat := replicate gO 1 ++ twS …`;
* **`WfS cIn gO kr m2 wB lat := CBHdrJ.wRunJ cIn (tlWS gO kr m2 wB lat)`** (= `wRunJ cIn (replicate gO 1 ++ tl0)`,
  `tl0 := twS …`);
* **`offS kO cIn gO := JTower.offJ kO (oTS cIn gO)`**, `oTS cIn gO := CBRun.offT 23 156 (gsJ cIn) gO`, `oTS_eq`:
  `= cIn + 28366 + gO`; `offS_open`, `offS_key` (`key ≠ some kO → offS … key = 0`, the run rule's offset `0`).

Instance numbers (the bundle fixes them; none depends on `G`): `cIn = sqN P0` (run part before block 0: header,
`bind_root`, IN-C), `gO ≥ sqN` of OUT-C and the tail, `kr = G.k` (`BatW2G`: `rounds.length = P.G.k`), `m2 = P.m2 =
idxCnt checks checks`, `wB = P.wB = 1 + 2·|cols|`, `lat` the later rungs' runs.

Proved: **`hWf_S`** (`0 < m2`, `0 < wB`, `lat` positive), **`hW64_S`** (`m2, wB, lat ≤ 2^64`), **`WfS_tow`** (at
`K_open`, tower counter `c`, the rule reads `twS` at `c`), and the first-rung window's tower premises of
`BatFstJ.towHd_rungHdG` / `BatFldG.FstBatG`'s `TowHd`: **`hok_S`** (`StpOK (fun c => WfS … (c + offS kO cIn gO (some
P.kOpen))) 0 (towStps P o cx tgt pt gens)`, from `P.kOpen = kO`, `P.m2 = m2`, `P.wB = wB`, `rounds.length = kr`,
positivity and `cIn + 28366 + gO + (kr + 1 + m2) < 2^64`), **`hfit_S`** (every item fits at `Rm := fun _ => false`,
`2^20 ≤ L < 2^64`), **`hm_S`** (at most `16 + 2·kr + wB` heads: the head count `mH := 16 + 2·kr + wB`, from
`|gens| ≤ |cols|` and `wB = 1 + 2·|cols|`), `towV_gens_le` (`TowV` gives `|gens| ≤ |cols|`).

### FINDING J7-24 (Lean-checked, `WinSWf.h1ok_false`): `h1ok` / `BindHd` fail at the shared rule for blocks `k ≥ 1`

`BatFldG.FstBatG` (`hBatData` of `BatFldSG.hcFirst_fldSG`) and `FirstCtAsm.BindHd` (`hbh`) ask
`StpOK (fun c => Wf (c + off P.key)) 0 (vSJ pr o.jo ++ Y)` and bind heads `nHeads key 0 (vSJ pr o.jo ++ Y) ++ r`.
`vSJ` steps block `k`'s CUMULATIVE header (`hdrSq = cIn + 1091·k`) one squeeze at a time; the shared run rule reads
block `0`'s row-coefficient run `48` at counter `cIn + 823` (`WfS_M0`). So for every block output with at least
`cIn + 824` header squeezes the premise is false (`h1ok_false`, any `Y`). Any single rule that keeps block `0`'s `M`
run whole (the `M` windows need it, closure FINDING 8) has the same conflict; `off` cannot help (the run key's offset
must be `0`). The same `h1ok` feeds the tower lane's segment-1 chain (`BatChainJ`/`BatChainX`: `segOK_J`, `len_seg1`,
`tau3_eq`, `tgtJ_seg1`, `tRem_a2J`), so `hcFirst` at blocks `1..25` is not dischargeable as stated. Block `0` is fine.
Options: (a) twin the segment-1 chain with the run through `M` given as a step list `Z₁` (any whole-step parse under
`Wf` with `vSJ`'s operations: at J `CBHdrJ.zhJ` (`zhJ_ok`, `zhJ_ops`) for the header, unit steps for the roots and
slots, `mStps`); the chain reads `vSJ` through its operations, item count (`i0J`) and fits, so the twin should be
mechanical, spanning `BatChainJ`, `BatChainX`, `SegOK`, `FirstCtMsg`, `BatTwJ`, `BatFstJ`, `BatFldG`, `BatFldSG`
(estimate 1–2 sessions); (b) heads from block `k`'s own segment start `pfxJ k` (chain lemmas generic in the start
counter; larger); (c) separate per-block bind transcripts (contradicts the single run transcript). Recommendation (a).
Not FOR VICTOR (the constant is unchanged).

### Item 3 (part): `eFst` / `eLat`, `heFst` / `heLat` (done, `WinSEf`)

`eFstS Wd := CBSegL.eTBlock Wd .first`, `eLatS Wd := eTBlock Wd .later` (supremum over the blocks, the tower half of
`CBSegL.eSupJ`); `heFst_S`, `heLat_S` (any `Wd`, no premise); `eSupJ_cT`.

### Window objects: status

* `Ks := ForestJT.KsT key kO`, `ι := JRootT`, `st := stT key domain hL kO h64`, `hinj := stT_inj … hkey`,
  `hst := stT_hst … hs`, `cR/cT/cA/cP := .run/.tower/.anchor/.plan`, `hRT … hPT := rootT_RT …` (ForestJT, gated
  earlier; the constructor uses them directly).
* `Wd`: `HdisJ.wdB gS (gBJ …) hi` with `hroot`/`he`/`hround`/`hstab` from `WdAsmJ.wdJT_root/he/round/stab` (generic in
  the stage family). OPEN at S: the stage components' `WinOK` at S's IN-C readers (`SWLam.jcsi_ΛIG`, `SWExt.sshΦICG`,
  `stgFstICG` at `cxS`): needs the twins of `WinStJ.stInLk_hR`, `stInLk_hΛ`, `stInSD_hR`, `stInSD_hΦ`, `stInSD_hF` at
  the generic readers (J7c's FINDING J7c-2 stack); the tower kinds' `WinOK` (`hTf`/`hTb`/`hTl` of `WdOkJ`).
* `hdis` (`HdisJ.wdB_hdis`), `hRw`/`hRbud` (`RwJ.hRwJ`, `NdJ.hRbudJ_J`), `hcovL` (`RungGJ.hcovL_JG`): generic in
  `Wf`; apply at `WfS`.

## Plan for the next session

1. FINDING J7-24's ruling; under (a), the segment-1 twin at a whole-step parse `Z₁` (if assigned here).
2. The S stage components: `GsJ.gSJ` at S's IN-C readers (`SWLam.jcsi_ΛIG`, `SWExt.sshΦICG`, `stgFstICG` at `cxS`)
   and their `WinOK` once the `WinStJ` twins at the generic readers exist (J7c's stack); then `Wd := HdisJ.wdB gSS
   (gBJ …) hi` and `hroot`/`he`/`hround`/`hstab` by `WdAsmJ.wdJT_*`.
3. `hdis`, `hRw`/`hRbud`, `hcovL` at `WfS` (generic lemmas), `chs`/`hwin`/`ℓ`/`hℓ` with the run root listing
   (`RepSRoot.hdsRA`) and J8's tower listings; `hTwF`/`hTwL` at `eFstS`/`eLatS` once `hT_hd` is fixed.

## Session 25

Merged: `claude/seal-j8` (sj8-g55, sj8-g56; root-import conflict resolved keeping both sides, merge `a4c97e206`),
`claude/seal-j7b` (sj7b-g8, sj7b-g9: `SBLat`, `SBMk`, `SBMj`, `SBMc`, `SBMs`, `SBMv`). No gate this session: the guard
paused checks for disk (coordinator note) before the gate could run. Nothing committed except this record.

### Item 1 (ruling J7-24 (a)): the segment-1 twin over a whole-step parse `Z`

Design: every bind-window fact reads `vSJ` only through its OPERATIONS (`nHeads_items`), so each `vSJ`-parse premise
is replaced by "a step list `Z` with `stpsOps Z = stpsOps (vSJ pr o.jo)` and `StpOK (Z ++ (bindAb o ++ [.sq wT]))`",
the heads `nHeads key 0 (Z ++ …)`; `h1fit` stays at `vSJ`'s operations (equal). All conclusions are word for word the
v1 lemmas'. `BatChainJ` / `BatChainX` are NOT on S's `hcFirst` path (`BatFldSG → BatFldS → BatFldG → BatFstG/BatDoomG →
BatTwG → BatTwA/BatW2G`, whose only `h1ok` consumers are `bindPre_forest`, `tRem_bind_forest`, `rdJ_forest_take`,
`hcx_forest`, `roots_forest`, `hx_forestG`); they serve the v1 nest-chain route only, so they were not twinned.

Files (under `formal/ZK60Formal/Lib/SegmentRun/JRunSoundClosure/`), in dependency order:

| File | Contents | State |
|---|---|---|
| `BatZB.lean` | `opsZ_app`, `rdJ_forest_takeZ`, `bindPre_forestZ`, `tRem_bind_forestZ`, `hcx_forestZ`, `roots_forestZ`, `hx_forestGZ`, **`BindHdZ`**, `bindHdZ_of` (v1 `BindHd` → `BindHdZ`, `Z := vSJ`); NV at BLOCK 1: `fxZ_ok` (`CBHdrJ.zhJ fxP0 [fxB] 1 d` parses at `WfS 5 0 0 2 3 []`), `fxZ_ops`, failure control `fxU_bad` (the unit-step header does not parse) | BUILT (sj7-b40, `lake build` OK), in `formal/`, not gated, not committed |
| `BatZT.lean` | **`batTow_JGZ`** (`BatTwG.batTow_JG` at `Z`) | BUILT (sj7-b40), in `formal/`, not gated |
| `BatZF1.lean` | **`hbat_jBFGZ`** (`BatFstG.hbat_jBFG` at `Z`) | BUILT (sj7-b40), in `formal/`, not gated |
| `BatZD.lean` | **`hcFirst_jBGZ`** (`BatDoomG.hcFirst_jBG` with `hbh : BindHdZ`) | BUILT (sj7-b40), in `formal/`, not gated |
| `BatZF.lean` | **`FstBatZ`** (`FstBatG` with `∃ Z rB, hZ ∧ StpOK (Z ++ …) ∧ heads = nHeads (Z ++ …) ++ rB`, the `vSJ` `h1ok` conjunct removed), `fstBatZ_of` (v1 instance), **`hcFirst_fldGZ`** | UNCHECKED draft, scratch `sj7/staged/BatZF.lean`; depends on `BatZF1`, `BatZD`, `BatFldG` |
| `BatZS.lean` | **`hcFirst_fldSZ`**, **`hcFirst_fldSGZ`** (the restated S field: `hbh : BindHdZ`, `hBatData : FstBatZ`) | UNCHECKED draft, scratch `sj7/staged/BatZS.lean`; depends on `BatZF`, `BatFldSG` |
| `BatZJ.lean` | **`zJ_ok`**: at J, `Zh ++ ownStps pr jo` has `vSJ`'s operations and `… ++ (ab ++ [.sq wT])` parses (from `CBHdrJ.whole_ok`; named rule reading `hw` at the bind's draw counter) | UNCHECKED draft, scratch `sj7/staged/BatZJ.lean`; depends on `BatZB` (and `CBHdrJ`) |

The four BUILT files were produced by `sj7/gen.py` (scratch) from the v1 files with counted text replacements;
`gen.py F S` regenerates `BatZF`/`BatZS`. The three drafts were moved OUT of `formal/` (identical copies in scratch
`sj7/` and `sj7/staged/`; nothing deleted) when checks paused; their build `sj7-b41` was queued and is expected to be
refused by the guard.

Conditions of ruling J7-24: v1 / block-0 instance holds (`bindHdZ_of`, `fstBatZ_of`); non-vacuity at block 1 (`BatZB`
NV, shared by all seven modules); no premise carries a conclusion (`hZ`, `StpOK` at `Z` are parse facts); constant
unchanged (no bound touched).

### Coordinator note (J7b sessions 6, sj7b-g8/g9): S's `M` window

When building `Wd`'s `M` component at S: read `SBMj.DmJG` at `cxS`, side event `SBMs.EvXJS`, `b4SS`'s `msX :=
msOfTab U 23 (SWExt.colsG cxS …)` (not v1's `Link.colsM`). `hcLater`: empty block event (`W2Good := fun _ => True`,
`SBLat`). Sc/Rel/Lk/IO block windows do not need the extractor (they never read the mask table). Names checked: `DmJG`
(SBMj.lean:94), `EvXJS` (SBMs.lean:112), `colsG` (SWExt.lean:90).

### Window system (item 1 survey)

`WdAsmJ.wdJT_root/he/round/stab` are generic in `Stp`, so at `Stp := stepsF … (WfS …)` they apply unchanged; their only
open inputs are the components' `WinOK` (stage: J7c's `WinStJ` twins at `cxS`; tower kinds) and the caps. `hdis`
(`HdisJ.wdB_hdis`) needs per-block item ranges `lo`/`hi` read off the windows' guards (not started).

## Plan for the next session

1. When the guard admits jobs: copy `sj7/staged/BatZF.lean`, `BatZS.lean`, `BatZJ.lean` into `formal/…/JRunSoundClosure/`;
   build `BatZS` and `BatZJ` (fix if needed; regenerate with `python3 sj7/gen.py F S`); gate `sj7-g53` over all seven
   `BatZ*` files; commit them, root imports separately; post the interfaces (`BindHdZ`, `FstBatZ`, `hcFirst_fldSGZ`,
   `zJ_ok`, `bindHdZ_of`, `fstBatZ_of`) for J7b's constructor.
2. Discharge at J: `hw` (the rule `WfS` at the bind's draw counter is `156` = `P.wT`), then `hZ`/`h1ok` of `FstBatZ` and
   `BindHdZ` from `zJ_ok` with `Zh := zhJ …` (`zhJ_ok`, `zhJ_ops`).
3. Window system: the `M` component per the coordinator note above; the stage windows on J7c's `WinStJ` twins at `cxS`;
   `hdis` ranges; `chs`/`hwin`/`ℓ`/`hℓ` and `hTwF`/`hTwL` on J8's tower listings.

## Session 26

Merged: the main line (up to date) and `claude/seal-red` @ `601a3007f` (sred-g59, with `claude/seal-j8`'s gated work).
Ruling (a) on FINDING (j7) received (the earlier `hcFirst` "S instance" was vacuous at S: `hPeq`, `hPm`, `fR`,
`merkleEncV` are v1's objects). J7 lane given back by the console after the other model's queue made no commits.

| Commit | Files | Gate | Gate output SHA-256 |
|---|---|---|---|
| `36e66af6e` | `JRunSoundClosure/BatZB`, `BatZJ`, `BatZT`, `BatZF1`, `BatZD`, `BatZF`, `BatZS`, `BatRA` | sj7-g53 PASSED (AXIOMS OK 1702 modules / 57,232 decls, NONVACUITY OK 969) | `82027c14d88224aa2531aa1701ec3ff78b4d2391a2ef3a5db11e05eb47193ba8` |
| `6147040ac` | root imports of the eight files above | root built in sj7-b47 | |

### Status of the `BatZ*` files under ruling (a)

* COUNT AT S (leaf-rule independent; docstrings say so): `BatZB` (`BindHdZ`, `bindHdZ_of`, `rdJ_forest_takeZ`,
  `bindPre_forestZ`, `tRem_bind_forestZ`, `hcx_forestZ`, `roots_forestZ`, `hx_forestGZ`; NV at block 1), `BatZJ`
  (`zJ_ok`: J's whole-step parse `Zh ++ ownStps pr jo` has `vSJ`'s operations and parses under the rule).
* v1 LEMMAS ONLY (docstrings: "counts for nothing at S"): `BatZT` (`batTow_JGZ`), `BatZF1` (`hbat_jBFGZ`), `BatZD`
  (`hcFirst_jBGZ`, at `jfJL` with v1's `VxAJ`), `BatZF` (`FstBatZ`, `fstBatZ_of`, `hcFirst_fldGZ`), `BatZS`
  (`hcFirst_fldSZ`, `hcFirst_fldSGZ`).

### Item 1 (started): the leaf-rule twin, layer A (`BatRA`, gated)

`firstBlockReplayR_eq_some_iff`, `fxReplayR_none`, `t5_vSJR` (`hPm : maskVerify = maskFieldR lr tag S`, from
`RtIncLJ.rt_mask_trR`), `jAccWG_tvR` (at `firstBlockR lr`), `acc_of_tvR`, `win_execFR` (column loop `oldColsR lr`).

### Layer C started (`BatRE`: builds (root build sj7-b47), NOT gated: sj7-g54 was refused by the guard at step zk-lean-names-26, host volume 39.6 GiB free < 40 GiB floor; file kept outside `formal/` in scratch `sj7/s26/staged_BatRE.lean` and the backup directory `drafts-20261207/sj7/s26/`)

`XEvR` (one role's salted extraction failure at ANY reader `absOf`), `xEvR_bound`, **`EvFirstAHS`**,
**`evFirstAHS_bound`** (`≤ 2·(collBound T Dig + (2T² + 2T)/|Dig|)`, exactly v1's `firstAH_code_extract_fail`),
`wXR_of_auth`, `xEvR_of_none`. The first rung's side event `X0` at S is `EvFirstAHS (absDigC (chainEncB ..))`: the
soundness constant does NOT change (same term as v1's `EvFirstAH`).

### Where the leaf rule and the extractor enter the `hcFirst` chain (survey)

1. Leaf rule only (layer A, done): `maskField` (`t5_vSJ`), `firstBlock` / `firstBlockReplay` / `oldCols` (`jAccWG_tv`,
   `acc_of_tvG`, `win_execFG`, `replay_vals`, `bind_blk` use only the replay iff).
2. W2 (layer B): `BatW2G.jAccWG_w2` and `LaterRecvA.hrecv_goodA` read `W2GoodA` / `Vw2A` (v1 extraction). At S:
   J7b's salted `W2GoodAS` and `CenSrcSJ.Vw2AS` / `vw2AS_of_auth`. Request posted to J7b.
3. Extractor (layer C): `jfJL`'s readers `FirstData.datLog` / `uLog` → `Vx.vxLog` / `uxLog` → `VxJ` / `UxJ` / `wX` /
   `colXR` (v1 `merkleEncV`); `RoleTie.VxAJ` / `VxHJ` (the `htie` premise); `ColAuthJ.hFU_auth`; `FirstVJ.firstVJ_q`
   (`EvFirstAH`'s verifier part `firstVJ` and its queries). Plan: `wAHG`/`wXG`/`VxJG`/`UxJG`/`VxAJG`/`VxHJG` over a
   per-role Option-valued extractor, S instance at `CenXSJ.colXS` (the same `sOpenX` as `SWExt.cxS` before `getD`);
   `_of_auth` from `BatRE.wXR_of_auth` outside `EvFirstAHS`; the verifier part's queries at `CenAuSJ.oqS`.
4. First-rung instance (layer D): `jfJLG` (= `jfJ` at `datLogG`/`uLogG`; `jfJ` itself is generic in its readers, so
   its reader lemmas `jfJ_rdH`, `jfJ_rdB`, … carry over); twins of the lemmas that unfold `datLog`/`uLog`:
   `FirstCtSt.bindDoom` (via `htie`), `FirstCtPl.hrd_jB`, `BatTwA.hcx_forest`, `BatFinJ.jfI`.
5. Chain (layer E): `BatTwG`, `BatFstG`, `BatDoomG`, `BatFldG`/`S`/`SG` twins at `lr`, the extractor and `Z` (from
   `BatZB`), instantiated at `b4SS`, `jPkR lrV2`, `maskFieldR lrV2` tag 23, `SBHBr.fHS`, `EvFirstAHS`.
6. `HalJ.jPk_tower_alS` at `jPkR lrV2` (claims alignment; per the hazard, through `logupSumW16 c0`, never `rfl`).

Estimate: 3,500-5,000 new lines, 6-9 lane-sessions.

## Plan for the next session

1. When disk is above the floor: copy `BatRE.lean` back into `formal/…/JRunSoundClosure/`, add its root import, gate (next gate `sj7-g55`), commit; post `EvFirstAHS` / `evFirstAHS_bound` as the first rung side event at S.
2. Layer C: `BatRX` (generic per-role extractor tables `wXG`, `VxJG`, `UxJG`, `VxAJG`, `VxHJG`, `vxLogG`, `uxLogG`,
   `datLogG`, `uLogG`, the `_stable` lemmas, the S instance at `colXS`, `wXG_of_auth` at S).
3. Layer B once J7b posts `W2GoodAS`; layer D, then E.
4. Window system (item 2) after the J7c interface for `IsStSDWin` at `sshΦICG cxS` is agreed.

## Session 27

Merged: the main line, `claude/seal-red` @ `113c906a0`, `claude/seal-j7c` @ `f640c88ce` (SWExt), `claude/seal-j7b`
@ `0fb2ec19d` (SBLw/SBLs/SBVw, `b4SSw`), all without conflict; after sj7-g57, `claude/seal-j7b` @ `54c8f5d70` (SBBg, SBDc, sj7b-g11/g12) and
`claude/seal-j7c` @ `a8b9eff7f` (SWLog, sj7c-g10), no conflict.

| Commit | Files | Gate | Gate output SHA-256 |
|---|---|---|---|
| `0859a3263` | `JRunSoundClosure/BatRE.lean` | sj7-g55 PASSED (AXIOMS OK 1,728 modules / 57,531 decls, NONVACUITY OK 995) | `b8c203e632f6f21948a442ee2d49ed743c7e3c5f5257a79b52f2b2e9539298e8` |
| `b01a97796` | root import of BatRE | built in sj7-g55 | |
| `e63a98820` | `JRunSoundClosure/BatRX.lean` | sj7-g56 PASSED (AXIOMS OK 1,729 modules / 57,570 decls, NONVACUITY OK 996) | `7b7b122482c51018d5a17ab11c6fb7a21f45ccd904dbfaebae5e5ab051203dff` |
| `0283c5676` | root import of BatRX | built in sj7-g56 | |
| `e550d8da4` | `JRunSoundClosure/BatRJ.lean`, `BatRD.lean` | sj7-g57 PASSED (AXIOMS OK 1,731 modules / 57,587 decls, NONVACUITY OK 998) | `daaec861c0cb4e88fc8221c1bea0b73dec20b6e01164090d20fa88fb3b93fc06` |
| `a22653be2` | root imports of BatRJ, BatRD | built in sj7-g57 | |
| `985cb5324` | `JRunSoundClosure/BatRS.lean` | sj7-g58 PASSED (AXIOMS OK 1,736 modules / 57,652 decls, NONVACUITY OK 1,003; includes the merged SBBg, SBDc, SWLog) | `8153eabf26076ad73c4fe7d981f69ee8bd9776e638ddde16b275a8e1783774b0` |
| `f19e3d8e9` | root import of BatRS | built in sj7-g58 | |

### Item 1 (done): BatRE gated (sj7-g55)

`XEvR`, `xEvR_bound`, **`EvFirstAHS`**, **`evFirstAHS_bound`** (`≤ 2·(collBound T Dig + (2T² + 2T)/|Dig|)`, v1's term:
the first rung's constant is unchanged at S), `wXR_of_auth`, `colXR_of_auth`, `xEvR_of_none`. Posted.

### Item 2: the twin layers

**Layer C (done, `BatRX`, sj7-g56).** Tables generic in a per-role extractor `cxr : Role → SWExt.ColEx L` (the IN-C
stack's extractor type): `wAHG` (A's words cut/padded to `nA`, then H's; no `none` branch, an empty extraction is the
empty word list), `wXG`, `VxJG`, `UxJG`, `VxAJG` (A's padded words alone), `VxHJG`, `vxJG_lift`, **`vxJG_roleSplit`**,
`vxJG_congr`; log readers `cutsL`, `rootsL`, **`vxLogG`**, **`uxLogG`**, `*_stable`, **`datLogG`**, **`uLogG`**,
**`hdat_of_rootsG`**, **`vxLogG_run`**; at S: **`cxSR tags L h64 ro := SWExt.cxS (tags ro) L h64`**, `cxSR_eq` (=
`CenXSJ.colXS`'s words), **`cxSR_of_auth`**, **`wXSR_of_auth`**, **`vxSR_folded_of_auth`** (outside `BatRE.XEvR` for A and
H, `srcCol` of the `authenticateR lrV2`-accepted A then H words is the model's `folded` of `vxLogG (cxSR ..)` and
`uxLogG (cxSR ..)` at the prover's roots, on any log extending the run's). The generic extractor reads H's column at
`nH` words (S's salted encoding is per lane count), so every generic statement carries `nH` after `nA`.

**Layer D, part 1 (`BatRJ`).** **`jfJLG U hbij cxr s hn hnQ mw e kr B wT W a₁ a₂ kk xOf A absOf nA nH dA dH pos rows coef
P xW2`** (`jfJ` at `datLogG cxr` / `uLogG cxr`, block parameters `P` a parameter), `hdat_forestG`, `datLogG_xOfJP`,
`datLogG_none`, `not_src_xOfJPG`, `hfam_jBG`, **`hrd_jBG`** (`CtFactsR`' per-message conjunct at `jfJLG`).

**Layer E, part 1 (`BatRD`).** `BatDoomG` at `jfJLG` / `BatRX`'s tables (generated by `s27/genRD.py`, counted
replacements): `evFirstG_atG_srcX`, `stmt_JCX`, `bindSt_falseX`, `bindDoom_stX`, **`hcFirst_jBX`** (the twin of
`hcFirst_jBG`: same named inputs `GdLen`, `BindHd`, `MsgIn`, `hbat`, windows, tie at `VxAJG`/`VxHJG`).

**Layer E, part 2 (`BatRS`).** **`jcRJS tags L h64 dA dH nH pos kr rows e Q`** (S's role data: `D4RX.jcRJX` with
`VA := VxAJG (cxSR ..) 36 ..`, `VH := VxHJG (cxSR ..) 36 nH ..`); `jcRJS_hρA`, `jcRJS_hVA`, `jcRJS_pad`, `jcRJS_coef`;
**`jcRJS_tie`** (from `hcs`, `rfl` at `SBInst.b4S_hcs` when `b4SS`'s `RD := jcRJS ..`); **`jcRJS_atG_src`** (the
endpoint's first-rung event at `LC` gives a FALSE source statement of the run's SALTED table, `ExtCode` discharged).
CONSEQUENCE FOR THE FINAL INSTANCE: S's bundle must instantiate `b4SS`/`b4SSw`'s `RD` parameter at `jcRJS (cfg.pubAt
sJ).tags ..` (not v1's `jcRJX`); then `htie` of every `hcFirst` twin is discharged.

**Layer B (J7b, gated in `claude/seal-j7b` sj7b-g11):** `SBBg.jAccWG_w2R` (the twin of `BatW2G.jAccWG_w2` at every
rule `lr` and W2 reader), `jAccWG_w2AS`, `batchGood_b4SSw` (at S's actual objects). J7b wrote the twin of
`jAccWG_w2`; this lane consumes it.

### What remains for `hcFirst` at S (layer E, the BAT member and the field)

The remaining v1 objects on S's path sit in the BAT member (`hbat`) and the field files:

1. `BatTwG.batTow_JG` → twin at `jfJLG (cxSR ..)` with S's `P` (`jPkR lrV2`), reading `BatRA.jAccWG_tvR` /
   `win_execFR` / `firstBlockReplayR_eq_some_iff` (v1: `jAccWG_tv`, `win_execFG`, `replay_vals`, `bind_blk`),
   `SBBg.jAccWG_w2R` at `Vw2AS` (v1: `jAccWG_w2` at `Vw2A`), the side event `BatRE.EvFirstAHS` (v1: `EvFirstAH`),
   `hPm : maskVerify = maskFieldR lr ..` (v1: `maskField`), and `HalJ.jPk_tower_alS` at `jPkR lrV2` (via
   `logupSumW16 c0`, never `rfl`).
2. Its dependencies: `FirstCtBat.hbat_jB` (`hu_run`, `hru_cov` are generic; `hbat_jB` reads `EvFirstAH`),
   `LaterChainA.batChain_JVA` (at `Vw2A`), `FirstVJ.firstVJ` / `firstVJ_q` / `batChain_JV` (verifier queries at
   `merkleEncV`; S: `CenAuSJ.oqS`), `ColAuthJ.hFU_auth` / `uxLog_run` (S: `BatRX.vxSR_folded_of_auth`), `BatTwA.hcx_forest`
   (reads `datLog` through `jfI`).
3. `BatFstG.hbat_jBFG`, `BatFldG` (`FstBatG`, `hcFirst_fldG`), `BatFldS`, `BatFldSG`, with `BatZB`'s `Z` (`BindHdZ`,
   ruling J7-24 (a)) and `BatZJ.zJ_ok`, instantiated at `b4SSw`, `jPkR lrV2`, `maskFieldR lrV2` tag 23, `SBHBr.fHS`,
   `cxSR`, `jcRJS`, `EvFirstAHS` at the chain reader.

Estimate for 1-3: 2,500-3,500 lines (unchanged in total; about 1,100 written this session).

### Window system

Replied to J7c's `IsStSDWin` question (log 08:41:57Z): shape confirmed; `WfS` reads unit widths below `cIn + 822`
(`gsJ_get0`), so J7c's `sqN ≤ cIn + 822` is exactly the unit-region condition. Window lemmas not started.

## Plan for the next session

1. Merge `claude/seal-j7b` (SBBg, SBDc) and any new gated main-line/lane work.
2. Layer E, BAT member: `FirstVJ` twin at the salted queries (`firstVJS`, `firstVJS_q`), `ColAuthJ` twin
   (`hFU_authS` from `BatRX.cxSR_of_auth`), `LaterChainA.batChain_JVA` twin at `Vw2AS`, `FirstCtBat.hbat_jB` twin at
   `jfJLG`/`EvFirstAHS`, `BatTwA.hcx_forest` twin, then `batTow_JGS` (the `BatTwG` twin, item 1 above).
3. `BatFstG`/`BatFldG`/`BatFldS`/`BatFldSG` twins with `Z`, instantiated at `b4SSw` with `RD := jcRJS ..`; satisfiable
   instance of every remaining premise; post "J7 HCFIRST AT S READY".
4. Window system (hroot, he, hround, hstab, hdis, hRw, hRbud, hcovL at `WfS`; tower kinds' `WinOK`; `IsStSDWin` for J7c).

## Session 28

Merged (no conflicts, no existing Lean file changed): `claude/seal-red` @ `a60bd9c9b` (OpnXS, FixNXS3, OpnDS, OpnIcS,
OpnCvS), `claude/seal-j7b` @ `bc3d2b75f` (SBHs, SBHs2, SBFm, SBHg), `claude/seal-j7c` @ `f412fe533` (SWNum, SWInCS,
SWInCL), `claude/seal-j8` @ `f96b0826e` (TraceStateRJ, InSitesRJ, the b1 (c)-(d) modules, InCoverHelpRJ).

| Commit | Files | Gate | Gate output SHA-256 |
|---|---|---|---|
| `4cfbe0955` | `JRunSoundClosure/BatSP`, `BatSV`, `BatSC`, `BatSH`, `BatSB`, `BatST` | sj7-g59 PASSED (AXIOMS OK 1,760 modules / 57,893 decls, NONVACUITY OK 1,027) | `3a1f095e3079e40bf5a72d9446e99bac8e5ee6713ec27e9bcfb266fd060c17ac` |
| `a302fd2b5` | root imports of the six files above | built in sj7-g59 | |
| `e4c12db12` | `JRunSoundClosure/BatSD`, `BatSF1`, `BatSF`, `BatSS` | sj7-g60 PASSED (AXIOMS OK 1,776 modules / 58,157 decls, NONVACUITY OK 1,043) | `31808bd688770143e64f9e74fab43e74fd30fd71fa18f0a1a3d758d42b3c9654` |
| `768a1c008` | root imports of the four files above | built in sj7-g60 | |

### Item 1 (done): the BAT member at S's actual objects (`batTow_JGS`)

The v1 chain under `BatTwG.batTow_JG` was twinned file by file; every v1 object on the path is replaced by S's:

* `BatSP`: `jPk_lsc`, `jPkR_lsc` (the balance claim of `jPkR lr` is `jPk`'s, both `logupSumW16 c0`, never a closing
  `rfl`), `towerClaims_lsc`, `CfJ_lsc`, `vfJ_lsc` (the first rung reads its block parameters only through the balance
  claim), `jPkR_tower_alS` (alignment at `jPkR lr`, from `jPkR_logCols`, `jPkR_defineV1`).
* `BatSV`: `oldColsR_fst/at`, `hgp_of_oldColsR`, `authR_len`; the salted verifier part `fvOpsS`, `sChk`,
  **`firstVJS`** (decode, then the salted checks under `encS .a nA` / `encS .h nH`), `firstVJS_bounded`
  (`E.q + n(dA+1) + n(dH+1)`), **`firstVJS_q`** (at every leaf rule).
* `BatSC`: **`jfIG`** (`jfI` at the generic extractor), `jfJLG_C`, **`jfJLG_lsc`**, `hTt_JG`, **`hFU_authS`** (outside
  `EvFirstAHS` at `cxSR`, from `BatRX.vxSR_folded_of_auth`), `gYP_w2AS`, `hrecv_goodAS` (at `Vw2AS`).
* `BatSH` (generated from `HalJ`): `jfJLG_hWA`, `batFin_JAG`, `batAlive_JAG`; `BatSB` (from `BatAlCt`):
  `batAlive_CtG`.
* `BatST`: `oldColsR_length`, `replay_valsR`, **`TowVR lr`** (`TowV` at `oldColsR lr`), **`batTow_JGS`**
  (`BatZT.batTow_JGZ` with `hP : Jp.P = jPkR lrV2 ..`, `hsrc`/`hnw` at `Jp.P`, `hPm` at `maskFieldR lrV2`, `hf` at
  `firstBlockR lrV2`, `hW2 : W2GoodAS`, lane bounds `32 + 8·lanes ≤ L`, `hTow` at `TowVR lrV2`, side event
  `EvFirstAHS .. (firstVJS ..)`; W2 through `SBBg.jAccWG_w2AS`).

### Item 2 (done, gate sj7-g60): the field files at S's objects

* `BatSD`: **`hcFirst_jBXZ`** (`BatRD.hcFirst_jBX` with `BindHdZ`, as `BatZD` did for v1).
* `BatSF1`: **`hbat_jBFS`** (`BatZF1.hbat_jBFGZ` at S's objects; bind data frozen by `BatRJ.hdat_forestG` at `cxSR`).
* `BatSF`: **`FstBatS`** (S's per-oracle data; `hLa`/`hLh` are parameters because `EvFirstAHS` needs their proofs),
  **`hcFirst_fldGS`** (renamed from `hcFirst_fldS`: that name exists in `BatFldS`) at `jfJLG (cxSR ..) .. (b4 k).jp.P`;
  the BAT member's `jfIG` is moved to the block's own first rung by `rw [hPeq, jfJLG_lsc ..]`.
* `BatSS`: **`hcFirst_fldSS`**, **`hcFirst_fldSGS`** (S's families, `LC := laterChainR lrV2`, the guarded form of
  `J7DataTQS.hcFirst`).

### Not yet done (honest status)

* "J7 HCFIRST AT S READY" is NOT posted: the remaining premises of `hcFirst_fldSGS` at `b4 := b4SSw ..` are not yet
  shown satisfiable. Open: the windows `hwT`/`hwB` and head shapes (window system), `hwin`/`chs`, `hcode` (the code
  tie; `jL.enc` does not read the extractor), `htie` (from `BatRS.jcRJS_tie` once `b4SSw`'s `RD := jcRJS ..`),
  `hn'`, `hgl`, `hbh` (`BatZJ.zJ_ok`), `hmsg`, and `FstBatS` per oracle (from the acceptance, `evFirstG` and
  `X0 := EvFirstAHS ..`), including `hTow` (`TowVR lrV2 → TowHd`, J8's tower listings).
* Window system (item 3 of the brief): not started this session.

## Plan for the next session

1. Satisfiable instance of every remaining premise of `hcFirst_fldSGS` at `b4SSw` (list above), then post
   "J7 HCFIRST AT S READY".
2. Window system: generic lemmas at `WfS` (hroot, he, hround, hstab, hdis, hRw, hRbud, hcovL), the tower kinds'
   `WinOK`, `IsStSDWin` for J7c, and J7b's D fields (log 08:43Z).

## Session 29

Merged (no conflicts, no existing Lean file changed): `claude/seal-j7c` @ `adb2a491e` (SWOutA-SWOutF), `claude/seal-j7b`
@ `4afe4f172` (SBHg, SBIs), `claude/seal-red` @ `ba906d3ee` (already contained). `claude/seal-j8`: nothing new.

| Commit | Files | Gate | Gate output SHA-256 |
|---|---|---|---|
| `640e5c8cc` | `JRunSoundClosure/BatSI.lean` | sj7-g61 PASSED (AXIOMS OK 1,787 modules / 58,297 decls, NONVACUITY OK 1,054) | `72c03468f55d1f3fb32bba8bf5a3e33c1f6e250cda6d66dd4d92daeb3ffd998f` |
| `17609b8e7` | root import of BatSI | built in sj7-g61 | |
| `4dd3aa08c` | `JRunSoundClosure/BatSW.lean` | sj7-g62 PASSED (AXIOMS OK 1,788 modules / 58,307 decls, NONVACUITY OK 1,055) | `5844b79777d7eb5cceaa9e57774c21562653162f3028b17bed94defca7a8bbf7` |
| `275cfeba4` | root import of BatSW | built in sj7-g62 | |
| `a0d581b99` | `JRunSoundClosure/BatSG.lean` | sj7-g63 PASSED (AXIOMS OK 1,789 modules / 58,315 decls, NONVACUITY OK 1,056) | `6dae57a3b15dd91434cf3ddca1bc00ef5b6ed0fa1ba67bfbcce43628caadff53` |
| `b51ffb95d` | root import of BatSG | built in sj7-g63 | |

### Item 1: `hcFirst_fldSGS`'s premises at S's objects (part)

DISCHARGED (no premise left, at `b4 := SBLs.b4SSw ..`, `P := BatSI.jSegS ..`):

* `hn'` — `BatSI.hn'_S` via `towerClaims_len_shield`: the code's `siteClaims` guards fix the A and H claim counts
  (`111`, `44`), so every `JAccWG` acceptance has exactly `156 = wT` tower claims.
* `hcode` — `BatSI.hcodeS` / `hcodeS_radius`: the first rung's encoder at `jSegS`'s A shape is `jcEncKJ`; `ExtCode`
  against `jcEncGJ` for `2e < 2^21 − (2^20 + 274)`, in particular at the installed radius `524150`. The premise is a
  property of the installed code only (the "no discharge lemma, v1 included" point is closed).
* `htie` — `BatSI.htieS` from `BatRS.jcRJS_tie` and `SBInst.b4S_hcs`, at `RD := jcRJS (cfg.pubAt sJ).tags Lq h64 21 21
  42 (fun j => j) (jSegS ..).G.k 76 e Q` (posted to the reduction lane and J7b as the instance hcFirst needs).
* `FstBatS`'s static conjuncts — `BatSG.jSegS_geo` (all geometry conjuncts, `2502 ≤ rA`, `2604 ≤ rH`),
  `BatSG.jSegS_cfg` (`C.kOpen`, `C.later`, `C.allowZero`, `wT = 156`), `BatSG.bat_len_shield` (`wT = |va| + |vh|` on
  every acceptance).

S's `JSegP`: `jSegS key kO n cnt m2 wB` with `G := blockFirstGeometry kO n` (what `blockVerifierR` installs),
`wT = 156`, `Gg := laterV2`, `zB = z = true`. Final instance: `key := cfg.key`, `kO := (cfg.pubAt sJ).blockKey`,
`n := (cfg.pubAt sJ).nttLog`, `m2 := idxCnt 275 275`; `cnt` and `wB` are fixed by the window system (`cnt` is the
block counter after the bind; `wB = 1 + 2·|cols|` needs the decoded rung's column count, a decoder fact).

STILL OPEN (window-dependent, item 2): `hwT`, `hwB`, `hshT`, `hshB`, `hwin`, `hgl` (`GdLen`), `hbh` (`BindHdZ`),
`hmsg` (`MsgIn`), and `FstBatS`'s run conjuncts (`o`, the bind heads at `Z`, the message chain, `P.key = some pk`,
the counter `cnt`, the decoder's rung, `wB`, `hd1`, the fits, the tower root, `hTow : TowVR → TowHd` with the tower
listings). Not "J7 HCFIRST AT S READY".

### Item 2 (started): the tower kinds' `WinOK` at S's first rung (`BatSW`)

`bindW_famS` (bind window's family at `jfJLG` via `BatRJ.hdat_forestG`), `winOK_bindJS`, `bindW_stabS`,
`errR_jfJLG_le`, `errB_jfJLG_le`, **`winOK_ctJS`**, **`winOK_bindVS`** (twins of `TwOkJ.winOK_ctJ` / `winOK_bindV` at
`jfJLG`; the round / cap lemmas `BindWin.bindW_round`, `bindW_e`, `CBTw.winOK_ct` are generic in the first rung and
apply unchanged). The later-rungs window `TwOkJ.winOK_ljV` is generic in `J` (no twin needed).

### Window design note for the bind window at S (next session)

The bind window is `WdTwJ.wK2 cB key off Wf (bindCs jI) [⟨a₁, R₁, errB⟩] ε sHdB (a₁ − 1) hdB` (so `hwB` is `wK2_is`).
Choose `hdB a := ` the forest items of `nHeads (fun _ => false) L key 0 (Zh (fk a) ++ ownStps pr (fk a) ++ (bindAb ++
[.sq 156]))` with `Zh := CBHdrJ.zhJ ..` (whole-step parse, ruling J7-24 (a)); then `BindHdZ` (`hbh`) holds by
construction with `Y := bindAb ++ [.sq 156]`, `r := []`, `zJ_ok` gives `StpOK`, and `HdShape` / heads bound come from
the item count (`a₁ − 1` entries before the draw). Needs: `NItB → ItF` membership (keys outside `KsT` except the run
key; fits at `Rm := false`), `hw : WfS (sqN vSJ + 0) = 156` (the rule at the bind's draw counter), `CBHdrJ.whole_ok`'s inputs (`GoodOJ`, the slot-shape equation `hsh`, the rule reading `hWr` from `pr.hdrSq`,
the header parse `Zh` with `hZh` / `hokZ`) at S's accepted outputs (J7b's `hdecS_bi` / `hsqS_bi` give the decode side).

## Plan for the next session

1. The bind window at S per the design note: `hdB`, `hbh`, `hwB`, `hshB`, heads bound; then `GdLen` (`hgl`) and
   `MsgIn` (`hmsg`).
2. The first-rung window at S (`hwT`, `hshT`, heads `rungHdG` at `jSegS`), `hwin`/`chs` with the run root listing
   and the tower listings (`hTow : TowVR → TowHd`, `hTwF`/`hTwL`).
3. `FstBatS`'s run conjuncts; then post "J7 HCFIRST AT S READY".
4. For J7c: `hwd` (`IsStSDWin`), `hwl` (`IsStLkWin`), `hopsA`, `hsqA` at their 08:32Z arguments; J7b's D fields.

## Session 30

Merged (no conflicts, no existing Lean file changed; only root import lines): `claude/seal-red` @ `c6e280fb7` (KcS,
KcSB, SWOutX and the lane merges), `claude/seal-j7c` @ `28b273af4` (SWTruS, SWOutRd, SWOutCv, SWOutX, SWOutSat),
`claude/seal-j8` @ `829a95635` (InSwapRJ, InSlotCoverRJ, InOpenRJ, InCoverG1RJ), `claude/seal-j7b` @ `9291fb9f7`
(SBPo/SBPo2/SBPo3, SBFr, SBFz, SBFrR, SBFl).

| Commit | Files | Gate | Gate output SHA-256 |
|---|---|---|---|
| `3f4baec6b` | `JRunSoundClosure/BatSZ.lean` | sj7-g64 PASSED (AXIOMS OK 1,810 modules / 58,603 decls, NONVACUITY OK 1,077) | `348ce24ac7841acf3d8c9d40e9bec4b0d80c3cf97dbde669cc6f7921b266f1e6` |
| `6bc764fed` | root import of BatSZ | built in sj7-g64 | |

### Item 1 (part): the bind window at S (`BatSZ`)

Per the session-29 design, with one change: the heads are not built from `CBHdrJ.zhJ` directly but from the
whole-step parse `CBHdr.parseR` of the operations the run prover RECORDS for the block (`opB : α → List Op`), so no
choice of the bind's values `o` is needed inside the heads (the bind's absorbs `va`, `vh` depend on the oracle; the
recorded operations already carry them).

* `hdBHS opB a := liftF (stpHeads 0 (parseR (Wf · + off key) (opB a)))`; `GdBS sHdB e n a` (first `sHdB` heads give
  `e` entries, all heads at most `n`); **`hdBS`** `:= if GdBS then hdBHS else []`.
* **`hdBS_shape`** = `hshB` (at `e := a₁ - 1`), **`hdBS_hhb`** = `winOK_bindVS`'s `hhb` (at `n := hi k - 1`).
* **`hwK2_wdJT`** = `hwB` (kind `.bind`) and `hwT` (kind `.first`): block `k`'s window of `wdJT gS g` is
  `IsLWinK2` when `g k j = wK2 c ..`. NOTE FOR THE BUNDLE: `HdisJ.wdB` changes `inW` (the cut), so `IsLWinK2` does not
  hold at `wdB` itself; `hcFirst` is applied at `wdJT gS g` and transported to `wdB` by `CBSeg.evWin_bndW` (the event,
  `bndOf` and the heads/roots do not read ranges).
* **`hdBS_split`**, **`bindHdZ_ofS`** (`hbh` = `BatZB.BindHdZ`), **`fstZ_ofS`** (`FstBatS`'s bind-heads conjunct),
  `zJT_ok`, **`bindHdZ_zJS`**, **`fstZ_zJS`** (the same at `Z := parseR hdr ++ ownStps`, `BatZJ.zJ_ok`).

What remains for `hbh` / the conjunct at S's run (all facts of the run, none carries a conclusion): the guard
`GdBS` at the run's output; the split of the recorded operations `opB a = ops(vSJ pr jo) ++ ops(bindAb o ++ [.sq wT])
++ ops T` with `T` absorbs only; `GoodOJ`, the slots' squeeze count `hsh`, the own-range rule `hWr` (J7b's covers take
the same `hWr`), the header parse's fit `hokZ` (from `CBHdrJ.zhJ_parse`/`zhJ_ok` once S's header is `hdrJ P0 bs k d`
with `BsJ bs`), the rule at the bind's draw counter `hw` (`WfS` reads `156` there), the fits and `|vSJ ops| ≤ a₁`.

S's `opB` (to be proved, not yet checked in Lean): the pass's per-block list `o.1.2.1.getD k []` reads as the run's
operations through block `k` (`RunPassJ.out_lists` gives it as the loop's list after `k + 1` blocks; `NBo` bounds its
length by `|jo.1.1| + |jcPreOps| + nB k`; `GateR` reads it), i.e. block `k`'s header, `jcPreOps` (root, slots, `M`), then
`jTowerOps aRoot hRoot va vh term` (`BlkRep.jcBlkOps_split`) = the bind's four absorbs, `|va| + |vh| = 156` squeezes,
two closing absorbs. So `opB a := (out a).1.2.1.getD k []` gives the split with `T :=` the two closing absorbs, once
the recording relation (header ++ `jcPreOps` at `jo := o.1.1.1.getD k o0`, `mS = 23`, S's `srcA/srcH`) is shown on
S's pass.

### Coordinator's note (J7b-hdr1) acknowledged

The `.rel` window at S is built at J7b's filtered schedule `SBFrR.DSF` (slots with draws; slot 20 has none), not at
the union `WinCapJ.w16r2RelH`; `hcRel_SS` (SBFl) reads the window as `IsBUWinRB … (4 + 1) (sqAt U ((DSF …) i).ks.map
(defSqR …))`. The cap counts layers (`5·scEps 80`), unchanged. Not built yet: needs S's twin of `WdJ.gBJ` (v1's pins
`hP : (b4 k).jp.P = jPk …` must be replaced by `jPkR lrV2`).

## Plan for the next session

1. S's `opB` and the split on S's recording pass (above); the guard `GdBS` from `CBHdrJ.okr_cnt` / `okr_end` counts;
   `hokZ` from `zhJ_parse` at S's header; `hw` from `WfS` at the bind's draw counter. Then `hbh` and the conjunct with
   no premise left.
2. S's block windows `gBJS` (twin of `WdJ.gBJ` at `jPkR lrV2`, `.rel` at `SBFrR.DSF`, `.bind` at `wK2 … hdBS`,
   `.first` at `wK2 … rungHdG`), so `hwT`/`hwB` (via `hwK2_wdJT`), `hshT` (`HpfxTJ.rungHdG_shape`), `hshB`
   (`hdBS_shape`) are instances; `hwin`, `GdLen`, `MsgIn`.
3. `FstBatS`'s remaining run conjuncts (`hTow` with the tower listings, `wB`, `cnt`, `P.key = some pk`); then post
   "J7 HCFIRST AT S READY".
4. For J7c: `hwd`, `hwl`, `hopsA`, `hsqA`; for J7b: the remaining D fields.

## Session 31

Merged (only root-import lines conflicted; both sides kept, no existing Lean file changed): `claude/seal-j7c` @
`98d37c7d6` (SWOutXS, SWNumO), `claude/seal-j7b` @ `8095bf098`, `claude/seal-j8` @ `aecc77042` (InCollRJ, InTreeRJ,
InEncodeRJ, InCoverGCRJ, BlkSwapRJ). `claude/seal-red`: nothing new.

| Commit | Files | Gate | Gate output SHA-256 |
|---|---|---|---|
| `17da97a43` | `JRunSoundClosure/BatWS.lean` | sj7-g65 PASSED (AXIOMS OK 1,818 modules / 58,768 decls, NONVACUITY OK 1,085) | `b1740bc6dc8ffc6930b90b79fe4f43df7e1a5e4888f1248a412c7e925fa0bca6` |
| `d3e3f4912` | root import of BatWS | built in sj7-g65 | |
| `c5b2982cd` | `JRunSoundClosure/BatWR.lean` | sj7-g66 PASSED (AXIOMS OK 1,819 modules / 58,778 decls, NONVACUITY OK 1,086) | `aad3e29a80b7f769741f2052b49d97ff761c8f3cdca15e5f41b5749209fc7e7f` |
| `13cd699ed` | root import of BatWR | built in sj7-g66 | |
| `f061c9efa` | `JRunSoundClosure/BatSO.lean` | sj7-g67 PASSED (AXIOMS OK 1,820 modules / 58,789 decls, NONVACUITY OK 1,087) | `2a8f72c4a0270049d466edeb208cf793131697be73f5e68c91e04a0e1be3abb9` |
| `77e6e87df` | root import of BatSO | built in sj7-g67 | |

### Item 1 DONE: the WfS generic window lemmas (`BatWS`, posted 09:56Z)

At S's forest `fS := WdJ.fJ (fun _ => false) h64 key kO domain hs hL hkey` (roots `JRootT`, starts `stT`, keys
`KsT key kO`) and steps `stpS := stepsF (fun _ => false) (KsT key kO) L (offS kO cIn gO) (WfS cIn gO kr m2 wB lat) hW
hW64`, for the family `HdisJ.wdB gS g hi` at ANY stage components `gS` and block components `g`: `wdS_ok` (every
window `WinOK` from `hSok`, `hBok`, the bind cut `hnb`), `hroot_WS`, `he_WS`, `hround_WS`, `hstab_WS`, `hdis_WS`,
`hRw_WS` (at `bRJ NdI NdO` from per-component `EPot`), `hRbud_WS` (`NdI, NdO ≤ 1048000`), `hcovL_WS` (`RungTr` on the
rung kinds). J7c's stage windows plug in as `hSok`; the block windows as `hBok`.

### Item 2 (part): `hbh`'s WfS inputs (`BatWR`) and the recorded split (`BatSO`)

* `BatWR`: `WfS_run` (run key reads `wRunJ cIn tl` at offset `0`), **`hokZ_WS`** (header `hdrJ P0 bs k d` with
  `sqN P0 = cIn`, `|bs| = k < 26`, `BsJ bs` parses into whole steps), `hcM_WS`, **`hWr_WS`** (own range rule; premises
  `pr.S = 23`, `pr.hdrSq = cIn + 1091·k`, slot squeezes `819`), `hw_cM`, **`hw_WS`** (`156` at the bind's draw counter).
* `BatSO`: `vSJ_rec`, `towerOps_split`, `abOnly_ab1/2`, **`rec_split`** (`bindHdZ_zJS`'s
  `hops` with `ab := opsStps (towAb1 …)`, `T := opsStps (towAb2 term)`, `wT := |va| + |vh|`), `bindAb_ab1`,
  **`rec_splitB`** (`fstZ_zJS`'s `hops` at a header `o`).
* Checked by reading: S's pass `VSingT.vOCJsTG` is `vSingOCT … (blkOCJT au J …)` and `blkOCJT := jcBlkOCT J (fun _ => 23)
  V.blockDigest nB (jcSrcOCs J nB d0) (jcTermOCHT …)`, so `RunPassJ.pass_blk` (generic in `J`, `srcOC`, `termOCT`)
  applies at S unchanged and gives the recorded list in `rec_split`'s form on a decoded block.

Still open for `hbh` at S (facts of S's pass, none a conclusion): the header form `jo.1.1 = hdrJ P0 bs k d` with
`BsJ bs` (needs S's twin of `CBHdrJ.jcInstS_bSh` at `jPkR lrV2`'s block computation, plus the loop induction gluing the
earlier blocks; v1 gated this on the pass's output, `GateR`), `pr.hdrSq = cIn + 1091·k` (`hdrJ_sq`), the slot count
`819` at `jPkR lrV2` (`SBPar.jPkR_slots` gives `shieldSlots`, so v1's `jPk_shape` route applies), `GoodOJ`, `hsh`, the guard `GdBS` from `okr_cnt`/`okr_end`, `pass_blk`'s cut premises `hNB`,
`hpk`, the fits and `|vSJ| ≤ a₁`.

## Plan for the next session

1. S's twin of `jcInstS_bSh` (block shape `BShJ` at `jPkR lrV2`'s block computation `blkOCJT`), the loop induction to
   `hdrJ P0 bs k d` on guarded outputs, then `hbh` at S's pass by `bindHdZ_zJS` + `BatWR` + `BatSO` + `pass_blk`.
2. S's block windows `gBJS` (twin of `WdJ.gBJ` at `jPkR lrV2`; `.rel` at `SBFrR.DSF`; `.bind` at `wK2 … hdBS`;
   `.first` at `wK2 … rungHdG`) as `BatWS`'s `g`; `hwin`, `GdLen`, `MsgIn`.
3. `FstBatS`'s run conjuncts (`hTow` with the tower listings, `wB`, `cnt`, `P.key = some pk`); then post
   "J7 HCFIRST AT S READY"; then J7b's remaining block D fields.

## Session 32

Merged (only root-import lines conflicted; both sides kept, no existing Lean file changed): `claude/seal-j7c` @
`804b62d11` (SWOutLS, SWXw, and J8's BlkSitesRJ through it), `claude/seal-j8` @ `ea04f9824` (BlkDetSJ).
`claude/seal-red`, `claude/seal-j7b`, the main line: nothing new.

| Commit | Files | Gate | Gate output SHA-256 |
|---|---|---|---|
| `33fbbc550` | `JRunSoundClosure/BatHd.lean` | sj7-g68 PASSED (AXIOMS OK 1,825 modules / 58,870 decls, NONVACUITY OK 1,092) | `b2fc8c21f9a27a191f25c29d4c50c63fabcbd7a79c636f31fa795d0155bda706` |
| `91f7d5304` | root import of BatHd | built in sj7-g68 | |
| `383cfff24` | `JRunSoundClosure/BatOp.lean` | sj7-g69 PASSED (AXIOMS OK 1,826 modules / 58,888 decls, NONVACUITY OK 1,093) | `1b536fb5edf95f5fa0eccedeab175bed23bf1813ad29d4c86212d7c93c5b2711` |
| `7aef30c4a` | root import of BatOp | built in sj7-g69 | |
| `200fbcbcc` | `JRunSoundClosure/BatHb.lean` | sj7-g70 PASSED (AXIOMS OK 1,827 modules / 58,892 decls, NONVACUITY OK 1,094) | `29491f9e251ceb1a14075ea2126b438d4b7b28356d2007eef5bc674e7900cfd6` |
| `3c4e48161` | root import of BatHb | built in sj7-g70 | |

### Item 1 (part): the header form at S (`BatHd`, gated)

* `vOCJsTG_eq` (`rfl`): S's pass `vOCJsTG` IS `vSingOCT … (jcBlkOCT J (fun _ => 23) V.blockDigest nB (jcSrcOCs J nB d0)
  (jcTermOCHT au tags cfg F nB))`. Session 31's reading is now proved; `RunPassJ.pass_blk` applies to S's pass.
* `blkS_bSh`: S's twin of `CBHdrJ.jcInstS_bSh` (parameters `jpS` = `jPkR lrV2`, cap `nBS`, decoder `decFrameOCA lrV2OC`
  at any statement): every decoded frame's block computation returns the operations of a block of J's shape (`BShJ`).
* Generic `HdF` / `spLoopF_hdF` / `vSingOCF_hdF` / `vOCJsTG_hdF` (the loop's operations are the start followed by whole
  blocks of J's shape) and `hdF_exact` (the squeeze count `s0 + 1091·k` forces exactly `k` earlier blocks).
* **`vOCS_hdr`**: block `k`'s recorded header at S, when it has length `hdrLenS k` (the first conjunct of block `k`'s
  acceptance `JBlockAccG`), IS `hdrJ P0 bs k (blockDigest k)` with `sqN P0 = inSq`, `|bs| = k`, `BsJ bs`. The length
  forces every earlier block to have decoded (`SBHs2.vOCS_hsq`), so no gate on earlier blocks is needed.

### `hops` at S with no cut premise (`BatOp`, gated)

`pass_blk`'s left disjunct (record `[]`) does not say the `JOut` is `o0`, and its cut premises `hNB`/`hpk` would need
frame facts of every earlier block. `BatOp` instead pairs the `JOut`s with the per-block lists through the loop
(`RecP`, generic in a block predicate `Qb`): **`vOCS_ops`** (block `k`'s `JOut` is `((opsK ++ jStageOps k d, fr.2),
fr.1)` and its per-block list `opsK ++ (stage ++ (jcPreOps … ++ jTowerOps … va vh term))` with `|va| + |vh| = 156`)
and **`vOCS_hops`** (`bindHdZ_zJS`'s `hops` at `wT = 156`, at any profile with `S = 23` and `jpS`'s `P`, `srcA`,
`srcH`).

### `hbh` at S's run (`BatHb`, gated sj7-g70)

**`bindHdZ_S`**: `BindHdZ` at block `k`'s bind window at `WfS inSq …` / `offS kO inSq gO`, from `bindHdZ_zJS` with
`hokZ` (`vOCS_hdr` + `BatWR.hokZ_WS`), `hWr` (`hWr_WS`), `hsh` (`RunHdJ.goodOJ_hsh`), `hw` (`hw_WS`), the split
(`vOCS_hops`), `h64_S` proved. Remaining premises: value equations of the instance (`hA`: the block prover reads
`fOutT o0 k` of `vOCS`; `hop`: the bind window's `opB` reads the per-block list; `hhd`: its heads are `hdBS`; the
profile numbers `S = 23`, `hdrLen = hdrLenS k`, `hdrSq = inSq + k·1091` and `jpS`'s parameters, all `rfl` at `prMS` /
`jpS`), free choices (`hd0`, `h0`, `hL20`, `k < 26`, `key ≠ some kO`), and three facts of the run: the guard `GdBS`,
`GoodOJ` (from `SBRc.goodOJ_accG` at block `k`'s acceptance, which `evFirstG` carries), the fits of the per-block
items (`RungGJ.GateR`'s last conjunct) and `|vSJ| ≤ a₁` (`a₁ := i0J pr o`).

NOT YET SHOWN (honest status): the guard `GdBS` and the fits on an accepting run at S (so `bindHdZ_S`'s premises are
typed, not yet shown satisfiable); `hcs` (`SBDc.decS_cs`) and `hsq` for `goodOJ_accG` are gated elsewhere but the
composition is not built.

## Plan for the next session

1. The guard `GdBS` at S's run: choose `sHdB := |parseR hdr| + |ownX| + 5 + 3`, `e := a₁ - 1`, `n := hi k - 1`; prove the
   first `sHdB` heads carry `|vSJ| + 3` items (`BindEvJ.bindHd_take` at `pre := parseR hdr ++ ownStps ++ opsStps (3 bind
   absorbs)`, `zhJ_len`) and all heads at most `|opB|` items (`hi k ≥ |opB| + 1`, from `hdrLenS k + 1551`).
2. The fits of the per-block items at S (`SBPar.jBlkOpsG_fit`, `L ≥ 2^20`), `GoodOJ` from `evFirstG` (`goodOJ_accG`
   with `SBDc.decS_cs`, `SBHs2.vOCS_hsq`); then `hbh` with no run premise.
3. `FstBatS`'s bind-heads conjunct (`fstZ_zJS`, `BatSO.rec_splitB` with the header `o` from the replay), then `gBJS`
   (`.rel` at `SBFrR.DSF`), `hwin`, `GdLen`, `MsgIn`, the run conjuncts, "J7 HCFIRST AT S READY", J7b's D fields.

## Session 33

Merged (no conflicts; only new files and root-import lines): `claude/seal-red` @ `4dc7dea5e` (OpnICg, OpnInBS),
`claude/seal-j7c` @ `825a72890` (SWOutFF, SWOutCvF, SWOutXSF, SWOutSdS, WinSOut), `claude/seal-j7b` @ `f1eb92f19`
(SBIa..SBIf), `claude/seal-j8` @ `5564f1dcd` (BlkLoopRJ, BlkDecompRJ, BlkOkRJ). Main line: nothing new.

| Commit | Files | Gate | Gate output SHA-256 |
|---|---|---|---|
| `587e1fcf6` | `JRunSoundClosure/BatGd.lean` | sj7-g71 PASSED (AXIOMS OK 1,844 modules / 59,130 decls, NONVACUITY OK 1,111) | `2cf4f533ae9dc4c56f3bdd8998aaaa5208645a5472bf311fbcbee4afac20c5dc` |
| `fb5c2ae9d` | root import of BatGd | built in sj7-g71 | |
| `19a49383d` | `JRunSoundClosure/BatFz.lean` | sj7-g72 PASSED (AXIOMS OK 1,845 modules / 59,138 decls, NONVACUITY OK 1,112) | `e376f9b65cd9ad1a2dbbc8fcae16deaaad5ffa3f66df30a9746aa3e66b85dea4` |
| `1a5214e77` | root import of BatFz | built in sj7-g72 | |
| `34d631b16` | `JRunSoundClosure/BatWn.lean` | sj7-g73 PASSED (AXIOMS OK 1,846 modules / 59,149 decls, NONVACUITY OK 1,113) | `29ae4e8901fe2e0401cb9553be16987ff6cee2380f573182b7d5abebbd2055bd` |
| `05e7e9972` | root import of BatWn | built in sj7-g73 | |
| `c7d5fbe48` | `JRunSoundClosure/BatWd.lean` | sj7-g74 PASSED (AXIOMS OK 1,847 modules / 59,158 decls, NONVACUITY OK 1,114) | `7301d48e8b4492e1ea68c160b1be9b14f5fa4d0ab191926f73a793c4e986e155` |
| `0a199964d` | root import of BatWd | built in sj7-g74 | |

### Item 1 DONE: `hbh` at S's run from acceptance (`BatGd`, gated sj7-g71)

**`bindHdZ_SA`**: `BindHdZ` at block `k`'s bind window (`WfS inSq …`, `offS kO inSq gO`, profile `SBHs2.prMS cfg sJ k
hkb bi.jp hP`) from block `k`'s acceptance `JAccWG LC cfg.key cfg.domain bi.jp k (hdrLenS k) G (bi.A.run G) bga rs acc`
(any later chain). All four run facts of `BatHb.bindHdZ_S` are proved, none typed:
* `GoodOJ` and the core shape: **`goodS_acc`** (`SBRc.goodOJ_accG` with `SBDc.hdecS`, `SBHs2.vOCS_hsq`, `prS_hPm`,
  `jpS_hgt`, the `hgeomL` of `SBIs.hgeomLS` restated for `BlkInst4`);
* the guard: **`gdBS_S`** at `sHdB + 265·k = aM + 8` (the header parse `zhJ` has `hdrLen − 265·k` steps, the own part
  `16 + shapeLen`, `M` five steps, three bind absorbs: `BindEvJ.bindHd_take` at `pre := Zh ++ ownStps ++
  opsStps (towAb1.take 3)`), `e = aM + 2S + 72` (`= i0J − 1`), `n ≥ aM + 2S + 231` (all `|vSJ| + 162` per-block items,
  `bindHd_take` at the whole parse with an empty tail);
* the fits: **`fitB_S`** (`vSJ`'s operations by `GoodOJ`, the tower's by `jTowerOps_fit` at `|va| + |vh| = 156`; no
  item is rekey-shaped under the refusing rule, `noRk`);
* `|vSJ| ≤ a₁`: `vSJlen_S` (`|vSJ| = aM + 2S + 69` on a core of the block's shape).
**`consts_S`**: the four window constants are met at once (with `e + 1 = a₁ = aM + 2S + 73`, the value of `i0J`).
Remaining premises: the instance's value equations (`hA`, `hop`, `hhd`, `hP`, `hsA`, `hsH`), free choices (`2^20 ≤ Lq
< 2^64`, `hd0`, `h0`, `key ≠ some kO`), the domain facts `hs`/`hL` (met at the run domain, `FarDepSJ.hsDomS`).

### Item 2 DONE (the conjunct): `FstBatS`'s bind-heads conjunct (`BatFz`, gated sj7-g72)

**`fstZ_SA`**: from the same acceptance, there are recorded values `va`, `vh` (`|va| + |vh| = 156`) such that for
EVERY run header `o` of the replay (`o.jo` the recorded output, its roots, `o.va = va`, `o.vh = vh`) the conjunct holds
at `P.wT := 156` (`BatSZ.fstZ_zJS`, `BatSO.bindAb_ab1`, `recR_S`). **`jhdR`**: such a header exists (every other field
free). NOT YET SHOWN: `FstBatS`'s other conjuncts about `o` (`i0J pr o = a₁` holds by `vSJlen_S`; the acceptance's
claims values `acc.claims.a.map value = o.va`, `… ++ [0] = o.vh`, i.e. the replay's recorded tower values equal the
accepting verifier's claims: a fact of S's pass to prove next, not a premise).

### Item 3 (part): the block windows at S (`BatWn`, gated sj7-g73; `BatWd`, sj7-g74)

* **`gRunS`** (twin of `WdBlkJ.gRunJ`): `M`, `Lk`, `Sc`, `IO` as v1's (their data read only the profile, the header
  parse, the item ranges and the run prover: no leaf rule, no extractor), `Rel := wDef … 5 DS 80` at ANY five-layer
  schedule `DS`, tower kinds from `gT`. **`gRunS_ok`**: every window `WinOK` at v1's caps (`εRunJ`, unchanged:
  `5·scEps 80` for `Rel`). **`hwRel_wdJT`**: block `k`'s `Rel` window of `wdJT gS g` is `IsBUWinRB … 5 …` at `DS`:
  this is `SBFl.hcRel_SS`'s `hw` at `DS := SBFrR.DSF` (`defSx` is `ks.map defSqR` by definition).
* **`BatWd`**: `relF` (the filtered union), **`DSF_hdeg`**, **`DSF_dg`**: `gRunS_ok`'s `hdegS`/`hdgS` at S's `DSF`,
  from `algSp_dg` and `helperU1_dg`; no premise left.
* NOT YET DONE: `gBJS` as the per-block family at S's objects (`pr := prMS`, `kB := cfg.key`, `Zh`, `sH`, `eI`, the
  `.bind` window `wK2 … hdBS` and `.first` window `wK2 … rungHdG` as `gT`), then `hwin`, `GdLen`, `MsgIn`.

## Plan for the next session

1. The replay's tower values equal the acceptance's claims at S (`acc.claims.a.map value = va`, `vh = acc.claims.h.map
   value ++ [0]` on an accepted block), then `FstBatS`'s header conjuncts at `o := jhdR …`.
2. `gBJS k := gRunS … (DSF …) (gT k)` at S's per-block objects with `gT k .bind := wK2 … hdBS` (constants from
   `BatGd.consts_S`) and `gT k .first := wK2 … rungHdG`; `hBok` for `BatWS.wdS_ok`; then `hwin`, `GdLen`, `MsgIn`.
3. `FstBatS`'s run conjuncts (`hTow`, `wB`, `cnt`, `P.key = some pk`), "J7 HCFIRST AT S READY", J7b's D fields.

## Session 34

Merged (only root-import lines conflicted; both sides kept, no existing Lean file changed): `claude/seal-red` @
`6957ae35d` (OpnOS, SideFitS3, OpnOLg), `claude/seal-j7b` @ `3791367af` (SBVa), `claude/seal-j8` @ `7c7f32b2c`
(BlkFactsSJ). `claude/seal-j7c`, the main line: nothing new.

Disk: the first two single-file checks (sj7-c34a, sj7-c34b) were REFUSED by the guard (VM volume 39.9 GiB < 40 GiB
floor, about 12:17Z-12:52Z); space returned about 13:04Z and work resumed.

Ruling on J7b's FINDING J7b-cen1, option (a), acknowledged: the block LATER windows use their own window domain,
`dW := ascii firstOpeningProfile`, `kB := some kO` (the tower root, `Tr.newTagged (ascii firstOpeningProfile) kO`), with
`hLW : (startMsg dW).length ≤ L` used only for `IsLWinK2`; `gBJS` puts `gT k .later` there (v1's `gBJ` already roots
`.later` at `JRootT.tower`). The joint census window is J7b's (`dW := ascii jointOpening`, `kB := some kJ`).

| Commit | Files | Gate | Gate output SHA-256 |
|---|---|---|---|
| `53a872820` | `JRunSoundClosure/RDTr.lean`, `RDSv.lean`, `RDFz.lean` | sj7-g75 PASSED (AXIOMS OK 1,855 modules / 59,316 decls, NONVACUITY OK 1,122) | `da83d1191235ee1a3a50c4cf408ee5f1c62bf2655bfda36e17faa0efda4df6a5` |
| `a0c7eb2c3` | root imports of RDTr, RDSv, RDFz | built in sj7-g75 | |

### Item 1 DONE: the replay's tower values are the acceptance's claim values (`RDTr`, `RDSv`, `RDFz`)

* `RDTr` (generic): **`RecT T0 Qt`**, the recording pass's paired record WITH the transcript each decoded block ran at
  (`runOps T0 opsK`); **`spLoopF_recT`**, **`vSingOCF_recT`**, **`vOCJsTG_recT`**: the pass's transcript stays
  `runOps (Tr.newKeyed domain key)` of its operations when no cap drops an operation (block computations leave `runOps t
  zo`; the IN-C cap `hin`).
* `RDSv`: **`jcBlkOC_runT`** (a block computation with at most `2 + nB j` operations drops none), **`jcSrcOC_acc`** (on
  `JAccWG` at `((hdr, fr.2), fr.1)`, the source part at `fr` and `runOps … hdr` returns `acc.claims.a.map value`,
  `acc.claims.h.map value ++ [0]`: the J and W16R2 slot loops agree by `jBlockVerifyG_ok`, the claims by
  `towerStepG`'s split/balance/`srcEval`), `QtS`, **`blkS_opsT`** (S's decoded blocks: `1553` operations, so no cap
  drops one; `156` values), **`vOCS_recT`**, **`vOCS_accOps`**: on block `k`'s acceptance at its recorded output
  (header length `hdrLenS k`) the per-block operations carry the acceptance's values.
* `RDFz`: **`recA_S`**, **`fstZ_SAc`** (`BatFz.fstZ_SA` with `o.va = acc.claims.a.map value`, `o.vh =
  acc.claims.h.map value ++ [0]`), **`fstHdr_SA`**: at every run header `o` with the recorded output, its roots and the
  acceptance's values: `i0J (prMS …) o = aM + 2·23 + 73`, the claims conjuncts `acc.claims.a.map value = o.va`,
  `acc.claims.h.map value ++ [0] = o.vh`, `156 = |o.va| + |o.vh|` (`P.wT`), the roots, the bind-heads conjunct. Such an
  `o` exists at any `prevA`, source and rung (`BatFz.jhdR`).
* New named premise: `hsE : bi.jp.srcEval = (jpS cfg sJ k).srcEval` (value equation of the instance, `rfl` at
  `b4SS`, like `hP`/`hsA`/`hsH`). `RDFz` fixes the block instance's source type to `BlockSrc` (S's).

## Plan for the next session

1. `FstBatS`'s run conjuncts at `o := ⟨bi.A.run G, roots, acc values, …, src, rung⟩`: `aT = 10`, `a₃ := 9 + n2J P o +
   P.wB`, `mapShieldClaims … = some o.src` (choose `o.src` from the acceptance), the rung from `decodeTower` (choose
   `o.rung` as the decoded first-rung proof), `wB = 1 + 2·|o.rung.cols|`, `cnt`, `P.key = some pk`, `hTow` with the
   tower listings.
2. `gBJS k := BatWn.gRunS … (SBFrR.DSF …) (gT k)` at `prMS cfg sJ k k.2 (jpS cfg sJ k) rfl`, `kB := cfg.key`,
   `jpos := 9` (J7b's `blockSchedXR4 … 9`); IO at `SBIf.ioSchS` (check `gRunS`'s `ioDS` against it; generalize `.io`
   like `.rel` if they differ); `gT k .bind := wK2 … hdBS`, `.first := wK2 … rungHdG`, `.later` at `dW := ascii
   firstOpeningProfile`, `kB := some kO` (ruling J7b-cen1 (a)); then `hwin`, `GdLen`, `MsgIn`.
3. "J7 HCFIRST AT S READY"; then the six window fields for J7b's `vdSS3wS` and its block D fields.

## Session 35

Merged (no conflicts): `claude/seal-j7c` @ `30f46a030` (SWDecO, WinSOk, WinSIn, SWRbrA/B/I, WinSRb, and J8's
BlkEncodeRJ, BlkCoverRJ through it), `claude/seal-j7b` @ `108c8aee0` (SBC0, SBLwW, SBCw, SBCo, SBCa). `claude/seal-j8`,
`claude/seal-red`, the main line: nothing beyond those.

Rulings acknowledged on the log: J7b-cen2 (no later-facts provider of mine; none of RDTr/RDSv/RDFz/RDJp/BatSO states
`hF`, a replay tuple, `evLaterG` or `lj_dec`; any block later facts I supply take the run-pinned shape); J7c-7 (after
J7c gates `vOCSE` and its prefix lemma, I do `hR_hd` / `hrep` / `hpfx` at `vOCSE`'s rops); J7c's IN-C reader CONFIRMED
(`opsI o fI := ChsJ.gSq cIn ((out.1.2.2).take M)`, `M := 10 + (jIncPart (pDS cfg)).len`, consistent with
`SBHs2.hdrLenS_eq`).

| Commit | Files | Gate | Gate output SHA-256 |
|---|---|---|---|
| `dd6398f66` | `JRunSoundClosure/RDJp.lean` | sj7-g76 PASSED (AXIOMS OK 1,870 modules / 59,573 decls, NONVACUITY OK 1,137) | `41867571cf24167842a8d27fbd37986eadba132c591861722c5ca8b127dc5bff` |
| `bff079a9e` | root import of RDJp | built in sj7-g77 | |
| `c3452fbda` | `JRunSoundClosure/RDRn.lean` | sj7-g77 PASSED (AXIOMS OK 1,871 modules / 59,594 decls, NONVACUITY OK 1,138; also built RDJp's root import) | `6da914012922d4976cc84648ba049dc673a7733ae72285983c4d2b9ab26dc3a9` |
| `0762ca9ef` | root import of RDRn | builds in the next gate | |

### Item 1 DONE: `hsE` by `rfl` (`RDJp`, gated sj7-g76)

`hsE_SS` (at `b4SS`), `hsE_SSw` (at `b4SSw`), `hsE_SSwF` (at the acceptance's parameters `{ (b4SSw .. k).jp with first
:= fR }`), with `hP_SSwF`, `hsA_SSwF`, `hsH_SSwF`: all `rfl`, checked in Lean (5 s).

The acceptance `evFirstG` gives is at `jcJpH (b4 k).jp fH G` (first rung replaced), while `FstBatS` / `BindHdZ` read
`pr : JMProf (b4 k).jp`. Bridge: **`bi4F`** (instance with first rung replaced; `bi4F_*` all `rfl`), **`vSJ_congr`**,
**`aM_congr`**, **`i0J_congr`** (read `J` only via `P`, `srcA`, `srcH`; `pr` only via `S`, `hdrLen`), **`bindHdZ_tr`**
(moves `BatGd.bindHdZ_SA`'s conclusion to `(b4SSw k)` and its own `pr`), **`fstHdr_SS`** (`RDFz.fstHdr_SA` at
`b4SSw .. k`, `hA`/`hP`/`hsA`/`hsH`/`hsE` discharged, conclusions at `prMS cfg sJ k hkb (b4SSw .. k).jp rfl`).

### Item 2 (part): run conjuncts (`RDRn`, gated sj7-g77)

* **`blkTr_ctrG`** (counter `cM + (2S + 67) + wT`), **`blkTr_ctrS`**: at S's profile and `wT = 156` the counter is
  **`cntBS cfg k = inSq + 1091·(k + 1)`**: `FstBatS`'s counter conjunct at `P.cnt := cntBS cfg k`;
* **`keyS`**: `cfg.key = some pk` (`cfg.hkeys.key`);
* **`rungD`**, **`rungD_dec`**: choose `o.rung := rungD C.later (expand o.aRoot o.hRoot) o.jo.1.2 d`; the decode
  conjunct then holds;
* **`idx_len`**, **`rung_shapeR`**: on the accepting `towerVerifyG` (all inputs of `BatRA.win_execFR`) the rung has
  `P.G.k` rounds and EXACTLY `P.G.a.checks` columns (power-of-two bound `2^codeLog`); **`wB_of_shape`**,
  **`n2J_of_shape`**, **`wB_S`**: `P.wB = 551` (`275` checks) and `n2J P o = 3 + 2k + 1 + m2` are CONSTANTS, so
  `a₃ := 9 + n2J P o + 551` is a fixed parameter (no finding).

## Plan for the next session

1. **`runC_S`** (compose, new file): at S's acceptance `hw : JAccWG LC cfg.key cfg.domain { (b4SSw .. k).jp with
   first := fHS cfg sJ (liftH G) } ..`: (a) `srcE_acc`: `srcEval acc.claims.a acc.claims.h logupSumClaim = some sc`
   (destructure as `BatRA.jAccWG_tvR`: `towerStepG`, `splitLast_concat`, `balanceOk`, the `srcEval` bind); (b)
   `jAccWG_tvR` at `Jp := (b4SSw .. k).jp`, `f := fHS ..`, `src := sc`, `expand := firstDecodeR lrV2 (liftH G) tags
   Gf`, `Gf := blockFirstGeometry kO n` (`hf` by `rfl` through `SBBr.firstS`), `hPm := SBHs2.prS_hPm`, `hd1` from
   `goodS_acc`'s `CoreShape` + `SBPar.jpS_hgeom`, `htg`/`hcf` `rfl` (`b4SSw_hTgs`, `SBPar` `jpS` cfg); (c)
   `rung_shapeR` at `P := jSegS cfg.key kO n (cntBS cfg k) m2 551`, `hsq := blkTr_ctrS` (with `GoodOJ`'s `sqN`,
   `RunHdJ.goodOJ_hsh`), `hdec := rungD_dec`, `hpk := keyS`, `hwT` from `RDSv`'s `156`; conclude `FstBatS`'s
   `mapShieldClaims = some o.src`, decode, counter, `wB`, `pk`, `slotShape` conjuncts at `o := ⟨run, roots, values, src
   := sc, rung := rungD ..⟩`.
2. `gBJS` (`BatWn.gRunS` at `SBFrR.DSF`, `jpos := 9`, IO vs `SBIf.ioSchS`, `.later` at `dW := ascii
   firstOpeningProfile`, `kB := some kO`), `hwin`, `GdLen`, `MsgIn`; `hop`/`hhd` of `fstHdr_SS` are its value equations.
3. After J7c gates `vOCSE`: `hR_hd` / `hrep` / `hpfx` at `vOCSE`'s rops.
4. "J7 HCFIRST AT S READY"; the six block window fields for J7b's `vdSS3wS` and its D fields.

## Session 36

Merged: `claude/seal-red` @ `8da30682a` (PfVS, OpnAlOS, OpnClOS, OpnOXS, OpnOutBS), `claude/seal-j7c` @ `c17797548`
(SWInBd), `claude/seal-j8` @ `98d156335` (OutDetSJ, OutSlotCoverRJ, OutOpenRJ, OutCollRJ; only the root-import lines
conflicted, both sides kept). `claude/seal-j7b`, the main line: nothing new.

| Commit | Files | Gate | Gate output SHA-256 |
|---|---|---|---|
| `0629e607f` | `JRunSoundClosure/RDRc.lean` | sj7-g78 PASSED (AXIOMS OK 1,885 modules / 59,839 decls, NONVACUITY OK 1,152) | `5946d5ad78da7a21cbeb056fa199fbf42f3dd94acdb984dfba6dd173e20d361f` |
| `65423803e` | root import of RDRc | built in sj7-g79 | |
| `662fde8b4` | `JRunSoundClosure/BatMS.lean` | sj7-g79 PASSED (AXIOMS OK 1,886 modules / 59,852 decls, NONVACUITY OK 1,153; also built RDRc's root import) | `911e4381864b9e64945368dad30d76ab273f6af408b4f79858195bd0393d5cbf` |
| `656fd55e6` | root import of BatMS | builds in the next gate | |

### Item 1 DONE: `runC_S` (`RDRc`, gated sj7-g78)

* **`srcE_acc`** (generic): on every `JAccWG`, `J.srcEval acc.claims.a acc.claims.h J.P.logupSumClaim = some sc`.
* **`expS tags Gf : FirstExpandOC L`**: `expandH H = firstDecodeR lrV2 H tags Gf` (what `SBBr.firstS` installs), run
  `firstDecodeOC lrV2OC`, budget `firstWB`. This is the `E` of `FstBatS` at S (`fR scJ = firstBlockR … (E.expandH
  (liftH G))` holds by `rfl` with `fR := fHS cfg sJ (liftH G)`).
* **`oRC jo acc pv sc ex d : JHd`**: the run header (roots, acceptance values, `src := sc`, `rung := RDRn.rungD laterV2
  (ex aR hR) jo.1.2 d`; previous digests `pv` free).
* **`runC_G`** (generic `BlkInst4` with value equations `hA hP hsE htg hcf`; proof through `bi4F` so no defeq check
  touches S's concrete instance: a first attempt directly at `b4SSw` hit maximum recursion on `GoodOJ.2.1`) and
  **`runC_S`** (at `SBLs.b4SSw .. k`, all value equations by `rfl` / `b4SSw_run` / `b4SSw_srcEval` / `b4SSw_hTgs`):
  from the acceptance at `{ (b4SSw .. k).jp with first := fHS cfg sJ (liftH G) }`, at `P := jSegS cfg.key kO n (cntBS
  cfg k) m2 551`, `pr := prMS cfg sJ k hkb (b4SSw .. k).jp rfl`: ∃ `sc`, `mapShieldClaims … = some sc`, `srcEval … =
  some sc`, the first-rung equation, `hd1`, `wT = |va| + |vh|`, `key = some pk`, the block counter `= cnt`, the decode
  conjunct, `wB = 1 + 2|cols|`, `n2J = 3 + 2k + 1 + m2`. Every input of `RDRn.rung_shapeR` (`jAccWG_tvR`, `blkTr_ctrS`,
  `rungD_dec`, `keyS`, `bat_len_shield`, `goodS_acc`) discharged; the remaining premises are the pass's standing facts.

### Findings this session

* **FINDING J7-blk1** (coordinator's J7b-cen3 check): the BLOCK later facts have the census defect (hts/hcx need the
  first rung's weighted terms, whose draws `ws` bindBlock makes on the run transcript; the `.later` window's child
  chain gets only the anchor digest and `tgt`). RULED (a), split accepted: J7b builds the generic log-read twins and
  posts the reader interface; J7 supplies the block reader (ws from the bind window's 156 squeezes, BatSZ/BatFz; source
  terms from the run's accepted claims) and the block twin of `hcLater_jBSW`'s `hF` instance.
* **FINDING J7-io1** (posted 13:39Z, ruling pending): `SBIf.hcIO_SS`'s `hw : ∀ k G, IsBUWinRB … (ioSchS … k G) … Wd
  …` is unsatisfiable for a fixed `Wd` (ioSchS's `bIn`/`bOut` read the fourth cut and root bytes at `G`; `St_eq` pins
  the window's state as a function of the log). Recommended (a): a log-read IO schedule (Sc pattern,
  `blockSchedXR4 … F4`), J7b's statement, J7's twin window.
* Own observation (no premise affected): `BatWn.gRunS`'s `.m` is v1's `WdRunJ.wM` (`WinM.mCs` at v1's extractor),
  while `SBFm.hcM_SS` needs `SBMw.mCsG … (cxS …)`; `BatMS` below supplies the salted `M` window.

### Item 2 (part): `BatMS` (gated sj7-g79)

* **`wMS`**, **`wMS_is`**, **`wMS_ok`**: `M`'s window at any extractor `cx` (twins of `wM`, `wM_is`, `wM_ok`, via
  `SBMw.mFactsG`, `mW_winG`, `mStab0G`).
* **`gRunSM`** (twin of `gRunS` with `.m := wMS … cx`, `.io := wIO` a parameter until J7-io1 is ruled),
  `gRunSM_m`, `gRunSM_rel`, `gRunSM_root`, `gRunSM_ok`.

## Plan for the next session

1. Merge `claude/seal-j7c` (vOCSE, SWPassE @ `9f107f12f` / `4185be322` if not yet in). Item 3: `hR_hd` / `hrep` /
   `hpfx` at `vOCSE`'s `rops := SWPassE.ropsS` (`ropsS_outE`, `vOCSE_run`, `vOCSE_log`, `vOCSE_tr`; `nE` covering
   `|opsE|` at S).
2. `gBJS k := gRunSM … (cxS cfg.P₀.stageTag Lq h64) (prMS cfg sJ k k.2 (jpS cfg sJ k) rfl) cfg.key … (DSF …) wIO
   (gT k)` with `jpos := 9`, `F4 := (bSS … k).F4`, `Alk/T/mlk := SBFr.AlkS / TU1 / mlkS`; check each kind against
   `hcM_SS` (sI `hdrLenS + 8`), `hcLk_SS`, `hcSc_SS`, `hcRel_SS` (`wdOf` transfer lemmas). `.io` after J7-io1.
3. `hwin`, `GdLen`, `MsgIn` (never discharged, v1 included; they need the `.first` window `wK2 … rungHdG` at `jSegS`).
4. The block reader for J7-blk1 once J7b posts the reader interface.
5. "J7 HCFIRST AT S READY"; J7b's six block window fields and block D fields.

## Session 37

Merged: `claude/seal-j7c` @ `e8487839e` (SWPassE, SWOpsI, SWOpsO, SBCf, SBCoP, SBCp, SBLwP, SBOf, SBRw; at session start),
`claude/seal-red` @ `0600028d6` (XsG, XsS), `claude/seal-j8` @ `53c7af024` (OutEncodeRJ, OutAttachRJ, OutCoverGCRJ,
AdmTokSJ, SealedCoverRJ); root-import conflicts only, both sides kept. `claude/seal-j7b`, the main line: nothing new.

| Commit | Files | Gate | Gate output SHA-256 |
|---|---|---|---|
| `e83f9a507` | `JRunSoundClosure/RDHr.lean` | sj7-g80 PASSED (AXIOMS OK 1,903 modules / 60,186 decls, NONVACUITY OK 1,170; also built BatMS's root import) | `978d41142c9e38e1c31edee88ebc027bab0fe872e8edd9ef1dbf22939dc8cb83` |
| `ee5924f4e` | root import of RDHr | built in sj7-g81 | |
| `47e40d44a` | `JRunSoundClosure/BatWB.lean` | sj7-g81 PASSED (AXIOMS OK 1,904 modules / 60,200 decls, NONVACUITY OK 1,171) | `a8d27cd79e7163634702178611efe9d4bd850b902247eb82349e41e4517ac5f5` |
| `a1c45302e` | root import of BatWB | built in sj7-g82 | |
| `f1f432efa` | `JRunSoundClosure/RDSe2.lean` | sj7-g82 PASSED (AXIOMS OK 1,905 modules / 60,228 decls, NONVACUITY OK 1,172) | `35cf49be42acbf41a8840e98d8123798e9ac7a012eeb4b3aa23a00288a47c2c7` |
| `6ce4525b0` | root import of RDSe2 | builds in the next gate | |

### Item 1: `hR_hd` / `hrep` / `hpfx` at `vOCSE` (`RDHr`, gated sj7-g80): run root DONE, non-root entries FINDING

* Generic: **`liftF_pfx_items`**, **`runHd_pfx_items`** (every prefix of `CBChs.runHd … ops` carries the items of a
  prefix of `ops`; no parse or fit premise, since `runHd` reads the longest well-stepped prefix and `liftF` stops at
  the first non-fitting head), `items_len_eq`, **`rootQ_replay`** (a chain whose items are a prefix's, within `n`, is
  fully asked by `jcNewOC domain key >>= jcOpsN n · ops`; via `InvR.trp_newP` / `trp_opsP` at a one-entry listing,
  `FourCut.Pfx.jOpsOC_append4`).
* At S: **`hRSE`** (`trI ℓ (runHd … cfg.key … (ropsS ((vOCSE … (Adv.run G)).run G)))`), **`hrepR_SE`** (premises
  `hcst`, `ℓ ≤ nE`), `hlrR_SE`, `hpfxR_SE`, **`hpfx_SE`** (the bundle's `hpfx` at `chsW (wdB gS g hi)` from the
  windows' head facts).
* **FINDING J7-rep1** (posted 13:58Z): `hrep` at the tower, anchor and plan entries of `repJ` is false at `vOCSE` on
  early-exit outputs: `chainOC` always asks the root's start, `repJ` lists all 26 blocks' three chains, and the pass
  starts those transcripts only when block `k`'s terminal part runs. Recommended (a): extend the replay with each
  block's tower record from a fresh `kO` start (TwPrim records the operations after the start) plus the anchor and
  plan starts; `hT_hd G k := trI ℓ (runHd … (some kO) … (out.2.getD k []))`, `hA_hd = hP_hd := []`; every entry from
  `rootQ_replay`. Awaiting a ruling.
* Note posted for `hposN`: replay queries past `hRSE`'s cut (long `opsE`, early parse/fit stop) are on no listed
  chain.

### Item 2 (part): S's block windows and the window fields' `hw` (`BatWB`, gated sj7-g81)

`isBWinRB_bndW` / `isBUWinRB_bndW` (transfer to `CBSeg.bndW` where `ub w = none`), **`gBJS`** (`BatMS.gRunSM` at
`cxS`, `prMS`, `cfg.key`, `cfg.domain`, `jpos := 9`; per-block `Alk`/`T`/`mlk`/`F4`/`DS`/`wIO`/`gT`), `gBJS_root`,
**`hwM_BJ`** (`SBFm.hcM_SS`'s `hw` verbatim at `wdB gS (gBJS …) hi`), **`hwLk_BJ`**, **`hwSc_BJ`**, **`hwRel_BJ`**.
`hwin` is discharged at every `Wd` by `CBFor2.chsW_hwin` (existing, gated). Posted for J7c: the first rung's side
event `BatRE.EvFirstAHS` at S with its arguments, bound `evFirstAHS_bound`, units `SideFitS3.evF_units`.

### GdLen / MsgIn: status (not discharged this session)

Both are asked only under `RunAcc ∧ evFirstG ∧ ¬ bndOf ∧ ¬ XwF`. `GdLen` reads the `.first` and `.bind` windows'
heads (at S: `gT k .first` = `WdTwJ.wK2 … rungHdG …`, `gT k .bind`); its conjuncts are fixed-count facts (`a₁ ≤` the
bind chain, whole-step boundaries at `a₁`, `aT`, `a₃`, `a₃ <` the first chain, standard items). `MsgIn` asks the plan
and anchor chains' queries in `runF`'s log: on accepted runs the pass's terminal part asks them
(`TermPos.anchorOps`, `ctxOps`, `jcContextOC_eq`), so it is satisfiable there; if J7-rep1 (a) is ruled, the replayed
anchor/plan starts do not cover the three absorbs, so MsgIn still comes from the terminal part's run.

### J7-rep1 RULED (a), assigned here (coordinator, about 14:00Z): `vOCSE2` (`RDSe2`)

* **`repL key nT xs`** (fresh-start replays), `repL_bounded`, `repL_mem`; **`towRecs dT dA dP out`** (block `k`'s tower
  record `out.2.getD k []` at `dT` for `k < 26`, then the anchor and plan starts), `towRecs_length`, `_memT/_memA/_memP`.
* **`vOCSE2 cfg Lq sJ decOut d0 o0 nE kO nT dT dA dP b`** := `vOCSE … b >>= fun out => repL (some kO) nT (towRecs dT
  dA dP out) >>= fun _ => ret out`. PREFIX LEMMAS: **`vOCSE2_run`** (output = `vOCSE`'s), **`vOCSE2_log`** (log =
  `vOCSE`'s ++ the replays'), `vOCSE2_logPfx`, `adv2_run`, `vOCSE2_bounded` (`(bV + ((1 + nE) + 0)) + ((26 + 2)·(1 + nT) +
  0)`).
* Listings: `hRSE2` (`= RDHr.hRSE`, `hRSE2_eq`), **`hTSE2 … hkO G k`** (`trI ℓ (runHd … (some kO) … (out.2.getD k
  []))`), anchor and plan `[]`. **`hrep_SE2`**: the bundle's WHOLE `hrep` at `vOCSE2` (premises: the four roots'
  starts `hcR`/`hcT`/`hcA`/`hcP`, `ℓ ≤ nE`, `ℓ ≤ nT`); `hlr_SE2` (`hℓr`), `hpfxT_SE2`, **`hpfx_SE2`**.
* At S: `dT := ascii firstOpeningProfile` (`TwPrim.jcFirstT0OCT`'s start; the record is the operations after it),
  `dA := ascii "b6b-source-bat-outer-anchor"`, `dP := ascii "b6b-native-tower-plan"` (`TermPos`); the root map `st`
  must send `cT`, `cA`, `cP` to these starts under `some kO` (distinct domains, so injectivity is possible).

## Plan for the next session

1. DONE (RDSe2, sj7-g82). The final instance's `vOC` is `vOCSE2`; instantiate `dT`/`dA`/`dP`, `kO`, `nT` and the root map at S.
2. `gBJS` with S's `Alk`/`T`/`mlk`/`F4`/`DS` instantiated (check `F4`'s type against `(bSS ..).F4`), the IO twin window
   once J7b posts the log-read `hcIO_SS`; `gT` at S (`wK2 … rungHdG` at `jSegS`, bind window `BatSZ`/`BatFz`).
3. `GdLen` at S from `gT`'s heads and the fixed counts; `MsgIn` from the terminal part's run on accepted runs.
4. The block reader for J7-blk1 once J7b gates SBLr (its `XRFrozen` now for every prefix).
5. "J7 HCFIRST AT S READY"; J7b's six block window fields and block D fields.

## Session 38

Merged: `claude/seal-j7c` @ `1fe8b64cd` (contains `claude/seal-red` @ `ed9e2eef2`: PredW; `claude/seal-j7b` @
`2cd73d314`: SBLr, gated sj7b-g31; `claude/seal-j8` @ `0075d217a`: SealedFreshRJ, CompleteSVJ; J7c's SWInSE, SWOutSE,
SWOpsOS). Clean merge. The main line: nothing new.

| Commit | Files | Gate | Gate output SHA-256 |
|---|---|---|---|
| `8b1557778` | `JRunSoundClosure/BatWX.lean` | sj7-g83 PASSED (AXIOMS OK 1,913 modules / 60,334 decls, NONVACUITY OK 1,180; also built RDSe2's root import) | `f9e98117adf309dc93a9b6988e554593c75ec15dd56081549a0c3e9cc5c44153` |
| `0ee105e9b` | root import of BatWX | built in sj7-g84 | |
| `143ae4139` | `JRunSoundClosure/BatTwS.lean` | sj7-g84 PASSED (AXIOMS OK 1,914 modules / 60,346 decls, NONVACUITY OK 1,181) | `2ca22cad23313c00cabae84170d82b8b4a9108b820cf0bf77208337ae0e5e670` |
| `bb9723f40` | root import of BatTwS | builds in the next gate | |

### Item 1 (part): S's lookup/score/define data in `gBJS`, the fields' `hw` at S, the root map (`BatWX`)

* **`AlkSk`**, **`TSk`**, **`mlkSk`**, **`F4Sk`**, **`DSk`**: block `k`'s data at `SBIc.bSS .. k` (`ev := jcsEv`,
  `XE4Sk`): `SBFr.AlkS`, `TU1`, `SBFr.mlkS`, `(bSS ..).F4`, `SBFrR.DSF`. **`gBJSS`** := `BatWB.gBJS` at them.
* **`hwLk_BJS`**, **`hwSc_BJS`**, **`hwRel_BJS`**: the `hw` of `SBFl.hcLk_SS`, `SBIc.hcSc_SS`, `SBFl.hcRel_SS` at S's
  choices and `Wd := wdB gS (gBJSS ..) hi`. Fit checked: a scratch copy applied each field theorem with `(hw := ..)`
  and all three elaborated (check sj7-c9, not committed). `M`'s is `BatWB.hwM_BJ` (no lookup data).
* **Root map at S** (instantiates `RDSe2`'s `dT`/`dA`/`dP`, `kO`): `kOS := (cfg.pubAt sJ).blockKey`, **`hkeyS`**
  (`cfg.key ≠ some kOS` from `cfg.hkeys`: `some jV2StageTranscript ≠ some jV1OpeningTranscript`), `stS := ForestJT.stT
  cfg.key cfg.domain hL kOS h64`, `stS_inj`, `stS_hst`, and **`hrep_SES`**: the bundle's whole `hrep` at `vOCSE2`,
  roots `run/tower/anchor/plan`, domains `towerDom`/`anchorDom`/`planDom`, keys `KsT cfg.key kOS`, no mask rule.
  Remaining premises: `ℓ ≤ nE`, `ℓ ≤ nT` only.

### Item 1 (part): S's tower windows (`BatTwS`)

* **`gTS J ..`** (generic in the first rung): `.first := wK2 cT kT .. (csT J .. A ..) (skT J ..) εmax sHd sEnt hdw`,
  `.bind := wK2 c key .. (bindCs J) [⟨a₁, J.R₁, J.errB⟩] εB sHdB (a₁ - 1) hdB`, `.later := wL`.
* **`hwT_gTS`**, **`hwB_gTS`**, and at S's family **`hwT_BJS`**, **`hwB_BJS`** (`gT := gTSk ..`): `hcFirst_fldSGS`'s
  `hwT` / `hwB` at `wdJT gS (gBJSS ..)`, the tower kinds `rfl`. (BatSZ's note stands: `hcFirst` is applied at `wdJT`
  and moved to `wdB` by `CBSeg.evWin_bndW`.)

### Not done this session (status)

* `J k := jI` at S (BatSS's `jfJLG` instance per block), `hdw := rungHdG ..`, `hdB := BatSZ.hdBS ..` with
  `BatGd.consts_S`'s constants, `A := runF Fo Sj (runP (aProj s0 A) vOCSE2) chs`; `nT`, `ℓ` (hposN) not chosen.
* `GdLen`, `MsgIn` (item 2), the J7-blk1 block reader (item 3), the IO twin (item 4: J7b's log-read `hcIO_SS` is not
  gated yet), "J7 HCFIRST AT S READY", J7b's block window and D fields.

## Plan for the next session

1. `J k := jI` at S (BatSS's `jfJLG` at `cxSR`, `jSegS cfg.key kOS n cnt m2 wB`, `b4SSw .. k`), `hdw := rungHdG ..`
   (`.first` heads, `hshT`), `hdB := BatSZ.hdBS ..` at `BatGd.consts_S` (`hshB` = `hdBS_shape`), `A := runF Fo Sj (runP
   (aProj s0 A) vOCSE2) chs`, `chs` the replay listing; choose `nT`, `ℓ` and post the hposN choice.
2. `GdLen`, `MsgIn` on accepted runs from those heads.
3. J7-blk1 block reader against SBLr (`xRFrozen_oRd` at a header absorb `p < a₁`); the block hF.
4. IO twin once J7b gates the log-read `hcIO_SS`; then "J7 HCFIRST AT S READY"; J7b's block window and D fields.

## Session 39

Merged: `claude/seal-j7b` @ `e750a20e3` (contains `claude/seal-red` @ `1bf1366b3`: HcanS, EpsUnS, PredW; `claude/seal-j7c`
@ `c60f9f7a6`: WinSOutE, SWFitO, SWOutW; J7b's SBLj, SBCl; `claude/seal-j8` @ `1e8e8e638`: FreshLogJ). Clean merge;
`claude/seal-j7c`, `claude/seal-red`, `claude/seal-j8`: already contained. The main line: nothing new.

| Commit | Files | Gate | Gate output SHA-256 |
|---|---|---|---|
| `2e00f4238` | `JRunSoundClosure/BatHdS.lean` | sj7-g85 PASSED (1,927 modules in the axioms scope, AXIOMS OK, NONVACUITY OK; also built BatTwS's root import) | `010c5208df3b3715860f9c2b397af64dc37847f853f652bbc8542511f4efbe3a` |
| `1fbf76766` | root import of BatHdS | builds in the next gate | |

### Item 1 DONE (per block): `J k := jI`, the `.first` and `.bind` heads at S (`BatHdS`, gated sj7-g85)

The bind constants depend on the block (`consts_S`: `sHdB + 265·k = aM + 8`, `aM = hdrLenS k + 16 + |shape|`), and the
first rung reads the block's `a₁`, `a₂`, `JSegP` (counter `cntBS k`), header length and prover, so `BatTwS.gTSk` (one
`a₁`, one `sHdB`) cannot carry S. New, per block:

* heads: **`hdwF`** (`rungHdG` under `some kO`, `sHd = sEnt = 1`), **`hshT_F`**; **`opBk k o := o.1.2.1.getD k []`**,
  **`hdBF`** (`hdBS` at `opBk k`, `sHdB k`, `eB k`, `nBd k`), **`hshB_F`** (at `a₁ - 1 = eB k`), **`hshB_S`** (at S's
  constants);
* S's numbers: **`aMS`** (`aMS_eq`: `prMS`'s `aM`; `aMS_ge`: `≥ 1553·k`), **`a₁S = aM + 119`** (`i0J`), **`a₂S = aM +
  290`** (`n1J + 1`), **`eBS = aM + 118`**, **`nBdS = aM + 277`**, **`sHdBS = aM + 8 - 265·k`**, **`constsS`** (all of
  `bindHdZ_SA`'s `hsHd`/`he`/`hn`/`ha₁` and `a₁S - 1 = eBS`), the gate span `loGS k = hdrLenS k`, `hiGS k = hdrLenS (k+1)`
  (`rtSJ_hdrLen` gives `loJ`/`hiJ`), `aTS = 10`, **`a₃S P = 9 + (3 + 2·G.k + 1 + m2) + wB`**, `mHS P = 16 + 2·G.k + wB`;
* **`jIk k`**: `BatSS`'s `jI` verbatim at `P k`, `pr k`, `hn k`, `hnQ k`, `hle k`, `a₁ k`, `a₂ k` (dependent types per
  block are fine: each `gTS` application elaborates separately);
* **`gTSF`** (block `k`'s tower windows), **`hwT_F`**, **`hwB_F`** (any family whose block `k` reads `gTSF`; at
  `g := gBJSS .. (gT := gTSF ..)` the hypothesis is `rfl`).
* FIT CHECKED (sj7-c12, scratch only, not committed): `BatSS.hcFirst_fldSGS` at block `k` with `hwT := hwT_F ..`,
  `hwB := hwB_F ..`, `A := runF Fo Sj (runP (aProj s0 Adv) vOC) chs`, `key := (P k).key` elaborated.

S's argument values (for the final instance): `P k := jSegS cfg.key kOS (cfg.pubAt sJ).nttLog (cntBS cfg k)
(idxCnt 275 275) 551`, `b4 := SBLs.b4SSw ..`, `pr k := prMS cfg sJ k k.2 (b4SSw .. k).jp rfl`, `a₁ := a₁S`, `a₂ :=
a₂S`, `sHdB := sHdBS`, `a₃ := a₃S (P k)`, `aT := 10`, `iP = 0`, `iA = 1`, `lbl = keyBytes (some kOS) ++ "b6b-native-rung-parent"`,
`hdw := hdwF .. kOS .. 1 1 nH (mHS ..) cfg.key (jpS cfg sJ) nB loGS hiGS o0`, `nB j := jBlkLen (jpS cfg sJ) (fun _ =>
23) jCntA jCntH j`, `hdB := hdBF .. cfg.key .. sHdBS eBS nBdS`, `cT := JRootT.tower` (`kT = some kOS`, `towerDom`), `c
:= JRootT.run`; `Wf := WfS ..`, `off := offS kOS ..`.

### Item 3: hposN choice (posted)

pick the caps so the cut never bites. nE := nT := l := NR with NR := bV + nO (bV = vOCS's query bound at S, FinJ.bVJ's form; nO = OUT-C's operation count, a public constant of pOS cfg). Then (i) hrep_SES's premises l <= nE, l <= nT hold with equality; (ii) once every record (opsE out, and each block's tower record out.2.getD k []) has length <= NR at every oracle, trI l (runHd ops) = runHd ops (runHd's items are at most |ops|), so no replay query falls past the l cut: no partial-head straddle, no long tail; (iii) the remaining uncovered replay queries are those past runHd's well-stepped / fitting prefix, which the named facts hpar / hfit (RepSRoot's, at the run rule; the same pair at the tower rule for the tower records) rule out. Proof obligations, mine (J7): recLen_le (each recorded op is one query of the pass, so |record| <= bV; |outcOpsS| <= nO) and hpar / hfit at the tower records for every oracle; if either fails for an adversarial oracle I post a FINDING and switch to counting. CONSTANT EFFECT: no counted position added (PosN stays 56). The verifier's query bound becomes bV + (1 + NR) + 28 (1 + NR) <= 30 bV + 29 (nO + 1) (vOCSE2_bounded); it enters hV (<= 2^63, met) and any per-verifier-query term (PredW's qp, under 1 unit per query): for every bV + nO < 2^27 the added total stays below 2^33 units, so NOT FOR VICTOR unless S's bV is at least 2^27 (not yet evaluated in Lean; I will evaluate bVJ's closed form at S and post it; I expect it far smaller). nH (the .first heads' item cap) := l as well.

### Coordinator ruling J7b-cen4 (option (a)) acknowledged

The block `LaterFactsES.hcx` reads `J.childX`, which needs a squeeze the block tower chain does not have before `ε`.
J7b builds the later-chain twins at a reader `xF`; I supply the block's `xF` (draws-free `childXH`: `some (J.xOf₁
(hdr.take J.a₁), fun _ => 0)` when `tRem J.W (hdr.take J.a₁) = some 0`), the bind's draws entering through the log-read
claim terms. Block reader and block `hF` wait for those twins.

## Plan for the next session

1. `GdLen` at S from `hdwF` / `hdBF` on accepted runs (`BatGd.gdBS_S` gives the bind guard; `a₁S ≤` the bind chain,
   whole steps at `a₁S` from `recB_S`'s layout; `.first`: `towHd_rungHdG`, `BatTwA.towCut` at `aT = 10`, `a₃S`).
   `MsgIn` from the terminal part's run.
2. hposN obligations: `recLen_le` (each record `≤ bV`, `|outcOpsS| ≤ nO`), `hpar`/`hfit` at the tower records; evaluate
   `bVJ` at S and post it.
3. J7-blk1 block reader once J7b's `xF` twins gate (cen4 ruling); block `hF`.
4. IO twin once J7b gates the log-read `hcIO_SS`; then "J7 HCFIRST AT S READY"; J7b's block window and D fields.

## Session 40

Merged: `claude/seal-j7c` @ `9985f32a5` (contains J7b's SBCx @ `381895f1e`, the reduction lane's OpnOutE2/OpnInW @
`74bf4bef0`, J7c's SWTruO/SWBndO), `claude/seal-red` @ `4ca6fda50` (FinSUV). Clean merges. `claude/seal-j8`, the main
line: nothing new. J7b's `xF` twins and log-read `hcIO_SS` are NOT gated yet (items 4 and 5 wait).

| Commit | Files | Gate | Gate output SHA-256 |
|---|---|---|---|
| `e48340f68` | `JRunSoundClosure/RDLn.lean` | sj7-g86 PASSED (AXIOMS OK, NONVACUITY OK; also built BatHdS root import 1fbf76766) | `43c33ec25e2a4e4a14b923614226131cb2177cb849de6638212196ef99c5a6c9` |
| `a31607663` | root import of RDLn | builds in the next gate | |

### Item 1 DONE: S's `bV` and the query bound (`RDLn`, gated sj7-g86)

* `bV = QCntS.qPreS = 1,353,577` (`vOCS_bounded`, OUT-C's decoder at its 11,008), `nO = 860` (`PfVS.pOS_len`).
* **`NRS := qPreS + nOS = 1,354,437`** (`NRS_eq`), **`NRS_lt : NRS < 2^27`** (about 2^20.37): the hposN condition
  holds, NOT FOR VICTOR.
* **`bVE2S`** (vOCSE2_bounded's form at `nE = nT = NRS`) `= 40,632,279` (`bVE2S_eq`) `< 2^26` (`bVE2S_lt`);
  **`vOCSE2S_bounded`**: the extended pass at S's caps is bounded by it (premise: OUT-C's decoder bounded by 11,008).
  This enters `hV` (`≤ 2^63`) and the collision / PredW `qp` terms only; no counted position added (PosN stays 56).

### Item 2 (part): the run record's length at every oracle (`RDLn`)

* **`vSingOCF_opsLen`** (generic): the pass's operations are at most `|hdr| + 2 + inLen + nb·cL` at every oracle
  (an undecoded segment or block adds none; `SBHs.spLoopF_cnt`). **`vOCJsTG_opsLen`**: on J's recording pass.
* **`vOCS_ropsLen`**: AT S, every input and oracle, `|ropsS| ≤ 8 + 2 + 602 + 26·1553 = 40,990` (`SBHs2.hinS`,
  `SBHs2.blkS_count`: the frame decoder enforces the geometry). **`opsE_len_le`**, **`vOCS_opsELen`**: `|opsE| ≤
  41,850 ≤ NRS` given `hO : |outcOpsS| ≤ 860` (named; from the OUT-C decoder's geometry, `rtPartStps_length` needs the
  decoded segment's group counts). So the replay cap `nE = NRS` never cuts the run record.

### Item 2: what remains (status, no FINDING yet)

* `hO` at S's OUT-C decoder (group counts of the decoded segment; `RunTrSched.rtPartStps_length`).
* The 26 tower records `out.2.getD k []`: no length lemma exists. The record is `F.repT`'s operations then
  `jcLaterChainOCT`'s on the decoded tower (`TwTerm.jcTermTowerOCHT`); a fixed bound needs the tower decoder's geometry
  (first-rung `gens`, later rungs), or a writer invariant "each recorded op is one query of the pass" (every op fits:
  `WinSWf.hfit_S` holds for any `gens`), giving `≤ bV`.
* `hpar` / `hfit` at every oracle, analysis (not yet proved): the run rule `WfS` is per-block periodic after block 0
  (`gsJ`: `cIn + 822`, then `822`), every decoded block has the same step pattern (1,553 ops, 1,091 squeezes), and an
  undecoded block adds nothing, so `m` decoded blocks fill the first `m` block segments; OUT-C's `708` squeezes
  (`PfVS.pOS_sq`) land in block `m`'s `822` unit squeezes when `m < 26` (unit runs split any squeeze pattern) and in
  the tail when `m = 26`. I expect no FINDING; the proof is the per-block step decomposition on decoded frames (the
  trace lemmas need only the decoder facts).

## Plan for the next session

1. `hO` at S's OUT-C decoder; the tower records' bound (tower decoder geometry, else the one-query-per-op writer
   invariant); `hpar` / `hfit` for the run record at every oracle (per-block step decomposition, periodicity).
2. `GdLen` / `MsgIn` at S from `hdwF` / `hdBF` on accepted runs.
3. The block reader `childXH` and block `hF` once J7b's `xF` twins gate; the IO twin once `hcIO_SS` gates; then
   "J7 HCFIRST AT S READY"; J7b's block window and D fields.

## Session 41

Merged: `claude/seal-j7b` @ `9c0e9664d` (J7b's SBXa..SBXn, gated sj7b-g35: the `xF` twins `LaterChainFactsG` /
`LaterFactsESG`, `hLaterJ_ASLG`, the census reader `childXH`, `tsLC`, `tsFrozenG_census`; contains `claude/seal-j7c` @
`68ebd415c` (SWGnI/SWGnO/WinSGnO/SWGnW/SWGnE), `claude/seal-red` @ `2f57a3f9c` (PreWG), `claude/seal-j8` @ `522e7710b`
(TagFreeStepJ/TraceJ/StateSJ, FreshTreeJ)). Clean merge. The main line: nothing new.

| Commit | Files | Gate | Gate output SHA-256 |
|---|---|---|---|
| `e14784eb3` | `JRunSoundClosure/RDOc.lean` | sj7-g87 PASSED (AXIOMS OK 1,958 modules / 60,867 decls; also built RDLn's root import a31607663) | `b140f81c4052631e1d66ba35105a304ce347ca0e95929c65280aa9205a3b9fef` |
| `971c5f39f` | root import of RDOc | built in sj7-g88 | |
| `36ecb81cf` | `JRunSoundClosure/BatPin.lean` | sj7-g88 PASSED (1,961 modules; NONVACUITY OK 1,226) | `bd56956dd2e95d26...` (full hash in the gate output file) |
| `2798d6288` | root import of BatPin | built in sj7-g89 | |
| `24cb8d5af` | `JRunSoundClosure/RDTw.lean` | sj7-g89 PASSED (1,962 modules; NONVACUITY OK 1,227; also built BatPin root 2798d6288) | `e3ccfb94567a9c815cc59b9dd86bd1890f0d43b9be0dc0f24090386566432a25` |
| `d22071a58` | root import of RDTw | builds in the next gate | |

### Item 1 DONE: `hO` at S's OUT-C decoder (`RDOc`, gated sj7-g87)

* **`decOutS_len`**: every value `DecOutS.decOutS` returns, at every statement and oracle, has exactly `860` OUT-C
  operations: `decodeJointOut_spec`, then `rt_decodeStage_spec` at `gOut` (core shape, `A`/`H` group counts; `gOut`
  closes nothing, so `closes = []` and `xO` has no group), `rtPartStps_length`, `OutShS.pO_eqG`, `PfVS.pOS_len`.
* **`OutQ`**, **`vSingOCF_outQ`**, **`vOCJsTG_outQ`**, **`vOCS_outDec`**: the recorded OUT-C decode is `none` or a run
  of `decOut b.1`.
* **`hO_S`** (no premise) and **`vOCS_opsELenS`**: at S's decoder `|opsE| ≤ NRS` at every input and oracle.

### Item 2 DONE: the 26 tower records' length (`RDTw`, gated sj7-g89)

Route: a record bound through the tower twins' own guards (no writer invariant needed: every recorded loop is
bounded by a guard checked before it records). **`RecB A n`** with combinators; primitives (`recB_fold` `2·|ms|`,
`recB_idx` the fuel, `recB_draws` `2 + 2·|gens|`, ...); **`recB_first`** `16 + 2·G.k + 5·G.a.checks`,
**`recB_replay`** `10 + 2·rowVars + 5·checks`, **`recB_base`** `7 + checks`, **`recB_later`** (`nLat`),
**`recB_blk`**; **`spLoopT_recB`**, **`vSingOCT_recB`**, **`vOCJsTG_recB`** (`AllLe N`). AT S: **`vOCS_towLen`**:
every tower record `≤ nTS = 1,405 + 1,461 = 2,866` (`G.k = 7`, checks `275`; later `w2` rowVars 6 / checks 138,
`w3` 6 / 120, base checks 120); **`vOCS_towLen_NRS`**: `|out.2.getD k []| ≤ NRS` (any OUT-C decoder). So neither
replay cap (`nE`, `nT`) ever bites at S.

### Coordinator requests handled

* hSide_SE2 first-rung pins (`BatPin`, gated sj7-g88): `absOfS`, `AfS` (= `b4SSw .. k`'s `A` by `b4SSw_hbiA`), `rAS`,
  `rHS`, `VfS` (`firstVJS` at `laterV2`, `RDRc.expS`, `275 36 42 21 21`), `hLaS`/`hLhS`, **`pinF_bounded`**:
  `(AfS k).bind (VfS k)` bounded by **`TS qa := qa + 2^63`** (actual count `qa + qPreS + 24,200`). Proposed `TS` as
  the ONE shared `T` to J7b (posted 14:55Z); awaiting J7b's confirmation.
* FINDING J7b-anc1 at the block: NO finding (posted 14:57Z). The block reader will read the log of `(b4SSw .. k).A`
  (prover, then the verifier's recording pass `vOCS`); `vOCS`'s terminal part asks the block bind
  (`wLift (jcBindBlockOC ..)`, `jcContextOC`) on the run transcript whenever the tower decodes and the cap holds (every
  accepted block run), charged as the pass's `bV` queries; misses only through PredW or a collision. The block side
  is option (a) by construction (`Rb` is `vOCS`).

### Item 3 (hpar / hfit at every oracle): analysis, not started in Lean

Existing pieces: `BatHd.blkS_bSh` (every decoded block's projected ops are `bb.ops 23` with `BShJ bb`, at every
oracle), `CBHdrJ.bOk_J`, `CBHdr.run_stpOK` / `hdr_stpOK`, and on traces `SWOpsOS.hopsO_SdSE` + `CBOut.out_parse_eq`.
Plan: the at-every-oracle twin of `hopsO_SdSE`'s split (`ropsS = P0ops ++ bs.flatMap (BSh.ops 23)`, `sqN P0ops = cIn`,
`|bs| ≤ 26`, `BsJ bs`) by a loop invariant over `spLoopF` with `blkS_bSh`, then `out_parse_eq` for OUT-C's tail
(`708 ≤ 822` unit squeezes when `|bs| < 26`, the `gO` unit runs when `|bs| = 26`). hfit from `w0S_fit`'s pieces.

## Plan for the next session

1. Item 3: `hpar` / `hfit` for the run record at every oracle (the at-every-oracle split of `ropsS` via `spLoopF` +
   `BatHd.blkS_bSh`, then `CBHdr.run_stpOK` / `CBOut.out_parse_eq`); the tower records' `hpar` / `hfit` at the tower
   rule (the records are `BatRecJ.frT_rec`'s `towStps` on acceptance; off acceptance check whether a refused rung's
   prefix still parses, else FINDING and count).
2. The IO twin window (J7c's `SWIoS.hcIO_SS4` is GATED at sj7c-g39, commit 248b407c2): build `.inr (k, .io)` with
   `IsBUWinRB … 1 (fun _ => sqAt U (ioSqS …) …)`, inputs `ioSqS_rbr`, `ioSqS_stab`, `defJ4_win`.
3. `GdLen`, `MsgIn` at S; the block reader `childXH` and block `hF` on `LaterFactsESG` (reading `(b4SSw .. k).A`'s
   log, per the anc1 answer); confirm the shared `TS` with J7b; then "J7 HCFIRST AT S READY"; J7b's six block window
   fields and the block D fields.

## Session 42

Merged: `claude/seal-j7c` @ `3a2fb68e0` (contains `claude/seal-red` @ `682efe31f`: PredWR, RootFS, CenFjSubSP,
CenFirstASG; `claude/seal-j7b` @ `82d7ceda0`: SBVl; `claude/seal-j8` @ `0dc6c1758`: FreshStepJ, FreshStartJ; J7c's
SWIo4/SWIoS (`hcIO_SS4`, gated sj7c-g39), SWLkG, SWSdS). Clean merge. The main line: nothing new.

| Commit | Files | Gate | Gate output SHA-256 |
|---|---|---|---|
| `f6673fe2f` | `JRunSoundClosure/RDPa.lean` | sj7-g90 PASSED (AXIOMS OK, 1,974 modules in scope; NONVACUITY OK 1,239) | `d5f2ac24b3477ea9aad68fc02e4131018c340897efb161790c8191729dbd335c` |
| `ce1e96535` | root import of RDPa | built in sj7-g91 | |
| `76eb04902` | `JRunSoundClosure/BatIo.lean` | sj7-g91 PASSED (AXIOMS OK, 1,975 modules in scope; NONVACUITY OK 1,240; also built RDPa root `ce1e96535`) | `c6521f9bfc6f8251b9bc75669d5e5abe6a91094215988fa66c58db7ffe74a542` |
| `7265c74f8` | root import of BatIo | builds in the next gate | |

### Item 3, part 1 DONE: `hpar` for the run record at every oracle (`RDPa`, gated sj7-g90). NO FINDING.

* **`runParseJ`** (pure lists): `P0` (`cIn` squeezes) ++ at most 26 blocks of J's shape ++ a tail with `≤ 822`
  squeezes (`≤ gO` when all 26 are present) parses exactly under `wRunJ cIn (gO units ++ tl)`. Fewer than 26 blocks:
  the tail sits in the next block's 822 unit runs (`hdr_stpOK`, `bOk_J`; with no block, `P0 ++ tail` sits in block 0's
  `cIn + 822` units); 26 blocks: `CBOut.out_parse_eq`.
* **`RopsF`**, **`vSingOCF_ropsF`**, **`vOCJsTG_ropsF`**, **`vOCS_ropsF`**: at every oracle the pass's final operations
  are `[]` with no OUT-C decode (IN-C absent or refused: `inPre`'s default), or `P0 ++ bs.flatMap (BSh.ops 23)` with
  `sqN P0 = inSq` (`SBHs2.hinS`, no acceptance used), `|bs| ≤ 26`, `BsJ bs` (`BatHd.spLoopF_hdF` + `blkS_bSh`: an
  undecoded frame adds nothing, so decoded blocks fill the first slots whatever their indices).
* **`decOutS_sq`**: every value of S's OUT-C decoder has exactly `708` OUT-C squeezes, from the decoded core's shape
  (`rt_decodeStage_spec`, `jso_slots_sq`, `InCnt.jcPartSq`, `pO_eqG`, `PfVS.pOS_sq`). **`opsE_formS`**, **`hpar_S`**:
  the extended record `opsE` (= `ropsS (outE ..)`, the run chain's ops at `vOCSE` / `vOCSE2`) parses exactly under
  `WfS (jIncPart (pDS cfg)).sq gO kr m2 wB lat` at `offS kO .. cfg.key` (`= 0` by `hkey`), for every `gO ≥ 708`.

### Item 2 DONE: the IO twin window (`BatIo`)

* **`wIO1 sxs`** (`bUWd`, one family, the schedule at `hdrLen + posH + 1`, error `scEps 1`), **`wIO1_is`**,
  **`wIO1_ok`** (`WinOK` from `Rbr ∧ e ≤ 1`, the window, the frozen-state stability; as `wDef_ok`).
* **`wIOS`** (block `k`'s IO window at `prMS`), **`hwIO_BJ`**: `SWIoS.hcIO_SS4`'s `hw` VERBATIM at
  `wdB gS (BatWB.gBJS .. (wIO := wIOS .. sx) ..) hi`, window `.inr (k, .io)`, `sk k := fun _ => sqSk (sx k)`,
  `εmax k := scEps 1` (cap: `WdRunJ.capIO_J`, `1·scEps 1 ≤ 2·uJ = εJ (.inr (k, .io))`).
* At S: **`ioSqS_win`** (`SWIo4.defJ4_win` at `prMS`, `jpos = 9`), **`ioSqS_stab0`** (`ioSqS_stab` at the window start,
  `posH = 10`), **`wIOS_ok`**: S's IO window at `sx k := ioSqS .. k.1 k.2` is `WinOK` (the `hBok` component for `.io`).
* Final instance: `wIO := wIOS cfg sJ Lq U Rw Ks hk' off o Wf hW hW64 Zh sH eI c fk Ap (fun k => ioSqS Lq cfg sJ U xJ RD
  hs hL k.1 k.2)` in `gBJSS`; `hcIO_SS4`'s `hw := hwIO_BJ ..`.

### Not done this session (status)

* Item 3 part 2, `hfit` at every oracle (the run record's ops fit `Lq`; then `opItems_fit` + `noRk` give
  `NIt.Fits (fun _ => false)`): not started in Lean. Pieces: header `clsHdrOps_fit` (+ `hhf`), `jBindOps`, IN-C
  (`rt_stagePre` fits + `mStps_fit` + `pcsStps_fit`, vector lengths from the JInSeg's CoreShape), blocks (re-run
  `blkS_bSh`'s proof with `jDecode_spec`'s CoreShape: `jRootOps_fit`, `stFullOps_fit`, `mStps_fit`, `jTowerOps_fit` at
  `|va| = 111`, `|vh| = 45`), OUT-C (as IN-C, from `rt_decodeStage_spec`'s shape). Expected NO finding (every length is
  fixed by the decoders' shapes). The tower records' `hpar`/`hfit` at the tower rule also remain.
* Items 3 (GdLen, MsgIn), 4 (block reader / block hF on `LaterFactsESG`), 5 (READY post; J7b's block window and D
  fields): not started.

## Plan for the next session

1. `hfit` at every oracle for the run record (`RDPb`: a loop lemma "every recorded op satisfies P" over `spLoopF`, then
   `vSingOCF`/`vOCJsTG`/`vOCS`, then the per-segment fits above); then the tower records' `hpar`/`hfit` at the tower
   rule (records are `towStps` on acceptance; off acceptance check whether a refused rung's prefix parses, else
   FINDING).
2. `GdLen`, `MsgIn` at S from `hdwF` / `hdBF`.
3. The block reader `childXH` and block `hF` on `LaterFactsESG` (log of `(b4SSw .. k).A`).
4. "J7 HCFIRST AT S READY"; J7b's six block window fields and block D fields.

## Session 43

Merged: `claude/seal-j7b` @ `cfbe385f5` (SBHrC, SBXr, SBRz/SBXz, SBRb; contains `claude/seal-red` @ `f2b116903`
NoTrG/NoTrK/NoTrS and `claude/seal-j8` @ `893661352` FreshSlotJ), then `claude/seal-j7c` @ `af6fc9afd` (SWDryO, SWDry,
WinSGnI, gated sj7c-g42; red's NoTrP). Clean merges. The main line: nothing new.

| Commit | Files | Gate | Gate output SHA-256 |
|---|---|---|---|
| `94f674fcb` | `JRunSoundClosure/RDPb.lean` | sj7-g92 PASSED (AXIOMS OK, 1,990 modules in scope; NONVACUITY OK 1,255; also built BatIo root `7265c74f8`) | `8c71a48cc9c801fab77eedd93d6c7fcb742e2f1d3d0298d122f0f233c696849c` |
| `06f5970a3` | root import of RDPb | builds in the next gate | |

### Coordinator rulings M2-M4 (15:29:50Z) acknowledged (posted 15:32Z)

* M3: `BatIo.hwIO_BJ` and `BatWB.gBJS` are generic in `gS`; the final family is stated at `gS := SWDry.gSS gc`.
* M4: `hcFirst` will conclude `Xw (.inr (k, .first))` = `SWDry.XwFin`'s `xFS` at BatPin's objects (`AfS Lq cfg sJ0 d0 o0
  (aProj s0 A)`, `rAS`, `rHS`, `VfS`, `absOfS`, tags `(cfg.pubAt sJ0).tags`), `P0 = aProj s0 A`.
* M2: re-check `hwIO_BJ` against the restated (prefix) `hcIO_SS4` when the IN-C/IO lane posts it.

### Item 1, run record DONE: `hfit` at every oracle (`RDPb`, gated sj7-g92). NO FINDING.

* **`rtPart_fitD`** (generic): a run part's operations fit `Lq ≥ 2^20` when the part before `M` fits and every absorbed
  vector has at most `2^15` words; no acceptance used.
* **`rdCloses_vec`**, **`decodeStage_vec`**, **`headD_vec`**: every close `decodeStage` returns has its `Dim`'s vector
  length (`Block.rdHiding_ok`); the endpoint opening `closes.headD ozk0` then has vectors of at most `2^15` words.
* **`spLoopF_fitP`**, **`vSingOCF_fitP`**, **`vOCJsTG_fitP`**: every op of the pass's record satisfies a predicate when
  the header, `bind_root`, every decoded IN-C segment's ops and every decoded frame's block computation do.
* At S: **`inS_fit`** (JInSeg's core shape, `icsDS`'s slot bounds, the endpoint close at `shdP_epDim` = 512 words via
  `HcanS`'s decode path), **`blkS_fit`** (`jDecFrame_core`, `jPkR_geomL`, `jPkR_maskVec`, source values 111/45 via
  `jcSrcOC_len`), **`outS_fit`** (`decodeJointOut_spec`, `jcspo_dec_shape` at `gOut`, `rc_outcBounds`; OUT-C has no
  close), **`vOCS_fit`**, **`opsE_fitS`**, **`hfit_SR`**: every item of `SWPassE.opsE` (the run chain's ops at
  `vOCSE` / `vOCSE2`) is `NIt.Fits (fun _ => false) Lq (.std key it)`, every key, input and oracle.
* Premises: `hL20`, `hL64`, `hd0` (met by `SBHs2.d0F`), `hhf` (met at S's pinned header by `FarDepSJ.hhf_of_pinS`).
  Constant unchanged. With `RDPa.hpar_S` this closes RepSRoot's `(hpar, hfit)` for the run record.

### Not done this session (status)

* Item 1, tower records: `hpar` / `hfit` at the tower rule for `out.2.getD k []`. Not started in Lean. Plan: a
  RecB-style twin of `RDTw` ("every recorded op satisfies `P`": `RecF A P := ∀ G, ∀ op ∈ (A.run G).2, P op`, with the
  same combinators `wRet/wLift/wBind/wOBind/wOGuard/wOps`), primitives per absorb site (TwPrim `jcAbOCT` fold rounds
  `2` Fp2, draws labels; TwRung base: `p.msg`/`p.pads` absorbed only after `wOGuard (p.msg.length = s.width ∧
  p.pads.length = s.pads)`; later/first start ops from public geometry and digests). Expected NO finding for `hfit`
  (each absorbed vector's length is guarded before it is recorded); `hpar` at the tower rule needs the refused-rung
  prefix check (see session 41 plan).
* Items 2 (GdLen, MsgIn at S), 3 (block reader `childXH` / block `hF` on `LaterFactsESG`), 4 (READY post; J7b's six
  block window fields and block D fields): not started. All must be stated at the FINAL instance (vOCSE2, ApSE2,
  aProj s0 A) per the 15:29Z general rule.

## Plan for the next session

1. Tower records' `hfit` (RecF twin of RDTw) and `hpar` at the tower rule; FINDING if a refused rung's prefix does not
   parse.
2. `GdLen`, `MsgIn` at S (final instance) from `hdwF` / `hdBF`.
3. The block reader `childXH` and block `hF` on `LaterFactsESG` (log of `(b4SSw .. k).A`).
4. "J7 HCFIRST AT S READY" (concluding at XwFin's xFS, M4; gS := SWDry.gSS gc, M3); J7b's six block window fields and
   block D fields; re-check `hwIO_BJ` against the restated `hcIO_SS4` (M2).

## Session 44

Merged: `claude/seal-j7c` @ `5f8aa3e09` (J7c's SWIoP sj7c-g44 and record s17; J7b's SBNs sj7b-g41; J8's FreshOpenJ,
FreshIncJ, FreshIncSJ sj8-g111, FreshBlkSlotJ sj8-g112), `claude/seal-j7b` @ `bb008749b` (SBPw, PredWR', sj7b-g42; only
the root-import lines conflicted, both sides kept, no duplicates), `claude/seal-red` @ `911a79186` (NoTrW, NoTrF,
sred-g95). `claude/seal-j8`: already contained. The main line: nothing new.

| Commit | Files | Gate | Gate output SHA-256 |
|---|---|---|---|
| `c2fd56934` | `JRunSoundClosure/BatGL.lean` | sj7-g93 PASSED (AXIOMS OK, 2,000 modules in scope; NONVACUITY OK; also built RDPb root `06f5970a3`) | `b4b110a10029e858dde7fa05771694cce69695bf2f2c37f0ea0bad5c9a6fbed1` |
| `4fcd9f677` | root import of BatGL | built in sj7-g94 | |
| `e2986696b` | `JRunSoundClosure/BatHcS.lean` | sj7-g94 PASSED (AXIOMS OK, 2,001 modules in scope; NONVACUITY OK) | `0d0d3d789c6df6366238fc6fba93aeddfc724f40cb23299721c730d059915c6d` |
| `c45d69ced` | root import of BatHcS | builds in the next gate | |

### Item 1 DONE: `GdLen` and `MsgIn` from the per-oracle data (`BatGL`, gated sj7-g93). NO FINDING.

* Generic: **`gd_take`** (the window guard `∃ τ1, Forall₂ (RlE (RlF kS)) τ1 (τ.take s)` on a forest reading whose
  heads start with `nHeads kS 0 Z`, `s ≤ |stpsOps Z|`), **`take_tr`**, **`len_aT`** (`towPre` + the target absorb = 10
  operations), **`gdLen_of`**: `GdLen` at `a₁ = i0J pr o`, `aT = 10`, `a₃ = 9 + n2J P o + wB`, `kT = some K_open`, any
  `sEnt ≤ 10`, from the bind heads at a whole-step parse `Z` (BatZB's inputs) and the `.first` heads
  `nHeads (some K_open) 0 (towStps … tgt pt gens) ++ rT` with `wB = 1 + 2·|gens|`.
* **`msgIn_of_fst`** (a projection of `FstBatS`) and **`gdLen_of_fst`** (at `sEnt ≤ 10`, `kT = some P.kOpen`): from
  `BatSF.FstBatS` (`hcFirst_fldSGS`'s `hBatData`). The `TowVR lrV2` triple comes from the acceptance
  (`BatRA.jAccWG_tvR`, `BatRA.win_execFR`), `|gens| = |cols|` from `BatST.oldColsR_length` and `|pos| = |cols|`;
  `FstBatS`'s `TowHd` at that triple gives the `.first` heads. Every object S's (`TowVR lrV2`, `firstBlockR lrV2`).
* Consequence: at the final instance `hgl` and `hmsg` are no longer independent premises; they follow from
  `hBatData` (whose satisfiability at S is the remaining FstBatS discharge).

### Item 2 (part): `hcFirst` at S without `hgl` / `hmsg` (`BatHcS`, gated sj7-g94)

* **`hcFirst_SGL`**: `BatSS.hcFirst_fldSGS` with `hgl` and `hmsg` removed (supplied by `gdLen_of_fst` /
  `msgIn_of_fst` from `hBatData`), the bind window fixed to `.inr (k, .bind)`, plus `hsE : sEnt ≤ 10`,
  `hkT : kT = some P.kOpen`. Conclusion unchanged (`evWin … (.inr (k, .first)) G ∨ X0 G`, X0 free).
* NOT YET "READY" (M4): the conclusion still has a free `X0`; M4 needs `X0 := xFS` at BatPin's objects, which needs
  `FstBatS`'s `¬ EvFirstAHS` conjunct at `(b4SSw .. k).A` to be `xFS`'s at `AfS … (aProj s0 A) k`, `rAS`, `VfS`
  (value equations of the instance), and `FstBatS`'s run conjuncts at S on accepted runs. Remaining premises of
  `hcFirst_SGL` with an existing discharge at S: `hwT`/`hwB` (`BatHdS.hwT_F`/`hwB_F`), `hshT`/`hshB`
  (`BatHdS.hshT_F`/`hshB_S`), `hbh` (`BatGd.bindHdZ_SA`), `hwin` (`CBFor2.chsW_hwin`), `hn'` (`BatSI.hn'_S`),
  `hcode` (`BatSI.hcodeS`), `htie` (`BatSI.htieS`); open: `hBatData` (FstBatS's run conjuncts at S).

### Item 5 (M2 re-check, generic part): NO FINDING

J7c's `SWIoP.cbIO_coverG4P` (sj7c-g44) has a `hw` premise textually identical to `SWIo4.cbIO_coverG4`'s (whitespace-
normalized comparison), so `BatIo.hwIO_BJ` still fits. The ApSE2 twin of `hcIO_SS4` is not posted yet; re-check then.

### Not done this session (status)

* Item 2 remainder: `FstBatS` at S on accepted runs (run header `o := RDRc.oRC …`, `runC_S` gives most value
  conjuncts; `hTow` at S needs the leaf-rule twin of `BatRecT.towHd_term` at `TowVR lrV2`), then the M4 alignment of
  `¬ EvFirstAHS` with `xFS`; then post "J7 HCFIRST AT S READY".
* Items 3 (block reader `childXH`, block `hF` on `LaterFactsESG`) and 4 (J7b's six block window fields, block D
  fields): not started.

## Plan for the next session

1. `FstBatS` at S: per-block `o` from `RDRc.runC_S`; `hTow` via a `TowVR lrV2` twin of `BatRecT.towHd_term` (record =
   terminal twin's record, `RunPassJ.pass_blk`; `hok`/`hfit`/`hm` from `WinSWf.hok_S`/`hfit_S`/`hm_S`); the message
   conjuncts from the terminal part's run (`TermPos`); `¬ EvFirstAHS` from `¬ XwF X0` at `X0 := xFS …` after the
   value equations `(b4SSw .. k).A = AfS … k`, `firstVJS … = VfS … k`.
2. Instantiate `hcFirst_SGL` at the final instance (vOCSE2, ApSE2, aProj s0 A, gS := SWDry.gSS gc) and post READY.
3. Block reader `childXH` and block `hF` on `LaterFactsESG`; J7b's block window and D fields.
4. M2: re-check `hwIO_BJ` against the ApSE2 twin of `hcIO_SS4` when J7c posts it.

## Session 45

Merged: `claude/seal-red` @ `0736bc7e5` (NoTrD, CenFirstASE, RootPw sred-g96; NoTrJk, NoTrM sred-g97; it carries
`claude/seal-j7b` @ `f05646a4f`: SBXo sj7b-g43). Only the root-import lines conflicted; both sides kept, the duplicate
`SBPw` line dropped. The main line: nothing new. `claude/seal-j7c` (SWRtA/SWRtS/SWIoE sj7c-g45, SWVdE sj7c-g46) and
J7b's `SBUz`/`SBCz` (sj7b-g44) are NOT merged yet (posted after the session's merge; merge next session).

| Commit | Files | Gate | Gate output SHA-256 |
|---|---|---|---|
| `d8facb5c9` | `JRunSoundClosure/BatKP.lean`, `JRunSoundClosure/BatRecR.lean` | sj7-g95 PASSED (AXIOMS OK; NONVACUITY OK; also built BatHcS root `c45d69ced`) | `372694521333be1b48ead86831db85a60c48051b24cb00a954f8d67af3ffdb93` |
| `e22cba675` | root imports of BatKP, BatRecR | built in sj7-g96 | |
| `c9e9b5a4d` | `JRunSoundClosure/BatTwR.lean` | sj7-g96 PASSED (AXIOMS OK; NONVACUITY OK; also built root `e22cba675`) | `4c1b0d235148e644007debdcd6d9a1ed8b21b18ff5a4a6c4f034d8f27767193f` |
| `b32c03a35` | root import of BatTwR | builds in the next gate | |

### Item 1 DONE: `sEnt ≤ 10` and `kT = some P.kOpen` at S's values (`BatKP`, gated sj7-g95). NO FINDING.

At S, `P := BatSI.jSegS cfg.key kO n cnt m2 wB` with `kO := (cfg.pubAt sJ).blockKey`, `n := (cfg.pubAt sJ).nttLog`
(the block verifier's `K_open`, `RDRc.runC_S`); the `.first` window reads the tower root of `BatWX.stS`
(`BatTwS.hwT_BJS` at `cT := JRootT.tower`); the heads are `BatHdS.hdwF` at the same `kO`.
* **`towKey_S`** (`rfl`) and **`hkT_S`**: the root equation `hcT` at S's tower root FORCES `kT = some P.kOpen`.
* **`cfgKOpen_S`**: `(jpS cfg sJ k).cfg.kOpen = P.kOpen` (window key = heads key = verifier key).
* **`hsE_S`**: `HdShape hdwF .. 1 1`, `1 ≤ 10`, `1 < 10` (so `sEnt := 1`, also `hsT` at `aT = 10`).

### Item 2 (part): the leaf-rule twins of the tower record prefix (`BatRecR`, gated sj7-g95)

* **`frT_recR`** (twin of `BatRecJ.frT_recV` at `auLeaf lo.oc`, old columns `oldColsR lr`, via
  `SBAuS.auLeaf_authOC`, `oldColsA_eq`, `QLFirst.oldColsOC_run`); **`termT_towR`** (prefix for every `BatST.TowVR lr`
  triple; any terminal authenticator `au`; `hacc` at `firstBlockReplayR lr`); **`towHd_termR`** (`TowHd` at
  `rungHdG … k out`). No v1 object (`oldCols`, `jcAuthOC`, `firstBlockReplay`) in any premise or conclusion.

### Item 2 (part): `towHd_termR` at S's recording objects (`BatTwR`, gated sj7-g96)

* **`hF_S`** (`rfl`): `(firstOCTA lrV2OC (cfg.pubAt sJ)).repT = jcFirstReplayOCT (auLeaf lrV2OC.oc) tags P.G
  P.kOpen nttLog P.z` at `P := jSegS ..` (S's recording first rung IS the leaf-rule replay at `P`'s fields).
* **`towHd_termS`**: `towHd_termR` at `lo := lrV2OC`, `au := auLeaf lrV2OC.oc` (the authenticator of S's recording
  pass `vOCJsTG`, `BatOp`/`BatHd`), `F := firstOCTA lrV2OC (cfg.pubAt sJ)`, `cfg := jCfgV2 kO n`, `Rm := fun _ =>
  false`, with `hF`, `hkO`, `hGg`, `hzB`, `hfit` discharged (`hF_S`, `BatSG.jSegS_cfg`, `WinSWf.hfit_S` from `2^20 ≤
  Lq < 2^64`). Remaining premises (all run facts or S's window constants, none a conclusion): `hgate`, `hg`, `hok`,
  `hm`, `hrec0`, `hcap`, `hd`, `hd1`, `hr`, `haR`, `hhR`, `hsrc`, `hva`, `hvh`, `htM`, `hwT`, `hpk`, `hsq`, `hm2`,
  `hwB`, `hacc`.

### Item 5 (M2 re-check at J7c's `SWIoE.hcIO_SE`): NO FINDING (textual)

`SWIoE.hcIO_SE`'s `hw` premise is textually identical (whitespace-normalized) to `SWIoS.hcIO_SS4`'s, so
`BatIo.hwIO_BJ` still fits (it is generic in the window prover `Ap`, so it applies at `Ap := ApSE2`). Not yet
type-checked by an application at `hcIO_SE2F` (needs the j7c merge).

### Not done this session (status)

* Item 2 remainder: `hok`/`hm` at S's widths (`WinSWf.hok_S`/`hm_S`; `hkr` from `RDRn.rung_shapeR`, `|gens| ≤
  |cols|` from `BatST.oldColsR_length`; S's `cIn`, `gO`, `lat`, `mH` to read off the window family), `hacc` from S's
  acceptance (a `firstBlockReplayR lrV2` conjunct of `BatRA.win_execFR`), `hrec0` from `RunPassJ.pass_blk` at S's
  pass, then the remaining `FstBatS` conjuncts (message chain, bind heads, `¬ EvFirstAHS`).
* Items 3 (M4 alignment, READY post) and 4 (block window / D fields with `childXH`, `hF` as named parameters): not
  started. J7b posted "J7b CO READY" (sj7b-g44) this session.

## Plan for the next session

1. Merge `claude/seal-j7c` (sj7c-g45/g46) and `claude/seal-j7b` (sj7b-g44); type-check `BatIo.hwIO_BJ` against
   `SWIoE.hcIO_SE2F` (M2 final).
2. `hok`/`hm`/`hacc`/`hrec0` at S for `towHd_termS` (see status), giving `FstBatS`'s `hTow` at S on accepted runs.
3. `FstBatS`'s other run conjuncts at S (`RDRc.runC_S` header; message chain from `TermPos`; `¬ EvFirstAHS` from
   `¬ XwF X0` at `X0 := xFS`), then M4 and the READY post.
4. Block window / D fields (items 3-4 of the brief).

## Session 46

Merged: `claude/seal-j7c` @ `5549da23f` (SWRtA/SWRtS/SWIoE sj7c-g45, SWVdE sj7c-g46, record s18), `claude/seal-j7b` @
`e9769d365` (SBUz/SBCz sj7b-g44, SBSz sj7b-g45, SBLwG sj7b-g46; only the root-import lines conflicted, both sides kept, no
duplicates). `claude/seal-red`, `claude/seal-j8`: nothing new at session start. The main line: nothing new.

| Commit | Files | Gate | Gate output SHA-256 |
|---|---|---|---|
| `b8b9d1296` | `JRunSoundClosure/BatTwW.lean` | sj7-g97 PASSED (AXIOMS OK 2,017 modules / 62,072; NONVACUITY OK 1,284; also built root `b32c03a35` and the merged j7c/j7b files) | `06e5b7ac9bf5df343cc0e8be2c3e5dc32e1c089d006b2e6be1290a38dfc87435` |
| `ecdb35f7f` | root import of BatTwW | built in sj7-g99 | |
| (none) | first draft of BatIoF, BatXF | sj7-g98 FAILED (build: BatXF `maximum recursion depth` at a local notation nesting another notation; nothing committed) | `0d364086eb2878f6659687d910fbab31728fea38aaac2d1d9e42fb0847b6584c` |
| `cd52c5a50` | `JRunSoundClosure/BatIoF.lean`, `JRunSoundClosure/BatXF.lean` | sj7-g99 PASSED (AXIOMS OK 2,019 modules / 62,079; NONVACUITY OK 1,286; also built root `ecdb35f7f` BatTwW) | `9c5ac3fcb13512f8aa6f2cb42dede7202aa4fd9e41479049cda207d376cb3a56` |
| `b8df2e158` | root imports of BatIoF, BatXF | builds in the next gate | |

### Item 1 DONE: `towHd_termS` at S's rule with `hok`, `hm`, `hacc` discharged (`BatTwW`, gated sj7-g97). NO FINDING.

* **`hacc_S`**: the leaf-rule replay at `cxJ` accepts on the RECORDED bind's draws `r.2.2`, from the block's tower
  verifier acceptance `hv` (`towerVerifyG … (firstBlockR lrV2 …)`) by `BatRA.acc_of_tvR` and the recorded bind `hr`
  (`TermPrim.jcBindBlockOC_run`: the recorded bind IS the verifier's bind).
* **`hkr_S`**: an accepting replay has `PS.G.k` fold rounds (`BatRA.firstBlockReplayR_eq_some_iff`); so `hkr` needs
  no `RDRn.rung_shapeR` (no decode/verify pair beyond `hv`).
* **`towHd_termSW`**: `BatTwR.towHd_termS` at `Wf := WfS cIn gO PS.G.k m2 wB lat`, `off := offS PS.kOpen cIn gO`,
  `mH := BatHdS.mHS PS`, with `hok` (`WinSWf.hok_S`; `0 < m2` from `hm2` by `idxCnt_pos` at `275` checks, `0 < wB`
  from `hwB`), `hm` (`WinSWf.hm_S`; `|gens| ≤ |cols|` from `BatST.oldColsR_length`) and `hacc` discharged. New
  premises: `h64` (rule constants fit `UInt64`) and the block's tower acceptance (`lc`, `expand`, `bytes`, `t'`,
  `hdec`, `hv`; from `JAccWG` by `BatRA.jAccWG_tvR`). Remaining: `hgate`, `hg`, `hrec0`, `hcap`, `hd`, `hd1`, `hr`,
  `haR`, `hhR`, `hsrc`, `hva`, `hvh`, `htM`, `hwT`, `hpk`, `hsq`, `hm2`, `hwB` (run facts of block `k`).
* Note for the dry run: the bundle rule's `kr` must be instantiated at `PS.G.k`.

### Item 3 (M4) DONE in final shape: `hcFirst_SX` (`BatXF`, sj7-g99). NO FINDING.

* **`nEvF_S`**: `¬ SWSdS.xFS … k G` (at BatPin's objects: `AfS … P0`, `rAS`, `rHS`, `VfS`, `absOfS`, `GfS` lanes,
  `hLaS`/`hLhS`) IS `FstBatS`'s side conjunct `¬ EvFirstAHS …` at block `k`'s prover `Ab`, `PS`, `laterV2`,
  `RDRc.expS`, given `Ab = AfS … k` (at S `SBLs.b4SSw_hbiA`, `rfl` at `decOut := decOutS`).
* **`hcFirst_SX`**: `BatHcS.hcFirst_SGL` at `P` with `hP : P = PS`, `domain := cfg.domain`, `tags := (cfg.pubAt sJ).tags`,
  `X0 := xFS … (AfS … (aProj s0 A)) … k` (= `SWDry.XwFin (.inr (k, .first))` by `SWXw.XwS_first`, `rfl`), with
  `hBatData` replaced by the weaker `hBatX`, which RECEIVES `¬ XwF … (fun _ => False)` and the side conjunct as
  hypotheses. What remains of `hBatX` is `FstBatS`'s run conjuncts only.
* Premises (classified): discharged at S by gated lemmas: `hkeyP` (`rfl`), `hbA` (`b4SSw_hbiA`), `hsE`/`hkT`
  (`BatKP.hsE_S`/`hkT_S`), `hwT`/`hwB` (`BatHdS.hwT_F`/`hwB_F`), `hshT`/`hshB` (`BatHdS.hshT_F`/`hshB_S`), `hbh`
  (`BatGd.bindHdZ_SA`), `hwin` (`CBFor2.chsW_hwin`), `hn'` (`BatSI.hn'_S`), `hcode` (`BatSI.hcodeS`), `htie`
  (`BatSI.htieS`), `hn`/`hnQ`/`hle` (S's geometry); OPEN: `hBatX` (FstBatS's run conjuncts on accepted runs; `hTow`
  via `BatTwW.towHd_termSW`, which still needs `hrec0` from `RunPassJ.pass_blk` and the header identification).

### Item 4 (M2) DONE at type level: `hw_SE2F` (`BatIoF`, sj7-g99). NO FINDING.

`SWIoE.hcIO_SE2F`'s premise `hw`, copied verbatim, at `Wd := wdB gS (gBJS … (wIOS … sx) gT) hi`, `sx k := ioSqS … k`,
`Ap := ApSE2 …`, `fk k := fOutT o0 k`, `sk k := fun _ => sqSk (sx k)`, `εmax k := scEps 1`, is proved by
`BatIo.hwIO_BJ` (only premise `hc`, the IO root's start message).

### Hazard found (for the lane rules)

A `local notation` (here `PS`, under `quotPrecheck false`) used inside a `variable` command elaborates its free
identifiers to `sorry` SILENTLY (no error, only "declaration uses `sorry`"); the same notation in theorem binders is
fine. Expand such notations by hand in `variable` lines. (Caught in BatXF's draft; nothing gated was affected: the
axiom gate refuses `sorryAx`.) Second hazard: a `local notation` whose right side uses another local notation (`jI`
containing `(PS)`) passed the single-file check but failed `lake build` with `maximum recursion depth` at the notation
command (sj7-g98); keep the outer notation free of inner notations (BatXF now takes `P` with `hP : P = PS`).

### Not done this session (status)

* `hBatX` at S (FstBatS's run conjuncts on accepted runs): `hrec0` from `RunPassJ.pass_blk` (its `[]` branch must be
  excluded by the pass reaching block `k`), the header identification (`haR` … `htM`) of the recording pass against
  the run header `o`, the bind heads at `Z`, the message chain. Not started in Lean.
* Item 5 (J7b's block window fields and block D fields with `SBLwG.tsFrozenG_oRd` / `hcLater_jBSPG` at the block
  anchor reader): not started.

## Plan for the next session

1. `hrec0` at S: `RunPassJ.pass_blk` at S's recording pass, excluding the `[]` branch on accepted runs; then the
   header identification, giving `hTow` of `FstBatS` at S via `BatTwW.towHd_termSW`.
2. The other run conjuncts of `FstBatS` at S (run header `o`, bind heads at `Z`, message chain); then post "J7 HCFIRST
   AT S READY" with `hcFirst_SX`.
3. Block window / D fields with J7b's `SBLwG` at the block anchor reader.

## Session 47

Merged: `claude/seal-j7c` @ `052f6e2e3` (SWVdF sj7c-g47, SWTwA/SWTwB/SWTwS sj7c-g48, record s19), `claude/seal-j7b` @
`a4f808112` (SBWz sj7b-g47, record s22, its j8 merges; only the root-import lines conflicted, both sides kept, two
duplicate lines dropped), `claude/seal-j8` @ `a24c47eee` (FreshKeyJ/FreshKeyPJ/FreshTowerJ/FreshBlkJ sj8-g113,
FreshPinsJ sj8-g114, SiteTailJ sj8-g115). `claude/seal-red`, the main line: nothing new.

| Commit | Files | Gate | Gate output SHA-256 |
|---|---|---|---|
| `e3d0954bc` | `JRunSoundClosure/BatPb.lean`, `JRunSoundClosure/BatPbS.lean` | sj7-g100 PASSED (2,116 source modules built; AXIOMS OK, 2,034 modules in scope; NONVACUITY OK; also built root `b8df2e158` BatIoF/BatXF and the merged j7c/j7b/j8 files) | `b01ddfd02f8090657cfe329df2a728eacb97df2c103b2625c07d7f974b632400` |
| `78d08b1fd` | root imports of BatPb, BatPbS | builds in the next gate | |

### Item 1 (part): `hrec0` at S on gated runs (`BatPb`, `BatPbS`, sj7-g100). NO FINDING.

* **`BatPb.pass_blkO`**: `RunPassJ.pass_blk` with the `[]` branch strengthened: block `k`'s record is `[]` only where
  block `k`'s `JOut` in the pass output is the default `o0` (IN prefix failed, segment missing, frame undecoded).
* **`BatPb.pass_blkG`**: under `RungGJ.GateR R kR J nB lo hi o0 k (pass run)` with `0 < lo k` and `o0.1.1 = []`, the
  `[]` branch is excluded (the gate's lower bound reads block `k`'s `JOut`): block `k` decoded `fr`, `JOut_k =
  ((opsK ++ jStageOps k _, fr.2), fr.1)`, per-block ops `= opsK ++ stage ++ preOps ++ tower ops`, record `=
  ((termOCT k fr sc tM).run G).2`, `Fa … (tM, …)`, `Sub`. Gate's `NBo`/cap conjuncts are `pass_blk`'s `hNB`/`hpk`.
* **`BatPbS.hIn_S`** (`pass_blk`'s `hIn` at S from `jcInC_countL` at `icsDS`), **`firstOCTA_pub`** (`rfl`: the
  recording first rung does not read the statement), **`termPS`** (S's terminal part at `nBS cfg sJ`),
  **`rec0_S`** (at `vOCS … b`), **`rec0_SE2`** (at the final pass `vOCSE2 …`; `outE` keeps `.1.1`, `.1.2.1`, `.2`).
  `rec0_S*`'s third conjunct IS `BatTwW.towHd_termSW`'s `hrec0` at `nBT := nBS cfg sJ`; its first conjunct gives the
  block prover's output (`b4SSw_run`: `fOutT o0 k (vOCS ..)` = `JOut_k`), so `haR`/`hhR` hold by `rfl` for a header
  `o` whose `jo` is the prover's output (`RDRc.oRC`).
* At S, `o0.1.1 = []` is `runC_S`'s `h0`; `0 < lo k` holds at `lo := loGS = hdrLenS` (`hdrLenS k ≥ 1`).

### Not done this session (status)

* **`hgate` at S on accepted runs** (needed: off the gate the `.first` heads `hdwF` are `[]` and `TowHd` fails): route
  `SBGateS.gateR_of_traceG` at S, which needs `PassRepG` at blocks `j ≤ k`. Its first clause (block `j`'s `JOut`) is
  `SBRep.pass_replaysG` (at S: `SBHBr.replaysS`' premises); its SECOND clause (block `j`'s per-block operations
  `= preOpsG (j+1)`) has no lemma yet: a twin `pass_opsG` from `RunPassJ.out_lists` (ops = loop at `j+1`) and
  `SBRep.jcLoop_tracePG` through the IN prefix (as `jcRep_runPG`). Then S's `hfitB`, `hdefA`/`hdefH`, `hdecS`, `hnB`
  (`nBS = jBlkLen`, equality), and a `JTraceG` on accepted runs.
* `hg` (the head-count prefix), `hcap`, `hd`/`hd1`, `hr`, `hsrc`/`hva`/`hvh` (the pass's source `sc` against the
  acceptance's claims), `htM` (from `rec0_S`'s `Fa`), then `FstBatS`'s other run conjuncts (bind heads at `Z`, message
  chain). Item 2 (READY post) and item 3 (J7b's block window / D fields with `SBLwG`): not started.

### Coordinator scope change and pin (acknowledged)

Item 3 (J7b's block window / D fields) moved to J7c. J7's scope: `hBatX`, "J7 HCFIRST AT S READY", the `gS`/`gB`/`chs`
pins and `hcIO_SE2F`'s window inputs via `BatIo` (J7c's punch list `SWDry2.dry2_badSUV`: O's `cR`..`hcovL`, `hcFirst`,
`gS gB chs`, `hgI`..`hgK`, `hcIO_SE2F`'s `o Zh sH eI sk emax hoff hWr hw hok`). PIN: `WfS cIn gO kr m2 wB lat` at S
with `kr = 7`, `m2 = 69`, `wB = 551`, `lat = SWTwB.rsLat laterV2` (`SWTwS.rsS_tw`). `BatTwW.towHd_termSW` takes `kr :=
(PS).G.k`, so its instantiation needs `(PS).G.k = 7` (not in `BatPin.gfS_nums`; add it) and `idxCnt 275 275 = 69`.

## Plan for the next session

1. `pass_opsG` (PassRepG's second clause) generic, then `PassRepG` at S from `replaysS`' discharges and `hgate` at S
   via `gateR_of_traceG` at `lo := loGS`, `hi := hiGS`, `nB := nBS`.
2. Header identification for `towHd_termSW` from `rec0_SE2` + `runC_S` (`htM` from `Fa`; `hva`/`hvh`/`hsrc` from the
   pass's source computation vs the acceptance's claims; `hd`/`hr` from the terminal part's run).
3. `FstBatS`'s remaining conjuncts at the PIN; READY post; then the `gS`/`gB`/`chs` pins and `hcIO_SE2F`'s inputs.

## Session 48

Merged: `claude/seal-red` @ `c8b761189` (which carries `claude/seal-j7c` @ `378f8277b`: SWDryW/SWCenZ/SWDry2 sj7c-g49;
`claude/seal-j7b` @ `bccfea662`; `claude/seal-j8` @ `95e9447f5`: SiteKeyJ/SiteStateJ sj8-g116; RedKW/RedKT/CenZS
sred-g99). No conflict. The main line: nothing new.

| Commit | Files | Gate | Gate output SHA-256 |
|---|---|---|---|
| `aa0495460` | `JRunSoundClosure/BatPo.lean`, `JRunSoundClosure/BatGtS.lean` | sj7-g101 PASSED (2,130 source modules; AXIOMS OK, 2,048 in scope; NONVACUITY OK; also built root `78d08b1fd` BatPb/BatPbS) | `629c03ae8a25d11f3aa17bb5940c67ed0e81ba8247845bc46652925a005ade45` |
| `ac59302d4` | root imports of BatPo, BatGtS | built in sj7-g102 | |
| `348dfcdde` | `JRunSoundClosure/BatHdI.lean` | sj7-g102 PASSED (2,131 source modules; AXIOMS OK, 2,049 in scope; NONVACUITY OK 1,314) | `67f88933fcb288f02c882a8d5f48bccdc3b697f32cbd10382638c7cfa0cd7c0e` |
| `c15616136` | root import of BatHdI | builds in sj7-g103 | |
| `3c0f914e2` | `JRunSoundClosure/BatPr.lean` | sj7-g103 PASSED (2,132 source modules; AXIOMS OK, 2,050 in scope; NONVACUITY OK 1,315) | `36d2d790d20bf4a9ff6a93bbbdddc8c262ee3e7a2e2b6e76206f89f06e241ed7` |
| `05714a5ad` | root import of BatPr | builds in the next gate | |

### Item 1 DONE: `hgate` at S on every trace (`BatPo`, `BatGtS`, sj7-g101). NO FINDING.

* **`BatPo.pass_opsG`** (generic): `PassRepG`'s second clause, block `j`'s per-block operations in the recording pass
  `vOCJsTG` are `preOpsG … (j + 1)` (`RunPassJ.out_lists`, then `inPre_runT` (the IN prefix on a trace) and
  `inPreLoop_runG`); premises exactly `SBRep.pass_replaysG`'s. **`passRep_ofG`**: `PassRepG` at every block.
* **`BatGtS.gate_S`**: `GateR Rk kR (jpS cfg sJ) (nBS cfg sJ) (loGS cfg sJ) (hiGS cfg sJ) o0 k (vOCS .. (P.run G))` for
  every trace `T : TrGS ..` (S's families at the prover's statement, = `SBHBr.replaysS`'s), any `Rk` false everywhere,
  any `kR` (`SBGateS.gateR_of_traceG`; `loJ = loGS`, `hiJ = hiGS` by `rtSJ_hdrLen`). **`gate_SE2`** at the final pass
  `vOCSE2`; **`rec0_SE2T`**: `BatPbS.rec0_SE2` with the gate discharged.

### Item 2 (part): header identification (`BatHdI` sj7-g102, `BatPr` sj7-g103). NO FINDING.

* **`BatHdI.hlen_S`**, **`sum156_S`**, **`hcap_S`** (`towHd_termSW`'s `hcap`: `156 ≤ nBS k = 1551`), **`htM_S`**
  (`htM` from `rec0`'s `Fa` and `BatOp.vSJ_recS`), **`rec0Hdr_SE2`** (`hrec0`, `hcap`, `htM` at the final pass at one
  decomposition). Extra premise `hd0` (the default source has 111 / 45 values, as `RDRc.runC_S`).
* **`BatPr.pass_recG`** (generic) / **`recT_S`**, **`recT_SE2`**: the pass's record at block `k` IS the terminal part's
  at the TRACE's block run `Bk := T.blk k`: `((termPS .. k Bk.fr Bk.sc Bk.tM).run G).2` (`out_lists`' record clause,
  `rec_dec`, `blkT_snd`, `jcSrcRepsG`, `jc_tMG`). So `hrec0` holds at `fr := Bk.fr`, `sc := Bk.sc`, `tM := Bk.tM`, and
  `hsrc` / `hva` / `hvh` become statements about the accepted stage `Bk`.

### Not done this session (status)

* `hsrc` / `hva` / `hvh` at `sc := Bk.sc` against `RDRc.runC_S`'s header `oRC (A.run G) acc ..`: plan, all pieces
  exist: (a) `blockRun_srcG` (drafted and single-file checked, sj7-c114; not yet in `formal/`), twin of `SBTrace.blockRun_scG` also returning `(J k).srcEval Bk.acc.claims.a
  Bk.acc.claims.h logup = some Bk.sc.1` (same proof, keep `hev`); (b) `acc_traceG`: a `JAccWG` at the block's `JOut`
  (`= ((preOpsG k ++ stage, Bk.fr.2), Bk.fr.1)` by `PassRepG`) has `acc.claims.a/h = Bk.acc.claims.a/h` (both are the
  same `slotsLoop` at `jBga`/`jHdr` of `absorbStage k (T.st k).1 = runOps newKeyed (preOpsG k ++ stage)` by
  `jst_opsG`; `blockRun_slotsG` + the `hbga`/`hH` lines of `SBBr.blockRun_jBlockVerifyG`); (c) at S, `hsrc` by `srcEval`
  determinism (`runC_S`'s `srcEval … = some sc`, `b4SSw_srcEval`), `hva`/`hvh` by `blockRun_scG`.
* `hd` / `hd1` / `hr` (the terminal part's tower decode and bind at `Bk`), `hg` (head-count prefix); then `FstBatS`'s
  remaining conjuncts, the READY post, the `gS`/`gB`/`chs` pins and `hcIO_SE2F`'s window inputs: not started.

## Plan for the next session

1. `blockRun_srcG`, `acc_traceG`, then `hsrc`/`hva`/`hvh` at S from `runC_S` + `recT_SE2`.
2. `hd`/`hd1`/`hr` at `Bk` (the trace's tower acceptance `Bk.htower` at `jBlockTowerG` decodes and binds), `hg`.
3. Assemble `towHd_termSW` at S (all premises), then `FstBatS`'s other conjuncts; READY post; item 4.

## Session 49

Merged: `claude/seal-red` @ `d1169cfd0` (RedSl, RedSt sred-g101), `claude/seal-j7c` @ `c11d6e64d` (SWDry3, SWOthP,
SWRepS sj7c-g51; carries `claude/seal-j7b` @ `6ea584e46`: SBPq, SBCz2, SBCoT, SBCzS), `claude/seal-j8` @ `5ec13058a`
(SiteAtJ sj8-g117). No conflict. The main line: nothing new.

| Commit | Files | Gate | Gate output SHA-256 |
|---|---|---|---|
| `eb2685fb6` | `JRunSoundClosure/BatSrcT.lean`, `JRunSoundClosure/BatSrcS.lean` | sj7-g104 PASSED (2,144 source modules; AXIOMS OK, 2,062 in scope; also built root `05714a5ad` BatPr) | `3cc8081ee3364ec7c686ca01ade921a33fdb837d67b5237e5c59c16d2cffe88c` |
| `4d004fd74` | root imports of BatSrcT, BatSrcS | built in sj7-g105 | |
| `d87b44e84` | `JRunSoundClosure/BatTwT.lean`, `JRunSoundClosure/BatTwH.lean` | sj7-g105 PASSED (2,146 source modules; AXIOMS OK, 2,064 in scope; NONVACUITY OK 1,329; also built root `4d004fd74`) | `852455f63f62a2bdcc0e62f1d7566fdf5c33774a0eca8ec88535d1cce78918c0` |
| `41b2ad0e1` | root imports of BatTwT, BatTwH | builds in the next gate | |

### Item 1 DONE: `hsrc` / `hva` / `hvh` / `haR` / `hhR` at S on every trace (`BatSrcT`, `BatSrcS`, sj7-g104). NO FINDING.

* **`BatSrcT.blockRun_srcG`** (the draft, gated): the accepted stage's `srcEval` value is `Bk.sc.1`.
* **`BatSrcT.acc_traceG`**: a `JAccWG` at an output whose core is `Bk.fr.1` and whose header operations replay to
  `R.absorbStage k tr` has `acc.claims.a/h = Bk.acc.claims.a/h` (same `slotsLoop` at the same `jBga` / `jHdr`;
  premises `hP`, `hsA`, `hsH`). **`hdr_traceG`**: `Bk.sc.1 = sc`, `Bk.sc.2.1 = acc.claims.a.map value`, `Bk.sc.2.2 =
  acc.claims.h.map value ++ [0]`, roots agree. **`stage_trG`**, **`hdr_passG`**: the same on a trace at block `k`'s
  pass output `((preOpsG k ++ jStageOps k, fr.2), fr.1)`.
* **`BatSrcS.out_S`** (`(b4SSw .. k).A.run G` IS that output: `b4SSw_run`, `passRep_S`), **`hdrT_S`**: the five
  header equations at `o := RDRc.oRC ((b4SSw .. k).A.run G) acc pv sc ex d`, for every `T : TrGS .. Pr G`, any first
  rung `fR`. Premises `hhf`, `hw`, `hsc` (run facts).

### Items 2-3 (part): `towHd_termSW` at S with every premise but `hg` (`BatTwT`, `BatTwH`, sj7-g105). NO FINDING.

* **`BatTwT.tow_runG`** (generic): at an accepted stage `Bk` (tower `jBlockTowerG … (F.fH ..)`): `Bk.fr.2 = some
  Bk.proof`, the generic tower verifier accepts at `Bk.tM`, the recording decode returns `(fp, tail)` and agrees with
  `decodeTower` at `F.fH`'s decode, the recording bind returns. **`tM_traceG`**: `Bk.tM` is the fresh replay of
  `preOpsG k ++ (jStageOps k ++ jcPreOps J mS k Bk.fr)`.
* **`BatTwH.towHd_SX`**: at the PIN (`m2 = 69`, `wB = 551`, `cnt = cntBS cfg k`), `pr := prMS cfg sJ k hk (b4SSw ..
  k).jp rfl`, `o := oRC .. sc (exS G) dfl`, the FINAL pass `vOCSE2 ..`: `∃ pk, cfg.key = some pk ∧ ∀ tgt pt gens,
  TowVR … → TowHd … (rungHdG … (vOCSE2 ..).run G)`, i.e. `FstBatS`'s `hTow` at S. Discharged: `hgate` (`gate_SE2`),
  `hrec0` (`recT_SE2`), `hcap` (`156 ≤ 1551` via `runC_S`'s `wT` and `hdrT_S`), `hd`/`hr`/`hv` (`tow_runG`),
  `hd1`/`hdec` (`runC_S`'s decode conjunct at the stage's bytes), the five header equations (`hdrT_S`), `htM`
  (`tM_traceG`, `vSJ_recS`), `hwT`/`hpk`/`hsq`/`hwB` (`runC_S`; its `sc` is `hsc`'s by `srcEval` determinism), `hm2`
  (`idx69 : idxCnt 275 275 = 69`). The block's own `JAccWG` replaced `rec0Hdr_SE2`'s existential decomposition: every
  object is the trace's `Bk`.
* Remaining premises of `towHd_SX`: **`hg` (OPEN)**, `h64W` (S's window constants, J7c's `cInS`/`gOS`), `hks`, and
  the standing choices `hd0`, `h0`, `hs`, `hL`, `hhf`; `hw` / `hsc` come from the run (`evFirstG`, `runC_S`).

### Not done this session (status)

* **`hg`** (head-count prefix of the `.first` heads, `sHd = sEnt = 1`, `mH = mHS P = 581`, cap `nH`): plan: from the
  acceptance's `TowVR` triple (`BatRA`), `BatRecT.termT_tow` gives `towStps` ops as a prefix of the record; show
  `|nHeads (towStps ..)| = mHS P` exactly (refine `WinSWf.hm_S`'s `≤`), so `(runHd rec).take mH` is the lifted
  `nHeads (towStps ..)`; then count items: the first head (parent absorb) has one item, and the total is a constant
  of `towStps` (va 111, vh 45, cols 275, k 7), which fixes the pin `nH`. `nH` is a free parameter of `hdwF` (my pin,
  item 5); `hg` is a run fact, not a conclusion.
* `hd0` at the READY statement: instantiate `d0 := SBHs2.d0F b` (any `b`), `hd0 := d0F_hd0`.
* `FstBatS`'s other conjuncts at S on accepted runs (bind heads at `Z`: `BatFz`; message chain; `i0J`, `aT`, `a₃`;
  the `JAccWG`/`mapShieldClaims`/first-rung/static conjuncts from `runC_S`, `BatSG.jSegS_geo`), `hBatX`, the READY
  post, the `gS`/`gB`/`chs` pins and `hcIO_SE2F`'s window inputs: not started.

## Plan for the next session

1. `hg` at S as above (exact head count of `towStps`, item count, pin `nH`).
2. `hBatX`: `FstBatS` at S at `o := oRC ..` from `runC_S`, `towHd_SX`, `BatFz`/`RDFz` bind-heads, the message chain;
   with the trace from `RA` (`accept_trace` through `runAcc_aF`); `d0 := d0F`.
3. "J7 HCFIRST AT S READY" with `hcFirst_SX`'s statement and classified premises; then item 5.

## Session 50

Merged: `claude/seal-red` @ `4fc6ce8c6` (NoTrB sred-g102), `claude/seal-j7c` @ `9b2bcb608` (SWPosR sj7c-g52, SWTrpP,
SWTmG sj7c-g53), `claude/seal-j7b` @ `1e7565abc` (SBRec sj7b-g54), `claude/seal-j8` @ `c9d00c44d` (SiteInHeadJ,
SiteNoneJ, SiteHeadsJ sj8-g118..g120). No conflict. The main line: nothing new.

| Commit | Files | Gate | Gate output SHA-256 |
|---|---|---|---|
| `75e2f167b` | `JRunSoundClosure/BatHgG.lean`, `JRunSoundClosure/BatHgS.lean` | sj7-g106 PASSED (2,156 source modules; AXIOMS OK, 2,072 modules / 63,185 decls; NONVACUITY OK 1,339; also built root `41b2ad0e1` BatTwT/BatTwH) | `c531329b5ca5efd7713ae475d1473f3a76ad37df6f8ef789ae718d414468a0bc` |
| `8e54b3d69` | root imports of BatHgG, BatHgS | builds in the next gate | |

### Item 1 DONE: `hg` at S from the run (`BatHgG`, sj7-g106). NO FINDING.

* **`BatHgG.hg_ofPfx`** (generic, any `R`, `Ks`, `off`, `W`): at the steps `stepsF R Ks L off W hW hW64`, if a
  whole-step list `Z = .ab l x :: Z'` (fits, `StpOK` at `W (· + off kS)`) is a prefix of the record's operations and
  `|nHeads Z| = m`, then `gHdG … 1 1 n m (runHd …) = (runHd …).take m` for every `n ≥ |stpsOps Z|`. Proof: `runHd`
  starts with the lifted heads of `Z` (`heads_lp_pfx`), so `take m` IS them; the first head is the absorb (one item);
  their items are `|stpsOps Z|` (`flatMap_stepsF_val`, `len_nHeads`).
* **`nHeads_tow`**: `|nHeads (towStps P o cx tgt pt gens)| = mHS P = 16 + 2·G.k + wB` EXACTLY, given `G.k` fold rounds,
  `|gens| = |cols|`, `wB = 1 + 2·|cols|` (refines `WinSWf.hm_S`). **`ops_tow`**: `|stpsOps (towStps …)| = 15 + 2·G.k
  + m2 + wB + 2·|gens|`.
* **`towVR_ex`**: an accepting leaf-rule replay at the recorded bind's draws gives `∃ tgt pt gens, TowVR … ∧ |gens| =
  |cols| ∧ |rounds| = G.k` (`BatRA.firstBlockReplayR_eq_some_iff`: `pos.length = cols.length`, `oldColsR_length`).
* **`hg_termSW`**: `hg` at S's rule `WfS cIn gO G.k m2 wB lat`, `offS`, `sHd = sEnt = 1`, head count `mHS PS`, item
  cap **`nHS PS := 15 + 2·G.k + m2 + wB + (wB − 1)`** (= 1199 at the PIN), from exactly `towHd_termSW`'s run inputs
  (`hacc_S`, `bind_ws`, `towVR_ex`, `termT_towR`, `hok_S`, `hfit_S`).
* Pin: **`nH := nHS P = 1199`**, `mH = mHS P = 581`, `sHd = sEnt = 1`.

### Item 2 DONE: `hg`, `h64W`, `hks`, `hd0` discharged at S (`BatHgS`, sj7-g106). NO FINDING.

* **`BatHgS.gk7`**: `(jSegS ..).G.k = 7` (from `RDTw.first_numS`). **`h64W_S`**: `cInS cfg + 28366 + gOS cfg + (G.k +
  1 + 69) < 2^64` (`cIn ≤ 602`, `gO = 708`). **`stepsF_congr`**.
* **`towHd_SXF`** (`FstBatS`'s `hTow` at S, every run premise discharged): at `d0 := SBHs2.d0F b0` (`hd0 :=
  d0F_hd0`), `Ks := KsT cfg.key (cfg.pubAt sJ).blockKey` (`hks := Or.inr rfl`), `cIn := cInS cfg`, `gO := gOS cfg`,
  `lat := rsLat laterV2`, `Wf := WfS cIn gO 7 69 551 lat`, `off := offS (PSk k).kOpen cIn gO`, steps `stepsF (fun _ =>
  false) Ks Lq off Wf (SWDry3.hW_S ..) (SWDry3.hW64_S ..)`, heads `rungHdG … (Or.inr rfl) … 1 1 (nHS (PSk k)) (mHS
  (PSk k)) key (jpS cfg sJ) (nBS cfg sJ) (loGS cfg sJ) (hiGS cfg sJ) o0 k ((vOCSE2 … (SBHs2.d0F b0) …).run G)`, for
  every trace `T : TrGS ..`, acceptance `hw` (`evFirstG`'s form), source `hsc`, any `key`, `pv`, `dfl`. Remaining
  premises: public choices `h0`, `hs`, `hL`, `hhf`, `hL64`; run facts `hw`, `hsc`, `T`.

### Not done this session (status)

* `hBatX` (item 3): not started. Shape found: `FstBatS`'s `.first` heads are `Wd.heads (.inr (k, .first))`, i.e. the
  `hdw` of `BatTwS.gTS` inside `BatWX.gBJSS`; pinning `hdw k out := rungHdG …` (as in `towHd_SXF`) makes the `hTow`
  conjunct `towHd_SXF` once the trace `T : TrGS .. (aProj s0 A) G` is obtained from `RA` (`ZK60.J.accept_trace`,
  `SWInCS.runAcc_aF`) and `Ar.run G` is identified with `(vOCSE2 ..).run G`. The other conjuncts are not started.
* "J7 HCFIRST AT S READY", the `gS`/`gB`/`chs` pins and `hcIO_SE2F`'s window inputs: not started.

## Plan for the next session

1. Trace from `RA`: `TrGS .. (aProj s0 A) G` from `RA G` (`accept_trace`, `runAcc_aF`); check that `TrGS`'s fixed
   `jpS cfg sJ` agrees with the families read at `((aProj s0 A).run G).1` (statement-uniform block steps).
2. `hdw` pin (`fun out => rungHdG … k out` as in `towHd_SXF`) and `Ar.run G = (vOCSE2 ..).run G`; then `hTow`.
3. `FstBatS`'s other conjuncts (bind heads `BatFz`/`RDFz`, message chain, `i0J`/`aT`/`a₃`, static conjuncts from
   `runC_S` and `BatSG.jSegS_geo`), then `hBatX`, then the READY post.

## Session 51

Merged: `claude/seal-red` @ `14b0a89ab` (RedOq/RedFin sred-g105, RedMs sred-g106, RedPn/RedFx sred-g107; carries
`claude/seal-j7b` @ `c60fa1618` SBNtW sj7b-g57 and `claude/seal-j8` SiteInSlotJ), `claude/seal-j7c` @ `3b42ad370`
(SWAnL sj7c-g54, SWRepA/SWRepB sj7c-g55). No conflict. The main line: nothing new.

Coordinator changes acknowledged this session: hcFirst is to be stated at `RD := RedPn.rdS (cfg.pubAt sJ0).tags Lq
h64` (`kr = 7`, `e = 524150`, `Q = 256`), with `BatSI.htieS`'s `(PS).G.k` and `a.rows + h.rows` bridged by
`RedPn.jSegS_k` / `jSegS_rows`; item 4 (gS/gB/chs pins, `hcIO_SE2F`'s window inputs) moved to the reduction lane.
Scope now: `hBatX`; "J7 HCFIRST AT S READY" at `rdS`; `O : RedOq.J7OthQ` and `hcR..hcP` for `RedFx.soundSUV`.

| Commit | Files | Gate | Gate output SHA-256 |
|---|---|---|---|
| `8d75dc3a4` | `JRunSoundClosure/BatXIn.lean` | sj7-g107 PASSED (2,177 source modules; AXIOMS OK, 2,093 modules / 63,580 decls; NONVACUITY OK 1,360; also built root `8e54b3d69` BatHgG/BatHgS) | `7dd19181392e85f5c30481f41c5a7c99dc62b12818f0981f014eec14f1474034` |
| `584b17aa5` | root import of BatXIn | builds in the next gate | |

### Item 1 (part): `FstBatS`'s acceptance conjuncts at S (`BatXIn`, sj7-g107). NO FINDING.

* **The statement-uniformity check (plan step 1): PASSES, no finding.** `TrGS`'s block families are fixed at `sJ`;
  RA reads them at `((aProj s0 A).run G).1`. S's block steps `iB (cfg.pubAt s)` and block tower `iBTL lrV2 (cfg.pubAt
  s)` read only `blocksAt`, `tags`, `blockKey`, `nttLog`, which `pubAt` does not take from the statement
  (`SBPar.jpS_const` is `rfl`). **`BatXIn.trGS_of`**: `RA` (at `viDS`, `pDS`, `icsDS`) gives `Nonempty (TrGS .. P G)`
  by `accept_trace` directly.
* **`runP_run`**: `(runP P v).run G = (v (P.run G)).run G` (the `Ar.run G` identification: at `vOC := vOCSE2 ..`,
  `Ar.run G` is `(vOCSE2 .. ((aProj s0 A).run G)).run G`, the argument `towHd_SXF` reads at `Pr := aProj s0 A`).
* **`hfit1_G`** (generic in the block instance) and **`vSJ_prF`**: `FstBatS`'s fits conjunct on every accepted block
  at every key (`goodS_acc`, `recB_S`, `fitB_S`, `recA_S` at a constant reader `opB`); discharged inside `fstIn_S`.
* **`fstIn_S`**: every `FstBatS` conjunct from `∃ fR bga rs acc` on, at `o := oRC ((b4SSw .. k).A.run G) acc pv sc
  (exS G) dfl`. Remaining premises: run facts `hw`, `hW2`, `hsc` (from `evFirstG`), `T` (from `trGS_of`); public
  choices `h0`, `hs`, `hL`, `hL64`, `hrA`, `hrH`, `hLa`, `hLh`; window pins `hhdF` (the `.first` heads are `rungHdG …`
  at `(vOCSE2 ..).run G`, i.e. the `hdw` pin with `runP_run`) and `hrtF` (the `.first` root's start); `hnE` (handed to
  `hBatX` by `hcFirst_SX`).
* Hazards met: a `rfl` closing `(oRC X ..).jo.2.aRoot = (oRC X ..).aRoot` (and siblings) inside a large anonymous
  constructor timed out at whnf; generic `rfl` lemmas (`oRC_*`) fixed it. `RDJp.vSJ_congr … rfl` between profiles at
  `b4SSw .. k` and its `bi4F` variant hit maximum recursion depth; the generic `vSJ_prF` (any `bi`) closes it. The fits proof stated at the concrete `b4SSw .. k` ran out of the 32 GiB
  cap in 143 s (sj7-c51g); stated generically in the block instance (`hfit1_G`) it checks in seconds.

### Not done this session (status)

* `FstBatS`'s outer conjuncts at S (OPEN): `i0J pr o = a₁`, `aT = 10`, `a₃ = 9 + n2J P o + P.wB` (`runC_S`'s `n2J`,
  `RDFz.fstHdr_SA`), the bind window's `chs` membership and root, the bind heads at `Z` (`fstHdr_SA`, at the pass
  `vOCS`: must be restated at the final pass `vOCSE2` via `vOCSE2_run`), the item bounds `s`, `f`, the message chain
  and `m0`. Then `hBatX`, the READY post at `rdS` (with `htieS` bridged by `RedPn.jSegS_k`/`jSegS_rows`), `O`,
  `hcR..hcP`.

## Plan for the next session

1. `FstBatS`'s outer conjuncts at S at the final pass (`vOCSE2`, `Ar := runP (aProj s0 A) (vOCSE2 ..)`): `fstHdr_SA`
   through `vOCSE2_run`; `a₁`, `aT`, `a₃` pins; `chs` and roots from the bundle family; the message chain from the J7c
   listings (`SWAnL`, `SWRepA`).
2. `hBatX` from `fstIn_S` + item 1 with `T := trGS_of`, `hdw := hdwF`, `hhdF` by `runP_run`.
3. READY post at `rdS`; then `O : J7OthQ` and `hcR..hcP` for `RedFx.soundSUV`.

## Session 52

Started 2026-12-08; stopped by a usage limit, resumed 2026-12-14. Merged: `claude/seal-red` @ `777305035` (sred-g109..g111),
`claude/seal-j7c` @ `d04a96d80` (sj7c-g58..g60), `claude/seal-j7b` @ `9f6fd1c07` (sj7b-g60/g61), `claude/seal-j8` @
`0704157a0` (sj8-g123/g124). No conflict. The main line: nothing new.

Coordinator ruling red-sc1 acknowledged on the log: every delivered item is stated for every adversary. My gated items
already are (`BatXF.hcFirst_SX` takes `s0 A`; `BatXIn.fstIn_S`, `trGS_of`, `BatHgS.towHd_SXF` take any prover).

| Commit | Files | Gate | Gate output SHA-256 |
|---|---|---|---|
| `108291cbc` | `JRunSoundClosure/BatXOt.lean` | sj7-g108 PASSED (2,198 source modules; AXIOMS OK, 2,114 modules / 63,899 decls; NONVACUITY OK 1,381; also built root `584b17aa5` BatXIn) | `169c908d76781132f874aa7ec4cb08fea1b5fcf1287f9562e21bdf8c528c47f9` |
| `82097b04b` | root import of BatXOt | builds in the next gate | |

### Item 1 (all but the message conjuncts) and item 2: `FstBatS` at S at the final pass (`BatXOt`). NO FINDING.

* **`fstBatS_S`**: `FstBatS` at S's objects (`b4SSw ..`, `PSk k` at the PIN, `o := oRC ..`, `a₁ := a₁S k`, `aT := 10`,
  `a₃ := a₃S (PSk k)`), for EVERY prover `Pr` and every run `Ar` of the final pass (`hAr : Ar.run G = (vOCSE2 ..
  (Pr.run G)).run G`, e.g. `BatXIn.runP_run` at `Ar := runP Pr (vOCSE2 ..)`): `i0J = a₁S` (`RDFz.fstHdr_SA` +
  `RDJp.i0J_congr`), `a₃` (`RDRc.runC_S`'s `n2J`), the bind window's listing (`hwin`), its root (`hrtB`), the bind
  heads at `Z` (`fstHdr_SA` at the first-rung variant `RDJp.bi4F`, moved to the final pass by **`opBk_vOCSE2`**), the
  item bound `s := a₁S k` (**`items_ge_nHeads`**), the fuel `f` (**`hdBS_items_le`**, `hfB : nBdS k + 1 ≤ f`), the
  width, and the tail from **`fstIn_S2`**.
* **Defect found in my own gated `BatXIn.fstIn_S` (sj7-g107)**: its conclusion's `∃ … (acc : Acc)` ALSO binds the
  `acc` of `o := oRC .. acc ..`, so it is not `FstBatS`'s tail at a fixed `o` (true, but not usable). `fstIn_S2` is the
  corrected statement (same proof, witness the given acceptance). No soundness consequence; `fstIn_S` stays as gated.
* **Window pins (item 2)**: **`pin_wdB`**: block `k`'s kind-`j` window of `HdisJ.wdB gS gB hi` reads `gB k j`; at the
  reduction lane's pin (`gB := BatWX.gBJSS .. (gT := BatHdS.gTSF ..)`, `.first := wK2 .tower .. hdwF`, `.bind := wK2
  .run .. hdBF`), `hhdF`, `hhdB` and the roots are `rfl`, `hrtF` / `hrtB` are `ForestJT.stT_tower` / `stT_run`, and
  `hwin` is `CBFor2.chsW_hwin`. They are facts of S's window system, not adversary inputs.
* **OPEN (named premise `hMsg : FstMsg …`)**: `FstBatS`'s two message conjuncts (every parent message of the `.first`
  window traces back through a plan and an anchor chain to the bind window's digest; `m0` exists). This is the
  `RungTrJ.TermW` / `RungChJ.jcContextOC_chain` / `jcBindBlockOC_chains` work at S (not started at S). Until it is
  discharged, `hBatX` and the READY post are not available.
* Hazards met (for the lane rules): (1) two differently produced proofs of `(b4SSw ..).jp.P = (jpS ..).P` (an
  elaborated `rfl` and `RDJp.hP_SSwF`) meeting in one unification ran out of the 32 GiB cap (`rw [← vSJ_prF] at hZ`
  then the anonymous constructor; `i0J_pin` by unification); passing BOTH profiles explicitly to `RDJp.i0J_congr` /
  `vSJ_congr` with `bi4F_P/srcA/srcH` and `S = 23` by `rfl` per side checks in seconds. (2) The scratch draft was
  wiped while the session was stopped; drafts are now also copied to this record's `drafts/` (untracked).

### Not done this session (status)

* `FstMsg` at S (OPEN, see above), then `hBatX` (assembly: `BatXF.hcFirst_SX`'s `hBatX` from `fstBatS_S` with
  `T := trGS_of`, `hhdF` / `hhdB` / roots by `pin_wdB`, `f` a public constant).
* "J7 HCFIRST AT S READY" at `RedPn.rdS`, `O : RedOq.J7OthQ`, `hcR..hcP`: not started.

## Plan for the next session

1. `FstMsg` at S: the trace-back chains at the final pass (twins of `RungChJ.jcContextOC_chain`,
   `jcBindBlockOC_chains`, `RungTrJ.rungTr_of_termW` at S's terminal part, with J7c's anchor/plan listings).
2. `hBatX` and the READY post; then `O` and `hcR..hcP` (for every `A`).

## Session 53

Started 2026-12-14. Merged: `claude/seal-j7c` @ `88ea08748` (SWFnA/SWFnB, sj7c-g61; ruling J7c-fn1 (a)), merge commit
`c3f174a70`. `claude/seal-red`, `claude/seal-j7b`, `claude/seal-j8`, the main line: nothing new. No gate run this
session (no new Lean file).

### Item 1 (`hMsg : BatXOt.FstMsg ..`): STOPPED. FINDING J7-s53 (the bind window's digest is two absorbs past the anchor).

* `FstMsg` (verbatim `FstBatS`'s message conjuncts, i.e. `FirstCtAsm.MsgIn`'s chain clause) asks an anchor chain `τa`
  whose position `iA` absorbs `lastD` of the bind window's chain over ALL its heads, and (second conjunct) that a
  parent message exists.
* S's bind window (`BatHdS.hdBF` = `BatSZ.hdBS … (opBk k) (sHdBS k) (eBS k) (nBdS k)`, pinned by `gTSF`/`gBJSS`)
  reads block `k`'s whole recorded list. At S's run that list is `vSJ` ++ the bind's four absorbs ++ the 156 draws ++
  the two closing absorbs `b6b-checked-tower-terminal`, `b6b-checked-tower-draws` (`CBHdrJ.towAb2`;
  `RDFz.fstZ_SAc`'s `hops`, `BatFz` line 161). The cap `nBdS = aM + 277 = i0J + 156 + 2` counts them, and
  `fstZ_SAc`'s `rB` is their heads. So the window's chain ends two absorbs after the draws.
* The code anchors at the state after the draws (`source.rs:288` `parent.absorb(b"b6b-outer-state", &tr.state())` in
  `bind_with_zero_policy`; model `TermPrim.jcBindBlockOC`, `anchorOps key t`, `t` = outer after the draws). The
  closing absorbs come later (`tower.rs:1147` `absorb_terminal`). They read the tower terminal, which is computed from
  the anchor, so no order of the code can anchor the post-closing state.
* Consequence: under `NoCollL` (a hypothesis `hBatX` receives) the only logged chain ending at the parent message
  (the plan digest) is the plan chain, and the only one ending at its absorbed parent is the anchor chain. The anchor
  absorbs `key`, `t.state` and the counter, and none of them is the window's final digest. So `FstMsg` fails on every
  accepted, collision-free run at S, including the runs where `evFirstG` holds. `hBatX` (hence `hcFirst_SX`'s use and
  `O.hcFirst`) cannot be discharged for every adversary as typed. It is false, not merely unproved.
* What does hold (generic, `RungChJ.jcContextOC_chain` / `jcBindBlockOC_chains`): the anchor's position 1 absorbs the
  run chain's digest at the PREFIX `take (m + 4 + n)` = `take (i0J + 156)` (= `aM + 275` items), and the plan's
  position 0 absorbs the anchor's digest (`iP = 0`, `iA = 1`). `HcovJ.RungTr` / `ctInWR` (used by `J7OthQ.hcovL`)
  already read the run chain at such a prefix inside the block span.

Options (for the coordinator):
* (a) (recommended; all in J7-lane files) end S's bind window at the bind's draws: new twins of `BatSZ.hdBS` /
  `BatHdS.hdBF` / `gTSF` / `BatWX.gBJSS` at `opB := fun a => (opBk k a).take (aMS k + 275)` and cap
  `n := aMS k + 275` (`sHdB`, `e = a₁ - 1` unchanged). Then `fstZ_zJS` holds with `T := []` (`rB = []`), and the
  window's digest is exactly the anchored state. `BindHdZ`, `hshB`, `hwB` and `hwin` are generic in the heads and
  survive. To check before ruling: no other lane relies on the bind window covering the two closing absorbs (the
  `hdis`, `hℓ` and `hRw` budgets only get smaller; the last block's closing absorbs would lie in no bind window).
  Cost: about two sessions (window twins, re-pin, `fstHdr_SA` twin at the truncated `opB`, then `FstMsg` by
  `jcBindBlockOC_chains` + `jcContextOC_chain` + the J7c listings `SWAnL.ancP` / `plnP` for the log clauses).
* (b) Restate `MsgIn` / `FstBatS`'s anchor clause at the bind chain's prefix `take (i0J + wT)`. This needs a twin of
  `FirstCtAsm.hcFirst_jB` / `FirstCtPl.hrd_jB`'s use of `MsgIn` (JTowerSound, outside this lane). It is larger.
* (c) Route `hcFirst` through `HcovJ.RungTr` (run-chain prefix in the block span, as `hcovL`). This is (b) in effect.

No soundness constant moves; not FOR VICTOR. Items 2-4 (`hBatX`, the READY post, `O : J7OthQ`, `hcR..hcP`, `gT`)
wait on the ruling: `O.hcFirst` is `hcFirst_SX` at `hBatX`, which includes `FstMsg`.

## Plan for the next session

1. On ruling (a): `BatSZ`/`BatHdS` twins with the truncated `opB` and `n := aMS k + 275`; `fstHdr_SA` twin
   (`T := []`); re-pin `gBJSS`; `fstBatS_S` twin at the new window.
2. `FstMsg` at the truncated window: generic lemma first. Its inputs are the `.first` heads' first item (the parent
   absorb, `TwHead.jcTermOCHT_hd` twin at S), the accepting bind `bndA`, and `outer.state` = the prefix digest
   (`BatZB.bindPre_forestZ`). The log clauses come from `SWAnL.ancP`/`plnP` via `chs` and `HcovJ.log_sub_runF`.
   Then instantiate at S.
3. `hBatX`, the READY post at `rdS`, then `O`, `hcR..hcP`, `gT` for every `A`.

## Session 54

Started 2026-12-14 (interrupted by a process restart, resumed). Merges: nothing new on `claude/seal-red`,
`claude/seal-j7c`, `claude/seal-j7b`, `claude/seal-j8` or the main line. Ruling on FINDING J7-s53: option (a)
accepted provisionally.

### Mandatory first step: NOTHING gated needs the two closing absorbs inside a bind window (posted on the log)

* Window partition: `HdisJ` is disjointness from ranges only (bind cut at `hi k`); no coverage clause; the census
  root is the null window (`RedGs.gcS`); `SBHdC.hdCen` uses the generic `BatSZ.hdBS`.
* `PosN` / `hposN`: `VPos.PosOK` reads no window; its replay listing `hRSE2` is the run root over the whole extended
  pass (`opsA … blocks` contains every block's operations, `BatOp.vOCS_ops`), so the closing absorbs are replayed there.
* `RedGs.gBF`, `RedD7`, `RedD8`, `FinSeal` are generic in `gT`; the only fixed consumers of `hdBF` / `nBdS` / `gTSF`
  are J7-lane files. J7c's `hB` (bind kind) is a binder; at the cut window it reads a prefix ending at a step boundary.

| Commit | Files | Gate | Gate output SHA-256 |
|---|---|---|---|
| `81a27a5d5` | `JRunSoundClosure/BatTk.lean` | sj7-g109 PASSED (2,201 source modules; AXIOMS OK 2,117 modules / 63,933 decls; NONVACUITY OK 1,384) | `9ede30074187bda8048bbf690be6ab967a51d28afaf1dd6a58888bb565ca551b` |
| `8a78db9ae` | root import of BatTk | builds in the next gate | |
| `7d4703d3a` | `JRunSoundClosure/BatMsg.lean` | sj7-g110b PASSED (2,202 source modules; AXIOMS OK 2,118 modules / 63,943 decls; NONVACUITY OK 1,385; also built root `8a78db9ae`) | `423e78f45773fe62cec8299d1e42c6d1193b5a283ef7be6787b46baefa5f6cb7` |
| `08e5fc9c1` | root import of BatMsg | builds in the next gate | |

### Item 1 (a): the window ended at the draws (`BatTk`). NO FINDING.

* `opBt n opB` (cut), `nBtS k := aMS k + 275`, `hdBFt` (twin of `BatHdS.hdBF` at the cut and cap `nBtS`),
  `hshB_St`; `gdBS_St` (twin of `BatGd.gdBS_S`, `T := []`), `fstHdr_SAt` (twin of `RDFz.fstHdr_SA`: bind heads are
  EXACTLY `nHeads (Z ++ (bindAb o ++ [.sq 156]))`); generic `hdBS_whole`, `fstZ_whole`.
* New tower family for the reduction lane: `gTSF` at `hdB := hdBFt … nBtS` (posted).

### Item 1 (FstMsg), generic part (`BatMsg`, sj7-g110b PASSED)

* `msgCore`: `FstMsg` at `iP = 0`, `iA = 1`, `lbl = keyBytes (some kO) ++ "b6b-native-rung-parent"` from pass-level
  facts: the `.first` window's first item is the plan digest's absorb (`hF`), the bind's run `hr` from a faithful
  transcript (`hFa`, `RunFaJ.Fa`), fits, the bind and plan logs in the window run's log, the bind window's items are
  the run chain's first `|ops| + 4 + n` items (`hBi`), the roots' starts, `4 ≤ f`; plus the `m0` conjunct `hm0` as a
  premise. Helpers `ctMsg_take`, `itF_ext`, `opItems_takeB`, `liftF_take`, `hdBS_items`.

## Plan for the next session

1. `msgPass_S` (S instance of `msgCore` at `Ar := runP P (vOCSE2 ..)`): `BatPb.pass_blkG` with `BatPbS.hIn_S` and
   `BatGtS.gate_S` (gate holds on every trace at any key) gives `fr sc tM opsK`, the record, `Fa`, and `Sub term pass`;
   `TwHead.jcTermOCHT_hd` at a `FirstOCTH` wrapper of `SBAuS.firstOCTA` (`repT_hd := TwHead.jcFirstReplayOCT_hd` at
   `auLeaf lrV2OC.oc`); `RungLogJ.jcTermOCHT_sub` for the bind/plan logs; logs lifted through `runP`, `RDSe2.vOCSE2_log`,
   `SWPassE.vOCSE_log`, `HcovJ.log_sub_runF`; head via `RungHdJ.runHd_head`, `ChsJ.gHdG_pfx`,
   `RungHdJ.flatMap_items_head`; `Fa` key via `cfg.hkeys.key`; `hBi` via `hdBS_items` + `liftF_take` with
   `N + 2 = |opBk k|` and `JRunHdr.jTowerOps_length`. Empty-record case: `.first` heads `[]`, `ctMsg` is `none`.
3. `hm0` (∃ m0): twin of `BatHgS.towHd_SXF` returning a `TowVR` triple (`BatTwW.hacc_S`, `BatRecT.bind_ws`,
   `BatHgG.towVR_ex`), then `TowHd` gives nonempty `.first` heads starting with the parent absorb.
4. `fstBatS_St` (twin of `BatXOt.fstBatS_S` at `hhdB := hdBFt`, `hfB : nBtS + 1 ≤ f`, `fstHdr_SAt`), discharging
   `hMsg`; then `hBatX`, the READY post at `rdS`, `O`, `hcR..hcP`, `gT` for every `A`.

## Session 55

Started 2026-12-14. Merged: `claude/seal-j7b` @ `d7e0d3ee3` (sj7b-g62/g63; it carries `claude/seal-j7c` @ `6e07a1cd1`,
sj7c-g62), merge commit `c2db69fdb`, no conflict. `claude/seal-red`, `claude/seal-j8`, the main line: nothing new. The
coordinator's note on the seal-pos lane's checked (ungated) helper `SolPosMsgJ.parent_exists` was read: its argument (a
nonempty first window whose first item is the parent's absorb has a parent message) is used inline in `msgPass_S`; the
file is not imported.

| Commit | Files | Gate | Gate output SHA-256 |
|---|---|---|---|
| `f7450077f` | `JRunSoundClosure/BatHdV.lean`, `BatBIt.lean`, `BatMsP.lean`, `BatXSt.lean` | sj7-g111 PASSED (2,210 source modules; AXIOMS OK 2,126 modules / 64,014 decls; NONVACUITY OK 1,393; also built root `08e5fc9c1` BatMsg) | `50e079e38475703d65a00c001187621516b41ef711e9dbc3a7a33d89cec3334c` |
| `9cb2cfe09` | root import of the four | built in sj7-g112 | |
| `b8c806d58` | `JRunSoundClosure/BatHbX.lean` | sj7-g112 PASSED (2,211 source modules; AXIOMS OK 2,127 modules / 64,017 decls; NONVACUITY OK 1,394; also built root `9cb2cfe09`) | `98c5d2467c4664953a342db0da284279776f5d21b089ad8e4adb0baa9c96a74d` |
| (next) | root import of BatHbX | builds in the next gate | |

### Items 1-3: `FstMsg` at S, `hm0` at S, `FstBatS` at S with no message premise. NO FINDING.

* **`BatHdV.towHd_SXV`** (item 2's twin of `BatHgS.towHd_SXF`): on every trace, `∃ pk tgt pt gens, TowHd …` at S's
  objects; the `TowVR` triple is `BatHgG.towVR_ex`'s from `BatRecT.bind_ws` and `BatTwW.hacc_S` at the trace's block
  run. **`towHd_ne`**: such heads are nonempty (first step = the parent's absorb, which fits).
* **`BatBIt.bindIt_St`** (twin of `BatTk.gdBS_St`): the bind window's items at the cut are the first `N` lifted items
  of the block's recorded operations, which number `N + 2`, all fitting.
* **`BatMsP.msgPass_S`** (item 1, the S instance of `msgCore` at `Ar := runP Pr (vOCSE2 ..)`): `rec0_SubT`
  (`rec0_SE2T` keeping `pass_blkG`'s `Sub`), `firstOCTHS` (S's recording first rung with the head form),
  `jcTermOCHT_hd`'s right case forced by the nonempty heads (left case: record `[]`, heads `[]`, contradiction),
  `cap_of_rec`, the logs through `jcTermOCHT_sub`, `vOCS ⊆ vOCSE ⊆ vOCSE2 ⊆ runP`, `HcovJ.log_sub_runF`; `hBi` from
  `bindIt_St` with `nBtS = |ops| + 4 + 156` (lengths); `hm0` from the first item (no premise).
* **`BatXSt.fstBatS_St`** (item 3's twin of `BatXOt.fstBatS_S`): at `hhdB := BatTk.hdBFt … nBtS`, `fstHdr_SAt` (rest
  `[]`), `hfB : nBtS + 1 ≤ f`, message conjuncts from `msgPass_S` (`iP = 0`, `iA = 1`, `lbl = keyBytes (some K_open)
  ++ "b6b-native-rung-parent"`). `hMsg` is gone.
* Remaining premises of `fstBatS_St` (all classified): run facts `T`, `hw`, `hW2`, `hsc`, `hnE` (handed by
  `hcFirst_SX`); window pins `hwin`, `hhdF`, `hhdB`, `hrtF`, `hrtB`, roots `hcP`, `hcA` (facts of the pinned forest:
  `CBFor2.chsW_hwin`, `rfl`, `ForestJT.stT_tower` / `stT_run` / `stT_plan` / `stT_anchor`); public constants `rA`, `rH`,
  `hLa`, `hLh`, `hfB`; standing choices `h0`, `hs`, `hL`, `hhf`, `hL64`. Satisfiable: every run fact is given by an
  accepting run (`hw`, `hW2` from `evFirstG`, `hsc` from `RDRc.runC_S`, `T` from `trGS_of`); the pins are `rfl` at
  the reduction lane's family.

### Item 3 (assembly): `hBatX` at S (`BatHbX.hBatX_S`). NO FINDING.

* `hBatX_S`: `∀ G, RunAcc (aF (sES ..) Pr) … (aSg Pr) G → evFirstG (laterChainR lrV2) U cfg.key cfg.domain hs hL k.1
  (jcAtH (jb4At cfg.key cfg.domain hs hL BW G k.1) (fHS cfg sJ) G) G → ¬ EvFirstAHS … G → FstBatS …` at
  `fstBatS_St`'s objects: the trace by `BatXIn.trGS_of`, `hw` and `W2Good` from `evFirstG` (definitionally the block's),
  the source from `RDRc.runC_S`; `pv`, `dfl` free (zero values; `FstBatS` hides them). `hcFirst_SX`'s `hBatX` is
  `fun G hRA hev _ _ hnE => hBatX_S … G hRA hev hnE` at `Pr := aProj s0 A`, `Vi := viDS cfg`, `prt := pDS cfg`,
  `Ics := icsDS hL20 cfg`.

### Not done this session (status)

* "J7 HCFIRST AT S READY": not posted. `hcFirst_SX` at S still needs `hbh` (`BindHdZ`) at the cut window `hdBFt`
  (twin of `BatGd.bindHdZ_SA` through `BatTk.gdBS_St` / `fstHdr_SAt`, `Y := bindAb o ++ [.sq 156]`, `r := []`), and the
  window bounds `hwB` / `hshB` at the cut (`BatTk.hshB_St` exists; `hwB`'s `IsLWinK2` at `hdBFt` to check with the
  reduction lane's `gTSF` family), then the assembly at `rdS`.
* `O : RedOq.J7OthQ`, `hcR..hcP`, `gT` for every `A`: not started this session.

## Plan for the next session

1. `bindHdZ_SAt` (hbh at the cut window) and `hwB` at `hdBFt` (or confirm the reduction lane's at `gTSF`).
2. `hcFirst_St`: `BatXF.hcFirst_SX` at S's objects with `hBatX := hBatX_S`, `hbh := bindHdZ_SAt`, `RD := RedPn.rdS`;
   post "J7 HCFIRST AT S READY" with the exact statement and the classified premise list.
3. `O`, `hcR..hcP`, `gT` for every `A`.

## Session 56

Started 2026-12-14. Merged: `claude/seal-j7b` @ `19593343a` (SBFv sj7b-g64, SBTc sj7b-g65; it carries
`claude/seal-red` @ `ab46baa6b`, sred-g112/g113: RedG6, RedG9, FinSl9), merge commit `d34a15bce`, no conflict.
`claude/seal-j7c`, the main line: nothing new.

| Commit | Files | Gate | Gate output SHA-256 |
|---|---|---|---|
| `25b453d69` | `JRunSoundClosure/BatBhT.lean` | sj7-g113 PASSED (2,251 source modules; AXIOMS OK 2,167 modules / 64,561 decls; NONVACUITY OK 1,434; also built root `98f57c410` BatHbX) | `c274d32433c8d5466ef925b5f111c62be3ae7ded6c351c3639fb54ecd4180117` |
| `86a278c80` | root import of BatBhT | builds in the next gate | |

### Item 1: `hbh` at the cut window (`BatBhT.bindHdZ_St`, every prover). NO FINDING.

* **`bindHdZ_ofF`** (generic in the block instance): `BindHdZ` at `RDJp.bi4F bi fR` with S's profile at its
  parameters gives `BindHdZ` at `bi` (`RDJp.bindHdZ_tr`, `vSJ_congr` with both profiles explicit; stated generically
  because `vSJ_congr … rfl` at the concrete `b4SSw .. k` hits maximum recursion depth, as in session 51).
* **`bindHdZ_St`**: on every oracle where block `k`'s first rung accepts (`hw`, the first conjunct of `evFirstG`),
  `BindHdZ (fun _ => false) (KsT ..) WS (a₁S k) (PSk k).key (offS ..) (BW k) (prMS .. (BW k).jp rfl) Wd (.inr (k,
  .bind)) (runP Pr (vOCSE2 ..)) G` at the pin `hhdB : Wd.heads (.inr (k, .bind)) = BatTk.hdBFt … nBtS k`. `Z` from
  `BatTk.fstHdr_SAt`, `Y := bindAb o ++ [.sq 156]`, `r := []`; fits by `BatXIn.hfit1_G`; `|vSJ| = aM + 115 ≤ a₁S` by
  `BatGd.vSJlen_S` and `aMS_eq`. Premises: `hw`, `hhdB`, `hL20`, `hL64`, `h0`, `hs`, `hL` (none carries a conclusion;
  all met on every accepting run at the reduction lane's pin, where `hhdB` is `rfl`).

### `hwB` at `hdBFt` (the question to the reduction lane, settled here)

`BatHdS.hwB_F` is generic in the head family: at any family `g` whose block `k` `.bind` reads `gTSF … (hdB := fun k =>
BatTk.hdBFt … nBtS)` (`rfl` at `gB := BatWX.gBJSS .. (gT := gTSF ..)`), `IsLWinK2 … (bindCs (jIk k)) [⟨a₁ k, …⟩] εB
(sHdB k) (a₁ k - 1) (wdJT gS g) (hdB k) (.inr (k, .bind))` from `hc : st c = (key, ⟨startMsg domain, hL⟩)` (at S:
`ForestJT.stT_run`). The reduction lane consumes `gT` only as a parameter (`RedGs.gBF … gT` → `BatWX.gBJSS`;
`RedD7`, `RedG6`, `RedG9.ks9` pass it through), so nothing there changes. Note: `IsLWinK2.inW_eq` holds at `wdJT`,
not at the bounded `HdisJ.wdB` (whose bind `inW` adds `|its| < hi k`); `hcFirst` is applied at `wdJT gS g` and moved to
`wdB` by `CBSeg.evWin_bndW` (`Iff.rfl`).

### Item 2 (`hcFirst_St` at O's objects): STOPPED. FINDING J7-s56 (`hbiA` is false at the final pass).

* `BatXF.hcFirst_SX` (and the chain below it: `BatHcS.hcFirst_SGL`, `BatSS`, `BatSF`, `BatSD`/`BatZD`, `BatFstJ`/
  `BatZF1`/`BatFstG`/`BatRD`/`BatSF1`/`BatDoomG`, down to `FirstCtSt`/`FirstCtBat`) takes
  `hbiA : (b4 k).A = (runP Adv vOC).bind (fun a => OC.ret (fk a))`, an EQUALITY OF ORACLE COMPUTATIONS, with the same
  `vOC` as its conclusion.
* `O : RedOq.J7OthQ` fixes `b4 := b4SSw .. (aProj s0 A)` (`SWFnA`'s `b4F`), whose prover is
  `(Adv.bind vOCS).bind (ret ∘ fOutT o0 k)` (`SBLs.b4SSw_hbiA`, `rfl`), and `vOC := vOCSE2 ..` (`vOCR`), which runs
  `vOCS`, then `repE` (`jcNewOC` + `jcOpsN nE`) and `repL` (`jcNewOC` + `jcOpsN nT` per record). The right side has
  query nodes the left side lacks, so `hbiA` holds for no `fk` (this is the J7c dry-run audit rule: at the final pass
  the verifier extends the prover's log, so a log-equality premise is unsatisfiable).
* Every use reads `hbiA` only as `rw [← hbiA]` after `FirstCtSt.runF_log_proj`, i.e. it needs only that the block
  prover's log is a PREFIX of the window run's log: `∃ R0, ((runF C Stp Ar chs).runLog G).2 = (bi.A.runLog G).2 ++
  R0`, which holds at O's objects (`b4SSw_log`, `vOCSE_log`, `vOCSE2_log`, `runF`'s log split).
* Same premise in the census lane's later cover (`SBLwP.hcLater_jBSP`'s `hbiA`, `LaterEvW`): equally false at O's
  objects (for the census lane).

Options (for the coordinator):
* (a) (recommended; new files in this lane only) twin the first-rung chain with `hpfx` (the prefix fact) in place of
  `hbiA` (plus `hout : ∀ G, bi.A.run G = fk (Ar.run G)` if a use reads outputs), then `hcFirst_SXp` at O's objects;
  discharge `hpfx` at S from the logs above. Cost about two to three sessions (the twins are first-line changes of
  existing proofs, but the proofs are long).
* (b) re-point O's block instances to a prover built from `vOCSE2` (makes `hbiA` `rfl`); touches every lane that uses
  `b4F` (D data, census covers, position lane). Larger.

No soundness constant moves; not FOR VICTOR. `hBatX_S` and `bindHdZ_St` do not use `hbiA` and stand.

### Item 3 design note (`gT`): the `.first` window reads the run

`gTSF`'s `.first` window state is `csT … A …` with `A := runF Fo Sj (runP Adv vOC) chs`, and O fixes
`chs := CBFor2.chsW Wd` with `Wd := HdisJ.wdB gS (RedGs.gBF … gT) hiF`: `gT` cannot be defined with `chs := chsW Wd`
(circular). Plan: build `gT` at `chs₀ := chsW Wd₀`, `Wd₀` the same family at a placeholder `A` (roots and heads do not
read `A`), and prove `chsW Wd = chs₀` window by window (`rfl` per kind). Not started.

## Plan for the next session

1. On the ruling on FINDING J7-s56: (a) the prefix twins of the first-rung chain, then `hcFirst_St` at O's objects
   (`hbh := bindHdZ_St`, `hBatX := hBatX_S`, `hwT`/`hwB` by `hwT_F`/`hwB_F` at `wdJT`, moved to `wdB` by
   `evWin_bndW`), then the READY post.
2. `gT` with `chs₀` (design note above); `O`'s other fields from the gated `_WS` lemmas; `hcR..hcP` (`rfl` at the
   roots `JRootT.*`).
3. Interfaces are at `d0 := SBHs2.d0F b0` (as `hBatX_S`, `fstBatS_St`); the reduction lane instantiates `ks9` there
   (`admRunS` already uses `d0F`).

## Session 57

Started 2026-12-14. Merged: `claude/seal-j7b` @ `cfe11d635` (SBBp, SBCc, sj7b-g66), merge commit `712b73da0`, no
conflict. `claude/seal-red`, `claude/seal-j7c`, the main line: nothing new.

Ruling on FINDING J7-s56: option (a) accepted (twin the first-rung chain with the PREFIX premise in place of `hbiA`).

Coordinator's request (position lane, hB/hBi producer identity and hBT): answered on the log before the main work
(`(gT k .bind).heads () = SolPosBindS.bindHeads Lq cfg sJ k` will be `rfl`: `gT k .bind` is `gTSF`'s at `hdB := fun k
=> BatTk.hdBFt` with exactly `bindHeads`' arguments, and `wK2`'s heads field is `heads _ := hd`; the `.first` heads,
code and caps posted; the `.later` heads/`sHd`/`a2` asked of the census lane).

| Commit | Files | Gate | Gate output SHA-256 |
|---|---|---|---|
| `f1430fc08` | `JRunSoundClosure/BatPfx.lean`, `BatPfD.lean`, `BatPfB.lean`, `BatPfF.lean`, `BatPfS.lean`, `BatPfH.lean`, `BatPfT.lean`, `BatHcF.lean` | sj7-g114 PASSED (2,261 source modules; AXIOMS OK 2,177 modules / 64,616 decls; NONVACUITY OK 1,444; also built root `86a278c80` BatBhT) | `b794c691dff12b5a46d54c681525f65f138a72cbb8d202f75e6d63952ad8d366` |
| `46e110330` | root import of the eight | builds in the next gate | |

### Item 1 DONE: the prefix fact at S (`BatPfx`). NO FINDING.

* **`runF_log_pre`**, **`runF_pfx`** (generic): the forest run logs the run prover first, so a prefix of the run
  prover's log is a prefix of the forest run's log.
* **`b4SSw_pfx`** (the prefix fact at S, every prover `Pr`, every `RD`, every oracle, no premise):
  `∃ R0, ((runP Pr (vOCSE2 ..)).runLog G).2 = ((b4SSw .. k).A.runLog G).2 ++ R0` (`SBLs.b4SSw_log`,
  `RDSe2.vOCSE2_log`, `SWPassE.vOCSE_log`, `OC.runLog_bind`); **`b4SSw_pfxF`** on the forest run. Shareable with the
  census lane's `SBLwP.hcLater_jBSP` twin (posted).
* Non-vacuity: a concrete pair of logs where the prefix holds; failure controls: the two logs differ (the equality
  form fails there) and a non-prefix pair.

### Item 2 DONE: the prefix twin of the first-rung chain and `hcFirst_St` at S (`BatPf*`, `BatHcF`). NO FINDING.

* The twins were generated from the gated originals by `drafts/s57/gen_twins.py` (keeps opens, variables and local
  notations; keeps only the twinned theorems, suffix `P`; drops the originals' definitions, which are opened from the
  originals, e.g. `BatSF.FstBatS`): `BatPfD.hcFirst_jBXZP` (the bind's false start claim from `BatRD.bindSt_falseX` at
  the run's log, a prefix extension by `BatPfx.runF_pfx`), `BatPfB.hbat_jBFSP` (the run's log `= block prover's log ++
  R0` from `runF_pfx`, all the original read from `hbiA`), `BatPfF.hcFirst_fldGSP`, `BatPfS.hcFirst_fldSSP` /
  `hcFirst_fldSGSP`, `BatPfH.hcFirst_SGLP`, `BatPfT.hcFirst_SXP`: in each, `(fk) (hbiA : (b4 k).A = Ar.bind (ret ∘
  fk))` becomes `(hpfx : ∀ G, ∃ R0, (Ar.runLog G).2 = ((b4 k).A.runLog G).2 ++ R0)` (at the oracle in `hbat_jBFSP`).
  Same conclusions. Searched the chain for other oracle-computation equalities: none besides `hbiA` (the S path
  `hcFirst_SX → SGL → fldSGS → fldSS → fldGS → {jBXZ → bindDoom_stX, hbat_jBFS}`).
* **`BatHcF.hcFirst_St`**: `hcFirst_SXP` at S's actual objects (`b4SSw ..` at `decOutS`, `SBHs2.d0F b0`, prover `aProj
  s0 A`, `RD := RedPn.rdS`; first rung `fHS`; `jSegS .. (cntBS cfg k) 69 551`; `cxSR`; `jcEncGJ` at `524150`; `rA =
  2502`, `rH = 2604`, `Q = 256`; W2 at `laterV2.w2`; `vOC := vOCSE2 ..`), conclusion at the bounded family `bndW Wd ub`
  and `chs := chsW (bndW Wd ub)` (`HdisJ.wdB gS g hi` is `bndW (wdJT gS g) (ubJ hi)`), with `hpfx := b4SSw_pfx`,
  `hbh := bindHdZ_St`, `hBatX := hBatX_S`, `hn' := hn'_S`, `hcode := hcodeS`, `htie := htieSR` (new: `htieS` at
  `rdS`'s `kr = 7`, `rows = 76`, by rewriting `jSegS_k`, `jSegS_rows` first; the direct use timed out at whnf
  comparing `(PSk k).G.k` with `7`), the shapes `hshT_F` / `hshB_Ft`, `hwin := chsW_hwin`, the head and root pins
  read off `hwT` / `hwB` (`heads_eq`, `root_eq`); helpers `hnS`, `hnQS`, `hleS`, `hLaSk`, `hLhSk`, `haTS`.
* Remaining premises (classified): window pins `hwT`, `hwB` (block `k`'s `.first` / `.bind` windows of `Wd`; at the
  reduction lane's family: `BatHdS.hwT_F` / `hwB_F` at `Wd := wdJT gS (gBF .. gT)`); roots `hcA`, `hcP`
  (`ForestJT.stT_anchor` / `stT_plan`); public constants `hL20`, `hL64`, `hhf`, `hs`, `hL`, `h0`, `hU`, `hfB`
  (`f ≥ nBtS k + 1`); `B`, `εmax`, `εB` free (fixed by `gT`). None carries a conclusion; no constant moves.
* Posted "J7 HCFIRST AT S READY" with the statement and the list (log, 22:59Z), with `BatPfx.b4SSw_pfx` posted for the
  census lane's `SBLwP.hcLater_jBSP` twin.
* Audit note: `hcFirst_SXP` still takes `hbA : (b4 k).A = AfS ..`, an equality of oracle computations, but it compares
  the block prover with its own definition (`rfl` at `decOutS`), not with the run the final pass extends; discharged.

### Not done this session (status)

* `gT`, `O : J7OthQ`, `hcR..hcP`: not started in Lean. Open choices for `gT`: `B` (the MCA bad count of the first
  rung's fold, read against `capB .first = 2^21 + 1`), `f ≥ 40989` (one `f` for all 26 blocks), `εmax`, `εB` (from
  `ConstJ.capB`), `.later` (`wL`): heads, `sHd`, `a2` from the census lane's later window (asked on the log).

## Plan for the next session

1. `gT` (`BatHdS.gTSF` at S's objects: `off := offS cfg.P₀.blockKey ..`, `Ks := KsT cfg.key cfg.P₀.blockKey`, `WfS ..
   7 69 551 (rsLat laterV2)`, `P k := PSk k`, `a₁S`, `a₂S`, `a₃S`, `aT = 10`, `iP = 0`, `iA = 1`, `lbl`, `sHd = sEnt =
   1`, `hdw := hdwF ..`, `hdB := hdBFt ..` as `SolPosBindS.bindHeads`, `.later` from the census lane), built at
   `chs₀ := chsW (wdB gS (gBF .. gT₀) hi)` with `gT₀` the same family at a placeholder listing; prove `chsW (wdB gS
   (gBF .. gT) hi) = chs₀` (roots and heads do not read the listing; `cases w <;> rfl` per kind). Then `hwT` / `hwB`
   from `hwT_F` / `hwB_F` and `hcFirst_St` at O's objects.
2. `O : J7OthQ` from the gated `_WS` lemmas; `hcR..hcP` (`rfl` at the roots `JRootT.*`).

## Session 58

Started 2026-12-14. Merged: `claude/seal-j7b` @ `afcff051d` (SBLc sj7b-g67, SBTb sj7b-g68), merge `b85b5b1e8`, no
conflict; `sol/seal-pos` @ `2f3ff16f2` (the block later reader, ssp-g8, coordinator-reviewed PASS), merge
`ce576a6d2` (root import conflict resolved keeping both sides, no duplicates). `claude/seal-red`, `claude/seal-j7c`,
the main line: nothing new.

Rulings in force: `f := 40989`, `B := 2^21` (the first rung's MCA bad count as `BatSW.errR_jfJLG_le` reads it,
`2^codeLog`, against `capB .first = 2^21 + 1`), the block `.later` reader from the position lane.

| Commit | Files | Gate | Gate output SHA-256 |
|---|---|---|---|
| `fe0811641` | `JRunSoundClosure/BatGT.lean`, `BatHcO.lean` | sj7-g115 PASSED (2,265 source modules; AXIOMS OK 2,181 modules / 64,650 decls; NONVACUITY OK 1,448; also built root `46e110330`) | `ee4c18f7d6750f35617cc485f20daa82cd33613a4c45621c788b4075011f522b` |
| `aa08a4ecc` | root import of BatGT, BatHcO | built by sj7-g116 | |
| `faf2cf0cd` | `JRunSoundClosure/BatGTL.lean`, `BatOth.lean`, `BatKs.lean` | sj7-g116 PASSED (2,275 source modules; AXIOMS OK 2,191 modules / 64,803 decls; NONVACUITY OK 1,458; also built root `aa08a4ecc` and the merged position-lane files) | `773dedbe751cb5a86368e210c40b4115fa404d5456525818df91028c1bd4c95c` |
| `bc8df504c` | root import of BatGTL, BatOth, BatKs | built by sj7-g117 | |
| `6e16f0c7b` | `JRunSoundClosure/BatRtS.lean` | sj7-g117 PASSED (2,276 source modules; AXIOMS OK 2,192 modules / 64,806 decls; NONVACUITY OK 1,459; also built root `bc8df504c`) | `2747bef2bcdf733f36e0fd5981e589f6d8ba6b7c7e8ac1f4c2130231be4f977f` |
| `c09dd6175` | root import of BatRtS | builds in the next gate | |

### Item 1 DONE: `gT` at the final family without a circular listing (`BatGT`). NO FINDING.

* **`gTFin wL`** := `gTfam wL (runS ..)`: `BatHdS.gTSF` at S's actual objects (`O`'s `b4SSw ..`, `RedPn.rdS`,
  `jSegS .. (cntBS cfg k) 69 551`, `cxSR`, `524150`, `B = 2^21`, `2502 / 2604 / 256`, W2 at `laterV2.w2`, `iP = 0`,
  `iA = 1`, `f = 40989`, `lbl = keyBytes (some P₀.blockKey) ++ "b6b-native-rung-parent"`, `aT = 10`, `a₃S`, roots
  `.tower` / `.run`, caps `capB .first · uJ`, `capB .bind · uJ`, `sHd = sEnt = 1`, `sHdBS`, `hdwF`, `BatTk.hdBFt ..
  nBtS`). The `.first` window reads `runS` = the window run at the listing `chsF` = `chsW (wdJT gSF (gBF .. (gTfam wL
  (OC.ret ()))))` (placeholder run).
* **`chsW_gTFin`**: `chsW (bndW (wdJT gSF (gBF .. gTFin)) ub) = chsF` for every `ub` (generic `chsW_bndW_congr`;
  `gBF_rh`: the block family reads `gT` only on the tower kinds; `gTfam_rh`: roots and heads do not read the run).
* **`hfB_S`**: `nBtS k + 1 ≤ 40989` (`nBtS k = 2163 + 1553·k`).
* Generic **`isLWin_chs`**: a first-rung window pin moves along an equation of listings (used instead of `rw`, which
  works at instances transparency and would not see through `(cfg.pubAt sJ).blockKey = P₀.blockKey`).

### Items 2-3 DONE: `hwT` / `hwB` at the final family, `O.hcFirst` in `ks9`'s exact form (`BatHcO`). NO FINDING.

* **`hcFirst_O`**: `BatHcF.hcFirst_St` at `Wd := wdJT gSF (gBF .. gTFin)`, `ub := ubJ hiSJ`, the final pass
  `vOCSE2 .. NRS P₀.blockKey NRS towerDom anchorDom planDom`, `d0 := SBHs2.d0F b0`, side family `SWDry.XwFin`, every
  adversary; `hwT` by `BatHdS.hwT_F` (`rfl`) through `isLWin_chs (chsW_gTFin ..)`, `hwB` by `hwB_F` (`rfl`), roots by
  `rfl`. So `hcFirst_St`'s window pins ARE satisfiable: they hold at the family the final theorem uses. Remaining
  premises: public pins (`hdom`, `hp`, `hL64`, `h64`, `hU`, `hK`, `h0`) and `wL`.

### Item 3 (assembly): `gT` with the `.later` reader, `O` split, the `ks9` plug (`BatGTL`, `BatOth`, `BatKs`).

* **`BatGTL.wLS csL skL k`**: `wK2 .tower (some P₀.blockKey) offS WfS (csL k) (skL k) (capB .later · uJ) 584
  (1203 − 1) (SolLatHeadsS.laterHeads Lq cfg sJ0 o0 k)`; **`gTL`** = `gTFin (wLS ..)`; `hhd_L`, `hfirst_L` (`rfl`),
  **`hBT_L`** (the position lane's `SolLatHeadsS.hBT_E` closes at `gTL`), `hwLr_L`, **`hwL_F`** (block `k`'s
  `.later` window of the final family is `IsLWinK2` at the tower root with state `csL k`: the census lane's `hwin`
  shape). `csL`/`skL` (the later cover's `ljCsF` state and skeleton at S) stay NAMED: nothing in `hcFirst`, the
  listing or `hBT` reads them; the census lane's later cover fixes them.
* **`BatOth.J7OthR`** (O's sixteen remaining fields `hroot he hdis hround hstab hℓ eFst eLat heFst heLat bR hRw hRbud
  hTwF hTwL hcovL` at named roots and rung data) and **`J7OthR.toQ`** (supplies `cR cT cA cP`, separations, `iP iA f
  lbl`, `hwin`, `hcFirst`).
* **`BatKs.ksJ7`** / **`ksSUVJ7`**: `RedG9.ks9` at `d0 := d0F b0` with `gT := gTL`, `O := J7OthR.toQ .run .tower 0 1
  40989 lbl (OR ..) .anchor .plan (decide ×5) (chsW_hwin _) (hcFirst_O ..)`, `hcR..hcP := rfl`. New binders: `csL`,
  `skL`, `OR`. Axioms: only the three.

### Item 4 (part of `OR`): `hroot` at S (`BatRtS.hroot_S`). NO FINDING.

Every window of `wdB gSF (gBF .. gTL) hi` (any `hi`) sits on `rtJ .run .tower` (component by component, `rfl`).

Posted on the log: the gated pieces (g115), then "J7 gT / O / hcR..hcP FOR THE REDUCTION LANE" (g116) with names,
files and the remaining binders.

### Not done this session (status)

* `OR`'s fields other than `hroot` (`he hdis hround hstab hℓ eFst eLat heFst heLat bR hRw hRbud hTwF hTwL hcovL`):
  open; `BatWS`'s `_WS` lemmas give them from the components' `WinOK` (`hSok`, `hBok`, `hnb`), ranges, `EPot`,
  `RungTr`, and the replay budgets.
* `csL` / `skL`: the census lane's (its later cover's `ljCsF` at S); plug when posted (`hwL_F` is their `hwin`).
* `hBT`: `BatGTL.hBT_L` is at `vOCSE`; the reduction lane matches it to `ks9`'s `hBT` binder.

## Plan for the next session

1. A `J7OthR` twin without `hroot` (supply `hroot_S` in `toQ`), then `hRbud` (`bRJ NdI NdO`, `BatWS.hRbud_WS`),
   `hRw` (`hRw_WS`, `EPot` per component), `he` / `hround` / `hstab` (`wdS_ok`: the components' `WinOK`; tower kinds
   from `BatSW.winOK_ctJS` / `winOK_bindVS`), `hdis` (`hdis_WS` at `loSJ` / `hiSJ`), `hℓ` (heads bound `NRS`),
   `hcovL` (`hcovL_WS`, `RungTr`), `eFst` / `eLat` / `heFst` / `heLat` / `hTwF` / `hTwL`.
2. Plug the census lane's `csL` / `skL` into `ksJ7` when posted.

## Session 59

Started 2026-12-14. Merged: `claude/seal-j7b` @ `4bf10a0f4` (SBLb, SBAr, sj7b-g69), merge `cd0830f71`, no conflict.
`claude/seal-red`, `claude/seal-j7c`, the main line: nothing new.

| Commit | Files | Gate | Gate output SHA-256 |
|---|---|---|---|
| `81b1ead28` | `JRunSoundClosure/BatTwF.lean`, `BatOV.lean` | sj7-g118 PASSED (2,280 source modules; AXIOMS OK 2,196 modules / 64,896 decls; NONVACUITY OK 1,463; also built root `c09dd6175` and the merged J7b files) | `1eec3b3c3cc6230382249daec50f63d4cb3b619875f9decb7daa51b82977fef2` |
| `75f837354` | root import of BatTwF, BatOV | builds in the next gate | |

### Item 1 DONE: `hroot_S` wired (`BatOV`). Item 2 (part): `eFst eLat heFst heLat hTwF hTwL` at the final family. NO FINDING.

* **`BatTwF.vSum_eTBlock_le`** (generic): if every block's `j` window has the same error `csE W sk εmax toT`, the tower
  supremum `eTBlock Wd j` summed along ANY chain from `[]` is at most `potSk sk` (`vSumFrom_chargeC_nil_le`): the 26
  blocks charge the same positions, no factor 26.
* **`skS`**, **`skT_S`**: every block's first-rung tower skeleton at S is ONE list (`aT = 10`, `a₃S`, rounds `R2S`
  and error `errS` read only the block-independent first geometry, `B = 2^21`, `e = 524150`). Proved by ONE-SIDED
  normal forms (`R2_S`, `kr_S`, `eR_S`, `a3_S`, each `rfl` in seconds). HAZARD (new): a two-sided `rfl`
  `(jIk .. k).R₂h = (jIk .. 0).R₂h` (also `.errR`, `.R₃`) timed out at whnf (1.6M heartbeats): compare each side to
  an explicit normal form instead.
* **`eF_S`**: block `k`'s `.first` error at `wdB gSF (gBF .. gTL) hi` (any `hi`, `csL`, `skL`, every `A`) is
  `csE WS skS (capB .first·uJ) toTFK` (`HdisJ.wdB_e`, `BatHdS.hwT_F`'s `e_eq`, `skT_S`).
* **`potS_le`**, **`hTwF_S`**: `potSk skS = (7 + 3)·errS ≤ 10·capB .first·uJ` (`BatHgS.gk7`, `CapFbJ.errR_le_first`), so
  O's `hTwF` holds at `eFst := eFstS Wd` for every oracle and listing.
* **`hTwL_S`**: O's `hTwL` at `eLat := eLatS Wd` from two facts of the `.later` skeletons: `hskL : ∀ k, skL k = skL 0`
  and `hpotL : potSk (skL 0) ≤ budB .later·uJ` (the later cover's skeleton at `[]`; owner: the census/position lane
  with `csL`, `skL`). Not conclusions; satisfiable when the later schedule is block-uniform within the design budget.
* **`BatOV.J7OthV`** (O's nine fields left: `he hdis hround hstab hℓ bR hRw hRbud hcovL`), **`J7OthV.toR`**,
  **`ksJ7V`** / **`ksSUVJ7V`**: `BatKs.ksJ7` with `OR := toR .run .tower 0 1 40989 lbl (OV ..) (hroot_S ..) (hTwL_S ..)
  (hTwF_S ..)`. New binders `OV`, `hskL`, `hpotL` (replacing `OR`).

### Not done this session (status)

* `he hround hstab hℓ hcovL`: need `BatWS.wdS_ok` at the final family: `hSok` (`WdStgJ.wCen_ok`, `WinSGnI.wInLkG_ok`,
  `wInSdG_ok`, `WinSGnO.wOutLkG_ok`, `wOutSdG_okR` with their public premises), `hBok` (`BatMS.gRunSM_ok`: `hkF`,
  `hjpos`, `hdm`, `hdegS`/`hdgS` at `BatWX.DSk`, `hIO` = `BatIo.wIOS_ok`, `hTf` = `BatSW.winOK_ctJS`, `hTb` =
  `BatSW.winOK_bindVS`, `hTl` = the `.later` window's `WinOK` at `csL`/`skL`: a third fact for the census lane, via
  `CBTw.winOK_lj`), `hnb : nB k .bind < hiSJ k`; `hcovL` also `RungTr` on the rung kinds. Open.
* `hdis`: `BatWS.hdis_WS` at `loSJ`/`hiSJ` from the components' ranges. Open.
* `bR`/`hRw`/`hRbud`: `bR := RbudJ.bRJ NdI NdO`, `hRw` from `RwJ.EPot` per run-root component at S (the S twins of
  `ePot_wM`/`ePot_wLk`/`ePot_wSc`/`ePot_wRel`/`ePot_wIO`/`ePot_bindK2`/stage `ePot_w*`), `hRbud` from `NdI, NdO ≤ 1048000`.
  Open.

## Plan for the next session

1. `hRbud`/`bR`/`hRw` (EPot at S's components), then `hdis` (ranges at `loSJ`/`hiSJ`).
2. The final family's `WinOK` (`hSok`, `hBok` with the `.later` `WinOK` as the census lane's third fact), then
   `he`, `hround`, `hstab`, `hℓ`, `hcovL` (`RungTr`); `ksJ7` with `OV` discharged.

## Session 60

Started 2026-12-14. Merged: `claude/seal-red` @ `e9ac9267d` (carrying `claude/seal-j7b` @ `fab0d0c5f`: SBRq, SBHq, SBCq,
SBCqS), merge `a77aa39f7`, no conflict. `claude/seal-j7c`, the main line: nothing new.

| Commit | Files | Gate | Gate output SHA-256 |
|---|---|---|---|
| `b62086649` | `JRunSoundClosure/BatRwS.lean`, `BatDisS.lean` | sj7-g119 PASSED (2,286 source modules; AXIOMS OK 2,202 modules / 64,976 decls; NONVACUITY OK 1,469; also built root `75f837354` and the merged J7b files) | `0d253b234a5e7395787644946a00793b39c961f19d3937e216aa46bc4148d645` |
| `5eeb761cc` | root import of BatRwS, BatDisS | built by sj7-g120 | |
| `195dc28cf` | `JRunSoundClosure/BatOkS.lean`, `BatOkT.lean` | sj7-g120 PASSED (2,288 source modules; AXIOMS OK 2,204 modules / 64,992 decls; NONVACUITY OK 1,471; also built root `5eeb761cc`) | `1290e018e675a51de04f279dedb7e9a33317da8aa9dbe4147cd233b570e62c3d` |
| `2fe69a62c` | root import of BatOkS, BatOkT | builds in the next gate | |

### Item 1 DONE: `bR`, `hRw`, `hRbud` at the final family (`BatRwS`). NO FINDING.

* `bR := RbudJ.bRJ 267 666`. **`hRw_S`**: for EVERY bind cut `hi`, chain encoder, steps and head listing, every run-root
  window of `wdB gSF (gBF .. gTL) hi` is within `bRJ 267 666` (`RwJ.hRw_of_ePot`, `ePot_wdB`); no premise.
  - stage (`hSe_S`): census `ePot_wCen`; IN-C LogUp `scEps (15·2^19)`; IN-C slots/defines `scEps 267` (`NdJ.ndI_J` at
    `viDS`, `rcCx0`, `SWNum.hlw8_S/hti_S/hvoc_S/hlt12_S`); OUT-C LogUp `scEps (2·2^16)`; OUT-C `scEps 666` (`NdJ.ndO_J`
    at `voS cfg 0`, `SWNumO.hP_O/hdB_O/hllo_O/hldo_O/hltab_O/hlt12_O`);
  - block (`hBe_S`, any tower family): `M` at the salted extractor (`potMG`/`ePot_wMS`, the extractor is not read;
    `jpS_nFun` = 34); `Lk`, `Sc` (`QCntS.jpS_slots`) as at J; `Rel` at `SBFrR.DSF` (`ePot_wDefS`: the filter keeps a
    sublist of W16R2's layers, `hks_DSF`, `hdg_DSF`; `rel_nd`); `IO` at `ioSqS` (`ePot_wIO1`, `sqND_ioSq4` = 38);
    bind (`hTb_L`: `RwJ.ePot_bindK2` at `BatTwF.JkS`, `wT = 156`).
* **`hRbud_S`** = `NdJ.hRbudJ_J`.

### Item 2 DONE: `hdis` (`BatDisS.hdis_S`). NO FINDING.

At `wdB gSF (gBF .. gTL) (SBRg.hiSJ .. hhf ..)`, `hhf` the public pin (`FarDepSJ.hhf_of_pinS`): run-root block kinds in
`[loSJ k, hiSJ k)` (`hgr_S`: starts after `hdrLenS k = loSJ k`, ends at `eIS k ≤ hiSJ k`), the bind from `a₁S k − 1 ≥
hdrLenS k` (`hgb_L`), OUT-C from `hlS + 3` (`hgO_S`), spans ordered (`hrgSJ`), every span end `≤ hlS + 3` (`htop_S`).

### Item 3 (part): the final family's `WinOK` (`BatOkS`, `BatOkT`).

* **`hSok_S`**: every stage component of `gSF` is `WinOK` at `GsJ.εSJ s`, heads `nSS` (`MS` / `NOS`): premises the
  public pins `hU`, `hVV`, `hnI` (all already ks9 binders).
* **`hBok_S`** (any tower family `gT`): every block kind of `gBF .. gT` is `WinOK` at `εRunJ` / `nRunJ`, the tower
  kinds' `WinOK` as inputs; **`hBcap_S`**: the caps within `εJ` (`gRunJ_cap`).
* **`hTbOk_L`**: `gTL`'s bind window `WinOK` at `capB .bind · uJ`, heads `nBtS k` (`winOK_bindE`: `BatSW.winOK_bindVS`
  at `e = ljRad sh = 524150`, `B = 2^21`); **`hnb_L`**: `nBtS k < hiSJ k`.

### FINDING J7-s60 (blocker for `.first`'s `WinOK`, not shown false)

`gTL`'s `.first` window is `wK2 .. (csT (jIk k) .. runS ..) (skT (jIk k) ..)`: the rung `jIk k` (`jfJLG`) is built at
the BLOCK prover `(b4SSw .. k).A`, the window state `csT` reads the WINDOW RUN `runS`. The only `WinOK` route
(`BatSW.winOK_ctJS` → `CBTw.winOK_ct`) needs the reader family `hgy` (`FirstCtStab.gyF_fam`) at ONE prover: the
rung's `gYP` reads `proverLog (b4 k).A P`, the family reads `proverLog runS P` (checked: type mismatch at `hgy`; draft
`drafts/s60/BatOkT_withFirst.lean`). Options: (a) a twin of `winOK_ct` / `gyF_fam` with the rung's prover's log a
PREFIX of the run's (`BatPfx.b4SSw_pfx`), reads agreeing on the prefix; (b) build `.first`'s rung at the window run
(changes `BatHcO.hcFirst_O`'s chain, which reads `jIk` at the block prover). `he`, `hround`, `hstab`, `hcovL` wait on
it (and on the census lane's `.later` `WinOK`).

## Plan for the next session

1. Coordinator ruling on FINDING J7-s60; then `.first`'s `WinOK` (`hTf`), `BatWS.wdS_ok` at the final family
   (`hnb := hnb_L`), `he` (`he_WS` with `gSJ_cap`, `hBcap_S`), `hround`, `hstab`, `hcovL` (`RungTr`), `hℓ`.
2. `ksJ7V` with `OV` built from `hdis_S`, `hRw_S`, `hRbud_S` and the above; Sol's `.later` `WinOK` a named binder.

## Session 61

Started 2026-12-14. Merged: `claude/seal-red` @ `fbce6beb9` (RedCh, RedCh9, RedK10, FinSl10, sred-g114), merge
`1c318685d`; root-import conflict resolved keeping both sides. `claude/seal-j7b`, `claude/seal-j7c`, the main line:
nothing new.

| Commit | Files | Gate | Gate output SHA-256 |
|---|---|---|---|
| `6fa27b6d2` | `JRunSoundClosure/BatOkF.lean`, `BatWF.lean` | sj7-g121 PASSED (2,294 source modules; AXIOMS OK 2,210 modules / 65,038 decls; NONVACUITY OK 1,477; also built root `2fe69a62c` and the merged seal-red files) | `be871cd6db506cd866a7da309ffa7604b1ab1a5084d4e81bea03c366ef6e4a7b` |
| `abd7b4cc8` | root import of BatOkF, BatWF | built by sj7-g122 | |
| `265f1cc31` | `JRunSoundClosure/BatTmS.lean`, `BatCvF.lean`, `BatOVF.lean` | sj7-g122 PASSED (2,297 source modules; AXIOMS OK 2,213 modules / 65,054 decls; NONVACUITY OK 1,480; also built root `abd7b4cc8`) | `5d3d2968488312e47275827665abb947278632a25d2107461f7bc8a0b369dee7` |
| `52e29ff09` | root import of BatTmS, BatCvF, BatOVF | builds in the next gate | |

### Ruling on FINDING J7-s60 (option (a)): no prefix twin was needed. NO FINDING.

`FirstCtStab.gyF_fam` is generic in the prover. At the rung's own prover (the block prover `(b4SSw .. k).A`) it is
exactly the W2 family premise `hgy` of `CBTw.winOK_ct`; `csT` keeps reading the window run. The s60 mismatch came from
passing the window run to `gyF_fam`. **`BatOkF.winOK_ctE`** (generic) and **`hTfOk_L`** (gTL's `.first` WinOK at
`capB .first · uJ`, heads `nHS`). No new premise; the constant is unchanged.

### Items 2-3 DONE: `wdS_ok`, `he`, `hround`, `hstab`, `hℓ`, `hcovL` at the final family; `ksJ7W` with `OV` discharged. NO FINDING.

* **`BatWF`**: `εTL`/`nTL` (tower caps `capB j · uJ`; heads `nHS`, `nBtS k`, `itemCap`), `εBF`/`nBF`, `hBok_L`,
  **`wdF_ok`** (every window of `WdF = wdB gSF (gBF .. gTL) (hiSJ ..)` WinOK), **`he_F`**, **`hround_F`**,
  **`hstab_F`**, **`hℓ_F`** (`ℓ = NRS` on `chsW WdF`: `MS_le_NRS`, `NOS_le_NRS`, `eIS_le_NRS`, `bind_cut_le_NRS`,
  `cap_le_NRS`, `nHS = 1199`). Remaining input `hTl`: the `.later` window `wLS k` WinOK at `capB .later · uJ` /
  `itemCap` (Sol's `.later` item; heads bound holds on every output by `HpfxTJ.rungHdG_bnd`).
* **`BatTmS.termW_S`**: `RungTrJ.TermW` at the final pass `runP Pr (vOCSE2 ..)` for EVERY prover, for any rung window
  whose heads are S's gated rung heads (`rungHdG` at `jpS`, `nBS`, `loGS`/`hiGS`, key `cfg.key`) with start `≥ 1`.
  The gate comes from the nonempty gated heads (`rungHdG_of`), not from a trace (`rec0_SubG`: `rec0_SubT` with the
  gate as premise). Span end `hiGS k − 3`: the gate leaves room for the squeezes and the two terminal absorbs, so the
  run chain at the draws ends `≥ 4` items before `hiGS k`; this keeps block 25's run chain within `f = 40989`
  (`hiGS 25 − 3 = 40989`; at `hiSJ 25 = 40992`, `hi ≤ f` fails, so the plain `rungTr_of_termW` at `hiSJ` would not
  close).
* **`BatCvF`**: `rungTr_mono` (generic), **`hTr_F`** (`RungTr` on `.first` and `.later` of `WdF` at the final pass,
  `iP = 0`, `iA = 1`, `f = 40989`, roots `.run/.tower/.anchor/.plan`, span `[loSJ, hiSJ)`), **`hcovL_F`**
  (`BatWS.hcovL_WS`).
* **`BatOVF.ksJ7W`** / **`ksSUVJ7W`**: `BatOV.ksJ7V` with `OV := ⟨he_F, hdis_S, hround_F, hstab_F, hℓ_F, bRJ 267 666,
  hRw_S, hRbud_S, hcovL_F⟩` for every `(qa, A)`. Binder `OV` replaced by `hTl`.

Remaining binders of `ksJ7W`: the public pins (`hdom`, `hp`, `hL64`, `h64`, `hU`, `hK`, `h0`, `hWeights`, `hIn`,
`hOut`, `dBase`, `rJ tJ rB tB`, `hd0`, `hPV`, `hVV`, `hEF`, `hPv`, `hnI`, `hio`); the census/position lane's `.later`
items `csL`, `skL`, `hskL`, `hpotL`, `hTl`; the position lane's `hB hBi hBT`; the census lane's `co`; the window
fields `hcLaterF hcMF hcScF hcRelF hcLkF`; the adversary budget (`1 ≤ qa < 2^100`, `A.Bounded qa`).

## Plan for the next session

1. Plug Sol's `.later` items (`csL`, `skL`, `hskL`, `hpotL`, `hTl`) when posted; check `hTl`'s cap and bound match
   (`capB .later · uJ`, `itemCap`).
2. Satisfiability witnesses for `hTl` at the census lane's later cover, if the coordinator asks.

## Session 62

Started 2026-12-15 (UTC). Merged: `claude/seal-red` @ `3e43c00c9` (contains seal-j7 `8101e6d29`, seal-j7b `83efa0576`;
SBShF per-kind starts `sHM`/`sHL`, FINDING red-sH2) and `claude/seal-j7b` @ `e26e500f0` (SBKlR, SBLhB/SBLhS ...),
merge `d67c763c3`; `lake build ZK60Formal` on the merged tree: completed (5,667 jobs). The main line was already
contained.

| Commit | Files | Gate | Gate output SHA-256 |
|---|---|---|---|
| `7274e1196` | `JRunSoundClosure/BatGTG.lean`, `BatHcG.lean`, `BatTfG.lean` | sj7-g123 PASSED (2,322 source modules; AXIOMS OK 2,238 modules / 65,296 decls; NONVACUITY OK 1,505; also built the merged seal-red / seal-j7b files) | `670cdb66e57095371c0a686d1ee8105940071f22e061c528cb201e4840f10e53` |
| `85f676016` | root import of BatGTG, BatHcG, BatTfG | built by sj7-g124 | |
| `0b408f9a0` | `JRunSoundClosure/BatRkG.lean` | sj7-g124 PASSED (2,323 source modules; AXIOMS OK 2,239 modules / 65,304 decls; NONVACUITY OK 1,506; also built root `85f676016`) | `f30931c77bfd566fd9f4769cad141eab4f25b73f7040d12cd6d0160038b7b464` |
| `757661a3b` | root import of BatRkG | `lake build ZK60Formal` clean (5,671 jobs); next gate rebuilds it | |

### Item 1 DONE: BatGT generic in the block family (`BatGTG`). NO FINDING.

`chsFG gB wL`, `runSG gB wL`, `gTFinG gB wL` (BatGT's objects with the block family a parameter); `chsW_gTFinG`
over `hgB` (BatGT.gBF_rh's form); `chsFG_F` / `runSG_F` / `gTFinG_F`: at `gBF .. ZhS sHS eIS` they are BatGT's
objects (`unfold` both sides then `rfl` / `rw`; no rfl across different functions). `hgB_gBF`: hgB at `gBF` at ANY
start. Kind-wise families: `gBK sHK` (kind `j` of block `k` = kind `j` of `gBF .. ZhS (sHK j) eIS`), `gBK_S` (constant
starts give `gBF .. sHS`), `hgB_K`; for any `gB` with `hkw : ∀ gT k j, gB gT k j = gBF .. ZhS (sHK j) eIS gT k j`:
`hgB_kw`, `kw_first`/`kw_bind`/`kw_later` (tower kinds pass through), `kw_root`. Note: `RedKW.kw_bind` is a
different declaration in another namespace; always write `BatGTG.kw_bind`.

### Item 2 DONE: classification posted on the log (entry "CLASSIFICATION (red-sH2 option (a))").

No lemma needs the M / Lk windows empty: the run-kind facts (`hBok_S`, `hgr_S`, `hBe_S`) never read the start.

### Item 3 (part): own twins.

* `BatHcG`: `gTLG`, `gTLG_F`, `hhd_LG`, `hfirst_LG`, `hwL_FG`, `hBT_LG`, `hcFirst_OG` (all over `gB` + `hkw`).
* `BatTfG`: `eF_SG`, `hTwF_SG`, `hTwL_SG`, `hroot_SG`.
* `BatRkG` (gated sj7-g124): `hBok_Sh`/`hgr_Sh`/`hBe_Sh` (any start `sH`) and `hBok_SG`/`hgr_SG`/`hBe_SG`
  (gB + hkw).

Method (cheap, reliable): generate each twin from the gated source by text substitution (scripts kept in
`drafts/s62/tools/`: `mk_hcg.py`, `mk_tfg.py`, `mk_rkg.py`, `mk_rkg2.py`), check with `check_wt.sh` plus
`#print axioms` lines (a silent check prints nothing). Every check took 3-6 s and about 4.4 GiB.
Pitfall: `f (x := v) ..` also fills the conclusion's `∀ k j` binders; pass section arguments positionally instead.

## Plan for the next session

1. Copy twins (same method), in this order, each over `gB` + `sHK` + `hkw`:
   a. `BatOkF.hTfOk_L` -> `hTfOk_LG` at `gTLG` (statement swap only; the proof never names `runS`), `BatOkT.hTbOk_L`
      -> `hTbOk_LG`, `hnb_L` unchanged;
   b. `BatDisS.hgb_L` (`kw_bind`), `hdis_S` -> `hdis_SG` (uses `BatRkG.hgr_SG`);
   c. `BatRwS.hTf_L`/`hTl_L`/`hTb_L` at `gTLG`, `hRw_S`/`hRbud_S` -> `_SG` (uses `BatRkG.hBe_SG`);
   d. `BatWF` (`hBok_L` via `BatRkG.hBok_SG`, `wdF_ok`, `he_F`, `hround_F`, `hstab_F`, `hℓ_F`) -> `BatWFG` style file
      (check the name case-insensitively first);
   e. `BatCvF.hTr_F` / `hcovL_F` (tower heads by `kw_first` / `kw_later`).
   Keep each new file under about 300 lines; gate after each pair.
2. When the reduction lane posts the per-kind family (suggested: `BatGTG.gBK` at `sHK := (.m -> SBShF.sHM,
   .lk -> SBShF.sHL, else RedHk.sHS)`) and the twin of `RedG6.dry7g_badSUV` / `RedG9.ks9` over `gB`: twin
   `BatOVF.ksJ7W` / `BatKs.ksJ7` at it (`OV` fields from items 1a-1e). Check `hkw` is `rfl` there.
3. Plug Sol's `.later` items (`csL`, `skL`, `hskL`, `hpotL`, `hTl`) when posted (carried over from session 61).

## Session 63

Started 2026-12-15 (UTC). Merged: `claude/seal-red` @ `0d2b4af6c` (RedGk, RedG9k, RedK11, FinSl11, sred-g116),
fast-forward; `lake build ZK60Formal` on the merged tree clean. `claude/seal-j7b`, `claude/seal-j7c`, the main line:
nothing new beyond what seal-red carried.

| Commit | Files | Gate | Gate output SHA-256 |
|---|---|---|---|
| `3fbb60aae` | `JRunSoundClosure/BatOkG.lean`, `BatDRG.lean`, `BatWFG.lean`, `BatCvG.lean`, `BatOVK.lean` | sj7-g125 PASSED (2,332 source modules; AXIOMS OK 2,248 modules / 65,368 decls; NONVACUITY OK 1,515) | `4094fbb2ab0e163c89f24bef08c846682256a735c02c6f68f1d1be16254d23dc` |
| `6f77a1fcd` | root import of the five | `lake build ZK60Formal` clean; built again by sj7-g126 | |
| `e59561d4f` | `JRunSoundClosure/BatPsG.lean`, `BatOVP.lean` | sj7-g126 PASSED (2,334 source modules; AXIOMS OK 2,250 modules / 65,386 decls; NONVACUITY OK 1,517; also built root `6f77a1fcd`) | `a708d61853cbf8e6108d3889125afc6f5e2bbb6d812bab9e5e8c63f534ddee35` |
| `2ae535da2` | root import of BatPsG, BatOVP | `lake build ZK60Formal` clean; next gate rebuilds it | |

### Item 1 DONE: the copy twins over `gB` + `sHK` + `hkw` (`rfl` at `BatGTG.gBK`). NO FINDING.

* `BatOkG`: `hTfOk_LG`, `hTbOk_LG` (any `gB`; statement swap `gTL` -> `gTLG gB`, proofs unchanged).
* `BatDRG`: `hTf_LG`, `hTl_LG`, `hTb_LG` (any `gB`), `hgb_LG` (`BatGTG.kw_bind`), `hdis_SG` (`BatRkG.hgr_SG`),
  `hRw_SG` (`BatRkG.hBe_SG`). `hRbud` stays `BatRwS.hRbud_S` (generic in the family).
* `BatWFG`: `hBok_LG` (`BatRkG.hBok_SG`), `WdFK` (the family `wdB gSF (gB (gTLG .. gB)) hiSJ`), `wdF_okG`, `he_FG`,
  `hround_FG`, `hstab_FG`, `hℓ_FG` (caps/heads `BatWF.εTL/nTL/εBF/nBF`, family-free).
* `BatCvG`: `hTr_FG`, `hcovL_FG`. Method: `obtain rfl : gB = BatGTG.gBK .. sHK := funext (hkw ..)` at the start of the
  proof, after which the tower kinds pass through by definition and `BatCvF`'s proof text runs unchanged.

### Item 2 DONE: `BatOVK.ksJ7WK` / `ksSUVJ7WK` at `RedK11.ks11`. NO FINDING.

`OR := BatOV.J7OthV.toR .. OV (BatTfG.hroot_SG) (hTwL_SG) (hTwF_SG)` at `gB := RedK11.gBKS A`,
`sHK := RedGk.sHKS`, `hkw := rfl`. Removes `OR`; adds `hskL`, `hpotL`, `hTl` (as `BatOVF.ksJ7W` did). Binders
(checked by a meta listing): public, `csL skL hskL hpotL hTl`, `hB hBi`, `hcLaterF hcMF hcScF hcRelF hcLkF`.

### Item 3 DONE: the position-lane twins at the per-kind family (`BatPsG`), and `BatOVP.ksJ7WP`. NO FINDING.

* `BatPsG`: `blockHeadsH sH` (`SolPosRunS.blockHeads` with the start an argument; `blockHeadsH_S`: at `sHS` it is
  `blockHeads`, `rfl`), `blockHeadsH_count`, `blockHeadsH_prefix` (any start; `HpfxJ.headsRB_runG`); over `gB` +
  `hkw`: `gB_run_heads` (`∃ sI, heads = blockHeadsH (sHK j) k sI`), `hBi_nonbindG`, `hB_nonbind_finalG`; with `hhd`:
  `hB_finalG`, `hBiG`, `hB_EG`, `hBi_EG`; `hhdB_LG` (`rfl` at `gTLG gB`). No position-lane file edited.
* `BatOVP.ksJ7WP` / `ksSUVJ7WP`: `ksJ7WK` with `hB := BatPsG.hB_EG ..`, `hBi := BatPsG.hBi_EG ..` at
  `gBKS A`, `gTLG .. (gBKS A)`. Removes `hB`, `hBi`; adds nothing.

Remaining binders of `ksJ7WP`: the public premises (`hdom hWeights hIn hOut dBase rJ tJ rB tB hPV hVV hEF hPv hnI h0
hio`, `hp hL64 hU hbij hK`); the census lane's `.later` items `csL skL hskL hpotL hTl`; the five window fields
`hcLaterF hcMF hcScF hcRelF hcLkF`. A `sealSUV12` with `sound := BatOVP.ksJ7WP ..` (the reduction lane's FinSl file)
leaves those plus `hRValid hPins W`.

Method note: every twin was generated from the gated source by text substitution (scripts inline in the session),
checked with `check_wt.sh` and `#print axioms` (3 s, about 4.3 GiB each); dependents were checked after
`build_wt.sh` of the new modules. Pitfall: a Python f-string turns `NonVacuitySpec.{0}` into `.0`.

## Plan for the next session

1. If the reduction lane wants it: a `FinSl12`-style seal with `sound := BatOVP.ksJ7WP` (its file, or a Bat file on
   request).
2. Plug the census lane's `.later` items (`csL`, `skL`, `hskL`, `hpotL`, `hTl`) when posted; check `hTl`'s cap and
   bound (`capB .later · uJ`, `itemCap`) and `hskL`/`hpotL` against the posted skeleton.
3. Satisfiability witnesses for `hTl` / `hskL` / `hpotL` at the census lane's later cover, if the coordinator asks.
