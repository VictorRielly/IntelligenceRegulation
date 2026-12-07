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
