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

## Plan for the next session

1. `ForestJT`: the forest roots at J (`ι`, `st` from the run, tower, anchor and plan keys and domains; `KeySepJ`),
   `hinj`, `hst`, the distinctness facts.
2. `WdJT`: the concrete `Wd` by cases on `JWin5`, each window the kind's data equations (block kinds from
   `CBBRB` / `CBBURB` at J's ranges `vSJ_ops_length` and the window cores' sub-protocol lists; tower windows from
   `LaterKWin` / `FirstCtAsm`; stage windows from `WinStL` / `WinStS` / `CBOut`; census from `IsCenWin`). Then `hroot`
   by `rfl`, `he` / `hround` / `hstab` per kind (`bRB_e`, `bRB_round`, `bRB_stab`), `hdis` (`CBForest.hdis_of_ranges`).
3. The covers, `hwin` / `hpfx` (`FinJ4F.hpfx_of_runHd_rb`), then the charges (`hRw`, `hRbud`, `hTwF`, `hTwL`).
