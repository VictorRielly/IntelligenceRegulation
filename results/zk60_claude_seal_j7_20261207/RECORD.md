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

No root imports yet (the gate builds every file under `formal/`).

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

## 2. `J7FixedStmtVerifyData` at J (started)

Discharged at J (`LaterCodeJ`, gate sj7-g4 PASSED): the census later-rung code premises `henc2 hd2 h22 hmca2`
(W2), `henc3 hd3 h23 hmca3` (W3), `hAJ hcaB hencB hdB h2B heBA` (BASE, `A = 2^15`), and `hcap` (`hcapJ`), at
`e = ljRad s`, `B2J = 2^18`, `B3J = 2^14`; with the distinct-points lemmas for `2^18`, `2^14`, `2^15`.

Plan for the twin (next session):
1. `J7FixedStmtVerifyDataT`: `J7FixedStmtVerifyData`'s fields without `εCen`, `hCen`, `hCenLe`, plus a census
   sub-structure (the census inputs of `jrun_JH4F_closed_JT`, `Xo := ⊥`) and the pins `hev`, `hX`; the theorem
   `jDeployed_knowledgeSound_JT` at `εJT` (in its own file, importing `J7DeployedSoundness` for `JDeployedStmtRelParams`,
   `jDeployedRel`, `jDeployed_verify_iff`). `hStmtReduce` and `hExtractSound` stay as in the audit (items 4, 5).
2. Field groups, in order: forest data and `hroot`, `hdis`, `hstab`; `he` / `hround` per kind from the window lemmas;
   `hwin` / `hpfx` (`FinJ4F.hpfx_of_runHd_rb`); the covers (`CBKindJ`, `hcFirst_jB`, `hcLater_jB`,
   `RunFSLog.ctInW_cov`); `rep`, `hposN`, `hrep`; `hBr`, `hcsIO`, `hSide`, `hRbud` (real counts for the `2^20`
   allowances), `hTwF` / `hTwL`; the census sub-structure (`PreOC`, `hPre_*`, `LaterFactsE`).

## 3. LogUp size (not started)

`ConstJ.capB .lk = 37774697` is the literal `N + 2M + 1` with `N + 2M = 37774696` from the cost analysis
(`results/zk60_claude_constant_cost_20261205/README.md`); to derive from J's installed lookup sizes.
