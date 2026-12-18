# Neutral names for the agent-named Lean modules (D112, D114), 2026-12-18

Written by a Claude lane (the coordinator). Victor's ruling, 2026-12-18 (D114): a Claude lane renames all 127 agent-named
Lean modules before they are published. Base: `3947e747b`. Branch: `claude/neutral-rename`.

## What changed

Names only, plus one comment. No statement, proof, number or protocol parameter was edited.

| Old | New | Modules |
|---|---|---|
| `SolB1D*` | `ZkDec*` | 83 |
| `SolPos*` | `OpnPos*` | 18 |
| `SolComp*` | `HonComp*` | 4 |
| `SolColl*` | `HshColl*` | 3 |
| `SolLatCoverG`, `SolLatHeadsS` | `LatCoverG`, `LatHeadsS` | 2 |
| `SolSealB1J` | `CmbSealB1J` | 1 |
| `AstOpen*` | `SltOpen*` | 13 |
| `AstAdmJoint`, `AstParams`, `AstBindS` | `PrvAdmJoint`, `PrvParams`, `PrvBindS` | 3 |

Declarations: `astJoint*`, `astBlk*`, `astQs`, `astKs`, `astHostCoeffs*` are now `prv…`; `ofAst*` is `ofPrv*`;
`zkdxw_ast_*` is `zkdxw_prv_*`.

The one comment edit is the docstring of `lnk_longest_absorb` (`JPrivacy/JConstsLinkJ.lean`): "The longest input" became
"The longest listed candidate", because the list is the exporter's and not a census of every hash call.

The combined seal is now `jDeployedSUV_productionReadyL15` in module `ZkDecSeal` (was `SolB1DSeal`).

**Not changed:** comments that mention an agent in prose (these were already public), and older records, which keep the old
names. Read them with the table above.

## Checks

| Check | Result |
|---|---|
| Inverse name check, all 2,613 files under `formal/` (`rename.py check`, sha256 `506d8e2014b8a0e61ecc0dfcc1980324f21e9afcba9157796f06ad15213c7ab0`) | PASS: 127 files renamed, 4,708 names replaced, 201 files with changed text, one declared comment edit, nothing else |
| The same check on tampered trees | fails, as it should, on a changed proof, a dropped file, an added file and a returned agent name |
| Full Lean gate on the renamed tree (label `neutral-g1`, log sha256 `1e7a21d121f70fe34bd87b2f84404bac99e0b3c811944ec2da6e84189390b62f`) | PASSED: no `sorry`; 2,523 modules and 75,759 declarations, the same counts as the last gate before the rename; only `propext`, `Classical.choice`, `Quot.sound` |
| `JPrivacy/JDeployedConstsJ.lean` | unchanged (sha256 `daa1387e…`), so the production weights certificate still applies; `scripts/zk60_check_j_consts.py` PASS |

The gate skips one corpus check (`CoverW16MCheck`) because its data files are not on this machine; earlier gates skip it too.
Independent reviews of the committed bytes (D107) are recorded in the status page when they are in.

## How to repeat the name check

```
python3 results/zk60_claude_neutral_rename_20261218/rename.py check . 3947e747b HEAD
```

It undoes the name map on every file under `formal/` and compares the result with the base commit byte for byte. It also
fails on a missing file, an extra file, or an agent name left in an identifier or a file name.
