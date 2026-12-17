# ZK-DX lane record (piece [D], later tower switches)

Branch `claude/seal-zkdx`, from `claude/seal-zkd` fast-forwarded to `sol/seal-zkb@22887a50d`
(read-only use of the privacy lane's SolB1D* modules). Contract: the coordination-log entry of
2026-12-17T06:31:53Z (all 54 later source-validity and carry-matrix applications).

## Site map

27 towers (joint + 26 blocks) x 2 later switches, all inside `B1TowerSuffix.suffixFixedProg`:

| switch | program | data / batch / coins | point offset | fill |
|---|---|---|---|---|
| W2 -> W3 (masked) | `laterRungFixedProg <w2,w3> tidW3` | `c1 = (r1.2.1, r1.2.2)`, any `b2`, `coins.secondSwitch` | `base2` (fold at `base2 + 6`) | joint 771, block 735 |
| W3 -> W4 (BASE) | `laterRungFixedProg <w3,w4> tidW4` | `r2.2.1`, `r2.2.2`, `coins.thirdSwitch` | `base3 = base2 + laterRungLen <w2,w3> tidW3` (fold at `base3 + 6`) | joint 773, block 771 |

Joint: tag `.jointOpen`, NTT log 21, shapes `jJointW2Shp/W3/W4` (= `OutWire.shield3bOutJointGeo.later`).
Blocks: tag `.blkOpen`, NTT log 21, shapes `jBlockW2Shp/W3/W4` (= `ZK60.J.Blk.laterV2`), every `k`, any `bga`.

## Modules

- `ZkSDXRung.lean`: generic one-rung lemmas.
  - `zkdxW old v fb` = public row weights `rowEqWeight old.rowVars (towerProgRho v fb) (rowBits old.rowVars i)`.
  - `zkdxMaskedPost` / `zkdxBasePost`: post-conditions on the next source (sourceRowsOk, exact U,
    carried data matrix = `towerPackCells` at `AstParams.matrixLayout (towerPack_capacity ..)`,
    fresh pad matrix).
  - `zkdxMaskedNextF` / `zkdxMaskedNext` / `zkdxBaseNext`: the fold/switch wrapper from any source
    valid at `old` with U field `U ++ UP`.
  - `zkdxLaterProj`: the ORIGINAL later rung's next source = the wrapper at `base + 6`.
  - `zkdxLaterMasked` / `zkdxLaterBase`: one ORIGINAL later rung, any committed input / batch / tree id.
  - `zkdxSuffixAddress`: suffix result = r2 at `base2`, r3 at `base3`, base line at `base3 + laterRungLen <w3,w4> tidW4`.
- `ZkSDXSites.lean`: instances.
  - membership of the installed transitions with the finite-type fills (`zkdx_{joint,block}_{src,w2,w3}_mem`);
  - cores over abstract `c1` and `coins = idealTowerCoins orig fill1 t z` (`zkdxJointTail`, `zkdxBlockTail`,
    `zkdxJointFirst`, `zkdxBlockFirst`);
  - sites at the SAME `dSampleStatic x cs` with no caller premise: `zkdx_joint_later`,
    `zkdx_block_later` (the 54), `zkdx_joint_first`, `zkdx_block_first` (the 27 first-switch carried matrices,
    optional corollary).

First-source invariants are discharged by `SolB1DTowerArrays.towerArray_joint_stage / block_stage`,
`towerArray_joint / block`, `towerArray_*_projection` and `SolB1DTowerCoins.towerCoins_sample_joint / block`.
The BASE mask message / pads (`tailBaseCoins .1 / .2.1`) are untouched here and remain the separate
slices of `SolB1DTowerCoins.towerCoins_tail_views`; salts are the sample's own.

## Gates

- szkdx-b1: dependency build (SolB1DTowerArrays), pass.
- szkdx-c1..c8: single-file checks; final drafts pass (Rung 4 s, Sites 14 s, peak 4.4 GiB).
- szkdx-b3: module build, pass. szkdx-ax1: all 25 declarations use only propext / Classical.choice / Quot.sound.
- szkdx-g1: full gate, see the commit entry.

## Remaining

Nothing in the contract remains open. Not done here (the privacy lane keeps it): weights / terms,
columns / wires / BASE line, block root cuts, frames, build / hdecomp_some / Dp / seal.
