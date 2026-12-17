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

# Second contract: outgoing coefficient-word algebra (all 6 installed transitions)

Contract: the coordination-log entry of 2026-12-17T06:54:52Z (outgoing native weight algebra and
public-reader instances). Coefficient algebra only: the pairs are the typed public reader draws,
not the `.res` pairs of arbitrary OracleData.

## Transitions

| transition | old -> next | fill | Rung a | capacity |
|---|---|---|---|---|
| joint src | `jJointSrcShp -> jJointW2Shp` | 15823 | `ZK60.J.sourceRung` | `towerPack_capacity .. (Or.inl zkdxw_mem_jsrc)` |
| joint W2 | `jJointW2Shp -> jJointW3Shp` | 771 | `ZK60.J.w2` | `.. (Or.inl zkdxw_mem_jw2)` |
| joint W3 | `jJointW3Shp -> jJointW4Shp` | 773 | `ZK60.J.w3` | `.. (Or.inr zkdxw_mem_jw3)` |
| block src | `jBlockSrcShp -> jBlockW2Shp` | 32203 | `firstRungV2` | `.. (Or.inl zkdxw_mem_bsrc)` |
| block W2 | `jBlockW2Shp -> jBlockW3Shp` | 735 | `w2V2` | `.. (Or.inl zkdxw_mem_bw2)` |
| block W3 | `jBlockW3Shp -> jBlockW4Shp` | 771 | `w3V2` | `.. (Or.inr zkdxw_mem_bw3)` |

Guards derived inside (by `decide`): `old.codeLog <= 21`, `old.width < 2^64`,
`a.foldRounds = old.rowVars`; `Rung a` fields equal the Shp fields definitionally; positions are
on the domain from their type; U end + pads <= cells from the capacity proof.

## Modules

- `ZkSDXW1.lean` (generic): `zkdxw_words_eq` (a canonical list whose claim `dotK` on every cell
  reading is `sum f j * y j` is `idealExtWords f`), `zkdxw_dotK_ideal`, `zkdxw_layout_sum`
  (row-major claim at `matrixLayout` in data / pad / U / U-pad / fill order), `zkdxw_bat_claim`
  (closed form of the model claim), `zkdxw_native_gen` (ORIGINAL `generatorWeights` succeeds on the
  typed pairs; its claim through `towerDomain_eq_code`, `divK_eq`, `toK_ofK`), `zkdxw_generic`.
- `ZkSDXW2.lean`: the six `zkdxw_{joint,block}_{src,w2,w3}` (any `d : RungDraws a`, any `W`, no
  premise), `zkdxw_matrix_base`, and the six `zkdxw_ast_*` at AstParams' own `.P` (also: `out` is
  the next rung's retained `.P.w` row-major, or the BASE row through the rung's `baseLayout`).
- `ZkSDXW3.lean`: `ZkdxwJoint`, `ZkdxwBlk` (the raw statements, bundled), `zkdxw_towSideAt`
  (for every `W v`: joint at `(towSideAt ..).jdOf W v`, every block `k` at `.bdOf W v k`).

Point convention: the contract's `idealExtWords d.rho` is read as
`idealExtWords (fun i : Fin a.foldRounds => d.rho i)` (the native fold point has `a.foldRounds`
coordinates).

## Gates (second contract)

- szkdx-c9..c16: draft checks (combined file, 3-4 s each, peak 4.4 GiB); c13 negative control of
  the checker (planted error caught).
- szkdx-b4: module build ZkSDXW1/2/3, pass.
- szkdx-ax2: 49 declarations; 48 use only propext / Classical.choice / Quot.sound, 1 uses none.
- szkdx-g2: full gate, see the commit entry.

## Remaining (second contract)

Nothing open. Not claimed: `.res` weights of arbitrary OracleData equal the model (Sol keeps the
`.res` pairs / indices / columns, first-rung addTerms vs cf, incoming coefficient threading, census,
wires, build / hdecomp / Dp / seal).

# Third contract: BASE line at the deployed fixed-answer program

Contract: the coordination-log entry of 2026-12-17T08:20:06Z (audit 08:11:13Z, concern 1 / open item 2).
Branch merged `sol/seal-zkb@97bf1d9e7` (read-only) first.

## Map of `baseLineFixedProg` (B1TowerSuffix:1054) at fixed answers, from point `base`

| step | points | value at fixed answers |
|---|---|---|
| mask commit `commitTowerTreeFixedProg tidMask (s.withRole .baseMask)` | `treePtLen tidMask` | `<s', root of levelsOfV v d base, enc(coins.message, coins.pads), coins.salts, merkleLevelsToArrays (levelsOfV v d base)>` |
| 4 head absorbs | 4 | transcript only |
| challenge | 1, at `base + treePtLen tidMask + 4` | `lam = challengeFp2Of (v ..)` (`zkdxBaseLam`) |
| 2 response absorbs | 2 | transcript only |
| indices | `(checks+3)/4`, from `base + baseLineIdxOff tidMask` | `decodeChIdx s.domain s.checks` of those words (`zkdxBaseIdx`, `zkdxBaseSample`) |
| columns | 0 | `mapM (opening data.oracle, opening odMask)` |

## Modules

- `ZkSDXBase1.lean` (generic):
  - readings `zkdxRead`, `zkdxRead_matrix`, `zkdxRead_ideal`, `zkdxRead_words`;
  - `zkdx_dot_read`: the original masked target for ANY weight list (no length premise);
  - `zkdx_open_res`: fixed-answer oracle openings = `towerBaseColumn` (words via a native commit at a
    dummy oracle with the same rows; stored path on the fixed-answer tree; same salt);
  - `zkdxBase_fields`: field form of `baseLineFixedProg(..).res(H,v,base).1`;
  - `zkdxBase_res`: res `.1` = `towerBaseProofOfView` of `baseView` at `zkdxBaseLam`, `zkdxBaseSample`,
    the readings of batch weights / data words / (coins.message, coins.pads, data pads), the data
    oracle's tree and salts, the fixed-answer mask tree and coins.salts. Premises (exported facts):
    `sourceRowsOk s data.source`, `data.oracle = (commitTowerTreeFixedProg .. tidD s s.maskWords data.source saltD).res H v bD`,
    `TowerBase.BaseCoinsOk s coins`, role / rows / depth equations.
- `ZkSDXBase2.lean`:
  - `zkdx_later_oracle`: later rung `.2.1.oracle` = original commit res of its own `.2.1.source` at `base + 6 + 2*rowVars`;
  - `zkdxBaseCut`: suffix BASE field = baseLine res on the SAME `r3.2.1 / r3.2.2 / coins.base` at `base4`;
    `r3.2.1.oracle` commit fact; implication (source fact, coin shapes) -> reconstruction;
  - `ZkdxJointBaseEq` / `ZkdxBlockBaseEq` (claims), `zkdxJointBaseCore` / `zkdxBlockBaseCore` (abstract c1, coins);
  - `zkdx_joint_base`, `zkdx_block_base`: at the SAME `dSampleStatic` sample, installed tree ids, BASE sample
    `tailBaseCoins`, NO caller premise (stage source = the tower arrays' sampler sources);
  - OPEN producer input: `ZkdxBaseJointSourceOpen x cs src : src = towerArrayJoint ..`,
    `ZkdxBaseBlockSourceOpen x cs k bga src : src = towerArrayBlock .. k bga`; transport corollaries
    `zkdx_joint_base_actual`, `zkdx_block_base_actual`.

## Gates

- szkdx-b4/b5/b6 dependency and module builds pass; szkdx-c9..c17 single-file checks (Base1 14 s, Base2 5 s, peak 4.4 GiB).
- szkdx-ax3: all 41 declarations use only propext / Classical.choice / Quot.sound.
- Hazards found: (1) a let-fvar (from `intro`) compared against its expansion, or abbrev vs geometry
  projection spelling (`jJointW4Shp` vs `G.w4`) inside `PProg.res` arguments, ran to whnf timeouts;
  fixed by a generic cut over explicit shapes with `hG : G = <s2,s3,s4>` and claims packaged as defs.
  (2) `exact zkdxRead_ideal _` against `idealBaseMaskCoins ..` unfolded `List.ofFn` (max recursion);
  use the rfl field lemmas `zkdx_ideal_message/pads` and `zkdxRead_ideal_eq`.
- szkdx-g3: full gate, see the commit entry.

# Fourth contract: the 54 ORIGINAL later FoldP packets

Contract: the privacy lane's `LaterPackets-CONTRACT.md` (33 lines) and its log entry of
2026-12-17T09:53:15Z. Branch merged `sol/seal-zkb@fb825a6a4` (read-only, `SolB1DFirstFold`) first.

## Target (each tower)

`r2 = (laterRungFixedProg L hL cs tk 21 <s2,s3> tid3 c1 b2 coins.secondSwitch).res zeroH u base2`,
`r3 = (laterRungFixedProg .. <s3,s4> tid4 r2.2.1 r2.2.2 coins.thirdSwitch).res zeroH u base3`,
`base2 = jointSuffixPos jointBase` / `blkSuffixPos k (blkBase k)`, `base3 = base2 + laterRungLen <s2,s3> tid3`,
`c1 = <r1.2.1, r1.2.2>` the ORIGINAL first FoldW2 output at tree `.inr .jointW2` / `.inr (.blkW2 k)`
(any source oracle metadata, coefficient array, target / sum / eps / transcript, answers, base),
`coins` the SAME `dSampleStatic` tower coins, `V = (astJointTail jd / astBlkTail bd).view D2 (proofCoins ..)` tail.
Conclusion: `r2.1.fold = firstFoldOfView V.1 ∧ r3.1.fold = firstFoldOfView V.2.1`.

## Modules

- `ZkSDXPkt1.lean` (generic rung):
  - `zkdxPkt_fold`: one ORIGINAL later rung's FoldP = `firstFoldModel C D (eps at base+5) (rho from base+6) U`
    (`towerProg_later_fold` + `firstFold_packet`; any installed shape);
  - `zkdxPkt_draws` (the `draws` block at fixed answers: scalar at `b+1`, pairs keep every position);
  - `zkdxPkt_open` / `zkdxPkt_openAt` / `zkdxPkt_gens_map` (fixed-answer commitments open at every
    position; the generator list keeps every decoded index);
  - `zkdxPkt_out_res`, `zkdxPkt_out`: closed form of the ORIGINAL later rung's outgoing weights
    (`laterWeights` of `generatorWeights` on the fixed-answer pairs, folded coefficients, public points,
    `draws` scalar, public epsilon), from canonical batch / data / pads and an opening oracle.
- `ZkSDXPkt2.lean`: the named producer predicates `ZkdxLaterHeadOpenJ/B`, `ZkdxLaterBatchOpenJ/B`
  (exact contract form); `zkdxPktJointCore`, `zkdxPktBlockCore` (abstract `c1`, `z`, coins; W3's incoming
  weights derived from the ORIGINAL W2 rung output via `zkdxPkt_out` + gated `zkdxw_ast_*_w2`);
  satisfiability of the batch input at the retained matrix's row-major words.
- `ZkSDXPkt3.lean`: first-output facts at the SAME `proofCoins` tail (`towerCoins_*_installed`),
  the first-output oracle's openings, draw-record positions (`towSideAt_jdOf` / `_bdOf`), and the sites
  `zkdx_joint_packets`, `zkdx_block_packets` (all 26 blocks, any H draw `bga`); packaged
  `ZkdxPktJointOk` / `ZkdxPktBlockOk` with `zkdx_joint_ok` / `zkdx_block_ok`; NV at `admRunS`.

## Inputs remaining

ONLY the two named producer predicates per tower kind (hypotheses of the site theorems, no model
field). Everything else (source validity, U, pads, fill, coin transport, oracle openings, draws,
r3 coefficients) is derived internally. No extra producer type was needed.

## Gates

- szkdx-b7 dependency build; szkdx-c18..c40 draft checks (combined files, peak 4.46 GiB);
  szkdx-b8 module build ZkSDXPkt1/2/3.
- szkdx-ax4: 66 declarations, all within propext / Classical.choice / Quot.sound.
- Hazards: (1) a concrete-geometry `rfl` for the FoldW2 oracle timed out at whnf; generic over `g` /
  `G` it is instant (instantiate after). (2) An unassigned `?c1.source` in a core application ran to a
  whnf timeout; name the first output with `obtain ⟨r1, hr1⟩ : ∃ r1, r1 = .. := ⟨_, rfl⟩` and pass
  `c1` explicitly. (3) Anonymous-constructor proofs against `idealExtWords` (`List.ofFn`) hit max
  recursion; `dsimp only [def]` first. (4) `dsimp only` reducing a `Committed` projection on one side
  only made the packaged-claim `exact` time out; keep both spellings unreduced.
- szkdx-g4: full gate, zk lean PASSED (AXIOMS OK); files sha256 f5c48f84 / c831d5a5 / fd94afd2, root 4695d309.
  Commits 5f8327c69 (ZkSDXPkt1/2/3), root imports and this record follow it.

# Fifth contract: ORIGINAL columns, roots, paths and salts (all 81 sites)

Contract: `Columns-CONTRACT.md` (the privacy lane's decomposition drafts), coordination-log entry
2026-12-17T11:21:12Z. Branch fast-forwarded to `sol/seal-zkb@23b021a07` (read-only use).

## The restorer (ZkSDXCol1)

- `zkdxCol s uWords tree salts position D P U UP : Col`: words `zkdxColWords` at
  `TowerColumn.pointK s.codeLog position`, salt `salts position`, path
  `SolB1DTowerBase.towerBaseStoredPath s.codeLog tree position`.
- `zkdxColWords`: for each data row `r` (`List.finRange s.rows`), `zkdxLane (zkdxExt s.role)` of
  `rungEval (D r) (P r) z` (`c0` of the canonical `ofK` word, plus `c1` for w2 / w3 / w4 / baseMask);
  then, for h / joint / w2 / w3 (`zkdxWantU`), `zkdxLane true` of `rungEval (uWord U) UP z`.
  No encoder, no column equality. `zkdxExt_eq` / `zkdxWantU_eq` tie the role tables to the
  original private `extRows` / `wantMask`.
- `zkdxCols` = `List.ofFn` over ordered positions (duplicates kept).

## Generic theorems (ZkSDXCol1)

| theorem | content |
|---|---|
| `zkdxCol_lane` | two encoded lanes of a canonical row at a domain position = `zkdxLane` of its `codeK` |
| `zkdxCol_codeK` | `codeK` = `rungEval` of any K-reading of message / pads |
| `zkdxCol_words` | physical encoded words of a source passing `sourceRowsOkWith` = restorer words at its readings |
| `zkdxCol_meta` | commit res: shape `s`, root / tree of `levelsOfV v (jTreeDepth tid) base`, salts |
| `zkdxCol_open` | generic opening: every `position < s.domain` opens to the restorer |
| `zkdxCols_openAt` / `zkdxCols_pairOpen` / `zkdxCols_ofFn` | ordered opening loops |

## Sites

| file | theorem | sites |
|---|---|---|
| ZkSDXCol2 | `zkdx_joint_first_cols` (+ `zkdx_joint_source_meta`) | joint first cols at the accepted `sourceSeal` |
| ZkSDXCol2 | `zkdxColBlockFirstCore`, `zkdx_block_first_cols`, `zkdx_block_first_cols_at` | 26 paired A / H first cols |
| ZkSDXCol2 | `zkdxCol_joint_w2_root`, `zkdxCol_block_w2_root`, `zkdxCol_prefix_A/H` | W2 roots, prefix oracles |
| ZkSDXCol3 | `zkdxColLater_res`, `zkdxCol_later_idx`, `zkdxColLater` | one original later rung |
| ZkSDXCol3 | `zkdxColJointLaterCore`, `zkdx_joint_later_cols` | joint r2 / r3 cols + next roots |
| ZkSDXCol3 | `zkdxColBlockLaterCore`, `zkdx_block_later_cols` | 26 blocks x r2 / r3 cols + next roots |

Derived internally: joint source / oracle (`stageSource_joint`, `headAt`), joint source validity
(`towerArray_joint_valid`), A / H validity (`dSampleStatic_invariants.blkSrcAOk / blkSrcHOk`, H at the
union `jBlkFirstGeo.uWords`), first W2 validity / U (`zkdxPkt_joint_head` / `block_head`), r2.2.1
validity (`zkdxJointTail` / `zkdxBlockTail`), oracles (`zkdxPkt_*_oracle`, `zkdx_later_oracle`),
positions (`firstBatch_index_reader`, `zkdxCol_later_idx`). No producer family used.

## Gates (fifth contract)

- szkdx-b5: dependency build, pass. szkdx-c17..c25: draft checks (combined, 4-19 s, peak 4.4 GiB).
- szkdx-g5: full gate PASS (build; NONVACUITY OK 1763 owned; AXIOMS OK 2496 modules / 74634 decls;
  names OK; J4 / J5 corpus OK). sha256 prefixes: ZkSDXCol1 12690e68, ZkSDXCol2 d7e6b419,
  ZkSDXCol3 ebc579cb, root 4f4da442. Commits f05a2bb4d (files), 49d6cd096 (root imports).
- szkdx-ax5: 51 new declarations, all only propext / Classical.choice / Quot.sound (3 use none).

## Non-vacuity (fifth contract)

- Col1: REAL passing source (`zkdxNVShp`, `zkdxNVRows`, `sourceRowsOkWith` by `decide`): encoded words at
  position 3 = restorer words; control: dropping the pad row fails the original check, position 8 is off-domain.
- Col2: block 0's decoded first positions = the current reader's; control: A has no U lanes, H has two.
- Col3: joint W2 -> W3 decoded positions = the current `laterAt` reader's; control: W2 and W3 codes differ.

## Remaining (fifth contract)

Nothing open. Not claimed (the privacy lane keeps it): packet consumption, parent cuts, the final
transport of native matrix readings to the current retained views, full tower bytes and model.

# Sixth contract: actual native END and BASE composition (joint and all 26 blocks)

Contract: the privacy lane's EndBase contract (closes the two CONCERNS of the cross-model audit of
piece D, part 4: nothing consumed `baseAt_*`; no suffix cut from the end programs to the later
rungs and BASE). Dependency: the privacy lane's original tower byte assembly (`SolB1DTowerBytes`,
root fcfd5382e), merged read-only (fast-forward). Files: NEW `ZkSDXEnd1.lean`, `ZkSDXEnd2.lean`.

## Statements

| name | file | content |
|---|---|---|
| `zkdxEnd_second` / `zkdxEnd_third` / `zkdxEnd_base` | End1 | projection identities of `towerBytesSuffixAt`: `.1.second` / `.1.third` / `.1.base` are the original later rungs / BASE line at the suffix positions (`rfl`; third takes any spelling `T23` / `T34` of the pairs) |
| `zkdxEnd_joint_pos` | End1 | the computed joint `b4` = `ZkSDRead.jointSuffixPos base` |
| `zkdxEnd_block_pos` | End1 | the computed block `b4` = `ZkSDRead.blkSuffixPos k base` |
| `zkdxEndJointAt` / `zkdx_end_joint_at` | End1 | generic joint predicate and helper (input: the stage-source BASE result for every first-fold input; discharged below) |
| `zkdxEndJointOk` / `zkdx_end_joint` | End1 | joint at the run: source `e.stages.block.1.owner.sourceSeal.source`, claims / outer of the SAME `outEndAt` as `packetsAtJointOk`, `s.joint.switch`, `tailBaseCoins tJ ..`, `H = 0`, `u = extend (vJ B W v)`, `jointBase`; premise: `EndsOk` only; consumes `baseAt_joint` |
| `zkdxEndJointReady` / `zkdx_end_joint_ready` | End1 | `towerBytesReady` and the joint, at one `Ends` (`include ha`) |
| `zkdxEndBlockAt` / `zkdx_end_block_at` | End2 | generic block-`k` predicate and helper |
| `zkdxEndBlockOk` / `zkdx_end_block` | End2 | block `k`, ANY `before` / claims / outer: `a = <blkSrcA (s.middle k), am.2.1>`, `h = <blkSrcH (s.middle k) hh.1, hh.2.1>` from the original A/M and H prefix programs at `jBlkBase + jBlkLen * k`; `hh.1 = blkBgaAt u k`; union source = `towerArrayBlock .. (blkBgaAt u k)`; `zkdxEndBlockAt` at `(s.middle k).tower`, `tailBaseCoins (tB k) ..`, `blkBase k`; no premise; consumes `blockSource_native` and `baseAt_block` at the SAME `hh.1` / `am.2.1` / `hh.2.1` |
| `zkdxEndReady` / `zkdx_end_ready` | End2 | joint ready and all 26 blocks at one `Ends` |

Each `zkdxEnd*At` predicate states, with every name exactly as in `towerBytesJointAt` /
`towerBytesBlockAt` (`ws` / `prep` / `ep` / `fw` / `idx` / native batch `nb2`, `c1 = <fw.2.1, fw.2.2>`):
`b4 = base2` (the suffix position); (joint only) `prep.2.2.1 = source.source.u.take maskWords`;
the installed tower call's WHOLE `.res` = `towerBytes*Finish hL first ws.2 tail H u (base2 + suffixLen ..)`
with `tail = towerBytesSuffixAt .. c1 nb2 coins H u base2`; `suffixFixedProg .. .res = tail`;
`tail.1.second = r2.1`, `tail.1.third = r3.1` (r2 / r3 spelled as in `packetsAt*NativeOk`);
`Zkdx*BaseEq .. c1 nb2 coins c H u base2`; and `tail.1.base` = the exact native-r3
`towerBaseProofOfView (baseView ..)` right side of `Zkdx*BaseEq` (W4 data / weights / BASE sample /
mask tree / salts / coins unchanged, no native `proveBaseLineR`).

## Proof notes (hazards met)

- Kernel / elaborator blow-ups (deterministic timeouts, 32 GiB) came from let-variables introduced
  by `intro` over program results: the checks then unfold the programs. Fix: `dsimp only` (zeta),
  rewrite with `towerBytes_native` and the position lemma, then `generalize` every program result
  (ws, prep, ep, fw, idx) so every remaining check is syntactic.
- The W3 projection against `<jJointW2Shp, jJointW3Shp>` (abbrev spelling) timed out through the
  `Nat` offset `laterRungLen ..`: the projection lemma takes explicit `Trans` spellings (`rfl` at use).
- The actual-run block theorem must not `intro` the prefix lets; `exact` on the unfolded goal works.
- A control stated inline in a spec timed out on `exact`; packaged as a def (`zkdxEndControl`).

## Gates (sixth contract)

- szkdx-b6: dependency build (SolB1DTowerBytes, SolB1DBaseAt), pass.
- szkdx-c26..c47: draft checks and bisections (each 3-25 s; two bisections hit the 32 GiB cap and were
  stopped by the guard; the installed proofs check in 3 s at 4.4 GiB).
- szkdx-ax6: 33 new declarations, all only propext / Classical.choice / Quot.sound.
- szkdx-g6: full gate PASS (build; NONVACUITY OK 1767 owned; AXIOMS OK 2502 modules; names OK;
  J4 / J5 corpus OK). sha256 prefixes: ZkSDXEnd1 4fca13ab, ZkSDXEnd2 0761f8aa, root a26dd3f4.
  Commits 51a321d06 (files), 169d44e97 (root imports); `git diff HEAD -- formal` empty.
- szkdx-j10: J10 audit fcfd5382e..169d44e97 PASS: 2 modules, 33 decls, 19 theorems, both NV STRONG,
  0 fails / warnings / spotlights.

## Non-vacuity (sixth contract)

- End1: REAL admRunS accepting vector: one `Ends` with `EndsOk`, `towerBytesReady` and `zkdxEndJointOk`.
  Control inside the spec (`zkdxEndControl`): the ORIGINAL `baseLineFixedProg` at the installed joint
  W4 / base-mask ids gives different BASE responses at the fixed answers 1 and 0.
- End2: the same vector with `zkdxEndReady` (joint and all 26 blocks, any `before` / claims / outer).
  Control inside the spec (`zkdxEndControlB`): the same change at every block's W4 / base-mask ids.
- Component witnesses; the final honest-S Dp NV is separate.

## Remaining (sixth contract)

Nothing open. Not claimed (the privacy lane keeps it): claims / outer pinned to the run's opening
input (audit item 3), current-view transport of the native readings, full frame and model assembly.

# Seventh contract: native BASE to the CURRENT retained BASE view (BASE27)

Contract: the privacy lane's `BaseView-CONTRACT.md` (23 lines) and its log entry of 2026-12-17T12:49:36Z.
Merged `sol/seal-zkb@302550147` (read-only, `SolB1DClaimsPin` incl. `claimsPin_prep`) as a38d94c67
(root import lines: both sides kept). Dependency build szkdx-b7m pass.

## Map

- D1 view BASE components (`JNativeL1View` / `ChainAt.view`): joint `x1.2.1.2.2.2.2.2.2`, block `k`
  `(x1.2.2 k).2.2.2.2.2.2`; each is `baseView (towerDomain _) d.sBase (batWeight (W3 rung)) d.lam D4 z.2.2`
  of the retained tail view at the CURRENT first carry head (`firstCarry_joint_view` / `_block_view`).
- `ZkdxJointBaseEq` / `ZkdxBlockBaseEq` (third contract) at the ast tail chain and `proofCoins` tail coins
  (`towerCoins_*_installed`), then each `baseView` argument is DERIVED:
  domain = `towerDomain` (`towerDomain_eq_code`); sample = `baseIdx` reader (`towSideAt_jdOf` / `_bdOf`);
  challenge = `baseLam` reader; weights: native r3 returned batch = retained BASE weights (`zkdxPkt_out` on
  the W3 -> W4 rung + `zkdxw_ast_*_w3`, W3 inputs from the W2 rung as in the fourth contract);
  W4 data: native r3 source rows = carry of the W3 carry of the CURRENT head through the SAME tail coins
  (`zkdxJointTail` / `zkdxBlockTail` BASE post + one-row layout lemma); coins = the view's own `z.2.2`.
- Trees / salts: r3's data oracle = the original fixed-answer commitment (`zkdx_later_oracle`), so its tree is
  the stored tree read from the public answers and its salts the installed third-switch salts.

## Modules

| name | file | content |
|---|---|---|
| `bv_joint_view` / `bv_block_view` | BV1 / BV2 | closed form of the retained tail view's BASE component (`rfl`) |
| `bvJointW4` / `bvBlockW4` | BV1 / BV2 | native r3 weights and W4 data read as the retained BASE weights / carried row |
| `bvJointBaseCore` / `bvBlockBaseCore` | BV1 / BV2 | suffix BASE field = `towerBaseProofOfView` of the retained tail view's BASE component |
| `bvJointGetAt` / `bvBlockGetAt` | BV1 / BV2 | pure getter at public positions (sample, mask root, stored trees, salts) |
| `bvJointGet` / `bvBlockGet` | BV1 / BV2 | the getter on `x1 : proofRetainedL1 ..` (its BASE component only), `u = extend (vJ B W v)`, salts |
| `bvJointAt` / `bvBlockAt` | BV1 / BV2 | the EXACT let chain of `zkdxEndJointAt` / `zkdxEndBlockAt`: that predicate AND `tail.1.base = gv` |
| `bv_joint_site` / `bv_block_site` | BV1 / BV2 | at the SAME sample: suffix BASE = getter on the retained tail at `DJ2` / `DB2`; inputs: the two named Pkt predicates |
| `bvJointOk` / `bv_joint` | BV1 | at `zkdxEndJointOk`'s arguments with `gv = bvJointGet (D1.view y (proofCoins ..))`; premise `EndsOk` only (Head/Batch inputs from `packetsAt_joint_at`) |
| `bvBlockLowerOk` / `bv_block_lower` | BV2 | ANY before / outer, claims `data.1`; named lower input `hs : claimsRetainedSource x1 k x2 = some data` |
| `bvBlockOk` / `bv_block` | BV2 | EXACTLY the `claimsPinAt e k` witness (before, frame, native A/M/H/body/end, `p`) AND `bvBlockLowerOk .. before p.data p.tr`; premise `EndsOk` only (`hs` discharged by `claimsPin_at`) |
| `bv_blk_base` | BV2 | the tower base inside the original block prefix is `blkBase k` (`rfl`) |
| `bvJointReady` / `bv_joint_ready`, `bvReady` / `bv_ready` | BV1 / BV2 | one `Ends`: `zkdxEndReady`, `claimsPinReady`, `bvJointOk`, all 26 `bvBlockOk` |

## Proof notes (hazards met)

- An elaborated `rfl` (even `Eq.refl _`) for `(Committed.mk S o).oracle = o` with `S = blkSrcA ((dSampleStatic ..).middle k)`
  ran past 32 GiB; a generic rfl lemma (`bv_committed_oracle`) instantiated and used by `rw` is instant.
- `dsimp only` on a goal exposing `(⟨S, prog.2.1⟩ : Committed).oracle.root` (block prefix results) ran past 32 GiB;
  generalize the prefix results first and never `dsimp` the unfolded `bvBlockAt` goal (use `refine` + rewrites).
- `Eq.trans` against a goal that differed from the site lemma by a GENUINE term (`prep.2.2.1` vs the U-prefix `take`)
  timed out; give the site an explicit `uT` with `huT : uT = take ..`, and make every remaining mismatch syntactic.
- Bind-result rewrites (`claims_weights_bind_draws`) are given fully explicit arguments.

## Gates (seventh contract)

- szkdx-c50..c100 draft checks (each 3 s at 4.4 GiB when clean; five bisections hit the 32 GiB cap and were stopped by
  the guard); szkdx-b7a / b7b module builds pass (BV1 4.0 s, BV2 3.3 s).
- szkdx-ax7: 55 new declarations, all within propext / Classical.choice / Quot.sound.
- szkdx-g7: full gate PASS (build; NONVACUITY OK; AXIOMS OK 2505 modules; names OK; J4 / J5 corpus OK).
  sha256 prefixes: ZkSDXBV1 4a49ec42, ZkSDXBV2 0e340346, root 1c091e55. Commits 2c4fe3bea (files),
  e19edcb5a (root imports); `git diff HEAD -- formal` empty.
- szkdx-j10b: J10 audit a38d94c67..e19edcb5a: the ONLY failure is environmental. The guard's own
  untracked `results/zk60_resource_guard/history.jsonl` sits in the worktree (written during the gate; not
  touched by this lane). szkdx-j10c, the same audit with `--allow-dirty`: PASS. 2 modules, 55 decls, 37 theorems,
  NV STRONG / STRONG.

## Non-vacuity (seventh contract)

- BV1: REAL admRunS accepting vector: one `Ends` with `EndsOk`, `zkdxEndJointReady` and `bvJointOk`. The control
  is inside the spec (`bvJointControl`): the joint getter itself gives different BASE packets for two retained
  views differing only in the scalar, at every readout / positions / salts.
- BV2: the same vector with `bvReady` (`zkdxEndReady`, `claimsPinReady`, `bvJointOk`, all 26 `bvBlockOk`). The
  controls `bvJointControl` and `bvBlockControl` (the block getter at every block) are inside the spec.

## Remaining (seventh contract)

Nothing open. Not claimed (the privacy lane keeps it): COLUMN value transport (FIRST27 / later54), full
packet / byte / frame / model assembly, the final seal.

# Eighth contract: native later54 columns to the CURRENT retained later views (LATER COLS)

Contract: the privacy lane's `LaterCols-CONTRACT.md` (21 lines) and its log entry of 2026-12-17T13:52:55Z.
Merged `sol/seal-zkb@8d178480c` (read-only; `SolB1DColView`, `SolB1DFirstPacket`) as 241e7c31d (root import
lines: both sides kept, deduplicated). Dependency build szkdx-b8m pass.

## Map

- D1 view chains: joint `x1.2.1.2.2.2` (first, second, third, BASE), block `k` `(x1.2.2 k).2.2.2`.
  SECOND = joint `x1.2.1.2.2.2.2.1`, block `(x1.2.2 k).2.2.2.2.1`; THIRD = joint `x1.2.1.2.2.2.2.2.1`, block
  `(x1.2.2 k).2.2.2.2.2.1`. Each is `laterView P G D c` of the retained tail at the CURRENT first carry head
  (`firstCarry_joint_view` / `_block_view`): SECOND at `D2`, `headLaterCoins`; THIRD at the carry of `D2` through
  the W2 layout and `tailW2Fill`, coins `tailW3Coins` (`lc_*_view2/3`, rfl).
- Native side: `tail.1.second` / `tail.1.third` of the SAME `towerBytesSuffixAt` tuple as `zkdxEndJointAt` /
  `zkdxEndBlockAt` (`lc_end_second/third_joint/block`), whose cols are `ZkSDXCol3.zkdxColJoint/BlockLaterCore`
  (raw restorer), then `SolB1DColView.colView_source` (retained-value form) with fields DERIVED:
  SECOND from the first-output head facts (`zkdxPkt_*_head`: data = `D2`, pads, U), THIRD from the W2 masked
  post (`lcJointW3` / `lcBlockW3`: data = carry, pads / U / U pads = tail W3 coins); domain from
  `colView_domain` on the draw record.
- Trees / salts: W2 tree at the first fold position + 2 rowVars, W3 tree at `base2 + 6 + 2 W2.rowVars`; salts
  first / second switch of `jInstallTowerSalts dBase cs.2` (the sample coins' own salts).

## Modules

| name | file | content |
|---|---|---|
| `lc_joint_view2/3`, `lc_block_view2/3` | LC1 / LC2 | closed forms of the retained SECOND / THIRD views (rfl) |
| `lcJointW3`, `lcBlockW3` | LC1 / LC2 | exported W3 source readings (`colViewSourceFields`) of the native r2 output |
| `lcJointCore`, `lcBlockCore` | LC1 / LC2 | r2 / r3 cols = `colViewCols` of the retained SECOND / THIRD views (abstract c1) |
| `lc_end_second/third_joint/block` | LC1 / LC2 | suffix projections at explicit shape spellings |
| `lcJointSecond/Third`, `lcBlockSecond/Third` | LC1 / LC2 | pure getters on `x1` (+ public positions/trees, salts, `k`) |
| `lc_joint_site`, `lc_block_site` | LC1 / LC2 | sample sites (input: head predicate only) |
| `lcJointAt` / `lcJointOk` / `lc_joint` | LC1 | EXACT `zkdxEndJointAt` lets, AND `tail.1.second.cols` / `third.cols` = getters; premise `EndsOk` |
| `lcBlockAt` / `lcBlockLowerOk` / `lc_block_lower` | LC2 | any before/outer, claims `data.1`; named lower input `hs` |
| `lcBlockOk` / `lc_block` | LC2 | the `claimsPinAt e k` witness AND, at its `before`, `p.data`, `p.tr`: `firstPacketBlockCurrentCore` (incCfg), `bvBlockLowerOk`, `lcBlockLowerOk`; `hs` discharged by `claimsPin_at` |
| `lc_parts_joint_at`, `lc_parts_block_at` | LC2 | the SAME columns on `firstPacketJoint/BlockParts .tail` (b4 = base2) |
| `lcJointReady` / `lc_joint_ready` | LC1 | `bvJointReady` and `lcJointOk` |
| `lcReady` / `lc_ready` | LC2 | one `Ends`: `firstPacketReady`, `bvReady`, `lcJointOk`, all 26 `lcBlockOk` |

## Non-vacuity

- REAL admRunS accepting vectors (universal in dBase / rungs / B / W / vd / y / cs) with `lcJointReady` (LC1) and
  `lcReady` (LC2). Controls INSIDE the specs: `lcJointShift2/3`, `lcBlockShift2/3 x k` raise ONE retained opened
  data value (row 0, position 0) of the SECOND / THIRD view (block `k` only); the SAME full getter changes
  (`lc_*_failure2/3`, first column's first two lanes, `colView_lanes_injective`). Getter controls only, not a
  protocol refusal and not the final Dp NV.

## Gates (eighth contract)

- szkdx-c101..c114 draft checks (3-14 s, peak 4.42 GiB, no cap hit); c104 checker negative control (planted error caught).
- szkdx-b8a / b8b module builds pass (LC1 4.1 s, LC2 3.8 s).
- szkdx-ax8: 54 new declarations, all within propext / Classical.choice / Quot.sound.
- szkdx-g8: full gate PASS (build; NONVACUITY OK 1774 owned; AXIOMS OK 2507 modules / 74974 decls; names OK;
  J4 / J5 corpus OK). sha256 prefixes: ZkSDXLC1 9227ee1d, ZkSDXLC2 86268ecb, root add9d632. Commits 5d6f71cfe
  (files), bed1c6f51 (root imports); `git diff HEAD -- formal` empty.
- szkdx-j10d: J10 audit 241e7c31d..bed1c6f51: the ONLY failure is the guard's own untracked
  `results/zk60_resource_guard/history.jsonl` (not touched). szkdx-j10e, same audit with `--allow-dirty`: PASS,
  2 modules, 54 decls, 36 theorems, NV STRONG / STRONG.

## Premises (eighth contract)

No new final premise. `lc_joint` / `lc_block`: `EndsOk` only (and `goodAt`); `lc_ready`: none. The only lower
input is the authorized `hs : claimsRetainedSource .. = some data` of `lc_block_lower`, discharged by
`claimsPin_at` in `lc_block`. The sites take the named head predicate `ZkdxLaterHeadOpenJ/B`, supplied by
`packetsAt_*_at` inside the run theorems.

## Remaining (eighth contract)

Nothing open. Not claimed (the privacy lane keeps it): the full later record / byte / frame / model assembly
(replacing the explicit native tail in FirstPacketParts / Finish; `lc_parts_*_at` gives the columns there),
DPartA.build / hdecomp_some / Dp / seal and the final Dp NV.

# Ninth contract: CURRENT middle frame payloads and original frame / root cuts (MIDDLE FRAMES)

Contract: the privacy lane's `MiddleFrames-CONTRACT.md` (23 lines) and its log entry of 2026-12-17T14:19:26Z.
Merged `sol/seal-zkb@4694700bf` (read-only; `SolB1DBasePacket`) as 88cc80e67 (root import lines: both sides
kept, deduplicated). Dependency build szkdx-s9b1 pass.

## Map

- Native side: `claimsPinNativeOk.2.2` rewrites the accepted `jBlkFixedProg` result to `claimsPinEndAt`; its
  `jBlkAssemble` call gives the frame (`SolB1DMidCode.mid_assemble_encoded`) and the end tag / context
  (`SolB1DFramePublic.block_assemble_context`, `B1PackRes.posTagKeyed_res`).
- Roots: A = `zkdxCol_prefix_A` + `commitTowerTreeFixedProg_res` (tree at `base + 2`); H = `zkdxCol_prefix_H` +
  the same (tree at `base + jBlkCommitAMLen + 7 + 3`); M = `mid_commit_mtree` (`middleMaskTree`, depth 12 at
  `base + 2 + treePtLen (blkA k)`); `base = jBlkBase + jBlkLen * k`; draw `jBlkDrawHProg_res_bga`. Committed-literal
  projections only through `bv_committed_oracle`.
- Slot list: `block_body_loop` + `block_loop_proofs` (at the SAME `sourceCustody`) + `block_list_view`.
- Mask: `middle_body_nativeOpening` + `payload_mask_view` / `payload_mask_salts` (the D2 view's M component is
  `mOpenView 7` of the public record at the original mask coins; salts retained).

## Modules

| name | file | content |
|---|---|---|
| `mf_end_encoded` | MF1 | generic: `claimsPinEndAt` success encodes `<a.root,h.root,mRoot,sps,mask,tower bytes>`; tag = public pos tag; context kept |
| `mfNativeFrameOk` / `mf_native_frame` | MF1 | generic over tids / prefix state: inputs `claimsPinNativeOk` and the run equation only |
| `mfRoots` (irreducible), `mf_roots_spec` | MF1 | the three public roots |
| `mfMaskOf` | MF1 | `openMask256 (shdSegNS (blkSeg k)) (segIdx u (blkSeg k)) (middleMaskTree u k) x2.1.2 x2.2` |
| `mfFrame`, `mfBlockGet` | MF1 | pure getter: original `encodeBlockJPure` at `((incCfg cfg vd).middle k).geom`, `true`, `k` |
| `mf_encode_empty_tower`, `mf_encode_root_change` | MF1 | encoder controls (generic in the frame) |
| `mfTowerControl` / `mfRootControl` | MF1 | the same controls on the getter |
| `mfNativeAt` / `mf_native_at` | MF1 | generic cut at the actual accepted run (`claimsPin_at`) |
| `mf_mroot` | MF2 | M root at the installed id = `middleMaskTree` root |
| `mfBlockOk` / `mf_block` | MF2 | ALL `basePacketPinned` facts AND roots, draw, slot list, mask, end tag, context, getter equation |
| `mfReady` / `mf_ready` | MF2 | one `Ends`: `basePacketReady` and all 26 `mfBlockOk` |
| `mf_get_ok` | MF2 | the getter's success exposed at the accepted run (witness for the J10 partial-def check) |

## Exact final types

- `mfBlockGet B hdom hsh hx0 W v vd (x1 : proofRetainedL1 B hdom hsh hx0 W v) (k : Fin blocks)
  (x2 : SegL2View GF shdP_K (shdP_L2Spec (blkSeg k)) (astQs (blkSeg k))) (binding wireStart endTag : Dig)
  (towerBytes : List UInt8) : Except String (List UInt8)` :=
  `encodeBlockJPure ((incCfg cfg vd).middle k).geom true k (mfFrame .. x1 k x2 towerBytes) binding wireStart endTag`;
  `mfFrame` = `⟨(mfRoots u k).1, (mfRoots u k).2.1, (mfRoots u k).2.2, List.ofFn (fun t => blockViewProof .. x1 k x2 t),
  mfMaskOf B W v k x2, towerBytes⟩`, `u = extend (vJ B W v)`. `hPins` is not an argument (unused).
- `mf_block (e) (he : EndsOk .. (asAdm y) cs (fun _ => zeroDig) (extend (vJ B W v)) e) (k) : mfBlockOk .. e k`
  (`include ha`): the 13 `basePacketPinned` facts at the SAME `active before ws q p act t`, and with `am`, `hh` the
  original A/M and H prefix results and `tow` the native `blockTowerFixedProg .. ⟨blkSrcA, am.2.1⟩ ⟨blkSrcH hh.1,
  hh.2.1⟩ p.data.1 p.tr (s.middle k).tower` at `ZkSDRead.blkBase k`:
  `(am.2.1.root, hh.2.1.root, am.2.2.getRoot) = mfRoots u k`, `hh.1 = blkBgaU u k`,
  `p.sps = List.ofFn (blockViewProof .. x1 k x2)`, `p.mask = mfMaskOf .. k x2`,
  `q.2.2 = posTagOfVJ u (ZkSDRead.blkBase k + blkTowerLen k)`, `frameContext q.1 = frameContext before`,
  `mfBlockGet .. x1 k x2 before.binding ws q.2.2 tow.1 = .ok q.2.1`.
- `mf_ready : ∃ e, EndsOk .. e ∧ (basePacketReady .. e ∧ ∀ k, mfBlockOk .. e k)`.

## Non-vacuity

- MF1: REAL admRunS accepting vectors (universal in dBase / rungs / B / W / vd / y / cs): one `Ends` with `EndsOk`
  and `mfNativeAt` at all 26 blocks; MF2: the same with `mfReady`. Controls INSIDE both specs, at the actual
  geometry: `mfTowerControl` (the getter with an empty tower is refused by the original encoder's `jValidates`)
  and `mfRootControl` (replacing the getter frame's A root by any other word makes the original encoder's
  output differ from the accepted bytes or refuse). Getter / encoder controls, not the final Dp NV.

## Gates (ninth contract)

- szkdx-s9b1 dependency build pass. szkdx-c201..c208 draft checks (3-14 s, peak 4.40 GiB); c206 planted-error
  control caught. szkdx-b9a / b9b module builds pass (MF1 2.9 s, MF2 2.4 / 7.6 s).
- szkdx-ax9: 29 declarations, all within propext / Classical.choice / Quot.sound (mf_get_ok covered by the gate).
- szkdx-g9: full gate PASS (build 5975 jobs; NONVACUITY OK 1777 owned; AXIOMS OK 2510 modules / 75027 decls;
  names OK; J4 / J5 corpus OK). Commits b884f9078 (files), fea52610d (root imports).
- szkdx-g9b: full gate PASS after adding `mf_get_ok` (AXIOMS OK 75028 decls). Commit 937d8580d. sha256
  prefixes: ZkSDXMF1 ced34740, ZkSDXMF2 fcbd80b9, root 749a024e. `git diff HEAD -- formal` empty.
- J10 88cc80e67..fea52610d: only failure the guard's own untracked `results/zk60_resource_guard/history.jsonl`
  (not touched); with `--allow-dirty` PASS_WITH_SPOTLIGHTS (UNWITNESSED_PARTIAL_DEF mfBlockGet: the witness was
  folded inside `mfBlockOk`), fixed by `mf_get_ok`. J10 88cc80e67..937d8580d `--allow-dirty`: PASS, 2 modules,
  30 decls, 18 theorems, NV STRONG / STRONG, no spotlights.

## Premises (ninth contract)

No new final premise: `mf_block` / `mf_get_ok` take `EndsOk` (and `goodAt`); `mf_ready` none. The generic
`mf_native_frame` takes only `claimsPinNativeOk` and the run equation (original computation equations), and
`mf_end_encoded` only the `claimsPinEndAt` success equation; both are discharged inside `mf_block` from the
`basePacketPinned` witness. No lower `hs` was needed (the witness already carries the retained source).

## Remaining boundary (ninth contract)

- Enclosing data stays explicit: `before.binding`, `ws`, the end tag `q.2.2` and the tower bytes `tow.1`.
- End tag: `q.2.2 = posTagOfVJ u (blkBase k + blkTowerLen k)` (public). Context: `frameContext q.1 =
  frameContext before` and `sourceCustody s.prepared before` at the SAME witness. `before.binding = public` is
  proved only for the separate existential witness of `SolB1DFramePublic.stages_public_context`; joining it to the
  `claimsPin` witness needs a combined chain induction (the privacy lane's global composition).
- Not claimed: tower bytes reconstruction, later records, global binding / tags / chain concatenation, Dp, seal.

# Tenth contract: COMBINED CHAIN (source custody + public context + public incoming tag, ONE induction)

Contract: the privacy lane's CombinedChain-CONTRACT.md (15 lines). Files NEW `ZkSDXCC1.lean`, `ZkSDXCC2.lean`
(namespaces `ZK60.Lib.SegmentRun.JPrivacy.ZkSDXCC1` / `ZkSDXCC2`). Base: claude/seal-zkdx at ef62bc263
(contains the privacy lane's root 4694700bf and MF9).

## Source map

- `claimsPin_at`, `firstPacket_pinned`, `basePacket_pinned` and `mf_block` consume ONLY `(hsrc, hq, hframe)` of
  the `stages_source_custody` witness; the first / BASE facts come from `firstPacket_block_current_core` /
  `basePacket_block_current_core` at `(before, p.data, p.tr, hs)`. So the joined witness only has to carry
  custody, context and incoming tag together; everything else is rebuilt at it.

## ZkSDXCC1 (generic induction and actual stages)

- `ccInTag u i := if i = 0 then posTagOfVJ u (jInOpenBase + 411) else posTagOfVJ u (jBlkBase + jBlkLen * i - 2)`
  (`cc_in_tag_zero`, `cc_in_tag_succ`).
- `ccInv source u i st ws := sourceCustody source st ∧ contextAt (publicContext u) st ∧ ws = ccInTag u i`.
- `cc_chain_inv` (ONE induction over the ORIGINAL `jBlkChainFixedProg`, generic invariant `Inv : ℕ → RunState →
  Dig → Prop` with a step law for the ORIGINAL `jBlkFixedProg` at `B0 + jBlkLen * k`): final `Inv (start+m) p.1
  p.2.2`, and for every entered block ONE `∃ act bf prev q, Inv k bf prev ∧ stage equation ∧ p.2.1[k-start]? =
  some q.2.1`.
- `cc_step`: the step law for `ccInv` from `block_stage_source`, `block_stage_context`, `block_stage_tag`
  (exact position via `Nat.mul_succ`).
- `cc_input_tag`: the ORIGINAL input stage's emitted tag is `posTagOfVJ u (inputEndBase base + 411)`
  (`inc_stage_witnesses`, `inc_end_value`, `input_assemble_context`, `input_end_tag`); `inputEndBase_global`.
- `cc_stages` / `ccStagesOk` / `cc_stages_ok`: from `StagesOk` only: `ccInv .. 0 d.input`, `ccInv .. blocks
  d.block`, and per block ONE witness with `ccInv .. k before ws`, the stage equation and frame position.
- `cc_binding`: `ccInv → st.binding = (publicContext u).1`.
- Control: `cc_encode_start_change` (changing only the wire start of an accepted frame changes or refuses the
  ORIGINAL encoder's bytes), `ccStartControl` / `cc_start_control` at the getter.

## ZkSDXCC2 (SAME ClaimsPin / MF existential at that witness)

- `ccClaimsAt` / `cc_claims_of` (include ha; e, he, k, GIVEN active/before/ws/q, hsrc, hq): `claimsPin_at`'s
  argument at the given witness (`claimsPin_native`, `claimsPin_normal`, `block_body_loop`, `block_loop_proofs`,
  `block_list_view`, `claims_block_body`, `claimsPin_open`, `claims_source_of_opening`, `claims_opening_map`,
  `claims_block_body_rel`, `claimsPin_prep`).
- `ccBlockOk e k` = EXACTLY the `mfBlockOk` existential (all 13 facts + MF tail) with, INSIDE the same existential:
  `contextAt (publicContext u) before`, `before.binding = (publicContext u).1`, `ws = ccInTag u k.val`,
  `q.2.2 = ccInTag u (k.val + 1)`.
- `cc_block (include ha) (e) (he : EndsOk ..) (k) : ccBlockOk .. e k`; `cc_to_mf : ccBlockOk → mfBlockOk` (same
  witness).
- `cc_get_public_ok (include ha) e he k`: `∃ tow fr, e.stages.block.2.1[k]? = some fr ∧ posTagOfVJ u (blkBase k +
  blkTowerLen k) = ccInTag u (k+1) ∧ mfBlockGet x1 k x2 (publicContext u).1 (ccInTag u k) (posTagOfVJ u (blkBase k
  + blkTowerLen k)) tow = .ok fr ∧ ∀ ws' ≠ ccInTag u k, mfBlockGet .. ws' .. tow ≠ .ok fr` (tower bytes explicit
  native data; `ccBlockOk` names them as the native `blockTowerFixedProg` result).
- `ccPublicGet`, `ccReady e := mfReady e ∧ ∀ k, ccBlockOk e k ∧ ccPublicGet e k`, `cc_ready : ∃ e, EndsOk ∧ ccReady`.

## Non-vacuity

REAL admRunS accepting vectors, universal in dBase / rungs / B / W / vd / y / cs. CC1: `ccStagesOk` at one `Ends`
plus `ccStartControl`. CC2: `ccReady` (all 26 blocks) plus `ccStartControl`; the control is INSIDE at the actual
run: `ccPublicGet` says no other incoming tag reproduces the actual emitted frame. Scope: getter control, not
protocol refusal, not the final Dp NV.

## Premises

No new final premise: `cc_block` / `cc_get_public_ok` take `EndsOk` (and `goodAt`), `cc_ready` none. Helper
inputs (the generic step law of `cc_chain_inv`; `hsrc` / `hq` of `cc_claims_of`) are discharged internally by
`cc_step` / `cc_stages`. No paired witnesses; no before-state equality derived from frame equality.

## Gates (tenth contract)

- szkdx-c301..c305 draft checks (3-19 s, peak 4.43 GiB); c303 planted-error control caught; c305 axioms: 29
  declarations, all within propext / Classical.choice / Quot.sound.
- szkdx-b10a module build pass (ZkSDXCC1 14 s, ZkSDXCC2 2.7 s).
- szkdx-g10 full gate PASS (build 5977 jobs; NONVACUITY OK 1779 owned; AXIOMS OK 2512 modules / 75057 decls;
  names OK; J4 / J5 corpus OK). Commits 878217b59 (files), 90595cf8d (root imports). sha256 prefixes: ZkSDXCC1
  4a963b6d, ZkSDXCC2 25261c69, root 139c21f4. `git diff HEAD -- formal` empty.
- J10 ef62bc263..90595cf8d: szkdx-j10g fails only on the guard's own untracked
  `results/zk60_resource_guard/history.jsonl` (not touched); szkdx-j10h `--allow-dirty` PASS, 2 modules, 29 decls,
  19 theorems, NV STRONG / STRONG.

## Remaining boundary (tenth contract)

- Tower bytes stay explicit native data (the privacy lane substitutes its whole-block getter).
- Not claimed: tower bytes reconstruction, later records, OUT stage tag/context joint with this witness beyond
  `ccInv .. blocks d.block`, Dp, seal.

# Eleventh contract: OUTPUT RECEIPT (actual model output, accepted envelope, chain length 26)

Contract: the privacy lane's OutputReceipt contract (coordination-log entry of 2026-12-17T15:06:52Z). Base: merge
of `sol/seal-zkb@9fa30deb4` (ad49e6401). Module `ZkSDXBO1.lean` (523 lines, sha256 eb20603e..).

## Map

`(B.FM W).out` is `FSModelD.out` of `modelD_of_slice` = `PProg.outOf (jRunFixedProg .. x cs) v`
= `(jRunFixedProg .. x cs).res (fun _ => default) (extend v) 0`; `bPartA_FM_adm` at `hx0 := ⟨x⟩` gives
`B.FM W = jB1FM ..`; `vJ B W v = castV (B.hk W) v`. `DPartA.hdecomp_some` reads `(B.FM W).out x cs v` at
`B = ZkSAsm.bPartS .. = bPartA .. (hdomS ..) (hfitS ..)`.

## Results (namespace `ZK60.Lib.SegmentRun.JPrivacy.ZkSDXBO1`)

1. All-v raw bridge, no acceptance premise:
   - `bo_model_out hPins hdom hfit hsh W v x cs : ((bPartA ..).FM W).out x cs v =
     (jRunFixedProg L hL R hR hW hIn hOut cfg hdom hsh dBase x cs).res (fun _ => default) (extend (vJ (bPartA ..) W v)) 0`
     (`hsh` any proof, so the canonical one);
   - `bo_model_out_H` (every oracle `H`, by `jRunFixedProg_resIndepH`); `bo_model_out_S` (at `ZkSAsm.bPartS`).
   - Helpers: `bo_extend_castV` (one-sided cast removal by `subst`), `bo_slice_out` (generic `rfl` over the program and
     its slice spec), `bo_model_out_gen` (any `M` with `hM : M = jB1FM ..`, by `subst`).
2. Envelope at a GIVEN `e`:
   - `boStmt cfg u verdict := ⟨cfg.hdr, (levelsOfV u 11 0).getRoot, verdict⟩` (public only);
   - `bo_tail_env` (over `TailOps`) / `bo_tail_envOf` (over `jRunTailProgOf`): frames `i b o` explicit DATA;
   - `bo_run_env .. (hd : StagesOk .. x cs H u d) : (jRunFixedProg ..).res H u 0 = (some (boStmt cfg u (verdictOf x)),
     .ok (d.input.2.1 :: (d.block.2.1 ++ [d.output.2.1])))` (`run_tail`, original stage equations);
   - `bo_ends_out hPins hdom hfit hsh W v x cs H e (he : EndsOk .. x cs H (extend (vJ B W v)) e) : (B.FM W).out x cs v =
     (some (boStmt cfg (extend (vJ B W v)) (verdictOf x)), .ok (e.stages.input.2.1 :: (e.stages.block.2.1 ++
     [e.stages.output.2.1])))`; `bo_ends_out_verdict` (verdict from `classifySpecP R x.1 = some verdict`).
3. Length: `bo_chain_length` (one induction over the original chain), `bo_block_length` (StagesOk),
   `bo_ends_length (he) : e.stages.block.2.1.length = 26`, `bo_ofFn` (length `blocks` + every `l[k]?` gives
   `List.ofFn`).
4. `boReady hPins hdom hfit W v x cs e := envelope ∧ length = 26`; `bo_ready_of (he)`; `bo_ready (ha : goodAt ..) y cs :
   ∃ e, EndsOk .. (asAdm y) cs (fun _ => zeroDig) (extend (vJ B W v)) e ∧ ZkSDXCC2.ccReady .. e ∧ boReady .. (asAdm y) cs e`.
5. `boControl out` (statement present, never `.error ()`, every receipt with a count other than 28 differs);
   `bo_control_of`, `bo_control (boReady ..)`.

## Non-vacuity

REAL admRunS at the ACTUAL `bPartA .. jConfigPinsS_adm admDom admFit`, universal in dBase / rungs / W / vd / y / cs:
an accepted `v`, ONE `e` with `EndsOk ∧ ccReady ∧ boReady`, and `boControl` of the same model output INSIDE
`honestAccepts`. `nonVacuity_discriminates`: an envelope with an empty middle chain fails `boControl`.

## Premises

None new. The all-v bridge takes only the public `hPins hdom hfit hsh`; `bo_ends_out` takes the actual `EndsOk`;
`bo_ready` takes `goodAt` only to obtain `EndsOk` (via `cc_ready`). Frame bytes stay explicit data in the generic
helper; actual consumers discharge every run equation internally. No FINDING.

## Gates (eleventh contract)

- szkdx-c11a..c11d draft checks (c11a/b/c fixes: whnf timeout on a direct model `rfl`, max recursion on a
  tail-program `rfl`, a whnf timeout on `.hdepInD` field access; c11d clean, peak 4.4 GiB); c11ax: 25 declarations,
  all within propext / Classical.choice / Quot.sound.
- szkdx-g11 full gate PASS (build 5979 jobs; NONVACUITY OK 1781 owned; AXIOMS OK; names; J4/J5).
- J10 ad49e6401..f2361ad14: szkdx-j11 fails only on the guard's own untracked
  `results/zk60_resource_guard/history.jsonl` (not touched); szkdx-j11b `--allow-dirty` PASS, 1 module, 27 decls,
  23 theorems, NV STRONG.

# Twelfth contract: EMPTY-INPUT DPartA branch (scope EMPTY_BRANCH_ONLY, typed-data transport)

Merge `sol/seal-zkb@d656a3d24` (contains `7105c71be`) as `a59169fc9`. Module `ZkSDXEM1.lean`
(namespace `ZK60.Lib.SegmentRun.JPrivacy.ZkSDXEM1`, 381 lines).

## Main signature

`emptyDPartA (B : BPartA (Hdr := Hdr) (PB := PB) (Θ := Θ) Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB)
  (hX : ¬ Nonempty (JAdmInput R)) : DPartA Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB B`
(run parameters implicit), built by `ZkSDAsm.dPartA_of`, so D1 / D2 / build / hdecomp_some have the exact
`DPartA` field types. No caller-supplied endpoint / tower / CFS data, no conclusion family, no new geometry.

## Field table

| `DPartA` field | value | genuine or `hX` |
|---|---|---|
| `jdOf` / `bdOf` | constant `ZkSDTow.zkdFixJ` / `zkdFixB` | constant canonical draw records |
| `hdOf` | `ZkSD2Asm.hdOfAt B` (deployed host reader from the answers) | genuine |
| `D1.endpoints` | `emEp R vd = ⟨(idleToken R vd).data, (idleAH R vd).input, .output⟩` (audited fixture token weights over `y ↦ y.val`; admRunS A/H template via `reindexPcs`) | genuine, total; `epTot_empty`: equals `epTot B hdom hsh hPins` in this branch |
| `D1.cosetHb hCosetHb hcosJ hhonJ hcosB hhonB` | `TowData.ofAst`: `7`, `astJoint_coset/honest`, `astBlk_coset/honest` | genuine |
| `D1` joint census `tsJ .. hclaimJ` | `JointCensus.idle` (claims proved at every input) | genuine |
| `D1` block census `cdB cmB hcmB evalB buildB batWB hclaimB` | `BlkCensus.idle` (`cm = 1`, claims proved) | genuine |
| `D2` static `hd hdc c hc ρ θ P hm hmF hy hsum hW hpad w hlay` | `segIdle` (`SegPub.idle`, `pubIdleP`, `shdP_M_pub_facts`, `segMaskW`) | genuine |
| `D2` input `f hf hstd T hterm hsumH` | `SegInp.idle` (`f = 0`, `T = 0`, every claim proved for every input) | genuine, no `hX` |
| `build` | fixed refusal `(none, .error ())` (`emRefused`) | constant |
| `hdecomp_some` | `absurd ⟨x⟩ hX` | ELIMINATED by `hX` (only use) |

## Other exports

Readbacks (`rfl`): `emptyDPartA_jdOf/_bdOf/_hdOf/_endpoints/_cosetHb/_batWJ/_D2_c/_D2_P/_build`. Consistency:
`tokenTotal_empty`, `ahTotal_empty`, `endpointsTotal_empty`, `epTot_empty`. Reusable domain substitution:
`pcsStdReindex`, `epReindex`, `l1Reindex`, `segReindex` (+ `_view` rfl), `adm_isEmpty`, `admElim`.

## Non-vacuity (EMPTY_BRANCH_ONLY)

Premise: `Nonempty (AdmissibleFor admRunS vd)` (met at `0` by `fixtureInput`). Honest: the empty-branch Level-1
data (`emD1Adm`) and endpoint data satisfy `jNativeL1B_law_eq` / `jEndpointPcs_law_eq` at every pair of inputs:
the components are total, not built on emptiness. Controls: `nonVacuity_scope : ¬ ¬ Nonempty (JAdmInput admRunS)`
(the branch premise is FALSE at admRunS: this constructor is not the REAL admRunS final Dp witness and does not
close nonempty `hdecomp`); `nonVacuity_discriminates`: the fixed receipt fails `emAccepted`. `hX` is derived
internally by the final constructor's branch; it is not a final premise. No concrete run with an empty admissible
set is exhibited here.

## Gates (twelfth contract)

- szkdx-c12a (fixes: noncomputable, `isEmptyElim` motive, `0 : ℕ` fixture), szkdx-c12b clean; szkdx-c12ax: 36
  declarations, all within propext / Classical.choice / Quot.sound (3 use none).
- szkdx-g12 full gate PASS (build 5981 jobs; NONVACUITY OK 1783 owned; names; AXIOMS OK).
- J10 a59169fc9..bba2e2ef5: szkdx-j12 fails only on the guard's own untracked
  `results/zk60_resource_guard/history.jsonl` (not touched); szkdx-j12b `--allow-dirty` PASS, 1 module, 36 decls,
  23 theorems, NV STRONG.
- Commits: `48ef52021` (module), `bba2e2ef5` (root import); `git diff` empty after each.
