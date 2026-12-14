# J8 completeness lane (seal): record

Ruling D108 (2026-12-07): profile J (`w16b6j-dev-v1`) is not sealed; discharge the premises of the conditional
assembly. This lane works on completeness (J8): audit items 3 and 5, "What sealed would take" step 1
(`results/zk60_claude_seal_audit_20261207/README.md`). Branch `claude/seal-j8`, base `aafaeb40c`.

## Session 1

### Piece 1: squeeze freshness, restated and proved (`JHonest/InstalledCover28Fresh.lean`)

Commit `0d7558fd4`. Gate `sj8-g1` PASSED (SHA-256 `7d184e2bb433e5aef3b6a0e6b7c64698e0d960d40c059c9b1ce23291db6544ad`;
1,298 source modules, 484 witnesses, standard axioms only).

- `ReprogInvariant ctx Coll`: the site context `ctx H = some (q, B)` (the squeeze point and the bad answers) and the
  failure of `Coll` do not change when the oracle is reprogrammed at `q`. The bad set may depend on the coins and on
  anything asked before the site; it cannot read the answer at `q`.
- `prH_site_le`, `prHC_site_le`: `Pr[H q ∈ B] ≤ K / |D| + Pr[Coll]`, PROVED from the uniform oracle
  (`Sound.prob_fresh_mem_le`, `Complete.prHC_le_of_forall`).
- `reprogInvariant_of_oc`: a context computed by an `OC` that never asks its own point is invariant with
  `Coll := False`.
- `oracleReadingCtx_not_invariant`: negative control; the audit's counterexample `B := {H q}` fails the condition.
- `siteCtxOf` (each deployed site's point in `QB Lq` and its bad digests, read through
  `InstalledCover28Sealed.siteExtractor`), `siteCtxOf_card` (`≤ kPer kind · fibC`), `siteCtxOf_hit` (a firing
  extractor is a hit, under `P.H = liftH G`).
- Non-vacuity: `toyCtx` (reads no oracle value) is invariant; its hit has probability `> 0` (failure fixture) and
  `≤ 1/2 < 1` by the proved lemma.

### Piece 2: non-refusal re-derived (`JHonest/InstalledCover28FreshSeal.lean`)

Commit `ac615fc23`. Gate `sj8-g2` PASSED (SHA-256 `31023c97b26e148626314e663706d266342c4804cf3d54b4c00f0a9271d84084`;
1,299 source modules, 485 witnesses, 1,216 modules / 45,357 declarations, standard axioms only).

- `dStmt`, `dInst`, `dT0`, `dSample`, `deployedCtx`: what `jDeployedShieldProtocol.prove` computes from `(G, cs)`.
- `JDeployedSqueezeFresh ... Coll`: every site's `deployedCtx` is `ReprogInvariant` outside `Coll site`. No
  probability, refusal or acceptance appears in it.
- `squeezeFresh_of_oc`: the structure holds with `Coll := False` when each site's context is the run of an `OC` that
  never asks its own point.
- `JDeployedSampleDet`: the old `hSampleDet` field as a named `Prop` (see FINDING 2: as stated it is not
  satisfiable).
- `jDeployed_nonrefusal_le_fresh`: `Pr[refuse] ≤ εcTarget + collTotal Coll`, where `collTotal` is the sum over the
  28 cursors' sites of `Pr[Coll site]`. `jDeployed_nonrefusal_le_epsCTarget_fresh` (`Coll := False`): `≤ 2^-40`.
  `jDeployed_complete_fresh`: `Complete (classifyModelP R) (jDeployedShieldProtocol ...) εcTarget`.

Premises of `jDeployed_complete_fresh`:

| premise | kind | status |
|---|---|---|
| `Lq`, `hL20`, `R`, `cfg`, `dBase`, rungs | public instance data | `cfg` unpinned (audit item 7) |
| `hR`, `hWeights`, `hIn`, `hOut`, `hRValid` | statement relation | input facts |
| `hFresh : ∀ tok v hv, JDeployedSqueezeFresh ... False` | ROM data-flow fact | OPEN: to be built per site (plan below) |
| `hDet : ∀ tok v hv, JDeployedSampleDet ...` | producer success | OPEN and NOT satisfiable as stated (FINDING 2) |

### How `JDeployedSqueezeFresh` will be built at J

Through `squeezeFresh_of_oc`: for each site, write the honest computation up to the site as a transcript program
(`HonestClassify.TProg` from `Tr.newKeyed`, i.e. `HonestOracle.StartProg`; Merkle roots and the input commitment as
`ext` queries / `RootProg`, which are never 47 bytes, so `TProg.Sep` holds), prove that its run equals `deployedCtx`,
and take freshness from `startProg_point_fresh` (counter strictly increases; `squeezeMsg` is injective; the start
message is not 47 bytes when `cfg.domain.length ≠ 35`). Config facts needed: `cfg.domain.length ≠ 35`, no wrap
below `2^64` squeezes, and every other transcript the producer runs on the same key separated from the main one (if
not, a nonzero `Coll` with a birthday term enters `collTotal`). Existing pieces for Shieldstral R13 are in
`HonestOracleProg.lean` and `HonestShieldProgBase.lean`; none covers the installed J producer yet.

### FINDING 1 (coordinator): the old freshness field

Confirmed and fixed as above; the new statement excludes the counterexample (machine-checked negative control).

### FINDING 2 (coordinator): `HonestSampleDetOk` is not satisfiable as stated

`InstalledCover28Base.HonestSampleDetOk.hInDet`'s last conjunct requires, for EVERY `mProof aProof hProof epClose`,
`∃ bytes, InWire.encodeInstalledJIn ... seg ... = .ok bytes`, with `seg.core.maskOpen := mProof`.
`encodeInstalledJIn` runs `validateStageWireShape`, which refuses unless `mProof.q.length = g.g.maskVec` (and the
other opening shapes hold). So at any reachable state where the honest slot loop returns, the clause fails for an
ill-shaped `mProof` (for example `q = []`, `maskVec ≠ 0`). `hBlkDet` (`∀ maskProof`, `encodeInstalledJBlock`) and
`hOutDet` (`∀ mProof aProof hProof ending`, `validateStageWireShape ... = .ok ()`) have the same form. Paper argument,
read at `InstalledCover28Base.lean` 781-991, `InWire.lean` 127-159, `OwnedEndpoints.lean` 53-54; not machine-checked
(it needs a reachable state with a returning slot loop at J). Consequence: the old `JDeployedSealedAligned.hSampleDet`
is vacuous for a second, independent reason, and so is `JDeployedSampleDet`.

Options:
- (a) Restate the predicate with the encoder clauses quantified only over the honest openers' outputs
  (`OpenerLaws.maskFrom_laws` / `pcsFrom_laws` give their shapes) and only at reachable states (the covers instantiate
  `hInDet` / `hBlkDet` / `hOutDet` at `st.transcript`, `st.owner.pairs`, ... of a reachable state), then re-prove the
  three cursor covers (`inc_cover_of_detOk`, `blk_cover_of_detOk`, `outc_cover_of_detOk`) against it in new files.
- (b) Derive each success fact directly in the cover proofs from totality lemmas (CommitTotal, PackTotal, FoldTotal,
  TowerTotal, RunReadyInv, writer success from `EmittedRunAccept`'s readback chain), dropping the predicate.
Recommended: (b) for the encoder / audit / grouping facts, which the J8 readback lane already proves on honest
output; `attachVerified` needs the joint tower's honest completeness (`produceJointTower` then `jointVerifyX`,
characterised by `B6bFirstExecSpec.jointVerifyX_ok_iff`: decode, `bindJoint` (total: `TowerTotal.bindJoint_total`),
`firstJoint`, `laterChain`), which is not in the tree.

## Session 2

Coordinator ruling: FINDING 2 by option (b); `attachVerified` and `hFresh` at J are this lane's.

### Pieces (all gated, each committed with its own root-import commit)

| commit | file | gate | content |
|---|---|---|---|
| `2b7ec09bf` | `JHonest/HonestTreeBridge.lean` | sj8-g3 PASSED | `honestTree`: an honest table is a `PackTotal.ConsistentTree` whose `colOf` is the column the honest openers emit; `rootOf_eq_treeOf`; `groupPack_total` (`InWire.groupPack` total on a consistent tree); negative control `jSlotClaims_forall_df_false` (FINDING 3) |
| `2d7b386d3` | `JHonest/InEncodeTotal.lean` | sj8-g4 PASSED | `GroupRetained`; `writeGroups_cons_ok`; `encodeInstalledJIn_total`: the IN-C writer succeeds on any segment that passes its own shape check and whose four retained groups are consistent trees' columns |
| `ed4b66b2b` | `JHonest/HonestGroups.lean` | sj8-g5 PASSED | `groupRetained_pcsFrom`, `groupRetained_maskFrom`: the installed openers' outputs are retained groups |
| `96aa2bab6` | `JHonest/SlotWireShape.lean` | sj8-g6 PASSED | `slotStep_shape`, `jStSlotsLoop_shape`: slot proofs an accepting J slot loop read have the geometry's wire shape |
| `68d5a601b` | `JHonest/InEncodeHonest.lean` | sj8-g7 PASSED | `validate_inc_of`, `inc_validate_ok`, **`inc_encode_ok`**: the installed IN-C writer accepts what `OwnedEndpoints.inc` writes at the installed openers |

`inc_encode_ok` premises: DATA on the witness tables (`TableOk` of `A`, every `H ch`, the token table; their row
counts `lay.aRows`, `lay.hRows`, `geo.epRows`) and PUBLIC instance facts (`DimOf V.pub.lt V.blk`,
`DimOf V.pub.epLogN V.ed`, `V.lay.logN = V.pub.lt`, `V.ed.encCols ≤ 2^64`, `GroupBoundsOk V`). No premise mentions a
proof object or a verifier's acceptance. It replaces `hInDet`'s encoder clause (the `∀ mProof aProof hProof epClose`
clause of FINDING 2) once the cover is re-proved against a predicate without that clause.

### FINDING 3 (coordinator): the `jSlotClaims` clause has FINDING 2's defect

`HonestSampleDetOk.hInDet` / `hBlkDet` / `hOutDet` each contain `∀ (lane) (df : SlotDef) (rho es terms) (cl),
sel i = some lane → ∃ cl' rs', jSlotClaims ... df.tabs 0 cl [] = .ok (cl', rs')`. For the slot definition holding one
private table of that lane with no slice, `J.record` refuses. Machine-checked:
`HonestTreeBridge.jSlotClaims_forall_df_false` (for every `BlockParams` and lane, the clause is false). So the clause
fails at any reachable cursor at a selected slot (IN-C slot 1, OUT-C's input slot, each block's IO slots). Route (b)
applies: derive it at the slot's own definition (`P.define` at the reachable draws), where the selected lane's private
table has one slice (a public fact about the installed `define`).

### Remaining for item 1 (route (b))

1. The `jSlotClaims` clause at the reachable `df` (FINDING 3): recordOf succeeds on the installed `define`'s selected
   table (one slice, log below `2^32`).
2. Block writer (`BlockWire.encodeInstalledJBlock`) and OUT-C writer (`validateStageWireShape`, `encodeInstalledJOut`)
   at the honest openers, by the same route (`HonestGroups` for the openers, `SlotWireShape` for the slots).
3. `attachVerified` (item 2): `produceJointTower` then `jointVerifyX` accepts.
4. Re-prove the three cursor covers (`inc_cover_of_detOk`, `blk_cover_of_detOk`, `outc_cover_of_detOk`) against
   `HonestSampleDetOk` with the encoder and `jSlotClaims` clauses removed, deriving those facts from (1)-(3) inside
   the covers. The private sub-lemmas of the existing covers that do not take `hSOk` can be reused through
   `open private`; the ones that take `hSOk` must be restated (about 500 lines per stage).
5. The remaining clauses of `HonestSampleDetOk` (`LoopArithmetic`, `ClaimTrue`, `MHonest`, `ColsHonest`, row counts,
   audit/grouping facts) are satisfiable witness-correctness facts at reachable states; their derivation from the
   witness relation is a separate, larger task (the honest prover's arithmetic correctness).

## Session 3

Coordinator rulings in force: option (b) for every defective clause; FINDING 3 at the slot's own reachable `define`;
`attachVerified` and `hFresh` at J are this lane's.

| commit | file | gate | content |
|---|---|---|---|
| `d693270d6` | `JHonest/SlotClaimsHonest.lean` | sj8-g8 PASSED (1,305 modules, 491 witnesses, standard axioms) | FINDING 3 discharged: `jSlotClaims_ok_of_recordable` (selected-lane claims succeed on tables whose IO private tables have one slice and log below `2^32`, whatever `rho`, `es`, `terms`, claims); builder invariant over `SBTr` (`incDefQZC_recordable`, `outcDefIO_recordable`); W16 block program IO slots (`progW16_io_recS`); at J **`inc_sel_claims_ok`**, **`outc_sel_claims_ok`**, **`blk_sel_claims_ok`**: at every selected slot, every definition the installed `define` returns (any history, draws) passes `jSlotClaims`. Premise: `hEmbFold` (IN-C only, an instance field of `ShieldInstanceOk`). Failure fixture: a two-slice IO table is refused |
| `319039749` | `JHonest/OutValidateHonest.lean` | sj8-g9 PASSED (1,306 modules, 492 witnesses, 1,223 modules / 45,476 declarations, standard axioms) | `validate_outc_of`, `jOutcSlots_shape`, **`outc_validate_ok`**: the OUT-C writer's shape check (`validateStageWireShape` at `jOutStageGeom`) passes on what `OwnedEndpoints.outc` writes at the installed openers. Premises: DATA (`TableOk`, row counts of `A`, `H`) and PUBLIC (`DimOf V.pub.lt V.blk`, `V.lay.logN = V.pub.lt`) |

How the covers will use them: the restated `in_loopErr_some_cover` / block / OUT-C analogues take, instead of
`hClmDet : ∀ df ...`, the definition `df` that `jStSlotProve_refuses` returns (`P.define s hist r.draws = .ok df`), and
close the `jSlotClaims` refusal branch with `*_sel_claims_ok` at that `df`. `outc_validate_ok` replaces the shape
conjunct of `hOutDet`'s last clause.

### Remaining for item 1 (route (b))

- Block writer `BlockWire.encodeInstalledJBlock` at the honest openers: needs `jLimit` success (public), `jValidates`
  on the frame (slot shapes from `jBlockSlots`, mask shape from `maskFrom_laws`, **tower length at most
  `blockTowerCap = 2^20`**), `packMask` success (`HonestGroups.groupRetained_maskFrom` gives the pack), and the byte
  length within `limit`. The tower length bound is a size fact about the honest tower opener's output (TowerTotal /
  ProverBlockTower); not yet located in the tree.
- OUT-C `encodeInstalledJOut` after `attachVerified` (item 4 below).

## Session 4

| commit | file | gate | content |
|---|---|---|---|
| `ddaba755c` | `JHonest/BlockTowerSize.lean` | sj8-g10 PASSED (1,308 modules, 494 witnesses, 1,225 modules / 45,537 declarations, standard axioms) | `ReadsAtMost` for every tower-wire reader; `decodeTower_length_le`, `firstDecode_length_le` (`payloadExtent_le`); **`towerStep_length`**: a tower the installed block verifier's compact step accepts is nonempty and at most `towerJMax`; **`towerJMax_le_cap`** (`towerJMax_value`: 1,019,628 <= 2^20, closed evaluation). Failure fixture: a trailing byte is refused |
| `ddaba755c` | `JHonest/BlockEncodeHonest.lean` | sj8-g10 | `encodeInstalledJBlock_total` (generic writer totality: slot shape, `MaskRetained`, tower within the cap, ceiling and retained extent); `jSlotsLoop_shape`, `jBlockSlots_shape`; `maskRetained_maskFrom`; `jBlkGeom`, `jPk_geom` and closed facts (`jBlk_ceil`, `jBlk_ext` = 210,944, `jBlk_consts`); **`blk_encode_ok`**: the block writer accepts the frame `OwnedBlock.prove` writes, from the producer's own accepting `jBlockSlots`, `maskFrom` and `towerStep` (no premise on any other proof object). Failure fixture: an empty tower is refused |
| `5fc20281d` | root imports | sj8-g10 | |
| `090ecb24c` | root import | sj8-g11 | |
| `540b08c4f` | `JHonest/OutEncodeHonest.lean` | sj8-g11 PASSED (1,309 modules, 495 witnesses, 1,226 modules / 45,546 declarations, standard axioms) | `produceJointTower_verified` (the joint prover returns only bytes its own `jointVerifyX` call accepted); **`attachVerified_iff`, `attach_iff_produce`**: at the installed algorithms `attachVerified = some out` iff the producer's own `produceJointTower` returns `out`; `jointBytes_length`; **`encodeInstalledJOut_total`** (generic OUT-C writer totality: own shape check, three `OutRetained` groups, attached bytes of `jointWireLen`). Failure fixture: wrong-length attachment refused |

`blk_encode_ok` discharges the block writer conjunct of `hBlkDet`'s last clause at the producer's reachable values. The
writer's `jValidates` tower cap is derived, not assumed: the tower reader consumes at most `towerJMax` bytes.

### FINDING 4 (coordinator): `attachVerified` is exactly the joint tower prover's success; its completeness is not in the tree

`attach_iff_produce` proves the attachment clause equivalent to `ProverTower.produceJointTower ... = some out` at the
sample's joint coins (the second `jointVerifyX` repeats the prover's own last step). The block tower has the same
form: `produceBlockTower`'s last step is `towerVerify` on its own bytes, the call `towerStep` makes (paper argument;
the block equivalence is not yet machine-checked). So both
`hBlkDet`'s `tower = .ok tb ∧ towerStep = some et` and `hOutDet`'s attachment reduce to one statement: **the B6b tower
prover succeeds on true claims** (honest completeness of the tower). Prover-side totality exists (`TowerTotal`:
bindJoint, claimBatch, initialWeights, switchPack, challengeIndices; `FoldTotal.proveMaskedFold_total`, which needs
the batched target to equal the true inner product: the true-claims witness fact). The verifier half is not in the
tree: `firstJoint` / `firstBlockReplay` accepting the honest first rung (fold replay, switch-encoding consistency at
the opened positions, Merkle openings) and `laterChain` accepting `proveSuffix`'s rungs (W2, W3, BASE).

Options:
- (a) Prove tower completeness as its own lane (one theorem serves the block and joint towers; `laterChain` is shared):
  per-rung acceptance of the honest fold (`replayFold` of `makeRounds`, partly in `FoldTotal`), switch encoding
  consistency (`switchPack` vs the opened columns), Merkle path acceptance (honest trees, as `PackTotal`), then the
  chain. Several sessions.
- (b) Name "the installed tower prover succeeds" as a witness fact: not admissible (it carries the conclusion).
- Recommended: (a). True claims about the source enter as the witness fact the ruling allows (the batched target equals
  the true evaluation).

### Remaining (route (b))

1. OUT-C writer at J: `encodeInstalledJOut_total` at `OwnedEndpoints.outc`'s segment (`OutValidateHonest.outc_validate_ok`
   for the shape; `OutRetained` from `maskFrom` / `pcsFrom` at `outColumns`, as `HonestGroups` does for `groupAt`;
   attached bytes from `jointBytes_length`).
2. Tower completeness (FINDING 4).
3. `HonestSampleDetOkB` and the three restated cursor covers (session-3 plan item 3), now able to use `inc_encode_ok`,
   `blk_encode_ok`, `outc_validate_ok`, `*_sel_claims_ok`, `attach_iff_produce`.
4. Remaining clauses (`LoopArithmetic`, `ClaimTrue`, `MHonest`, `ColsHonest`, audit and grouping), `hFresh` at J, final
   `jDeployed_complete`.

## Session 5

Rulings in force: option (b); `hFresh` via `squeezeFresh_of_oc` / `startProg_point_fresh` with `KeySepJ`; FINDING 4
option (a): the tower-completeness lane (`claude/seal-tow`) owns block and joint tower success; J8 takes it as ONE
temporary input `hTowerOk`, posted to the coordination log at the start of the session.

| commit | file | gate | content |
|---|---|---|---|
| `710d430cc` | `JHonest/HonestTowerInput.lean` | sj8-g12 PASSED (1,312 modules, 498 witnesses) | **`TowerOkJ P t0 s`** (`hTowerOk`): `blk` = at every reachable block state, after the slot loop and `openingInput`, for every `afterMask`, the installed block tower opener returns bytes and `towerStep` accepts them (hBlkDet's tower conjunct); `joint` = at every reachable OUT-C state, after the slot loop, for the source `jointCommit` makes from the sealed filled planes (not every source) and every ending, `produceJointTower` succeeds on the projected census |
| `710d430cc` | `JHonest/OutRetainedHonest.lean` | sj8-g12 | `outRetained_maskFrom`, `outRetained_pcsFrom`, `OutBoundsOk`; **`outc_encode_ok`**, **`outc_encode_ok_attached`**: the installed OUT-C writer accepts `outc`'s segment with the producer's own joint tower bytes (length from `jointBytes_length`) |
| `710d430cc` | `JHonest/JStagePublicFacts.lean` | sj8-g12 | closed public facts at every `ShieldInstance`: `inV_facts` (`DimOf` stage and endpoint, `lay.logN = pub.lt`, `ed.encCols <= 2^64`), `outV_facts`, `inV_groupBounds` (`GroupBoundsOk`), `outV_bounds` (`OutBoundsOk`) |
| `027218216` | `JHonest/HonestDetOkB.lean` | sj8-g13 PASSED (1,315 modules, 501 witnesses, 1,232 modules / 45,621 declarations, standard axioms) | **`HonestSampleDetOkB`**: `HonestSampleDetOk` with the `forall df` jSlotClaims clauses, hInDet's writer clause, hBlkDet's tower and writer clauses, hOutDet's last clause (every proof, every source) and the unused `bind`/`src` binders removed; everything else unchanged (field names kept) |
| `027218216` | `JHonest/InCoverB1.lean`, `JHonest/InCoverB.lean` | sj8-g13 | **`inc_cover_of_detOkB`**: the IN-C cursor cover on `HonestSampleDetOkB`, same `inCSiteExtractor`; jSlotClaims refusal closed by `inc_sel_claims_ok`, writer refusal by `in_encode_contradictB` (`inc_encode_ok` + public facts) |
| `cd6385559` | root imports | sj8-g13 | |
| `dcab0a51d` (+ root `416e0e224`) | `JHonest/BlkCoverB1.lean`, `JHonest/BlkCoverB.lean` | sj8-g14 PASSED (1,317 modules, 503 witnesses, 1,234 modules / 45,633 declarations, standard axioms) | **`blk_cover_of_detOkB`** (premises `HonestSampleDetOkB`, `hTowerOk`): the block cover, same `blkSiteExtractor`; jSlotClaims by `blk_sel_claims_ok`, tower refusal by `hTowerOk.blk`, writer refusal by `blk_encode_ok` at the producer's own frame |

Method: the restated covers are copies of the original proofs (suffix `B`), made by a text transform of the original
files (rename, `HonestSampleDetOk` to `HonestSampleDetOkB`, a handful of patched lines); the unchanged private helpers are
reused through `open private`. The tower input must be instantiated next to `hDet` (before the `set`s) so that the
`set` abbreviations rewrite it too.

### Premises now (target `jDeployed_complete`)

| premise | status |
|---|---|
| `hTowerOk : TowerOkJ P t0 s` | OPEN, temporary; tower-completeness lane |
| `HonestSampleDetOkB` data fields (`TableOk`, row counts, token root, `MHonest`, `ColsHonest`, `JointCoinsOk`) | witness-table facts; instance at J is item 3 |
| `HonestSampleDetOkB` cursor clauses (`slotD` degree, `LoopArithmetic`, `jStRoute`, `checkSelected`, `pushAll`) | OPEN, item 3 |
| post-loop clauses (`mTrue`, `ClaimTrue`, lengths, `claims.inp/out`, audit and grouping, block `openingInput`) | OPEN, item 3 (witness-relation facts) |
| public J facts for the writers | PROVED (`JStagePublicFacts`) |

## Plan (after session 5)

1. OUT-C cover on `HonestSampleDetOkB` + `hTowerOk` (`InstalledCover28OutC`: copy `out_openM_A_H_cover`, `out_localInv`,
   `out_loopErr_some_cover` (jSlotClaims via `outc_sel_claims_ok`), `out_loopErr_cover`, `out_ownedOk_cover`,
   `out_outOk_extract` (shape: `outc_validate_ok`; attachment: `hTowerOk.joint` + `attach_iff_produce`; writer:
   `outc_encode_ok_attached`), `outc_cover_of_detOk`). Sub-lemma needed: at a reachable OUT-C state,
   `TowerBackend.jointCommit ... s.joint (s.prepared.filled s.unusedJoint) = some st.owner.sourceSeal.source` (from
   `startOf`, `Bookends.sealJSource_reads_filled` and the sourceSeal invariant in `RunInvariants`).
2. Sealed assembly on the B covers: restate `InstalledCover28Sealed`'s use of the three covers with
   `HonestSampleDetOkB` + `hTowerOk`.
3. Item 3: the remaining clauses at reachable states (or named witness-relation facts), then `hFresh` at J and
   `jDeployed_complete` with the evaluated non-refusal bound.

## Session 6

Coordinator ruling (06:44Z / 06:57Z tower-lane notes): the session-5 `HonestTowerInput.TowerOkJ` is false
(`bindBlock` / `bindJoint` refuse an unkeyed transcript; it quantified over every `afterMask` / `ending`). Narrow to
keyed transcripts at the reachable points and take the tower lane's premises (a) true claims, (b) claim
well-formedness, (c) coin shapes; J8 supplies them.

| commit | file | gate | content |
|---|---|---|---|
| `8e0246425` (+ root `efecf75b0`) | `JHonest/HonestTowerInputK.lean` | sj8-g15 PASSED (504 witnesses, 1,235 modules / 45,670 declarations, standard axioms) | **`TowerOkJK`** (fields `blk : BlkTowerOkK`, `joint : JointTowerOkK`): the corrected `hTowerOk`. Same reachable prefixes; `ending.key.isSome` / `afterMask.key.isSome`; hypotheses `TowerClaimsTrue` (a), `SitesWellFormed` / `BlockClaimsWellFormed` (b, incl. the opener's value lists), `TowerCoinsOk` (c), block sources `blockSourceA` / `blockSourceH` committed. Generic in hash and leaf (D109). Instances at J: `towerCoinsOk_joint_exists`, `towerCoinsOk_block_exists` (closed evaluation of the carry fits); toy true / false claim fixtures. Posted to the log 07:05:47Z |
| `efd8bd887` (+ root `28c6d4e03`) | `JHonest/HonestTowerFacts.lean`, `JHonest/OutCoverB1.lean`, `JHonest/OutCoverB.lean` | sj8-g16 PASSED (507 witnesses, 1,238 modules / 45,698 declarations, standard axioms) | **`TowerFactsJ`** (named witness facts (a)-(c) and block source commitment at reachable points); **`outc_source_of_reachable`** (sealed source = `jointCommit` of the sealed filled planes, by induction on `TraceReachable`); **`outc_ending_keyed`**; **`outc_cover_of_detOkB`** (premises `HonestSampleDetOkB`, `TowerOkJK`, `TowerFactsJ`) |
| `09fe3d01c` (+ root `a5ef1a781`) | `JHonest/BlkCoverK.lean`, `JHonest/SealedCoverB.lean`, `JHonest/SealedFreshB.lean` | sj8-g17 PASSED (510 witnesses, 1,241 modules / 45,716 declarations, standard axioms) | **`blk_cover_of_detOkK`** (block cover on `TowerOkJK` + `TowerFactsJ`; the mask transcript is keyed: `maskField_key`, `jStSlotsLoop_key`, `jHdr`/`jStageAbsC` keep the key); **`sealedCover28SpecB`** (28-cursor cover on the three restated covers, bundle `SealedPremisesB`); **`jDeployed_complete_freshB`**: `Complete (classifyModelP R) (jDeployedShieldProtocol ...) εcTarget` |

`BlkCoverB` (session 5) still consumes the superseded `TowerOkJ`; it is not used by the new assembly (only its
`blk_encode_contradictB`, which does not read the tower input).

### `jDeployed_complete_freshB`: premises and bound

Bound: refusal probability `≤ εcTarget + collTotal Coll`; with `Coll := False`, `≤ εcTarget = 2^-40` (J8's budget, the
same 28-cursor site budget as before: `site_budget_le`). Premises:

| premise | kind | status |
|---|---|---|
| `Lq`, `hL20`, `R`, `cfg`, `dBase`, rungs | public instance data | `cfg` unpinned (audit item 7) |
| `hR`, `hWeights`, `hIn`, `hOut`, `hRValid` | statement relation | input facts |
| `hFresh : JDeployedSqueezeFresh ... False` | ROM data-flow fact | OPEN (item 4; plan in session 1: `squeezeFresh_of_oc` + `startProg_point_fresh`, `KeySepJ`, public `cfg.domain.length ≠ 35`) |
| `hDet : JDeployedSampleDetB` = `InstalledSampleOk` ∧ `SealedPremisesB` at every `(G, cs)` | | |
| ... `ShieldInstanceOk` | public instance facts | as before |
| ... `HonestSampleDetOkB` data fields (`TableOk`, row counts, token root, `MHonest`, `ColsHonest`, `JointCoinsOk`) | witness-table facts | named; instance at J is item 3 |
| ... `HonestSampleDetOkB` cursor clauses (`slotD`, `LoopArithmetic`, `jStRoute`, `checkSelected`, `pushAll`) | witness-relation facts at reachable cursors | OPEN (item 3) |
| ... `HonestSampleDetOkB` post-loop clauses (`mTrue`, `ClaimTrue`, lengths, `claims.inp/out`, audit / grouping, block `openingInput`) | witness-relation facts | OPEN (item 3) |
| ... `TowerOkJK` | the one temporary input | OPEN, tower lane |
| ... `TowerFactsJ` (coin shapes, block source commitment, true and well-formed tower claims) | sampler and witness-relation facts | OPEN (derive from `ClaimTrue` / census construction / sampler) |

## Plan (next session; updated in session 7)

1. Item 3, `HonestCursorJ` (session-7 section, "Item 3"): first the two bridges (mask words of `mkMTable`; J's
   `slotPolynomial` at an unselected slot = legacy `slotPolyK` with the agreeing `cs`), then transfer the legacy
   degree and cube-sum lemmas slot by slot (IN-C 4, OUT-C 8, block 23), then the plane bridge for the selected slots,
   then the post-loop facts.
2. `TowerFactsJ` (item 2): coin shapes from the installer (`jInstallFullL1Draws`'s `idealTowerCoins`, as
   `dDraws_coins`); block sources commit (`commitA_total`, `commitH_total_of_words`); true and well-formed claims.
3. `hFresh` at `dT0S` (item 4): the start program must now include the eight header absorbs (`clsHdrOf`).

## Session 7

Rulings in force: option (b); `TowerOkJK` the one temporary input; tower facts derived where they follow; `hFresh` via
`squeezeFresh_of_oc` / `startProg_point_fresh` with `KeySepJ` and the public `cfg.domain.length ≠ 35`; D109.
Main line merged (already up to date at `bdece8056`); `claude/seal-tow` has no gated `TowerOkJK` discharge yet (not merged).

| commit | file | gate | content |
|---|---|---|---|
| `f75e413fd` (+ root `c74d076d8`) | `JHonest/HonestSampleData.lean` | sj8-g18 PASSED (1,325 modules, 511 witnesses, 1,242 modules / 45,762 decls, standard axioms) | **`dSample_data`**: every data field of `HonestSampleDetOkB` at the deployed sample, at every oracle and coin (`HonestSampleDataJ`: `TableOk`, row counts, `MHonest` of the IN-C / OUT-C / block masks, `ColsHonest`, the token root (`dSample_tokenRoot` via `shdP_epTable_root`), `JointCoinsOk` (`dSample_jointCoins`: pair limbs, unused words and source mask words are sampled, canonical by construction; `dDraws_coins`)). One public premise: `BasePadsOk dBase` (the joint source pads the installer keeps from the base draws) |
| `7394189b7` (+ root `a5e342d29`) | `JHonest/SlotArithJ.lean` | sj8-g19 PASSED (1,326 modules, 512 witnesses, 1,243 modules / 45,779 decls) | **`inc_slotD_bounds`, `outc_slotD_bounds`, `blk_slotD_bounds`** (the degree conjunct of each stage clause; public, closed); `SlotSum` at J's `ConcreteSlots.slotData`: **`slotSum_priv`** (claimed sum = cube sum by construction; premises: degree bound, empty hosted list), **`slotSum_standalone`** (+ vanishing cube sum), **`slotSum_own`** (the selected slot's `ownSlotData` keeps it), `jTerms_length`; **`edgeArith_of`**: `EdgeArithmetic` from per-pair `SlotSum` |
| see Log | `JHonest/CursorJ.lean`, `JHonest/SealedFreshS.lean` | sj8-g20 FAILED (the checker requires a module's non-vacuity under its own module name; file renamed `HonestCursorJ.lean` to `CursorJ.lean`), sj8-g21 PASSED (1,328 modules, 514 witnesses, 1,245 modules / 45,829 decls, standard axioms); commit `4618aae3b` (+ root `e9bfc572c`) | **`HonestCursorJ`** (the stage clauses without data fields and degree bounds) and **`detOkB_of`**; FINDING 5 fix (`dT0S`, restated `JDeployedSampleDetS`, `JDeployedSqueezeFreshS`, `jDeployed_complete_freshS`); **`JConfigPins`**, `installedSampleOk_S`, `shieldInstanceOk_S`; **`jDeployed_complete_S`**; `oldT0_forces_eq` |

`BlkCoverB` (session 5) is SUPERSEDED: it consumes the false `HonestTowerInput.TowerOkJ`; nothing in the current
assembly uses it except its `blk_encode_contradictB`, which does not read the tower input.

### FINDING 5 (coordinator): the session-1 start transcript `dT0` is not the deployed run's

`InstalledCover28FreshSeal.dT0 cfg G = Tr.newKeyed (liftH G) cfg.domain cfg.key`. The deployed run's entry is
`WireVerifyH.entryAt`, whose transcript is `clsStart cfg.domain cfg.key cfg.hw (liftH G) stmt =
runOps (Tr.newKeyed ...) (clsHdrOf hw stmt)` (eight header absorbs, `RunAbsHdr.lean` 96-101; `Tr.absorb` replaces the
state by `H ⟨key, absorbMsg ...⟩`, `ExecTranscript.lean` 102). `InstalledSampleOk R t0 s` contains
`R.entry.transcript = some t0`, so `JDeployedSampleDet` (session 2) and `JDeployedSampleDetB` (session 6) require, at
EVERY oracle `G`, `clsStart ... = Tr.newKeyed ...` (machine-checked: `SealedFreshS.oldT0_forces_eq`), i.e. equal
oracle answers at the last header absorb's query and the start query: false at any `G` separating the two (paper; the
two queries differ). So `jDeployed_complete_fresh` / `_freshB` had an unsatisfiable `hDet`. Fixed in `SealedFreshS` at
`dT0S := clsStart ...` (`runDataAt_transcript` by `rfl`; `dT0S_key`: same key, so every `t0.key` premise is unchanged).
The old theorems should be read as superseded by `jDeployed_complete_freshS` / `jDeployed_complete_S`.

### `jDeployed_complete_S`: the exact premise list

`Complete (classifyModelP R) (jDeployedShieldProtocol Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB) εcTarget`
(refusal `≤ 2^-40`), premises:

| premise | kind | status |
|---|---|---|
| `Lq`, `hL20`, `R`, `cfg`, `dBase`, `rJ tJ rB tB` | public instance data | `cfg`, `dBase` unpinned |
| `hR`, `hWeights`, `hIn`, `hOut`, `hRValid` | the statement relation's run shape | public facts of `R` |
| `hPins : JConfigPins cfg` | public config | to be pinned (below) |
| `hPads : BasePadsOk dBase` | public base draws | to be pinned |
| `hCur : ∀ tok v hv G cs, HonestCursorJ (dInst ..) (dT0S ..) (dSample ..)` | witness relation at reachable cursors | OPEN (item 3, plan below) |
| `hTow : ∀ ..., TowerOkJK (dInst ..) (dT0S ..) (dSample ..)` | the one temporary input | tower lane |
| `hTF : ∀ ..., TowerFactsJ (dInst ..) (dT0S ..) (dSample ..)` | witness and sampler facts | OPEN (item 2, not started) |
| `hFresh : ∀ tok v hv, JDeployedSqueezeFreshS ... False` | ROM data-flow fact | OPEN (item 4, not started) |

Fields of `cfg` (and `dBase`) a config export must pin: `cfg.baseEntry` (`EntryFlags`: rulings built, tier ok,
`minBits ≤ floorBits`, `blockCount = 26`, fits NTT, tables ok, joint), `cfg.key` (`isSome`), `cfg.R₀`
(`inputLayoutOk`, `outputLayoutOk`, `load k = some pub ∧ stageOk k pub` and `layoutOk k` for `k < 26`),
`cfg.P₀` (`inRow`, `ioIn`, `ioOut`, `outRow` in the installed 32/34 pattern; `embeddingFold = embFoldL R.inp`;
`statement = R` is already `cfg.hStmt₀`), `R.inp.V = 131072`, `dBase.joint.sourcePads` (length `rows·pads`,
canonical), and for item 4 `cfg.domain.length ≠ 35`.

### Item 3 (`HonestCursorJ`): what is left and how

1. `LoopArithmetic` (per stage, at the reachable start cursor): by `edgeArith_of` + `slotSum_priv` /
   `slotSum_standalone` it is, per slot and reachable cursor: (i) `IndDegLE (slotD) (jF ...)`; (ii) a standalone
   slot's circuit polynomial has zero cube sum; (iii) a host slot's hosted identity; (iv) non-host definitions have no
   hosted entries. Route: J's `slotPolynomial` at an unselected slot IS `HonestShield.slotPolyK` with `cs` = J's
   `readTable` assignment, which equals the legacy `incCs` / `outcCs` on `.a`, `.h`, `.inp` (`claimSem` of `tabMat`
   at the same row counts) but sends `.out` to `0`. So the legacy arithmetic (`inc_slot_step`, `outc_slot_step`,
   `blkU1_slot_step`, `blk*_slot_indDeg`, `*_cubeSum`) transfers to unselected slots given (a) the mask bridge
   `committedMaskWords U (mkMTable ..) = mRowKOf ..` and (b) `cs` agreement on the tables each slot reads. Selected
   slots need the plane bridge: `evalPlaneTable (sourcePlane prepared site) p point` = the legacy boundary table's
   claim value at the point. Blocks read `readBlock` (`BlockSources.readLogical` on `SourceWords`), a second bridge
   to `blkU1TAData` / `blkU1THData`.
2. Cursor facts at selected slots: `take` succeeds (the scheduled site), `checkSelected` (`terminalFor` on the plane),
   `pushAll` on the census.
3. Post-loop: `mTrue` (legacy `IncAccInv`'s `M` clause with the mask bridge), `ClaimTrue` (claims carry
   `readTable` values, true by construction), lengths, audit / grouping (legacy `groupZclaims_*`), the block's
   `openingInput`.

## Session 8

Rulings in force: option (b); `TowerOkJK` the one temporary input; FINDING 5 ruled (the old `jDeployed_complete_fresh` /
`_freshB` are SUPERSEDED: their `dT0 = Tr.newKeyed` is not the deployed entry transcript, which makes their `hDet`
unsatisfiable; `SealedFreshS` at `dT0S := clsStart` is the line going forward; the old files are not edited); `hFresh`
must include the eight header absorbs (`squeezeFresh_of_oc`, `startProg_point_fresh`, `KeySepJ`, public
`cfg.domain.length ≠ 35`); `JConfigPins cfg` and `BasePadsOk dBase` stay public premises (not pinned here). Main line
merged (already up to date); `claude/seal-tow` has no gated `TowerOkJK` discharge yet (not merged).

| commit | file | gate | content |
|---|---|---|---|
| `082d99373` (+ root `eb8f8d587`) | `JHonest/MaskWordsBridge.lean`, `JHonest/SampledCoinsJ.lean`, `JHonest/BlockCommitJ.lean`, `JHonest/SealedFactsS.lean` | sj8-g22 PASSED (1,332 source modules, 518 witnesses, 1,249 modules / 45,880 decls, standard axioms; zk_sj8-g22.out SHA-256 `7db58a0ab8b68ed6ef3772486324f23430bfb6500fa15adbed068b90be007617`) | FINDING 6 (`evalMaskWords`, `evalMaskWords_mkMTable`, `maskPoly_evalMaskWords`, negative control `committedMaskWords_ne_mRowKOf`); **`dSample_jointTowerCoins`, `dSample_blkTowerCoins`** (`towerCoinsOk_ideal`); **`dSample_blockCommit`, `blkCommit_of`** (`BlockPadsOk`, `blockSources_commit`, `packSource_spec`); **`TowerClaimsJ`, `towerFactsJ_of`, `jDeployed_complete_S2`** |

### FINDING 6 (coordinator): J's modelled honest prover reads the mask rows' coefficients, the `M` opening decodes values

`NativeWiring.algorithms` builds every slot's data with `ConcreteSlots.slotData`, whose mask words are
`ConcreteSlots.committedMaskWords U M s j = (pairK U M (2s) (2s+1)).coeff j`: the COEFFICIENTS of the committed row
polynomials. The `M` opening decodes a row as its VALUES on `G_512` (`Sound.mTrue`: `Σ_j w_j · Ah_s(ω^j)`), and the
sampler's `mkMTable` interpolates the mask's coefficient vector on `G_512` (`mkMTable_mA_eval`), exactly as the Rust
does (`zkp-core` `CfsMask.coeffs` are the message words). So the functional values the slot loop accumulates
(`slotAcc`: `c·Σ g` and `g(ρ)` for the mask polynomial the modelled prover used) are not `mTrue` of the committed rows for
generic masks, and the `mTrue` conjunct of `HonestCursorJ` (inherited from `HonestSampleDetOk`) is false at the
installed algorithms; with it, the modelled honest prover's `M` opening is refused (residual nonzero) except on a
negligible set of masks. Machine-checked half (`MaskWordsBridge.committedMaskWords_ne_mRowKOf`): at the all-ones mask
the installed reading of word 1 is `0`, the decoded / legacy word is `1`. The rest is a paper argument (it needs a
reachable state with a returning slot loop at J). This is a Lean-model defect, not a Rust one as far as read
(`ops/zkp-mvp/gpu-metal/zkp-core/src/sumcheck.rs` `CfsMask`, `hashline/src/private_block/argument.rs` 2074-2089).
Soundness is unaffected (the verifier side does not read `committedMaskWords`).

Options:
- (a) RECOMMENDED: change `ConcreteSlots.committedMaskWords` (one line, an existing file another lane owns) to the
  decoded reading, `(pairK U M (2s) (2s+1)).eval (ω^j)` with `ω := algebraMap GF K (rootFp 9).toGF`
  (`MaskWordsBridge.evalMaskWords`). Every proof over `ConcreteSlots.slotData` that I know of is generic in the words
  (`SlotArithJ`, `SlotCanonLaw`); the corrected words then equal the legacy `mRowKOf` (`evalMaskWords_mkMTable`) and the
  legacy `mTrue_evalWeights_eq` / `mTrue_sumWeights_eq` transfer slot by slot (`maskPoly_evalMaskWords`). Needs the
  owner's or the coordinator's edit, then a whole-tree gate.
- (b) A parallel corrected `NativeWiring` / deployed protocol in new files: the deployed protocol statement would no
  longer be `jDeployedShieldProtocol`; very large.
The `mTrue` part of item 3 is STOPPED until this is ruled; the other cursor clauses do not depend on it.

### Item 2 (`TowerFactsJ`): what is derived

- `jointCoins`, `blkCoins` (c): `SampledCoinsJ.dSample_jointTowerCoins`, `dSample_blkTowerCoins`, no premise (the
  deployed installer fills every tower's coins with `idealTowerCoins` from one ideal sample; generic
  `towerCoinsOk_ideal`; fill counts `15823` / `32203`, tails `771` / `773` and `735` / `771`).
- `blkCommit`: `BlockCommitJ.blkCommit_of` (generic `blockSources_commit`; `packSource_spec`), one NEW public premise
  `BlockPadsOk dBase`: every block's A / H source pads are kept from the base draws (`dBase.compact k`), like the joint
  pads of `BasePadsOk`; the config export should pin both. (Remark for the privacy lane, not checked here: the block and
  joint source pads are fixed base draws, not sampled coins.)
- `SealedFactsS.TowerClaimsJ` = the two claim fields (`jointClaims`, `blkClaims`: (a) true and (b) well formed), still
  OPEN; `towerFactsJ_of` assembles `TowerFactsJ`.

### `jDeployed_complete_S2`: the exact premise list

`Complete (classifyModelP R) (jDeployedShieldProtocol Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB) εcTarget`
(refusal `≤ 2^-40`), premises:

| premise | kind | status |
|---|---|---|
| `Lq`, `hL20`, `R`, `cfg`, `dBase`, `rJ tJ rB tB` | public instance data | `cfg`, `dBase` unpinned |
| `hR`, `hWeights`, `hIn`, `hOut`, `hRValid` | run shape of `R` | public facts |
| `hPins : JConfigPins cfg` | public config | to be pinned by the export |
| `hPads : BasePadsOk dBase`, `hBP : BlockPadsOk dBase` | public base draws | to be pinned by the export |
| `hCur : ∀ tok v hv G cs, HonestCursorJ ..` | witness relation at reachable cursors | OPEN (item 3); its `mTrue` conjunct is FALSE as modelled (FINDING 6) |
| `hTow : ∀ .., TowerOkJK ..` | the one temporary input | tower lane |
| `hTC : ∀ .., TowerClaimsJ ..` | witness relation (true, well-formed tower claims) | OPEN (item 2 (a)/(b)) |
| `hFresh : ∀ tok v hv, JDeployedSqueezeFreshS .. False` | ROM data-flow fact | OPEN (item 4, not started) |

## Plan (after session 8)

1. FINDING 6 ruling. With option (a): `mTrue` per stage from `maskPoly_evalMaskWords` + legacy `mTrue_terms_mdot`.
2. Block value lists (item 2 (b), the part named in the brief): `openingInput` returns `(src, csA.map value,
   hs.map value ++ [0])` and `mapShieldClaims` keeps each claim's value (`oneSite` returns `z.value`), so
   `src.a.map snd = va`, `src.h.map snd = vh`, `src.a ≠ []`, `src.h ≠ []`, `auditOk` follow by a `mapM` induction (needs
   `open private oneSite`); then `TermOk` of `splitDyadic`'s terms (alignment by `boundedTz`).
3. Item 3 bridges: `readTable` vs legacy `incCs` / `outcCs` (`.out` sent to `0`), plane to boundary table, `readBlock` to
   `blkU1TAData` / `blkU1THData`; then `LoopArithmetic` slot by slot.
4. `hFresh` (item 4): needs an `OC` (query-logging) form of the honest run up to each of the 28 cursors' sites,
   including the eight header absorbs (`clsHdrOf`) and every Merkle / commitment hash before the site; then
   `squeezeFresh_of_oc`. Multi-session; not started.

## Session 9

Ruling on FINDING 6: option (a) approved as a one-time model correction, with conditions (Rust evidence; the one-line
change in its own commit; full gate; STOP if more than about 5 existing files or any theorem STATEMENT must change;
a non-vacuity fixture). Main line merged (already up to date); `claude/seal-tow` has no gated `TowerOkJK` discharge yet.

### FINDING 6, step 1: the deployed prover commits the mask rows' VALUES on `G_512` (confirmed)

All paths under `ops/zkp-mvp/gpu-metal/`:
- `hashline/src/private_block/protocol.rs:3459` and `hashline/src/private_block/token_io/stage_in.rs:363`: the
  deployed private-block and IN-C paths commit `M` with `zk::mask_commit_tagged`.
- `hashline/src/zk.rs:801-875` (`mask_commit_tagged`; untagged twin `mask_commit`, 749-786): for each mask `s` and each
  part (re, im) the row's MESSAGE is `msg[..len] = CfsMask.coeffs` (+ `MASK_Q` pads), lines 818-822 (fast path) / 852-855; then
  `ntt.inverse(msg)` (835 on the fast path, 856 on the other), and the result `a_coefs` is the row polynomial's
  coefficient vector, encoded on the coset (`encode_coeffs_coset`).
- `zkp-core/src/ntt.rs:54-61`: `forward` maps coefficients to evaluations at `omega^i` (natural order); `inverse` maps
  evaluations to coefficients. So the committed row polynomial's value at `omega_512^j` is the mask's word `j`.
- `zkp-core/src/sumcheck.rs:194-199`: `CfsMask.coeffs` are the words `[a_0, a', a_{j,e}..]` the functionals weigh.
- `hashline/src/zk.rs:1192-1200` (`mask_verify`): the check is `sum over G_512 of q' = Σ θ^i value_i`, i.e. the
  functionals are read on the rows' values on `G_512` (`Sound.mTrue`).
Conclusion: the Rust and the `M` opening agree (values); no Rust bug. The Lean `committedMaskWords` (coefficients) was
the outlier.

### FINDING 6, step 2-3: the edit and the gate

- `ConcreteSlots.lean`: the one line, `committedMaskWords U M s j := (pairK U M (2s) (2s+1)).eval (algebraMap GF K
  (rootFp 9).toGF ^ j)`. No new import needed (`rootFp` is already in scope). Builds (sj8-b3).
- Downstream: the only other file that breaks is this lane's own `MaskWordsBridge.lean`, whose negative control
  `committedMaskWords_ne_mRowKOf` STATES the pre-correction value (`committedMaskWords shdP_U onesM 0 1 = 0`), now false,
  and whose `nonVacuitySpec.honestAccepts` states `committedMaskWords .. ≠ mRowKOf ..`.
- Candidate fix for `MaskWordsBridge.lean` (prepared, NOT committed): rename the negative control to
  `coeffMaskWords_ne_mRowKOf`, stating the pre-correction reading explicitly (`(pairK shdP_U onesM (2*0) (2*0+1)).coeff 1
  = 0`); add `committedMaskWords_eq_evalMaskWords` (`rfl`) and `committedMaskWords_mkMTable` (the installed words are
  `mRowKOf` at an honest table); `nonVacuitySpec` now witnesses `committedMaskWords .. onesM 0 1 = mRowKOf ..` (the
  ruling's item 4 fixture) with the coefficient reading as the failure fixture.
- Whole-tree gate with both edits: `sj8-g24` PASSED (zk_sj8-g24.out SHA-256
  `371a06de2ece7796d8479ddbad870b6e3ed2b97d842f2426e3e3c52a0e029169`; standard axioms only). (`sj8-g23` was killed by
  the session restart, not a failure.) No other existing file needed an edit: every other proof over
  `ConcreteSlots.slotData` is generic in the mask words.
- Files that would be touched: `ConcreteSlots.lean` (the one line) and `MaskWordsBridge.lean` (this lane's own file;
  the statement of its negative control and of its `nonVacuitySpec`). Two files, one theorem statement + one spec.
- STOPPED under the ruling's condition 3 (a theorem STATEMENT must change). Nothing in `formal/` committed. The diff is
  saved as `finding6_candidate.patch` in this directory (SHA-256
  `5874b0d2f0b7d9597e7b4bb306fe7c239a5774eacbd19e2d998547c5528038ec`) and stays uncommitted in the worktree.
- Request to the coordinator: approve the restated negative control (its whole content was the defect being fixed),
  then the plan is: commit 1 `MODEL CORRECTION (J8 FINDING 6):` = the ConcreteSlots line only; commit 2 = the
  MaskWordsBridge restatement; both from the gated tree (re-gate first if the tree moved).

### FINDING 6 landed (coordinator APPROVED the restatement)

| commit | content | gate |
|---|---|---|
| `754fd428f` | `MODEL CORRECTION (J8 FINDING 6):` the one `committedMaskWords` line (`ConcreteSlots.lean`) | sj8-g24 PASSED |
| `b1cea4ebe` | `MaskWordsBridge.lean`: `coeffMaskWords_ne_mRowKOf` (restated control), `committedMaskWords_eq_evalMaskWords`, `committedMaskWords_mkMTable`, fixture | sj8-g24 PASSED |

`git diff` of both files against the commits: empty.

### `mTrue` (item 1 of the session plan): `JHonest/MaskTrueJ.lean`

Commit `0f57f4a12` (root import `ea39a6f88`); gate `sj8-g25` PASSED (1,250 modules / 45,918 decls, standard axioms; zk_sj8-g25.out SHA-256
`d59f4cbfcf53f8e1544a2727e147826a068ffbb3f935436793ab1a9b716e8f92`). Every new declaration name was checked against the tree.


- `FTrue S R mf` / `AccTrue S R acc`: every functional of `acc.fs ++ acc.hostFs` names masks `< S` and its value is the
  sum of its terms' `Block.mdot` on `R`.
- `slot_accTrue`: one honest slot of `ConcreteSlots.slotData` at `M = mkMTable S a ..` keeps `AccTrue` (standalone and
  host sum functionals by `mTrue_sumWeights_eq` + `jMask_mkMTable` + `hosted_mdot`; the eval functional by
  `scVerify_honest`, `scVerify_fin_eq`, `Slot.terminal_iff`, `mTrue_evalWeights_eq`).
- `own_terms_eq` + `slotProve_congr`: the selected slot (`ownSlotData`) proves exactly as `slotData` at the plane the
  schedule fixes (`scheduledPlane_agrees`).
- `proveLoop_accTrue`: J's whole slot loop keeps `AccTrue` under `LoopMaskArith` (per reachable cursor: `ShapeOk`, and
  `SlotMaskArith` at the pair used).
- `mTrue_of_accTrue`: `AccTrue` of the final accumulator IS `HonestCursorJ`'s `mTrue` conjunct.
- New per-slot input `SlotMaskArith` (structure): `deg`, `claimed` = the per-slot facts `LoopArithmetic` already needs
  (`SlotArithJ`); `polyCanon : ∀ vals, (df.poly vals).Canon` (planned from the circuits' `Fp2` operations, not yet
  checked); `hosted` and `ShapeOk` public closed evaluations. Instance: planned together with `LoopArithmetic`.

## Plan (after session 9)

1. `mTrue` per stage: show `s.input.m` / `s.output.m` / `(s.middle k).mask` are `mkMTable 4/8/23 ..` at the sampler,
   `(cfgAlgs P).inSlot s draws` / `outSlot` / `blockSlot` are `loopD` (expected `rfl`), the initial accumulator `{}`
   (`accTrue_empty`); then the three stage wrappers of `proveLoop_accTrue` + `mTrue_of_accTrue`.
2. `ShapeOk` per stage (closed evaluations as in `SlotArithJ`), `polyCanon`, then `LoopArithmetic` / `SlotMaskArith`
   together (same per-slot facts).
3. Block value lists, item 3 bridges, `HonestCursorJ`, `TowerClaimsJ` as in the session-8 plan.
4. `hFresh` on the privacy lane's OC model once it lands.

## Log

- Session 1: `0d7558fd4` InstalledCover28Fresh (gate sj8-g1 PASSED); `ac615fc23` InstalledCover28FreshSeal (gate
  sj8-g2 PASSED); root import lines in a separate commit.
- Session 2: `2b7ec09bf` HonestTreeBridge (sj8-g3), `2d7b386d3` InEncodeTotal (sj8-g4), `ed4b66b2b` HonestGroups
  (sj8-g5), `96aa2bab6` SlotWireShape (sj8-g6), `68d5a601b` InEncodeHonest (sj8-g7); root import lines in separate commits.
- Session 3: `d693270d6` SlotClaimsHonest (sj8-g8); `319039749` OutValidateHonest (sj8-g9); `b49cb26c3` root import
  lines for both (gated in sj8-g9).
- Session 4: `ddaba755c` BlockTowerSize + BlockEncodeHonest (sj8-g10); `5fc20281d` root imports; `540b08c4f` OutEncodeHonest (sj8-g11); `090ecb24c` root import.
- Session 5: `710d430cc` HonestTowerInput + OutRetainedHonest + JStagePublicFacts (sj8-g12); `027218216` HonestDetOkB + InCoverB1 + InCoverB (sj8-g13); `cd6385559` root imports; `dcab0a51d` BlkCoverB1 + BlkCoverB, `416e0e224` root imports (sj8-g14).
- Session 6: `8e0246425` HonestTowerInputK + `efecf75b0` root (sj8-g15); `efd8bd887` HonestTowerFacts + OutCoverB1 + OutCoverB, `28c6d4e03` root (sj8-g16); `09fe3d01c` BlkCoverK + SealedCoverB + SealedFreshB, `a5ef1a781` root (sj8-g17).
- Session 7: `f75e413fd` HonestSampleData + `c74d076d8` root (sj8-g18); `7394189b7` SlotArithJ + `a5e342d29` root (sj8-g19); `4618aae3b` CursorJ + SealedFreshS + `e9bfc572c` root (sj8-g20 failed on the module name; sj8-g21 PASSED).
- Session 8: `082d99373` MaskWordsBridge + SampledCoinsJ + BlockCommitJ + SealedFactsS, `eb8f8d587` root (sj8-g22).
- Session 9: FINDING 6 Rust evidence (values on `G_512`, confirmed); one-line correction + MaskWordsBridge restatement gated (sj8-g24 PASSED); STOPPED before commit (a theorem statement changes); candidate saved as `finding6_candidate.patch`.
- Session 9 (cont.): coordinator approved; `754fd428f` MODEL CORRECTION + `b1cea4ebe` MaskWordsBridge (sj8-g24); `0f57f4a12` MaskTrueJ + `ea39a6f88` root (sj8-g25).

## Session 10

Main line merged (up to date); `claude/seal-tow` has no gated `towerOkJK_holds` yet (head `1918d7fae`), not merged.

### Item 1: per-stage `mTrue` wrappers (`JHonest/MaskTrueStagesJ.lean`)

- `fromAdmissible_masks`: the sampler's IN-C / OUT-C / block mask tables ARE `mkMTable 4 / 8 / 23` of the draws (`rfl`).
- `jInAssign`, `jOutAssign`, `jBlkAssign`: the claim readers `NativeWiring.algorithms` builds (block: the private
  `readBlock`, via `open private`).
- `inSlot_eq_loopD`, `outSlot_eq_loopD`, `blockSlot_eq_loopD`: at a mask equal to `mkMTable S a ..` the three stage
  slot-data functions ARE `MaskTrueJ.loopD` with those readers.
- `loop_mTrue` (generic), `inc_mTrue`, `outc_mTrue`, `blk_mTrue`: the `mTrue` conjunct of `hInDet` / `hOutDet` /
  `hBlkDet`, exactly in `CursorJ.HonestCursorJ`'s form, from `LoopMaskArith` at the start cursor.

### FINDING 7 (coordinator): the cursor clauses' slot arithmetic is false at bad-α heads

`CursorJ.HonestCursorJ` (and `HonestDetOkB.HonestSampleDetOkB`, `InstalledCover28Base.HonestSampleDetOk`, which it
mirrors) asks `LoopArithmetic` at EVERY head (`hInDet`: `∀ tr0 pairs census bind srcRoot`; `hBlkDet`: `∀ trIn ..`;
`hOutDet`: `∀ trIn ..`), with no bad-challenge guard. At a head whose LogUp `α` hits a used table value
(`incAlphaBad` for IN-C, `outcAlphaBad` for OUT-C, `blkU1AlphaBad` for a block), the honest `H` table has
`inv 0 = 0` at that query, the standalone zero-check (IN-C `INC-01`; the block's LogUp slots) has a nonzero
constraint, so its cube sum is the constraint's multilinear extension at `τ`, nonzero for some `τ`; `SlotSum` then fails
(the prover's scalar `c·Σg` is not `Σ(f + c·g)`). Since `hCur` is `∀ tok v hv G cs` and `G` can put `α` there, `hCur`
is unsatisfiable as stated, so `jDeployed_complete_S2` is vacuous in `hCur` (paper argument; a machine check needs a
reachable returning loop at J). The legacy arithmetic carries exactly these guards (`inc_slot_step` `hbad`,
`HonestShieldU1BlockArith` `blkU1AlphaBad = false`).
- IN-C / OUT-C: the J prover already refuses on `incAlphaBad` / `outcAlphaBad` (`OwnedSchedule` 232 / 244) and the
  refusal bound has their sites (`incAlphaBadAt`, card `≤ 2^17`); only the clause needs the guard.
- Blocks: J's block prover does NOT refuse on `blkU1AlphaBad`, and no J cover names the event (`grep` of `JHonest/`:
  no `blkU1AlphaBad`). The legacy W16R2 refusal counts it as a block site (`W16R2Honest.lean` ~625,
  `blkU1AlphaBadP`; `HonestShieldU1SegRefusal.blkU1AlphaBadSet_card`, `≤ 127,736 ≤ 2^17`). So J's 28-cursor refusal
  bound is missing 26 terms of about `2^17 / |K|` (≈ `2^-111` each, about `2^-106` in all): negligible against the
  `2^-40` completeness target, soundness untouched, but the bound as proved rests on a false premise.

Options:
- (a) RECOMMENDED: new guarded cursor predicate (`hInDet` under `incAlphaBad .. = false`, `hOutDet` under
  `outcAlphaBad .. = false`, `hBlkDet` under `blkU1AlphaBad .. bga = false`), re-prove the IN-C / OUT-C covers against
  it in new files (the loop branch is reached only after the prover's α check), and for blocks add a block α-bad
  extractor site (card from `blkU1AlphaBadSet_card`) to a new 28-cursor refusal sum; `εcTarget` keeps `2^-40`.
- (b) Model change: J's block prover refuses on `blkU1AlphaBad` like IN-C / OUT-C (needs Rust evidence first; edits
  an existing file), plus the guards of (a).
Item 2 (`LoopArithmetic` / `SlotMaskArith`) is STOPPED until ruled: under either option the per-slot facts are proved
under the guard, from the legacy per-slot lemmas (`inc_slot*_arith`, `HonestShieldStageOutSlots`,
`HonestShieldU1BlockArith`) through the item-4 `readTable` / plane / `readBlock` bridges. `polyCanon` and `ShapeOk`
do not depend on the ruling.

### Pieces

| commit | file | gate | content |
|---|---|---|---|
| `712c145ee` (+ root `59bf00404`) | `JHonest/MaskTrueStagesJ.lean` | sj8-g26 PASSED (520 witnesses, 1,251 modules / 45,933 decls, standard axioms; zk_sj8-g26.out SHA-256 `402d1a982b5044e7d96026cc64fb861681d368c952831c42b4f7163b2482214e`) | item 1 above |
| `dc1255a91` | `JHonest/ShapeOkJ.lean` | sj8-g27 PASSED | `inc_shapeOk`, `outc_shapeOk`, `blk_shapeOk` (closed evaluations; `ShapeOk` does not depend on FINDING 7) |

### `jDeployed_complete_S2`: premise list (session 10)

Unchanged from session 8 except the status of `hCur`:

| premise | status |
|---|---|
| `Lq`, `hL20`, `R`, `cfg`, `dBase`, `rJ tJ rB tB`; `hR`, `hWeights`, `hIn`, `hOut`, `hRValid` | public instance data / run shape |
| `hPins : JConfigPins cfg`; `hPads : BasePadsOk dBase`, `hBP : BlockPadsOk dBase` | public pins for v1 (pads from the coins once S is READY) |
| `hCur : ∀ tok v hv G cs, HonestCursorJ ..` | OPEN; NOT satisfiable as stated (FINDING 7: no bad-α guard); `mTrue` conjunct now reduced to `LoopMaskArith` (`MaskTrueStagesJ`), `ShapeOk` proved (`ShapeOkJ`) |
| `hTow : ∀ .., TowerOkJK ..` | temporary input (tower lane; joint half done) |
| `hTC : ∀ .., TowerClaimsJ ..` | OPEN (item 5) |
| `hFresh : ∀ tok v hv, JDeployedSqueezeFreshS .. False` | OPEN, on the privacy lane's OC model on S |

## Plan (after session 10)

1. FINDING 7 ruling. Under (a): guarded `HonestCursorJ` in a new file, then `LoopArithmetic` / `SlotMaskArith` per slot
   under the guard from the legacy per-slot lemmas via the item-4 bridges.
2. `polyCanon` per stage from the legacy `.. ∧ ∀ vals, (df.poly vals).Canon` conjuncts (same `define`; check that
   `shdVi` / the legacy `bp` equals `inInstanceV P`'s and the endpoint logs agree, 14 vs `geo.bLogN`).
3. Block value lists, `TermOk`, item-4 bridges, `TowerClaimsJ`.

### Session 10 (cont.): tower merge, FINDING 7 option (a)

Coordinator: FINDING 7 option (a) APPROVED; `claude/seal-tow` gated `towerOkJK_holds` (merged, `3f6f0048b`); S READY
accepted (target `jDeployedShieldProtocolS`, `claude/seal-priv`; not merged yet).

| commit | files | gate | content |
|---|---|---|---|
| `dc1255a91` (+ root `9949cabd3`) | `ShapeOkJ` | sj8-g27 PASSED (521 witnesses, 1,252 modules / 45,941 decls; SHA-256 `185daea4…`) | `inc_shapeOk`, `outc_shapeOk`, `blk_shapeOk` |
| `008de3a4b`, `a83cc027a` (+ root `16f1e85a7`) | `CompleteS3`, `BlkAlphaSiteJ` | sj8-g28 PASSED (541 / 1,272 / 46,451; SHA-256 `93c7c667…`) | `jDeployed_complete_S3` (hTow discharged); block α site: `blkAlphaBadJ` (legacy `blkU1AlphaBadSet`, ≤ 127,736 ≤ 2^17), `blkAlphaGoodAt`, `blkAlphaExtractor`, `siteExtractorA` (block k's reserved kind-5 site 0 replaced), `siteExtractorA_bound_le`, `firesA_of_fires`, `blkAlpha_fires` |
| `f16e953ea`, `5a1e957b9` (+ root `0a366a66a`) | `HonestDetOkG`, `CursorJG`, `InCoverG1`, `InCoverG`, `OutCoverG1`, `OutCoverG`, `BlkCoverG1`, `BlkCoverG`, `BlkCoverGK` | sj8-g29 PASSED (550 / 1,281 / 46,538; SHA-256 `c8c35ac4…`) | guarded predicate (stage clauses under `incAlphaBad = false` / `blkAlphaGoodAt` / `outcAlphaBad = false`); covers re-proved (copies with the guard; IN-C / OUT-C case on α before the loop branches, the α-bad branch is the existing `in_alphaBad_cover` / `out_alphaBad_cover`; block: `blk_cover_of_detOkGA`) |
| see Log | `SealedCoverG`, `SealedFreshG` | sj8-g30 PASSED (552 / 1,283 / 46,563; SHA-256 `7aa5c2bb…`) | `sealedCover28SpecG` on `siteExtractorA`; `siteCtxOfA`, `JDeployedSqueezeFreshSA`, `jDeployed_complete_freshSG`; **`jDeployed_complete_G`** |

Refusal bound: unchanged. `cursorSiteCounts` and the per-kind bounds are the same (`siteExtractorA_bound_le`): the 26
block α events take the 26 reserved kind-5 slots (`zeroExtractor (2^17)`, never fired), already charged
`2^17 · fibC / |Dig|` each. Total = `Σ_sites kPer·fibC/|Dig|` with `Σ kPer ≤ 2^85` (`j8_bad_values_le`), `≤ εcTarget =
2^-40` (`site_budget_le`), plus `collTotal = 0` with no exception event.

`jDeployed_complete_G` premises: public `hRValid`, `hPins : JConfigPins cfg`, `hPads : BasePadsOk dBase`,
`hBP : BlockPadsOk dBase`; run shape `hR hWeights hIn hOut`; OPEN `hCur : ∀ tok v hv G cs, HonestCursorJG ..` (item 2,
now satisfiable in form); OPEN `hTC : ∀ .., TowerClaimsJ ..`; OPEN `hFresh : ∀ tok v hv, JDeployedSqueezeFreshSA ..
False` (privacy lane's pOC on S; must cover the 26 block α sites). `TowerOkJK` is no longer a premise.

## Plan (after session 10)

1. Item 2 under the guard: `LoopMaskArith` / `LoopArithmetic` per slot from the legacy per-slot lemmas
   (`inc_slot*_arith` with `hbad`; `HonestShieldStageOutSlots`; `HonestShieldU1BlockArith` with
   `blkU1AlphaBad = false`, from `blkAlphaGoodAt` via `blkU1AlphaBadSet_mem_TU1` + `blkU1AlphaBad_eq_true_imp`),
   through the item-4 bridges (`jInAssign` / `jOutAssign` vs `incCs` / `outcCs`, `.out ↦ 0`; plane; `jBlkAssign` vs the
   block tables). `polyCanon` from the legacy conjuncts. `ShapeOk` done.
2. Block value lists, `TermOk`, `TowerClaimsJ`.
3. Restate the final theorem at S (`jDeployedShieldProtocolS`, `JDeployedConfigS`), generic in `LeafRule` / tags;
   pins become facts about pads from the coins (`jInstallSourcePads`); `hFresh` on the privacy lane's pOC.

- Session 10: `712c145ee` MaskTrueStagesJ (sj8-g26); `dc1255a91` ShapeOkJ (sj8-g27); merge seal-tow `3f6f0048b`; `008de3a4b` CompleteS3, `a83cc027a` BlkAlphaSiteJ (sj8-g28); `f16e953ea` HonestDetOkG + CursorJG, `5a1e957b9` guarded covers (sj8-g29); SealedCoverG + SealedFreshG (sj8-g30, see git log); root imports in separate commits.

## Session 11

Main line merged (`docs/zkmatrix-poc/ZK60_DECISIONS.md` only). `claude/seal-tow` (gated `towerOkJK_holdsR`, stow-g12) and
`claude/seal-priv` (pOC parts 1-5) not merged yet: item 4 needs them, items 1-3 do not.

### Item 1: `LoopArithmetic` and `polyCanon` under the guard

Route: both the `LoopArithmetic` and the `mTrue` conjuncts of `HonestCursorJG` reduce to `MaskTrueJ.LoopMaskArith`
(per reachable cursor: `ShapeOk` and `SlotMaskArith` at the pair the slot uses); per slot, `SlotMaskArith` at an
unselected slot comes from the legacy per-slot lemmas through the reader bridge.

| commit | files | gate | content |
|---|---|---|---|
| `3476a0bd4` (+ root `a885574ca`) | `LoopArithJ`, `IncSlotsJ` | sj8-g31 PASSED (1,287 modules, standard axioms; zk_sj8-g31.out SHA-256 `5b2cf9db…`) | below |
| `873d6228b` (+ root `5ef67a79f`) | `IncLoopJ` | sj8-g32 PASSED (1,288 modules, standard axioms; zk_sj8-g32.out SHA-256 `0c996c9d…`) | below |
| `b0b627b23` | 25 own files, `nonVacuitySpec` only | sj8-g32 PASSED | NV hygiene, below |

- `LoopArithJ`: `slotSum_of_maskArith`, `edgeArith_of_mask`, **`loopArith_of_mask`** (`LoopMaskArith` → `LoopArithmetic` on
  `loopD`), `loopMaskArith_of_edges`; bridge `stgPrivVals_congr`, **`slotPolynomial_none_eq`** (J's slot polynomial at an
  unselected slot IS legacy `slotPolyK` for any reader agreeing on the slot's private commitments);
  **`standalone_maskArith`** (a standalone unselected slot's `SlotMaskArith` from the legacy facts).
- `IncSlotsJ`: `inc_legacy_facts` (all four IN-C slots, from `inc_slot{0..3}_arith`; slots 1, 2 under
  `incAlphaBad = false`; slot 1 also `Rp.inp.Valid`, `V = 131072`, admissible tokens); **`inc_polyCanon`** (every IN-C
  slot); `inc_tabs_noOut` (slots 0, 2, 3 name no `.out` table); `jInAssign_agrees` (J's reader = legacy `incCs` off
  `.out` at the legacy tables, `claimSem_rows`); `inc_unsel_maskArith`, `inc_edge_unsel`, **`inc_edge_unsel_J`**
  (`EdgeMaskArith` at slots 0, 2, 3 at EVERY cursor, on `jInAssign`, public pin `embeddingFold = embFoldL`).
- `IncLoopJ`: `incHead_draws`; `inc_loopMaskArith_J`; **`inc_cursor_arith_J`**: at every IN-C head off the guard, the
  `LoopArithmetic` and `mTrue` conjuncts of `hInDet`, given ONE open input `h1`: `EdgeMaskArith` at slot 1 (selected,
  lane `.output`) at every cursor.

### What is left of item 1 (exact)

1. **Selected slots (the plane bridge).** IN-C slot 1, OUT-C slot 0 (lane `.input`, reads `.inp`), and each block's
   selected slots (`Blk.selected k`). Their private IO word is `OwnedSlot.terminalFor (plane lane) p rho es`'s
   `value pair` (masked extension of `evalPlaneTable` with the J pair as the own-round mask word), not a table read.
   Needed: (a) a K-level form of `SelectedTerminal.value` / `evalPlaneTable` (multilinear in the point, linear in the
   extension challenges) for `IndDegLE`; (b) on the boolean cube with all extension bits `0` it equals the legacy
   boundary read (`TB` data rows = J's source plane `sourcePlane prepared site`: IN-C `B_in` 2^19 words = legacy
   `TB` 32 rows of 2^14; bit order `eqW` MSB-first vs `tabMat`), and every IN-C / OUT-C circuit carries the `eq`
   factor `(1 - prod e)` so the extension-bit-1 points vanish (`cubeSum_split_ext`); so the cube sum equals the legacy
   one. polyCanon there: `inc_polyCanon` already covers IN-C slot 1.
2. **OUT-C unselected slots 1-7.** Same route, but kinds `priv` (1, 3) and `host` (2, 4): the host slots' `claimed`
   reads `acc.scalars` of slots 1, 3, so `EdgeMaskArith` holds only at reachable cursors: needs a J twin of
   `OutcAccInv` (scalars / cs lengths, canonical, priv sums) carried through `advance`, then `outc_slot*_arith`.
   Only slot 0 reads `.inp` (J reads `0`), as for IN-C's `.out`.
3. **Blocks.** Reader bridge `readBlock` (`BlockSources.readLogical` on `SourceWords`) vs legacy `blkU1TAData` /
   `blkU1THData`; guard `blkAlphaGoodAt` → `blkU1AlphaBad = false` (`blkU1AlphaBadSet_mem_TU1`,
   `blkU1AlphaBad_eq_true_imp`); legacy `HonestShieldU1BlockArith` / `blkU1_slot_step`.

### Non-vacuity hygiene (coordinator relay of Neon's J10-audit reading, `NV_TRIVIAL`)

This lane's own files with `premises _ := True` (25): `InCoverB`, `InCoverB1`, `InCoverG`, `InCoverG1`, `HonestDetOkB`,
`HonestDetOkG`, `CursorJ`, `CursorJG`, `HonestSampleData`, `OutCoverB`, `OutCoverB1`, `OutCoverG`, `OutCoverG1`,
`SealedCoverB`, `SealedCoverG`, `SealedFreshG`, `CompleteS3`, `BlkAlphaSiteJ`, `BlkCoverB1`, `BlkCoverG1`,
`BlkCoverGK`, `BlkCoverK`, `BlockCommitJ`, `SealedFactsS`, `HonestTowerFacts`. Each now keeps its statement and adds a
concrete fixture, the stage's installed slot schedule `(m, k, d)` (IN-C / OUT-C / block), with the witness "every
scheduled slot has degree `≥ 1`" and the failure control "past the schedule the degree is `0`" (closed `decide`).
Honest limit: for the covers whose statement is a projection of `HonestSampleDetOk*` / `TowerFactsJ`, the fixture is
the schedule, not a constructed sample (no concrete `ShieldInstance` is cheap to build). The 11 `Tower*` files with
the same pattern come from `claude/seal-tow` (merged), not this lane.
Three more files with `premises _ := True` (`BlockRunPub`, `InstalledPremises`, `ShieldSample`) are already on the
main line (not edited here; existing files).

### Plan (after session 11)

1. Item 1, the plane bridge for the selected slots (IN-C slot 1 first: the open `h1` of `inc_cursor_arith_J`). Data
   check done on paper: legacy `shdP_incTBData` row `r < 32`, column `col` holds token `(r·16384+col)/4096`, coordinate
   `(r·16384+col) % 4096` (zero past 3072) of `Rp.inp.emb`; J's `planeWord` holds `state (i/4096, i%4096)` (zero past
   3072): same flat layout, so the bridge needs `shdU1_blkState .. 0 = emb` and the `eqW` / `tabMat` bit order.
2. OUT-C: J twin of `OutcAccInv` through `advance`, then slots 1-7 from `outc_slot*_arith`; slot 0 = plane bridge.
3. Blocks: `readBlock` bridge, guard conversion, `blkU1_slot_step` facts.
4. Then the per-slot cursor facts (`take`, `checkSelected`, `pushAll`), post-loop facts, item 2 (`TowerClaimsJ`),
   item 3 (`HonestCursorJG` assembly), item 4 (restate at S, merge `claude/seal-tow` / `claude/seal-priv`).

- Session 11: `3476a0bd4` LoopArithJ + IncSlotsJ, root `a885574ca` (sj8-g31); `873d6228b` IncLoopJ, `b0b627b23` NV hygiene, root `5ef67a79f` (sj8-g32).

## Session 12

Main line merged (`dd9d0a85f`, D109). `claude/seal-tow` / `claude/seal-priv` not merged yet (item 5 only).

### Item 1: the plane bridge, generic part (`JHonest/PlaneTermJ.lean`)

- `terminal_value_toK`: J's selected word `T.value pair` (from `OwnedSlot.terminalFor`) read in `K` is
  `eval·Π(1 − e) + pair·maskCoef es r`, canonical (canonical challenges and pair).
- `evalPlaneTable_single`: a one-slice table (offset 0, coefficient 1) evaluates to `Σ_{i<2^log} eqP(point, i)·plane_i`.
- `claimSem_single`: the legacy `Link.claimSem` (R rows, `2^c` columns) of `buildClaim` for such a table with
  `log = a + c` and mask row `m` (`2^a ≤ m`, `m + 1 < R`) is `cd·Σ_r eqP_a(r)·Σ_t Y(r,t)·eqP_c(t) + cm·(Σ_t Y(m,t)eqP_c(t) +
  U·Σ_t Y(m+1,t)eqP_c(t))`.
- **`terminal_claimSem`**: if the matrix's data rows hold the plane (`Y(r,t) = plane[r·2^c + t]`) and its mask rows `m`,
  `m + 1` hold the pair's limbs, the legacy claim value IS J's terminal (and the terminal exists).
- **`patchSelected_eq`** (with `lanePriv`, `selectedPrivate_ge`, `set_stgPrivVals`): J's patched private words equal the
  legacy words of a reader agreeing off the selected lane and reading the selected table as the terminal (needs exactly
  one lane-private table, `tabs.filter (lanePriv lane) = [.priv p]`).
- `standalone_maskArith_of_eq`: `SlotMaskArith` at a standalone slot from `slotPolynomial = slotPolyK` and the legacy facts.

Planned use (IN-C slot 1): a ghost legacy `IncRand` equal to J's except `bMask` rows constant at the pair's limbs, so
`slotPolynomial = slotPolyK` at the ghost for EVERY point, and `inc_slot1_arith` at the ghost gives `IndDegLE` and the
cube sum. Needs canonical pairs, so `h1` becomes "at every cursor whose pairs agree with the prepared source"
(`advance_pairCounts` carries it), and the selected pair is canonical from the coins (`dDraws_coins`).

### FINDING CFG-1 (coordinator ruling: model correction): STOPPED, condition 3

Re-pinning `shdP_incGeo` / `shdP_outcGeo` (shared W16R2 definitions) to `bLogN 12 / 134 rows / 128 data rows` is not a
constant update: 76 files read the 14 / 38 / 32 geometry (`shdN_Gb := rfl`, `incElog V.pub 14`, `tabMat 38 14`,
`shdP_incTB` 38 × 2^14, the soundness lane's `JRunSoundClosure/Stages/*`). Pins only (geometry left at 14) breaks the IN-C
slot-1 bridge above at `m = 128` (the legacy B table has 38 rows). Posted options (log, 12:53Z): (a) shared re-pin
(multi-lane rewrite), (b) RECOMMENDED J-local deployed geometry (new J IN-C / OUT-C verifier defs, legacy untouched);
`PlaneTermJ` already fits `a = 7, c = 12, R = 134, m = 128`; only the boundary-reading slots (IN-C 1, OUT-C 0) need the
deployed-geometry per-slot arith; (c) pins only, rejected.

Ruling (coordinator): (b) APPROVED on condition that S's verifier / prover do not read the B geometry. Checked and
posted with file:line (log 12:57Z): J has no B root (`jIncFrame`, `OutcV.frame`, `hasB = false`); the B fields reach J
only through the selected boundary table's `Priv` (`maskRow`) and its `rowLog`, which `recordOf` and
`terminalFor` / `evalPlaneTable` never read; no other `.inp` / `.out` table sits at a `bLogN` slot (IN-C slot 0 uses
`epLogN` / `epDataRows`); `mGeom` reads no `Sched.rowLog`; blocks: only the IO slots 21 / 22 name `.inp` / `.out`
(`BlockDefineW16.lean:492-494`), both selected. MODEL CORRECTION (CFG-1): pins re-pinned to `(128, 130, 128, 130)` in
`InstalledCover28Base.lean:773-775` and `SealedFreshS.lean:267-269`; `SealedFreshS` non-vacuity now `RowPins
deployedRows` with failure control `¬ RowPins (32, 34, 32, 34)`.

IN-C slot 1 at `inRow = 128` (route, not yet written): J's verifier keeps `bLogN = 14`, so J's `.out` claim has
`rowLog 14`, mask row 128; the legacy `incCs` reads only 38 rows, so the ghost cannot hold the pair at row 128.
Route: J's slot polynomial does not read `maskRow` (`terminalFor`, `selectedPrivate`, `tabVals`, and `jInAssign .out = 0`),
so J's `slotPolynomial` at `df` (bInRow 128) equals it at `df'` = the legacy `incDefQZC` at bInRow 32 on the same draws
(tabs differ only in the `.out` `maskRow`; `poly`, `hosted` equal; `P.geom` / `slotShape` / `rowLog` do not depend on
bInRow). At `df'` apply `terminal_claimSem` with `a = 5, c = 14, R = 38, m = 32` and the ghost `bMask`, then
`inc_slot1_arith` at bInRow 32.

### Coordinator relay: S CORRECTED (block α refusal `jBlkTabBad`)

For item 5: prove the S refusal event (`tabBadAt`: α equals the fold of any of 16 columns at any of `2^14` entries) is
inside the charged `blkU1AlphaBadSet` or has `≤ 2^17` values per block. Note the crude count is `16·2^14 = 2^18`; the
`≤ 2^17` bound needs the padding structure (padded entries repeat active ones; at `nG = 0` one extra value). If only
`2^18` is provable, the reserved kind-5 slots (`zeroExtractor (2^17)`) need re-accounting; the total stays far below
`2^-40` (about `2^-105`), so no budget issue, a proof restructure only.

### Pieces (session 12)

| commit | files | gate | content |
|---|---|---|---|
| `16cc8f5ae` (+ root `fddeb0d66`) | `JHonest/PlaneTermJ.lean` | sj8-g33 PASSED; with the root import sj8-g34 PASSED (1,289 modules / 46,741 decls, standard axioms; zk_sj8-g34.out SHA-256 `324b2533d52e8501…`) | the generic plane bridge above |
| `8d37aea50` | `InstalledCover28Base.lean` (pin lines 773-775 only), `SealedFreshS.lean` (pins + non-vacuity) | sj8-g34 PASSED | MODEL CORRECTION (CFG-1) |

### Plan (after session 12)

1. IN-C slot 1 at `inRow = 128` by the `df'` route above (ghost rnd at bInRow 32 + `terminal_claimSem` +
   `patchSelected_eq` + `standalone_maskArith_of_eq`), then `inc_cursor_arith_J` without `h1` (pairs-agree invariant;
   `inc_edge_unsel_J` already holds for any bInRow).
2. OUT-C slots 1-7 with a J twin of `OutcAccInv` (drop the legacy `.inp` claims conjunct); slot 0 as IN-C slot 1.
3. Blocks: `readBlock` bridge; 4. cursor/post-loop facts, `TowerClaimsJ`, `HonestCursorJG`; 5. restate at S (see above).

- Session 12: `16cc8f5ae` PlaneTermJ (sj8-g33), root `fddeb0d66`; `8d37aea50` MODEL CORRECTION (CFG-1) (sj8-g34).

## Session 13

Main line merged (up to date). `claude/seal-tow` / `claude/seal-priv` not merged (item 5 only).

### Item 1: IN-C slot 1, no open input (DONE)

Route as planned in session 12, with one change: the legacy side is at mask row `32` on a GHOST `IncRand`, and the
two `BlockParams` (`shdVi .. b` and `shdVi .. 32`) are related by a propositional variable count (`inc_slotN1`) and
`Fin.cast` transport, never by unfolding: a definitional comparison of the two instances unfolds their `define`
fields (timeouts at 1.6M heartbeats). Lesson for blocks / OUT-C slot 0: never let the elaborator compare two
`bp`s that differ in a mask row; transport along `slotN` equalities, rewrite row logs through a per-`b` lemma
(`inc_rowLog`), and rewrite legacy readers through `incCs_a`-style `rfl` lemmas (an `rfl` that compares two `incCs`
with different `TB` explodes in `mkPcsTable`).

| commit | files | gate | content |
|---|---|---|---|
| `d3ab90cca` (+ root `ae13b51f4`) | `SelectedRetargetJ`, `IncSlot1J`, `IncSelJ` | sj8-g35 PASSED (1,292 modules / 46,810 decls, standard axioms; zk_sj8-g35.out SHA-256 `ef135bdd545ba481…`) | below |
| `f449429d4` | `IncSlot1J`, `IncSelJ` (NV only) | sj8-g36 PASSED (SHA-256 `f2d308c3c38c02a9…`); J10 audit PASS, all three NV STRONG | non-vacuity on owned definitions |

- `SelectedRetargetJ` (generic, reusable for OUT-C slot 0 and the blocks' IO slots): `withRow`;
  **`privateWords_retarget`** (J's patched words at a slot whose last private table is the selected one ARE the legacy
  words with that table's mask row moved to any `m`, for a reader agreeing off it and reading it as J's terminal);
  `tabVals_last_priv`; `stgPrivVals_params_congr`; `facts_cast`, `stgWords_cast` (transport along `n = m`);
  `standalone_maskArith_of_fun`.
- `IncSlot1J`: `ghostRnd` (B_in mask rows `32`, `33` constant at the pair's limbs), `PlaneIsEmb`, `bY_plane`,
  `bY_mask0/1`, `incDefQZC_regeo`, **`inc_slot1_poly_eq`** (J's slot-1 polynomial at mask row `b` = ghost legacy
  `slotPolyK` at row `32`, re-indexed).
- `IncSelJ`: `PairsCanon`, `take_pair_canon`; **`loopMaskArith_of_edges_agree`** (the pairs-agree invariant through
  `advance_pairCounts`); `inc_slot1_maskArith`; `inc_edge_sel_J`; **`inc_cursor_arith_J2`** (the LoopArithmetic and
  mTrue conjuncts of `hInDet`, no `h1`); `inC_plane_prepare`, **`planeIsEmb_prepare`** (at `ShieldSample.prepare`).

`inc_cursor_arith_J2` premises: sample tables `hA hH hT hm` (by `rfl` at `fromAdmissible`), `hEmb` (public pin), input
shape `hP hV hx`, `hfit` / `hPl` (from `planeIsEmb_prepare` + `shdU1_blkState_zero`), and **`PairsCanon
smp.prepared`** (NEW, a coin fact: `d.pairs` canonical; to be discharged from the coin model with `dDraws_coins`).

### Plan (after session 13, item 1)

2. OUT-C. Slots 1-7: priv slots (1, 3) need no invariant (their scalar is `ofK (cubeSum poly + c·G)`); host slots
   (2, 4) need the J twin of `OutcAccInv`: `cs` / `scalars` lengths `= s`, canonical, and `scalars[k].toK =
   outcPrivSum k + cs[k].toK · G_k` for `k = 1, 3` (`G_k` = cube sum of J's committed mask). Carry it through
   `advance` (needs a lemma: `jStSlotProve`'s acc has `cs ++ [c]`, `scalars ++ [D.scalar ..]`, from `slotProve`'s
   `slotAcc`; both `advance` branches). Generalise `loopMaskArith_of_edges_agree` with an invariant. Legacy facts:
   `outc_slot{1..7}_arith` at `shdVo .. P.outRow w.v` with `TB` arbitrary (`hwv : w.v = P.verdict`), `jOutAssign`
   vs `outcCs` off `.inp`. Slot 0: ghost `TB` (data rows = final trajectory plane, mask rows the pair) at row `32`
   through `privateWords_retarget`; check `BndTableSpec` for the ghost and `shdU1_blkState_last` for the plane.
3-5 unchanged.

### Item 2 (OUT-C), generic part (session 13)

| commit | files | gate | content |
|---|---|---|---|
| `c319b1f2d` (+ root `03eb48442`) | `SlotAccJ`, `SlotKindsJ` | sj8-g37 PASSED (SHA-256 `37dc41a5697918e9…`) | below |
| `77eff341d` | same (refinement + NV) | sj8-g38 PASSED (562 witnesses; SHA-256 `f688b45f09bbde19…`); J10 audit PASS on `6292d0d3e..77eff341d`, all five session-13 modules NV STRONG, no spotlights | `HostAcc`, `CsGrows` |

- `SlotAccJ`: `slotProve_acc`, `jStSlotProve_accCs`, **`advance_acc`** (one loop step appends `slotC` to `acc.cs` and the
  used pair's slot-data scalar to `acc.scalars`, both branches); **`invLoopMaskArith`** (`LoopMaskArith` from edges at
  reachable cursors that agree with the source and satisfy any invariant the step keeps).
- `SlotKindsJ`: `scalar_priv_toK`, `scalar_host_toK`; **`priv_maskArith`** (a private slot needs only degree, empty
  hosted list, canonical outputs); **`host_maskArith`** (from `cubeSum Q = κ·X` and `HostAcc acc k X G_k`);
  `slotC_canon`.

### Plan (after session 13)

2. OUT-C, specific part (next): new file with `tb0` (empty `B` table: legacy `outcCs .. tb0` reads `.inp` as `0` =
   `jOutAssign`, so J's reader equals the legacy one on EVERY commitment at hist's `γ, α`; slots 1-7 need no `hTB`);
   `outInstanceV P = shdVo .. P.outRow P.verdict` and `hwv : w.v = P.verdict`; elog `fun _ => endpointLogN` is
   `fun _ => 14` by `rfl`; per slot: 1, 3 `priv_maskArith` (`outc_slot1/3_arith`), 2, 4 `host_maskArith`
   (`outc_slot2/4_arith`; slot 4 needs `outcAlpha_ne_u8K` from the guard), 5, 6, 7 `standalone_maskArith`;
   invariant `OutAccJ s acc` (lengths `= s`, canonical, `HostAcc` at `k = 1` for `s > 1`, `k = 3` for `s > 3`) kept by
   `advance_acc` + `scalar_priv_toK` + legacy cube sums; loop by `invLoopMaskArith` with ONE open input `h0` (slot 0).
   Then slot 0 by the IN-C route (`privateWords_retarget`, ghost `B` table at row `32`; check `BndTableSpec` for the
   ghost and `shdU1_blkState_last` for the plane).
3-5 unchanged (blocks `readBlock`; cursor / post-loop facts, `TowerClaimsJ`, `HonestCursorJG`; final theorem at S with
   the merges, the block-α count, the premise list). New premise to discharge in item 4/5: `PairsCanon smp.prepared`.

- Session 13: `d3ab90cca` + root `ae13b51f4` (sj8-g35); `f449429d4` NV (sj8-g36); `36a68e241` record; `c319b1f2d` +
  root `03eb48442` (sj8-g37); `77eff341d` (sj8-g38).

## Session 14

Main line merged (up to date at start). `claude/seal-tow` / `claude/seal-priv` not merged (item 5 only).

### Item 1 (OUT-C) DONE, no open input

| commit | files | gate | content |
|---|---|---|---|
| `ffad149d6` (+ root `84973b9ff`) | `OutcSlotsJ` | sj8-g39 PASSED (SHA-256 `168a638d90cf05d0…`) | slots 1-7, invariant, loop with slot 0's edge as the one input |
| `c8dfa4615` (+ root `45cbd3675`) | `OutcSlot0J` | sj8-g40 PASSED (564 witnesses; SHA-256 `e715accbbfb0c91e…`) | slot 0 (ghost boundary table), `outc_cursor_arith_J2` |
| `57730d479` (+ root `919d75095`) | `StageSampleJ` | sj8-g41 PASSED (565 witnesses, 1,299 modules; SHA-256 `32ec087665e4ca1b…`) | sample premises at `fromAdmissible`, `dSample_pairsCanon` |

- `OutcSlotsJ`: `tb0` (empty table) and `outcCsL`: J's OUT-C reader IS the legacy `outcCs TA TH tb0` on EVERY commitment
  (`jOutAssign_agrees`; `.inp` reads `0` on both sides), so the legacy `outc_slot{1..7}_arith` (any `TB`) apply as they
  stand. `outc_priv_maskArith` (1, 3; also J's scalar `= outcPrivSum s + c·G s`), `outc_host_maskArith` (2, 4, from
  `HostAcc` of the hosted slot), `outc_sa_maskArith` (5, 6, 7); `OutAccJ` (lengths + `HostAcc` at 1, 3 once written),
  `outAccJ_step`, `outc_inv_step` (via `SlotAccJ.advance_acc`); `outc_edge_unsel`, `outc_loopMaskArith`
  (`invLoopMaskArith`); at J: `outInstanceV_eq` (rfl), `outc_loopMaskArith_J`, `outc_cursor_arith_J` (verdict moved
  by `rw` along `hwv : w.v = P.verdict`, never by unfolding).
- `OutcSlot0J`: the IN-C slot-1 route. Ghost `B_out` = the HONEST legacy constructor `shdP_outcBndTable w.y25
  (ghostBnd pair)` (mask rows 32, 33 constant at the pair's limbs; prox, pads zero), so `BndTableSpec` holds by
  `shdP_outcBndTable_spec` and `outc_slot0_arith` applies at bOutRow 32. `outc_slot0_poly_eq` (J's slot-0 polynomial
  at mask row `b` = ghost legacy `slotPolyK` at row 32, via `privateWords_retarget` + `terminal_claimSem` with `R = 38,
  a = 5, c = 14, m = 32`), `outc_slot0_maskArith`, `outc_edge_sel_J`, **`outc_cursor_arith_J2`** (LoopArithmetic +
  mTrue of `hOutDet`; premises: `hwv`, sample tables `hA hH hm`, `PlaneIsOut w.y25` on the `.outC .input` plane and
  its length, `PairsCanon smp.prepared`, head draws canonical, `outcAlphaBad = false`); `outC_plane_prepare` (plane 26
  = `siteRow (sites - 1)`), `planeIsOut_prepare`.
- `StageSampleJ`: **`dSample_pairsCanon`** (the open premise `PairsCanon smp.prepared`, item 4, from `dDraws_coins`),
  `fromAdmissible_pairsCanon`, `fromAdmissible_outV` (`w.hv_spec`), `fromAdmissible_outPlane`
  (`shdU1_blkState_last`), `outcHead_draws_canon`; **`outc_cursor_arith_fromAdmissible`** and
  **`inc_cursor_arith_fromAdmissible`**: both endpoint stages' LoopArithmetic + mTrue at the sampler's sample, every
  sample premise discharged; remaining premises: the sampled pair limbs below the modulus (`dDraws_coins` at `dSample`),
  IN-C's public pins `embeddingFold = embFoldL` and `inp.V = 131072`, head draws canonical / of length 15
  (`incHead_draws`, `outcHead_draws_canon`), the α guards.

### Plan (after session 14)

2. **Blocks (next).** The reader is `readBlock` = `BlockSources.readLogical` on `SourceWords` (data = `blkU1TAData`
   rows `< 2280` / `blkU1THData` rows `< 2516` flattened; mask rows VIRTUAL, constant at `c.aPairs` / `c.hPairs` limbs,
   `legacyWord`), the legacy reader `blkU1Cs` = `claimSem 2504/2606 14` of `tabMat` of `blkU1TA w rnd` / `blkU1TH ..`.
   (a) Ghost `BlkU1Rand` whose `aMask` / `hMask` rows are the compact pairs' limbs (the legacy block lemmas are `∀ rnd`;
   `M` = `blkU1TM rnd` does not read `aMask` / `hMask`). (b) Generic bridge (new, the core): `readLogical g v z =
   claimSem R lc 0 (tabMat R lc rows) z` when `rows`' flat words agree with `legacyWord g v` on every index the claim
   reads and the claim's parts share the first part's column key (`claimWeights` reads only the FIRST part's key;
   `zpartWeights` splits `logSize` vs `logCols`: whole rows with `eqTableMsb (point.take lr)` row weights, or a
   sub-row slice at `offset % 2^lc`); the honest claims from `define` meet it (audit invariant). (c) Then per slot
   `blkU1_slot_indDeg`, `blkU1_host_cubeSum_eq_hosted`, `blkU1_standalone_cubeSum_eq_zero`, `BlkU1AccInv` priv sums, on
   the ghost; the IO slots 21 / 22 by `privateWords_retarget` with ghost `TB_prev` / `TB_next`
   (`FullBndTableSpecU1`, planes `2k+1`, `2k+2`); guard `blkAlphaGoodAt` → `blkU1AlphaBad = false`.
3. Per-slot cursor facts (`take`, `checkSelected`, `pushAll`), post-loop facts, `TowerClaimsJ`, `HonestCursorJG`.
4. `PairsCanon` DONE (`dSample_pairsCanon`).
   Risk noted for 2(a): the ghost must leave `blkU1THData` rows `< 2516` unchanged; they read `blkU1HValK w rnd bga`
   (its `H_U` row reads `hURaw` only, checked); confirm `blkU1HValK` reads no `hMask` before relying on it.
5. Final theorem at S (merges, block-α count, premise list) unchanged.

- Session 14: `ffad149d6` + root `84973b9ff` (sj8-g39); `c8dfa4615` + root `45cbd3675` (sj8-g40); `57730d479` + root `919d75095` (sj8-g41).

## Session 15

Main line merged (up to date at start). `claude/seal-tow` / `claude/seal-priv` not merged (item 3 only).

### Risk check (blocks, 2(a)): no finding

`blkU1HValK` reads the randomness only at plane 43 through `blkU1HUVal rnd`, which reads `rnd.hURaw` only
(`HonestShieldU1BlockTables.lean:232`, `:617-660`). It never reads `hMask`; `hValK_ghost` is `rfl`.

### Item 1 (blocks): the reader bridge DONE

| commit | files | gate | content |
|---|---|---|---|
| `e27609456` (+ root `2d5c8f5d6`) | `BlkReadJ`, `BlkRangeJ` | sj8-g42 PASSED (1,301 modules in the axioms scope, standard axioms; SHA-256 `17e730fa5375af24…`) | generic bridge; program range check |
| `c2c2a6eea` (+ root `6431cb1f8`) | `BlkGhostJ` | sj8-g43 PASSED (1,302 modules in the axioms scope; SHA-256 `497737e98088d858…`) | ghost randomness, words, the reader on built claims, unselected slot polynomial |
| `e3d7ef497` (+ root `53647e754`) | `BlkSlotsJ` | sj8-g44 PASSED (1,303 modules in the axioms scope; SHA-256 `42c98e452e23ffa8…`) | private and standalone (`3`, `19`, `20`) block slots |

- `BlkReadJ` (generic): `readLogical_eq` (a claim of readable parts is read as the sum of its parts' values),
  `partVal_toK`, `legW_sumY`, `claimSem_legW` (the legacy claim value is `Σ_parts Σ_f Y(f)·legW(f)` on flat words, from
  the soundness lane's `ClaimW.claimW_legW`), **`readLogical_claimSem`**: J's block reader IS `Link.claimSem` on any
  matrix holding the legacy view's words, for a claim that is `ClaimW.ClaimAl` (aligned, every part keyed as the head)
  with well-formed parts inside the matrix.
- `BlkRangeJ`: `privRangeB` (an `A` / `H` table: nonempty slices, log `< 64`, point of its log, data slices inside the
  data words, reserved pair at an even row in the virtual mask rows `[2280, 2502)` / `[2516, 2604)`), **`progW16_range`**
  (by `decide +kernel` at `(0, 0, 0, 0)`, transported to every `(cnA, cnM, ioIn, ioOut)` as `AlJ.progW16_al`),
  `defineS_range`, `RangeSpec`; `buildClaim_claimAl` (from `AlJ.buildClaim_al` + `ClaimTab.key_eq`), `buildClaim_in`,
  `buildClaim_wf`.
- `BlkGhostJ`: **`ghostBlkRnd rnd c`** (the sampled `BlkU1Rand` with `aMask` / `hMask` rows the compact pairs' limbs);
  `taData_data`, `thData_data` (data rows unchanged), `taData_mask`, `thData_mask`; **`wordsA`**, **`wordsH`** (the
  legacy view of `blockOfWitness w rnd c` reads the ghost `blkU1TA` / `blkU1TH` at every flat word below `2502·2^14` /
  `2604·2^14`); `tbE` (empty boundary table); **`readBlock_built`**: at J's program (`Pj.define = defineS (progW16
  (cfgShieldU1 cnA cnM) ioIn ioOut) pubs`, `Pj.logCols = 14`), for every private table of an accepted definition and
  canonical `rho`, `readBlock (blockOfWitness w rnd c) hist p.cm (buildClaim ..) = blkU1Cs (blkU1TA w ghost)
  (blkU1TH w ghost (β, γ, α)) tbE tbE p.cm (buildClaim ..)` (`.inp` / `.out`: both `0`); `stgPrivVals_built`,
  **`slotPolynomial_blk`**: J's slot polynomial at an UNSELECTED slot of `atLog (jNoLeg Pl) e` IS `blkSlotPolyK Pl cs`
  for a reader agreeing on the built claims.
- `BlkSlotsJ`: `csG` (ghost legacy reader, `tbE` boundaries), `blkRdJ`, `pJ = atLog (jNoLeg (shdU1_blkParams ..)) 14`;
  **`blk_poly_eq`** (J's slot polynomial at an unselected slot = `blkU1SlotPolyK` of `csG` at the history's `(β, γ, α)`);
  **`blk_priv_maskArith`** (private slots, any `s < 23`), `blk_priv_scalar` (J's private scalar = ghost cube sum
  `+ c·G`, what the hosts read); **`blk_sa_maskArith`** (slots `3`, `19`, `20` under `blkU1AlphaBad = false`).

Lessons (block tables): never restate `(blockOfWitness ..).a.data` as an `ofFn` term and close by `rfl` (maximum
recursion: the elaborator unfolds `List.ofFn 2280`); unfold `blockOfWitness`, `dsimp only`, then `exact` a lemma with the
row function left as `_`. `split_ifs` on `blkU1TAData` exceeds simp's steps; rewrite the if-chain with explicit
`if_neg (show ¬ (r.val = k) by omega)` steps, or `rw [dif_pos h, dif_pos h]` for two sides differing only in a branch.

### Plan (after session 15)

1. **Blocks, per slot (next).** New file `BlkSlotsJ`. At the ghost (`TB_prev = TB_next = tbE` for unselected slots):
   - J's reader agrees on built claims (`readBlock_built`) → J's slot polynomial = `blkSlotPolyK (shdU1_blkParams ..)
     (blkU1Cs ghost tbE tbE)` (`slotPolynomial_blk`, `hrow` from `blkRowLog_eq`; `jPk_cov` + `hvp'` as in
     `BlkCoverB1.lean:163-175`);
   - priv slots and standalone `3, 19, 20`: DONE at the legacy instance (`BlkSlotsJ`); at J still needed: the
     guard `blkAlphaGoodAt` → `blkU1AlphaBad Ly Pb bga = false` (`BlkAlphaSiteJ.blkAlphaBadJ` is the legacy bad set),
     and the instance's `Ly`, `Pb` = the witness's (`shdU1_Pk0_eq_blkParams` vs `shdU1_layer k`, `shdU1_blkPub`);
   - host slots (`2, 14-18`, SEVERAL hosted slots each): generalise `SlotKindsJ.host_maskArith` to a hosted list; a J
     twin of `BlkU1AccInv` (lengths, `recs_def`, `priv_ok` against `spSum P (polyS ..) bga recs j`), kept by
     `SlotAccJ.advance_acc`; J's private scalar `= spSum + c·G` via `blkU1SlotPolyK_eq_polyS` at `seenOf bga recs' j`;
     `blkU1_host_cubeSum_eq_hosted` (needs `recs_def` at the host's records: a NEW lemma that `advance` appends the
     slot record with the drawn challenges, `OwnedSchedule.appendSlot`; `SlotAccJ.advance_acc` gives only `cs` /
     `scalars`). Multi-host `SlotMaskArith`: `hostedSum_ok_val` (`HonestShieldBlockArith.lean:438`). The legacy
     `seenOf_append_lt_u1` is private: re-prove or `open private`.
   - loop by `invLoopMaskArith` with slots `21`, `22` as the open edges.
2. **IO slots 21 / 22** (selected): `privateWords_retarget` with ghost `TB_prev` / `TB_next` = honest boundary tables of
   the prepared planes `2k + 1`, `2k + 2` (`FullBndTableSpecU1`), pair at row `32`; `blkU1_slot21/22_cubeSum`.
3. Per-slot cursor facts, post-loop facts (`openingInput` needs `mapShieldClaims` to accept: `BlkRangeJ` already gives
   the ranges `oneSite` checks), `TowerClaimsJ`, `HonestCursorJG`, remaining public pins.
4. Final theorem at S (merges `claude/seal-tow`, `claude/seal-priv`; block-α count `≤ 2^17` or re-account; premise
   list), unchanged.

- Session 15: `e27609456` + root `2d5c8f5d6` (sj8-g42); `c2c2a6eea` + root `6431cb1f8` (sj8-g43); `e3d7ef497` + root `53647e754` (sj8-g44).

## Session 16

Main line merged (up to date at start). `claude/seal-tow` / `claude/seal-priv` not merged (item 5 only).

### Items 1-3 (blocks): host slots, IO slots, J wiring DONE

| commit | files | gate | content |
|---|---|---|---|
| `b590c76aa` (+ root `41f7b608f`) | `BlkHostJ` | sj8-g45 PASSED (570 non-vacuity witnesses, 1,302 modules in the axioms scope; SHA-256 `856a864c870d639f…`) | host slots, accumulator invariant, block loop |
| `73893830c` (+ root `109ceb2dd`) | `BlkWireJ`, `BlkIoProgJ`, `BlkIoJ`, `BlkIoWireJ` | sj8-g46 PASSED (574 non-vacuity witnesses, 1,306 modules in the axioms scope; SHA-256 `bdbccefe0a34f073…`) | J wiring, IO slots 21 / 22, IO edges at the sample |

- `BlkHostJ`: `slotProve_rec`, `jStSlotProve_rec`, **`advance_rec`** (one loop step appends the slot record; its draws
  are the drawn challenges; `appendSlot` through `open private`), **`hostL_maskArith`** (a slot hosting a LIST of
  slots, from `HostAcc` at every hosted slot and `cubeSum Q = Σ κ·X`), `spG` (ghost legacy `spSum` of `polyS` at
  `blkU1CmData` of the ghost tables, `tbE` boundaries), **`BlkAccJ`** (lengths, `recs_def`, `priv_ok`: private scalar
  `= spG + cs[j]·gJ j`), `blkAccJ_zero`, `blkPoly_eq_polyS`, **`blkAccJ_step`** (from `advance_acc` + `advance_rec` +
  `blk_priv_scalar`), **`blk_host_maskArith`** (slots `2`, `14`-`18`, from `blkU1_host_cubeSum_eq_hosted` at the ghost),
  `blk_edge_unsel`, **`blk_loopMaskArith`** (block `LoopMaskArith` at `jNoLeg (shdU1_blkParams ..)`, elog `14`, from
  the IO slots' edges; invariant `s < 23 → BlkAccJ`).
- `BlkWireJ`: **`blkP_eq`** (`((cfgAlgs P).middle k).P = jNoLeg (shdU1_blkParams .. (shdU1_layer k) (shdU1_blkPub ..))`
  by `shdU1_Pk0_eq_blkParams`), **`blkAlphaBad_false`** (`α ∉ blkAlphaBadJ` and `α` canonical give
  `blkU1AlphaBad = false`, via `blkU1AlphaBad_eq_true_imp` + `blkU1AlphaBadSet_mem_TU1`), `blk_selected_none`, `smpA`
  (the sampler's sample), `IoEdges`, `blk_loopMaskArith_J`, `blk_cursor_arith_J` (the sample's block reader IS
  `blkRdJ` of `shdU1_blkWitnessAt`, by definition of `fromAdmissible`).
- `BlkIoProgJ`: `progW16 c ioIn ioOut` vs `progW16 c ioIn' ioOut'` differ only in the `.inp` / `.out` mask rows
  (`numTabs_re`, `numProg_re`, `progW16_getD_re`), **`defineS_re`**.
- `BlkIoJ`: the OUT-C slot-0 route for the block IO slots: ghost `ghostBndU1` / `ghostTBU1 = shdU1_bndTable y ..`
  (mask rows 32, 33 at the pair; `FullBndTableSpecU1` by `shdU1_bndTable_spec`), `privateWords_retarget_b` (the
  retarget bridge with agreement on BUILT claims only, `BlkGhostJ.stgPrivVals_built`), `io_tabs`, **`io_poly_eq`**
  (J's IO-slot polynomial = legacy `blkSlotPolyK` at endpoint rows `32` on the ghost boundary table),
  **`io21_maskArith`**, **`io22_maskArith`** (from `blkU1_slot21/22_cubeSum` at `ioIn = ioOut = 32`).
- `BlkIoWireJ`: `site_plane_prepare`, `planeIsOut_site` (site `2k+1` reads plane `k`, site `2(k+1)` plane `k+1`),
  **`blk_ioEdges`**, **`blk_cursor_arith_fromAdmissible`**: block `k`'s `LoopArithmetic` and `mTrue` conjuncts of
  `hBlkDet` at the sample; premises: sampled pair limbs `< P64` (as for OUT-C), `β`, `α` canonical, the guard
  `α ∉ blkAlphaBadJ P k β γ`.

Fit to `CursorJG.HonestSampleDetOkG.hBlkDet` (`CursorJG.lean:108`): its `LoopArithmetic` conjunct is
`blk_cursor_arith_fromAdmissible`'s at `cur0 = {recs := [], acc := {}, ..}` and `bga = (jBga ..).1`; its guard
`blkAlphaGoodAt P s k trIn` unfolds to the `hgood` premise; `β`, `α` canonical are `canon_challengeFp2Of` (to wire in
item 4).

### Block-α count (coordinator relay, checked)

`BlkAlphaSiteJ.blkAlphaBadJ_card` already gives `≤ 2^17` per block from `blkU1AlphaBadSet_card` (`≤ 127,736`).
S's refusal (`claude/seal-priv`, `JPrivacy/LeafRuleRunC.lean:60`) is `tabBadAt Ly Pb bga = decide (∃ t : Fin 16,
∃ i : Fin 2^14, foldWd β γ (tabTupU1 Pb nG t i) = α)`, at block `k`'s layer / cast public data (`jBlkTabBad`, the same
`min k 25` / `cast` as `shdU1_Pk0`, so `= shdU1_layer k`, `shdU1_blkPub` under `ShieldU1Run`). It applies: `TU1 Pb nG
(t, b) = tupK (tabTupU1 Pb nG t (msbIndex 14 b))` (`BlockW16U1LookBase.lean:253`) and `blkU1AlphaBadSet_mem_TU1`
covers EVERY `j : TbIxU1`, so `{α.toK : tabBadAt}` ⊆ `blkU1AlphaBadSet Ly Pb [β, γ]` once `msbIndex 14` is onto
`[0, 2^14)` and `foldWd` maps to `fold` on canonical words (`blkU1AlphaBad_eq_true_imp` does that step). Not yet
written: the bridge `tabBadAt = false → α ∉ blkAlphaBadJ` (or `→ blkU1AlphaBad = false` directly) and the
probability accounting at S. No re-accounting needed; total unchanged.

Docstring nit noted (coordinator): `OutcSlot0J.lean:3` says the deployed out_row is 128; it is 130. Fix only when the
file is touched for another reason.

`BlkTabBadJ` (`bbb5dda67` + root `058a91068`, sj8-g47 PASSED: 575 witnesses, 1,307 modules; SHA-256 `e8211d34b477462f…`): **`foldWd_mem_badJ`**: every folded table entry of block `k`
(column `< 16`, index `< 2^14`, `tabTupU1` at the block's layer / public data), read in `K`, lies in
`blkAlphaBadJ P k β γ` (via `blkU1AlphaBadSet_mem_TU1` at `msbBits 14 i`). So S's refused `α` set is inside the counted
set.

### Plan (after session 16)

1. Item 4: per-slot cursor facts (`take`, `checkSelected`, `pushAll`), post-loop facts, `TowerClaimsJ`,
   `HonestCursorJG`, the remaining public pins.
2. Item 5: merge `claude/seal-tow` (`towerOkJK_holdsR`), `claude/seal-priv` (S corrected); the bridge from S's
   `tabBadAt = false` (`jBlkTabBad`) to `blkU1AlphaBad = false` at canonical `α` (`blkU1AlphaBad = true` gives an
   active index `i < 2^14` with `α = foldWd β γ (tabTupEU1 ..)`, i.e. a `tabBadAt` hit; `jBlkTabBad = tabBadAt` at
   `shdU1_layer k` / `shdU1_blkPub` under `ShieldU1Run`); the probability side by `foldWd_mem_badJ` +
   `blkAlphaBadJ_card`; the final theorem and the premise list.

- Session 16: `b590c76aa` + root `41f7b608f` (sj8-g45); `73893830c` + root `109ceb2dd` (sj8-g46); `bbb5dda67` + root `058a91068` (sj8-g47).

## Session 17

Main line merged at start (`204e99c5b`: J v2 config constants, `JDeployedConstsJ`). `claude/seal-tow` / `claude/seal-priv`
not merged yet (item 5). Privacy lane's J8 driver/emitter interface (QLOutC / QLEmit / QLDrive, gated spriv-g33..35;
log 15:29:46Z) noted for the item-5 driver.

### FINDING 8 (posted 15:31Z; coordinator ruling: option (a))

`HonestCursorJG.hInDet` / `HonestSampleDetOkG.hInDet` required `jStRoute .. (jIncSel i) i hist cur.tr = .ok ()` at every
reachable IN-C cursor. At the selected slot 1, `jStRoute` runs `define` first (`JRunStage.lean:77-83`), and IN-C slot 1's
`define` is `incDefQZC` (`StageVerifyExecInC.lean:165-169`), which refuses through `nonzeroE` on a zero among draws
12..16. Those draws come from the cursor's transcript (after slot 0), and the clause quantifies over every keyed
`tr0`, so it is false for essentially every oracle: `hCur` was unsatisfiable. OUT-C slot 0 (`outcDefIO`, no `nonzeroE`)
and block IO slots 21 / 22 (`defineS`, `nonzero = []`, `BlockDefineW16.lean:492-494`) keep the unconditional clause.

Fix (option (a)), new copies only, no existing file edited:
- `HonestDetOkGR.HonestSampleDetOkG2`, `CursorJGR.HonestCursorJG2`: the IN-C route conjunct becomes
  `∀ df, define .. = .ok df → jStRoute .. = .ok ()`; everything else unchanged. `detOkG2_of_G`, `cursorG2_of_G`: the old
  predicates give the new ones.
- `InCoverBR.in_loopErr_some_coverB2`: the route-error branch splits on `define` at the cursor's draws: acceptance
  contradicts `hRt`; refusal goes to the IN-C kind-4 site through `incDefine_refuses_sites`, the same code path the
  `slotProve` branch already uses.
- `InCoverG1R`, `InCoverGR`, `OutCoverG1R`, `OutCoverGR`, `BlkCoverG1R`, `BlkCoverGR`, `BlkCoverGKR`, `SealedCoverGR`,
  `SealedFreshGR`: renamed copies against the new predicate (every cover took the whole predicate, so the block and
  OUT-C covers needed copies too; their proofs are unchanged). **`SealedFreshGR.jDeployed_complete_G2`**: as
  `jDeployed_complete_G`, premise `hCur : ∀ .., HonestCursorJG2 ..`.
- `RouteIncJ.inc_route_J` / `inc_route_forall`: the weakened IN-C route clause HOLDS at J at every cursor (unselected
  slots trivially; slot 1 by `incDefQZC_eq_of_ok`: its only IO table is the `Out` table). `jStRoute_some_of`,
  `jStRoute_none` (abstract in the parameters).

Budget evidence (condition 1). The event "IN-C slot 1's `define` refuses" is covered by already-charged sites, with no
new site and no new term:
- `incDefine_refuses_sites` (`InstalledCover28Base.lean:1382-1404`): every IN-C `define` refusal has a zero draw at an
  entry of `incNzList`;
- `incNzList` (`HonestShieldSegRefusal.lean:801-802`) = `(1, 12..16)` (slot 1's five batching draws) and `(2, 17..19)`;
  8 entries;
- `cursorSiteCounts .inC 4 = 146` (`InstalledCover28.lean:314`); the kind-4 extractor at `idx < incNzList.length` is the
  unit-zero extractor on that draw (`InstalledCover28InC.lean:204-207`), charged `kPer 4 = 1` value
  (`HonestClassifyCount.lean:381`); the sum over all sites is `InstalledRefusalBound.lean:304-312` (`Σ kPer ≤ 2^85`,
  `≤ εcTarget`).
- No double count: the bound sums over SITES (`SiteIdx j8SiteCounts`), once each; the new branch routes to an existing
  site. No gap: every route error is either a `define` refusal (that site) or contradicts `hRt`.
- At S: these IN-C sites are the J protocol's; whether S's refusal sum reuses `siteExtractorA`'s IN-C family is checked
  in item 5 (no change to S's verifier is involved).

Fixtures (condition 2): `CursorJGR.nonVacuity` / `InCoverBR.nonVacuity`: draws `[1, 1, 1, 1]` pass `nonzeroE` (define can
accept; route then required, and `RouteIncJ` proves it), `[1, 0, 1, 1]` is refused, and slot 1's draws 12..16 are
`incNzList` entries inside the 146 charged kind-4 sites, `kPer 4 = 1` (closed `decide`). `RouteIncJ.nonVacuity`:
`routeOk .output` holds with one `Out` table, fails with two.

Non-vacuity of `hCur` (condition 3), honest status: `HonestCursorJG2` has three conjunct groups per stage. Proved at
the sampler's sample so far: LoopArithmetic + `mTrue` (IN-C, OUT-C, blocks: sessions 13-16) and now the IN-C route
clause (`inc_route_forall`). Still open (item 4): `take` / `checkSelected` / `pushAll` at selected slots, the OUT-C and
block route clauses (need `define` success: OUT-C slot 0 deterministic, blocks `HistCanon`), and the post-loop facts.
`hCur` is not yet shown inhabited; it is no longer refuted.

### Pieces (session 17)

| commit | files | gate | content |
|---|---|---|---|
| `6dcc19071` (+ root `c5b0363c6`) | `InCoverBR`, `HonestDetOkGR`, `CursorJGR`, `InCoverG1R`, `InCoverGR`, `OutCoverG1R`, `OutCoverGR`, `BlkCoverG1R`, `BlkCoverGR`, `BlkCoverGKR`, `SealedCoverGR`, `SealedFreshGR`, `RouteIncJ` | sj8-g48 PASSED (1,406 source modules, 1,323 in the axioms scope, AXIOMS OK, 589 NV witnesses; SHA-256 `12c779002278962f…`) | FINDING 8 fix; IN-C route clause at J |
| `0c9b75f66` (+ root `036aaf57c`) | `RouteOutJ` | sj8-g49 PASSED (1,407 source modules, 1,324 in the axioms scope, AXIOMS OK, 590 NV witnesses; SHA-256 `ea610850841aa6d3…`) | `outc_route_J`: OUT-C route clause, unconditional (`outcDefIO_ok`) |

Lessons: (1) a `dsimp only` reducing the `match` after `rw [hdf]` inside `jStRoute` at a CONCRETE stage `bp` hit kernel
deep recursion at 19.8 GiB; the abstract lemmas `jStRoute_some_of` / `jStRoute_none` (parameters abstract) avoid it.
(2) Never `cp` a whole scratch directory into `formal/`: an old scratch dir held stale copies of four owned files
(restored from HEAD with `git restore` before any build; nothing committed from them). Use a fresh per-session dir.

### Plan (after session 17)

1. Item 4, route clauses: IN-C (`inc_route_forall`) and OUT-C (`outc_route_J`) DONE. Blocks: `Blk.selected k i`
   (21 / 22) needs `define` success = `HistCanon` (α, β canonical: premises as in `blk_cursor_arith_fromAdmissible`;
   recorded draws canonical along reachable cursors: induction on `proveSlotCursor` with `BlkHostJ.advance_rec` +
   `chalVec_canon`) and the slot's `nonzero = []` (`rawSlot` at `scIOIN` / `scIOOUT`, `BlockDefineW16.lean:492-494`;
   `numTabs` keeps `nonzero`), plus `routeOk` on the evaluated tabs (one IO table per IO slot: an `IoRecS`-style
   invariant through `numTabs` / `eval`, as `SlotClaimsHonest.progW16_io_recS`).
2. Item 4, selected-slot facts (`take`, `checkSelected`, `pushAll`), generic route: `jStSlotProve ok r` gives `define`
   ok at `r.draws` (unfold, cases), `HonestShield.slotProve_ok_struct` (es canonical, ≠ 0, ≠ 1, lengths), terms =
   `ownSlotData` terms at `slotRho` (`slotSP` projection, `rfl`), `df.tabs = l ++ [.priv p]` with no lane table in `l`
   (`incDefQZC_eq_of_ok`, `outcDefIO_ok`, block program), `selectedPrivate_append_last`, `stgPrivVals_len_count`;
   `jSlotClaims` over `l ++ [.priv p]` records exactly `[(lane, recordOf ..)]` (induction, as
   `jSlotClaims_ok_of_recordable`); `checkSelected_total`; `SiteClaimOk` from `record`'s fields: `2^log ≤ width`,
   alignment, point length, `canon_mul`, `mulW_w2`, nonzero `oneMinusProd` / `maskCoef` through `toK` (`PlaneTermJ`
   `oneMinusProd_toK`, `maskCoef_toK`, `Fp2.toK_injective`), value canonical (`terminal_value_toK`); `take` by
   `livePairs_take_total` with the schedule's site (`Stage.site`) = `pairs.next` (`advance_pairCounts`).
3. Item 4, post-loop facts, `TowerClaimsJ`, assembly of `HonestCursorJG2` at the sample, remaining public pins (J v2
   constants from `JDeployedConstsJ` on the main line).
4. Item 5 unchanged (merges `claude/seal-tow`, `claude/seal-priv` with the privacy lane's QLDrive / QLEmit interface;
   `tabBadAt = false → blkU1AlphaBad = false`; final theorem at S on `HonestCursorJG2`; check that S's refusal sum
   reuses the IN-C kind-4 family; premise list).

- Session 17: `6dcc19071` + root `c5b0363c6` (sj8-g48); `0c9b75f66` + root `036aaf57c` (sj8-g49).

## Session 18

Main line merged at start (already up to date). `claude/seal-tow` / `claude/seal-priv` not merged before the item-4
pieces below (see the plan).

### Item 4: route clauses and selected-slot conjuncts DONE (all three stages)

| commit | files | gate | content |
|---|---|---|---|
| `d521f9d8c` (+ root `f9295eb59`) | `RouteBlkJ` | sj8-g50 PASSED (1,408 modules, 1,325 in the axioms scope, AXIOMS OK, 591 NV witnesses; SHA-256 `8fd8057a4baa3722…`) | block route clause |
| `3439997db` (+ root `fe571ec50`) | `SelCheckJ`, `BlkSelJ` | sj8-g51 PASSED (1,410 modules, 1,327 in the axioms scope, AXIOMS OK, 593 NV witnesses; SHA-256 `35d9638b2a3a9236…`) | generic `checkSelected` / census record / `take`; block selected-slot conjuncts |
| `67d1e5016` (+ root `00195af66`) | `OutcSelJ`, `IncSelCJ` | sj8-g52 PASSED (1,412 modules, 1,329 in the axioms scope, AXIOMS OK, 595 NV witnesses; SHA-256 `b54779394a64e0d9…`) | OUT-C and IN-C selected-slot conjuncts |

- `RouteBlkJ`: `cursor_recs_canon` (recorded draws canonical along `proveSlotCursor`, by `advance_rec` +
  `chalVec_canon`), `jBga_canon` (`β`, `α` are drawn challenges), `routeOk_snoc`, `blkIo_define_ok` (IO slots 21 / 22:
  `nonzero = []`, so `defineS` accepts wherever `HistCanon`; the table list routes by `io_tabs`), **`blk_route_J`**,
  **`blk_route_cursor`** (`hBlkDet`'s route conjunct, at every cursor reached from the empty start, no premise beyond
  `ShieldU1Run`). With `RouteIncJ` / `RouteOutJ` all three route clauses hold at J.
- `SelCheckJ` (generic): `slotProve_out`, `ownSlotData_terms_sel`, `jSlotClaims_snoc_rec` (one record, the last lane
  table's, at ordinal `privTabCount l`), `siteClaimOk_of_record` (unit slice at offset `0`, canonical point, the slot's
  checked `e` (canonical, `≠ 0`, `≠ 1`) give `cd ≠ 0`, `cm ≠ 0` in the field, so `SiteClaimOk n n`), `pushAll_single`,
  `SelShape`, **`checkSelected_of_prove`** (an accepted owned slot passes `checkSelected`, emits its one record, and the
  record passes `SiteClaimOk` at a canonical pair), `cursor_pairs`, `takes_zero`, `takes_succ`, **`take_at_cursor`**,
  `sourcePlane_length`.
- `BlkSelJ`: `slotData_terms_len` (one private word per private table), `pair_getD_canon`, `io_coords`
  (IO table point `ρ_0 .. ρ_18`), `blk_selShape`, `blk_takes21` / `blk_takes22`, **`blk_sel_J`**.
- `OutcSelJ`: `outc_selShape` (`outcDefIO_ok`: `Inp` table, log 19, verdict-row fixed bits then `ρ_0 .. ρ_11`),
  **`outc_sel_J`**.
- `IncSelCJ`: `inc_selShape` (where `incDefQZC` accepts: `Out` table, log 19, `ρ_5 .. ρ_11` then `r_emb` = head draws
  `3 .. 14`), **`inc_sel_J`**.

Premises of the selected-slot conjuncts, classified: `ShieldU1Run P.statement` (public fact, blocks), `hEmb :
P.embeddingFold = embFoldL P.statement.inp` (public fact, IN-C), `PairsCanon s.prepared` (sampler fact: the sampled
pairs are canonical words), IN-C head `ch.length = 15` and canonical (both hold at the head: `incHeadDraws = 15`,
`chalVec_canon`; to be discharged at assembly). Nothing in "other". No new probability term.

Status of `hCur` (`HonestCursorJG2`) at the sample: LoopArithmetic + `mTrue` (sessions 13-16), all three route
clauses, all three selected-slot conjunct groups: PROVED. Still OPEN: the post-loop facts of each stage (`fs` length,
`mTrue` at the end, `ClaimTrue` of the accumulated claims, claim counts, `auditClaims` / `openingGroupsAt`, block
`openingInput`), and the assembly. `TowerClaimsJ` OPEN.

### Plan (after session 18)

1. Item 4, post-loop facts per stage (IN-C, OUT-C, blocks), then assemble `HonestCursorJG2` at the sample from
   `blk_route_cursor` / `inc_route_forall` / `outc_route_J`, `blk_sel_J` / `inc_sel_J` / `outc_sel_J`, the
   LoopArithmetic pieces; IN-C head facts (`ch.length = 15` from `incHeadDraws`, `chalVec_canon`); `PairsCanon` of the
   sampler's source. Then `TowerClaimsJ`, the remaining public pins.
2. Item 5: merges DONE (`f91e81c43` `claude/seal-priv` at `871ed14c7`, `8c70c8819` `claude/seal-tow` at `d101b8ebb`,
   no conflict; merged tree sj8-g53 PASSED: 1,479 modules, 1,396 in the axioms scope, AXIOMS OK, 662 NV witnesses;
   SHA-256 `d1cdc8e75dbde9c6…`). Next: the bridge `jBlkTabBad = false → blkU1AlphaBad = false` (via
   `BlkTabBadJ.foldWd_mem_badJ`, `BlkWireJ.blkAlphaBad_false`; `LeafRuleRunC.tabBadAt` at `shdU1_layer` /
   `shdU1_blkPub` under `ShieldU1Run`), the kind-4 reuse check at S, the final theorem at S (privacy lane's
   QLDrive / QLEmit interface), the premise list.

- Session 18: `d521f9d8c` + root `f9295eb59` (sj8-g50); `3439997db` + root `fe571ec50` (sj8-g51); `67d1e5016` + root `00195af66` (sj8-g52); merges `f91e81c43`, `8c70c8819` (sj8-g53).

## Session 19

Main line merged at start (already up to date). `claude/seal-priv` has new gated commits (spriv-g44, QL parts 36-37);
not merged this session (not needed by the pieces below).

### FINDING 9 (posted on the log; coordinator ruling: option (a), (c) declined)

`HonestCursorJG2`'s group-count conjuncts (`gA.length = incAGroups`, `gH.length = incHGroups`: `CursorJGR.lean:106,110`;
`outcAGroups` / `outcHGroups`: `:197,201`) are random events. `openingGroupsAt` (`ExecOpeningBlock.lean:177-182`) files
claims by `partKeyAt` (point tail, column window); `checkOpeningExec` refuses unless the count is the schedule's
(`:199-201`). IN-C slots 0 and 1 both claim A plane TOK (`StageVerifyExecLay.lean:181-183`) at points
`0^(tiLog-lw) ++ ρ0` and `ρ1`; equal keys (positive probability; and `hCur` quantifies over every oracle `G`,
`SealedFreshGR.lean:289-291`) merge two groups and the honest run is refused. The J cover takes the count as a
hypothesis (`InstalledCover28InC.lean:359-368`; IN-C kind 1 is opening zero draws only, `:131-157`). The audit
(`auditClaims`) is deterministic: the reserved pair weights are `cm`, `cm·u` (`ExecBlockVerify.lean:233`), determinant
`N(cm) ≠ 0` for `cm ≠ 0`.

Ruling conditions and status:
1. Per-site bound. A collision site is `GroupCollJ.collExtractor` (one bad value, `boundK = 1 = kPer 1`). Its cost is
   a kind-1 site's: `fibC / |Dig| ≤ 2^130 / 2^256 = 2^-126` as proved (`ProtocolClassifyComplete.fibC_le`); the true
   value is about `1/p^2 ≈ 2^-127.99999998`. **`≤ 2^-128` literally cannot hold** (`|Fp2| = p^2 < 2^128`); reported to
   the coordinator. Independence: the later group's key coordinate is a sumcheck round challenge of a later slot,
   squeezed after the earlier slot's `ρ` is fixed in the transcript (the site context is a function of the
   transcript before the squeeze point: the same freshness condition `JDeployedSqueezeFresh` as every site).
2. Total. Proposal: the 139 sites take idle kind-1 indices (IN-C `32772..32780` of `39321`, OUT-C `24002..24131` of
   `26214`), whose old extractors never fire (`incOpenZeroTr` / `outOpenZeroTr` return `none` there:
   `InstalledCover28InC.lean:157`, `InstalledCover28OutC.lean:112`), as `BlkAlphaSiteJ` did for FINDING 7. Site counts
   and per-kind bounds unchanged, so the total stays `≤ εcTarget = 2^-40` with no new term. (New indices instead would
   add `139 · 2^-126 < 2^-118`, also `≤ 2^-40`.)
3. Fixtures: `GroupCollJ.nonVacuity` (distinct keys: count 2 = schedule; equal keys: count 1, collision disjunct,
   the site's bad set holds the value; `checkOpening_refuses_of_count`: a wrong count refuses).
4. Inhabitation: OPEN (needs the honest claim lists, see the plan).
5. `auditClaims` left as is.

### Pieces (session 19)

`60405b734` (+ root `596f70751`): `GroupCollJ`, `BlkTabBridgeJ`; sj8-g54 PASSED (1,481 source modules, 1,398 in the axioms scope, AXIOMS OK, 664 NV witnesses; SHA-256 `9e2d9341de68e266…`); root build sj8-b54 OK.

- `GroupCollJ` (generic): `keyOf`, `bumpKey_mem`, `bumpKey_nodup`, `openingGroupsAt_spec` (group keys duplicate-free,
  exactly the claims' keys), **`groupCount_or_coll`** (designated keys covering every claim: count = `m`, or two
  designated keys equal), `groupCount_of_inj`, `checkOpening_refuses_of_count`, **`collExtractor`**,
  `extractorFires_coll`, `collExtractor_bound`.
- `BlkTabBridgeJ` (item 5): `jBlkTabBad_eq` (under `ShieldU1Run`, `jBlkTabBad = tabBadAt` at `shdU1_layer k`,
  `shdU1_blkPub`), **`blkU1AlphaBad_false_of_tab`** (`jBlkTabBad = false`, `α` canonical → `blkU1AlphaBad = false`).
  No new probability term: S's refused set is inside `blkAlphaBadJ` (`BlkTabBadJ.foldWd_mem_badJ`), charged at block
  `k`'s kind-5 site.

Kind-4 reuse at S (item 5): no separate refusal sum exists at S yet. S's prover differs from the J spine only by the
block refusal (`LeafRuleRunC.lean:98`, `ownedBlockProveRC_noBad` `:140`: with no bad value it is the uncorrected
prover) and the v2 leaf, so S's completeness reuses the 28-cursor family, IN-C kind 4 included
(`InstalledCover28InC.lean:204`, the `incNzList` extractor), once each; the block refusal is the kind-5 site. No double
count.

### Plan (after session 19)

1. FINDING 9, integration (ruling (a)):
   a. Designated keys per stage from the loop's records: IN-C A (3: slot 0 TOK at `0^(tiLog-lw) ++ ρ0`, slot 1 TOK at
      `ρ1`, slot 2 MULT at `ρ2`), IN-C H (4), OUT-C A (16), OUT-C H (5; the LogUp sum claim's key is fixed). For each
      pair, the coordinate whose equality the key equality forces (the later group's last `ρ` coordinate in its key
      tail, through `rho` / `flip`), and the transcript where it is squeezed (the slot's last sumcheck round).
   b. `HonestCursorJG3` (copy of `JG2`): each group-count conjunct becomes `count = schedule ∨ ∃ i ≠ j, rep i = rep j`
      (the reps read off `cur1.recs`), no conclusion carried. `cursorG3_of_G2`.
   c. `siteExtractorC`: `siteExtractorA` with the idle kind-1 indices replaced by `collExtractor`s; `firesC_of_firesA`,
      bound lemma (as `BlkAlphaSiteJ`). Copies of the covers that read the count (`InCoverG1R`, `InCoverGR`,
      `OutCoverG1R`, `OutCoverGR`, `SealedCoverGR`, `SealedFreshGR`): the collision branch fires a `collExtractor`.
   d. Inhabitation: the honest claim lists' keys are the reps (`groupCount_or_coll` needs `hcov`, `hheld`).
2. Item 4, deterministic post-loop facts: `fs` length, `ClaimTrue` (invariant through the loop from
   `own_terms_eq` + `HonestShield.slotClaims_claimTrue`-style induction over `jSlotClaims`, and `claimTrue_iff_claimSem`
   for `readTable`), claim counts, `auditClaims` (deterministic), block `openingInput`; then the assembly at the sample,
   `TowerClaimsJ`, the public pins, the IN-C head facts.
3. Item 5: the final theorem at S (`jDeployedShieldProtocolS` at `lrV2`, `iBTL lrV2 = jBlockTowerG (laterChainR lrV2)`)
   by transport from the J covers through `ownedBlockProveRC_noBad` and `blkU1AlphaBad_false_of_tab`; premise list.

- Session 19: `60405b734` + root `596f70751` (sj8-g54, sj8-b54).

## Session 20

Main line merged at start (already up to date). Coordinator answers to FINDING 9: per-site bound `fibC/|Dig| ≤ 2^-126`
ACCEPTED; idle kind-1 indices ACCEPTED under conditions (counted with their charge and idle today, one index per pair,
injective, total unchanged).

### FINDING 9 integration, part 1: keys, sites, firing (gated)

`2496a9a9c` (+ root `b305c88d6`): `CollLoopJ`, `CollSiteJ`, `CollFireJ`; sj8-g55 PASSED (1,484 source modules, 1,401 in
the axioms scope, AXIOMS OK, 667 NV witnesses; zk_sj8-g55.out SHA-256 `6dc3851be44a7803…`).

Designated keys (`CollSiteJ.RepK`, `repKey`), read from `StageVerifyExecInC` / `StageVerifyExecOutC` at J's logs (IN-C
`tiLog = 12`, `vocLog = 17`, endpoint words `2^8`; OUT-C every log `12`, `lift = 0`, `toLog = 1`; `A` plane offsets are
multiples of `2^12`, so a log-1 slice's window is `(offset mod 2^12, 2)`):

| list | keys |
|---|---|
| IN-C `A` (`repsInA`, 3) | slot 0 `TOK` `0^4 ++ ρ0[0..8)`; slot 1 `TOK` `ρ1[0..12)`; slot 2 `MULT` `ρ2[5..17)` |
| IN-C `H` (`repsInH`, 4) | slot 1 `h_q` `ρ1[0..12)`; slot 2 `h_tab` `ρ2[5..17)`; slot 3 `u` `ρ3[0..12)`; LogUp sum claim `([], 0, 2^12)` |
| OUT-C `A` (`repsOutA`, 16) | slots 0, 1 `X`; slot 2 windows `(2kk, 2)` at `[ρ2[0]]`, `kk < 9` (`D`, `DSQ`, limb 0 share window 0); slot 3 `Y`; slot 4 `LIMB`; slot 5 (twelve planes, one key); slot 5 `D` at `[0]`, window `(0, 2)`; slot 6 `MULT` |
| OUT-C `H` (`repsOutH`, 5) | slots 4, 5 (six planes, one key), 6, 7; the sum claim |

Pairs `a < b` in lexicographic order (`pairList`); pair events (`pairSpec`): two `long` keys of slots `j < j'`:
`ρ_{j'}[last] = ρ_j[last]` (IN-C: `ρ1[11] = ρ0[7]`, `ρ2[16] = ρ0[7]`, `ρ2[16] = ρ1[11]`, `ρ3[11] = ρ1[11]`,
`ρ3[11] = ρ2[16]`; OUT-C: `ρ_{j'}[11] = ρ_j[11]`); slot 2 window 0 against slot 5's fixed `D`: `ρ2[0] = 0`; every other
pair (different windows, or a point against the empty sum-claim point) cannot collide (`none`, its site never fires).

Mapping (ruling conditions 1-2): IN-C pair `q` (`3 + 6 = 9`) -> kind-1 index `32772 + q`; OUT-C pair `q`
(`120 + 10 = 130`) -> `24002 + q` (`CollFireJ.collSlot`, an offset: injective, no index reused). Evidence: counted with
`kPer 1 = 1` (`cursorSiteCounts .inC 1 = 39321`, `.outC 1 = 26214`, `InstalledCover28.lean:311,325`;
`HonestClassifyCount.lean:378`); idle today (`incOpenZeroTr` none past `32771`, `InstalledCover28InC.lean:131-157`;
`outOpenZeroTr` none past `24001`, `InstalledCover28OutC.lean:94-112`); machine-checked `inOld_not_fires`,
`outOld_not_fires`, `firesC_of_firesA`, `siteExtractorC_bound_le` (same per-kind bounds: total `≤ εcTarget = 2^-40`, no
new term). Per site `fibC/|Dig| ≤ 2^-126` (kind 1).

- `CollLoopJ`: `slotProve_rho`, `jStSlotProve_sp`, **`advance_rho`** (a step's record has `ρ_k` = the squeeze at
  `scChalTrAt` over the step's own round words), `proveSlotCursor_split`, `proveSlotCursor_recs`, **`loop_slot_at`**,
  `rhoAt`.
- `CollSiteJ`: `RepK`, `repKey`, `CollSpec` (`jb`, `kb`, source), `pairSpec`, `pairOkB`, **`coll_of_eq`**, `pairList`,
  `specList`, `specList_coll`, the four lists, `specIn` (9) / `specOut` (130), bounds by closed evaluation.
- `CollFireJ`: `inCollAt` / `outCollAt` (squeeze point = slot `jb`'s round-`kb` transcript, context = the source value
  of the cursor's records, earlier slots only), `collSlot`, **`siteExtractorC`**, `siteExtractorC_bound_le`,
  **`firesC_of_firesA`**, **`inColl_fires`** / `outColl_fires`, `KeyColl`, **`inColl_cover`** / `outColl_cover`.

### FINDING 9 integration, part 2: `HonestCursorJG3` and the covers on `siteExtractorC` (gated)

`c2765a57c` (+ root `6713bcf32`); sj8-g56 PASSED (1,495 source modules, 1,412 in the axioms scope, AXIOMS OK (1,410 modules, 49,887 declarations), 678 NV witnesses; zk_sj8-g56.out SHA-256 `9f9e6d615d14e7fd…`).

Copies (text transform `…R` -> `…C`, `HonestSampleDetOkG2` -> `G3`, `HonestCursorJG2` -> `JG3`; proofs unchanged except
below): `HonestDetOkGC`, `CursorJGC`, `InCoverG1C`, `InCoverGC`, `OutCoverG1C`, `OutCoverGC`, `BlkCoverG1C`,
`BlkCoverGC`, `BlkCoverGKC`, `SealedCoverGC`, `SealedFreshGC`.

- **`HonestSampleDetOkG3`** / **`HonestCursorJG3`**: each group-count conjunct is now
  `gs.length = groups ∨ CollFireJ.KeyColl reps cur1.recs` (IN-C `A`/`H`: `repsInA`/`repsInH`; OUT-C: `repsOutA`/`repsOutH`).
  The disjunct is a statement about the loop's records, no conclusion carried. `detOkG3_of_G2`, `cursorG3_of_G2`:
  the old predicates give the new ones; `detOkG3_of`: data + `JG3` give `G3`.
- `InCoverGC.in_ownedOk_coverG` / `OutCoverGC.out_ownedOk_coverG`: case on each count; a collision fires
  `CollFireJ.inColl_cover` / `outColl_cover`; otherwise the old proof (`inFiresC` / `outFiresC` lift old firings by
  `firesC_of_firesA ∘ firesA_of_fires`). Conclusions on `siteExtractorC`.
- `SealedCoverGC.sealedCover28SpecG` on `siteExtractorC` (block firings lifted by `firesC_of_firesA`);
  `SealedFreshGC`: `siteCtxOfC`, `JDeployedSqueezeFreshSC`, **`jDeployed_complete_G3`** (premise `hCur : ∀ ..,
  HonestCursorJG3 ..`; freshness now over `siteExtractorC`: the privacy lane's OC model must cover the 139 collision
  sites, whose squeeze point is a sumcheck round of a later slot and whose context is read from earlier records).

### Status of `hCur` (`HonestCursorJG3`) at the honest sample

PROVED (sessions 13-18): LoopArithmetic + `mTrue`, the three route clauses, the three selected-slot conjunct groups.
OPEN: the post-loop facts of each stage (`fs` length, `ClaimTrue`, counts, `auditClaims`, `openingGroupsAt` success with
count-or-collision, block `openingInput`). For the count-or-collision conjunct the route is fixed:
`GroupCollJ.groupCount_or_coll` with `reps i := repKey cur1.recs (reps.getD i .empty)`; it needs `hcov` / `hheld`
(every claim's `keyOf 12` is a designated key, each designated key is held), i.e. the per-slot claim pushes of
`jSlotClaims` at the installed `define` outputs (IN-C 4 slots, OUT-C 8 slots including the builder loops of slots 2
and 5).

## Plan (after session 20)

1. Item 1d (inhabitation of the count-or-collision conjunct): per stage, an invariant through the slot loop on
   `acc.claims.a` / `.h` (each claim's key is the designated key of its slot's table, by slot), from the installed
   `define` shapes (as `IncSelCJ.inc_selShape` / `OutcSelJ.outc_selShape` do for the selected table) and
   `jSlotClaims`'s pushes (`buildClaim`'s first part: point `claimPoint p ρ`, log `p.log`, offset); then
   `groupCount_or_coll`, `openingGroupsAt` success (all parts of one claim share the key: `buildClaim`'s pair parts
   use `point.drop (log - logm)`), and `Σ counts = length` (a lemma beside `openingGroupsAt_spec`).
2. Item 4: `fs` length, `ClaimTrue`, counts, audit, block `openingInput`; assembly of `HonestCursorJG3` at the sample;
   `TowerClaimsJ`; public pins (`JDeployedConstsJ`); IN-C head facts.
3. Item 5: the final theorem at S (`jDeployedShieldProtocolS` at `lrV2`, `iBTL lrV2 = jBlockTowerG (laterChainR lrV2)`)
   from `SealedFreshGC.jDeployed_complete_G3` by transport (`ownedBlockProveRC_noBad`, `blkU1AlphaBad_false_of_tab`);
   premise list; `nonVacuitySpec`.

- Session 20: `2496a9a9c` + root `b305c88d6` (sj8-g55); `c2765a57c` + root `6713bcf32` (sj8-g56).

## Session 21

Main line merged at start (already up to date). Disk 40 GiB free at start, then 39.0-39.5 GiB: the guard refused the
IN-C check after its 30-minute wait (sj8-c21b, exit 70, "39.4 GiB free < floor 40 GiB"). The coordinator then paused the
lane (disk pause until Victor approves freeing space). Nothing deleted. No gate and no commit of Lean files this session.

### Draft status (in order; the scratch directory is the lane's `s21/` subdirectory)

| order | file | state | depends on |
|---|---|---|---|
| 1 | `ClaimKeyJ.lean` (603 lines) | CHECKED: single-file check sj8-c21a passed; module build sj8-b57a OK. A copy sits UNTRACKED at `formal/ZK60Formal/Lib/SegmentRun/JHonest/ClaimKeyJ.lean` (identical to scratch; copied so dependants could import it). Not gated, not committed. | `CollFireJ` |
| 2 | `InKeysJ.lean` (213 lines) | UNCHECKED (check refused on disk) | `ClaimKeyJ`, `IncSelCJ` |
| 3 | `OutKeysJ.lean` (283 lines) | UNCHECKED | `InKeysJ` (for imports only), `HonestShieldStageOutSlots` lemmas via the chain |

Risk points in the unchecked drafts: the per-slot closings `exact ⟨rfl, rfl, rfl⟩` rely on kernel/elaborator
evaluation of `tabsOkB` / `MatchB (pushedSyms ..)` on the explicit `define` outputs after rewriting the stage logs
(free variables remain only in `.eq` / `.pub` tables, offsets of log-`≥ 12` planes and mask rows, which are never
evaluated). If an `rfl` is slow or stuck, rewrite the remaining parameter (e.g. `aOff`, `hLog`) before it, or close
with `simp only [pushedSyms, tabsOkB, recB, symKey, privOkB]` then `decide`. The `match s, hdf, hlen` in
`inc_slotKeys` / `outc_slotKeys` relies on `incDefine` / `outcDefine` reducing at literal slots.

### Item 1 (FINDING 9 inhabitation, drafted; ClaimKeyJ checked): the count-or-collision conjunct, IN-C and OUT-C

Route: symbolic keys. A private table's opening key at row width `2^12` depends only on its coordinate list, log and
(below a row) its column; every `define` output's `A` / `H` tables are fixed symbolic data (the stage's
`define = .ok df` extractors), so each slot's pushed keys are checked against the designated keys by closed
evaluation, and an invariant carries the claim keys through J's loop.

- `ClaimKeyJ` (generic): `coordVal`, `claimPoint_eq`, `symKey`, `evalKey`, `privOkB`, `Uniform`, `partKeyAt_eq`,
  **`buildClaim_key`** (a built claim's key is `evalKey ρ (symKey N p)` and every part carries it), `recB`,
  `pushedSyms`, `tabsOkB`, `SlotAdds`, **`jSlotClaims_keys`** (J's claims loop appends exactly the pushed keys, all
  uniform; the selected lane's IO table is recorded), `jStSlotProve_claims`, **`advance_claims`** (a loop step
  appends one record `r` and runs the claims loop at `r.ρ` on the accepted definition), `repSym`, `repSlotB`,
  `repKey_eval`, `repKey_snoc_old/new`, **`KeyInv`**, `MatchB`, `OwnB`, **`keyInv_step`**, `SlotKeysOk`,
  **`loop_keyInv`**, `bumpKey_sum`, `groups_fold_ok`, **`opening_groups`** (uniform, covered, held claims:
  `openingGroupsAt` success, `count = |reps| ∨ KeyColl`, count sum), `final_cover`, **`logupSum_key`** (the LogUp sum
  claim is uniform with key `([], 0, 2^N)` when every `H` plane is at least a row).
- `InKeysJ`: `ownInA = [0, 1, 2]`, `ownInH = [1, 2, 3, 4]`; `inc0_keys` .. `inc3_keys` (from `incDefIO_ok`,
  `incDefQZC_eq_of_ok`, `incDefTZC_eq_of_ok`, `incDefZS_ok`); **`inc_slotKeys`**; **`inc_groups`**,
  **`inc_groups_J`** (at `inInstanceV P`, no premise).
- `OutKeysJ`: `ownOutA` (16), `ownOutH = [4, 5, 6, 7, 8]`; layout facts `aLog_eq`, `hLog_eq`, `aOff_eq` (plane
  offsets `0`, `2^12`, `2^13`), `lift_eq`; `outc0_keys` .. `outc7_keys` (slots 2 and 5 through
  `outcDefTZC_eq_of_ok` / `outcDefDZC_eq_of_ok`, the builder loops' explicit lists); **`outc_slotKeys`**;
  **`outc_groups`**, **`outc_groups_J`** (at `outInstanceV P`, no premise).

`inc_groups_J` / `outc_groups_J` give the `openingGroupsAt` / count-or-collision / count-sum parts of the
`gA` / `gH` conjuncts of `HonestCursorJG3.hInDet` / `hOutDet` at `cur0 = slotStart head pairs census` (records `[]`,
claims empty, by `rfl`). Premises: none (classified: public facts only, the stage logs, discharged inside). No new
probability term.

## Plan (after session 21)

1. On relaunch: check `InKeysJ`, `OutKeysJ` (scratch `s21/`), fix, then gate `ClaimKeyJ` + `InKeysJ` + `OutKeysJ`
   (sj8-g57), commit, root imports in a separate commit, log line, post `inc_groups_J` / `outc_groups_J` on the log.
2. Item 4, rest of the post-loop facts per stage: `auditClaims` (route: `HonestShield.auditClaims_ok_of_surviving`;
   per claim the reserved pair rows `aMaskBase + 2·(prefix s + k)` / `hMaskBase + ..`, data parts below the mask
   base, `maskCoef ≠ 0` from `slotProve`'s degenerate-extension refusal; symbolic per-slot rows as in item 1),
   `fs` length, `ClaimTrue` (J twin of `IncAccInv` through `advance_claims`), counts, `claims.out = []`, the IN-C
   `inp` claim shape, block `openingInput`; assemble `HonestCursorJG3` at the sample with the session 13-18 pieces;
   `TowerClaimsJ`; public pins (`JDeployedConstsJ`); IN-C head facts.
3. Item 5 unchanged (final theorem at S, premise list, `nonVacuitySpec`).

- Session 21: no Lean commit (disk pause).

## Session 22

Main line merged at start (already up to date). Disk 40.0-40.6 GiB free; no wait.

### Item 1 (FINDING 9 inhabitation) DONE: claim keys, gated

`8ea686574` (+ root `4df751f0b`): `ClaimKeyJ`, `InKeysJ`, `OutKeysJ`; sj8-g57 PASSED (1,498 source modules, AXIOMS OK
1,413 modules / 50,015 declarations, 681 NV witnesses; zk_sj8-g57.out SHA-256 `f8c2646c6c525a45…`).

Fixes to the session-21 drafts: `InKeysJ` opened `ProtocolClassify.shdP_incPub`; `OutKeysJ` imports `ClaimKeyJ` and
`IncSelCJ` directly, annotates the binder types of `hrA` / `hrH`, and closes OUT-C slot 2 through `normT`
(`pushedSyms_norm`, `tabsOkB_norm`). Cause, kept for later slots: the elaborator does not reduce a `Nat` `/` or `%`
whose expression contains a free variable anywhere (here the slot-2 limb tables' mask rows sat in the same structure
as their column offsets), so a closed evaluation by `rfl` / `decide` must first remove every free variable from the
evaluated terms (normalize the tables, rewrite the layout numbers to literals).

Posted on the log: `InKeysJ.inc_groups_J`, `OutKeysJ.outc_groups_J` (gated; no premise beyond the loop's success and
the empty start).

### Item 4, opening audit (gated)

`cae54cdbe` (+ root `db8857a19`); sj8-g58 PASSED (1,501 source modules, AXIOMS OK 1,416 modules / 50,108
declarations, 684 NV witnesses; zk_sj8-g58.out SHA-256 `3567721f390780c5…`).


- `AuditJ` (generic): `pushedPrivs`, `Built`, **`jSlotClaims_built`** (J's claims loop appends exactly the built claims
  of the pushed tables), `jStSlotProve_es`, **`advance_audit`** (the step's record has canonical extension challenges
  off `0`, `1`, of the schedule's length: `HonestShield.slotProve_ok_struct`), `privAudB`, `slotAudB`, `normC`
  (`pushedPrivs_normC`, `slotAudB_normC`), `touched`, `AudInv`, `built_audit` (from
  `HonestShield.buildClaim_survivingAuditClaim`), **`audInv_step`**, `SlotAudOk`, **`loop_audInv`**, **`audit_final`**,
  **`audit_final_sum`** (LogUp sum claim appended; `HonestShield.auditClaims_ok_of_surviving`).
- `InAuditJ`: layout at J's IN-C logs (`aMaskBase = 33`, `hMaskBase = 68`, prefixes `[1, 1, 1, 0]` / `[0, 1, 1, 1]`,
  `aProx = 39`, `hProx = 74`, zero-sum pair rows `66, 67`), `inc0_aud` .. `inc3_aud`, `inc_slotAud`, **`inc_audit`**,
  **`inc_audit_J`** (at `inInstanceV P`, no premise).
- `OutAuditJ`: OUT-C (`aMaskBase = 16`, `hMaskBase = 18`, prefixes `[1, 1, 11, 1, 1, 13, 1, 0]` /
  `[0, 0, 0, 0, 1, 6, 1, 1]`, `aProx = 74`, `hProx = 36`, pair rows `16, 17`), `outc0_aud` .. `outc7_aud`,
  `outc_slotAud`, **`outc_audit`**, **`outc_audit_J`**.

No new probability term; no premise (public stage logs discharged inside).

### Item 4, IO claim lists (gated)

`4c4281e0e` (+ root `90760d5e2`); sj8-g59 PASSED (1,502 source modules, AXIOMS OK 1,417 modules / 50,134
declarations, 685 NV witnesses; zk_sj8-g59.out SHA-256 `bcf9a3fc75b6b53b…`).

`IoClaimsJ`: `jSlotClaims_keep` (a claims loop that pushes no table to `cm` keeps that list), `NoPushOk`,
**`loop_keep`**, `inc_noOut`, **`inc_out_nil_J`** (IN-C: slot 1's output table is recorded, so `claims.out = []`),
`outc_noIO`, **`outc_io_nil_J`** (OUT-C: `claims.inp = []`, `claims.out = []`). No premise beyond an empty start.

Both audit theorems also give the claim counts (`3` / `3` at IN-C, `29` / `9` at OUT-C), which discharge the
`≤ 16384` / `≤ 12000` count conjuncts.

### Status of the post-loop conjuncts of `hInDet` / `hOutDet` (after session 22)

| conjunct | status |
|---|---|
| `openingGroupsAt` success, count-or-collision, count sum | PROVED (`inc_groups_J`, `outc_groups_J`) |
| `auditClaims` (`A`; `H` with the LogUp sum claim) | PROVED (`inc_audit_J`, `outc_audit_J`), gate sj8-g58 |
| claim counts `≤ 16384` / `≤ 12000` | PROVED (counts in `inc_audit_J`, `outc_audit_J`) |
| `fs.length = nFunctionals` | OPEN (route: `slotProve_ok_struct`'s functional increment, `slotFuncInc`, through the loop) |
| `ClaimTrue` of every claim (`A`, `H` + sum claim, IN-C `inp`) | OPEN (route: J twin of `IncAccInv` through `advance_audit`'s `Built` lists and `claimTrue_iff_claimSem`) |
| `claims.out = []`, OUT-C `claims.inp = []` | PROVED (`inc_out_nil_J`, `outc_io_nil_J`), gate sj8-g59 |
| IN-C `inp` claim shape (one claim, three parts, rows, nonzero coefficients) | OPEN (slot 0's pushed `.inp` table; `buildClaim` parts) |
| block `openingInput` | OPEN |

## Plan (after session 22)

1. Item 4, rest, per stage: `fs` length; the IN-C `inp` claim shape; `ClaimTrue`
   (the largest piece); block `openingInput`; then assemble `HonestCursorJG3` at the honest sample with the session
   13-18 pieces and this session's; `TowerClaimsJ`; public pins (`JDeployedConstsJ`); IN-C head facts.
2. Item 5 unchanged (final theorem at S, premise list, `nonVacuitySpec`, "J8 COMPLETENESS DONE").
3. Then the replay listings J7 handed off.

Lesson for closed evaluations at a stage's define outputs: rewrite every layout number to a literal and remove the
non-evaluated tables (`AuditJ.normC`, `OutKeysJ.normT`) before `decide` / `rfl`; a free variable anywhere in the
evaluated term blocks `Nat` division and remainder.

- Session 22: `8ea686574` + root `4df751f0b` (sj8-g57); `cae54cdbe` + root `db8857a19` (sj8-g58); `4c4281e0e` + root
  `90760d5e2` (sj8-g59).

## Session 23

Main line merged at start (already up to date). Disk 40 GiB free throughout; no wait.

### Item 4: functional count and the IN-C `inp` claim (gated)

`9802ac6f9` (+ root `8cd873b9f`); sj8-g60 PASSED (1,504 source modules, AXIOMS OK 1,419 modules / 50,160 declarations,
687 NV witnesses; zk_sj8-g60.out SHA-256 `362e0bb972503ee0…`).

- `FsLenJ`: `jStSlotProve_fs`, **`advance_fs`**, **`loop_fs`** (the count grows by `HonestShield.famFuncInc` of the slot
  kinds), `inc_famFuncInc` / `outc_famFuncInc` (by `rfl`: `8`, `14`), **`inc_fs_J`**, **`outc_fs_J`**, **`blk_fs_J`**
  (`34`, through `BlkWireJ.blkP_eq`; premise `ShieldU1Run`). Discharges `fs.length = nFunctionals` at all three
  stages from an empty start.
- `InpClaimJ`: `loop_first`, **`loop_keep_ge`** (`IoClaimsJ.loop_keep` from a starting slot), `ceil_div_one`,
  **`inpClaim_shape`** (an `inp` table with one unit slice at offset `0` and mask row `d`: parts at rows `(0, d)`,
  `(d, d + 1)`, `(d + 1, d + 2)`, nonzero coefficients), `inc_noInp`, **`inc_inp`**, **`inc_inp_J`** (the IN-C `inp`
  conjunct; J's `epLogN = 8`, `inEpWords = 256`, `epDataRows = 1`, all public, discharged inside).

### Item 4: `ClaimTrue` (gated)

`2034cf3d7` (+ root `aef914d61`); sj8-g61 PASSED (1,506 source modules, AXIOMS OK 1,421 modules / 50,193
declarations, 689 NV witnesses; zk_sj8-g61.out SHA-256 `32dd19d9172609c4…`).

- `ClaimTrueJ` (generic): `AllQ`, `allQ_empty`, `allQ_push`; `RecAt` (the `j`-th private table is the recorded lane
  table), `selectedPrivate_recAt`; `TermsOk` (words agree with `stgPrivVals` off the recorded tables), **`set_termsOk`**,
  **`patch_termsOk`**, `own_terms_cases`; **`jSlotClaims_true`** (J twin of `HonestShield.slotClaims_claimTrue`: the
  claims loop keeps `AllQ Q` when every pushed word is its reader's value); `jStSlotProve_terms`, **`advance_terms`**
  (a step runs the claims loop on the words of the slot data used: the stage's at pair `0`, or the owned slot's write
  over the stage's); `csD` (the installed `ConcreteSlots.slotData`, any mask table), `csD_termsOk`, **`loop_true`**.
- `ClaimTrueStagesJ`: `inQ`, `inQ_of` (by `claimTrue_iff_claimSem`; the reader `jInAssign` IS `Link.claimSem` on the
  sample's rows, by `rfl`), **`inc_claimTrue`**, **`inc_claimTrue_conj`**; `outQ`, `outQ_of` (OUT-C's reader reads `H`
  at the history's `[γ, α]`), **`outc_claimTrue`**, **`outc_claimTrue_conj`**.

Premises of the `ClaimTrue` conjuncts, classified: the empty start (discharged by `slotStart`); `hSum` (the LogUp sum
claim is `ClaimTrue` on the sample's `H` rows): **sampler fact**, to be discharged at the sample by
`HonestShield.shdP_inc_logupSumClaim_true` (needs the tokens `< 131072`, from admissibility) and
`shdP_outc_logupSumClaim_true`; `hHt` (OUT-C only: the sample's `H` table reads only the first two head draws):
**sampler fact**, `rfl` at `NativeWiring.outOfWitness`. Nothing in "other". No new probability term.

### Item 4: block `openingInput`, part 1 (balance and reduction; gated)

`a0c5fe986` (+ root `17f255846`); sj8-g62 PASSED (1,507 source modules, AXIOMS OK 1,422 modules / 50,206
declarations, 690 NV witnesses; zk_sj8-g62.out SHA-256 `5eb2b3a410ec007b…`).

`BlkBalJ`: `splitLast_snoc`, `blk_srcEval` (J's block source map is `mapShieldClaims`, `rfl`), **`blk_sum_eq`** (the
block LogUp sum claim is the closed claim `logupSumW16 c0` at every layer: `blkP_eq` + `W16U1.logupSumW16_cfgU1`),
**`bal_ok`** (`balanceOk`), **`bal_terms`** (every one of its `88` parts is a data part of `H`), `bal_len` (all three
by `decide +kernel`, a few seconds), **`mapShield_of_sites`**, **`blk_openingInput_of_sites`**: the block
`openingInput` conjunct follows from `siteClaims shieldA claims.a = some _` and `siteClaims shieldH claims.h = some _`.
Premise `ShieldU1Run` (public fact). No new probability term.

### Status of the post-loop conjuncts (after session 23)

| conjunct | status |
|---|---|
| `openingGroupsAt` success, count-or-collision, count sum | PROVED (session 22) |
| `auditClaims`, claim counts | PROVED (session 22) |
| `claims.out = []`, OUT-C `claims.inp = []` | PROVED (session 22) |
| `fs.length = nFunctionals` (IN-C, OUT-C, blocks) | PROVED (`FsLenJ`), sj8-g60 |
| IN-C `inp` claim shape | PROVED (`InpClaimJ.inc_inp_J`), sj8-g60 |
| `ClaimTrue` (IN-C `A`, `H` + sum, `inp`; OUT-C `A`, `H` + sum) | PROVED up to the two sampler facts above (`ClaimTrueStagesJ`) |
| block `openingInput` | REDUCED to the two `siteClaims` (`BlkBalJ`); `siteClaims` OPEN (plan below) |

### Plan (after session 23)

1. Block `siteClaims shieldA claims.a` / `shieldH claims.h` (then `BlkBalJ.blk_openingInput_of_sites`):
   (a) `oneSite_built` (generic): `oneSite g (buildClaim P p pt cd cm v) = some ((p.maskRow - g.dataRows) / 2, _, v)`
       for a table with `rowLog = legacyLog = 14`, `privRangeE` (slices nonempty and inside the data words, log `< 64`,
       point of its log, even pair row in the virtual rows), `privAlE` (column + `2^min log 14 ≤ 2^14`), canonical
       point, `cd = oneMinusProd es`, `cm = maskCoef es p.extRound` on non-degenerate canonical `es` (re `≠ 0`;
       `(cm·1)·u = cm·u` by `fp2_mul_one`), canonical value `v` (`oneSite` is private: `open private`);
   (b) the mask-row numbering: `DefW16.numProg` / `numTabs` give the `j`-th `A` (`H`) table of the program the row
       `aBase + 2j` (`hBase + 2j`) by construction (`setRow`), so the loop's claims carry consecutive ordinals
       `0, 1, ..`; an invariant through the loop (pushed `A` / `H` tables of slot `s` = the numbered slot's tables via
       `defineS_ok`, `PrivS.eval` keeps `cm`, `maskRow`), with counts `cmCountS .a (rawProg c0) = 111`, `.h = 44`
       (closed, `decide +kernel`); ordinals `= List.range n` give `Nodup` and the length guard;
   (c) canonical values: the pushed word is `ofK` (`ofK_canon`); a variant of `ClaimTrueJ.jSlotClaims_true` whose
       hypothesis gives `Q cm ⟨ps, ofK ..⟩`.
2. Assemble `HonestCursorJG3` at the honest sample (sessions 13-18 pieces, session 22-23 pieces); discharge the
   sampler facts (`hSum`, `hHt`, tokens `< 131072`); IN-C head facts (`ch.length = 15`, canonical).
3. `TowerClaimsJ` (block: `TowerClaimsTrue` of `src.a`, `src.h` on the block sources and `BlockClaimsWellFormed`;
   joint: `SitesWellFormed`, `TowerClaimsTrue` of the census), the public pins (`JDeployedConstsJ`).
4. Item 5 (final theorem at S, premise list, `nonVacuitySpec`, "J8 COMPLETENESS DONE"); item 6 after it.

- Session 23: `9802ac6f9` + root `8cd873b9f` (sj8-g60); `2034cf3d7` + root `aef914d61` (sj8-g61); `a0c5fe986` + root `17f255846` (sj8-g62).

## Session 24

Main line merged at start (already up to date). Disk 43 GiB free throughout; no wait.

### Item 4: block `openingInput` CLOSED (gated)

`1039e5766` (+ root `1686fd16b`); sj8-g63 PASSED (1,510 source modules, AXIOMS OK 1,425 modules / 50,273 declarations,
693 NV witnesses; zk_sj8-g63.out SHA-256 `7f93226fbd63df35…`).

- `BlkSiteJ` (generic): `mapM_isSome`, `dataPart_some`, **`oneSite_of`** (a claim of the reserved-pair shape),
  **`oneSite_built`** (a built claim of a ranged, aligned `A` / `H` table at row log `14`, canonical point,
  non-degenerate canonical `es`, `extRound < |es|`, canonical value: ordinal `(maskRow - dataRows) / 2`); `SiteAt`
  (the `j`-th claim, at a canonical value, is site `j`), `siteAt_snoc`, `mapM_ord`, **`siteClaims_of`**; `SiteFacts`,
  **`siteAt_built`**, `rows_at`; `jStSlotProve_esRho`, **`advance_site`** (one step, with canonical `ρ` from
  `scChal_canon`), `SlotSiteOk`, **`loop_siteAt`**.
- `ValCanonJ`: **`jSlotClaims_ofK`**, **`loop_ofK`** (`ClaimTrueJ`'s loop with the hypothesis form `v = ofK (reader)`),
  **`loop_valCanon`** (every pushed claim's value canonical).
- `BlkSiteStagesJ`: **`numTabs_pushed`** (a numbered slot's pushed `A` / `H` tables sit at consecutive sites, by
  induction, no evaluation), `preS`, `preS_succ`, **`numProg_slotTabs`**, `preS_congr`, `getD_tabs_congr`; closed
  `rawExt_zero` (extension rounds below the schedule's: slots 8, 9 carry `extRound = 1` at `e = 2`), **`preS_total`**
  (`111` / `44`); `blk_slotShape_e`, `blk_defineS_eq`, `blk_logCols`, **`blk_slotSiteOk`**, **`blk_sites_J`**,
  **`blk_openingInput_J`**. Premises: `ShieldU1Run` (public fact), the empty start. No new probability term.

### Item 2 (assembly): `HonestCursorJG3` HOLDS at the sampler's sample (gated)

`6980d9b41` (+ root `01ea77df1`); sj8-g64 PASSED (1,511 source modules, 1,428 in the axioms scope, AXIOMS OK, 694 NV
witnesses; zk_sj8-g64.out SHA-256 `28f33ca796a5b060…`).

`CursorAsmJ`: `pushedPrivs_nil_count`, `pushedPrivs_nil_sel`, closed `rawIo_zero` (the block's `inp` / `out` tables
only at slots `21` / `22`), `blk_noPush`, **`blk_io_nil_J`** (the block `claims.inp = [] ∧ claims.out = []`
conjunct, previously unlisted); **`cursorJG3_fromAdmissible`** (every conjunct of `hInDet`, `hBlkDet`, `hOutDet` from
the session 13-23 pieces); **`sampler_facts`**: `hSumIn` (by `shdP_inc_logupSumClaim_true`, tokens `< 131072` from
`adm_tok_lt` + `hV`), `hSumOut` (`shdP_outc_logupSumClaim_true`), `hHt` (`rfl` at `outOfWitness`) DISCHARGED;
**`cursorJG3_fromAdmissible'`**; **`cursorJG3_dSample`** (the exact form of `SealedFreshGC.jDeployed_complete_G3`'s
`hCur`; `hPair` by `dDraws_coins`).

Premises left, classified: `hEmb : (dInst ..).embeddingFold = embFoldL (dInst ..).statement.inp` and
`hV : (dInst ..).statement.inp.V = 131072`: **public facts** (both in `SealedFreshS.JConfigPins`: `hEmbFold`, `hV`; the
transport through `cfg.instAt` is the next small step). Sampler facts: none left. Other: none.

### FINDING 10 (item 5 scope): the completeness chain is at v1's objects, not S's

`SealedFreshGC.jDeployed_complete_G3` (and `SealedFreshS.jDeployed_complete_S`) conclude
`Complete (classifyModelP R) (jDeployedShieldProtocol …) εcTarget` over `JDeployedConfig`, `dInst` / `dSample`
(`jInstallFullSaltedDraws`), i.e. v1's protocol. S's protocol is `DeployedV2.jDeployedShieldProtocolS` over
`JDeployedConfigS` (extends `JDeployedConfigR lrV2`), `honestRootS`, `jInstallFullSaltedDrawsS`, receipt via the
leaf-generic `RC` path. `DeployedV2Complete` has the v2 release-safety / opening twins (`jDeployedS_prove_ok_verifies`)
but no `Complete` theorem. So item 5 needs either (a) a v2 twin of the refusal-cover chain (`SealedCoverGC`,
`SealedFreshGC`, `installedSampleOk_S`, `shieldInstanceOk_S`) at `cfgAlgs` of the v2 instance, or (b) a transport
lemma: the v2 prover's refusal event equals v1's at the same `(G, cs)` except the salted leaf (D109: only the Merkle
leaf changes), so `Complete` transfers. The cursor facts proved here are leaf-independent (`cfgAlgs P`, `NativeSample`)
and should carry over unchanged in either route. Coordinator ruling wanted on (a) vs (b).

### Plan (after session 24)

1. `cursorJG3_dSample` from `JConfigPins` (transport `hEmbFold` / `hV` through `cfg.instAt`), then `TowerClaimsJ`
   (`SealedFactsS.lean:56`) and the remaining public pins.
2. Item 5 per the FINDING 10 ruling: the v2 completeness theorem at `jDeployedShieldProtocolS` at `lrV2`
   (`iBTL lrV2 = jBlockTowerG (laterChainR lrV2)`), premise list, `nonVacuitySpec`, "J8 COMPLETENESS DONE".
3. Item 6: J7's replay listings.

- Session 24: `1039e5766` + root `1686fd16b` (sj8-g63); `6980d9b41` + root `01ea77df1` (sj8-g64).

## Session 25

Resumed by the coordinator's FINDING 10 ruling: option (a). Restate the refusal-cover chain generic in the leaf rule
and in the config, keeping the v1 instance equal by `rfl`. Then instantiate it at `jDeployedShieldProtocolS` /
`JDeployedConfigS` at `lrV2` with the block refusal of `ownedBlockProveRC` / `LeafRuleRunC`. Conditions:
- honest openings verify at every leaf rule (proved, not assumed);
- the refusal sites and their charges stay unchanged, and the error stays `≤ 2^-40`;
- the S statement names S's objects;
- a non-trivial `nonVacuitySpec`;
- `cfg` stays a parameter.

Main line merged at start (already up to date).

### Item 1 of session 25: the pins (gated)

`3950a28d6` (+ root `93dca56e8`); sj8-g65 PASSED (1,512 source modules, AXIOMS OK 1,427 modules / 50,296 declarations,
695 NV witnesses; zk_sj8-g65.out SHA-256 `df9e46149da17c7d…`).

`CursorPinsJ`:
- **`cursorJG3_pins`**: `HonestCursorJG3` at `dSample` from `JConfigPins cfg`, via `shieldInstanceOk_S`'s `hEmbFold` and `hV`.
- **`jDeployed_complete_G4`**: `jDeployed_complete_G3` with `hCur` discharged, for v1's protocol. Premises:
  - public facts: `hRValid`, `JConfigPins`, `BasePadsOk`, `BlockPadsOk`, and the run shape;
  - `TowerClaimsJ` (item 3, open);
  - `JDeployedSqueezeFreshSC` (the privacy lane's).

### Item 5 estimate (posted on the log)

Scope: 16 `JHonest` files (about 6,300 lines) read the v1 receipt (`shieldReceipt`, `shieldTrace`,
`receiptFromAdmissible`, `ownedBlockProve`). The cursor and sample facts are leaf-independent. Route:
1. Restate the covers over `shieldReceiptRC lr` (a `LeafRule` parameter, `cfg` generic). The v1 instance is equal by
   `rfl` through `JPrivacy/LeafRuleV1Eq`.
2. Charge the `LeafRuleRunC` refusal `jBlkTabBad` to the existing block `α` site: `jBlkTabBad = false →
   blkU1AlphaBad = false` (`BlkTabBadJ.foldWd_mem_badJ`, `BlkWireJ.blkAlphaBad_false`). No new site.
3. Prove honest openings at every `lr`; the twins `climbS_eq` and `honestInS_opens` exist for `lrV2`.
4. Instantiate at `jDeployedShieldProtocolS`.

Estimate: about 1,500 to 2,500 new lines over 4 to 6 sessions.

### Plan (after session 25)

1. Item 3: `TowerClaimsJ` (`SealedFactsS.lean:56`) and the remaining public pins (`JDeployedConstsJ`).
2. Item 5, ruling (a), in the order above. First piece: the inventory of the 16 files by what they read of the receipt,
   then the generic `refusal_hits_site` at `shieldReceiptRC lr`.
3. Item 6: J7's replay listings.

- Session 25: `3950a28d6` + root `93dca56e8` (sj8-g65).

## Session 26

Main line merged at start (already up to date). Merged `agy/priv` at `41dc11657` (`abb09de7d`, the reviewed
`DeployedV2Inst`), as the coordinator allowed. Disk 43 GiB free throughout; no wait.

Coordinator notes received this session (they bind item 5):
- the v2 completeness theorem must never take its error budget from `cfg.localReadyAt`: `DeployedV2Inst`'s
  `localReadyAt` is `ready := True` with one event bounded by `1`. Add the twin of `shieldReceipt_irrel_ready`
  (`InstalledCover28FreshSeal.lean:205`) for `shieldReceiptRC` at `lrV2`, which swaps the cover out as v1 does;
- the honest-openings proof must not rely on `cfg.P₀.checkOpening` (that instance accepts everything);
- `JConfigPins` is stated on v1 `JDeployedConfig`; an S version at `128` / `130` (CFG-1) is needed;
- ruling: the final completeness statement is at **SV** (`jDeployedShieldProtocolSV`, `JPrivacy/DeployedV2V.lean`, the
  privacy lane's, verify gated on `s.verdict ≤ 1`), reached from the S work through (iii) (on `verdict ≤ 1`, verify SV =
  verify S) and the honest verdict bound (cf. `HonestShieldU1BlockBase.lean:197`, `clsStmtOfP .verdict ≤ 1`). Take the
  file when the log announces it gated.

### Item 3 (`TowerClaimsJ`), block part, generic piece (gated)

`e256ddf5d` (+ root `71ebf7fd8`); sj8-g66 PASSED (1,524 source modules, AXIOMS OK 1,439 modules / 50,825 declarations,
707 NV witnesses; zk_sj8-g66.out SHA-256 `3e485f8ba374a1bd…`).

`BlkDotJ` (generic in the layout, the source and the shape; reads no commitment, so leaf-independent):
`split_fit`, `oneSite_facts` (closed form of an accepting `oneSite`), `list_termSum_rows`, **`dataPart_termSum`**,
`data_termSum`, `mask_partVal`, `mask_termSum`, **`site_termSum`** (in `K`: a site claim's terms' span sums on the
packed words are the `readLogical` value), **`site_terms_ok`** / `dataTerms_ok` (`TermOk` facts), **`site_dot`** (in
the field words: `initialWeights` of the unit-draw terms succeeds and `dot w D` is the `readLogical` value). Built on the
tower-soundness lane's `DySplit.dataPart_cover` and the tower lane's `TowerDense.dotK_initialWeights`. No premise.

### Item 3, block part, stage piece (gated)

`937df6082` (+ root `53eb58fb6`); sj8-g67 PASSED (1,525 source modules, AXIOMS OK 1,440 modules / 50,857 declarations,
708 NV witnesses; zk_sj8-g67.out SHA-256 `7055375fde28e0fa…`).


`BlkTowerTrueJ`: `siteClaims_facts`, `mapShield_facts`, `openingInput_facts`, `readLogical_canon`; `ValRead`,
**`blk_valRead`** (every `A` / `H` claim of the honest block loop is valued at `ofK` of its legacy read,
`ValCanonJ.loop_ofK`); **`sites_true`**, `sites_wf`, `bal_wf`, `blockSourceA_data`, `blockSourceH_data`, `geoJ_dims`
(closed); **`blk_claimsTrue_J`** (A claims true, H site claims true, `BlockClaimsWellFormed`, from the empty start
only); `balSum`, `bal_termSum`, **`bal_true`**; **`blk_hTrue_J`**: all three block conjuncts of `TowerClaimsJ.blkClaims`
given **`hBal`**: `balSum shdP_U shieldH ((smp.middle k).h bga) logupSumClaim.parts = 0`.

Premise classification of the block part: `hBal` is a **sampler fact** (the LogUp sum is `0` on the honest H table).
Route to discharge it: `BlkBalJ.blk_sum_eq` (the balance is `logupSumW16 c0`, `ShieldU1Run`),
`HonestShieldU1.blkU1_logupSumClaim_true` (`ClaimTrue` on `blkU1TH w rnd bga`), the point-free claim semantics, and
`BlkGhostJ.wordsH` (legacy H words = `yH`) at the sample's `blockOfWitness`. Nothing else.

### Item 3 estimate (posted on the log)

- block part: `hBal` discharge (about 150-250 lines), then the `blkClaims` field of `TowerClaimsJ` (about 100 lines);
- joint part (`jointClaims`): the census's sites are the OUT-C loop's `cur1.census` projected by `WideExec.projectSite`;
  needs `SitesWellFormed` (count `= evalSites`, kinds `= ordinals`, from `CensusInv` and the pair count) and the truth of
  every census claim on `s.prepared.filled s.unusedJoint` (value `= oneMinusProd·coef·MLE(plane, point) +
  maskCoef·(pair.c0 + u·pair.c1)`: the selected terminals' `eval` equals the plane's MLE at the point, the recorded-lane
  twin of `ClaimTrueJ`). About 800-1,200 lines.

### Plan (after session 26)

1. Item 3, block: discharge `hBal` at the deployed sample (route above), then state the `blkClaims` field of
   `TowerClaimsJ` from `blk_hTrue_J` (the loop's `cur0` has `acc := {}`; `bga` is the eta form).
2. Item 3, joint: `SitesWellFormed` and census truth on the filled joint source (estimate above); then
   `TowerClaimsJ` at `dInst` / `dSample` and the remaining public pins (`JDeployedConstsJ`).
3. Item 5 per ruling (a) and this session's coordinator notes: covers over `shieldReceiptRC lr` (v1 by `rfl` through
   `LeafRuleV1Eq`), the `jBlkTabBad` refusal charged to the block α site, honest openings proved at every `lr` (not
   through `cfg.P₀.checkOpening`), the twin of `shieldReceipt_irrel_ready` at `lrV2` (no budget from
   `cfg.localReadyAt`), an S version of `JConfigPins` at `128` / `130`, instantiation at S's objects, then the final
   statement at SV through (iii) and the honest verdict bound. The block tower-claim pieces of item 3 are already
   leaf-independent (`BlkDotJ`, `BlkTowerTrueJ.sites_true` / `bal_true` take the commitments only through
   `ca.source.data = packed.map fromBase`), so `TowerOkR.blockSourceAR lr` needs only the two `*_data` twins.
4. Item 6: J7's replay listings.

- Session 26: merge `abb09de7d`; `e256ddf5d` + root `71ebf7fd8` (sj8-g66); `937df6082` + root `53eb58fb6` (sj8-g67).

## Session 27

Main line merged at start (already up to date). Disk 43 GiB free throughout; no wait.

### Item 3, block part: `hBal` DISCHARGED (gated)

`8365961da` (+ root `6873ba6f6`); sj8-g68 PASSED (1,526 source modules, AXIOMS OK 1,441 modules / 50,876 declarations,
709 NV witnesses; zk_sj8-g68.out SHA-256 `59dc140a3021d2f9…`).

`BlkBalTrueJ`: closed `bal_parts` (`decide +kernel`: every part of `logupSumW16 c0` point-free, at least a row wide,
row-aligned, inside the first `2604` rows, canonical coefficient), `legW_sum0` (point-free weights), `balZ_wf`,
`bal_al`, `bal_sum_gen`, `part_eq`, **`bal_zero_ghost`** (the point-free reading on `blockOfWitness`'s `H` source is
`0`: `blkU1_logupSumClaim_true` at `ghostBlkRnd`, `claimSem_legW`, `wordsH`), **`hBal_fromAdmissible`**,
`blk_hTrue_adm`, `BlkClaimsJ` (the same text as `TowerClaimsJ.blkClaims`), `blkClaims_of_bal`, **`hBal_dSample`**,
**`blkClaims_dSample`**. Premises: the run shape only (public). The block part of `TowerClaimsJ` is closed and
leaf-independent.

### FINDING 11 (posted; coordinator ruling: option (a))

`TowerClaimsJ.jointClaims` (and `TowerFactsJ.jointClaims`) is unsatisfiable: it quantifies over every census meeting
`CensusInv` (geometry and encodings only; a value is any canonical word), while the OUT-C loop's `cur1.census` keeps
the input census, so changing one earlier entry's value keeps every antecedent and breaks `TowerClaimsTrue`. Every
theorem taking `hTC` / `TowerFactsJ` (v1 chain, `jDeployed_complete_S2`, `_G4`) has an unsatisfiable premise. Ruling
(a): in the restated chain at S the joint field takes a hypothesis `CensusTrueJ s census`, and a `StateReady` twin
carries it, preserved by the IN-C, block and OUT-C pushes. Budget 1,500-2,200 lines. Further instructions: add one
docstring line naming FINDING 11 to the v1 statements taking `hTC` / `TowerFactsJ` when restating (this conflicts with
the lane rule "never modify existing Lean files"; ask the coordinator which wins before editing); before posting
"J8 COMPLETENESS DONE", show every remaining premise satisfiable at the honest sample.

### Item 5, joint part, generic piece: every selected push is true (gated)

`8b19a2f09` (+ root `0a5bbffde`); sj8-g69 PASSED (1,527 source modules, AXIOMS OK 1,442 modules / 50,888 declarations,
710 NV witnesses; zk_sj8-g69.out SHA-256 `ed79f23ad06bdc8d…`).

`JointRecTrueJ` (stage-generic, leaf-independent): `getD_mapK`, **`evalPlaneTable_one`** (a one-slice table `(o, κ)`
is `κ·Σ eq·plane_{o+i}`; its guard gives the point length and the fit), `recordOf_one`, `evJ`, `RecTrueJ` (value =
`coef·evJ(wideOffset)` + `cm·(X(re) + U·X(im))`), `fillX`, **`rec_true`**, `checkSelected_record`, **`push_true`**
(an accepted `proveFromPrepared` slot appends exactly `(pairs.next, record)` and the record is `RecTrueJ` of the filled
source, given the cursor's agreement, `pairs.next < sites`, canonical challenges, point and consumed pair).

### Plan (after session 27)

1. Joint part, continued (in item 5's restated chain):
   a. `jointCommit_data` (the joint source data is `filled.map fromBase`, as `BlkTowerTrueJ.blockSourceA_data`);
   b. `site_tower_true`: `RecTrueJ shdP_U (fillX ..) x` and the `CensusInv` facts of `x` give
      `TowerClaimsTrue (jointCfgJ P).geo.src (filled.map fromBase) 0 [((projectSite x).terms, (projectSite x).value)]`
      (`BlkDotJ.initialWeights_some`, `TowerDense.dotK_initialWeights`, `FirstW.termAmt_toK`, `toK_dot`; three terms:
      the data term at `wideOffset` with its point, the two mask terms of log `0`);
   c. `SitesWellFormed` from `census.length = 54` and `CensusInv` (`FirstJointJCov.projectWide_terms_ok` gives the
      bounds, kinds and canonicity; `WideExec.projectWide` is `some (c.map projectSite)` there);
   d. `CensusTrueJ s census := ∀ x ∈ census, RecTrueJ shdP_U (fillX s.prepared s.unusedJoint) x`; the joint field
      restated with it (`JointClaimsJ`), proved from (a)-(c) and `push_true` over the OUT-C loop (the canonicity
      hypotheses from the cursor facts: `hPair` by `dDraws_coins`, challenges canonical, `SelShape` points);
   e. the `StateReady` twin carrying `CensusTrueJ`, preserved by the IN-C, block and OUT-C pushes (`push_true` at each
      stage's selected slot; the census starts empty).
2. Item 5 per ruling (a) and the session-26 notes (covers over `shieldReceiptRC lr`, `jBlkTabBad` charged to the block α
   site, honest openings at every `lr`, the `shieldReceipt_irrel_ready` twin at `lrV2`, `JConfigPins` at S, S's
   objects), carrying the joint part above.
3. The final theorem at SV, premise list classified, every premise shown satisfiable at the honest sample (new audit
   rule), non-trivial `nonVacuitySpec`, then "J8 COMPLETENESS DONE".
4. Item 6: J7's replay listings.

- Session 27: `8365961da` + root `6873ba6f6` (sj8-g68); `8b19a2f09` + root `0a5bbffde` (sj8-g69).

## Session 28

Main line merged at start (already up to date). Disk 43 GiB free throughout; no wait. `DeployedV2V` not yet announced
gated on the log.

### Item 5, joint part: the restated joint field PROVED (gated)

`cd24859cf` (+ root `c90a25183`); sj8-g70 PASSED (1,529 source modules, AXIOMS OK 1,444 modules / 50,922 declarations,
712 NV witnesses; zk_sj8-g70.out SHA-256 `d73dd49446c7f444…`).

`JointSiteTrueJ` (leaf-independent): `jointCommit_data` (the joint commitment holds `filled.map fromBase`),
`dataTerm_sum`, `maskTerm_sum`, **`site_sum`** (the three projected terms of a true record collect its value),
`fillD_toK`, **`site_dotJ`**, `projectWide_some`, `site_facts`, **`census_towerTrue`** (a full, invariant, true census
gives `TowerClaimsTrue` on J's source), **`census_sitesWF`** (a full invariant census gives `SitesWellFormed`; no truth
needed).

`JointLoopTrueJ` (stage-generic): `slot_es_canon`, `push_site_ok`, **`push_true2`** (`push_true` with every canonicity
premise discharged: challenges from the slot's own check, the point from the census push's check, the pair from the
filled words), `selCount`, `advance_true`, **`loop_trueJ`** (any stage's `proveLoop` keeps pair agreement and census
truth; the census grows by `selCount`), `CensusTrueJ`, **`JointClaimsJ`** (the restated field: `TowerClaimsJ.jointClaims`
plus the hypothesis `CensusTrueJ s census`), `selCount_outC`, **`jointClaims_of`** (`JointClaimsJ` from
`JointCoinsOk s`, a sampler fact). The push-truth premises of the session-27 plan (canonical challenges, point, pair,
cursor agreement) are all discharged inside; none remains.

### Item 5, joint part: the `StateReady` twin (gated)

`f73db48a1` (+ root `b73271c6b`); sj8-g71 PASSED (1,530 source modules, AXIOMS OK 1,445 modules / 50,941 declarations,
713 NV witnesses; zk_sj8-g71.out SHA-256 `b54536284a6b2bba…`).

`CensusReadyJ`: `CensusTrueAt`; `inc_local_true`, `block_local_true`, `outc_local_true` (each stage's local endpoint
returns a true census from a true one; OUT-C through `InstalledCover28OutC.outc_ok_inv`, since unfolding `outc` with
`simp` hit kernel deep recursion at about 20 GiB in a draft); **`makePlan_step_censusTrue`** (generic in the
algorithms `A`, so it serves the leaf-rule twins); **`StateReadyT`** (`StateReady` and census truth);
**`makePlan_step_preserves_stateReadyT`**; `RunReadyT`, `startOf_stateReadyT` (empty census at the start),
**`stateReadyT_reachable`**, **`censusTrue_reachable`** (every reachable state of the installed plan, keyed entry
transcript, `JointCoinsOk s`: `CensusTrueJ s st.joint.census`).

FINDING 11 note (per the coordinator's answer): the v1 statements whose premise was unsatisfiable are
`SealedFactsS.TowerClaimsJ.jointClaims` / `HonestTowerFacts.TowerFactsJ.jointClaims` and every theorem taking them
(`SealedFactsS.jDeployed_complete_S2`, `CursorPinsJ.jDeployed_complete_G4`, the v1 chain through `TowerFactsJ`); the
note is in the docstrings of `JointLoopTrueJ` and `TowerClaimsTJ`; the coordinator edits the v1 docstrings at the batch
merge.

### Status of the joint part

DONE at the generic level: the restated field (`JointClaimsJ`) holds from `JointCoinsOk`, the census truth it needs
holds at every reachable state, and the twin invariant is preserved at the `makePlan` level. What item 5 still owes on
it: the OUT-C covers restated at S take `JointClaimsJ` (+ the block field) instead of `TowerFactsJ.jointClaims`, and
pass `censusTrue_reachable` (or the twin's field) at the OUT-C state.

### Item 5, joint part: the restated tower claim facts SATISFIED at the honest sample (gated)

`52c55815f` (+ root `b088e9a89`); sj8-g72 PASSED (1,531 source modules, AXIOMS OK 1,446 modules / 50,952 declarations,
714 NV witnesses; zk_sj8-g72.out SHA-256 `4bbeee83b40d8e63…`).

`TowerClaimsRestJ`: **`TowerClaimsTJ`** (joint field `JointClaimsJ`, block field
`BlkClaimsJ`, the same text as `TowerClaimsJ.blkClaims`); **`towerClaimsTJ_dSample`** (it HOLDS at `dInst` / `dSample`
from `BasePadsOk dBase` and the run shape only: `jointClaims_of` + `dSample_jointCoins`, `blkClaims_dSample`);
**`censusTrue_dSample`** (every reachable producer state at `dSample`, keyed entry transcript, has a true census). Both
at v1's deployed sample; the S instance follows once item 5 fixes S's sample (the facts used, `JointCoinsOk` and the
run shape, are leaf-independent). Premise classification: `BasePadsOk dBase` public; `JointCoinsOk` sampler (derived);
nothing else.

### Plan (after session 28)

1. Item 5 per ruling (a) and the session-26 notes, now carrying the joint part:
   a. inventory of the covers reading `TowerFactsJ` (`OutCover{B,G,GC,GR}`, `BlkCover{K,GK,GKC,GKR}`,
      `SealedCover{B,G,GC,GR}`, `SealedFresh{B,S}`, `SampledCoinsJ`, `BlockCommitJ`) by what they read of the receipt;
   b. restate the OUT-C cover over `shieldReceiptRC lr` with `TowerClaimsTJ` + the coin / commit fields in place of
      `TowerFactsJ`, and `CensusReadyJ.censusTrue_reachable` (or `RunReadyT`) at the OUT-C state for the census-truth
      hypothesis;
   c. the rest of the session-26 list: `jBlkTabBad` charged to the block α site, honest openings at every `lr` (not via
      `cfg.P₀.checkOpening`), the `shieldReceipt_irrel_ready` twin at `lrV2` (no budget from `cfg.localReadyAt`),
      `JConfigPins` at S (`128` / `130`), S's objects throughout.
2. The final theorem at SV (when `DeployedV2V` is announced gated): premise list classified, each premise shown
   satisfiable at the honest sample, non-trivial `nonVacuitySpec`, then "J8 COMPLETENESS DONE".
3. Item 6: J7's replay listings.

- Session 28: `cd24859cf` + root `c90a25183` (sj8-g70); `f73db48a1` + root `b73271c6b` (sj8-g71); `52c55815f` + root
  `b088e9a89` (sj8-g72).

## Session 29

Main line merged at start (already up to date). `DeployedV2V` not yet announced gated on the log. Disk 42-43 GiB free;
no wait.

### Item 5, S's objects (checklist 5 and 6; gated)

`d86dbe7d4` (+ root `661f5396b`); sj8-g73 PASSED (1,532 source modules, AXIOMS OK 1,447 modules / 50,991 declarations,
NONVACUITY OK 715 owned; zk_sj8-g73.out SHA-256 `fd0011fa4f3f298a…`).

`SampleSJ`: **`dStmtS`**, **`dInstS`**, **`dT0R`**, **`dSampleS`** (the v2 prover's statement with `honestRootS`, its
instance, start transcript and sample at `jInstallFullSaltedDrawsS dBase cs`); **`proveS_snd`** / `proveS_fst` (the
v2 prover's receipt is `shieldReceiptRC lrV2` at exactly these objects); `idealBaseWords_length` / `_canon`,
**`basePadsOk_S`**, **`blockPadsOk_S`**, **`dSampleS_jointCoins`** (at S the source pads are coins, so `BasePadsOk`,
`BlockPadsOk` and `JointCoinsOk` hold at S's draws with NO premise: v1's public premises `BasePadsOk dBase` /
`BlockPadsOk dBase` disappear); **`JConfigPinsS`** (CFG-1 at `128` / `130`), `shieldInstanceOk_SS`,
**`installedSampleOk_SS`**; **`tokenRoot_S`** (S's token root is the `rootOfR lrV2` root of S's sample token table).
Hazard met: `rfl` (and `rw` closing by `rfl`) on `List.drop (shpAV2.rows * shpAV2.pads) _` against the draws' `hPads`
field hit max recursion (the kernel unfolds `List.drop` on the literal); `dsimp only [jInstallFullSaltedDrawsS,
jInstallSourcePads]` and a generic `take_drop_facts` avoid it.

### Item 5, the refusal frame at any leaf rule (gated)

`8a9f4c586` (+ root `a63232ac0`); sj8-g74 PASSED (1,533 source modules, AXIOMS OK 1,448 modules / 51,037 declarations,
NONVACUITY OK 716 owned; zk_sj8-g74.out SHA-256 `e92a1993435ce9e1…`).

`RefusalFrameRJ` (generic in `lr` and in the boundary invariant `Inv`): **`shieldReceiptRC_irrel_ready`** (checklist
4: no budget from `cfg.localReadyAt`), `startOfRC`, `shieldTraceRC_eq`, **`TraceReachableRC`**,
`traceReachableRC_unique`, `InstalledLocalCoverRC`, **`installedLocalReadyRC`**, `releasePartsRC`, **`StepInv`**,
**`ready_of_startRC`**, **`release_refusal_coverRC`** (refusal of `shieldReceiptRC lr` on a ready start fires an event
of the 28 parts, given `hAcc`: the leaf-rule verifier accepts the completed honest trace's frames, the honest-acceptance
obligation of checklist 3; an interface input, not a final premise).

### Item 5, transcript keys at any leaf rule (gated)

`d46e0e8f5` (+ root `db2e7a980`); sj8-g75 PASSED (1,534 source modules, AXIOMS OK 1,449 modules / 51,046 declarations,
NONVACUITY OK 717 owned; zk_sj8-g75.out SHA-256 `93251a63372842e1…`).

`KeyRJ`: `pcsVerifyR_key`, `pcsAtR_key`, `pcsFieldR_key`, `maskVerifyR_key`, `maskFieldR_key`, `towerStepR_key`,
`jointVerifyXR_key` (the key inputs `StateReady` needs along the corrected plan).

### FINDING 12 (posted 03:54Z; for the coordinator): item 5 scope

My session-25 estimate (1,500-2,500 lines) counted only the 16 files reading the receipt. The v1 refusal cover is
stated at v1's concrete plan, mostly through private lemmas: per-cursor covers (`InCoverGC`, `BlkCoverGKC`,
`OutCoverGC` and their stacks), the site extractors (`siteExtractorC` re-runs `NativeWiring.shieldPlan P`),
`RunReadyInv`, and the honest acceptance behind `release_refusal_cover` (`EmittedRunTrace` and its readback / pack
stack). Measured (import closure of `SealedFreshGC` in `JHonest`): 153 modules / about 50,400 lines; 71 files / about
29,300 lines read a leaf-dependent v1 object; honest acceptance alone 27 files / about 7,600. Remainder about
12,000-18,000 new lines (10-15 lane-sessions alone). Options posted: (a) this lane alone; (b, recommended) split into
lanes b1 honest acceptance, b2 IN-C cover, b3 block cover (with `jBlkTabBad` charged to the block α site), b4 OUT-C
cover, J8 keeping the frame, `StepInv`, the S site extractors, S's objects and the SV assembly; (c) an exception to
"never modify existing Lean files" to parameterize the v1 files by `lr`. No constant changes (completeness error stays
the v1 site budget `≤ 2^-40`). Also noted: `TowerClaimsTJ` / `JointClaimsJ` / `BlkClaimsJ` are stated over `cfgAlgs P`
(v1's algorithms); their S instance must be restated over `cfgAlgsR lrV2`.

### FINDING 12 ruling (coordinator, 03:55:52Z)

Option (a): this lane continues the leaf-rule twins alone. (c) refused (no in-place edits of gated v1 files); (b) held
until Victor decides on extra lanes. Order: StepInv at the corrected plan; TowerClaimsTJ / JointClaimsJ / BlkClaimsJ
over `cfgAlgsR lrV2`; b1 honest acceptance at `lr` (EmittedRunTrace twin and readback stack); b2 IN-C cover; b3 block
cover (`jBlkTabBad` on the existing block α site); b4 OUT-C cover; assembly at SV. Files about 800 lines or fewer; a
running count of twin lines against the estimate at each session end.

### Twin-line count (against the FINDING 12 estimate of 12,000-18,000 new lines)

| Session | Files | Lines | Running total |
|---|---|---|---|
| 29 | `RefusalFrameRJ` (281), `KeyRJ` (163); `SampleSJ` (301, S's objects, not a twin) | 444 twin (745 with S's objects) | 444 twin / 745 |

### Plan (after session 29)

Order per the FINDING 12 ruling (supersedes the option-conditional wording below where they differ): 1a StepInv,
1c TowerClaimsTJ over `cfgAlgsR lrV2` (+ 1b census-truth twin), then b1, b2, b3, b4, then 2 (SV assembly), then 3.


1. Per the FINDING 12 ruling. Whatever the option, J8 does next:
   a. **`StepInv` at the corrected plan** with `Inv := StateReady s.prepared s.unusedJoint t0` (twin of
      `RunReadyInv.makePlan_step_preserves_stateReady` over `makePlanRC lr`): IN-C by `emitJInR` (same structure; use
      `open private inc_local_props stateAfter`), block by a twin of the private `block_local_props` for
      `ownedBlockProveRC lr` (extra `bad` branch; `KeyRJ.towerStepR_key`), OUT-C by twins of `Bookends.emitJOut_local`,
      `writeJOutFrame_cuts` and the private `writeJOutFrame_state` at `writeJOutFrameR lr` (`packOutR lr`), the attach
      key from `KeyRJ.jointVerifyXR_key`; key hypotheses from `KeyRJ` (`maskFieldR_key`, `pcsAtR_key`); `ns` and slot
      counts as v1 (`shdP_incVR` / `jPkR` twins of `shdP_incV_ns`, `jPk_slots_length`). Then `startOfRC` totality and
      the IN-C `StateReady` from `JointCoinsOk` (twin of `startOf_total`, `startOf_runReady`; the commitment is
      `commitJointSourceR lr`).
   b. The census-truth twin (`CensusReadyJ` over `makePlanRC lr`: `makePlan_step_censusTrue` is generic in `A` but at
      `InstalledProducer.makePlan`), `censusTrue_reachable` at `TraceReachableRC`.
   c. `JointClaimsJR` / `BlkClaimsJR` / `TowerClaimsTJR` over `cfgAlgsR lr P` (`jointCommitR`, `blockSourceAR/HR`),
      proofs as `jointClaims_of` / `blkClaims_of_bal` (generic in the slot data); instance at `dInstS` / `dSampleS`.
   d. If the ruling keeps the covers in this lane: the site extractors at S (`siteExtractorC` over `planStepR lr`),
      then the IN-C cover twin first (smallest).
2. The final theorem at SV (when `DeployedV2V` is announced gated): premise list classified, each premise shown
   satisfiable at the honest sample, non-trivial `nonVacuitySpec`, then "J8 COMPLETENESS DONE".
3. Item 6: J7's replay listings.

- Session 29: `d86dbe7d4` + root `661f5396b` (sj8-g73); `8a9f4c586` + root `a63232ac0` (sj8-g74); `d46e0e8f5` + root
  `db2e7a980` (sj8-g75).

## Session 30

Main line merged at start (already up to date). Disk 42 GiB free throughout; no wait. `DeployedV2V` not announced
gated (04:02Z: the reduction lane took it over from the privacy lane). Work per the FINDING 12 order.

### Order 1: `StateReady` is a step invariant of the corrected plan (gated)

`89489d7e0` (+ root `da1dadd37`); sj8-g76 PASSED (1,536 source modules, AXIOMS OK 1,451 modules / 51,076
declarations, NONVACUITY OK 719 owned; zk_sj8-g76.out SHA-256 `8e84bd172983e41f…`).

`StepReadyRJ`: **`blockRC_local_props`** (twin of the private `block_local_props` for `ownedBlockProveRC lr H bad`:
the `bad` branch returns nothing; tower key by `KeyRJ.towerStepR_key`), `writeJOutFrameR_cuts`, `writeJOutFrameR_state`,
`emitJOutR_local`, **`makePlanRC_step_preserves_stateReady`** (generic in `A` and `bad`; IN-C / OUT-C reuse the private
`inc_local_props` / `outc_local_props` through `open private`: those endpoints are leaf-independent), `shdP_incVR_nsJ`,
`shdP_outcVR_nsJ`, `jPkR_maskJ`, `jPkR_slotsJ`, `shieldPlanRC_step_preserves` (all key inputs at `shieldConfigR lr P`
discharged from `KeyRJ`), **`stepInv_stateReadyRC lr P s t0 : StepInv lr P s (fun s c st => StateReady s.prepared
s.unusedJoint t0 c st)`**, **`startOfRC_stateReady`** (keyed `t0`).

### Order 1b: start totality and census truth along the corrected plan (gated, same gate)

`CensusReadyRJ`: `commitRowsWithR_totalJ`, `commitJointSourceR_totalJ` (twins of the v1 commitment totality; the leaf
enters only the column leaves), **`startOfRC_total`** (from `JointCoinsOk s`), `blockRC_local_true`,
**`makePlanRC_step_censusTrue`**, `shieldPlanRC_step_preservesT`, **`stateReadyT_reachableRC`**,
**`censusTrue_reachableRC`**, `startOfRC_readyT` (the start exists and meets `StateReadyT`).

### Order 2: the claims facts over `cfgAlgsR lr` and at S (gated)

`c9217acf8` (+ root `99b679078`); sj8-g77 PASSED (1,537 source modules, AXIOMS OK 1,452 modules / 51,107
declarations, NONVACUITY OK 720 owned; zk_sj8-g77.out SHA-256 `51098738ef03d76d…`).

`ClaimsRJ`: `jPkR_logupJ` (block `k`'s balance claim at every leaf rule is `logupSumW16 c0`), `blk_valReadR`,
`blockSourceAR_data`, `blockSourceHR_data`, `blk_claimsTrue_JR`, `blk_hTrue_JR`, **`BlkClaimsJR`**,
`blkClaims_of_balR`, `jointCommitR_data`, **`JointClaimsJR`**, `jointClaims_ofR`, **`TowerClaimsTJR`**,
`towerClaimsTJR_of`, `hBal_dSampleS`, **`towerClaimsTJR_dSampleS`** (HOLDS at `dInstS` / `dSampleS` with NO premise),
**`censusTrue_dSampleS`** (`hPins : JConfigPinsS R cfg`; every `TraceReachableRC lrV2` state from `dT0R` has a true
census at `dSampleS`). Premise classification: none at S (v1's `BasePadsOk dBase` is gone).

Hazard met (draft, not committed): closing `(jPkR lr ..).logupSumClaim = (jPk ..).logupSumClaim` by `rfl` after
splitting the two layer matches hit kernel deep recursion at about 20 GiB (the kernel compares the two block parameter
records field by field, `maskFieldR lr` against `maskField`). Each side equal to `logupSumW16 c0` through
`Join.W16U1.logupSumW16_cfgU1` (by `exact`, per branch) is cheap.

### Order b1, part 1: the run skeleton of honest acceptance (gate sj8-g78)

`7e62aff99` (+ root `0c85a1c60`); sj8-g78 PASSED (1,538 source modules, AXIOMS OK 1,453 modules / 51,114
declarations, NONVACUITY OK 721 owned; zk_sj8-g78.out SHA-256 `c124359ca1c0d93a…`).

`DriveRunRJ`: **`drive_stepsR`** (a completed `driveR lr P L ω start`, step by step at `planStepR lr P`),
`emitBlockR_keeps`, `step_keepsR`, **`drive_runR`** (binding and sealed source constant), `emitJInR_keyed`.

### b1 inventory (for the next sessions)

`EmittedRunTrace.emittedRun_trace` (the v1 honest acceptance) reads, beyond the run skeleton now twinned:
* IN-C: `SlotCanonLaw.emitJIn_readbackN2` (encode/decode round trip of the IN-C frame through `RetainedFrontier`'s
  expand/pack, plus the stage verifier's acceptance of the honest openings), `EndpointWireReadbackI.runStepsPub_decodeIn_of_ok`;
* blocks: `BlockRunPub.blockRun_pub` (`BlockFirstWire`, `BlockFrameProps`, `ReadbackBlock`, `EmittedBlockStep`;
  `InstalledPremises.algorithms_blockMask` / `_slotCanon`);
* OUT-C: `SlotCanonLaw.emitJOut_readbackN2`, `RunPub.runStepsPub_decodeOut`, `WireVerify.jointTower_verifyWire`;
* the replay `RunReplay.trace_accept` is generic in the step records (reusable as is: `verifyReceiptR lr H V` is
  `ZK60.J.accept` at `runStepsR lr`, `stageSteps`, `wireBlockTowerR lr`, `wireJointTowerR lr`).
Closure measurement: 47 modules, 30 leaf-touching, about 8,600 lines (many are definitions already twinned in
`LeafRuleRun` / `LeafRuleProver`). Honest openings at `lr` (no `cfg.P₀.checkOpening`): the privacy lane's
`QLOpen` / `QLMask` / `QLOpenAH` are query-log models of the honest openers (runs equal to `pcsProveR` / `maskProveR`
/ `openM_A_H`, and budgets), NOT acceptance; the acceptance of honest openings at `lr` is a twin of `HonestOpenPcs` /
`HonestOpenM` (the leaf enters `verifyColumnR lr` only).

### Twin-line count (against the FINDING 12 estimate of 12,000-18,000 new lines)

| Session | Files | Lines | Running total |
|---|---|---|---|
| 29 | `RefusalFrameRJ` (281), `KeyRJ` (163); `SampleSJ` (301, S's objects, not a twin) | 444 twin (745 with S's objects) | 444 twin / 745 |
| 30 | `StepReadyRJ` (483), `CensusReadyRJ` (324), `ClaimsRJ` (380), `DriveRunRJ` (188) | 1,375 | 1,819 twin / 2,120 |

### Plan (after session 30)

1. b1 honest acceptance at `lr` (order per the FINDING 12 ruling), next pieces in order:
   a. the opening completeness at `lr` (honest `pcsProveR` / `maskProveR` openings pass `pcsVerifyR` / `maskVerifyR`;
      twins of `HonestOpenPcs` / `HonestOpenM`), never through `cfg.P₀.checkOpening`;
   b. the frame round trips at `lr` (`RetainedFrontier` expand/pack, `EndpointWireReadback(I)` decode-of-encode for
      IN-C / OUT-C at `decodeInstalledJInR` / `encodeInstalledJInR`, `BlockFirstWire` at `decodeInstalledJBlockR`);
   c. `SlotCanonLaw` / `BlockRunPub` / `RunPub` twins; then `emittedRun_traceR` / `emittedRun_acceptR` at
      `shieldPlanRC lr P` (no hypothesis on `bad`: the block refusal only stops the run, and `hAcc` assumes the run
      completed; its probability is charged in b3 on the block α site);
   d. `hAcc` of `release_refusal_coverRC` from `emittedRun_acceptR` + `drive_runR`.
2. b2 IN-C cover, b3 block cover (`jBlkTabBad` on the existing block α site), b4 OUT-C cover (each takes
   `stepInv_stateReadyRC` / `censusTrue_reachableRC` / `TowerClaimsTJR` at S).
3. Assembly at SV (through `DeployedV2V` (iii) if gated by then; otherwise over an abstract verifier with (iii) as a
   hypothesis, posting that interface).

- Session 30: `89489d7e0` + root `da1dadd37` (sj8-g76); `c9217acf8` + root `99b679078` (sj8-g77); `7e62aff99` + root `0c85a1c60` (sj8-g78).

## Session 31

Main line merged at start (already up to date). `claude/seal-red` merged at its gated head `601a3007f` (sred-g59:
`DeployedV2V` with (iii) `jDeployedSV_verify_eq_of_le` / `jDeployedSUV_verify_eq_of_le`, `jDeployedSV_prove`, and
`DeployedV2Complete.jDeployedS_prove_ok_verifies`). Disk 42 GiB free; no wait.

Finding while reading: the v2 prover publishes only frames its own verifier accepts (`verifiedPublicViewR`), so
completeness is the probability that `shieldReceiptRC lrV2` returns `.ok`; `hAcc` (b1) is what rules out a refusal by
that final self-check, and is still needed. The tower lane's `Tower*R` files (leaf-generic retained frontier
`TowerPackR2`, tower completeness `TowerOkR`), the reduction lane's `PcsOkLJ` / `RtIncLJ` (leaf-generic `PcsOk` /
`MaskOk`), `CenVerSJ.jointTowerR_verifyDecoded` and the privacy lane's `QLVComp.jBlockTowerR_verify` are reused
read-only; with them b1 is smaller than the session-30 inventory.

### Order b1 (a): honest openings accepted at lr (gated)

`3e302875c`; sj8-g79 PASSED (1,783 source modules, NONVACUITY OK 966 owned; zk_sj8-g79.out SHA-256
`b987741d7ad3bd61…`). Root import in the sj8-g80 commit.

`OpenRJ`: `pathOfR_length`, **`verifyPathR_honest`**, `pcsProveR_eq`, **`pcsVerifyR_of_prove`**, `maskProveR_eq`,
**`maskVerifyR_of_prove`**, **`pcsAtR_of_prove`**, **`pcsFieldR_of_prove`**, **`maskFieldR_of_prove`**. No step goes
through `checkOpening`: acceptance is read off `pcsVerifyR_ok_iff` / `maskVerifyR_ok_iff`; every non-leaf conjunct is the
v1 completeness of the same words, the Merkle conjunct is the leaf-rule path climb.

### Order b1 (b): the IN-C and OUT-C frame round trips and readbacks at lr (checked, NOT gated: disk)

`InWireRJ` (`decodeInstalledJInR_of_encode`, `FirstColRootR`), `FrontierRJ` (`nativeRootR_encColumn`,
`packOutR_restores`), `OpenerLawsRJ` (`bOpenR_canon/_shape/_pathsDepth`, `bMaskR_laws`, `firstColRootR_honest`,
`maskFromR_laws`, `pcsFromR_laws`), `DecodeOutRJ` (`decodeJointOutR_of_encode`, `decodeJointOutBytesR_of_encode`),
`EndpointInRJ` (**`emitJInR_readbackN2`**), `EndpointOutRJ` (**`emitJOutR_readbackN2`**, read through
`runStepsR lr`'s `decodeOut`, attached tower at `jointVerifyXR lr`), `BlockWireRJ` (`packedMaskFitsR`,
**`decodeInstalledJBlockR_of_encode`**).

These seven files and the eight root-import lines (with `OpenRJ`'s) are in the worktree, UNCOMMITTED: each passed a
single-file check (`#print axioms` spot checks: `propext`, `Classical.choice`, `Quot.sound` only), and the modules built
(`OpenerLawsRJ`, `DecodeOutRJ`, `InWireRJ`, `FrontierRJ`, `BlockWireRJ` by `build_wt`). Gate sj8-g80 ran 1,790 source
modules through `zk-lean-names-14` (all OK) and was then REFUSED by the resource guard at `zk-lean-names-15`: the
`/System/Volumes/VM` container had 39.5-39.6 GiB free, below the 40 GiB floor, for the whole hour (zk_sj8-g80.out SHA-256
`79176d69ec36c078…`). Nothing deleted. Next session: re-run the gate (sj8-g81) on the unchanged tree once disk is
above 40 GiB, then commit the seven files and the root-import lines separately.

### Order b1 (c), blocks (drafts, not in `formal/`)

`ReadbackBlockRJ` (`jBlockVerifyR`: J's decoded-block verifier with `towerStepR lr`; **`writtenBlockR_replay`** at
`ownedBlockProveRC lr H bad`, the `bad` branch returning no frame), `EmittedBlockStepRJ`
(**`blockRun_of_decodedReadR`**: a `BlockRun` at `jBlockTowerR lr`), `BlockFramePropsRJ` (`maskFromR_canon`,
**`emitBlockR_readback`**), `BlockRunPubRJ` (**`blockRunR_pub`**: an emitted corrected block is an accepted block of
`runStepsR lr` / `wireBlockTowerR lr`); `InstalledPremisesRJ` (`incDimsR`, `outcDimsR`, `algorithmsR_slotCanon`,
`algorithmsR_blockMask`, `jointTowerR_verifyWire`). Saved outside the repository in the coordinator's private folder
`sj8-drafts-s31/` (the session scratchpad is not durable). `ReadbackBlockRJ` passed a single-file check
(`writtenBlockR_replay` axioms OK); the other four need their imports built first (`EmittedBlockStepRJ` was refused
only for the missing `ReadbackBlockRJ` object file).

### Twin-line count (against the FINDING 12 estimate of 12,000-18,000 new lines)

| Session | Files | Lines | Running total |
|---|---|---|---|
| 29 | `RefusalFrameRJ` (281), `KeyRJ` (163); `SampleSJ` (301, S's objects, not a twin) | 444 twin (745 with S's objects) | 444 twin / 745 |
| 30 | `StepReadyRJ` (483), `CensusReadyRJ` (324), `ClaimsRJ` (380), `DriveRunRJ` (188) | 1,375 | 1,819 twin / 2,120 |
| 31 | `OpenRJ` (332), `InWireRJ` (438), `FrontierRJ` (172), `BlockWireRJ` (178), `OpenerLawsRJ` (265), `DecodeOutRJ` (317), `EndpointInRJ` (310), `EndpointOutRJ` (280); blocks `ReadbackBlockRJ` (154), `EmittedBlockStepRJ` (142), `BlockFramePropsRJ` (184), `BlockRunPubRJ` (118) | 2,292 in the worktree (+ 598 block drafts, + InstalledPremisesRJ) | 4,111 twin in the worktree (332 committed) |

Reuse of other lanes' leaf-generic files (`TowerPackR2`, `PcsOkLJ`, `RtIncLJ`, `CenVerSJ`, `QLVComp`, `Tower*R`) keeps b1
well under the session-30 inventory (47 modules / 8,600 lines): b1 now needs about 600 more lines.

### Plan (after session 31)

0. Re-gate (sj8-g81) the seven uncommitted files + root imports; commit. Copy the five drafts from `sj8-drafts-s31/`
   into `JHonest/` one at a time with `build_wt` / `check_wt` (order: `ReadbackBlockRJ`, `EmittedBlockStepRJ`,
   `BlockFramePropsRJ`, `BlockRunPubRJ`, `InstalledPremisesRJ`), then gate.
1. b1, the rest (about 600 lines):
   a. (drafted) `InstalledPremisesRJ`: `incDims` / `outcDims` at `shdP_incVR` / `shdP_outcVR` (the `pub` / `blk` fields are v1's,
      `incVAtR` changes only the verify fields: `exact` the v1 lemma); `algorithmsR_slotCanon` (`SlotCanonLaw.slotData_canon`,
      the slot data of `algorithmsR` are `ConcreteSlots.slotData` as at v1); `algorithmsR_blockMask`
      (`BlockFramePropsRJ.maskFromR_canon` at 23 slots); `jPkR` geometry facts (`NoLegacy`, `maskDom`: v1's, by `exact`).
   b. (drafted, in `InstalledPremisesRJ`) `jointTowerR_verifyWire` (2 lines: `OutWire.decodeJointOut_spec` + `CenVerSJ.jointTowerR_verifyDecoded`).
   c. `EmittedRunTraceRJ`: twin of `EmittedRunTrace.emittedRun_trace` / `emittedRun_accept` at
      `shieldTraceRC lr P L s t` (`= (startOfRC ..).map (driveR ..)`, rfl), the `RunTrace` over `runStepsR lr`,
      `jBlockSteps`, `RunPub.stageStepsPub` (defeq `WireVerify.stageSteps`), `wireBlockTowerR lr`, `wireJointTowerR lr`;
      pieces: `EmittedRunTrace.start_some` (generic), `DriveRunRJ.drive_runR` / `emitJInR_keyed`,
      `EndpointInRJ.emitJInR_readbackN2`, `BlockRunPubRJ.blockRunR_pub` (`hTower` and `hJ` by `rfl` at
      `shieldPublicR lr`), `EndpointOutRJ.emitJOutR_readbackN2`, `StepReadyRJ.emitJOutR_local` / `writeJOutFrameR_cuts`,
      `Bookends.finishJoint_trace`, (b); then `RunReplay.trace_accept` (generic) gives `verifyReceiptR lr = some ()`.
   d. `hAcc` of `RefusalFrameRJ.release_refusal_coverRC` from (c) at the honest sample: DATA premises from
      `InstalledPremises.fromAdmissible_tables`, entry flags / statement checks from S's public entry (`SampleSJ`).
2. b2 IN-C cover, b3 block cover (`jBlkTabBad` on the existing block α site), b4 OUT-C cover.
3. Assembly at SV through `DeployedV2V` (iii) `jDeployedSV_verify_eq_of_le` (merged, gated); premise classification;
   satisfiability at the honest sample; `JDeployedSqueezeFreshSC` as a named privacy-lane premise shown satisfiable.
4. Item 6.

- Session 31: `3e302875c` (sj8-g79); sj8-g80 refused on disk (no Lean failure).

## Session 32

Main line already merged (origin head `3a06909a6` is an ancestor). Disk 42 GiB free; no wait.

### b1 (b): re-gated and committed

sj8-g81 PASSED on the unchanged session-31 tree (1,790 source modules, AXIOMS OK 1,706 modules / 57,330 declarations,
NONVACUITY OK 973 owned; zk_sj8-g81.out SHA-256 `7f963472622ff122…`). `4309196a2` (`InWireRJ`, `FrontierRJ`,
`OpenerLawsRJ`, `DecodeOutRJ`, `EndpointInRJ`, `EndpointOutRJ`, `BlockWireRJ`) + root `58d0679ce` (eight lines, with
`OpenRJ`'s); `git diff` empty.

### b1 (c)-(d): honest acceptance at any leaf rule, and `hAcc` at S (gated) — b1 DONE

sj8-g82 PASSED (1,797 source modules, AXIOMS OK 1,713 modules / 57,372 declarations, NONVACUITY OK 980 owned;
zk_sj8-g82.out SHA-256 `badeebeee1a7c84c…`). `50f30eb56` + root `1feb2ef18`; `git diff` empty.

* the five session-31 block drafts, unchanged except `EmittedBlockStepRJ.nonVacuity` (numeral typed `(25 : ℕ)`):
  `ReadbackBlockRJ.writtenBlockR_replay`, `EmittedBlockStepRJ.blockRun_of_decodedReadR`,
  `BlockFramePropsRJ.emitBlockR_readback`, `BlockRunPubRJ.blockRunR_pub`, `InstalledPremisesRJ` (`incDimsR`,
  `outcDimsR`, `algorithmsR_slotCanon`, `algorithmsR_blockMask`, `jointTowerR_verifyWire`);
* `EmittedRunTraceRJ`: `decodeInBytesR_of_ok`, `jPkR_maskDomR` (via `SBPar.jPkR_geomV1`), **`emittedRun_traceR`** (the
  `RunTrace` at `runStepsR lr` / `stageStepsPub` / `wireBlockTowerR lr` / `wireJointTowerR lr` of a completed
  `driveR lr (shieldPlanRC lr P)` run from `startOfRC`), **`emittedRun_acceptR`** (exactly the `hAcc` shape of
  `release_refusal_coverRC`). Premises: DATA `TableOk`, `EntryFlags`, entry transcript, IO layout, statement checks,
  block layout. No `checkOpening` on any honest opening; the corrected block refusal only stops a run.
* `HAccSJ`: **`hAcc_S`** (at S's ACTUAL objects `dInstS`, `cfg.runDataAt (liftH G) (dStmtS ..)`, `dSampleS`, `dT0R`,
  `lrV2`, any readiness family; only premise `JConfigPinsS R cfg`), **`start_hAcc_S`** (S's start exists, from
  `dSampleS_jointCoins`, no premise), **`jConfigPinsS_jDeployed`** (the pins HOLD at the concrete
  `DeployedV2Inst.jDeployedConfigS R` for every `R` with `R.inp.V = 131072`; non-vacuity at `jZeroRun`).

### b2 base and b2 (a): trace state and IN-C site extractors at lr (gated)

sj8-g83 PASSED (1,798 source modules, AXIOMS OK 1,714 modules / 57,388 declarations, NONVACUITY OK 981 owned;
zk_sj8-g83.out SHA-256 `5df4904a33cd69a9…`): `a9e6678c0` + root `946ac1b55`. sj8-g84 PASSED (1,799 source modules,
AXIOMS OK 1,715 modules / 57,416 declarations, NONVACUITY OK 982 owned; zk_sj8-g84.out SHA-256 `a3751fa592853d8c…`):
`0bfbfc190` + root `768729bc9`. `git diff` empty after each.

`InSitesRJ` (268 lines): `inHeadBaseTrR`, `inSlotStartR`, `inSlotCurR`, `inCheckATrR`, `inCheckHTrR`, `inCheckEpTrR`,
`incOpenZeroTrR` (public twins of the private v1 helpers), **`inCSiteExtractorR`**, **`inCSiteExtractorR_bound_le`**
(each site within v1's `kPer`; site counts v1's). The leaf-free private `inEnteredState` is used as it is.

`TraceStateRJ`: `traceStateFromRC`, **`traceStateAtRC`**, `traceStateFromRC_step_next`,
**`traceStateAtRC_of_traceReachable`**, `traceStateAtRC_inC_of_start`, `cfgAlgsRC`, `inInstanceVR`, `outInstanceVR`
(the canonical state of the corrected plan the site extractors at rule `lr` read).

### b2 inventory (IN-C cover at lr)

v1 chain read by the final IN-C cover `InCoverGC.inc_cover_of_detOkG` (premises `RunReady`, `TraceReachable`,
`ShieldInstanceOk`, `HonestDetOkGC.HonestSampleDetOkG3`; conclusion: a `siteExtractorC P t0 .inC` site fires):
`InstalledCover28InC` (1,696 lines: the extractor `inCSiteExtractor` and its private cover lemmas), `InCoverB` (530),
`InCoverBR` (269), `InCoverG1C` (351), `InCoverGC` (407), `HonestDetOkGC` (the sample predicate; its IN-C clause reads
`inInstanceV` / `cfgAlgs`), `CollFireJ.siteExtractorC` (the kind-1 collision sites). Leaf-dependent there: every
`traceStateAt` / `cfgAlgs` / `inInstanceV` read (now `traceStateAtRC` / `cfgAlgsRC` / `inInstanceVR`), the opening
verifiers (`pcsVerifyR`, `maskVerifyR`) and the token root (`rootOfR lr`). Leaf-free and reused through `open private`:
`inEnteredState`, `jIncSlotHead`, the slot cursor machinery of `InstalledCover28Base`, `checkOpeningExec` and
`openingChallenges_to_sites`. Note: the stage record's `checkOpening` (challenge-zero / line-bad refusals of the code's
own check, `incVAtR` keeps v1's field) is a code check, so the kind-0 / kind-1 sites stay in the twin family; what the
twin drops is every honest-opening ACCEPTANCE through `checkOpening` (b1 (a) gives it at `lr`). Site counts and
`kPer` bounds are v1's, so the completeness constant is unchanged (`≤ 2^-40`).

### Twin-line count (against the FINDING 12 estimate of 12,000-18,000 new lines)

| Session | Files | Lines | Running total |
|---|---|---|---|
| 29 | `RefusalFrameRJ` (281), `KeyRJ` (163); `SampleSJ` (301, S's objects, not a twin) | 444 twin (745 with S's objects) | 444 twin / 745 |
| 30 | `StepReadyRJ` (483), `CensusReadyRJ` (324), `ClaimsRJ` (380), `DriveRunRJ` (188) | 1,375 | 1,819 twin / 2,120 |
| 31 | `OpenRJ` (332) + the seven b1 (b) files (1,960) | 2,292 | 4,111 twin / 4,412 |
| 32 | `ReadbackBlockRJ` (154), `EmittedBlockStepRJ` (143), `BlockFramePropsRJ` (184), `BlockRunPubRJ` (118), `InstalledPremisesRJ` (104), `EmittedRunTraceRJ` (251), `TraceStateRJ` (155), `InSitesRJ` (268); `HAccSJ` (129, S's objects) | 1,377 twin (1,506 with S's) | 5,488 twin / 5,918 |

All of b1 is committed (b1: about 4,300 twin lines, inside the session-30 inventory).

### Plan (after session 32)

1. b2 IN-C cover at `lr`: (a) DONE (`InSitesRJ`); (b) the cover lemmas of
   `InstalledCover28InC` at `planStepR lr .inC` (split in files of at most 800 lines); (c) the G/GC route lemmas
   (`InCoverB`, `InCoverBR`, `InCoverG1C`, `InCoverGC`) and the sample predicate's IN-C clause over `inInstanceVR`;
   (d) its satisfiability at S's honest sample (twin of v1's `HonestSampleDetOkG3` instance at `dSample`).
2. b3 block cover (`jBlkTabBad` on the existing block α site), b4 OUT-C cover, then the assembly at SV.
3. Item 6.

- Session 32: `4309196a2` + root `58d0679ce` (sj8-g81); `50f30eb56` + root `1feb2ef18` (sj8-g82); `a9e6678c0` + root
  `946ac1b55` (sj8-g83); `0bfbfc190` + root `768729bc9` (sj8-g84).

## Session 33

Main line merged at start (already up to date). Disk 41-42 GiB free.

### b2 (b), part 1: the IN-C cover helpers at any leaf rule (gate sj8-g85)

sj8-g85 PASSED (1,800 source modules, AXIOMS OK, NONVACUITY OK 983 owned; zk_sj8-g85.out SHA-256
`2ba094bd0e33e6a9…`). `f192416c8` + root `e12bd6f33`; `git diff` empty.

`InCoverHelpRJ` (396 lines): `inV_logNR`, `inV_aRows_eqR`, `inV_hRows_eqR`, **`inV_eq_shdViR`** (the record is
`shdP_incVR lr` at `embFoldL`), `inV_bp_slotsLenR`, `inV_bp_draws_eqR`, `in_headCh_len15R`, `inV_pub_eqR`,
`inCSiteExtractor_5R`, `inCheckATr_of_okR`, `inCheckHTr_of_okR`, **`in_checkA_refuses_sitesR`**,
**`in_checkH_refuses_sitesR`** (the stage record's own `checkOpening` challenge checks, kinds 0 / 1), `in_tokenOpen_eqR`
(the token opener is `pcsFromR lr`), **`in_alphaBad_coverR`** (kind 5), `inCSiteExtractor_3_eqR`. All at
`traceStateAtRC lr` / `cfgAlgsRC lr` / `inInstanceVR lr` and the `InSitesRJ` extractors; proofs the originals'.

### FINDING 13 (design; for the coordinator, no constant change): the stage block parameters carry the verifiers

`IncV.bp cx = stageBP .. V.maskVerify V.checkOpening V.pcsVerify`, so `atLog ((inInstanceVR lr P).bp _) _` is NOT
v1's (`shdVi`'s) block parameter record, and `SlotData` is indexed by it. Consequences:
* every v1 slot-level fact stated at `(inInstanceV P).bp`, `shdVi` or `(cfgAlgs P).inSlot` (`incDefine_refuses_sites`,
  `slotShape_e_bound_inC`, `shdP_inc_slotChecks_ok`, `SlotClaimsHonest.inc_sel_claims_ok`, and the whole `CursorAsmJ`
  chain behind `HonestCursorJG3.hInDet`) does not apply to the rule-`lr` objects by defeq;
* hazards met: a cross-record `rfl` (`atLog` at `shdP_incVR lr` vs `shdVi`) is simply false; a concrete cross-record
  `rfl` (`proveLoop` at the rule-`lr` parameters = at v1's) ran 6 minutes to 22 GiB (I stopped the `lean` child with
  SIGTERM, guard exit 143, nothing else touched); an elaborator-accepted cross-record defeq (`.define` of the two
  records) sent the kernel into deep recursion at about 20 GiB. Proposed hazard line: "never let a v1 stage record and a
  rule-`lr` stage record (or their `bp`) meet in a defeq check; bridge through single-sided normal-form field lemmas".
* plan: (i) single-sided field lemmas (`((inInstanceVR lr P).bp cx).define = incDefine pub geo cx`, likewise `draws`,
  `slotShape`, `geom`, `nFunctionals`, `logupSumClaim`, and the same for v1's record), then the slot-level IN-C twins
  (`in_loopErr_checksR`, `in_loopErr_none_coverR`, and twins of `incDefine_refuses_sites` / `slotShape_e_bound_inC`);
  (ii) for b2 (d), a generic invariance lemma: the slot prover (`advance`, `proveLoop`, `proveSlotCursor`,
  `LoopArithmetic`, `jStRoute`, `jStSlotProve`, `checkSelected`, `jSlotClaims`) at `{Q with maskVerify := m,
  pcsVerify := p}` with the slot data re-typed (`SlotData` depends on `Q` only through `slotN`) equals its value at `Q`,
  for SYMBOLIC `Q` (induction on the loop count, one unfolding per function), then instantiated through (i). Estimate:
  +600 to 900 lines on b2. Site family, counts and `kPer` unchanged; completeness error stays `≤ 2^-40`.

### Twin-line count (against the FINDING 12 estimate of 12,000-18,000 new lines)

| Session | Files | Lines | Running total |
|---|---|---|---|
| 32 | (see above) | 1,377 twin (1,506 with S's) | 5,488 twin / 5,918 |
| 33 | `InCoverHelpRJ` (396) | 396 | 5,884 twin / 6,314 |

### Plan (after session 33)

1. b2 (b) rest, in order: field lemmas (FINDING 13 (i)); `in_loopErr_checksR`, `in_loopErr_none_coverR`; the IN-C
   collision family twin (`inHeadR`, `inCollAtR`, `inSiteCR` = `CollFireJ.siteExtractorC` at `.inC` over `InSitesRJ`,
   `inColl_coverR`); `InCoverB` / `InCoverBR` twins (`in_loopErr_some_coverB2R`); `InCoverG1C` twin (honest openings at
   `lr`: `OpenerLawsRJ.maskFromR_okJ`, `pcsFromR_ok`, `OpenRJ.maskFieldR_of_prove`, `pcsAtR_of_prove`; head roots
   `rootOfR lr`; token root `SampleSJ.tokenRoot_S`); IN-C writer totality at `lr` (twins of
   `InEncodeTotal.encodeInstalledJIn_total`, `HonestGroups.groupRetained_*`, `InEncodeHonest.inc_encode_ok` through
   `TowerPackR2.pack_totalR` / `TowerBlockTreeR.honest_packR`); `InCoverGC` twin (`inc_cover_of_detOkR` at
   `planStepR lr (shieldPlanRC lr P) .inC`; premises `StateReady`, `TraceReachableRC`, `ShieldInstanceOk`, the IN-C
   sample clause `HonestInDetR` over `inInstanceVR` / `cfgAlgsRC`).
2. b2 (d): FINDING 13 (ii), then `HonestInDetR` at `dSampleS` from the `CursorAsmJ` IN-C pieces (generic in the head).
3. b3, b4, the admissible token, the SV assembly, item 6 (unchanged).

- Session 33: `f192416c8` + root `e12bd6f33` (sj8-g85).

## Session 34

Main line merged at start (already up to date). Disk 40-42 GiB free.

### FINDING 13 bridging layer (gate sj8-g86) — done

sj8-g86 PASSED (1,802 source modules, AXIOMS OK 1,718 modules / 57,507 declarations, NONVACUITY OK 985 owned;
zk_sj8-g86.out SHA-256 `d884df4e70668fc6…`). `a18227fd1`; `git diff` empty.

* `SlotSwapRJ` (240 lines, SYMBOLIC records only): `swapV Q m c p` replaces the three opening-check fields;
  `swapCast` / `swapFam` re-type slot data (`SlotData` reads its record only through `slotN`). Invariance lemmas:
  `slotClaims_swap`, `jSlotClaims_swap`, `stgPrivVals_swap` (list induction; the elaborator cannot unfold structural
  recursion on a symbolic list, so these are the only induction steps), `slotAcc_swap`, `jStRoute_swap`,
  `slotProve_swap`, `jStSlotProve_swap`, `ownSlotData_swap`, `checkSelected_swap`, `proveOwnedSlot_swap`,
  `proveFromPrepared_swap`, `advance_swap`, `proveLoop_swap`, `proveSlotCursor_swap`, `edgeArithmetic_swap`,
  `loopArithmetic_swap`, `slotData_swap`, field lemmas `atLog_swap_*`, `slotDefChecks_swap`. Each check took
  seconds (peak RSS about 4 GiB).
* `InSwapRJ` (283 lines): `inSlotGen` (the IN-C slot data family as a function of the record), `inSlotR_eq` /
  `inSlotV_eq` (single-sided), `incBp_swap` (two symbolic IN-C records with equal `pub` / `geo` / `blk`),
  `inVR_pub` / `inVR_geo` / `inVR_blk` / `inVR_lay` (each side to its normal form, then chained), **`inBpR_swap`**,
  the FINDING 13 (i) field lemmas `inQR_define`, `inQR_draws`, `inQR_slotShape`, `inQR_slotDefChecks`, the IN-C clause
  body `InBodyQ`, **`inBodyQ_swap`** (symbolic) and **`inBodyQ_R_iff`** (at the rule-`lr` record the body is v1's at
  the same head).

No concrete defeq check ever met the two records.

### b2 (d): the IN-C sample clause at S (gate sj8-g87) — done

sj8-g87 PASSED (1,803 source modules, AXIOMS OK 1,719 / 57,513, NONVACUITY OK 986; SHA-256 `55ce35d8aa099b1a…`).
`8f4bb28f6` + root `af97a0b1d`. `InDetSJ` (182 lines): **`HonestInDetR lr P t0 s`** (the `hInDet` clause at the
corrected producer's record, roots and slot data), `inBodyV_fromAdmissible` (v1's body at the sampler's sample at ANY
head, from v1's head-generic lemmas), `honestInDetR_fromAdmissible`, **`honestInDetR_S`** (holds at `dInstS` /
`dSampleS` / `lrV2`, any start transcript; only premise `JConfigPinsS`, satisfiable by `HAccSJ.jConfigPinsS_jDeployed`).

### b2 (b) part 2: slot-level IN-C twins (gate sj8-g88) — done

sj8-g88 PASSED (1,804 source modules, AXIOMS OK 1,720 / 57,523, NONVACUITY OK 987; SHA-256 `13331b88ecdb40f5…`).
`b01205a44` + root `1e2910834`. `InSlotCoverRJ` (480 lines): `incDefine_refuses_sitesR`, `slotShape_e_bound_inCR`,
`in_loopErr_checksR`, `in_loopErr_none_coverR`, `inc_sel_claims_okR`, `in_loopErr_some_coverB2R` (twin of
`InCoverBR.in_loopErr_some_coverB2`); v1's record reached only through `inBpR_swap` and v1's own normal forms.

### b2 (b) part 3-4: honest IN-C openings at lr and the opening cover (gate sj8-g89) — done

sj8-g89 PASSED (1,806 source modules, AXIOMS OK 1,722 / 57,560, NONVACUITY OK 989; SHA-256 `3f7c6b7119641896…`).
`409e7ec32` + root `09b7e728b`; `git diff` empty.


`InOpenRJ` (190 lines): `inVR_maskVerify`, `inVR_pcsVerify_a/h`, `inVR_epVerify`, `in_head_mR/aR/hR` (head roots are
`rootOfR lr` of the sample's tables), `inOpen_*R`, `maskFromR_fwd`, `pcsFromR_ok14`, `pcsFromR_ok11`,
**`HonestInDataR lr P s`** (IN-C data fields at the rule-`lr` record; token root `rootOfR lr .. 11`) and
**`honestInDataR_S`** (HOLDS at S, no premise beyond the run-shape parameters; token root `SampleSJ.tokenRoot_S`).
`InCoverG1RJ` (370 lines): `in_openM_A_H_coverR`, `in_openM_A_H_afterHR`, `in_afterH_coverR` (twins of `InCoverG1C`;
honest openings accepted by `OpenRJ.maskFieldR_of_prove` / `pcsAtR_of_prove`, never through `checkOpening`).

### Twin-line count (against the FINDING 12 estimate of 12,000-18,000 new lines)

| Session | Files | Lines | Running total |
|---|---|---|---|
| 33 | `InCoverHelpRJ` (396) | 396 | 5,884 twin / 6,314 |
| 34 | `SlotSwapRJ` (240), `InSwapRJ` (283), `InSlotCoverRJ` (480), `InOpenRJ` (190), `InCoverG1RJ` (370); `InDetSJ` (182, S's objects) | 1,563 twin (1,745 with S's) | 7,447 twin / 8,059 |

The FINDING 13 layer came in at 523 lines (estimate 600-900).

### Plan (after session 34)

1. b2 rest, in order: the IN-C collision family twin (`inHeadR`, `inCollAtR`, `inSiteCR` = `CollFireJ.siteExtractorC`
   at `.inC` over `InSitesRJ`, `inColl_coverR`); IN-C writer totality at lr (`inc_encode_okR` through
   `TowerPackR2.pack_totalR`); the `InCoverGC` twin (`in_encode_contradictR`, `in_loopErr_coverR` from
   `in_loopErr_checksR` / `in_loopErr_none_coverR` / `in_loopErr_some_coverB2R`, `in_ownedOk_afterH_coverR`,
   `in_ownedOk_coverR`, **`inc_cover_of_detOkR`** with premises `StateReady`, `TraceReachableRC`, `ShieldInstanceOk`,
   `HonestInDataR`, `HonestInDetR`, all satisfiable at S by `honestInDataR_S`, `honestInDetR_S`).
2. b3 (block cover; the block slot prover reads `jPkR lrV2`'s record: reuse `SlotSwapRJ` with a block analogue of
   `inBpR_swap`), b4 (OUT-C: same pattern as IN-C), the admissible token, the SV assembly, item 6 (unchanged).

- Session 34: `a18227fd1` (sj8-g86); `8f4bb28f6` + root `af97a0b1d` (sj8-g87); `b01205a44` + root `1e2910834`
  (sj8-g88); `409e7ec32` + root `09b7e728b` (sj8-g89).

## Session 35

Main line merged at start (already up to date). Disk 40-41 GiB free.

### b2 rest (gate sj8-g90) — b2 DONE

sj8-g90 PASSED (1,811 source modules, AXIOMS OK 1,727 modules / 57,647 declarations, NONVACUITY OK 994 owned;
zk_sj8-g90.out SHA-256 `5af83b89fe2a5666…`). `e7d751ec6` (b2) + `c566d60e2` (b3 part 1) + root `aecc77042`; `git diff`
empty.

* `InCollRJ` (204): `inHeadR`, `inCollAtR`, **`inSiteCR`** (the IN-C family at rule `lr`: `inCSiteExtractorR` with
  kind-1 indices `32772 + q`, `q < 9`, replaced by the collision sites of `CollSiteJ.specIn`, as v1's
  `CollFireJ.siteExtractorC` at `.inC`), `inSiteCR_bound_le`, `inOld_not_firesR`, `firesCR_of_fires`, `inFiresCR`,
  `inc_mainR`, `inColl_firesR`, **`inColl_coverR`**.
* `InTreeRJ` (292): `lvlR`, `honestColR`, **`honestTreeR`** (an honest leaf-rule commitment is a
  `ConsistentTreeR lr`), `rootOfR_eq_treeOfR`, **`groupPack_totalR`** (via `TowerPackR2.pack_totalR`),
  `GroupRetainedR`, `bOpenR_columns`, `bMaskR_columns`, `groupRetained_maskFromR`, `groupRetained_pcsFromR`.
* `InEncodeRJ` (389): `writeGroups_cons_okR`, **`encodeInstalledJInR_total`**, `inc_validate_okR`,
  **`inc_encode_okR`** (the rule-`lr` IN-C writer accepts what the rule-`lr` producer writes; premises DATA and PUBLIC
  only).
* `InCoverGCRJ` (466): `emitJInR_refuses_of_ready`, `inVR_facts`, `inVR_groupBounds`, `in_encode_contradictR`,
  `in_loopErr_coverR`, `in_ownedOk_afterH_coverR`, `in_ownedOk_coverR`, **`inc_cover_of_detOkR`** (premises
  `StateReady`, `TraceReachableRC lr`, `ShieldInstanceOk`, `HonestInDataR lr`, `HonestInDetR lr`; conclusion: an
  `inSiteCR lr` site fires). Hazard met: `(inInstanceVR lr P).ed = (inInstanceV P).ed := rfl` (a cross-record
  field `rfl`) hit kernel deep recursion at 20 GiB; fixed with single-sided `inVR_ed_nf` / `inV_ed_nf`.

### b3 part 1: the block record swap (gate sj8-g90)

`BlkSwapRJ` (228): **`jPkR_swap`** (symbolic in the covered set: `jPkR lr` is `jPk` with the three opening-check
fields swapped, via `SBPar.jPkR_cov2` at `lr` / `lrV1` and `jPkR_eqV1`), `blkPR_nf`, `blkPV_nf`, **`blkBpR_swap`**,
field lemmas, `blkSlotGen`, `blkSlotR_eq` / `blkSlotV_eq`, `blkSlotGen_swap`, `jStSlotProve_blk_swap`, `BlkBodyQ`
(the block clause body at a record, challenges and start cursor), **`blkBodyQ_swap`**, **`blkBodyQ_R_iff`**.

### b3 part 2: the block sites at rule lr with the jBlkTabBad refusal on the alpha site (gate sj8-g91)

sj8-g91 PASSED (1,812 source modules, AXIOMS OK 1,728 / 57,680, NONVACUITY OK 995; zk_sj8-g91.out SHA-256
`0668138a2bdc8228…`). `533211cab` + root `266d79b1e`; `git diff` empty.

`BlkSitesRJ` (276): `inBlockOf`, `blkBgaR`, `blkStartR`, `blkSlotCurR`, **`blkSiteExtractorR`**,
`blkSiteExtractorR_bound_le`, `blkPreAR`, `blkAlphaAtR`, `blkAlphaGoodAtR`, `blkAlphaExtractorR` (bad set v1's
leaf-free `blkAlphaBadJ`, `≤ 2^17`), `blkAlpha_firesR`, **`tabBad_not_goodR`** / **`tabBad_firesR`** (premise
`ShieldU1Run P.statement`: `jBlkTabBad` at the block's `(β, γ, α)` puts `α` in the counted set, so the corrected block
refusal fires the EXISTING block `α` site; no new term), **`blkSiteAR`** (kind-5 site `0` replaced by the `α` site),
`blkSiteAR_bound_le`, `oldR_not_fires`, `firesAR_of_fires`. Completeness error unchanged (`≤ 2^-40`).

### Twin-line count (against the FINDING 12 estimate of 12,000-18,000 new lines)

| Session | Files | Lines | Running total |
|---|---|---|---|
| 34 | (see above) | 1,563 twin (1,745 with S's) | 7,447 twin / 8,059 |
| 35 | `InCollRJ` (204), `InTreeRJ` (292), `InEncodeRJ` (389), `InCoverGCRJ` (466), `BlkSwapRJ` (228), `BlkSitesRJ` (276) | 1,855 | 9,302 twin / 9,914 |

### Plan (after session 35)

1. b3 rest, in order:
   (a) `HonestBlkDetR lr P t0 s` (the block clause over `BlkBodyQ` at `((cfgAlgsRC lr P).middle k).P`, guarded by
       `blkAlphaGoodAtR`) and its truth at S (`blkBodyQ_R_iff`, then v1's block body at the sampler's sample: checked
       generic in `bga` / cursor / `J` — `BlkIoWireJ.blk_cursor_arith_fromAdmissible` takes any `bga` off the guard,
       `RouteBlkJ.blk_route_cursor` any `J core tA`, `BlkSelJ.blk_sel_J`, `FsLenJ.blk_fs_J`,
       `CursorAsmJ.blk_io_nil_J`, `BlkSiteStagesJ.blk_openingInput_J` any challenges and cursor);
   (b) the slot-loop branch: twin of `BlkCoverG1C.blk_loopErr_coverG` (320 lines) at `blkSlotCurR` /
       `blkSiteExtractorR`, slot-level facts moved through `blkBpR_swap`;
   (c) the proveLoop-ok branch: twin of `BlkCoverGKC.blk_proveLoopOk_contradictGK` with the leaf-rule block openers
       (`maskFromR`, `blockOpenersR`) and the tower input `TowerOkR.TowerOkJKR` (`towerOkJK_holdsR`, gated by J7);
       a twin of `HonestTowerFacts.TowerFactsJ` is still needed;
   (d) the writer branch: block writer totality at lr (`encodeInstalledJBlockR`, `packMaskR` via `honestTreeR` /
       `pack_totalR`);
   (e) `blk_cover_of_detOkR`: after `ownedBlockProveRC`'s `bad k bga` test, the `jBlkTabBad` branch closes by
       `tabBad_firesR` (premise `ShieldU1Run P.statement`, satisfiable at S); the rest as v1's `blk_cover_of_detOkGA`
       with `blkSiteAR`.
2. b4 OUT-C (same pattern as IN-C: sites, collision family, writer, cover), the admissible token, the SV assembly.

- Session 35: `e7d751ec6` + `c566d60e2` + root `aecc77042` (sj8-g90); `533211cab` + root `266d79b1e` (sj8-g91).

### b3 (a): the block sample clause at rule lr, and its truth at S (gate sj8-g92)

sj8-g92 PASSED (1,813 source modules, AXIOMS OK 1,729 / 57,688, NONVACUITY OK 996; zk_sj8-g92.out SHA-256
`d8473fe49d3f0c7c…`). `730a05721` + root `ea2eb91d1`; `git diff` empty.

`BlkDetSJ` (165 lines): `blkBgaAtR`, `blkCur0R`, **`HonestBlkDetR lr P t0 s`** (the block clause over
`BlkSwapRJ.BlkBodyQ` at the rule-`lr` record, challenges and cursor, off the `α` guard), `blkBodyV_fromAdmissible`
(v1's block body at the sampler's sample at ANY challenge source `J core tA` and start cursor),
`honestBlkDetR_fromAdmissible`, **`honestBlkDetR_S`** (HOLDS at `dInstS` / `dSampleS` / `lrV2`, any start transcript,
no premise beyond the run-shape parameters). Twin-line total now 9,302 twin / 10,079 with S's objects.

Plan (after session 35, updated): b3 (a) DONE; next (b) the block slot-loop branch, then (c)-(e) as listed above.
- Session 35 (cont.): `730a05721` + root `ea2eb91d1` (sj8-g92).

## Session 36

Main line merged at start (already up to date). `TowerOkR.TowerOkJKR` / `towerOkJK_holdsR` were already in the branch
(merged with J7 earlier); used directly (no premise). Disk 40-41 GiB free.

### b3 (b): the block slot-loop branch at rule lr (gate sj8-g93)

sj8-g93 PASSED (1,814 source modules, AXIOMS OK 1,730 / 57,701, NONVACUITY OK 997; zk_sj8-g93.out SHA-256
`497c780c2c4635a8…`). `47a78b93d` + root `7f43bddd7`; `git diff` empty.

`BlkLoopRJ` (323): `blkQR_slotDefChecks`, `blkDefine_refuses_sitesR`, `blkNz_ltR`, `slotShape_e_bound_blkR`,
`blk_sel_claims_okR`, `blk_loopErr_checksR` (v1's slot facts moved to the rule-`lr` record through the swap, single-sided),
**`blk_loopErr_coverR`** (premises `StateReady`, `traceStateAtRC lr`, `HonestBlkDetR lr`, `blkAlphaGoodAtR lr`; a refused
rule-`lr` slot loop fires a site of `blkSiteExtractorR lr`). Twin of `BlkCoverG1C.blk_loopErr_coverG`.

### b3 (c) and the prover part of (e) (gate sj8-g94)

sj8-g94 PASSED (1,816 source modules, AXIOMS OK 1,732 / 57,724, NONVACUITY OK 999; zk_sj8-g94.out SHA-256
`78ceccfd65055735…`). `c117d7ca6` + root `5564f1dcd`; `git diff` empty.

* `BlkDecompRJ` (216): **`ownedBlockRC_refuses`** (exact refusal decomposition of `ownedBlockProveRC lr H bad`: guards,
  the `bad k bga` refusal, slot loop, post-loop steps with `towerStepR lr`); `blkR_rev2`, `blkR_towerOk`,
  `blkR_preChecks`, `blkR_slotsLen`, `blkR_maskPath`, **`blkR_maskVerify`** (`= maskFieldR lr P.stageTag 23`),
  `blkR_ro_m` (each by `SBPar.jPkR_cov2` at `lr` only).
* `BlkOkRJ` (280): **`BlkFactsR lr P t0 s`** (premise structure: `blkCoins`, `blkCommit` (leaf-rule sources commit at
  every draw), `blkClaims := ClaimsRJ.BlkClaimsJR lr`, `blkMHonest`); **`blk_prove_coverR`**: premises `ShieldU1Run
  P.statement`, `StateReady`, `traceStateAtRC lr`, `HonestBlkDetR lr`, `BlkFactsR lr`; any refusal of
  `ownedBlockProveRC lr P.H (shieldBad P)` at the canonical block state fires a site of `blkSiteAR lr` (guards never
  refuse; `jBlkTabBad` -> `tabBad_firesR`; off the guard the `α` site; loop -> `blk_loopErr_coverR`; post-loop
  contradiction with `maskFromR_fwd`, `bMaskR_laws`, `maskFieldR_of_prove`, `maskFieldR_key`, `towerOkJK_holdsR`).

### BlkFactsR at S (gate sj8-g95)

sj8-g95 PASSED (1,817 source modules, AXIOMS OK 1,733 / 57,733, NONVACUITY OK 1,000; zk_sj8-g95.out SHA-256
`37d88e15dc582706…`). `70c772efc` + root `9da8048a8`; `git diff` empty.


`BlkFactsSJ` (240): `commitAR_totalR`, `commitHR_total_of_wordsR` (via `CensusReadyRJ.commitRowsWithR_totalJ`),
`blockSources_commitR`, `fromAdmissible_pads` (generic `rfl`; the S-level pad facts went to max recursion when
unified directly against `dSampleS`), `dSampleS_blockCommitR`, `dSampleS_blkTowerCoins`, **`blkFactsR_S`**
(`BlkFactsR lrV2` HOLDS at `dInstS` / `dSampleS`, every start transcript; premises: run shape only).

Premise classification so far for the block cover at S: `ShieldU1Run R` (public run shape), `StateReady` /
`traceStateAtRC` (reachability, discharged by the assembly), `HonestBlkDetR` (holds at S: `honestBlkDetR_S`),
`BlkFactsR` (holds at S: `blkFactsR_S`). No privacy-lane premise. Completeness constant unchanged (`≤ 2^-40`).

### Twin-line count

| Session | Files | Lines | Running total |
|---|---|---|---|
| 36 | `BlkLoopRJ` (323), `BlkDecompRJ` (216), `BlkOkRJ` (280) | 819 twin (+240 S: `BlkFactsSJ`) | 10,121 twin / 11,138 with S's |

### Plan (after session 36)

1. b3 rest:
   (d) the writer branch: `emitBlockR` at a ready state refuses only in the prover or in `encodeInstalledJBlockR lr`
       (twin of `OwnedSlotRefusal.emitBlock_refuses_of_ready`); an ok-decomposition of `ownedBlockProveRC` (the frame
       is `⟨aRoot, hRoot, maskRoot, slots, maskProof, towerBytes⟩`, ending = `towerStepR` output); writer totality
       `blk_encode_okR` (twin of `BlockEncodeHonest.blk_encode_ok`: `encodeInstalledJBlock_total` with `packMaskR lr`;
       pointers: `BlockWireRJ.packedMaskFitsR`, `restorePackedMaskR`, `OpenerLawsRJ.bMaskR_laws`,
       `maskFromR_okJ`; tower length: a twin of `BlockTowerSize.towerStep_length` at `towerStepR lr`).
   (e) `blk_cover_of_detOkR` at `planStepR lr (shieldPlanRC lr P) (.block k)`: prover branch = `blk_prove_coverR`,
       writer branch = (d).
2. b4 OUT-C, the admissible token, the SV assembly (unchanged).
- Session 36: `47a78b93d` + `7f43bddd7` (sj8-g93); `c117d7ca6` + `5564f1dcd` (sj8-g94); `70c772efc` + `9da8048a8` (sj8-g95).

## Session 37

Main line merged at start (already up to date). Disk 39.9 GiB free, below the 40 GiB floor for most of the session:
one single-file check ran (at 40 GiB), then every check and build waited 30-60 min and was REFUSED by the guard
(exit 70). Nothing deleted. NO GATE this session; no Lean commit.

### b3 (d): the writer branch (checked, NOT gated: disk)

`BlkEncodeRJ` (361 lines, in `formal/.../JHonest/`, untracked; single-file check `sj8-c1` CLEAN, 6 s):
`MaskRetainedR`, **`encodeInstalledJBlockR_total`** (via `TowerPackR2.pack_totalR`, `native_length_eqR`),
`maskRetainedR_bMaskR` (via `InTreeRJ.honestTreeR`, `bMaskR_columns`, `rootOfR_eq_treeOfR`),
`firstDecodeR_length_le`, `towerStepR_decode`, **`towerStepR_length`** (twin of `towerStep_length` at `blockVerifierR
lr`), `jPkR_geom` (`SBPar.jPkR_geomV1` then `jPk_geom`), **`blk_encode_okR`** (premises: the producer's own successful
`jBlockSlots`, `maskFromR lr`, `towerStepR lr`, slot count). NV: geometry facts at every rule; failure control: the v2
writer refuses an empty tower (`decide +kernel`).

### b3 (d)-(e): the ok-decomposition and the block cover (drafted, NOT checked: imports BlkEncodeRJ, build refused)

`BlkCoverRJ` (265, draft in `drafts_s37/`): `emitBlockR_refuses_of_ready`, **`ownedBlockRC_ok`** (ok-decomposition of
`ownedBlockProveRC`), `blk_encode_contradictR` (no honesty premise: `proveLoop_length` + `blk_encode_okR`),
**`blk_cover_of_detOkR`** at `planStepR lr (shieldPlanRC lr P) (.block k)`; premises `ShieldU1Run P.statement`,
`StateReady`, `TraceReachableRC lr`, `HonestBlkDetR lr` (holds at S: `honestBlkDetR_S`), `BlkFactsR lr` (holds at S:
`blkFactsR_S`). Prover branch = `blk_prove_coverR`. NV: record rev2 + geometry; failure control: step refuses at a
`.done` cursor.

### b4 started (drafts, NOT checked)

* `OutSitesRJ` (220): twins of `outHeadBaseTr`, `outSlotCur`, `outCheckATr`, `outCheckHTr`, `outOpenZeroTr`,
  **`outCSiteExtractorR`**, `_bound_le` (generated mechanically from `InstalledCover28OutC` 47-188).
* `OutSwapRJ` (172): FINDING 13 at OUT-C. `OutcV.bp` is a def reading `V.maskVerify / checkOpening / pcsVerify`, so the
  rule-`lr` OUT-C bp is NOT v1's; `outSlotGen`, `outSlotGen_swap`, `outcBp_swap`, `outV*_nf`, **`outBpR_swap`**, field
  lemmas `outQR_*`.
* `OutCoverHelpRJ` (329): twins of `outV_*`, `outCSiteExtractor_0_*/_5`, `outCheck*Tr_of_ok`,
  `out_check{A,H}_refuses_sites`, `out_localInv` (premise now `StateReady` only), `out_alphaBad_cover`.

### b4 inventory (OUT-C cover at lr)

v1 chain of `OutCoverGC.outc_cover_of_detOkG`: `InstalledCover28OutC` (1,221: sites, helpers above, `out_loopErr_checks`,
`out_loopErr_none_cover`, `out_loopErr_some_cover`, `out_ownedOk_cover`, `out_outOk_extract`), `OutCoverG1C`
(`out_openM_A_H_coverG`, `out_loopErr_some_coverG`, `out_loopErr_coverG`), `OutCoverGC` (`outc_source_of_reachableG`,
`out_ownedOk_coverG`, `out_outOk_extractG`), the OUT-C clause `hOutDet` of `HonestSampleDetOkG3` (needs `OutBodyQ` +
`outBodyQ_R_iff` in `OutSwapRJ`, and `HonestOutDetR` + `honestOutDetR_S`), `CollFireJ.siteExtractorC .outC` (collision
twin), the writer (`OutRetainedHonest`, `OutValidateHonest`) at `packOutR lr`, and the attachment at
`attachVerifiedR lr` through the J7 joint tower input. Estimate 2,500-3,200 twin lines.

### Twin-line count

| Session | Files | Lines | Running total |
|---|---|---|---|
| 37 | `BlkEncodeRJ` (361, checked), `BlkCoverRJ` (265), `OutSitesRJ` (220), `OutSwapRJ` (172), `OutCoverHelpRJ` (329), all UNGATED | 1,347 drafted | 10,121 twin gated (11,468 with drafts) |

### Plan (after session 37)

1. When disk is at or above 40 GiB: build `BlkEncodeRJ`, move the four drafts from `drafts_s37/` into
   `formal/.../JHonest/` (names checked case-insensitively: no clash), check each, then gate sj8-g96 (BlkEncodeRJ +
   BlkCoverRJ) and sj8-g97 (OutSitesRJ, OutSwapRJ, OutCoverHelpRJ), root imports in separate commits.
2. b4 rest: `OutBodyQ`/`outBodyQ_R_iff`, `HonestOutDetR` + `_S`; slot-level OUT-C cover; collision family; opening
   cover; writer and attachment at lr; `outc_cover_of_detOkR`.
3. Admissible token, SV assembly (unchanged).

## Session 38

Main line merged at start (already up to date). Disk about 340 GiB free; every build, check and gate ran normally.

### b3 (d)-(e): the block writer and the block cover (gate sj8-g96) — b3 DONE

sj8-g96 PASSED (1,819 source modules, AXIOMS OK 1,735 / 57,750, NONVACUITY OK 1,002; zk_sj8-g96.out SHA-256
`5d5b1070f5522600…`). `1487b568b` + root `33818a556`; `git diff` empty.

`BlkEncodeRJ` (361, unchanged from session 37) and `BlkCoverRJ` (265; two proof fixes against the draft: a
no-progress `dsimp`, and the tower equation closed by `rw [← he]; exact hTS`). **`blk_cover_of_detOkR`**: at a
reachable block state of `shieldPlanRC lr` whose step refuses, a site of `BlkSitesRJ.blkSiteAR lr` fires; premises
`ShieldU1Run`, `StateReady`, `TraceReachableRC lr`, `HonestBlkDetR lr` (holds at S), `BlkFactsR lr` (holds at S).

### b4 (a)-(b): OUT-C sites, record bridge, helpers (gate sj8-g97)

sj8-g97 PASSED (1,822 source modules, AXIOMS OK 1,738 / 57,821, NONVACUITY OK 1,005; SHA-256 `51cbb5398b11ab23…`).
`e3af4316e` + root `cd463e4d0`; `git diff` empty. `OutSitesRJ` (220; lemma renamed `outCSiteExtractorR_bound_le`),
`OutSwapRJ` (172), `OutCoverHelpRJ` (329), as drafted in session 37.

### b4 (c)-(e): the OUT-C clause, slot loop and openings at lr (gate sj8-g98)

sj8-g98 PASSED (1,825 source modules, AXIOMS OK 1,741 / 57,870, NONVACUITY OK 1,008; SHA-256 `8234bd388e42959e…`).
`2f127a4a9` + root `9f6f26989`; `git diff` empty.

* `OutDetSJ` (255): `OutBodyQ H lay s hd pairs census Q e D` (`hOutDet`'s body with the record, row width and slot
  data abstracted), **`outBodyQ_swap`** (symbolic), **`outBodyQ_R_iff`** (rule-`lr` body = v1's at the same head, via
  `outBpR_swap` / `outSlotGen_swap`, no cross-record defeq), **`HonestOutDetR lr P t0 s`**, `outBodyV_fromAdmissible`
  (v1's head-generic clause lemmas), **`honestOutDetR_S`** (HOLDS at `dInstS` / `dSampleS` / `lrV2`, any start; no
  premise beyond run shape).
* `OutSlotCoverRJ` (502): `outAtLogR_swap`, `outcDefine_refuses_sitesR`, `slotShape_e_bound_outCR`, `outcNz_ltR`,
  `outc_sel_claims_okR`, `out_loopErr_checksR`, `out_loopErr_none_coverR`, `out_loopErr_some_coverR`,
  **`out_loopErr_coverR`** (premises `StateReady`, `traceStateAtRC lr`, `HonestOutDetR lr`, off the `α` guard).
* `OutOpenRJ` (282): `outVR_maskVerify` / `outVR_pcsVerify_a/h`, `out_head_mR/aR/hR`, `outOpen_*R`,
  **`HonestOutDataR lr P s`** (OUT-C tables, rows at the rule-`lr` record, mask / column honesty),
  **`honestOutDataR_S`** (HOLDS at S, no premise), **`out_openM_A_H_coverR`** (honest openings accepted by
  `maskFieldR_of_prove` / `pcsAtR_of_prove`, never through `checkOpening`).

### b4 (f): the OUT-C collision family at lr (gate sj8-g99)

sj8-g99 PASSED (1,826 source modules, AXIOMS OK 1,742 / 57,888, NONVACUITY OK 1,009; SHA-256 `753c71d3107124e0…`).
`9d59c411f` + root `1a8ce2e5a`; `git diff` empty.

`OutCollRJ` (202): `outHeadR`, `outCollAtR`, **`outSiteCR`** (the OUT-C family at rule `lr`: `outCSiteExtractorR`
with kind-1 indices `24002 + q`, `q < 130`, replaced by the collision sites of `CollSiteJ.specOut`, as v1's
`CollFireJ.siteExtractorC` at `.outC`), `outSiteCR_bound_le`, `outOld_not_firesR`, `outFiresCR`, `outc_mainR`,
`outColl_firesR`, **`outColl_coverR`**.

Premise classification so far for the OUT-C cover at S: `StateReady` / `traceStateAtRC` (reachability, discharged by
the assembly), `HonestOutDetR lrV2` (holds at S: `honestOutDetR_S`), `HonestOutDataR lrV2` (holds at S:
`honestOutDataR_S`). No privacy-lane premise. Completeness constant unchanged (`≤ 2^-40`).

### Twin-line count

| Session | Files | Lines | Running total |
|---|---|---|---|
| 38 | `BlkEncodeRJ` (361), `BlkCoverRJ` (265), `OutSitesRJ` (220), `OutSwapRJ` (172), `OutCoverHelpRJ` (329), `OutSlotCoverRJ` (502), `OutOpenRJ` (282), `OutCollRJ` (202); S's: `OutDetSJ` (255) | 2,333 twin (+255 S) | 12,454 twin / 13,726 with S's |

### Plan (after session 38)

1. b4 rest (about 900-1,200 lines):
   (g) the writer at lr: `outc_validate_okR` (port of `OutValidateHonest.outc_validate_ok` with `endpointFromR lr`,
       `OpenerLawsRJ.maskFromR_laws` / `pcsFromR_laws`; private helpers by `open private`),
       `encodeInstalledJOutR_total` (twin of `OutEncodeHonest.encodeInstalledJOut_total` at `packOutR lr`, with an
       `OutRetainedR` over `InTreeRJ.ConsistentTreeR`, as `InEncodeRJ.encodeInstalledJInR_total`), `outc_encode_okR`
       and `outc_encode_ok_attachedR` (bytes from `produceJointTowerR lr`; needs a twin of
       `OutEncodeHonest.produceJointTower_verified` / `jointBytes_length` at `jointVerifyXR lr`).
   (h) the attachment at lr: `outc_source_of_reachableR` (induction over `TraceReachableRC`: start through
       `Bookends.sealJSource_reads_filled` at `algorithmsR lr`, steps through a new `planStepR` seal-keeping lemma using
       `Bookends.enterJIn_cuts`, the explicit `emitBlockR` state and `StepReadyRJ.writeJOutFrameR_cuts`); the joint
       tower from `TowerOkR.towerOkJK_holdsR` (`.joint`) with `ClaimsRJ.JointClaimsJR` (holds at S via
       `towerClaimsTJR_dSampleS`), `CensusTrueJ` at the state (`censusTrue_dSampleS`), and joint coins (a
       `dSampleS` twin of `SampledCoinsJ.dSample_jointTowerCoins`); then a twin of
       `OutEncodeHonest.attach_iff_produce` at `attachVerifiedR lr`.
   (i) `OutCoverGCRJ`: `emitJOutR_refuses_of_ready` (from `StepReadyRJ.emitJOutR_local` / `writeJOutFrameR_cuts`),
       `out_ownedOk_coverR` (with `outColl_coverR`, `out_openM_A_H_coverR`), `out_outOk_extractR`,
       **`outc_cover_of_detOkR`** (conclusion: a site of `OutCollRJ.outSiteCR lr` fires).
2. Admissible token, SV assembly (unchanged).
- Session 38: `1487b568b` + `33818a556` (sj8-g96); `e3af4316e` + `cd463e4d0` (sj8-g97); `2f127a4a9` + `9f6f26989`
  (sj8-g98); `9d59c411f` + `1a8ce2e5a` (sj8-g99).
- Drafts for (g): `drafts_s38/OutValidateR_draft.lean` (unchecked port of `outc_validate_ok`, outside `formal/`).

## Session 39

Main line merged at start (already up to date). Disk about 340 GiB free; every build, check and gate ran normally.

### b4 (g)-(i) and item 4: the OUT-C writer, attachment and cover at lr; the admissible token (gate sj8-g100) — b4 DONE

sj8-g100 PASSED (1,830 source modules, AXIOMS OK 1,746 / 57,965, NONVACUITY OK 1,013; zk_sj8-g100.out SHA-256
`e1f7340a17620342…`). `49689dddb` + root `683ba4580`; `git diff` empty.

* `OutEncodeRJ` (502): **`outc_validate_okR`** (the session-38 draft, checked as drafted), **`packOutR_total`** (twin of
  `PackTotal.packOut_total`: `TowerPackR2.pack_totalR`, `FrontierRJ.nativeRootR_encColumn`), `OutRetainedR`,
  **`encodeInstalledJOutR_total`**, `outRetained_maskFromR` / `outRetained_pcsFromR`, **`outc_encode_okR`**,
  `jointBytes_lengthR`, **`outc_encode_ok_attachedR`** (bytes of `produceJointTowerR lr`, verified through the privacy
  lane's gated `QLAttach.produceJointTowerR_verified`). Premises: table DATA and public facts only.
* `OutAttachRJ` (300): **`planStepR_keeps`** (any plan), **`outc_source_of_reachableR`** (sealed source =
  `jointCommitR lr` of the sealed filled planes at every `TraceReachableRC lr` state), `attach_iff_produceR` (from
  `QLAttach.attachVerifiedR_algR`), `outVR_facts` / `outVR_bounds` (one-sided `OutSwapRJ` field lemmas, no cross-record
  defeq), `outc_ending_keyedR` (`KeyRJ` keys), **`out_outOk_extractR`** (tower input from `towerOkJK_holdsR`, claims
  from `ClaimsRJ.jointClaims_ofR`), **`dSampleS_jointTowerCoins`** (joint tower coins of S's sample shaped, no premise).
* `OutCoverGCRJ` (317): `emitJOutR_refuses_of_ready`, `out_ownedOk_coverR`, **`outc_cover_of_detOkR`**: at a reachable
  OUT-C state of `shieldPlanRC lr` whose step refuses, a site of `OutCollRJ.outSiteCR lr` fires. Premises:
  `StateReady`, `TraceReachableRC lr`, `HonestOutDataR lr` (holds at S), `HonestOutDetR lr` (holds at S),
  `JointCoinsOk s` (holds at S), `CensusTrueJ s st.joint.census` PINNED to the call-site state (holds at every
  reachable state of S: `censusTrue_reachableRC`), the joint `TowerCoinsOk` of `s` (holds at S). No universally
  quantified census premise; the earlier per-census `JointClaimsJ` field is not taken (derived from `JointCoinsOk`).
* `AdmTokSJ` (365): **`admRunS`** (26 `export_u1` blocks, zero weights, unit exp table), `admRunS_shieldU1`,
  `admRunS_valid`, **`admRunS_V`** (`inp.V = 131072`), **`admTokS`**, **`admTokS_admissible`**
  (`classifySpecP admRunS admTokS = some 0`); restated from the privacy lane's draft (`jAdmRun` / `jAdmTok`, read
  only) under this lane's names. NV failure control: the `2^17` out-of-vocabulary token is refused.

### Item 5, part 1: the 28-cursor cover at lr (gate sj8-g101)

sj8-g101 PASSED (1,831 source modules, AXIOMS OK 1,747 / 57,975, NONVACUITY OK 1,014; SHA-256 `63c1910fb7a5ed59…`).
`d766459af` + root `53c7af024`; `git diff` empty.

`SealedCoverRJ` (186): `siteCR lr P t0 c kind idx` (IN-C `inSiteCR`, block `blkSiteAR`, OUT-C `outSiteCR`),
`siteCR_bound_le` (v1's per-kind bounds: same counts, total `≤ εcTarget = 2^-40` unchanged), `SealedPremisesRC`
(`ShieldInstanceOk`, keyed `t0`, IN-C data / clause, block clause / facts, OUT-C data / clause, `JointCoinsOk`, joint
tower coins), `sealedSiteFiresRC` (reserved site `(c, 2, 0)` outside the bundle, as v1), `sealedRC_fires`,
**`sealedCoverRC`** (`InstalledLocalCoverRC lr Unit P t0` on `StateReady`; OUT-C census truth from reachability),
**`sealedPremisesRC_S`** (the bundle HOLDS at `dInstS` / `dT0R` / `dSampleS` from `JConfigPinsS` and the run shape).

### Item 5, parts 2-3: non-refusal at S and completeness at SV (gate sj8-g102)

sj8-g102 PASSED (1,833 source modules, AXIOMS OK 1,749 / 57,997, NONVACUITY OK 1,016; SHA-256 `681edda8fb0602a1…`).
`38d847471` + root `384f85eb4`; `git diff` empty.

* `SealedFreshRJ` (272): `siteCtxOfCR` / `_card` / `_hit` over `siteCR`, `deployedCtxSR`, **`JDeployedSqueezeFreshSR`**
  (the `JDeployedSqueezeFreshSC` text over the v2 contexts; privacy-lane premise), **`refusal_hits_siteSR`** (cover
  `sealedCoverRC lrV2` swapped in by `shieldReceiptRC_irrel_ready`: no budget from `cfg.localReadyAt`; start from
  `startOfRC_readyT`; `hAcc` from `emittedRun_acceptR` on `installedSampleOk_SS`; reserved site excluded by
  `sealedPremisesRC_S`), **`jDeployedS_nonrefusal_le_freshR`** (`≤ εcTarget + collTotal`), `..._epsCTargetR`.
* `CompleteSVJ` (177): `jDeployedSV_complete_of_nonrefusalJ` (through `jDeployedSV_prove_ok_verifies`, which reads
  (iii) on the honest verdict `≤ 1`), **`jDeployedSV_completeJ`**: `Complete (classifyModelP R)
  (jDeployedShieldProtocolSV ..) εcTarget`. Premises: PUBLIC `hRValid`, run shape (`hR`, `hWeights`, `hIn`, `hOut`),
  `JConfigPinsS R cfg`; PRIVACY LANE `JDeployedSqueezeFreshSR .. (fun _ _ _ _ _ => False)` at every admissible input.
  `jConfigPinsS_adm`: the public premises HOLD at `admRunS` with the privacy lane's `DeployedV2Inst.jDeployedConfigS`
  (NV: admissible set nonempty, `admTokS` verdict `0`; failure control: `oobTokS` refused). `squeezeFreshSR_of_oc`:
  the privacy-lane premise follows from a query-log computation of each v2 site context that never asks its own point
  (twin of `squeezeFresh_of_oc`). OPEN: the satisfiability of `JDeployedSqueezeFreshSR` at the honest sample (the
  `squeezeFreshSR_of_oc` hypotheses `hrun` / `hfresh` at S) is the privacy lane's; "J8 COMPLETENESS DONE" is not
  posted until it is shown.

### Twin-line count

| Session | Files | Lines | Running total |
|---|---|---|---|
| 39 | `OutEncodeRJ` (502), `OutAttachRJ` (300), `OutCoverGCRJ` (317), `SealedCoverRJ` (186), `SealedFreshRJ` (272), `CompleteSVJ` (177); S's / item 4: `AdmTokSJ` (365) | 1,754 twin (+365) | 14,208 twin / 15,845 with S's |

### Plan (after session 39)

1. With the privacy lane: discharge `JDeployedSqueezeFreshSR` at S (`squeezeFreshSR_of_oc`: a query-log model of each
   v2 site context, e.g. from the `QL*` / `pOC` models, with `hrun` and `hfresh`), or record it as a named privacy-lane
   premise with a satisfiability witness; then post "J8 COMPLETENESS DONE".
2. Item 6 (J7's replay listings).

- Session 39: `49689dddb` + `683ba4580` (sj8-g100); `d766459af` + `53c7af024` (sj8-g101); `38d847471` + `384f85eb4` (sj8-g102).

## Session 40

Ruling in force (coordinator, 2026-12-08): the privacy lane is unavailable, so this lane discharges
`SealedFreshRJ.JDeployedSqueezeFreshSR` with `Coll = False` by query-log models of S's site contexts. Main line
merged at start (already up to date). Disk about 340 GiB free.

### Analysis: the premise is true at the deployed configuration, but not provable from `JConfigPinsS` alone

* Every cover site's squeeze is on the RUN chain (key `cfg.key`): IN-C, the 26 blocks (`inBlockOf` absorbs into the
  run transcript; no block root) and OUT-C. The tower, anchor and plan transcripts (`K_open`, constant starts,
  `ForestJT`) and the joint opening (`K_joint`) carry no site; their queries, and every Merkle query under the stage
  tag's keys, are key-separated from the run key (`KeySepJ.keySep_J`, `DeployedV2Inst.jDeployedConfigS_keySep`).
* Run-key queries of 47 bytes are squeezes only: absorbs have at least 48 bytes, the start message has 86 at the
  deployed domain (`jDeployedConfigS_dom`). Run squeezes before a site carry smaller counters, EXCEPT the position
  tags: `posTag` squeezes a CLONE at counters `c` and `c + 1` and the run continues at `c`, so a later run squeeze at
  `c` or `c + 1` repeats a tag query at some oracles. The tags' values reach only the frame bytes
  (`emitBlockR`, `encodeInstalledJBlockR`: they are copied, never tested), so the site contexts do not read them;
  the site models must LEAVE THE TAGS OUT. The privacy lane's `QLTop.pOC` / `QLTrace.traceOC` / `QLEmit.emitBlockOC`
  ask the tags, so they cannot be used as site models unchanged (a tag-free slice of the trace is needed).
* `JConfigPinsS` does not pin `cfg.domain` (a 35-byte domain makes the start message 47 bytes) or the run key's
  separation from the tags and `K_open` / `K_joint`. The restated theorem will need these as PUBLIC configuration
  pins; all hold at `jDeployedConfigS` (`jDeployedConfigS_keySep`, `jDeployedConfigS_dom`, `ForestJT.keyJ_ne`).
  No soundness or completeness constant changes; completeness stays `≤ εcTarget = 2^-40`.

### Part 1: the counter discipline of a query log (gate sj8-g105)

sj8-g103 and sj8-g104 PASSED but without the root import (the file was built, not axiom- or NV-checked); sj8-g105
PASSED with it (1,834 source modules, AXIOMS OK 1,750 / 58,039, NONVACUITY OK 1,017; zk_sj8-g105.out SHA-256
`b9d581166b29b731…`). `561dbebb0` + root `2d1db0ddd`; `git diff` empty.

`FreshLogJ` (new): `SqBelow` / `LogBelow` (every `k`-keyed 47-byte query is a squeeze below counter `n`), composition
(`logBelow_bind`, `_obind`, `_ebind`, `_ret`, `_mono`), **`squeezeIn_not_mem`** (a log below `tr.counter` under
`tr.key` never contains `tr`'s point, at every oracle), the primitives with counters and no-wrap hypotheses
(`opSq`, **`logBelow_jOpsOC`**, `runOps_counter_toNat`, `logBelow_jcSqOC`, **`logBelow_jcChVecOC`**,
`jcChVec_counter_toNat`, `logBelow_jcNewOC`, `logBelow_liftHashOC_key` / `_len` / `_sq`, `logBelow_posOC`), and
**`squeezeFreshSR_of_log`**: `JDeployedSqueezeFreshSR .. (fun _ _ _ _ _ => False)` from site models
`M c kind idx cs : OC (QB Lq) Dig (Option (Tr × Finset Dig))` with `hrun` (`deployedCtxSR = ctxOfTB (M ..).run G`) and
`hlog` (at every oracle where `M` returns `(tr, B)`, its log is below `tr.counter` under `tr.key`). NV: after an
absorb and a squeeze the next point is fresh; failure control: an un-advanced transcript's next point IS in its
position tag's log.

### What remains for "J8 COMPLETENESS DONE" (estimate)

1. Tag-free slice of the trace prefix as a query-log model: start (`QLStart.clsStartOC`, root `honestRootS`), the
   IN-C step and each block step with the tags replaced by constants, the state at each cursor
   (`traceStateAtRC lrV2`), with `run` lemmas (state component and refusal only; the tags are not tested).
2. `LogBelow` (with no-wrap from the query budget) for every privacy-lane model the slice uses: slot loops
   (`QLSlot`, `QLStSlots`), heads, openings (`QLOpen`, `QLMask`, `QLOpenB`), verifier re-runs where the extractors
   use them (`QLVerify*`; the prover's opening fork must end at a counter no later than the verifier's), block towers
   (`K_open`: key-separated), encoders (tag keys).
3. Per-family site models and `hrun` at S's objects: IN-C kinds 0-5 and its 9 collision sites, block kinds 2-4 and
   `α`, OUT-C kinds 0-5 and its 130 collision sites.
4. Restate `jDeployedSV_completeJ` with the new public pins, satisfiability at `admRunS` / `jDeployedConfigS`, NV.
Size: estimated 6,000-10,000 lines (the `LogBelow` proofs follow the structure of the privacy lane's 14,207-line
query-log layer); several sessions.

### Plan (after session 40)

1. Items 1-4 above, in order; the premise of `jDeployedSV_completeJ` stays OPEN until item 4.
2. "J8 COMPLETENESS DONE" is not posted.

- Session 40: `561dbebb0` + `2d1db0ddd` (sj8-g105).

## Session 41

Rulings in force (coordinator, 2026-12-08): this lane discharges `JDeployedSqueezeFreshSR` (privacy lane unavailable)
through `FreshLogJ.squeezeFreshSR_of_log`; the two new public pins (start message not 47 bytes; run key separated from
the stage-tag keys, `K_open`, `K_joint`) are accepted as public facts of the deployed configuration, to be added as a
small pins structure next to `JConfigPinsS` and shown at `jDeployedConfigS` / `admRunS`; position tags stay out of the
site models; completeness stays `≤ 2^-40`. Main line merged at start (already up to date). Disk about 340 GiB free.

### Item 1: the tag-free model of the run's state (gates sj8-g106, sj8-g107) — item 1 DONE

sj8-g106 PASSED (1,836 source modules, AXIOMS OK 1,752 / 58,074, NONVACUITY OK 1,019; zk_sj8-g106.out SHA-256
`c2a4c8ce9454c57c…`): `91e24c9d4` + root `3120ba432`. sj8-g107 PASSED (1,837 modules, AXIOMS OK 1,753 / 58,079,
NONVACUITY OK 1,020; SHA-256 `66da361baeb6ec34…`): `2af505824` + root `cd9e92375`. `git diff` empty for both.

* `TagFreeStepJ` (generic): `enterTF` (the IN-C bind absorbs, no tag), **`emitInTF`** / **`emitBlkTF`** (the IN-C and
  block emitters' STATE by queries without position tags) with run lemmas `= ((emitJInR / emitBlockR lr ..).mapError
  _).map Prod.fst` given the stage model's run (`hp`) and the writer's acceptance of the stage prover's output (`hEnc`);
  `stepTF`, **`stateFromTF`**, **`stateFromTF_run`** (`= traceStateFromRC lr` when every step before `c` runs to
  `planStepR lr`'s state), `outC_not_mem_takeWhile`, `takeWhile_ordered` (only IN-C and blocks precede an active cursor,
  so the OUT-C step is never modelled).
* `TagFreeTraceJ` (deployed): `emitInJTF` / `emitBlkJTF` on the privacy lane's `QLInC.incStageOC` /
  `QLBlock.blockStageOC`; `emitInJTF_runC` / `emitBlkJTF_runC` at a GENERIC configuration `C` and plan
  `planRC lr {C with H := liftH G}` (a concrete `C` in the unifier timed out at whnf: keep `C` abstract and rewrite the
  plan with `shieldPlanRC_instG`); `emitInJTF_run` / `emitBlkJTF_run` at `instG P0 G = {P0 with H := liftH G}` with
  the writer premises discharged by `InCoverGCRJ.in_encode_contradictR` (data `HonestInDataR`) and
  `BlkCoverRJ.blk_encode_contradictR` (no premise); **`stateAtJTF`** / **`stateAtJTF_run`**: `(stateAtJTF lo
  (shieldConfigR lr P0) (shieldBad P0) lvTok s t0 c).run G = traceStateAtRC lr (instG P0 G) s t0 c` at every active
  cursor. The model is oracle-free (configuration `shieldConfigR lr P0`).
* `TagFreeStateSJ` (at S's objects): **`stateAtS`** (plane tree `planeTreeOC`, start `clsStartOC`, token tree
  `tableTreeOC lrV2OC`, then `stateAtJTF` at `instS cfg stmt` and `sampleD`), `dSampleS_eq`, **`stateAtS_run`**:
  `(stateAtS .. cs c).run G = traceStateAtRC lrV2 (dInstS ..) (dSampleS ..) (dT0R .. (dStmtS ..)) c` — S's instance,
  sample and start transcript, the objects of `deployedCtxSR`; premise only `honestInDataR_S` (discharged).
* Hazard (new): `rw [shieldConfigR_withH]` without explicit arguments rewrote `shieldConfigR lr P0` itself (eta matches
  `P0` against `{?P with H := ?h}`); pass `shieldConfigR_withH lr P0 (liftH G)`.
* Hazard (new): rewriting `shieldConfigR lr (instG ..)` inside `in_encode_contradictR`'s TYPE fails (motive not type
  correct: `inSlot`'s type depends on the configuration); apply it unchanged and rewrite the goal's plan instead.

### Item 2, first piece: the opening computations' counter discipline (gate sj8-g108)

sj8-g108 PASSED (1,838 source modules, AXIOMS OK 1,754 / 58,091, NONVACUITY OK 1,021; zk_sj8-g108.out SHA-256
`63ab846c50d695fe…`): `2aa832d49` + root `b0ff03e46`; `git diff` empty.

* `FreshTreeJ`: `logBelow_ocMap`; `logBelow_levelUpOC`, **`logBelow_treeLevelsOC`** (a Merkle climb asks only node
  queries); **`logBelow_tableTreeOC`** (`tableTreeOC lrV2OC`: below every counter under a key other than the tag's
  leaf and node keys); **`logBelow_planeTreeOC`** (the input plane); `opSq_clsHdrOf` (the header is eight absorbs),
  `clsStartOC_counter` (the start ends at counter `0`), **`logBelow_clsStartOC`** (below every counter under every key
  when the start message is not 47 bytes: the domain pin). These cover the three steps of `stateAtS` before the trace.

### Twin-line count

| Session | Files | Lines | Running total |
|---|---|---|---|
| 41 | `TagFreeStepJ` (248), `TagFreeTraceJ` (204), `TagFreeStateSJ` (114), `FreshTreeJ` (163) | 729 freshness | 1,158 freshness (with `FreshLogJ`, 429, s40) |

### What remains for "J8 COMPLETENESS DONE" (estimate unchanged: 5,500-9,500 lines)

1. **Item 2 (rest)**: `LogBelow` with counter bookkeeping for the trace prefix. Needed, in order:
   (a) a composition invariant for state-returning steps: `LogBelow k (end counter)`, end counter `≥` start counter,
   no wrap (from the query budget; the start counter is `0`, `clsStartOC_counter`); (b) `startOC` (the joint source
   commitment `jointCommitOC`: keys `towerTags` / joint key, key-separated by the new pin); (c) `enterTF` (absorbs:
   `logBelow_jOpsOC`); (d) the IN-C stage model `incStageOC` (trees: `logBelow_tableTreeOC`; head absorbs and draws:
   `logBelow_jOpsOC`, `logBelow_jcChVecOC`; the slot loop `proveLoopOC` / `jcStSlotsLoopOC`; the openings `openMAHOC`,
   `checkTokenEpOC`, `pcsStoredOC`, `pcsAtOC`: each prover fork must end at a counter no later than the verifier re-run
   that follows it on the run transcript, else FINDING); (e) the block stage model `blockStageOC` (`nwCommitAOC` /
   `nwCommitHOC`, the slot loop, `maskProveOC` then `maskFieldOC` (fork, then re-run from the same transcript),
   `towerOpenOC` / `towerStepOC` (`K_open`)); (f) `stateFromTF` composition.
2. **The pins structure** (`JFreshPinsS`: `(startMsg cfg.domain).length ≠ 47`; `KeySep cfg.P₀.stageTag cfg.key`;
   the run key differs from the tower-tag keys, `K_open` and `K_joint`), next to `JConfigPinsS`, shown at
   `jDeployedConfigS admRunS` (`jDeployedConfigS_dom`, `jDeployedConfigS_keySep`, `ForestJT.keyJ_ne`). Fix the exact key
   list when (b) and (e) name the keys their models ask.
3. **Item 3**: per-family site models from `stateAtS` (IN-C kinds 0-5 and its 9 collision sites, block kinds 2-6, OUT-C
   kinds 0-5 and its 130 collision sites): the prefix of the cursor's stage up to the site (slot cursor
   `proveSlotCursor`, the head `jIncSlotHead`, the opening checks `inCheckATrR` / `inCheckHTrR` / `inCheckEpTrR`), with
   `hrun` (through `stateAtS_run`) and `hlog`. Checked so far: the IN-C kind-0/1 sites read only the verifier re-run
   transcripts (`afterM`, `afterA`, `afterH`) after each prover fork, so no site context visibly asks its own point; this
   depends on 1(d).
4. **Item 4**: restate `jDeployedSV_completeJ` with `JDeployedSqueezeFreshSR` discharged and the pins satisfied at
   `admRunS`; classified premise list; satisfiability; non-trivial NV.

### Plan (after session 41)

1. Items 2 (rest), 2-pins, 3, 4 above, in order. "J8 COMPLETENESS DONE" is not posted.

- Session 41: `91e24c9d4` + `3120ba432` (sj8-g106); `2af505824` + `cd9e92375` (sj8-g107); `2aa832d49` + `b0ff03e46` (sj8-g108).

## Session 42

Rulings in force (coordinator, 2026-12-08): as in session 41 (discharge `JDeployedSqueezeFreshSR` through
`FreshLogJ.squeezeFreshSR_of_log`; the domain pin and the run-key separation from the tag keys, `K_open` and `K_joint`
are public configuration facts, next to `JConfigPinsS`; completeness `≤ 2^-40`). Main line merged at start (already up
to date). Disk about 339 GiB free.

### Item 2 (a), (b), (c), (f): the composition invariant and the state walk (gate sj8-g109)

sj8-g109 PASSED (1,840 source modules, AXIOMS OK 1,756 / 58,151, NONVACUITY OK 1,023; zk_sj8-g109.out SHA-256
`f43347b3d425506e…`): `e31d26975` + root `0dc6c1758`; `git diff` empty.

* `FreshStepJ`: **`Disc k G n e ctr A`** (from counter `n`, every counter `m` the result names (`ctr`, `none` on a
  refusal) has `n + e ≤ m ≤ n + |log|` and the log below `m` under `k`, provided `n + |log| < 2^64`) and the exact form
  **`DiscX k G n d ctr A`** (`m = n + d`, `d ≤ |log|`). The no-wrap proviso is discharged at the end from a query
  budget (`OC.Bounded` + `OC.length_queries_le`; every squeeze is a query at `47 ≤ L`), so no counter bound per model
  is needed. Composition: `disc_bind(T)`, `discX_bind(T)`, `disc_obind`, `disc_ebind`, `discX_ebind`, free prefixes
  (`disc_bind_free`, `discX_bind_free`: trees, other keys), forks (`disc_fork`, `disc_ebind_fork`). Primitives at
  `47 ≤ L`: `discX_jOpsOC`, `discX_jcAbOC`, `discX_jcSqOC`, `discX_jcChVecOC`, `discX_jcIdxLoopOC`,
  `discX_jcChIdxOC` (`TailRep.idxSq`). **Bridge** from the soundness side's replay representations:
  `discX_of_repP` (`SrcSkip.RepP`) and `discX_of_repPK` (`TailKs.RepPK`, `k ∈ Ks`): advance `opSq ops`.
* `FreshStartJ`: `logBelow_treeOC`, `logBelow_jointCommitOC` (tower tags' keys `≠ k`), `discX_startOC` (the start keeps
  its transcript), `discX_enterTF` (two absorbs), `disc_post`, `disc_emitInTF`, `disc_emitBlkTF`, `disc_stepTF`,
  `disc_stateFromTF`, `disc_stateAtJTF`, and **`disc_stateAtS`**: `Disc k G 0 0 (oC tcS) (stateAtS .. cs c)` at every
  oracle, coins and cursor, given the domain pin `(startMsg cfg.domain).length ≠ 47`, the plane / stage / tower tags'
  leaf and node keys `≠ k` (stated for every statement root `x`, at `instS cfg ⟨cfg.hdr, x, v⟩`), and the two OPEN
  stage hypotheses `hin` (IN-C stage `incStageOC` disciplined from its start transcript to its ending, every sample)
  and `hblk` (block stage `blockStageOC`).

### Item 2 (d), first part: the slot loops (gate sj8-g110)

sj8-g110 PASSED (1,841 source modules, AXIOMS OK 1,757 / 58,193, NONVACUITY OK 1,024; zk_sj8-g110.out SHA-256
`3552a628ec39b8cd…`): `6456c4a09` + root `0000856ac`; `git diff` empty.

* `FreshSlotJ`: `discX_err`, `discX_post`, `discX_fork`, **`discX_side`** (a side replay from an earlier transcript,
  ending no later than the current one), `discX_d_of_ok`, `opSq_append`, `opSq_scOps`, `allRet_run`; `slotSq P s =
  draws + 1 + slotN P s`, `loopSq`; prover: `discX_scProveOC`, `discX_scChalOC`, **`discX_slotProveOC`** (the
  challenge re-derivation is a side replay), **`discX_jStSlotProveOC`** (the routing draws are a fork),
  `discX_ownedSlotOC`, `discX_advanceOC`, **`discX_proveLoopOC`** (`loopSq P elog m s`); verifier:
  `discX_jcScVerifyOC` (acceptance fixes the round count), `jcJStSlotStepX_okD`, **`discX_jcStSlotStepOC`**,
  **`discX_jcStSlotsLoopOC`** (`loopSq` over the slot list's length). So the IN-C and block prover slot loops (forks)
  and the verifier re-runs from the same `tH` end at the SAME counter when the prover produced as many slots as the
  verifier reads (`sr.1.length = ns`: the privacy lane's `ebind_bounded_dep` already uses this).

### Fork check (brief item 2): no FINDING

Every prover fork in the IN-C and block stages replays the run-key operations of the verifier re-run that follows it
from the same transcript, so its end counter equals (or is below) the re-run's:
* slot loop (IN-C `proveLoopOC` from `tH` vs `jcStSlotsLoopOC` from `tH`; block the same with `blockSlotsOC`): equal,
  gated above;
* mask (`maskProveOC` vs `maskFieldOC`/`maskVerifyOC` from the same `st.tr`): one squeeze, `2S + 2` draws, the index
  loop (`idxSq mQ mQ`) on both sides (the verifier's Merkle checks are under the stage tag's keys);
* `checkOpeningOC` (a verifier check whose transcript is dropped: `Σ counts + g.rows`) and `pcsStoredOC`
  (`pcsProveOC`: `rhosBd T.rows.length (pGroups ..) + idxSq nQ nQ`) vs `pcsAtOC` (`pcsVerifyOC`: `rhosBd rows
  (groupZclaims ..) + idxSq nQ nQ`): equal when the group counts agree (`HonestShieldZKProg.
  openingGroupsAt_counts_eq_groupZclaims`, needs nonempty claim parts) and the table has `rows` rows (to be shown at
  S, or read off the verifier's acceptance);
* `checkTokenEpOC` then `pcsStoredOC` then `pcsAtOC` on the token table: the same pattern;
* block tower: `produceBlockTowerOC` (prover, from `afterMask`) runs `jcBindBlockOC` and, at its end, the verifier
  `towerVerifyOC` itself; `towerStepOC` re-runs `towerVerifyOC` from `afterMask`: identical run-key operations; the
  rest is under `K_open` and the tower tags' keys.
Caveat: the equalities for the PCS forks are not yet proved (they are the next piece); if the table-row equality
fails at S the fork is longer than the re-run, which would be a FINDING.

### Twin-line count

| Session | Files | Lines | Running total |
|---|---|---|---|
| 42 | `FreshStepJ` (441), `FreshStartJ` (299), `FreshSlotJ` (449) | 1,189 freshness | 2,347 freshness |

### What remains for "J8 COMPLETENESS DONE" (estimate: 4,500-8,500 lines)

1. **Item 2 (d) rest, IN-C stage** (`hin` of `disc_stateAtS`), file `FreshOpenJ` then `FreshIncJ`:
   * a third notion for checks whose result carries no transcript (`checkOpeningOC`, `checkTokenEpOC`: `Except String
     Unit`): `DiscL k G n d ok A := ok (A.run G) → n + |log| < 2^64 → LogBelow k (n + d) G A`, with an ebind-fork
     lemma (`DiscL` fork, continuation `Disc` from the same `n` with `e ≥ d`) and `DiscX → DiscL`;
   * exact pieces: `discX_rhosOC` (`rhosBd`), `discX_absorbVecsOC` (via an `ocFoldl` lemma), `discX_pcsProveOC`
     (`idxD n b := if isPow2 b then idxSq n n else 0`), `discX_maskProveOC`, `discX_groupDrawsOC`, `discX_gdFoldOC`,
     `discL_openingChallengesOC`, `discL_checkTokenEpOC`;
   * verifier pieces with Merkle checks free under the stage tag's keys: `colsCheckOC`, `mColsOC` (`lrV2OC` leaf
     queries `tag.leaf`, `jcFoldPathOC` node queries `tag.node`), then `disc(X)_pcsVerifyOC`, `pcsAtOC`,
     `maskVerifyOC`, `maskFieldOC`;
   * the PCS fork equalities (group counts, table rows at S);
   * `openMAHOC`, then `incStageOC` (forks: slot loop with `sr.1.length = ns`).
2. **Item 2 (e), block stage** (`hblk`): `nwCommitAOC` / `nwCommitHOC` (trees: free), `jOpsOC` heads, three squeezes,
   slot loop fork (gated pieces), `blockSlotsOC`, mask fork, `towerOpenOC` fork vs `towerStepOC` (`towerVerifyOC`:
   look for a `TailKs.RepPK` of it, `TailRep.repPK_tower`, `repPK_chain`; else prove `RepPK {run key}`), then
   `blockStageOC`.
3. **The pins structure** (`JFreshPinsS`): `(startMsg cfg.domain).length ≠ 47`; the run key differs from the plane tag's,
   the stage tag's and the tower tags' leaf and node keys, `K_open` and `K_joint` (the key list `disc_stateAtS`
   already names, plus the block towers'), shown at `jDeployedConfigS admRunS`.
4. **Item 3**: per-site models (the cursor's stage prefix up to the site, built from the same pieces; the prover is run
   slot by slot, interleaved with the verifier, so no slot fork passes a site inside the loop), `hrun`
   (`stateAtS_run`), `hlog` (`disc_stateAtS` + the prefix's `Disc` + the budget `|log| < 2^64` from the pieces'
   `Bounded` lemmas).
5. **Item 4**: restate `jDeployedSV_completeJ`; classified premises; satisfiability at `admRunS`; NV.

### Plan (after session 42)

1. Items 1-5 above, in order. "J8 COMPLETENESS DONE" is not posted.

- Session 42: `e31d26975` + `0dc6c1758` (sj8-g109); `6456c4a09` + `0000856ac` (sj8-g110).

## Session 43

Rulings in force (coordinator, 2026-12-08): as in session 42 (discharge `JDeployedSqueezeFreshSR` through
`FreshLogJ.squeezeFreshSR_of_log`; the domain pin and the run-key separation from the plane, stage, tower and joint tag
keys, `K_open` and `K_joint` are public configuration facts; completeness `≤ 2^-40`). Main line merged at start
(already up to date). Disk about 338 GiB free.

### Item 1 (brief): the IN-C stage premise `hin` DISCHARGED at S (gate sj8-g111)

sj8-g111 PASSED (1,844 source modules, AXIOMS OK 1,760 / 58,252, NONVACUITY OK 1,027; zk_sj8-g111.out SHA-256
`3d291e11308bf984…`): `56fea9e28` + root `82445b741`; `git diff` empty.

* `FreshOpenJ` (generic): **`DiscU k G n d ok A`** (upper discipline: on a result meeting `ok`, the log is below
  `n + d`; for prover forks whose transcript is dropped and which need not advance exactly), `okEJ`, `discU_bindT`,
  `discU_ebindX`, `discU_bind_ret`, forks **`disc_forkU`**, **`disc_ebind_forkU`**; `discU_jcChIdxOC` (the index draw
  is below `idxSq n n` whether it accepts or not); **`discX_rhosOC`** (`rhosBd`), `discX_absorbVecsOC`,
  **`discU_pcsProveOC`**, **`discU_pcsStoredOC`** (`rhosBd T.rows.length (pGroups ..) + idxSq nQ nQ`); the Merkle reads
  are free under the tag's keys (`logBelow_jcHOC_key`, `logBelow_jcFoldPathOC`, `logBelow_colsCheckOC`; the leaf rule
  stays generic: premise `hlo` on `lo.oc tag`); **`discX_pcsVerifyOC`**, **`discX_pcsAtOC`** (exactly `rhosBd rows
  (groupZclaims ..) + idxSq q q` on acceptance); `discX_groupDrawsOC`, `discX_gdFoldOC`, `discU_openingChallengesOC`,
  **`discU_checkOpeningOC`** (below `Σ` group sizes `+ rows`, the sizes counted by `groupZclaims` at ANY row count:
  `HonestShield.openingGroupsAt_counts_eq_groupZclaims` with the audit's nonempty parts), **`discU_checkTokenEpOC`**
  (`1 + data + 5`).
* `FreshIncJ` (generic): `one_le_idxSq`, `stored_eq` (the prover's group list IS the verifier's when the table has the
  verifier's rows and the shape its message log); the mask: `logBelow_mColsOC`, **`discX_maskVerifyOC`**,
  **`discX_maskFieldOC`** (`1 + (2·S + 2) + idxSq mQ mQ`), **`discU_maskProveOC`**; **`disc_openMAHOC`** (mask fork
  vs mask check, then per commitment: dropped check, dropped prover opening, PCS check, all from the SAME transcript);
  **`disc_incStageOC`**: the whole IN-C stage model disciplined from its start transcript to its end, given the
  stage tag's keys `≠ k`, `lay.ns ≤ 4`, the `A`/`H`/token tables at the verifier's row counts, `blk.checks = q`,
  `ed.checks = eq`, `0 < eq`, `epDataRows + 5 ≤ epRows`. The prover slot loop is an exact fork re-run by the
  verifier's loop over the SAME slot count (`QLBlockB.proveLoopOC_len`).
* `FreshIncSJ` (at S): `incCfgR_facts` (at `shieldConfigR lrV2 P` for EVERY instance: `ns = 4 ≤ 4`, `aRows = 41`,
  `hRows = 76`, `epRows = 6`, checks `256`, `1 + 5 ≤ 6`), `fromAdm_rows` (the honest sample's `A`, `H`, token tables
  have `41`, `76`, `6` rows), `disc_incStageR`, `disc_incStageS` (S's configuration and S's honest sample `sampleD`),
  **`disc_stateAtS_in`**: `disc_stateAtS` with `hin` DISCHARGED; `hblk` is now asked only at the honest sample.

**Table-row check (brief): no FINDING.** The PCS fork equalities hold at S: `A` 41 = 41, `H` 76 = 76, token 6 = 6
rows; message logs equal by definition (`lay.logN = pub.lt`); query counts 256 = 256; the mask's slot counts 4 = 4
(IN-C) and 23 = 23 (block).

**Correction to `FreshStartJ.disc_stateAtS` (session 42; not a protocol finding).** Its premise `hin` quantified over
EVERY sample; that premise is false in general (a malformed sample whose table has more rows than the verifier reads
makes the prover's dropped opening draw more challenges than the verifier's re-run, and an all-zero table passes the
column checks), so it could never be discharged as typed. `disc_stateAtS_in` replaces it with the honest sample only.
The gated `disc_stateAtS` is left as is (unused from now on); `hblk` gets the same restriction.

### Interfaces published (gated sj8-g111)

* `ZK60.Lib.SegmentRun.JHonest.FreshIncSJ.disc_stateAtS_in` (file `JHonest/FreshIncSJ.lean`): the tag-free state at
  S's objects is `Disc k G 0 0` at every oracle, coins and cursor, given the domain pin, the plane / stage / tower tag
  keys `≠ k`, and `hblk` at the honest sample.
* `ZK60.Lib.SegmentRun.JHonest.FreshIncJ.disc_incStageOC` (generic IN-C stage discipline).

### Item 2 (block stage `hblk`), piece 3: the block verifier's slot loop (gate sj8-g112)

sj8-g112 PASSED (1,845 source modules, AXIOMS OK 1,761 / 58,261, NONVACUITY OK 1,028; zk_sj8-g112.out SHA-256
`3a6526c97d1e984a…`): `e92e6fb18` + root `3b00f8060`; `git diff` empty.

* `FreshBlkSlotJ`: `atLog_self` (`atLog P P.endpointLogN = P`, structure eta), `slotSq_atLog_self`,
  **`discX_jcSlotStepOC`** (one BLOCK verifier slot, `SrcRep.jcSlotStepOC`, advances exactly `slotSq P s`, through
  `SrcSkip.jcJSlotStepX_okD`), **`discX_jcSlotsLoopOC`** (`loopSq P (fun _ => P.endpointLogN)` over the slot list's
  length: the prover's own `loopSq`), **`discX_blockSlotsOC`** (the stage's wrapper `QLBlock.blockSlotsOC`); for the
  tower: **`logBelow_of_repPK`** (a `TailKs.RepPK Ks` replay from a transcript whose key is not `k`, `k ∈ Ks`, asks no
  squeeze under `k`, whatever it returns: from `pfx` and `jOpsOC_allQ_key`).
* Piece 3's FINDING candidate is CLEARED: the prover reads `atLog P P.endpointLogN`, which is `P`.
* Piece 5's draw-count check is CLEARED: `openingInput` returns `csA.map value` and `hs.map value ++ [0]`, exactly the
  values `towerStepOC` passes; `towerOpenOC` refuses unless the claims' values equal them; and the prover's inner
  `towerVerifyOC` (end of `produceBlockTowerOC`) runs on the SAME inputs and bytes as the verifier's `towerStepOC`, so
  its run-key queries are the verifier's.

### Item 2 (block stage `hblk`): remaining analysis

Pieces of `QLBlock.blockStageOC`, in order, with the route for each:
1. `preChecks` (pure), `nwCommitAOC` / `nwCommitHOC` (`QLCommit.commitAOC` = `commitSourceOC`, `commitHOC` =
   `commitRowsWithOC` under the tower tags: free by the gated `FreshStartJ.logBelow_commitRowsWithOC` and the
   `commitSourceOC` case of `logBelow_jointCommitOC`), the mask tree (stage tag: free).
2. `jOpsOC (jRootOpsA ..)`, three squeezes, `jOpsOC (jRootOpsH ..)`: exact (`discX_jOpsOC`, `discX_jcSqOC`).
3. Slot loop fork: DONE (sj8-g112): prover `discX_proveLoopOC` vs verifier `discX_blockSlotsOC`, same `loopSq`.
4. Mask: `maskProveOC .. 23` vs `maskFieldOC .. 23` (gated pieces apply, `23 ≤ 23`); `pathsDepth` pure.
5. Tower fork: `towerOpenOC` (prover, `produceBlockTowerOC` from `afterMask`) vs `towerStepOC` (`towerVerifyOC` from
   `afterMask`). Run-key operations on `afterMask` (key `k`): `jcBindBlockOC`'s four absorbs and `va.length +
   vh.length` field draws, then (verifier) `absTermOC` absorbs; the prover's own inner `towerVerifyOC` is the same
   computation. Everything else is under `K_open`-rooted transcripts and the tower tags' keys. Route: the soundness
   side's `TailRep.repPK_tower` / `repPK_first` / `repPK_chain` with `Ks := {some kOpen, k}` (needs `KeySep (tags r)`
   for both keys: the tower-tag pin), then `logBelow_of_repPK` (gated sj8-g112). The prover-only
   pieces (`proveMaskedFoldOC`, `commitSourceOC`, `proveSuffixOC`, `firstEncodeOC`, `blockStartOC`) have no `RepPK`
   yet: each needs a key lemma (all queries under `K_open`-rooted transcripts or tag keys). The draw counts agree
   (checked above).
6. `blockStageOC` assembly as `disc_incStageOC`; then `disc_blockStageS` at S's honest sample (block tables:
   `blkU1TA_rows_len` 2504, `blkU1TH_rows_len` 2606 if any PCS fork appears; the tower opens no PCS) and
   `disc_stateAtS_full` with both stage premises discharged.

### Twin-line count

| Session | Files | Lines | Running total |
|---|---|---|---|
| 43 | `FreshOpenJ` (456), `FreshIncJ` (334), `FreshIncSJ` (179), `FreshBlkSlotJ` (185) | 1,154 freshness | 3,501 freshness |

### What remains for "J8 COMPLETENESS DONE" (estimate: 3,600-7,300 lines)

1. **Item 2 (e), block stage** (`hblk` of `disc_stateAtS_in`): pieces 1-6 above; the tower (piece 5) is the largest.
2. **The pins structure** (`JFreshPinsS`): `(startMsg cfg.domain).length ≠ 47`; the run key differs from the plane
   tag's, the stage tag's and the tower tags' leaf and node keys, `K_open` and `K_joint`; shown at
   `jDeployedConfigS admRunS`. `disc_stateAtS_in` names: plane tag leaf/node, stage tag leaf/node, tower tags
   leaf/node; the block stage will add `K_open` (and `K_joint` only if the joint commitment's transcript appears).
3. **Item 3**: per-site models (`hrun` via `stateAtS_run`, `hlog` via `disc_stateAtS_in` + the prefix's `Disc` + the
   query budget).
4. **Item 4**: restate `jDeployedSV_completeJ`; classified premises; satisfiability at `admRunS`; NV.

### Plan (after session 43)

1. Items 1-4 above, in order. "J8 COMPLETENESS DONE" is not posted.

- Session 43: `56fea9e28` + `82445b741` (sj8-g111); `e92e6fb18` + `3b00f8060` (sj8-g112).

## Session 44

Rulings in force (coordinator, 2026-12-08): as in session 43 (discharge `JDeployedSqueezeFreshSR` through
`FreshLogJ.squeezeFreshSR_of_log`; the domain pin and the run-key separation from the plane, stage, tower and joint tag
keys, `K_open` and `K_joint` are public configuration facts; completeness `≤ 2^-40`). Coordinator message (about
15:41Z): reuse the reduction lane's key-separation statement for the pins. Main line merged at start (already up to
date).

### Item 1 (brief): the block stage premise `hblk` DISCHARGED (gate sj8-g113)

sj8-g113 PASSED (1,849 source modules, AXIOMS OK 1,765 / 58,358, NONVACUITY OK 1,032; zk_sj8-g113.out SHA-256
`9859b17222dc6a66…`): `ce33038c3` + root `072c14fd4`; `git diff` empty.

* `FreshKeyJ` (generic): **`KO k G Q x`** (no squeeze under `k` at `G`, and `Q` of the value), `OQJ`, composition
  (`ko_bind`, `ko_obind`, `ko_jcOBind`, `ko_jcOGuard`), `ko_allQ` (keys of a set excluding `k`), `ko_of_repP` (a
  `SrcSkip.RepP` replay from a transcript keyed outside `k` keeps its key); primitives keeping the key (`ko_jOpsOC`,
  `ko_jcAbOC`, `ko_jcSqOC`, `ko_jcChFp2OC`, `ko_jcDrawFieldOC`, `ko_jcAdvanceOC`, `ko_jcFoldRoundsOC`, `ko_jcChIdxOC`,
  `ko_jcDrawsOC`, `ko_jcNewOC`, `ko_jcFirstT0OC`, `ko_jcContextOC`); Merkle checks at the roles' tag keys
  (`authOC_keysQ`, `oldColsOC_keysQ`, `laterColsOC_keysQ`, `baseColsOC_keysQ`, leaf rule generic: `hlo` in the
  `KeyTailS.firstDecodeOC_keysQ` form); the verifier's rungs under `some K_open`: **`ko_firstBlockReplayOC`**,
  **`ko_replayOC`**, `ko_verifyBaseOC`, **`ko_laterChainOC`**.
* `FreshKeyPJ` (prover-only parts, D109 leaf for the commitments): `ko_makeRoundOC`, `ko_makeRoundsOC`,
  `ko_replayFoldOC`, **`ko_proveMaskedFoldOC`** (generic in its start), **`ko_blockStartOC`**, `ko_laterStartOC`,
  `ko_commitSourceOC`, `ko_afterSwitchOC`, **`ko_proveLaterOC`**, `ko_proveBaseLineOC`, **`ko_proveSuffixOC`**,
  `packOCR_keysQ`, **`ko_firstEncodeOC`**, **`ko_decTowerOC`**.
* `FreshTowerJ`: DiscU / DiscX composition (`discU_bind_ko`, `discU_obind_ko`, `discU_jcOBind_ko`, `discU_obindX`,
  `discU_shift`, `discX_jcOBind_free`, `discX_jcOBind`, `discU_of_repP`); the bind on the run transcript
  **`discX_jcBindBlockOC`** (exactly `|va| + |vh|`) and **`discU_jcBindBlockOC`** (below it, whatever it returns);
  **`discX_towerVerifyOC`**, **`discU_towerVerifyOC`**, **`discU_produceBlockTowerOC`** (the prover's own bind and its
  inner verifier re-run from the SAME outer transcript draw the same; all else under `some K_open` and tag keys);
  **`discU_towerOpenOC`** (below `|va| + |vh|`), **`discX_towerStepOC`** (exactly `|csA| + |csH|`),
  `openingInput_lenJ` (the opening input's value lists have `|csA| + |csH|` entries), `splitLast_len`.
* `FreshBlkJ`: **`disc_blockStageOC`** (the block stage model disciplined from its start transcript to its ending, at
  EVERY sample, when the stage tag's leaf and node keys, the tower tags' keys and `some K_open` differ from `k`);
  `disc_blockStageS` (S's configuration and honest sample); **`disc_stateAtS_full`**: the tag-free state at S's
  objects is `Disc k G 0 0` at every oracle, coins and cursor with BOTH stage premises discharged; remaining premises:
  the domain pin and the key separations (item 2).

**Tower fork check: no FINDING.** The prover's tower draws `|claims.a| + |claims.h|` on the run transcript (its bind
and its inner verifier re-run, both from `afterMask`); the opener refuses unless the claims' values are `va`, `vh`; the
opening input's lists have `|csA| + |csH|` entries, which is what the verifier's step draws (`splitLast` keeps all but
the balance, then `++ [0]`).

Hazards met (for the rules file): (1) a closing proof `oq_some hr` where the goal's triple `(r.1, sum.add (r.1.mul t),
r.2)` met `r.2` under the same head `Prod.snd` hit KERNEL deep recursion (about 21 GiB): the kernel compared `r` with
the triple by eta and unfolded the `Fp2` arithmetic; fix: state the post-condition through `P r.2.2` with `P` a
transcript predicate (`oq_triple`); (2) `cases ha` on `some X = some a` with `X` a big tuple timed out at whnf; use
`Option.some.inj` rewriting; (3) `disc_bindT` / `disc_bind_free` substitute the run (`A.run G`) into every later goal;
after three nested squeezes the slot fork's elaboration timed out at whnf; use the variable forms `disc_bindV` /
`disc_bind_freeV` (continuation at every value); (4) `QLBlock` uses `OwnedBlock`'s private `liftLocal`, not
`OwnedEndpoints`' (`FreshIncJ.liftLocalJ_ok` does not apply; `liftLocalB_ok`, `eC_liftLocalB`).

### Interfaces published (gated sj8-g113)

* `ZK60.Lib.SegmentRun.JHonest.FreshBlkJ.disc_blockStageOC` (file `JHonest/FreshBlkJ.lean`).
* `ZK60.Lib.SegmentRun.JHonest.FreshBlkJ.disc_stateAtS_full` (file `JHonest/FreshBlkJ.lean`).
* `ZK60.Lib.SegmentRun.JHonest.FreshKeyJ.KO` and the rung lemmas (file `JHonest/FreshKeyJ.lean`).

### Item 2 (brief): the pins structure (gate sj8-g114)

sj8-g114 PASSED (1,850 source modules, AXIOMS OK 1,766 / 58,375, NONVACUITY OK 1,033; zk_sj8-g114.out SHA-256
`123529aa7d21faea…`): `e5906f3d5` + root `bfeb393c1`; `git diff` empty.

* `FreshPinsJ`: **`JFreshPinsS cfg v k`** (fields: `domain` `(startMsg cfg.domain).length ≠ 47`; the input plane tag's
  leaf and node keys; the stage tag's leaf and node keys and the tower tags' keys (`RoleK`, so column keys too) and
  `some K_open` at `shieldConfigR lrV2 (instS cfg ⟨cfg.hdr, x, v⟩)` for every statement root `x`; all `≠ k`);
  **`jFreshPinsS_of`**: at every `cfg : JDeployedConfigS` and `k := cfg.key` every KEY field HOLDS (from `cfg.hkeys`
  through the gated `FarDepSJ.keySepS` and `KeyTailS.twK_ne_key`); only the domain pin is a premise (an accepted
  public pin); **`disc_stateAtS_pins`**, **`disc_stateAtS_key`** (at `cfg.key`, only the domain pin remains).
* `K_joint` is not in the list: the state's model asks the joint commitment only as tree queries under the tower tags'
  keys (`FreshStartJ.logBelow_jointCommitOC`); no joint transcript appears.
* Coordinator message (reuse the reduction lane's key separation): the reduction lane's `NoTrJk.keySepJS` separates the
  tags from the JOINT key `some cfg.P0.jointKey`; J8 needs the RUN key `cfg.key`, for which the gated
  `FarDepSJ.keySepS` and `KeyTailS.twK_ne_key` already exist (statement-free, from `cfg.hkeys`); no key separation is
  proved again here.

### Twin-line count

| Session | Files | Lines | Running total |
|---|---|---|---|
| 44 | `FreshKeyJ` (368), `FreshKeyPJ` (265), `FreshTowerJ` (429), `FreshBlkJ` (279), `FreshPinsJ` (124) | 1,465 freshness | 4,966 freshness |

### What remains for "J8 COMPLETENESS DONE"

1. **Item 3, per-site models** (`M c kind idx cs` for `FreshLogJ.squeezeFreshSR_of_log`): for each cursor (`inC`, `block k`,
   `outC`), site kind and index, a query model whose run is `deployedCtxSR` (`hrun`: `siteCR lrV2 P t0 c kind idx`'s
   `trOf`/`prevOf` at the run's state, through `stateAtS_run`) and whose log is below the site transcript's counter
   (`hlog`: `disc_stateAtS_key` for the prefix up to the cursor, then the stage prefix up to the site, from the same
   pieces: slot loop prefixes `discX_proveLoopOC`/`discX_jcStSlotsLoopOC` up to slot `s`, the mask, the openings, the
   tower; plus the query budget `|log| < 2^64` from the pieces' `Bounded` lemmas). Site counts: IN-C 3 / 39,321 / 4 /
   146 / 146 / 13 / 0, block 0 / 0 / 23 / 146 / 146 / 4 / 1, OUT-C (see `InstalledCover28.cursorSiteCounts`). The
   extractors `InCollRJ.inSiteCR`, `BlkSitesRJ.blkSiteAR`, `OutCollRJ.outSiteCR` name the sites; read their `trOf` first.
   Estimate 2,500-5,500 lines (the largest remaining piece).
2. **Item 4**: restate `jDeployedSV_completeJ` with `JDeployedSqueezeFreshSR` discharged (via
   `squeezeFreshSR_of_log` at `k := cfg.key`); classified final premise list (expected: the domain pin, the run's
   public validity facts, the coins' law); each shown satisfiable at `admRunS`; NV; then post "J8 COMPLETENESS DONE".

### Plan (after session 44)

1. Items 1-2 of "What remains", in order. "J8 COMPLETENESS DONE" is not posted.

- Session 44: `ce33038c3` + `072c14fd4` (sj8-g113); `e5906f3d5` + `bfeb393c1` (sj8-g114).

## Session 45

Rulings in force (coordinator, 2026-12-08): as in session 44. Main line merged at start (already up to date).

### Item 3 (brief), generic layer: per-site models from disciplined anchors (gate sj8-g115)

sj8-g115 PASSED (1,851 source modules; zk_sj8-g115.out SHA-256 `aeb5bb7c79bfd6f4…`): `30d8ac8d9` + root `a24c47eee`;
`git diff` empty.

* `SiteTailJ`: `pairE E s` (an extractor's transcript and bad digests); **`siteCtxOfCR_eq`** (the site context is
  `ctxOfTB` of `pairE`); **`squeezeFreshSR_of_disc`**: `JDeployedSqueezeFreshSR` (empty collision predicate) from
  per-site models `M c kind idx cs : OC (QB Lq) Dig (Option (Tr × Finset Dig))` with (hrun) run = `pairE (siteCR lrV2
  (dInstS ..) (dT0R ..) c kind idx) (dSampleS ..)` (S's actual objects), (hdisc) `Disc k G 0 0` on the reached
  counter, (hkey) site transcript key `= k`, (hbud) fewer than `2^64` queries (`len_lt_of_bounded`);
  **`anchorTail A step g`** (an anchor model naming a transcript and a value, then a guarded number of draws):
  `disc_anchorTail`, `anchorTail_run` (`drawTrAt`, the draws), `anchorTail_key` (`chalVec_keyJ`),
  `anchorTail_bounded`. Every site of the 28 cursors is an anchor followed by draws; one anchor model serves all its
  sites.

### Item 3 (brief): the run key and the walk's budget (gate sj8-g116)

sj8-g116 PASSED (1,853 source modules, NONVACUITY OK 1,036; zk_sj8-g116.out SHA-256 `7b8002f860ee4f97…`):
`af7500cdb` + root `b943ac510`; `git diff` empty.

* `SiteKeyJ`: `nextChainB`, **`reach_of_traceStateFromRC`**, **`reach_of_traceStateAtRC`** (every state
  `traceStateAtRC lr` names is `TraceReachableRC`: the converse of `traceStateAtRC_of_traceReachable`),
  **`traceStateAtRC_key`** (its transcript carries `t0.key`, through `CensusReadyRJ.stateReadyT_reachableRC`),
  **`stateKeyS`** (at S's objects the state's transcript key is `cfg.key` at every oracle, coins and cursor, when
  `cfg.key.isSome`: the public pin `JConfigPinsS.keySome`). Discharges the state half of `hkey`.
* `SiteStateJ`: `stateFromTF_bounded`, `enterTF_bounded`, `emitInTF_bounded`, `emitBlkTF_bounded`,
  **`stepJTF_bounded`** (config kept abstract; a concrete config in the unifier timed out at whnf, as the rules warn),
  `incSB_shield` (`≤ 104,952`), `blockSB_shield` (`≤ 9,368,081`), `stateBudgetS`, `stateBudgetS_lt`.

No FINDING. Hazard met: `List.Chain` / `List.chain_cons` are unknown in this Mathlib (renamed); a local Bool chain
`nextChainB` with `decide` works.

### Twin-line count

| Session | Files | Lines | Running total |
|---|---|---|---|
| 45 | `SiteTailJ` (250), `SiteKeyJ` (151), `SiteStateJ` (173) | 574 freshness | 5,540 freshness |

### What remains for "J8 COMPLETENESS DONE"

1. **`stateAtS_bounded`** (`stateAtS .. cs c` bounded by `stateBudgetS`): plane tree (`planeTreeOC_bounded`,
   `shdP_cin_depth`), `clsStartOC_bounded`, `tableTreeOC_bounded` (`QLJInst.jTokDepth`), `startOC_bounded`
   (`startB_shield`, `startB_const_eq`), the walk (`stateFromTF_bounded` with `stepJTF_bounded` at the honest sample's
   rows: prove the rows fact about `sampleD` first by `unfold sampleD; exact QLJInst.jRows ..`, as
   `QLTop.tailDOC_bounded` does; `orderedCursors.length = 28`). Then `siteAtS` := `anchorTail (obind (stateAtS .. c) F)
   step g` with disc (`disc_stateAtS_key` + `disc_obind` + `disc_anchorTail`), run (`stateAtS_run`), key (`stateKeyS`
   plus F's anchor keeping the state's key), bounded. Estimate 200-300 lines.
2. **Anchor models F per cursor** (the bulk): IN-C anchors from the entered state (`jBindOps`): head base
   (`QLInC.incHeadOps_run`, kind 5), slot cursors `inSlotCurR i` (kinds 2, 4), in-slot sumcheck points (kind 3),
   `afterM`/`afterA`/`afterH` (kinds 0, 1), collision extractors (`inCollAtR`); block anchors (`blkSiteAR`); OUT-C
   anchors (`outSiteCR`, from the OUT-C stage model `QLOutC`). Each needs run = the anchor function at
   `traceStateAtRC`, Disc from the state's counter (pieces exist in FreshIncJ/FreshOpenJ/FreshSlotJ/FreshTowerJ), key,
   Bounded. Check whether each `bad` reads `P.H` (the model's `g` must be oracle-free). Estimate 2,000-4,500 lines.
3. **Item 4** unchanged.

### Plan (after session 45)

1. "What remains" items 1-3 in order. "J8 COMPLETENESS DONE" is not posted.

- Session 45: `30d8ac8d9` + `a24c47eee` (sj8-g115); `af7500cdb` + `b943ac510` (sj8-g116).

## Session 46

Rulings in force (coordinator, 2026-12-08): discharge `JDeployedSqueezeFreshSR` via FreshLogJ; public pins are
configuration facts (`cfg.key.isSome` among them); completeness `≤ 2^-40`. Main line merged at start (already up to
date).

### Item 1 (brief): `siteAtS` (gate sj8-g117)

sj8-g117 PASSED (1,854 source modules, AXIOMS OK 1,770 / 58,445, NONVACUITY OK 1,037; zk_sj8-g117.out SHA-256
`8edb22888b272fda…`): `f05e45b2c` + root `5ec13058a`; `git diff` empty.

* `SiteAtJ`: **`stateAtSI_bounded`** (the tag-free state at S, behind the irreducible wrapper `stateAtSI`, asks at most `stateBudgetS = 267,350,277` queries: plane
  `2^11 + 2^11` through `QLTop.pPlaneOC` (the irreducible wrapper: `planeTreeOC_bounded` directly timed out at whnf),
  start `1 + 8`, token tree `2^11 + 2^11`, then `stateAtJTF_boundedS` at an abstract configuration with J's stage
  budgets and the honest rows `41 / 76 / 6` (`sampleD_rows`, through `QLJInst.jRows`, `jPinned`));
  `anchorS F cs c` (the plane tree only to name the statement root `x`, then the state, then `F cs x st`), `siteS`
  (an anchor then draws, `SiteTailJ.anchorTail`); **`anchorS_run`**, **`siteS_run`** (F at S's root `(dStmtS ..).inRoot`
  and the v2 run's state `traceStateAtRC lrV2` at S's objects), **`disc_anchorS`** / **`disc_siteS`** (from counter `0`
  at `cfg.key`, F disciplined from the state's counter at the run's state; only the domain pin),
  **`siteS_key`** (F keeps the state's key; `cfg.key.isSome` pin, `SiteKeyJ.stateKeyS`), **`siteS_budget`** (F and
  the draw count below `2^40`), `noneS` (sites whose extractor names nothing), `pairE_map`;
* **`SiteOkS c kind idx M`** (the four obligations of `SiteTailJ.squeezeFreshSR_of_disc` at the run key),
  **`squeezeFreshSR_of_siteOk`** (`JDeployedSqueezeFreshSR` from one model per site), `siteOk_noneS`,
  **`siteOk_siteS`**.

Hazard met: `planeTreeOC_bounded` and implicit `_` arguments for the sample (`sampleD ..`) send the unifier into whnf
of the honest sample (timeout / maximum recursion); use `QLTop.pPlaneOC` and pass configuration, `bad` and sample
explicitly.
Hazard met (for the rules file): an `OC.Bounded` fact about `TagFreeStateSJ.stateAtS` (or any model holding a `2^11`
leaf tree) cannot be matched against a goal, even an identical one: `apply` of the proved bound timed out at whnf, and
a hypothesis of that type made the declaration time out (`OC.Bounded` is recursive; the unifier unfolds it into the
trees). Fix: irreducible wrappers (`stateAtSI`, `anchorS`, `SiteInHeadJ.inBaseOC`), as the privacy lane's
`QLTop.pPlaneOC` / `pTraceOC`; and close the composed bound with `refine` holes (configuration, `bad`, sample taken
from the goal, never re-elaborated).

### Item 2 (brief), first anchor: the IN-C head base, kind 5 (gate sj8-g118)

sj8-g118 PASSED (1,855 source modules, AXIOMS OK 1,771 / 58,463, NONVACUITY OK 1,038; zk_sj8-g118.out SHA-256
`3eea9fd24d19e582…`): `a78e87f7d`; `git diff` empty; root `1218f4613` (import line only) builds at the next gate.

* `SiteInHeadJ`: `inBaseOC` (the `A` and `M` trees, then one replay of the bind and head absorbs from the state;
  irreducible), **`inBaseOC_run`** (at every `P0`, oracle-free configuration `shieldConfigR lrV2 P0` kept abstract: the
  head base `InSitesRJ.inHeadBaseTrR lrV2 (instG P0 G)`; closed by `algorithmsR_inc`, `rootOf_mask` and
  `dsimp only [incRoots, inEnteredState, slotCore, incShape]` before `rfl`: a bare `rfl` timed out unfolding
  `rootOfR`), **`disc_inBaseOC`** (absorbs only; stage tag keys `≠ k`), `inBaseOC_key`, `inBaseOC_bounded`
  (`inBaseB`: `A` tree depth `14`, mask depth `12`, `8` absorbs); `inBaseF` at S; `pairE_inAlpha`; **`inAlpha_run`**
  (the 15-draw prefix context equals the `(2 + idx)`-draw one, `challengeFp2Vec_getD_eq_squeeze`);
  **`inAlphaSiteOk`**: each of the 13 IN-C kind-5 sites has a model meeting `SiteOkS` (pins: domain, `cfg.key.isSome`).
* Bad-set check (brief): no FINDING. Every site's `bad` reads only its pre-context value and configuration fields:
  `incAlphaBadAt` (statement, embedding digest), `lineBad`, `{0}`, `{0, 1}`, the collision singleton,
  `blkAlphaBadJ` (statement), `outcAlphaChunkAt` (`γ`); `incAlphaBadAt_dInst` is `rfl` (no oracle).

### Twin-line count

| Session | Files | Lines | Running total |
|---|---|---|---|
| 46 | `SiteAtJ` (406), `SiteInHeadJ` (249) | 655 freshness | 6,195 freshness |

### What remains for "J8 COMPLETENESS DONE"

1. **Per-site models** via `SiteAtJ.siteOk_siteS` (anchor `F`: run, discipline from the state's counter, key, bound)
   or `siteOk_noneS` (extractor names nothing), then `squeezeFreshSR_of_siteOk`. Done: IN-C kind 5 (13 sites).
   Remaining, in order of reuse:
   * `noneS` sites (no model work, only `pairE .. = none` by unfolding): IN-C kind 1 indices `≥ 32781`, IN-C/block/OUT-C
     kind 4 indices past the nonzero lists, block kind 5 indices `1..3`, block kind 6, IN-C kind 6, block kinds 0/1;
   * the other two head anchors (same shape as `inBaseOC`): OUT-C kind 5 (`outHeadBaseTrR`: frame + `A` + `M`
     absorbs; mind the OUT-C `outcLay` hazard: generalize `V.lay`) and the block `α` site (`blkPreAR`: stage absorb +
     `jRootOpsA`, two draws; `QLBlock.jBga_sq`);
   * the slot-cursor anchor (`proveSlotCursor` to slot `i`, a prefix of `QLSlot.proveLoopOC`; FreshSlotJ's
     `discX_proveLoopOC` pieces): IN-C kinds 2, 4 and 3 (in-slot sumcheck points), block kinds 2, 3, 4, OUT-C kinds 2,
     3, 4, and the collision sites (`inCollAtR`, OUT-C twin);
   * the opening anchors (`inCheckATrR`, `inCheckHTrR`, `inCheckEpTrR`, OUT-C twins): mask prove + verify, PCS prove +
     verify (FreshIncJ/FreshOpenJ pieces), IN-C kinds 0, 1 (< 32772), OUT-C kinds 0, 1.
2. **Item 4** unchanged (restate `jDeployedSV_completeJ` with `hFresh` from `squeezeFreshSR_of_siteOk`; premise list,
   satisfiability at `jDeployedConfigS` / `admRunS`, NV, `≤ 2^-40`).

### Plan (after session 46)

1. "What remains" items 1-2 in order. "J8 COMPLETENESS DONE" is not posted.

- Session 46: `f05e45b2c` + `5ec13058a` (sj8-g117); `a78e87f7d` (sj8-g118) + root `1218f4613` (next gate).

## Session 47

Rulings in force (coordinator, 2026-12-08): discharge `JDeployedSqueezeFreshSR` via FreshLogJ; public pins are
configuration facts (`cfg.key.isSome`, the domain pin); completeness `≤ 2^-40`. Main line merged at start (already up
to date).

### Item 1 (brief): the padding sites (gate sj8-g119)

sj8-g119 PASSED (1,856 source modules, NONVACUITY OK 1,039; zk_sj8-g119.out SHA-256 `0bed7b6906bc5229…`; also built
root `1218f4613`): `4ea567025` + root `b65c4571f`; `git diff` empty.

* `SiteNoneJ`: **`NoneSite c kind v`** (IN-C kind 1 `≥ 32781`, kind 3 `≥ 144`, kind 4 `≥ 8`; block kind 3 `≥ 138`,
  kind 4 `≥ 16`, kind 5 `≠ 0`, kind 6; OUT-C kind 1 `≥ 24132`, kind 3 `≥ 144`, kind 4 `≥ 23`), **`pairE_none`** (at
  every rule, instance, start and sample the extractor's pair is `none`), **`noneSiteOk`** (`SiteOkS` via `noneS`, no
  pin).

### Item 2 (brief): the OUT-C kind-5 and block `α` anchors (gate sj8-g120)

sj8-g120 PASSED (1,857 source modules, AXIOMS OK 1,773 / 58,515, NONVACUITY OK 1,040; SHA-256 `b6a6c0f29126c068…`):
`5c5cb9869` + root `c9d00c44d`; `git diff` empty.

* `SiteHeadsJ`: `outBaseOC` (the `A`/`M` trees, `QLOutC.outcHeadOps`), **`outBaseOC_run`** (=
  `OutSitesRJ.outHeadBaseTrR lrV2 (instG P0 G)`); `blkBaseOC` (`QLBlock.nwCommitAOC`, the mask tree, `jStageOps ++
  jRootOpsA jSrcAV2`), **`blkBaseOC_run`** (= `BlkSitesRJ.blkPreAR lrV2 (instG P0 G)`, via `jPreA_ops`); discipline
  (tower keys through `FreshBlkJ.logBelow_nwCommitAOC` and the pin `towerKeys`), keys, budgets (`outBaseB`, `blkBaseB`
  `< 2^40`; OUT-C `A` depth `14`, block `A` domain `2^21`); **`outAlphaSiteOk`** (24 OUT-C kind-5 sites, one draw, bad
  set `outcAlphaChunkAt γ idx`), **`blkAlphaSiteOk`** (every block's `α` site, two draws, bad set `blkAlphaBadJ P k β γ`,
  `blkAlphaBadJ_dInst` is `rfl`: no oracle). The three head shapes did not agree enough for one generic lemma (IN-C
  has the bind absorbs, OUT-C a frame, the block a tower commitment); each is about 60 lines.

### Item 3 (brief), generic layer and IN-C: the slot cursor (gates sj8-g121, sj8-g122)

sj8-g121 PASSED (1,859 source modules, AXIOMS OK 1,775 / 58,576, NONVACUITY OK 1,042; SHA-256 `dd28ee71f9d937a1…`):
`eaff7e34a` + root `00e5ec296`; `git diff` empty.

* `SiteCurJ` (generic, every stage): **`slotCurOC`** (the first `i` owned slot steps, `QLSlot.advanceOC`),
  **`slotCurOC_run`** (= `proveSlotCursor`), **`discX_slotCurOC`** (exact `FreshSlotJ.loopSq`), `slotCurOC_bounded`
  (`QLSlot.loopB`); the prover's slot keeps the transcript key (`scProve_keyC`, `slotT4_key`, `slotProve_keyC`,
  `jStSlotProve_key`, `proveOwnedSlot_key`, `advance_key`), **`proveSlotCursor_key`**.
* `SiteInCurJ` (IN-C): `inHeadAt`, `inCurAt` (`inSlotCurR_eq`: `inSlotCurR` is the trace state then `inCurAt`, `rfl`);
  **`inCurOC`** (trees, bind and head absorbs, head draws, `H` tree, `absorb_root(H)`, `slotCurOC` through the
  non-dependent wrapper `inLoopOC`), **`inCurOC_run`**, **`disc_inCurOC`**, **`inCurOC_key`**, `inCurOC_bounded`,
  **`inCurB_le`** (every slot `≤ 4` within `104,954`, from `SiteStateJ.incSB_shield` and `loopB_mono`); S layer
  `inCurS` (+ run, bound, disc, key), `disc_omap`, `pairE_unitZero`; **`inC4SiteOk`**: all 146 IN-C kind-4 sites (the 8
  `incNzList` entries through the cursor anchor, the rest padding via `SiteNoneJ.noneSiteOk`).
* `SiteInSlotJ` (IN-C kind 2; sj8-g122 PASSED: 1,860 source modules, AXIOMS OK 1,776 / 58,591, NONVACUITY OK 1,043;
  SHA-256 `67ff70fce6afa845…`; `60d9a0f2c`, root line in the record commit's predecessor; `git diff` empty): `slotT2OC` (+ run, exact discipline, budget), `loopB_snoc`,
  `inCurB_step` (an anchor plus a slot's draws and one absorb fits the cursor budget at the next slot),
  `pairE_inC2`, **`inC2SiteOk`** (the four IN-C kind-2 sites).

Hazards met (for the rules file):
* run lemmas cannot rewrite under a dependent argument: `simp only [jcChVecOC_run, slotCurOC_run]` left the runs
  inside `slotCurOC`'s `D` argument (its type depends on the block parameters at the drawn context) and `rw` found no
  instance; fix: a wrapper `inLoopOC C s prep d i cur` with the draws `d` as a plain argument, and its own run lemma.
* `rfl` across `algorithmsR lrV2 {C with H := h}` and `algorithmsR lrV2 C` timed out at whnf (once inside
  `proveSlotCursor`'s arguments); fix: `rfl` lemmas `algIn_withH`, `algSlot_withH`, `incShape_withH` used by `dsimp`
  (which rewrites in dependent positions); then `dsimp` itself closed the goal.
* nested `discX_bindT` with a continuation whose advance depends on a bound value (the draws' context, the `H` root)
  cannot fix one `d`, and elaborating it as one term timed out at whnf; fix: `FreshBlkJ.disc_bindV` /
  `disc_bind_freeV` with every piece weakened to `Disc … 0` (`disc_mono_e`), stated by `refine` one step at a time.
* a `DiscX` whose start counter is `(slotStart …).tr.counter` cannot be matched against `tH.counter` while the cursor
  is still a metavariable; fix: `discX_slotCurOC'` with the counter as a variable and an equation `rfl`.

### Twin-line count

| Session | Files | Lines | Running total |
|---|---|---|---|
| 47 | `SiteNoneJ` (235), `SiteHeadsJ` (378), `SiteCurJ` (212), `SiteInCurJ` (427), `SiteInSlotJ` (231) | 1,483 freshness | 7,678 freshness |

### Site status after session 47 (`SiteOkS` per site)

| Cursor / kind | 0 | 1 | 2 | 3 | 4 | 5 | 6 |
|---|---|---|---|---|---|---|---|
| IN-C | open (3) | open (32,772 + 9 coll.); padding done | **done** (4) | open (144); padding done | **done** (146) | **done** (13) | (none) |
| block `k` | (none) | (none) | open (23) | open (138); padding done | open (16); padding done | **done** (α + 3 padding) | **done** (padding) |
| OUT-C | open (2) | open (24,002 + 130 coll.); padding done | open (8) | open (144); padding done | open (23); padding done | **done** (24) | (none) |

### What remains for "J8 COMPLETENESS DONE"

1. **Block and OUT-C cursor anchors** (`blkCurOC`, `outCurOC`), the `SiteInCurJ` pattern: block: `nwCommitAOC`, mask
   tree, stage + `jRootOpsA` absorbs, three squeezes (`QLBlock.jBga_sq`), `nwCommitHOC` at `(β, γ, α)`,
   `jRootOpsH`, then `slotCurOC` at `(β, γ, α)` from `BlkSitesRJ.blkStartR`; budget from `SiteStateJ.blockSB_shield`;
   OUT-C: the `A`/`M` trees, `outcHeadOps`, two draws, `H` tree, `absorb_root(H)`, `slotCurOC` at `OutcV.bga`; budget
   from the OUT-C stage budget (mind the `outcLay` hazard). Then kinds 2 and 4 there exactly as `SiteInSlotJ` /
   `inC4SiteOk` (estimate 600-900 lines).
2. **Kind 3** (all three stages; sumcheck round points `scChalTrAt sp.rounds (slotT4 …) (m + j)`): the cursor, then
   the slot's draws, `define`, `pb-slot`, the CFS squeeze, `pb-scalar`, the prover's rounds (`scProveOC`) as a fork and
   the challenge replay (`scChalOC`) to round `m + j`; and the **collision sites** (IN-C 9, OUT-C 130): the cursor at
   `c.jb`, `advanceOC`, the replay to round `c.kb` (estimate 700-1,200 lines).
3. **Opening anchors** (IN-C kinds 0, 1 below `32772`; OUT-C kinds 0, 1 below `24002`): the cursor at the last slot
   (`4` / `8`), the mask prove and verify, the `A` and `H` PCS prove and verify (FreshIncJ/FreshOpenJ pieces), then
   draws (estimate 800-1,500 lines).
4. **Item 4/5**: one `∀ c kind idx, ∃ M, SiteOkS …` by cases, `squeezeFreshSR_of_siteOk`, restate
   `jDeployedSV_completeJ`; premise list, satisfiability at `jDeployedConfigS` / `admRunS`, NV, `≤ 2^-40`.

### Plan (after session 47)

1. "What remains" items 1-4 in order. "J8 COMPLETENESS DONE" is not posted.

- Session 47: `4ea567025` + `b65c4571f` (sj8-g119); `5c5cb9869` + `c9d00c44d` (sj8-g120); `eaff7e34a` + `00e5ec296`
  (sj8-g121); `60d9a0f2c` (sj8-g122) + root import line (builds at the next gate, sj8-g123).
- No FINDING this session; nothing FOR VICTOR.

## Session 48

Rulings in force (coordinator, 2026-12-08): discharge `JDeployedSqueezeFreshSR` via FreshLogJ; public pins are
configuration facts (the domain pin, `cfg.key.isSome`); completeness `≤ 2^-40`. Main line merged at start (already up
to date).

### Item 1 (brief): the OUT-C and block cursor anchors, kinds 2 and 4 (gate sj8-g123)

sj8-g123 PASSED (1,862 source modules, AXIOMS OK 1,778 / 58,664, NONVACUITY OK 1,045; zk_sj8-g123.out SHA-256
`85b08a8b1e2830cb…`; also built root `586fe53b3`): `7d89bd955` + root `e5beb4b89`; `git diff` empty.

* `SiteOutCurJ`: `outHeadAt`, `outCurAt` (`outSlotCurR_eq`, `rfl`); **`outCurOC`** (trees, `outcHeadOps`, two draws,
  `H` tree, `absorb_root(H)`, `slotCurOC` through `outLoopOC`), **`outCurOC_run`** (`algorithmsR_outc` for the roots,
  `dsimp` with `algOut_withH` / `algOutSlot_withH` for the output record and slot data: a `rw` of the output record
  failed with a motive error because the slot data's type depends on it), **`disc_outCurOC`**, `outCurOC_key`,
  `outCurOC_bounded`, `outcSB_shield` (`≤ 822,928`), **`outCurB_le`** (slots `≤ 8`), `outCurB_step`; S layer;
  **`outC4SiteOk`** (23 `outcNzList` entries, padding via `SiteNoneJ`), **`outC2SiteOk`** (8 sites).
* `SiteBlkCurJ`: `blkCurAt` (`blkSlotCurR_eq`); `blkD` (the block slot data written without the hash), `midP`
  (`((cfgAlgsRC lrV2 P).middle k).P = (shieldConfigR lrV2 P).middle k` by `dsimp [algorithmsR, bvR_P]`);
  **`blkCurOC`** (`nwCommitAOC`, mask tree, `jStageOps ++ jRootOpsA`, three squeezes, `nwCommitHOC`, `jRootOpsH`,
  `slotCurOC` through `blkLoopOC`), returning `(β, γ, α)`; **`blkCurOC_run`** (`jHdr_sq`, `jBga_sq`,
  `jRootOpsA_core`/`jRootOpsH_core` normal forms, `dsimp [algorithmsR, bvR_*]`), **`disc_blkCurOC`**, `blkCurOC_key`,
  `blkCurOC_bounded`, `blkSlots` (`23`), **`blkCurB_le`** (`≤ 9,368,081`), `blkCurB_step`; S layer;
  **`blkC4SiteOk`** (16 `blkU1NzList` entries + padding), **`blkC2SiteOk`** (23 sites), every block.

Hazard met (for the rules file): an `rfl` lemma `(algorithmsR lrV2 {C with H := h} ..).blockSlot = (algorithmsR lrV2 C
..).blockSlot` (and `.middle k).P = C.middle k` beside it) ran the single-file check to the 32 GiB cap: the two sides'
types differ through `blockVerifierR h` vs `blockVerifierR C.H`. Fix: write the slot data without the hash (`blkD`)
and normalize the extractor side by `dsimp only [LeafRuleRun.algorithmsR, bvR_P]` (also `unfold` order matters:
unfold `blkStartR` BEFORE `blkBgaR`, or the `blkBgaR` inside `blkStartR` stays folded).

### Item 2 (brief): kind 3 at all three stages (gate sj8-g124)

sj8-g124 PASSED (1,865 source modules, AXIOMS OK 1,781 / 58,718, NONVACUITY OK 1,048; SHA-256 `0af55ff4925b8af8…`;
also built root `e5beb4b89`): `0e21e5e43` + root `c4dc85c50` (next gate); `git diff` empty.

* `SiteSumJ` (generic): **`scPreOC n p t j`** (the prover's first `j` rounds, then the absorb of round `j`; the
  prover's full slot would ask rounds past the site), **`scPreOC_run`** (= `scChalTrAt` over `scProve`'s rounds),
  **`discX_scPreOC`** (exactly `j` squeezes), `scPreOC_bounded` (`2 n`), `scChalTrAt_key`; **`scSiteAt`** (the
  extractors' body), **`scSiteOC`** (draws, `define`, `pb-slot`, CFS squeeze, `pb-scalar`, `scPreOC`) with
  **`scSiteOC_run`**, **`disc_scSiteOC`** (exact), `scSiteOC_key`, **`scSiteOC_bounded`** (one slot's `jStPB`);
  `pairE_unitDeg`.
* `SiteSumIOJ`: `inSD`, `outSD`, `inC3At`, `outC3At`, **`pairE_inC3`**, **`pairE_outC3`**, `inCurB_step3`,
  `outCurB_step3`, `jStPB_ctx` (an IN-C slot's budget does not read the head draws), `map_deg`; **`inC3SiteOk`**
  (144 sites + padding), **`outC3SiteOk`** (144 + padding).
* `SiteSumBlkJ`: `blkSD`, `blkC3At`, **`pairE_blkC3`** (extractor normalized by `dsimp [algorithmsR, bvR_P]` at ONE
  instance, no cross-hash `rfl`), `blkCurB_step3`; **`blkC3SiteOk`** (138 + padding), every block.

Hazard met: in a run lemma closing by `rfl` after `cases` on a sub-term, the pair side keeps `dSampleS`, which is NOT
cheaply defeq to `sampleD … (jInstallFullSaltedDrawsS dBase cs)` (`dSampleS_eq` is a theorem): `rw [dSampleS_eq]`
before the final `rfl`; and `cases scSiteAt _ …` generalizes only the syntactic occurrence (use a map lemma instead).

### FINDING J8-coll1 (posted 18:22Z; FOR THE COORDINATOR; constant unchanged under option (a))

The 9 IN-C and 130 OUT-C collision sites (`InCollRJ.inCollAtR`, `OutCollRJ.outCollAtR`) name a pair only when the WHOLE
slot `c.jb` succeeds (`OwnedSchedule.advance … = .ok (sp, _)`). The site is round `c.kb < m`; `slotProve` then refuses
if any later `ρ` (rounds `≥ m`) is `0` or `1`, which reads squeezes AFTER the site. So (i) no model has
`run = pairE` with its log below the site counter (`SiteTailJ.squeezeFreshSR_of_disc`), and (ii) `ReprogInvariant`
fails at those sites: reprogramming the oracle at the site point changes every later challenge, so for a suitable
oracle the slot then refuses and the context becomes `none`; `JDeployedSqueezeFreshSR` with empty `Coll` is false
there. Options: **(a) recommended**: prefix twins of the two collision extractors (cursor at `c.jb`, `define`, the
honest `slotSP` rounds up to `c.kb` via the gated `SiteSumJ.scSiteAt`, same bad set `{c.val cur.recs}`); prove "old
pair `= some p` → new pair `= some p`" (an accepted `advance` produces `slotSP`), so every old firing is a new firing,
the cover theorems transfer, counts and per-site bounds (`kPer 1`) are unchanged, completeness stays `≤ 2^-40`; the
completeness assembly uses the twin family. (b) put the post-site slot failure into `Coll`: unbounded, rejected. (c)
weaken the privacy lane's `ReprogInvariant`: changes another lane's interface. Note also: the collision extractors'
cursor uses `s.prepared`, the slot sites' `st.owner.sourceSeal.prepared` (the twin should use the honest run's).

### Twin-line count

| Session | Files | Lines | Running total |
|---|---|---|---|
| 48 | `SiteOutCurJ` (472), `SiteBlkCurJ` (508), `SiteSumJ` (225), `SiteSumIOJ` (368), `SiteSumBlkJ` (219) | 1,792 freshness | 9,470 freshness |

### Site status after session 48 (`SiteOkS` per site)

| Cursor / kind | 0 | 1 | 2 | 3 | 4 | 5 | 6 |
|---|---|---|---|---|---|---|---|
| IN-C | open (3) | open (32,772); 9 coll. FINDING J8-coll1; padding done | **done** (4) | **done** (144 + padding) | **done** (146) | **done** (13) | (none) |
| block `k` | (none) | (none) | **done** (23) | **done** (138 + padding) | **done** (16 + padding) | **done** (α + 3 padding) | **done** (padding) |
| OUT-C | open (2) | open (24,002); 130 coll. FINDING J8-coll1; padding done | **done** (8) | **done** (144 + padding) | **done** (23 + padding) | **done** (24) | (none) |

### What remains for "J8 COMPLETENESS DONE"

1. **Opening anchors** (IN-C kinds 0, 1 `< 32772`; OUT-C kinds 0, 1 `< 24002`). Checked: every one reads only a prefix
   (the mask prover and check from the slot-4 / slot-8 cursor, then the `A` PCS prover and check, then `H`), so the
   approach of `SiteInCurJ` applies: core model `cursor → M tree → QLMask.maskProveOC (fork, FreshIncJ.discU_maskProveOC)
   → QLMaskV.maskFieldOC (exact, discX_maskFieldOC)` = `afterM`, then `A` tree → `QLOpenAH.pcsStoredOC` (fork,
   `discU_pcsStoredOC`, with `stored_eq` and the S facts `FreshIncSJ.incCfgR_facts` / `fromAdm_rows`) →
   `QLEpV.pcsAtOC` (exact, `discX_pcsAtOC`) = `afterA`, then `H` = `afterH`; run via `maskFromR_ok`,
   `pcsStoredOC_run`, `QLJInst.jHMi/jHPi/jHMo/jHPo`. Step bound problem: 8 sites draw `nA + prox (+ 1)` or
   `nH + prox` from the anchor (IN-C kind 1 indices 16384, 32769, kind 0 indices 0, 1; OUT-C kind 1 indices 12000,
   24001, kind 0 indices 0, 1), and `siteOk_siteS` needs the step bounded; `nA = r1.acc.claims.a.length` needs a bound
   at S: each accepted slot adds at most `#priv tabs = slotTerms P s` claims (`ExecBlockVerify.slotClaims`,
   `slotDefChecks`), so a lemma chain `slotClaims` → `slotProve` → `jStSlotProve`/owned → `advance` →
   `proveSlotCursor` gives `nA, nH ≤ Σ slotTerms` (estimate 250-400 lines); all other opening sites have bounded steps.
   Estimate 900-1,500 lines in all.
2. **Collision sites**: on the coordinator's ruling on FINDING J8-coll1 (option (a): about 300-500 lines).
3. **Item 5**: one `∀ c kind idx, ∃ M, SiteOkS …` by cases (`SiteNoneJ`, the per-kind lemmas of sessions 46-48),
   `squeezeFreshSR_of_siteOk`, restate `jDeployedSV_completeJ`; premise list, satisfiability at `jDeployedConfigS` /
   `admRunS`, NV, `≤ 2^-40`.

### Plan (after session 48)

1. "What remains" items 1-3 in order (item 2 after the ruling). "J8 COMPLETENESS DONE" is not posted.

- Session 48: `7d89bd955` + `e5beb4b89` (sj8-g123); `0e21e5e43` (sj8-g124) + root `c4dc85c50` (next gate).
- FINDING J8-coll1 (coordinator); nothing FOR VICTOR (the constant is unchanged under the recommended option).
