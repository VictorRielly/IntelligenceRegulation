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

## Plan (next session)

1. Block writer at the honest openers (`BlockEncodeHonest.lean`): locate or prove the honest tower opener's output
   length bound; `jLimit` at J by evaluation; mask pack from `HonestGroups`.
2. `attachVerified`: `produceJointTower` total, `jointVerifyX` accepts its output (`B6bFirstExecSpec.jointVerifyX_ok_iff`,
   `TowerTotal.bindJoint_total`); then `encodeInstalledJOut` at J.
3. Restated covers (item 2 of the brief), stage by stage, ~500 lines each, in pieces: a predicate
   `HonestSampleDetOkB` = `HonestSampleDetOk` without the `jSlotClaims`, encoder, shape and attach clauses; copy the
   cover sub-lemmas that take `hSOk` (InC: `in_openM_A_H_cover`, `in_openM_A_H_afterH`, `in_afterH_cover`,
   `in_loopErr_cover`, `in_ownedOk_afterH_cover`, `in_ownedOk_cover`, `inc_cover_of_detOk`; reuse the rest through
   `open private`), deriving the removed facts from this lane's lemmas at the reachable state. The writer facts need
   the cover to read the producer's actual `inc` / `outc` / block output (`NativeWiring.algorithms` input/output
   stages are `OwnedEndpoints.inc` / `outc` at `OpeningBackends.endpointFrom`), so each restated cover also needs the
   public J facts `DimOf`, `lay.logN = pub.lt`, `GroupBoundsOk`, `ed.encCols ≤ 2^64` evaluated at `inInstanceV P` /
   `outInstanceV P`.
4. Remaining `HonestSampleDetOk` clauses (`LoopArithmetic`, `ClaimTrue`, `MHonest`, `ColsHonest`, audit/grouping):
   witness arithmetic correctness, then `hFresh` at J and the final `jDeployed_complete`.

## Log

- Session 1: `0d7558fd4` InstalledCover28Fresh (gate sj8-g1 PASSED); `ac615fc23` InstalledCover28FreshSeal (gate
  sj8-g2 PASSED); root import lines in a separate commit.
- Session 2: `2b7ec09bf` HonestTreeBridge (sj8-g3), `2d7b386d3` InEncodeTotal (sj8-g4), `ed4b66b2b` HonestGroups
  (sj8-g5), `96aa2bab6` SlotWireShape (sj8-g6), `68d5a601b` InEncodeHonest (sj8-g7); root import lines in separate commits.
- Session 3: `d693270d6` SlotClaimsHonest (sj8-g8); `319039749` OutValidateHonest (sj8-g9); `b49cb26c3` root import
  lines for both (gated in sj8-g9).
