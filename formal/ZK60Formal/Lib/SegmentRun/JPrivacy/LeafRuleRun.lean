/-
Leaf-rule-generic twins of the J run writer, the producer, the native wiring and the receipt verifier (part 3 of 4).

Same convention as `LeafRuleExec`. This file: the IN-C, block and OUT-C frame writers and readers (`JHonest/InWire`,
`BlockWire`, `Bookends`), the wire run (`JHonest/WireRun`: `Plan.step`, `LocalReady`, `part`, `drive`), the owned block
prover (`JHonest/OwnedBlock`), the producer (`JHonest/InstalledProducer`), the deployed native wiring
(`JHonest/NativeWiring`), the public receipt verifier and the release (`JHonest/WireVerify`, `ShieldSample`,
`JRunSoundClosure/WireVerifyH`).

`NativeWiring.algorithms`' twin reuses `ConcreteSlots.slotData` unchanged (no leaf on that path), so a correction of
`ConcreteSlots.committedMaskWords` is inherited.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.LeafRuleProver
import ZK60Formal.Lib.SegmentRun.JHonest.ShieldSample
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.WireVerifyH

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000

namespace ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRun

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Run
open ZK60.Circuit (GF)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleProver hiding nonVacuitySpec nonVacuity
open JRunInterface (State Frame Cursor)

/-! ## 1. Frame writers and readers -/

section InWireR

open ZK60.Lib.SegmentRun.JHonest.InWire
open ZK60.J.Run (jTake decodeJointIn)

variable (lr : LeafRule)

/-- Twin of `InWire.groupRead`. -/
def groupReadR (H : HIn → Dig) (tag : MTag) (g : StageGeom) (i : ℕ) (key raw : List UInt8) :
    Except String (List UInt8 × List UInt8) := do
  let d ← match groupAt g i with
    | some d => .ok d
    | none => .error "unexpected IN-C retained group"
  let root ← match digOf? key with
    | some root => .ok root
    | none => .error "invalid retained root extent"
  ZK60.J.Blk.rdRestore d.clear (groupBound d) (expandR lr H tag d.columns root) raw

/-- Twin of `InWire.decodeInstalledJIn`. -/
def decodeInstalledJInR (H : HIn → Dig) (tag : MTag) (g : StageGeom)
    (incoming binding start : Dig) (bytes : List UInt8) : Except String (StageSeg × Dig × Dig) :=
  decodeJointIn g (jInWireGeomOk g) (jInWirePrefix g) (jInWireLimit g) 32
    (groupReadR lr H tag g) incoming binding start bytes

/-- Twin of `InWire.decodeInstalledJInBytes`. -/
def decodeInstalledJInBytesR (H : HIn → Dig) (tag : MTag) (g : StageGeom) (incoming : Dig)
    (bytes : List UInt8) (binding start : Dig) : Option (StageSeg × Dig × Dig) :=
  (decodeInstalledJInR lr H tag g incoming binding start bytes).toOption

/-- Twin of `InWire.groupPack` (the expected root from the first path's leaf under rule `lr`). -/
def groupPackR (H : HIn → Dig) (tag : MTag) (d : Group) (ordinary : List UInt8) :
    Except String (List UInt8) := do
  let extent ← groupBound d
  let (clear, native) ← jTake d.clear ordinary
  if native.length ≠ extent then .error "native opening length" else
    let (first, _) ← rdColumn d.columns.rows (2 ^ d.columns.depth) d.columns.depth native
    let root := foldPath H tag (colLeafR lr H tag first.col first.salt) first.j first.path
    let compact ← packR lr H tag d.columns root native
    if 2 ^ 32 ≤ compact.length then .error "oversized compact opening" else
      pure (clear ++ leBytes 4 compact.length ++ compact)

/-- Twin of `InWire.writeGroups`. -/
def writeGroupsR (H : HIn → Dig) (tag : MTag) (g : StageGeom) :
    List ℕ → List UInt8 → Except String (List UInt8 × List UInt8)
  | [], raw => .ok ([], raw)
  | i :: rest, raw => do
    let d ← match groupAt g i with
      | some d => .ok d
      | none => .error "unexpected IN-C retained group"
    let extent ← groupBound d
    let (plain, after) ← jTake (d.clear + extent) raw
    let compact ← groupPackR lr H tag d plain
    let (out, trailer) ← writeGroupsR H tag g rest after
    pure (compact ++ out, trailer)

/-- Twin of `InWire.encodeInstalledJIn`. -/
def encodeInstalledJInR (H : HIn → Dig) (tag : MTag) (g : StageGeom) (s : StageSeg)
    (root binding start endTag : Dig) : Except String (List UInt8) := do
  if !jInWireGeomOk g then .error "joint endpoint geometry does not match installed stage" else
  let _ ← validateStageWireShape g s
  let plain := encStage g binding start s endTag
  if plain.length ≠ g.len then .error "ordinary endpoint encoded extent" else
  let (header, afterHeader) ← jTake ZK60.J.Blk.runHeader plain
  let (body, afterBody) ← jTake (jInWirePrefix g - ZK60.J.Blk.runHeader) afterHeader
  let (packed, afterPacked) ← writeGroupsR lr H tag g [0, 1, 2, 3] afterBody
  let (trailer, ending) ← jTake 32 afterPacked
  let bytes := inEnvelope header body packed trailer root
  if !ending.isEmpty || decide (jInWireLimit g < bytes.length) then .error "joint endpoint encoded extent"
  else pure bytes

end InWireR

section BlockWireR

open ZK60.Lib.SegmentRun.JHonest.BlockWire
open ZK60.J.Blk (JFrame jMagic jLimit jValidates jDecode)

variable (lr : LeafRule)

/-- Twin of `BlockWire.packMask`. -/
def packMaskR (H : HIn → Dig) (tag : MTag) (g : Geom) (root : Dig) (opening : Block.MaskOpening) :
    Except String (List UInt8) := do
  let extent ← retainedMaskExtent g
  let clear := encFp2s opening.q ++ encFp2s opening.prox
  let ordinary := opening.columns.flatMap encColumn
  if ordinary.length ≠ extent then .error "native opening length" else
    let compact ← packR lr H tag (maskColumns g) root ordinary
    if 2 ^ 32 ≤ compact.length then .error "oversized compact opening" else
      .ok (clear ++ leBytes 4 compact.length ++ compact)

/-- Twin of `BlockWire.encodeInstalledJBlock`. -/
def encodeInstalledJBlockR (H : HIn → Dig) (tag : MTag) (g : Geom) (rev2 : Bool)
    (k : Fin blocks) (f : JFrame) (binding start endTag : Dig) : Except String (List UInt8) := do
  let index := k.val + 1
  let limit ← jLimit g blocks index rev2 blockTowerCap
  if g.slots.length ≠ g.terms.length || !jValidates g blockTowerCap f then
    .error "joint compact block opening shape"
  else
    let mask ← packMaskR lr H tag g f.maskRoot f.maskOpen
    let bytes := jMagic ++ binding.toList ++ le64 (UInt64.ofNat segments) ++ le64 (UInt64.ofNat index) ++
      start.toList ++ f.aRoot.toList ++ f.hRoot.toList ++ f.maskRoot.toList ++ f.slots.flatMap encSlot ++
        mask ++ leBytes 4 f.tower.length ++ f.tower ++ endTag.toList
    if limit < bytes.length then .error "joint classifier block exceeds expected extent" else .ok bytes

/-- Twin of `BlockWire.decodeInstalledJBlock`. -/
def decodeInstalledJBlockR (H : HIn → Dig) (tag : MTag) (g : Geom) (rev2 : Bool)
    (k : Fin blocks) (binding start : Dig) (bytes : List UInt8) : Except String (JFrame × Dig) :=
  let i := k.val + 1
  jDecode g (jLimit g blocks i rev2 blockTowerCap) segments i binding start
    (retainedMaskExtent g) (expandR lr H tag (maskColumns g)) blockTowerCap bytes

end BlockWireR

section BookendsR

open ZK60.Lib.SegmentRun.JHonest.Bookends
open private stateAfter from ZK60Formal.Lib.SegmentRun.JHonest.Bookends

variable (lr : LeafRule)

/-- Twin of `Bookends.writeJOutFrame`. -/
def writeJOutFrameR {Source Wide : Type}
    (H : HIn → Dig) (tag : MTag) (g : StageGeom) (J : ZK60.B6b.TowerExec.JointGeo)
    (evalClaims : Census → Option Wide) (attach : Source → Wide → Tr → Option (List UInt8 × Tr))
    (before : State (Owner Source)) (seg : StageSeg) (pairs : LivePairs) (claims : Census) (afterEndpoint : Tr) :
    Except String (FinalOut Source Wide) := do
  if before.cursor ≠ .outC ∨ before.root ≠ some before.owner.sourceSeal.root then
    .error "joint output must use the existing OUT-C cursor and bound root"
  else
    let _ ← InWire.validateStageWireShape g seg
    let finished ← match finishJoint evalClaims attach before.owner.sourceSeal.source pairs claims afterEndpoint with
      | some finished => .ok finished
      | none => .error "joint output census or attachment refused"
    let frame ← OutWire.encodeInstalledJOut g J (packOutR lr H tag g) seg finished.proof
      before.binding (posTag H before.transcript) (posTag H finished.afterTower)
    .ok ⟨finished, frame, stateAfter before .done pairs finished.census finished.afterTower⟩

/-- Twin of `Bookends.emitJIn`. -/
def emitJInR {Source : Type} (H : HIn → Dig) (stmtD : Dig → Dig) (tag : MTag)
    (g : StageGeom) (prove : LocalEndpoint Source) (before : State (Owner Source)) :
    Except String (State (Owner Source) × Frame) := do
  let opened ← enterJIn H stmtD before
  let (seg, pairs, claims, ending) ← prove opened.state
  let frame ← encodeInstalledJInR lr H tag g seg opened.state.owner.sourceSeal.root
    opened.state.binding opened.wireStart (posTag H ending)
  .ok (stateAfter opened.state Cursor.inC.next pairs claims ending, frame)

/-- Twin of `Bookends.emitJOut`. -/
def emitJOutR {Source Wide : Type} (H : HIn → Dig) (tag : MTag) (g : StageGeom)
    (J : ZK60.B6b.TowerExec.JointGeo) (evalClaims : Census → Option Wide)
    (attach : Source → Wide → Tr → Option (List UInt8 × Tr)) (prove : LocalEndpoint Source)
    (before : State (Owner Source)) : Except String (FinalOut Source Wide) := do
  let (seg, pairs, claims, ending) ← prove before
  writeJOutFrameR lr H tag g J evalClaims attach before seg pairs claims ending

end BookendsR

/-! ## 2. The wire run -/

section WireRunR

open ZK60.Lib.SegmentRun.JHonest.WireRun

variable (lr : LeafRule)

/-- Twin of `WireRun.emitBlock`. -/
def emitBlockR {Source : Type} (H : HIn → Dig) (tag : MTag) (bdig : ℕ → Dig)
    (geom : Fin blocks → Geom) (rev2 : Fin blocks → Bool)
    (prove : LocalBlock Source) (k : Fin blocks) (before : RunState Source) :
    Except String (RunState Source × Frame) := do
  if before.cursor ≠ .block k ∨ before.root ≠ some before.owner.sourceSeal.root then
    .error "joint block requires its reached cursor and bound root"
  else
    let start := posTag H before.transcript
    let inBlock := { before with transcript := jStageAbsC H bdig k.val before.transcript }
    let (f, pairs, census, ending) ← prove k inBlock
    let bytes ← encodeInstalledJBlockR lr H tag (geom k) (rev2 k) k f before.binding start (posTag H ending)
    let after : RunState Source := ⟨(Cursor.block k).next, ending, before.binding, before.root,
      ⟨pairs.next, census⟩, ⟨before.owner.sourceSeal, pairs⟩⟩
    .ok (after, bytes)

/-- Twin of `WireRun.Plan.step`. -/
def planStepR {Ω Source Wide : Type} (P : Plan Ω Source Wide) (c : Cursor)
    (ω : Ω) (s : RunState Source) : Except Unit (RunState Source × Frame) :=
  let run := match c with
    | .inC => emitJInR lr P.H P.stmtD P.tag P.inGeom (P.makeIn ω) s
    | .block k => emitBlockR lr P.H P.tag P.blockDigest P.blockGeom P.blockRev2 (P.makeBlock ω) k s
    | .outC => (emitJOutR lr P.H P.tag P.outGeom OutWire.shield3bOutJointGeo
        P.evalClaims (P.attach ω) (P.makeOut ω) s).map
          (fun (out : Bookends.FinalOut Source Wide) => (out.state, out.frame))
    | .done => .error "no additional joint frame after OUT-C"
  run.mapError (fun _ => ())

/-- Twin of `WireRun.LocalReady`: the refusal cover of the rule-`lr` step. -/
structure LocalReadyR {Ω Source Wide : Type} (Θ : Type) (P : Plan Ω Source Wide) (c : Cursor) where
  ready : Ω → RunState Source → Prop
  events : List (RefusalEvent Ω Θ)
  cover : ∀ ω s, ready ω s → planStepR lr P c ω s = .error () → ∃ e ∈ events, e.fires ω

/-- Twin of `WireRun.part`. -/
def partR {Ω Source Wide Θ : Type} (P : Plan Ω Source Wide) (c : Cursor) (L : LocalReadyR lr Θ P c) :
    TracedSegment Ω (RunState Source) Frame Θ :=
  ⟨planStepR lr P c, L.ready, L.events, L.cover⟩

/-- Twin of `WireRun.drive`. -/
def driveR {Ω Source Wide Θ : Type} (P : Plan Ω Source Wide)
    (L : ∀ c, LocalReadyR lr Θ P c) (ω : Ω) (start : RunState Source) : Trace (RunState Source) Frame :=
  runTrace ω (ScheduledTrace.scheduledParts (fun c => partR lr P c (L c))) start

end WireRunR

/-! ## 3. The owned block prover and the producer -/

section OwnedBlockR

open ZK60.J.Blk
open ZK60.HonestClassify (SlotData)
open ZK60.Lib.SegmentRun.JHonest.OwnedBlock
open private liftLocal asCore from ZK60Formal.Lib.SegmentRun.JHonest.OwnedBlock

variable (lr : LeafRule)

/-- Twin of `OwnedBlock.prove`. -/
def ownedBlockProveR {Source SrcC FP : Type} (H : HIn → Dig) (J : Fin blocks → JParams SrcC FP)
    (roots : Fin blocks → Roots) (openers : Fin blocks → Openers SrcC)
    (data : (k : Fin blocks) → (s : ℕ) → Fp2 →
      SlotData (atLog (J k).P (J k).P.endpointLogN)) : WireRun.LocalBlock Source := fun k before => do
  let v := J k
  let ro := roots k
  if !v.revision2 then .error "joint block requires revision /2" else
    let _ ← v.P.preChecks
    if !v.towerOk then .error "joint block tower configuration refused" else
    let skim := asCore ro.a ro.a ro.m
    let (bga, _) := jBga H v skim before.transcript
    let core := asCore ro.a (ro.h bga) ro.m
    let beforeSlots := jHdr H v core before.transcript
    let st : OwnedSchedule.SlotCursor :=
      ⟨[], {}, [], beforeSlots, before.owner.pairs, before.joint.census⟩
    let (slots, state) ← liftLocal "joint block owned slot failed" (OwnedSchedule.proveLoop H v.P
      (fun _ => v.P.endpointLogN) (selected k.val) (data k) before.owner.sourceSeal.prepared
      (.block k.val) bga.1 bga.2.1 bga.2.2 v.P.geom.slots.length 0 st)
    let native ← jBlockSlots H v k.val { core with slots := slots } before.transcript
    let state ← OwnedEndpoints.readSlots state native.2
    let acc := state.acc
    let fs := acc.fs ++ acc.hostFs
    if fs.length ≠ v.P.nFunctionals then .error "joint block functional count" else
    let maskProof ← (openers k).mask core.maskRoot fs state.tr
    let _ ← pathsDepth "M" v.P.maskPath 0 maskProof.columns
    let afterMask ← v.P.maskVerify H core.maskRoot fs maskProof state.tr
    let csA := acc.claims.a
    let csH := acc.claims.h ++ [v.P.logupSumClaim]
    let (src, va, vh) ← openingInput v.srcEval csA csH
    let towerBytes ← (openers k).tower bga core.aRoot core.hRoot src va vh afterMask
    let ending ← match towerStepR lr H v core.aRoot core.hRoot csA csH towerBytes afterMask with
      | some t => .ok t
      | none => .error "joint block compact opening did not verify"
    if !acc.claims.inp.isEmpty || !acc.claims.out.isEmpty then
      .error "joint block has an unhandled boundary claim"
    else
      .ok (⟨core.aRoot, core.hRoot, core.maskRoot, slots, maskProof, towerBytes⟩,
        state.pairs, state.census, ending)

end OwnedBlockR

section ProducerR

open ZK60.J.Blk (JParams)
open ZK60.B6b.TowerExec (Role SiteJ JointCfg)
open ZK60.Lib.SegmentRun.JHonest.InstalledProducer

variable (lr : LeafRule) {Ω Source SrcC FP : Type}

/-- Twin of `InstalledProducer.attachVerified`. -/
def attachVerifiedR (A : WitnessAlgorithms Ω Source SrcC FP) (H : HIn → Dig) (tags : Role → MTag)
    (key : Dig) (nttLog : ℕ) (ω : Ω) (source : Source) (w : List SiteJ) (t : Tr) :
    Option (List UInt8 × Tr) := do
  let bytes ← A.jointOpen ω source w t
  let ended ← jointVerifyXR lr H tags (attachmentCfg key nttLog) t (A.sourceRoot source) w bytes
  some (bytes, ended)

/-- Twin of `InstalledProducer.makePlan`. -/
def makePlanR (A : WitnessAlgorithms Ω Source SrcC FP) (H : HIn → Dig) (maskTag : MTag) (tags : Role → MTag)
    (stmtD : Dig → Dig) (bdig : ℕ → Dig) (tokenRoot key : Dig) (nttLog : ℕ) : WireRun.Plan Ω Source (List SiteJ) where
  H := H
  tag := maskTag
  stmtD := stmtD
  inGeom := InWire.jInStageGeom A.input
  outGeom := OutWire.jOutStageGeom A.output.pub A.output.geo.bLogN A.output.blk
  blockGeom k := (A.middle k).P.geom
  blockRev2 k := (A.middle k).revision2
  blockDigest := bdig
  makeIn ω := OwnedEndpoints.inc H A.input (A.inRoots ω) (A.inOpen ω) (A.inSlot ω) tokenRoot (A.tokenOpen ω)
  makeOut ω := OwnedEndpoints.outc H A.output (A.outRoots ω) (A.outOpen ω) (A.outSlot ω)
  makeBlock ω := ownedBlockProveR lr H A.middle (A.blockRoots ω) (A.blockOpen ω) (A.blockSlot ω)
  evalClaims := WideExec.projectWide
  attach := attachVerifiedR lr A H tags key nttLog

/-- Twin of `InstalledProducer.produceTrace`. -/
def produceTraceR {Θ : Type} (A : WitnessAlgorithms Ω Source SrcC FP) (H : HIn → Dig)
    (maskTag : MTag) (tags : Role → MTag) (stmtD : Dig → Dig) (bdig : ℕ → Dig) (tokenRoot key : Dig)
    (nttLog : ℕ) (L : ∀ c, LocalReadyR lr Θ (makePlanR lr A H maskTag tags stmtD bdig tokenRoot key nttLog) c)
    (ω : Ω) (binding : Dig) (t : Tr) (p : PreparedPairSource) (filler : Fin pairFillerCount → Fp) :
    Option (Trace (WireRun.RunState Source) JRunInterface.Frame) :=
  (start A ω binding t p filler).map (driveR lr (makePlanR lr A H maskTag tags stmtD bdig tokenRoot key nttLog) L ω)

end ProducerR

/-! ## 4. The deployed native wiring -/

section NativeR

open ZK60.B6b.TowerExec (Role BlockSrc FirstRungP)
open ZK60.Lib.SegmentRun.JHonest.NativeWiring
open private readBlock readTable from ZK60Formal.Lib.SegmentRun.JHonest.NativeWiring

variable (lr : LeafRule)

/-- Twin of `NativeWiring.shieldConfig`: the stage and block verifier parameters at rule `lr`. -/
noncomputable def shieldConfigR (P : ShieldInstance) : NativeConfig :=
  { shieldConfig P with
    input := shdP_incVR lr P.stageTag P.statement P.embeddingDigest P.embeddingFold P.inRow
    output := shdP_outcVR lr P.stageTag P.statement P.weightsDigest P.outRow P.verdict
    middle := fun k => jPkR lr P.stageTag P.ioIn P.ioOut P.checkOpening P.statement k.val }

/-- Twin of `NativeWiring.commitA`. -/
def nwCommitAR (C : NativeConfig) (s : NativeBlockSample) : Option ProverTower.Committed := do
  let data ← BlockSources.packSource BlockSources.shieldA s.a
  commitAR lr C.H C.towerTags (TowerBackend.blockFirstGeometry C.blockKey C.nttLog) data s.aPads s.aSalt

/-- Twin of `NativeWiring.commitH`. -/
def nwCommitHR (C : NativeConfig) (s : NativeBlockSample) (bga : Fp2 × Fp2 × Fp2) :
    Option ProverTower.Committed := do
  let data ← BlockSources.packSource BlockSources.shieldH (s.h bga)
  commitHR lr C.H C.towerTags (TowerBackend.blockFirstGeometry C.blockKey C.nttLog) data s.hPads s.firstU s.hSalt

/-- Twin of `NativeWiring.algorithms`. -/
noncomputable def algorithmsR (C : NativeConfig) {K : Type} [Field K] [Algebra GF K]
    (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) :
    InstalledProducer.WitnessAlgorithms NativeSample ProverTower.Committed BlockSrc FirstRungP :=
  let vi := C.input
  let vo := C.output
  let h := C.H
  let tag := C.stageTag
  let incAlgs := fun s : NativeSample => endpointFromR lr h tag U hbij vi.lay.ns
    (OpeningBackends.CommitShape.ofStage vi.pub.lt vi.blk) s.input
  let outAlgs := fun s : NativeSample => endpointFromR lr h tag U hbij vo.lay.ns
    (OpeningBackends.CommitShape.ofStage vo.pub.lt vo.blk) s.output
  let middle := fun k => blockVerifierR lr h C.towerTags C.blockKey C.nttLog (C.middle k) BlockSources.mapShieldClaims
  { input := vi, output := vo, middle := middle
    inRoots := fun s => (incAlgs s).roots
    outRoots := fun s => (outAlgs s).roots
    blockRoots := fun s k =>
      let ms := s.middle k
      { a := (nwCommitAR lr C ms).map (fun r => r.oracle.root) |>.getD C.blockKey
        m := maskRootOfR lr h tag 23 ms.mask
        h := fun bga => (nwCommitHR lr C ms bga).map (fun r => r.oracle.root) |>.getD C.blockKey }
    inSlot := fun s ch ix =>
      let p := atLog (vi.bp (incCtx vi.pub ch)) (incElog vi.pub vi.geo.bLogN ix)
      let assign := fun (_ : Hist) c z => match c with
        | .a => readTable U vi.pub.lt s.input.a z
        | .h => readTable U vi.pub.lt (s.input.h ch) z
        | .inp => readTable U vi.pub.epLogN s.token z
        | .out => 0
      ConcreteSlots.slotData U hbij p assign jIncSel (ConcreteSlots.scheduledPlane s.prepared .inC) s.input.m
    outSlot := fun s _ =>
      let p := atLog vo.bp vo.bp.endpointLogN
      let assign := fun (hist : Hist) c z => match c with
        | .a => readTable U vo.pub.lt s.output.a z
        | .h => readTable U vo.pub.lt (s.output.h [hist.gamma, hist.alpha]) z
        | _ => 0
      ConcreteSlots.slotData U hbij p assign jOutcSel (ConcreteSlots.scheduledPlane s.prepared .outC) s.output.m
    blockSlot := fun s k _ =>
      let p := atLog (middle k).P (middle k).P.endpointLogN
      ConcreteSlots.slotData U hbij p (readBlock U (s.middle k)) (ZK60.J.Blk.selected k.val)
        (ConcreteSlots.scheduledPlane s.prepared (.block k.val)) (s.middle k).mask
    inOpen := fun s => (incAlgs s).openings
    outOpen := fun s => (outAlgs s).openings
    tokenOpen := fun s => tokenFromR lr h tag vi s.token
    blockOpen := fun s k =>
      let ms := s.middle k
      blockOpenersR lr h C.towerTags C.blockKey C.nttLog (fun bga => do
        let ca ← nwCommitAR lr C ms
        let ch ← nwCommitHR lr C ms bga
        some ⟨ca, ch⟩) (maskFromR lr h tag U hbij 23 ms.mask) ms.tower
    commit := fun s => jointCommitR lr h C.towerTags C.jointKey C.nttLog s.joint
    sourceRoot := fun s => s.oracle.root
    jointOpen := fun s => jointOpenR lr h C.towerTags C.jointKey C.nttLog s.joint }

/-- Twin of `NativeWiring.plan`. -/
noncomputable def planR (C : NativeConfig) {K : Type} [Field K] [Algebra GF K] (U : K)
    (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) :=
  makePlanR lr (algorithmsR lr C U hbij) C.H C.stageTag C.towerTags C.statementDigest C.blockDigest
    C.tokenRoot C.jointKey C.nttLog

/-- Twin of `NativeWiring.trace`. -/
noncomputable def traceR (C : NativeConfig) {K Θ : Type} [Field K] [Algebra GF K] (U : K)
    (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (L : ∀ c, LocalReadyR lr Θ (planR lr C U hbij) c) (s : NativeSample) (statementStart : Tr) :
    Option (Trace (WireRun.RunState ProverTower.Committed) JRunInterface.Frame) :=
  produceTraceR lr (algorithmsR lr C U hbij) C.H C.stageTag C.towerTags C.statementDigest C.blockDigest
    C.tokenRoot C.jointKey C.nttLog L s statementStart.state statementStart s.prepared s.unusedJoint

/-- Twin of `NativeWiring.shieldPlan`. -/
noncomputable def shieldPlanR (P : ShieldInstance) :=
  planR lr (shieldConfigR lr P) ZK60.ProtocolClassify.shdP_U ZK60.ProtocolClassify.shdP_hbij

/-- Twin of `NativeWiring.shieldTrace`. -/
noncomputable def shieldTraceR {Θ : Type} (P : ShieldInstance)
    (L : ∀ c, LocalReadyR lr Θ (shieldPlanR lr P) c) (s : NativeSample) (start : Tr) :=
  traceR lr (shieldConfigR lr P) ZK60.ProtocolClassify.shdP_U ZK60.ProtocolClassify.shdP_hbij L s start

end NativeR

/-! ## 5. The receipt verifier and the release -/

section VerifyR

open ZK60.J.Blk (jCfgV2 jCoreOf JParams)
open ZK60.B6b.TowerExec (BlockSrc FirstRungP FirstGeo Role SiteJ JointCfg bindJoint absorbTerminal)
open ZK60.Lib.SegmentRun.JHonest.WireVerify
open private Child labelSites claimPairs stageSteps publish from ZK60Formal.Lib.SegmentRun.JHonest.WireVerify

variable (lr : LeafRule) {PublicBlock : Type}

/-- Twin of `WireVerify.jointTower`. -/
def jointTowerR (H : HIn → Dig) (tags : Role → MTag) (C : JointCfg) :
    ZK60.B6b.TowerIface Tr Child Dig (List SiteJ) OutWire.DecodedOutAttachment where
  geom := ZK60.J.tower
  bind outer root sites := do
    let (parent, child, ws) ← bindJoint H C.kJoint C.geo C.evalSites outer root sites
    pure (parent, (⟨claimPairs sites, [], true⟩, root, ws, child))
  rungs state root proof := do
    guard (state.2.1 = root)
    let sites := labelSites state.1.a
    let b2 ← firstJointR lr H tags C sites state.2.2.2 state.2.2.1 root proof.first
    let terminal ← laterChainR lr H tags C.nttLog C.geo.later proof.first.nextRoot b2 proof.tail
    pure (state.1, root, state.2.2.1, terminal)
  absorbTerminal parent state := absorbTerminal H parent state.2.2.2

/-- Twin of `WireVerify.shieldPublic`: the stage verifiers and block parameters at rule `lr`. -/
noncomputable def shieldPublicR (P : NativeWiring.ShieldInstance) (R : PublicRunData PublicBlock) :
    PublicInstance PublicBlock :=
  let C := shieldConfigR lr P
  { shieldPublic P R with
    input := C.input
    output := C.output
    blocksAt := fun k => blockVerifierR lr C.H C.towerTags C.blockKey C.nttLog
      (jPkR lr C.stageTag P.ioIn P.ioOut P.checkOpening P.statement k) BlockSources.mapShieldClaims }

/-- Twin of `WireVerify.runSteps`. -/
def runStepsR (H : HIn → Dig) (V : PublicInstance PublicBlock) : RunSteps (Layout PublicBlock) where
  state := Tr.state
  pos := posTag H
  load := V.load
  passed := V.passed
  stageOk := V.stageOk
  boundary0 := V.inputLayoutOk
  boundaryL := V.outputLayoutOk
  decodeIn := decodeInstalledJInBytesR lr H V.maskTag (InWire.jInStageGeom V.input) V.tokenRoot
  towerOk := true
  wireOk := true
  keyed t := t.key.isSome
  bindRoot := jBindRootC H V.stmtDigest
  layoutOk := V.layoutOk
  decodeFrame k bytes binding start := do
    guard (V.layoutOk k)
    if hk : k < blocks then
      let p := V.blocksAt k
      let (dec, ending) ←
        (decodeInstalledJBlockR lr H V.maskTag p.P.geom p.revision2 ⟨k, hk⟩ binding start bytes).toOption
      some ((jCoreOf dec, some dec.tower), ending)
    else none
  absorbStage := jStageAbsC H V.blockDigest
  decodeOut bytes binding start :=
    let g := OutWire.jOutStageGeom V.output.pub V.output.geo.bLogN V.output.blk
    (OutWire.decodeJointOut g OutWire.shield3bOutJointGeo (expandOutR lr H V.maskTag g) binding start bytes).toOption
  evalClaims := WideExec.projectWide

/-- Twin of `WireVerify.wireBlockTower`. -/
def wireBlockTowerR (H : HIn → Dig) (V : PublicInstance PublicBlock) :
    ZK60.B6b.BlockTowerIface Tr Child Dig (BlockSrc × List Fp2 × List Fp2) (List UInt8) :=
  let cfg := jCfgV2 V.blockKey V.nttLog
  let G := TowerBackend.blockFirstGeometry V.blockKey V.nttLog
  let first := fun src => firstBlockR lr H V.tags G V.blockKey V.nttLog true src (firstDecodeR lr H V.tags G)
  jBlockTowerR lr H V.tags cfg first

/-- Twin of `WireVerify.wireJointTower`. -/
def wireJointTowerR (H : HIn → Dig) (V : PublicInstance PublicBlock) :=
  jointTowerR lr H V.tags (InstalledProducer.attachmentCfg V.jointKey V.nttLog)

/-- Twin of `WireVerify.verifyReceipt`. -/
def verifyReceiptR (H : HIn → Dig) (V : PublicInstance PublicBlock) (frames : List (List UInt8)) : Option Unit :=
  ZK60.J.accept V.entry (runStepsR lr H V) (jBlockSteps H V.blocksAt) (stageSteps H V)
    (wireBlockTowerR lr H V) (wireJointTowerR lr H V) blocks frames

/-- Twin of `WireVerify.verifiedPublicView`. -/
def verifiedPublicViewR {Owner : Type} (H : HIn → Dig) (V : PublicInstance PublicBlock)
    (tr : Trace Owner (List UInt8)) : Except Unit (List (List UInt8)) := publish (verifyReceiptR lr H V) tr

/-- Twin of `WireVerify.shieldReceipt`. -/
noncomputable def shieldReceiptR {Θ : Type} (P : NativeWiring.ShieldInstance) (R : PublicRunData PublicBlock)
    (L : ∀ c, LocalReadyR lr Θ (shieldPlanR lr P) c) (s : NativeWiring.NativeSample) :
    Except Unit (List JRunInterface.Frame) :=
  match R.entry.transcript with
  | none => .error ()
  | some t =>
    match shieldTraceR lr P L s t with
    | none => .error ()
    | some tr => verifiedPublicViewR lr P.H (shieldPublicR lr P R) tr

/-- Twin of `WireVerifyH.verifyReceiptH`. -/
def verifyReceiptHR (H : HIn → Dig) (V : PublicInstance PublicBlock) (eH : (HIn → Dig) → Entry (Layout PublicBlock))
    (frames : List (List UInt8)) : Option Unit :=
  verifyReceiptR lr H (ZK60.Lib.SegmentRun.JRunSoundClosure.WireVerifyH.withEntry V (eH H)) frames

end VerifyR

section ReleaseR

open ZK60.RunShape (classifySpecP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.RunShape.ShieldU1 (ShieldU1Run)
open ZK60.Lib.SegmentRun.JHonest.ShieldSample

variable (lr : LeafRule)

/-- Twin of `ShieldSample.receiptFromAdmissible`. -/
noncomputable def receiptFromAdmissibleR {B Θ : Type} (P : NativeWiring.ShieldInstance)
    (R : WireVerify.PublicRunData B) (L : ∀ c, LocalReadyR lr Θ (shieldPlanR lr P) c)
    (hR : ShieldU1Run P.statement) (hWeights : ∀ b ∈ P.statement.blks, b.pub.Valid)
    (hIn : P.statement.inp.Valid) (hOut : P.statement.out.Valid)
    (tok : shieldS0.Tok → ℕ) (hv : classifySpecP P.statement tok = some P.verdict) (d : Draws) :
    Except Unit (List JRunInterface.Frame) :=
  shieldReceiptR lr P R L (fromAdmissible P hR hWeights hIn hOut tok hv d)

end ReleaseR

/-! ## 6. Non-vacuity -/

/-- **Fixture.** The step after OUT-C refuses under every rule (the twin keeps the original's terminal refusal). -/
theorem planStepR_done {Ω Source Wide : Type} (lr : LeafRule) (P : WireRun.Plan Ω Source Wide) (ω : Ω)
    (s : WireRun.RunState Source) : planStepR lr P .done ω s = .error () := rfl

def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Cursor
  premises c := c = .done
  honestAccepts c := ∀ (P : WireRun.Plan Unit Unit Unit) (s : WireRun.RunState Unit),
    planStepR lrV2 P c () s = .error ()

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := ⟨.done, rfl, fun P s => planStepR_done lrV2 P () s⟩

end ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRun
