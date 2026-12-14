/-
Order b1 (b) of the J8 lane record (FINDING 12 ruling (a)), OUT-C: **the OUT-C readback at any leaf rule.**

The twins of `EndpointWireReadbackI.decodeJoint_of_jointVerifyX` / `emitJOut_readbackI`, `WriterShapeOut.outcSegProps`
/ `outAlgs` / `emitJOut_readbackN1` and `SlotCanonLaw.emitJOut_readbackN2` at the leaf-rule OUT-C emitter
(`LeafRuleRun.emitJOutR lr` with `attachVerifiedR lr`) and openers (`LeafRuleProver.endpointFromR lr`), read through
the leaf-rule verifier's OUT-C decoder (`runStepsR lr`'s `decodeOut`). Each statement and proof is its original's with
the writer, the reader, the openers, the attached joint check and `FirstColRoot` replaced by their leaf-rule twins
(`StepReadyRJ.emitJOutR_local` / `writeJOutFrameR_cuts`, `DecodeOutRJ`, `OpenerLawsRJ`, `InWireRJ`); the leaf-free
pieces (`Bookends.finishJoint_trace`, `ReadbackEndpoints.writtenOutc_replay`, `WriterShape.validate_shape`,
`WriterShapeOut.outcCuts`, `OpenerLaws.openMAH_cuts`, `SlotCanonLaw.slotsCanonOut_of_data`) are used as they are.

* `decodeJoint_of_jointVerifyXR`, `emitJOutR_readbackI`, `outcSegPropsR`, `outAlgsR`, `emitJOutR_readbackN1`;
* **`emitJOutR_readbackN2`**: a completed leaf-rule OUT-C step at the leaf-rule openers decodes through
  `runStepsR lr`'s `decodeOut` to the segment and the attached proof, `jOutcVerify` accepts it with the producer's
  transcript, the census push is the producer's, and the attached joint tower passes `jointVerifyXR lr`. Premises: DATA
  on the witness tables, public `Dim` facts, and `DataCanon` of the slot data.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the leaf-rule joint check refuses bytes that do not decode under the
installed joint geometry (`decodeJoint_of_jointVerifyXR`'s contrapositive at the empty attachment); failure control:
the installed geometry's wire length is positive, so the empty attachment does not decode.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.DecodeOutRJ
import ZK60Formal.Lib.SegmentRun.JHonest.OpenerLawsRJ
import ZK60Formal.Lib.SegmentRun.JHonest.StepReadyRJ
import ZK60Formal.Lib.SegmentRun.JHonest.SlotCanonLaw

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace ZK60.Lib.SegmentRun.JHonest.EndpointOutRJ

open ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Run
open ZK60.B6b.TowerExec (Role JointGeo decodeJoint)
open ZK60.HonestOpen (Table)
open ZK60.HonestClassify (SlotData)
open ZK60.Circuit (GF)
open ZK60.ProtocolClassify (ex_bind_ok_iff)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.WireVerify (PublicInstance)
open ZK60.Lib.SegmentRun.JHonest.WriterShape (TableOk DimOf validate_shape)
open ZK60.Lib.SegmentRun.JHonest.WriterShapeOut (SlotsCanonOut outcCuts)
open ZK60.Lib.SegmentRun.JHonest.SlotCanonLaw (DataCanon slotsCanonOut_of_data)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule jointVerifyR jointVerifyXR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleProver (endpointFromR expandOutR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRun (emitJOutR attachVerifiedR runStepsR)
open ZK60.Lib.SegmentRun.JHonest.InWireRJ (FirstColRootR)
open ZK60.Lib.SegmentRun.JHonest.OpenerLawsRJ (maskFromR_laws pcsFromR_laws)
open ZK60.Lib.SegmentRun.JHonest.DecodeOutRJ (decodeJointOutR_of_encode)
open ZK60.Lib.SegmentRun.JHonest.StepReadyRJ (emitJOutR_local writeJOutFrameR_cuts)
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)

/-- An accepted attached joint tower at the installed attachment configuration decodes its bytes under the
installed joint geometry (`jointVerify` decodes first). -/
theorem decodeJoint_of_jointVerifyXR (lr : LeafRule) (H : HIn → Dig) (tags : Role → MTag) (key : Dig) (nttLog : ℕ)
    (t : Tr) (root : Dig) (w : List ZK60.B6b.TowerExec.SiteJ) (bytes : List UInt8) (t' : Tr)
    (h : jointVerifyXR lr H tags (InstalledProducer.attachmentCfg key nttLog) t root w bytes = some t') :
    ∃ first tail, decodeJoint OutWire.shield3bOutJointGeo bytes = some (first, tail) := by
  unfold jointVerifyXR jointVerifyR at h
  have hg : (InstalledProducer.attachmentCfg key nttLog).geo = OutWire.shield3bOutJointGeo := rfl
  cases hd : decodeJoint OutWire.shield3bOutJointGeo bytes with
  | none => simp [hg, hd] at h
  | some p => exact ⟨p.1, p.2, rfl⟩

/-- **OUT-C readback at the installed joint geometry, no decoder premise** (twin of
`EndpointWireReadback.emitJOut_readback` with `J := shield3bOutJointGeo`, `hJointDec` dropped): the emitted frame
decodes under `decodeJointOut` to the produced segment, the attached proof bytes WITH their decoded first rung and
tail, and the ending position tag; the stage verifier, census push and attached joint tower accept as before. -/
theorem emitJOutR_readbackI {Ω Source SrcC FP : Type}
    (lr : LeafRule) (A : InstalledProducer.WitnessAlgorithms Ω Source SrcC FP)
    (H : HIn → Dig) (tag : MTag) (tags : Role → MTag) (key : Dig) (nttLog : ℕ)
    (ω : Ω) (g : StageGeom)
    (V : OutcV) (roots : EndpointSlotRoots) (openings : OwnedEndpoints.LocalOpenings)
    (D : (s : ℕ) → Fp2 → ZK60.HonestClassify.SlotData (atLog V.bp V.bp.endpointLogN))
    (before : WireRun.RunState Source) (out : Bookends.FinalOut Source (List ZK60.B6b.TowerExec.SiteJ))
    (hgt : g.g.slots.length = g.g.terms.length)
    (hdom : g.g.maskDom ≤ 2 ^ 64) (henc : g.g.blk.encCols ≤ 2 ^ 64)
    (hEmit : emitJOutR lr H tag g OutWire.shield3bOutJointGeo WideExec.projectWide
      (attachVerifiedR lr A H tags key nttLog ω)
      (OwnedEndpoints.outc H V roots openings D) before = .ok out)
    (hSegProps : ∀ seg pairs c ending,
      OwnedEndpoints.outc H V roots openings D before = .ok (seg, pairs, c, ending) →
      ReadbackEndpoints.EndPaths V.blk.path seg ∧
      CoreCanon seg.core ∧ CoreShape g.g seg.core ∧
      FirstColRootR lr H tag g.g.maskPath seg.core.maskOpen.columns seg.core.maskRoot ∧
      FirstColRootR lr H tag g.g.blk.path seg.core.aOpen.columns seg.core.aRoot ∧
      FirstColRootR lr H tag g.g.blk.path seg.core.hOpen.columns seg.core.hRoot) :
    ∃ seg rows first tail,
      OutWire.decodeJointOut g OutWire.shield3bOutJointGeo (expandOutR lr H tag g)
        before.binding (posTag H before.transcript) out.frame =
        .ok (seg, ⟨out.finished.proof, first, tail⟩, posTag H out.state.transcript) ∧
      jOutcVerify H V seg before.transcript = .ok ((rows, []), out.finished.afterEndpoint) ∧
      pushAll before.joint.census .outC rows = some out.finished.census ∧
      jointVerifyXR lr H tags (InstalledProducer.attachmentCfg key nttLog)
        out.finished.afterEndpoint (A.sourceRoot before.owner.sourceSeal.source)
        out.finished.wide out.finished.proof = some out.state.transcript := by
  obtain ⟨seg, pairs, claims, ending, hOutc, hWrite⟩ :=
    emitJOutR_local lr H tag g OutWire.shield3bOutJointGeo WideExec.projectWide
      (attachVerifiedR lr A H tags key nttLog ω)
      (OwnedEndpoints.outc H V roots openings D) before out hEmit
  obtain ⟨_, hFin, hEnc, _, _, hEndTr, _, _⟩ :=
    writeJOutFrameR_cuts lr H tag g OutWire.shield3bOutJointGeo WideExec.projectWide
      (attachVerifiedR lr A H tags key nttLog ω) before seg pairs claims ending out hWrite
  obtain ⟨hCenFin, _, hAfterEp, hAttach⟩ :=
    Bookends.finishJoint_trace WideExec.projectWide
      (attachVerifiedR lr A H tags key nttLog ω)
      before.owner.sourceSeal.source pairs claims ending out.finished hFin
  obtain ⟨hPath, hCan, hSh, hM0, hA0, hH0⟩ := hSegProps seg pairs claims ending hOutc
  obtain ⟨rows, hVer, hPush⟩ :=
    ReadbackEndpoints.writtenOutc_replay H V roots openings D before seg pairs claims ending hPath hOutc
  have hCenEq : out.finished.census = claims := by
    unfold finishCensusProjection censusFinish at hCenFin
    split at hCenFin
    · split at hCenFin
      · exact (Option.some.inj hCenFin).symm
      · simp at hCenFin
    · simp at hCenFin
  have hJVer : jointVerifyXR lr H tags (InstalledProducer.attachmentCfg key nttLog)
      out.finished.afterEndpoint (A.sourceRoot before.owner.sourceSeal.source)
      out.finished.wide out.finished.proof = some out.finished.afterTower := by
    unfold attachVerifiedR at hAttach
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hAttach
    obtain ⟨bytes, _, ended, hJv, hEq⟩ := hAttach
    obtain ⟨rfl, rfl⟩ := hEq
    rw [hAfterEp]
    exact hJv
  obtain ⟨first, tail, hJDec⟩ := decodeJoint_of_jointVerifyXR lr H tags key nttLog _ _ _ _ _ hJVer
  have hDec := decodeJointOutR_of_encode lr H tag g OutWire.shield3bOutJointGeo seg
    out.finished.proof before.binding (posTag H before.transcript) (posTag H out.finished.afterTower) out.frame
    first tail hgt hdom henc hCan hSh hJDec hM0 hA0 hH0 hEnc
  refine ⟨seg, rows, first, tail, ?_, ?_, ?_, ?_⟩
  · rw [hEndTr]; exact hDec
  · rw [hAfterEp]; exact hVer
  · rw [hCenEq]; exact hPush
  · rw [hEndTr]; exact hJVer

/-- **The installed OUT-C opener's output** (route (b)): the paths pre-checks, the canonical opening words, and the
three first columns authenticating to the head's roots. -/
theorem outcSegPropsR {Source : Type} (lr : LeafRule) (H : HIn → Dig) (tag : MTag) {K : Type} [Field K] [Algebra GF K] (U : K)
    (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (V : OutcV) (tb : OpeningBackends.StageTables)
    (D : (s : ℕ) → Fp2 → ZK60.HonestClassify.SlotData (atLog V.bp V.bp.endpointLogN))
    (entered : WireRun.RunState Source) (seg : StageSeg) (pairs : LivePairs) (c : Census) (ending : Tr)
    (hA : TableOk tb.a) (hH : ∀ ch, TableOk (tb.h ch))
    (hblk : DimOf V.pub.lt V.blk)
    (hSlots : SlotsCanonOut H V (endpointFromR lr H tag U hbij V.lay.ns
      (OpeningBackends.CommitShape.ofStage V.pub.lt V.blk) tb).roots D)
    (hw : OwnedEndpoints.outc H V
      (endpointFromR lr H tag U hbij V.lay.ns (OpeningBackends.CommitShape.ofStage V.pub.lt V.blk) tb).roots
      (endpointFromR lr H tag U hbij V.lay.ns
        (OpeningBackends.CommitShape.ofStage V.pub.lt V.blk) tb).openings
      D entered = .ok (seg, pairs, c, ending)) :
    ReadbackEndpoints.EndPaths V.blk.path seg
      ∧ CoreCanon seg.core
      ∧ FirstColRootR lr H tag Block.W16R2.maskPath seg.core.maskOpen.columns seg.core.maskRoot
      ∧ FirstColRootR lr H tag V.blk.path seg.core.aOpen.columns seg.core.aRoot
      ∧ FirstColRootR lr H tag V.blk.path seg.core.hOpen.columns seg.core.hRoot := by
  obtain ⟨slots, written, read, opened, hx, ho, rfl⟩ := outcCuts H V _ _ D entered seg pairs c ending hw
  have hsl := hSlots _ _ _ _ slots written hx
  obtain ⟨-, hm, -, ha, -, hh⟩ := OpenerLaws.openMAH_cuts _ _ _ _ _ _ _ _ _ opened ho
  obtain ⟨mC, -, mP, mF⟩ := maskFromR_laws lr H tag U hbij V.lay.ns tb.m _ _ _ _ hm
  obtain ⟨hbd, hbq⟩ := hblk
  obtain ⟨aC, -, aP, aF⟩ := pcsFromR_laws lr H tag (OpeningBackends.CommitShape.ofStage V.pub.lt V.blk) V.blk
    hbd hbq tb.a hA.1 hA.2 _ _ _ _ ha
  obtain ⟨hC, -, hP, hF⟩ := pcsFromR_laws lr H tag (OpeningBackends.CommitShape.ofStage V.pub.lt V.blk) V.blk
    hbd hbq _ (hH _).1 (hH _).2 _ _ _ _ hh
  exact ⟨⟨aP "stage A" 0, hP "stage H" 0, mP "M" 0⟩, ⟨hsl, mC, aC, hC⟩, mF, aF, hF⟩

/-- The installed OUT-C opener table of a public instance (the `NativeWiring.algorithms` shape). -/
noncomputable abbrev outAlgsR {PB : Type} (lr : LeafRule) (H : HIn → Dig) (P : PublicInstance PB) {K : Type} [Field K] [Algebra GF K]
    (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (tb : OpeningBackends.StageTables) :
    OpeningBackends.EndpointAlgorithms :=
  endpointFromR lr H P.maskTag U hbij P.output.lay.ns
    (OpeningBackends.CommitShape.ofStage P.output.pub.lt P.output.blk) tb

/-- **`WriterShapeOut.emitJOut_readbackN1` at the leaf-rule openers, read through `runStepsR lr`'s `decodeOut`**:
`EndPaths`, `CoreCanon` (mask, `A`, `H`) and every `FirstColRoot` by route (b) (`outcSegProps`); `CoreShape` and
`hgt` by route (a) (`validate_shape` of the OUT-C writer's own check); `hdom` by evaluation. Remaining: DATA premises
on the witness tables, the public `DimOf` and `encCols` facts, and the INTERIM `SlotsCanonOut`. -/
theorem emitJOutR_readbackN1 {PB Ω Source SrcC FP : Type}
    (lr : LeafRule) (A : InstalledProducer.WitnessAlgorithms Ω Source SrcC FP)
    (H : HIn → Dig) (P : PublicInstance PB) (ω : Ω)
    {K : Type} [Field K] [Algebra GF K] (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (tb : OpeningBackends.StageTables)
    (D : (s : ℕ) → Fp2 → ZK60.HonestClassify.SlotData (atLog P.output.bp P.output.bp.endpointLogN))
    (before : WireRun.RunState Source) (out : Bookends.FinalOut Source (List ZK60.B6b.TowerExec.SiteJ))
    (hA : TableOk tb.a) (hH : ∀ ch, TableOk (tb.h ch))
    (hblk : DimOf P.output.pub.lt P.output.blk) (henc : P.output.blk.encCols ≤ 2 ^ 64)
    (hSlots : SlotsCanonOut H P.output (outAlgsR lr H P U hbij tb).roots D)
    (hEmit : emitJOutR lr H P.maskTag (OutWire.jOutStageGeom P.output.pub P.output.geo.bLogN P.output.blk)
      OutWire.shield3bOutJointGeo WideExec.projectWide
      (attachVerifiedR lr A H P.tags P.jointKey P.nttLog ω)
      (OwnedEndpoints.outc H P.output (outAlgsR lr H P U hbij tb).roots (outAlgsR lr H P U hbij tb).openings D) before =
        .ok out) :
    ∃ seg rows att,
      (runStepsR lr H P).decodeOut out.frame before.binding (posTag H before.transcript) =
        some (seg, att, posTag H out.state.transcript) ∧
      att.bytes = out.finished.proof ∧
      jOutcVerify H P.output seg before.transcript = .ok ((rows, []), out.finished.afterEndpoint) ∧
      pushAll before.joint.census .outC rows = some out.finished.census ∧
      jointVerifyXR lr H P.tags (InstalledProducer.attachmentCfg P.jointKey P.nttLog)
        out.finished.afterEndpoint (A.sourceRoot before.owner.sourceSeal.source)
        out.finished.wide out.finished.proof = some out.state.transcript := by
  obtain ⟨seg0, pairs0, claims0, ending0, hOut0, hWrite⟩ :=
    emitJOutR_local lr _ _ _ _ _ _ _ before out hEmit
  have hVal := (writeJOutFrameR_cuts lr _ _ _ _ _ _ before seg0 pairs0 claims0 ending0 out hWrite).1
  obtain ⟨hgt, hsh, -, -⟩ := validate_shape _ _ hVal
  have hdom : (OutWire.jOutStageGeom P.output.pub P.output.geo.bLogN P.output.blk).g.maskDom ≤ 2 ^ 64 := by
    show Block.W16R2.maskDom ≤ 2 ^ 64
    decide
  obtain ⟨seg, rows, first, tail, hDec, hVer, hPush, hJ⟩ :=
    emitJOutR_readbackI lr A H P.maskTag P.tags P.jointKey P.nttLog ω _ P.output _ _ D before out hgt.symm hdom henc
      hEmit (fun seg pairs c ending hOutc => by
        have hEq : seg = seg0 := congrArg Prod.fst (Except.ok.inj (hOutc.symm.trans hOut0))
        subst hEq
        obtain ⟨hP, hCan, hM0, hA0, hH0⟩ :=
          outcSegPropsR lr H P.maskTag U hbij P.output tb D before seg pairs c ending hA hH hblk hSlots hOutc
        exact ⟨hP, hCan, hsh, hM0, hA0, hH0⟩)
  refine ⟨seg, rows, ⟨out.finished.proof, first, tail⟩, ?_, rfl, hVer, hPush, hJ⟩
  show (OutWire.decodeJointOut (OutWire.jOutStageGeom P.output.pub P.output.geo.bLogN P.output.blk)
    OutWire.shield3bOutJointGeo (expandOutR lr H P.maskTag (OutWire.jOutStageGeom P.output.pub P.output.geo.bLogN
      P.output.blk)) before.binding (posTag H before.transcript) out.frame).toOption = _
  rw [hDec]
  rfl

/-- **`WriterShapeOut.emitJOut_readbackN1` with the interim `SlotsCanonOut` discharged** by the slot data's
canonicity law. -/
theorem emitJOutR_readbackN2 {PB Ω Source SrcC FP : Type}
    (lr : LeafRule) (A : InstalledProducer.WitnessAlgorithms Ω Source SrcC FP)
    (H : HIn → Dig) (P : PublicInstance PB) (ω : Ω)
    {K : Type} [Field K] [Algebra GF K] (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (tb : OpeningBackends.StageTables)
    (D : (s : ℕ) → Fp2 → SlotData (atLog P.output.bp P.output.bp.endpointLogN))
    (before : WireRun.RunState Source) (out : Bookends.FinalOut Source (List ZK60.B6b.TowerExec.SiteJ))
    (hA : TableOk tb.a) (hH : ∀ ch, TableOk (tb.h ch))
    (hblk : DimOf P.output.pub.lt P.output.blk) (henc : P.output.blk.encCols ≤ 2 ^ 64)
    (hD : ∀ s x, DataCanon (D s x))
    (hEmit : emitJOutR lr H P.maskTag (OutWire.jOutStageGeom P.output.pub P.output.geo.bLogN P.output.blk)
      OutWire.shield3bOutJointGeo WideExec.projectWide
      (attachVerifiedR lr A H P.tags P.jointKey P.nttLog ω)
      (OwnedEndpoints.outc H P.output (outAlgsR lr H P U hbij tb).roots
        (outAlgsR lr H P U hbij tb).openings D) before = .ok out) :
    ∃ seg rows att,
      (runStepsR lr H P).decodeOut out.frame before.binding
        (posTag H before.transcript) = some (seg, att, posTag H out.state.transcript) ∧
      att.bytes = out.finished.proof ∧
      jOutcVerify H P.output seg before.transcript = .ok ((rows, []), out.finished.afterEndpoint) ∧
      pushAll before.joint.census .outC rows = some out.finished.census ∧
      jointVerifyXR lr H P.tags (InstalledProducer.attachmentCfg P.jointKey P.nttLog)
        out.finished.afterEndpoint (A.sourceRoot before.owner.sourceSeal.source)
        out.finished.wide out.finished.proof = some out.state.transcript :=
  emitJOutR_readbackN1 lr A H P ω U hbij tb D before out hA hH hblk henc
    (slotsCanonOut_of_data H P.output _ D hD) hEmit


/-! ## Non-vacuity -/

/-- Non-vacuity. Fixture: attachment bytes; premise: they are empty; conclusion: they do not decode under the
installed joint geometry, so the leaf-rule joint check refuses them at every oracle, transcript, root and sites
(`decodeJoint_of_jointVerifyXR`, failure control). -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := List UInt8
  premises b := b = []
  honestAccepts b := decodeJoint OutWire.shield3bOutJointGeo b = none
    ∧ ∀ (lr : LeafRule) (H : HIn → Dig) (tags : Role → MTag) (key : Dig) (nttLog : ℕ) (t : Tr) (root : Dig)
      (w : List ZK60.B6b.TowerExec.SiteJ),
      jointVerifyXR lr H tags (InstalledProducer.attachmentCfg key nttLog) t root w b = none

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  have hd : decodeJoint OutWire.shield3bOutJointGeo [] = none := rfl
  refine ⟨[], rfl, hd, fun lr H tags key nttLog t root w => ?_⟩
  cases hv : jointVerifyXR lr H tags (InstalledProducer.attachmentCfg key nttLog) t root w [] with
  | none => rfl
  | some t' =>
    obtain ⟨first, tail, h⟩ := decodeJoint_of_jointVerifyXR lr H tags key nttLog t root w [] t' hv
    rw [hd] at h
    cases h

end ZK60.Lib.SegmentRun.JHonest.EndpointOutRJ
