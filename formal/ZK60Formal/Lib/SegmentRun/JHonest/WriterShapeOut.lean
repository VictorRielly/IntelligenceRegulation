/-
Review note N1 at the installed OUT-C endpoint: the OUT-C twin of `WriterShape.emitJIn_readbackN1`.

1. `outcSegProps` (route (b), from what the installed honest openers emit): for `OwnedEndpoints.outc` at the installed
   openers (`OpeningBackends.endpointFrom`), the paths pre-checks (`EndPaths`), the canonical words of `M`, `A`, `H`, and
   `FirstColRoot` of `M`, `A`, `H` (to the head's roots). DATA premises on the witness tables only and the public
   `DimOf` fact of the stage `Dim`. INTERIM premise (ruling (c)): `SlotsCanonOut`, the canonicity law of the owned
   OUT-C slot producer alone.
2. `emitJOut_readbackN1`: `EndpointWireReadbackI.emitJOut_readbackPub` at the installed openers with `hSegProps`,
   `hgt` and `hdom` discharged: `CoreShape` and `hgt` by route (a) (the OUT-C writer's own shape check,
   `Bookends.writeJOutFrame_cuts`), the rest by `outcSegProps`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.WriterShape
import ZK60Formal.Lib.SegmentRun.JHonest.EndpointWireReadbackI

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace ZK60.Lib.SegmentRun.JHonest.WriterShapeOut

open ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Run
open ZK60.HonestOpen (Table)
open ZK60.Circuit (GF)
open ZK60.ProtocolClassify (ex_bind_ok_iff)
open ZK60.Lib.SegmentRun.JHonest.WireVerify (PublicInstance)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunPub (runStepsPub)
open ZK60.B6b.TowerExec (jointVerifyX)
open ZK60.Lib.SegmentRun.JHonest.WriterShape (TableOk DimOf validate_shape)

/-- INTERIM (ruling (c)): the owned OUT-C slot producer's words are canonical. A law of the slot producer alone
(`OwnedSchedule.ownedOutcSlots`), not of the stage output or of any verifier; open under route (b). -/
def SlotsCanonOut (H : HIn → Dig) (V : OutcV) (roots : EndpointSlotRoots)
    (D : (s : ℕ) → Fp2 → ZK60.HonestClassify.SlotData (atLog V.bp V.bp.endpointLogN)) : Prop :=
  ∀ prepared pairs census t slots cur,
    OwnedSchedule.ownedOutcSlots H V roots D prepared pairs census t = .ok (slots, cur) → ∀ p ∈ slots, SlotCanon p

/-- The successful OUT-C transition's cuts: the owned slot run, the opening sequence at the head, and the segment
written from them. -/
theorem outcCuts {Source : Type} (H : HIn → Dig) (V : OutcV) (roots : EndpointSlotRoots)
    (openings : OwnedEndpoints.LocalOpenings)
    (D : (s : ℕ) → Fp2 → ZK60.HonestClassify.SlotData (atLog V.bp V.bp.endpointLogN))
    (entered : WireRun.RunState Source) (seg : StageSeg) (pairs : LivePairs) (c : Census) (ending : Tr)
    (hw : OwnedEndpoints.outc H V roots openings D entered = .ok (seg, pairs, c, ending)) :
    ∃ (slots : List SlotProof) (written read : OwnedSchedule.SlotCursor) (opened : OwnedEndpoints.Opened),
      OwnedSchedule.ownedOutcSlots H V roots D entered.owner.sourceSeal.prepared entered.owner.pairs
          entered.joint.census entered.transcript = .ok (slots, written) ∧
      OwnedEndpoints.openM_A_H openings (V.checkOpening H) (V.maskVerify H) (V.pcsVerify H)
          (jOutcSlotHead H V roots entered.transcript) V.lay.nFunctionals true V.lay.logupSumClaim read = .ok opened ∧
      seg = ⟨none, opened.core (jOutcSlotHead H V roots entered.transcript) slots, []⟩ := by
  unfold OwnedEndpoints.outc at hw
  dsimp only at hw
  generalize hLocal : OwnedSchedule.ownedOutcSlots H V roots D entered.owner.sourceSeal.prepared entered.owner.pairs
    entered.joint.census entered.transcript = localResult at hw
  simp only [ex_bind_ok_iff] at hw
  obtain ⟨⟨slots, written⟩, hp, native, _, read, _, opened, ho, hw⟩ := hw
  split at hw
  · cases hw
  · simp only [Except.ok.injEq, Prod.mk.injEq] at hw
    obtain ⟨hs, -, -, -⟩ := hw
    have hValue : localResult = .ok (slots, written) := by
      clear hLocal
      cases localResult with
      | error e => cases hp
      | ok value =>
        cases hp
        rfl
    exact ⟨slots, written, read, opened, hValue, ho, hs.symm⟩

/-- **The installed OUT-C opener's output** (route (b)): the paths pre-checks, the canonical opening words, and the
three first columns authenticating to the head's roots. -/
theorem outcSegProps {Source : Type} (H : HIn → Dig) (tag : MTag) {K : Type} [Field K] [Algebra GF K] (U : K)
    (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (V : OutcV) (tb : OpeningBackends.StageTables)
    (D : (s : ℕ) → Fp2 → ZK60.HonestClassify.SlotData (atLog V.bp V.bp.endpointLogN))
    (entered : WireRun.RunState Source) (seg : StageSeg) (pairs : LivePairs) (c : Census) (ending : Tr)
    (hA : TableOk tb.a) (hH : ∀ ch, TableOk (tb.h ch))
    (hblk : DimOf V.pub.lt V.blk)
    (hSlots : SlotsCanonOut H V (OpeningBackends.endpointFrom H tag U hbij V.lay.ns
      (OpeningBackends.CommitShape.ofStage V.pub.lt V.blk) tb).roots D)
    (hw : OwnedEndpoints.outc H V
      (OpeningBackends.endpointFrom H tag U hbij V.lay.ns (OpeningBackends.CommitShape.ofStage V.pub.lt V.blk) tb).roots
      (OpeningBackends.endpointFrom H tag U hbij V.lay.ns
        (OpeningBackends.CommitShape.ofStage V.pub.lt V.blk) tb).openings
      D entered = .ok (seg, pairs, c, ending)) :
    ReadbackEndpoints.EndPaths V.blk.path seg
      ∧ CoreCanon seg.core
      ∧ InWire.FirstColRoot H tag Block.W16R2.maskPath seg.core.maskOpen.columns seg.core.maskRoot
      ∧ InWire.FirstColRoot H tag V.blk.path seg.core.aOpen.columns seg.core.aRoot
      ∧ InWire.FirstColRoot H tag V.blk.path seg.core.hOpen.columns seg.core.hRoot := by
  obtain ⟨slots, written, read, opened, hx, ho, rfl⟩ := outcCuts H V _ _ D entered seg pairs c ending hw
  have hsl := hSlots _ _ _ _ slots written hx
  obtain ⟨-, hm, -, ha, -, hh⟩ := OpenerLaws.openMAH_cuts _ _ _ _ _ _ _ _ _ opened ho
  obtain ⟨mC, -, mP, mF⟩ := OpenerLaws.maskFrom_laws H tag U hbij V.lay.ns tb.m _ _ _ _ hm
  obtain ⟨hbd, hbq⟩ := hblk
  obtain ⟨aC, -, aP, aF⟩ := OpenerLaws.pcsFrom_laws H tag (OpeningBackends.CommitShape.ofStage V.pub.lt V.blk) V.blk
    hbd hbq tb.a hA.1 hA.2 _ _ _ _ ha
  obtain ⟨hC, -, hP, hF⟩ := OpenerLaws.pcsFrom_laws H tag (OpeningBackends.CommitShape.ofStage V.pub.lt V.blk) V.blk
    hbd hbq _ (hH _).1 (hH _).2 _ _ _ _ hh
  exact ⟨⟨aP "stage A" 0, hP "stage H" 0, mP "M" 0⟩, ⟨hsl, mC, aC, hC⟩, mF, aF, hF⟩

/-- The installed OUT-C opener table of a public instance (the `NativeWiring.algorithms` shape). -/
noncomputable abbrev outAlgs {PB : Type} (H : HIn → Dig) (P : PublicInstance PB) {K : Type} [Field K] [Algebra GF K]
    (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (tb : OpeningBackends.StageTables) :
    OpeningBackends.EndpointAlgorithms :=
  OpeningBackends.endpointFrom H P.maskTag U hbij P.output.lay.ns
    (OpeningBackends.CommitShape.ofStage P.output.pub.lt P.output.blk) tb

/-- **`EndpointWireReadbackI.emitJOut_readbackPub` at the installed openers with `hSegProps` discharged**:
`EndPaths`, `CoreCanon` (mask, `A`, `H`) and every `FirstColRoot` by route (b) (`outcSegProps`); `CoreShape` and
`hgt` by route (a) (`validate_shape` of the OUT-C writer's own check); `hdom` by evaluation. Remaining: DATA premises
on the witness tables, the public `DimOf` and `encCols` facts, and the INTERIM `SlotsCanonOut`. -/
theorem emitJOut_readbackN1 {PB Ω Source SrcC FP : Type}
    (A : InstalledProducer.WitnessAlgorithms Ω Source SrcC FP)
    (H : HIn → Dig) (P : PublicInstance PB) (ω : Ω)
    {K : Type} [Field K] [Algebra GF K] (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (tb : OpeningBackends.StageTables)
    (D : (s : ℕ) → Fp2 → ZK60.HonestClassify.SlotData (atLog P.output.bp P.output.bp.endpointLogN))
    (before : WireRun.RunState Source) (out : Bookends.FinalOut Source (List ZK60.B6b.TowerExec.SiteJ))
    (hA : TableOk tb.a) (hH : ∀ ch, TableOk (tb.h ch))
    (hblk : DimOf P.output.pub.lt P.output.blk) (henc : P.output.blk.encCols ≤ 2 ^ 64)
    (hSlots : SlotsCanonOut H P.output (outAlgs H P U hbij tb).roots D)
    (hEmit : Bookends.emitJOut H P.maskTag (OutWire.jOutStageGeom P.output.pub P.output.geo.bLogN P.output.blk)
      OutWire.shield3bOutJointGeo WideExec.projectWide
      (InstalledProducer.attachVerified A H P.tags P.jointKey P.nttLog ω)
      (OwnedEndpoints.outc H P.output (outAlgs H P U hbij tb).roots (outAlgs H P U hbij tb).openings D) before =
        .ok out) :
    ∃ seg rows att,
      (runStepsPub H P).decodeOut out.frame before.binding (posTag H before.transcript) =
        some (seg, att, posTag H out.state.transcript) ∧
      att.bytes = out.finished.proof ∧
      jOutcVerify H P.output seg before.transcript = .ok ((rows, []), out.finished.afterEndpoint) ∧
      pushAll before.joint.census .outC rows = some out.finished.census ∧
      jointVerifyX H P.tags (InstalledProducer.attachmentCfg P.jointKey P.nttLog)
        out.finished.afterEndpoint (A.sourceRoot before.owner.sourceSeal.source)
        out.finished.wide out.finished.proof = some out.state.transcript := by
  obtain ⟨seg0, pairs0, claims0, ending0, hOut0, hWrite⟩ :=
    Bookends.emitJOut_local _ _ _ _ _ _ _ before out hEmit
  have hVal := (Bookends.writeJOutFrame_cuts _ _ _ _ _ _ before seg0 pairs0 claims0 ending0 out hWrite).1
  obtain ⟨hgt, hsh, -, -⟩ := validate_shape _ _ hVal
  have hdom : (OutWire.jOutStageGeom P.output.pub P.output.geo.bLogN P.output.blk).g.maskDom ≤ 2 ^ 64 := by
    show Block.W16R2.maskDom ≤ 2 ^ 64
    decide
  refine EndpointWireReadbackI.emitJOut_readbackPub A H P ω _ _ D before out hgt.symm hdom henc hEmit ?_
  intro seg pairs c ending hOutc
  have hEq : seg = seg0 := congrArg Prod.fst (Except.ok.inj (hOutc.symm.trans hOut0))
  subst hEq
  obtain ⟨hP, hCan, hM0, hA0, hH0⟩ :=
    outcSegProps H P.maskTag U hbij P.output tb D before seg pairs c ending hA hH hblk hSlots hOutc
  exact ⟨hP, hCan, hsh, hM0, hA0, hH0⟩

/-! ## Witness and negative control -/

private def okTable : Table := ⟨[[Fp.new 3]], fun _ => [Fp.new 5], fun _ => ⟨List.replicate 32 0, by simp⟩⟩
private def raggedTable : Table := ⟨[[Fp.new 3]], fun _ => [], fun _ => ⟨List.replicate 32 0, by simp⟩⟩

/-- The DATA premise holds at a one-row table with a canonical column. -/
theorem okTable_ok : TableOk okTable :=
  ⟨fun _ x hx => by
    simp only [okTable, List.mem_singleton] at hx
    subst hx
    exact Fp.new_canon 5, fun _ => rfl⟩

/-- The public `Dim` fact holds at a small `Dim` (by evaluation). -/
theorem smallDim_ok : DimOf 1 ⟨1, 3, 4, 2⟩ := ⟨rfl, by decide⟩

/-- Negative control: a column shorter than the table's row list violates the DATA premise. -/
theorem raggedTable_bad : ¬ TableOk raggedTable := fun h => absurd (h.2 0) (by decide)

def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Table × Block.Dim
  premises x := x = (okTable, ⟨1, 3, 4, 2⟩)
  honestAccepts x := TableOk x.1 ∧ DimOf 1 x.2

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := ⟨(okTable, ⟨1, 3, 4, 2⟩), rfl, okTable_ok, smallDim_ok⟩

end ZK60.Lib.SegmentRun.JHonest.WriterShapeOut
