/-
The installed OUT-C writer's shape check passes on what the installed OUT-C producer writes (route (b) for the shape
conjunct of the last clause of `InstalledCover28Base.HonestSampleDetOk.hOutDet`).

FINDING 2: `hOutDet`'s last clause asks `InWire.validateStageWireShape` to pass at EVERY opening proof, which cannot
hold. Here it is PROVED for the segment `OwnedEndpoints.outc` returns at the installed openers
(`OpeningBackends.endpointFrom`):

1. `validate_outc_of`: the shape check passes on a core whose slots have the OUT-C geometry's shape (number `ns`) and
   whose openings have the stage `Dim`'s shapes (OUT-C writes no close).
2. `jOutcSlots_shape`: the slot proofs an accepting OUT-C slot loop read have that shape.
3. `outc_validate_ok`: those facts hold of `outc`'s output: the slot proofs were read by the accepting slot loop inside
   `outc` and number `ns` (the owned slot loop); the openings are the honest openers' (`OpenerLaws`), their group
   counts fixed by the producer's own `checkOpening` calls.

Premises of `outc_validate_ok`: DATA on the witness tables (`TableOk`, row counts) and PUBLIC instance facts
(`DimOf V.pub.lt V.blk`, `V.lay.logN = V.pub.lt`). None is about any proof object.

Non-vacuity: a core built to an OUT-C geometry's shape meets `validate_outc_of`'s premises and passes; failure
fixture: one stray slot is refused.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.InEncodeHonest
import ZK60Formal.Lib.SegmentRun.JHonest.OutWire
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false

namespace ZK60.Lib.SegmentRun.JHonest.OutValidateHonest

open ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Run
open ZK60.HonestOpen (Table)
open ZK60.Circuit (GF)
open ZK60.Lib.SegmentRun.JHonest.WriterShape (TableOk DimOf)
open ZK60.Lib.SegmentRun.JHonest.InEncodeHonest (MaskShape shapedSlot shapedCol shapedOpening shapedOpening_shape)
open private slotShapeOk columnShape openingShape from ZK60Formal.Lib.SegmentRun.JHonest.InWire
open private zip3_all openingShape_of hidingShape_congr from ZK60Formal.Lib.SegmentRun.JHonest.InEncodeHonest
open private liftLocal from ZK60Formal.Lib.SegmentRun.JHonest.OwnedEndpoints

/-! ## 1. The writer's shape check on a shaped OUT-C core -/

/-- **The OUT-C writer's own shape check passes** on a core whose slots have the stage geometry's shape at their
index (and number `ns`) and whose openings have the stage `Dim`'s shapes. -/
theorem validate_outc_of (V : OutcV) (core : Core)
    (hsl : core.slots.length = V.lay.ns)
    (hshape : ∀ (i : ℕ) (p : SlotProof), core.slots[i]? = some p →
      p.rounds.length = (V.geom.slots.getD i (0, 0, 0)).1 + (V.geom.slots.getD i (0, 0, 0)).2.1 ∧
        (∀ rd ∈ p.rounds, rd.length = (V.geom.slots.getD i (0, 0, 0)).2.2 + 1) ∧
        p.terms.length = V.geom.terms.getD i 0)
    (hM : MaskShape V.lay.ns core.maskOpen)
    (hA : HidingShape V.blk outcAGroups V.lay.aRows core.aOpen)
    (hH : HidingShape V.blk outcHGroups V.lay.hRows core.hOpen) :
    InWire.validateStageWireShape (OutWire.jOutStageGeom V.pub V.geo.bLogN V.blk) ⟨none, core, []⟩ = .ok () := by
  have hgs : V.geom.slots.length = V.lay.ns := by
    show V.lay.geomSlots.length = V.lay.sched.slots.length
    simp [Lay.geomSlots]
  have hgt : V.geom.terms.length = V.lay.ns := by
    show V.lay.geomTerms.length = V.lay.sched.slots.length
    simp [Lay.geomTerms]
  have hall : ((V.geom.slots.zip V.geom.terms).zip core.slots).all (fun x => slotShapeOk x.1 x.2) = true := by
    refine zip3_all _ _ _ _ (fun i a b c ha hb hc => ?_)
    obtain ⟨h1, h2, h3⟩ := hshape i c hc
    rw [List.getD_eq_getElem?_getD, ha, Option.getD_some] at h1 h2
    rw [List.getD_eq_getElem?_getD, hb, Option.getD_some] at h3
    obtain ⟨m, e, d⟩ := a
    simp only [slotShapeOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    exact ⟨⟨h1, h3⟩, h2⟩
  obtain ⟨mq, mp, mc, mcols⟩ := hM
  have hmask : (decide (core.maskOpen.q.length = V.geom.maskVec ∧ core.maskOpen.prox.length = V.geom.maskVec ∧
      core.maskOpen.columns.length = V.geom.maskChecks) &&
      core.maskOpen.columns.all (columnShape V.geom.maskDom V.geom.mRows V.geom.maskPath)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, columnShape]
    exact ⟨⟨mq, mp, mc⟩, mcols⟩
  unfold InWire.validateStageWireShape OutWire.jOutStageGeom
  dsimp only
  set G := mGeom (outcLay V.pub V.geo.bLogN) V.blk outcAGroups outcHGroups with hG
  have hgs2 : G.slots.length = V.lay.ns := hgs
  have hgt2 : G.terms.length = V.lay.ns := hgt
  have hall2 : ((G.slots.zip G.terms).zip core.slots).all (fun x => slotShapeOk x.1 x.2) = true := hall
  have hmask2 : (decide (core.maskOpen.q.length = G.maskVec ∧ core.maskOpen.prox.length = G.maskVec ∧
      core.maskOpen.columns.length = G.maskChecks) &&
      core.maskOpen.columns.all (columnShape G.maskDom G.mRows G.maskPath)) = true := hmask
  have oA : openingShape G.blk G.aGroups G.aRows core.aOpen = true := openingShape_of _ _ _ _ hA
  have oH : openingShape G.blk G.hGroups G.hRows core.hOpen = true := openingShape_of _ _ _ _ hH
  rw [ite_eq_right (by simp [hsl, hgs2, hgt2]), ite_eq_right (by simp only [hall2, Bool.not_true]; decide),
    ite_eq_right (by simp)]
  rw [hmask2, oA, oH]
  rfl

/-! ## 2. The producer's output -/

/-- **An accepting OUT-C slot loop read slot proofs of the stage geometry's shape**. -/
theorem jOutcSlots_shape (H : HIn → Dig) (V : OutcV) (core : Core) (t : Tr)
    (x : List Fp2 × List SlotRec × Acc × List (Lane × TermClaim) × Tr) (h : jOutcSlots H V core t = .ok x) :
    ∀ (i : ℕ) (p : SlotProof), core.slots[i]? = some p →
      p.rounds.length = (slotShape V.bp i).1 + (slotShape V.bp i).2.1 ∧
        (∀ rd ∈ p.rounds, rd.length = (slotShape V.bp i).2.2 + 1) ∧ p.terms.length = slotTerms V.bp i := by
  unfold jOutcSlots at h
  dsimp only at h
  split at h
  · rename_i r hr
    intro i p hp
    have h0 := SlotWireShape.jStSlotsLoop_shape H V.bp _ jOutcSel _ _ _ core.slots [] 0 {} [] _ r hr i p hp
    simp only [Nat.zero_add] at h0
    exact h0
  · cases h

private theorem liftLocal_eq_ok {A : Type} (what : String) (x : Except Unit A) (y : A)
    (h : liftLocal what x = .ok y) : x = .ok y := by
  cases x with
  | error _ => cases h
  | ok a => cases h; rfl

private theorem ownedOutcSlots_length (H : HIn → Dig) (V : OutcV) (roots : EndpointSlotRoots)
    (D : (s : ℕ) → Fp2 → ZK60.HonestClassify.SlotData (atLog V.bp V.bp.endpointLogN))
    (prepared : PreparedPairSource) (pairs : LivePairs) (census : Census) (t : Tr)
    (slots : List SlotProof) (cur : OwnedSchedule.SlotCursor)
    (h : OwnedSchedule.ownedOutcSlots H V roots D prepared pairs census t = .ok (slots, cur)) :
    slots.length = V.lay.ns := by
  unfold OwnedSchedule.ownedOutcSlots at h
  dsimp only at h
  split at h
  · cases h
  · exact InEncodeHonest.proveLoop_length H _ _ _ _ _ _ _ _ _ V.lay.ns 0 _ slots cur h

/-- **The OUT-C writer's own shape check passes on `outc`'s output at the installed openers**. -/
theorem outc_validate_ok {Source : Type} (H : HIn → Dig) (tag : MTag)
    {K : Type} [Field K] [Algebra GF K] (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (V : OutcV) (tb : OpeningBackends.StageTables)
    (D : (s : ℕ) → Fp2 → ZK60.HonestClassify.SlotData (atLog V.bp V.bp.endpointLogN))
    (entered : WireRun.RunState Source) (seg : StageSeg) (pairs : LivePairs) (c : Census) (ending : Tr)
    (hA : TableOk tb.a) (hH : ∀ ch, TableOk (tb.h ch))
    (hArows : tb.a.rows.length = V.lay.aRows) (hHrows : ∀ ch, (tb.h ch).rows.length = V.lay.hRows)
    (hblk : DimOf V.pub.lt V.blk) (hlogN : V.lay.logN = V.pub.lt)
    (hw : OwnedEndpoints.outc H V
      (OpeningBackends.endpointFrom H tag U hbij V.lay.ns (OpeningBackends.CommitShape.ofStage V.pub.lt V.blk) tb).roots
      (OpeningBackends.endpointFrom H tag U hbij V.lay.ns
        (OpeningBackends.CommitShape.ofStage V.pub.lt V.blk) tb).openings
      D entered = .ok (seg, pairs, c, ending)) :
    InWire.validateStageWireShape (OutWire.jOutStageGeom V.pub V.geo.bLogN V.blk) seg = .ok () := by
  unfold OwnedEndpoints.outc at hw
  dsimp only at hw
  simp only [ZK60.ProtocolClassify.ex_bind_ok_iff] at hw
  obtain ⟨⟨slots, written⟩, hp, native, hnat, read, hread, opened, ho, hw⟩ := hw
  split at hw
  · cases hw
  · simp only [Except.ok.injEq, Prod.mk.injEq] at hw
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hw
    have hown := liftLocal_eq_ok _ _ _ hp
    have hsl := ownedOutcSlots_length H V _ D _ _ _ _ slots written hown
    have hshape := jOutcSlots_shape H V _ _ native hnat
    obtain ⟨hfs, hm, hcA, ha, hcH, hh⟩ := OpenerLaws.openMAH_cuts _ _ _ _ _ _ _ _ _ opened ho
    obtain ⟨-, ⟨mq, mp, mc, mcols⟩, -, -⟩ := OpenerLaws.maskFrom_laws H tag U hbij V.lay.ns tb.m _ _ _ _ hm
    obtain ⟨hbd, hbq⟩ := hblk
    obtain ⟨-, aS, -, -⟩ := OpenerLaws.pcsFrom_laws H tag (OpeningBackends.CommitShape.ofStage V.pub.lt V.blk) V.blk
      hbd hbq tb.a hA.1 hA.2 _ _ _ _ ha
    obtain ⟨-, hS, -, -⟩ := OpenerLaws.pcsFrom_laws H tag (OpeningBackends.CommitShape.ofStage V.pub.lt V.blk) V.blk
      hbd hbq _ (hH _).1 (hH _).2 _ _ _ _ hh
    have gA := fun r => HonestShield.groupZclaims_length_of_checkOpeningExec H _ V.lay.logN r _ _ hcA
    have gH := fun r => HonestShield.groupZclaims_length_of_checkOpeningExec H _ V.lay.logN r _ _ hcH
    refine validate_outc_of V _ hsl ?_ ⟨mq, mp, mc, mcols⟩ ?_ ?_
    · intro i p hp
      exact hshape i p hp
    · refine hidingShape_congr aS ?_ hArows
      have := gA tb.a.rows.length
      rw [hlogN] at this
      exact this
    · refine hidingShape_congr hS ?_ (hHrows _)
      have := gH (tb.h (jOutcSlotHead H V (OpeningBackends.endpointFrom H tag U hbij V.lay.ns
        (OpeningBackends.CommitShape.ofStage V.pub.lt V.blk) tb).roots entered.transcript).draws).rows.length
      rw [hlogN] at this
      exact this

/-! ## 3. Non-vacuity and failure fixture -/

/-- A core of an OUT-C geometry's shape; `extra` appends one slot. -/
def shapedOutCore (V : OutcV) (extra : Bool) : Core :=
  ⟨zeroDig, zeroDig, zeroDig,
    (V.geom.slots.zip V.geom.terms).map shapedSlot ++ (if extra then [shapedSlot ((0, 0, 0), 0)] else []),
    ⟨List.replicate Block.W16R2.maskVec Fp2.zero, List.replicate Block.W16R2.maskVec Fp2.zero,
      List.replicate Block.W16R2.maskQ (shapedCol (2 * V.lay.ns + 4) Block.W16R2.maskPath)⟩,
    shapedOpening V.blk outcAGroups V.lay.aRows, shapedOpening V.blk outcHGroups V.lay.hRows⟩

/-- The shaped core passes the writer's shape check (through `validate_outc_of`); with an extra slot it is refused. -/
theorem shapedOutCore_validate (V : OutcV) (hb : 0 < V.blk.encCols) :
    InWire.validateStageWireShape (OutWire.jOutStageGeom V.pub V.geo.bLogN V.blk)
        ⟨none, shapedOutCore V false, []⟩ = .ok () ∧
      InWire.validateStageWireShape (OutWire.jOutStageGeom V.pub V.geo.bLogN V.blk)
        ⟨none, shapedOutCore V true, []⟩ = .error "token I/O wire: slot count" := by
  have hgs : V.geom.slots.length = V.lay.ns := by
    show V.lay.geomSlots.length = V.lay.sched.slots.length
    simp [Lay.geomSlots]
  have hgt : V.geom.terms.length = V.lay.ns := by
    show V.lay.geomTerms.length = V.lay.sched.slots.length
    simp [Lay.geomTerms]
  have hlen : ((V.geom.slots.zip V.geom.terms).map shapedSlot).length = V.lay.ns := by
    rw [List.length_map, List.length_zip, hgs, hgt, Nat.min_self]
  constructor
  · refine validate_outc_of V _ ?_ ?_ ?_ (shapedOpening_shape _ _ _ hb) (shapedOpening_shape _ _ _ hb)
    · simpa [shapedOutCore] using hlen
    · intro i p hp
      simp only [shapedOutCore, Bool.false_eq_true, ↓reduceIte, List.append_nil, List.getElem?_map,
        Option.map_eq_some_iff] at hp
      obtain ⟨⟨a, b⟩, hab, rfl⟩ := hp
      rw [List.getElem?_zip_eq_some] at hab
      obtain ⟨ha, hb'⟩ := hab
      rw [List.getD_eq_getElem?_getD, ha, Option.getD_some, List.getD_eq_getElem?_getD, hb', Option.getD_some]
      refine ⟨List.length_replicate, fun rd hrd => ?_, List.length_replicate⟩
      rw [List.eq_of_mem_replicate hrd]
      exact List.length_replicate
    · refine ⟨List.length_replicate, List.length_replicate, List.length_replicate, fun col hcol => ?_⟩
      rw [List.eq_of_mem_replicate hcol]
      exact ⟨show 0 < 4096 by norm_num, List.length_replicate, List.length_replicate⟩
  · unfold InWire.validateStageWireShape
    have hgs' : (OutWire.jOutStageGeom V.pub V.geo.bLogN V.blk).g.slots.length = V.lay.ns := hgs
    rw [ite_eq_left (by simp [shapedOutCore, hlen, hgs'])]

/-- Non-vacuity: at an OUT-C geometry whose `Dim` has columns, the shaped core meets `validate_outc_of`'s premises and
the writer's check accepts it (failure fixture: one stray slot is refused). -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := OutcV
  premises V := 0 < V.blk.encCols
  honestAccepts V := InWire.validateStageWireShape (OutWire.jOutStageGeom V.pub V.geo.bLogN V.blk)
      ⟨none, shapedOutCore V false, []⟩ = .ok () ∧
    InWire.validateStageWireShape (OutWire.jOutStageGeom V.pub V.geo.bLogN V.blk)
      ⟨none, shapedOutCore V true, []⟩ = .error "token I/O wire: slot count"

private def fxOutV : OutcV :=
  ⟨⟨1, 1, 1, 1, 0, 0, 0, 0, 0, 0, [], zeroDig, 0, 0⟩, ⟨1, 1, 1, 1, 0⟩, ⟨1, 1, 2, 0⟩, ⟨1, 1, 2, 0⟩, 0,
    fun _ _ _ _ t => .ok t, fun _ _ _ _ _ t => .ok t, fun _ _ _ _ t => .ok t⟩

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨fxOutV, show 0 < 2 by decide, shapedOutCore_validate fxOutV (show 0 < 2 by decide)⟩

end ZK60.Lib.SegmentRun.JHonest.OutValidateHonest
