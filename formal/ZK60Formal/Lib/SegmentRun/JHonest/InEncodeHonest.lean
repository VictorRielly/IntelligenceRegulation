/-
The installed IN-C writer succeeds on what the installed IN-C producer writes (route (b) for the encoder clause of
`InstalledCover28Base.HonestSampleDetOk.hInDet`).

FINDING 2: `hInDet`'s last clause asks `InWire.encodeInstalledJIn` to succeed at EVERY opening proof, which cannot
hold. Here the writer's success is PROVED for the segment `OwnedEndpoints.inc` returns at the installed openers
(`OpeningBackends.endpointFrom`, `tokenFrom`):

1. `validate_inc_of`: the writer's own shape check passes on a core whose slots have the stage geometry's shape and
   whose openings have the stage `Dim`s' shapes.
2. `inc_validate_ok`: those facts hold of `inc`'s output: the slot proofs were read by the accepting J slot loop
   inside `inc` (`SlotWireShape.jStSlotsLoop_shape`) and number `ns` (the owned slot loop); the openings are the honest
   openers' (`OpenerLaws.maskFrom_laws`, `pcsFrom_laws`), their group counts fixed by the producer's own
   `checkOpening` calls (`HonestShield.groupZclaims_length_of_checkOpeningExec`) and by the producer's own token
   check (one claim).
3. `inc_encode_ok`: with `HonestGroups` (the four retained groups) and `InEncodeTotal.encodeInstalledJIn_total`, the
   writer accepts.

Premises of `inc_encode_ok`: DATA on the witness tables (`TableOk`, row counts) and PUBLIC instance facts (the stage
`Dim`s carry the commit shapes, `lay.logN = pub.lt`, the token `Dim`'s column count fits `u64`, each retained group's
native bound below `2^32`). None is about any proof object.

Non-vacuity: `validate_inc_of`'s premises hold of a core built to the installed IN-C geometry's shape (any `IncV`
whose `Dim`s have columns), and the writer's check accepts it; failure fixture: one stray slot is refused.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.SlotWireShape
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false

namespace ZK60.Lib.SegmentRun.JHonest.InEncodeHonest

open ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Run
open ZK60.HonestOpen (Table)
open ZK60.Circuit (GF)
open ZK60.Lib.SegmentRun.JHonest.InEncodeTotal (GroupRetained)
open ZK60.Lib.SegmentRun.JHonest.WriterShape (TableOk DimOf)
open private slotShapeOk columnShape openingShape from ZK60Formal.Lib.SegmentRun.JHonest.InWire

/-! ## 1. The writer's shape check -/

private theorem zip3_all {α β γ : Type} (f : (α × β) × γ → Bool) :
    ∀ (A : List α) (B : List β) (C : List γ),
      (∀ (i : ℕ) a b c, A[i]? = some a → B[i]? = some b → C[i]? = some c → f ((a, b), c) = true) →
      ((A.zip B).zip C).all f = true
  | [], _, _, _ => rfl
  | _ :: _, [], _, _ => rfl
  | _ :: _, _ :: _, [], _ => rfl
  | a :: as, b :: bs, c :: cs, h => by
    simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true]
    exact ⟨h 0 a b c rfl rfl rfl, zip3_all f as bs cs (fun i a' b' c' ha hb hc => h (i + 1) a' b' c' ha hb hc)⟩

private theorem openingShape_of (d : Dim) (groups rows : ℕ) (o : Block.OpeningZk) (h : HidingShape d groups rows o) :
    openingShape d groups rows o = true := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  simp only [openingShape, columnShape, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  exact ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩

/-- The mask opening's shape at the stage's `M` geometry with `S` slots. -/
def MaskShape (S : ℕ) (m : Block.MaskOpening) : Prop :=
  m.q.length = Block.W16R2.maskVec ∧ m.prox.length = Block.W16R2.maskVec ∧ m.columns.length = Block.W16R2.maskQ ∧
    ∀ col ∈ m.columns, col.j < Block.W16R2.maskDom ∧ col.col.length = 2 * S + 4 ∧ col.path.length = Block.W16R2.maskPath

/-- **The IN-C writer's own shape check passes** on a core whose slots have the stage geometry's shape at their index
(and number `ns`) and whose openings have the stage `Dim`s' shapes. -/
theorem validate_inc_of (V : IncV) (core : Core) (close : Block.OpeningZk)
    (hsl : core.slots.length = V.lay.ns)
    (hshape : ∀ (i : ℕ) (p : SlotProof), core.slots[i]? = some p →
      p.rounds.length = (V.geom.slots.getD i (0, 0, 0)).1 + (V.geom.slots.getD i (0, 0, 0)).2.1 ∧
        (∀ rd ∈ p.rounds, rd.length = (V.geom.slots.getD i (0, 0, 0)).2.2 + 1) ∧
        p.terms.length = V.geom.terms.getD i 0)
    (hM : MaskShape V.lay.ns core.maskOpen)
    (hA : HidingShape V.blk incAGroups V.lay.aRows core.aOpen)
    (hH : HidingShape V.blk incHGroups V.lay.hRows core.hOpen)
    (hT : HidingShape V.ed 1 V.geo.epRows close) :
    InWire.validateStageWireShape (InWire.jInStageGeom V) ⟨none, core, [close]⟩ = .ok () := by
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
  have hcl : (([(V.ed, 1, V.geo.epRows)].zip [close]).all (fun x => openingShape x.1.1 x.1.2.1 x.1.2.2 x.2)) = true := by
    simp only [List.zip_cons_cons, List.zip_nil_left, List.all_cons, List.all_nil, Bool.and_true]
    exact openingShape_of _ _ _ _ hT
  unfold InWire.validateStageWireShape InWire.jInStageGeom
  dsimp only
  rw [ite_eq_right (by simp [hsl, hgs, hgt]), ite_eq_right (by simp only [hall, Bool.not_true]; decide),
    ite_eq_right (by simp)]
  rw [hmask, openingShape_of V.geom.blk V.geom.aGroups V.geom.aRows _ hA,
    openingShape_of V.geom.blk V.geom.hGroups V.geom.hRows _ hH, hcl]
  rfl

/-! ## 2. The producer's output -/

section Producer

variable (H : HIn → Dig) (P : BlockParams) (elog : ℕ → ℕ) (sel : ℕ → Option Lane)
variable (D : (s : ℕ) → Fp2 → ZK60.HonestClassify.SlotData (atLog P (elog s))) (prepared : PreparedPairSource)
variable (stage : Stage) (beta gamma alpha : Fp2)

/-- The owned slot loop proves exactly `n` slots. -/
theorem proveLoop_length : ∀ (n s : ℕ) (before : OwnedSchedule.SlotCursor) (slots : List SlotProof)
    (ending : OwnedSchedule.SlotCursor),
    OwnedSchedule.proveLoop H P elog sel D prepared stage beta gamma alpha n s before = .ok (slots, ending) →
      slots.length = n
  | 0, _, _, slots, ending, h => by
    simp only [OwnedSchedule.proveLoop, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    rfl
  | n + 1, s, before, slots, ending, h => by
    simp only [OwnedSchedule.proveLoop, ZK60.ProtocolClassify.ex_bind_ok_iff] at h
    obtain ⟨⟨sp, next⟩, -, ⟨tail, last⟩, hr, heq⟩ := h
    simp only [Except.ok.injEq, Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    simp [proveLoop_length n (s + 1) next tail last hr]

end Producer

private theorem liftLocal_ok {A : Type} (x : Except Unit A) (y : A) (msg : String)
    (h : (match x with
      | Except.ok a => Except.ok a
      | Except.error _ => Except.error msg) = Except.ok y) : x = Except.ok y := by
  cases x with
  | error _ => cases h
  | ok a =>
    change Except.ok (ε := String) a = Except.ok y at h
    exact congrArg (Except.ok (ε := Unit)) (Except.ok.inj h)

private theorem ownedIncSlots_length (H : HIn → Dig) (V : IncV) (roots : EndpointSlotRoots)
    (D : (ch : List Fp2) → (s : ℕ) → Fp2 →
      ZK60.HonestClassify.SlotData (atLog (V.bp (incCtx V.pub ch)) (incElog V.pub V.geo.bLogN s)))
    (prepared : PreparedPairSource) (pairs : LivePairs) (census : Census) (t : Tr)
    (slots : List SlotProof) (cur : OwnedSchedule.SlotCursor)
    (h : OwnedSchedule.ownedIncSlots H V roots D prepared pairs census t = .ok (slots, cur)) :
    slots.length = V.lay.ns := by
  unfold OwnedSchedule.ownedIncSlots at h
  dsimp only at h
  split at h
  · cases h
  · exact proveLoop_length H _ _ _ _ _ _ _ _ _ V.lay.ns 0 _ slots cur h

private theorem hidingShape_congr {d : Dim} {g g' r r' : ℕ} {o : Block.OpeningZk} (h : HidingShape d g r o)
    (hg : g = g') (hr : r = r') : HidingShape d g' r' o := hg ▸ hr ▸ h

private theorem checkTokenEp_single (H : HIn → Dig) (cl : List Block.ZClaim) (data n : ℕ) (t : Tr) (u : Unit)
    (h : checkTokenEp H cl data n t = .ok u) : ∃ c, cl = [c] := by
  unfold checkTokenEp at h
  split at h
  · exact ⟨_, rfl⟩
  · cases h

/-- **The writer's own shape check passes on `inc`'s output at the installed openers**: the slot proofs were read by
the accepting J slot loop inside `inc` and number `ns`; the openings are the honest openers', their group counts fixed
by the producer's own `checkOpening` and token checks. -/
theorem inc_validate_ok {Source : Type} (H : HIn → Dig) (tag : MTag)
    {K : Type} [Field K] [Algebra GF K] (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (V : IncV) (tb : OpeningBackends.StageTables) (tok : Table)
    (D : (ch : List Fp2) → (s : ℕ) → Fp2 →
      ZK60.HonestClassify.SlotData (atLog (V.bp (incCtx V.pub ch)) (incElog V.pub V.geo.bLogN s)))
    (epRoot : Dig) (entered : WireRun.RunState Source) (seg : StageSeg) (pairs : LivePairs) (c : Census)
    (ending : Tr)
    (hA : TableOk tb.a) (hH : ∀ ch, TableOk (tb.h ch)) (hT : TableOk tok)
    (hArows : tb.a.rows.length = V.lay.aRows) (hHrows : ∀ ch, (tb.h ch).rows.length = V.lay.hRows)
    (hTrows : tok.rows.length = V.geo.epRows)
    (hblk : DimOf V.pub.lt V.blk) (hed : DimOf V.pub.epLogN V.ed) (hlogN : V.lay.logN = V.pub.lt)
    (hw : OwnedEndpoints.inc H V
      (OpeningBackends.endpointFrom H tag U hbij V.lay.ns (OpeningBackends.CommitShape.ofStage V.pub.lt V.blk) tb).roots
      (OpeningBackends.endpointFrom H tag U hbij V.lay.ns
        (OpeningBackends.CommitShape.ofStage V.pub.lt V.blk) tb).openings
      D epRoot (OpeningBackends.tokenFrom H tag V tok) entered = .ok (seg, pairs, c, ending)) :
    InWire.validateStageWireShape (InWire.jInStageGeom V) seg = .ok () ∧ (∀ o ∈ seg.closes, HidingCanon o) := by
  unfold OwnedEndpoints.inc at hw
  dsimp only at hw
  simp only [ZK60.ProtocolClassify.ex_bind_ok_iff] at hw
  obtain ⟨⟨slots, written⟩, hp, native, hnat, read, hread, opened, ho, u, htok, close, hClose, afterToken, _, hw⟩ := hw
  cases u
  split at hw
  · cases hw
  · simp only [Except.ok.injEq, Prod.mk.injEq] at hw
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hw
    have hown := liftLocal_ok _ _ _ hp
    have hsl := ownedIncSlots_length H V _ D _ _ _ _ slots written hown
    -- the slot proofs' shapes, from the accepting slot loop inside `inc`
    have hshape := SlotWireShape.jStSlotsLoop_shape H _ _ _ _ _ _ slots _ 0 _ _ _ native hnat
    -- the openers
    obtain ⟨hfs, hm, hcA, ha, hcH, hh⟩ := OpenerLaws.openMAH_cuts _ _ _ _ _ _ _ _ _ opened ho
    obtain ⟨-, ⟨mq, mp, mc, mcols⟩, -, -⟩ := OpenerLaws.maskFrom_laws H tag U hbij V.lay.ns tb.m _ _ _ _ hm
    obtain ⟨hbd, hbq⟩ := hblk
    obtain ⟨hed', heq⟩ := hed
    obtain ⟨-, aS, -, -⟩ := OpenerLaws.pcsFrom_laws H tag (OpeningBackends.CommitShape.ofStage V.pub.lt V.blk) V.blk
      hbd hbq tb.a hA.1 hA.2 _ _ _ _ ha
    obtain ⟨-, hS, -, -⟩ := OpenerLaws.pcsFrom_laws H tag (OpeningBackends.CommitShape.ofStage V.pub.lt V.blk) V.blk
      hbd hbq _ (hH _).1 (hH _).2 _ _ _ _ hh
    obtain ⟨tC, tS, -, -⟩ := OpenerLaws.pcsFrom_laws H tag (OpeningBackends.CommitShape.ofStage V.pub.epLogN V.ed) V.ed
      hed' heq tok hT.1 hT.2 _ _ _ _ hClose
    -- group counts from the producer's own checks
    have gA := fun r => HonestShield.groupZclaims_length_of_checkOpeningExec H _ V.lay.logN r _ _ hcA
    have gH := fun r => HonestShield.groupZclaims_length_of_checkOpeningExec H _ V.lay.logN r _ _ hcH
    obtain ⟨cT, hcT⟩ := checkTokenEp_single H _ _ _ _ () htok
    refine ⟨validate_inc_of V _ close hsl ?_ ?_ ?_ ?_ ?_, ?_⟩
    · intro i p hp
      have h0 := hshape i p hp
      simp only [Nat.zero_add] at h0
      exact h0
    · exact ⟨mq, mp, mc, mcols⟩
    · refine hidingShape_congr aS ?_ hArows
      have := gA tb.a.rows.length
      rw [hlogN] at this
      exact this
    · refine hidingShape_congr hS ?_ (hHrows _)
      have := gH (tb.h (jIncSlotHead H V (OpeningBackends.endpointFrom H tag U hbij V.lay.ns
        (OpeningBackends.CommitShape.ofStage V.pub.lt V.blk) tb).roots entered.transcript).draws).rows.length
      rw [hlogN] at this
      exact this
    · refine hidingShape_congr tS ?_ hTrows
      rw [hcT]
      exact HonestShield.groupZclaims_length_singleton _ _ _
    · intro o ho'
      simp only [List.mem_singleton] at ho'
      rw [ho']
      exact tC

/-- Each retained group of the installed IN-C geometry has a native bound below `2^32` (a public geometry fact). -/
def GroupBoundsOk (V : IncV) : Prop :=
  ∀ (i : ℕ) (d : InWire.Group), InWire.groupAt (InWire.jInStageGeom V) i = some d →
    ∃ lim, InWire.groupBound d = .ok lim ∧ lim < 2 ^ 32

/-- **The installed IN-C writer accepts what the installed IN-C producer writes** (route (b) for `hInDet`'s encoder
clause). Premises: DATA on the witness tables and PUBLIC instance facts only. -/
theorem inc_encode_ok {Source : Type} (H : HIn → Dig) (tag : MTag)
    {K : Type} [Field K] [Algebra GF K] (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (V : IncV) (tb : OpeningBackends.StageTables) (tok : Table)
    (D : (ch : List Fp2) → (s : ℕ) → Fp2 →
      ZK60.HonestClassify.SlotData (atLog (V.bp (incCtx V.pub ch)) (incElog V.pub V.geo.bLogN s)))
    (epRoot : Dig) (entered : WireRun.RunState Source) (seg : StageSeg) (pairs : LivePairs) (c : Census)
    (ending : Tr) (root binding start endTag : Dig)
    (hA : TableOk tb.a) (hH : ∀ ch, TableOk (tb.h ch)) (hT : TableOk tok)
    (hArows : tb.a.rows.length = V.lay.aRows) (hHrows : ∀ ch, (tb.h ch).rows.length = V.lay.hRows)
    (hTrows : tok.rows.length = V.geo.epRows)
    (hblk : DimOf V.pub.lt V.blk) (hed : DimOf V.pub.epLogN V.ed) (hlogN : V.lay.logN = V.pub.lt)
    (hedc : V.ed.encCols ≤ 2 ^ 64) (hBounds : GroupBoundsOk V)
    (hw : OwnedEndpoints.inc H V
      (OpeningBackends.endpointFrom H tag U hbij V.lay.ns (OpeningBackends.CommitShape.ofStage V.pub.lt V.blk) tb).roots
      (OpeningBackends.endpointFrom H tag U hbij V.lay.ns
        (OpeningBackends.CommitShape.ofStage V.pub.lt V.blk) tb).openings
      D epRoot (OpeningBackends.tokenFrom H tag V tok) entered = .ok (seg, pairs, c, ending)) :
    ∃ bytes, InWire.encodeInstalledJIn H tag (InWire.jInStageGeom V) seg root binding start endTag = .ok bytes := by
  obtain ⟨hval, hCanon⟩ := inc_validate_ok H tag U hbij V tb tok D epRoot entered seg pairs c ending hA hH hT
    hArows hHrows hTrows hblk hed hlogN hw
  unfold OwnedEndpoints.inc at hw
  dsimp only at hw
  simp only [ZK60.ProtocolClassify.ex_bind_ok_iff] at hw
  obtain ⟨⟨slots, written⟩, -, native, -, read, -, opened, ho, u, -, close, hClose, afterToken, _, hw⟩ := hw
  cases u
  split at hw
  · cases hw
  · simp only [Except.ok.injEq, Prod.mk.injEq] at hw
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hw
    obtain ⟨-, hm, -, ha, -, hh⟩ := OpenerLaws.openMAH_cuts _ _ _ _ _ _ _ _ _ opened ho
    have hg0 : InWire.groupAt (InWire.jInStageGeom V) 0 =
        some ⟨2 * Block.W16R2.maskVec * 16, ⟨Block.W16R2.maskQ, 2 * V.lay.ns + 4, Block.W16R2.maskPath⟩⟩ := rfl
    have hg1 : InWire.groupAt (InWire.jInStageGeom V) 1 =
        some ⟨(incAGroups + 1) * V.blk.vec * 16, ⟨V.blk.checks, V.lay.aRows, V.blk.path⟩⟩ := rfl
    have hg2 : InWire.groupAt (InWire.jInStageGeom V) 2 =
        some ⟨(incHGroups + 1) * V.blk.vec * 16, ⟨V.blk.checks, V.lay.hRows, V.blk.path⟩⟩ := rfl
    have hg3 : InWire.groupAt (InWire.jInStageGeom V) 3 =
        some ⟨(1 + 1) * V.ed.vec * 16, ⟨V.ed.checks, V.geo.epRows, V.ed.path⟩⟩ := rfl
    obtain ⟨l0, hb0, hb0'⟩ := hBounds 0 _ hg0
    obtain ⟨l1, hb1, hb1'⟩ := hBounds 1 _ hg1
    obtain ⟨l2, hb2, hb2'⟩ := hBounds 2 _ hg2
    obtain ⟨l3, hb3, hb3'⟩ := hBounds 3 _ hg3
    have gM := HonestGroups.groupRetained_maskFrom H tag U hbij (InWire.jInStageGeom V) 0 _ l0 V.lay.ns tb.m _ _ _ _
      hg0 hb0 hb0' rfl rfl rfl hm
    have gA := HonestGroups.groupRetained_pcsFrom H tag (InWire.jInStageGeom V) 1 _ l1 _ tb.a _ _ _ _
      hA.1 (fun j => (hA.2 j).trans hArows) hg1 hb1 hb1' rfl rfl ha
    have gH := HonestGroups.groupRetained_pcsFrom H tag (InWire.jInStageGeom V) 2 _ l2 _ _ _ _ _ _
      (hH _).1 (fun j => ((hH _).2 j).trans (hHrows _)) hg2 hb2 hb2' rfl rfl hh
    have gT := HonestGroups.groupRetained_pcsFrom H tag (InWire.jInStageGeom V) 3 _ l3 _ tok _ _ _ _
      hT.1 (fun j => (hT.2 j).trans hTrows) hg3 hb3 hb3' rfl rfl hClose
    refine InEncodeTotal.encodeInstalledJIn_total H tag (InWire.jInStageGeom V) _ root binding start endTag
      (InWire.jInStageGeom_ok V) hval hCanon ?_ gM gA gH ?_
    · intro x hx
      simp only [InWire.jInStageGeom, List.mem_singleton] at hx
      rw [hx]
      exact hedc
    · intro oT hoT
      cases (List.cons.inj hoT).1
      exact gT

/-! ## 3. Non-vacuity and failure fixture -/

/-- A slot proof of shape `((m, e, d), t)`. -/
def shapedSlot (x : (ℕ × ℕ × ℕ) × ℕ) : SlotProof :=
  ⟨Fp2.zero, List.replicate (x.1.1 + x.1.2.1) (List.replicate (x.1.2.2 + 1) Fp2.zero), List.replicate x.2 Fp2.zero⟩

/-- A column at index `0` of `rows` words with a path of `path` digests. -/
def shapedCol (rows path : ℕ) : Column := ⟨0, List.replicate rows Fp.zero, zeroDig, List.replicate path zeroDig⟩

/-- An opening of shape `(d, groups, rows)`. -/
def shapedOpening (d : Dim) (groups rows : ℕ) : Block.OpeningZk :=
  ⟨List.replicate groups (List.replicate d.vec Fp2.zero), List.replicate d.vec Fp2.zero,
    List.replicate d.checks (shapedCol rows d.path)⟩

/-- A core of the installed IN-C geometry's shape; `extra` appends one slot. -/
def shapedCore (V : IncV) (extra : Bool) : Core :=
  ⟨zeroDig, zeroDig, zeroDig,
    (V.geom.slots.zip V.geom.terms).map shapedSlot ++ (if extra then [shapedSlot ((0, 0, 0), 0)] else []),
    ⟨List.replicate Block.W16R2.maskVec Fp2.zero, List.replicate Block.W16R2.maskVec Fp2.zero,
      List.replicate Block.W16R2.maskQ (shapedCol (2 * V.lay.ns + 4) Block.W16R2.maskPath)⟩,
    shapedOpening V.blk incAGroups V.lay.aRows, shapedOpening V.blk incHGroups V.lay.hRows⟩

theorem shapedOpening_shape (d : Dim) (groups rows : ℕ) (hd : 0 < d.encCols) :
    HidingShape d groups rows (shapedOpening d groups rows) := by
  refine ⟨List.length_replicate, fun v hv => ?_, List.length_replicate, List.length_replicate, fun c hc => ?_⟩
  · rw [(List.eq_of_mem_replicate hv)]
    exact List.length_replicate
  · rw [List.eq_of_mem_replicate hc]
    exact ⟨hd, List.length_replicate, List.length_replicate⟩

/-- The shaped core passes the writer's shape check (through `validate_inc_of`); with an extra slot it is refused. -/
theorem shapedCore_validate (V : IncV) (hb : 0 < V.blk.encCols) (he : 0 < V.ed.encCols) :
    InWire.validateStageWireShape (InWire.jInStageGeom V)
        ⟨none, shapedCore V false, [shapedOpening V.ed 1 V.geo.epRows]⟩ = .ok () ∧
      InWire.validateStageWireShape (InWire.jInStageGeom V)
        ⟨none, shapedCore V true, [shapedOpening V.ed 1 V.geo.epRows]⟩ = .error "token I/O wire: slot count" := by
  have hgs : V.geom.slots.length = V.lay.ns := by
    show V.lay.geomSlots.length = V.lay.sched.slots.length
    simp [Lay.geomSlots]
  have hgt : V.geom.terms.length = V.lay.ns := by
    show V.lay.geomTerms.length = V.lay.sched.slots.length
    simp [Lay.geomTerms]
  have hlen : ((V.geom.slots.zip V.geom.terms).map shapedSlot).length = V.lay.ns := by
    rw [List.length_map, List.length_zip, hgs, hgt, Nat.min_self]
  constructor
  · refine validate_inc_of V _ _ ?_ ?_ ?_ (shapedOpening_shape _ _ _ hb) (shapedOpening_shape _ _ _ hb)
      (shapedOpening_shape _ _ _ he)
    · simpa [shapedCore] using hlen
    · intro i p hp
      simp only [shapedCore, Bool.false_eq_true, ↓reduceIte, List.append_nil, List.getElem?_map,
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
    have hgs' : (InWire.jInStageGeom V).g.slots.length = V.lay.ns := hgs
    rw [ite_eq_left (by simp [shapedCore, hlen, hgs'])]

/-- Non-vacuity: at an installed IN-C geometry whose `Dim`s have columns, the shaped core meets `validate_inc_of`'s
premises and the writer's check accepts it (failure fixture: one stray slot is refused). -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := IncV
  premises V := 0 < V.blk.encCols ∧ 0 < V.ed.encCols
  honestAccepts V := InWire.validateStageWireShape (InWire.jInStageGeom V)
      ⟨none, shapedCore V false, [shapedOpening V.ed 1 V.geo.epRows]⟩ = .ok () ∧
    InWire.validateStageWireShape (InWire.jInStageGeom V)
      ⟨none, shapedCore V true, [shapedOpening V.ed 1 V.geo.epRows]⟩ = .error "token I/O wire: slot count"

private def fxV : IncV :=
  ⟨⟨1, 1, 1, 2, 0, 0, fun _ => false, fun _ => 0, 1, 1, zeroDig, id⟩, ⟨1, 1, 1, 1, 2⟩, ⟨1, 1, 2, 0⟩, ⟨1, 1, 2, 0⟩,
    fun _ _ _ _ t => .ok t, fun _ _ _ _ _ t => .ok t, fun _ _ _ _ t => .ok t⟩

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨fxV, ⟨by decide, by decide⟩, shapedCore_validate fxV (by decide) (by decide)⟩

end ZK60.Lib.SegmentRun.JHonest.InEncodeHonest
