/-
Review note N1 at the installed IN-C endpoint: the producer-output premises of `emitJIn_readback`, discharged from
the producer's own work (no premise from any verifier accepting).

1. `validate_shape` (route (a), a check the honest producer evaluates on its own output): the IN-C / OUT-C writers
   run `InWire.validateStageWireShape` on the segment they are about to write; when it passes, the segment's core has
   `CoreShape` and each closed opening has its `HidingShape`.
2. `incSegProps` (route (b), from what the installed honest openers emit): for `OwnedEndpoints.inc` at the installed
   openers (`OpeningBackends.endpointFrom` and `tokenFrom`), the paths pre-checks (`EndPaths`, the token's), the
   canonical words of `M`, `A`, `H` and the token opening, and `FirstColRoot` of `M`, `A`, `H` (to the head's roots)
   and of the token opening (to the statement's `epRoot`). DATA premises on the witness tables only (columns canonical
   and as long as their table has rows) and public instance facts about the stage `Dim`s. INTERIM premise (ruling
   (c)): `SlotsCanon`, the canonicity law of the owned slot producer alone.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.OpenerLaws
import ZK60Formal.Lib.SegmentRun.JHonest.EndpointWireReadback

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace ZK60.Lib.SegmentRun.JHonest.WriterShape

open ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Run
open ZK60.HonestOpen (Table)
open ZK60.Circuit (GF)
open ZK60.ProtocolClassify (ex_bind_ok_iff)

/-! ## 1. The writer's shape check -/

theorem hidingShape_of_check (d : Dim) (groups rows : ℕ) (o : Block.OpeningZk)
    (h : (decide (o.groupVecs.length = groups) && o.groupVecs.all (fun v => decide (v.length = d.vec)) &&
      decide (o.proxVec.length = d.vec ∧ o.columns.length = d.checks) &&
      o.columns.all (fun c => decide (c.j < d.encCols ∧ c.col.length = rows ∧ c.path.length = d.path))) = true) :
    HidingShape d groups rows o := by
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩ := h
  exact ⟨h1, h2, h3, h4, h5⟩

theorem forall₂_of_zip_all {α β : Type} (P : α → β → Prop) :
    ∀ (l₁ : List α) (l₂ : List β), l₁.length = l₂.length → (∀ x ∈ l₁.zip l₂, P x.1 x.2) → List.Forall₂ P l₁ l₂
  | [], [], _, _ => List.Forall₂.nil
  | a :: as, b :: bs, hl, h =>
    List.Forall₂.cons (h (a, b) List.mem_cons_self)
      (forall₂_of_zip_all P as bs (by simpa using hl) (fun x hx => h x (List.mem_cons_of_mem _ hx)))
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl

/-- **The writer's own shape check gives the codec's shape premises**: `CoreShape` of the core and the closed
openings' `HidingShape`, with the geometry's slot and term lists of equal length. -/
theorem validate_shape (g : StageGeom) (s : StageSeg) (h : InWire.validateStageWireShape g s = .ok ()) :
    g.g.slots.length = g.g.terms.length ∧ CoreShape g.g s.core
      ∧ List.Forall₂ (fun (c : Dim × ℕ × ℕ) (o : Block.OpeningZk) => HidingShape c.1 c.2.1 c.2.2 o) g.closes s.closes
      ∧ s.bRoot.isSome = g.hasB := by
  unfold InWire.validateStageWireShape at h
  dsimp only at h
  split_ifs at h with h1 h2 h3 h4
  all_goals try cases h
  simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, not_or, not_not] at h1 h3
  simp only [Bool.not_eq_eq_eq_not, Bool.not_true, Bool.not_eq_false, List.all_eq_true] at h2
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h4
  obtain ⟨⟨⟨⟨⟨hq, hp, hc⟩, hcols⟩, hA⟩, hH⟩, hcl⟩ := h4
  obtain ⟨hsl, hgt⟩ := h1
  obtain ⟨hb, hcll⟩ := h3
  have hA' := hidingShape_of_check g.g.blk g.g.aGroups g.g.aRows s.core.aOpen hA
  have hH' := hidingShape_of_check g.g.blk g.g.hGroups g.g.hRows s.core.hOpen hH
  refine ⟨hgt.symm, ⟨hsl, fun i p sh tm hp' hs' ht' => ?_, hq, hp, hc, fun col hcol => ?_, fun o ho => ?_,
    hA'.1, hH'.1, fun col hcol => (hA'.2.2.2.2 col hcol).2.1, fun col hcol => (hH'.2.2.2.2 col hcol).2.1⟩,
    forall₂_of_zip_all _ g.closes s.closes hcll.symm
      (fun x hx => hidingShape_of_check x.1.1 x.1.2.1 x.1.2.2 x.2 (hcl x hx)), by simpa using hb⟩
  · obtain ⟨m, e, deg⟩ := sh
    have hmem : (((m, e, deg), tm), p) ∈ (g.g.slots.zip g.g.terms).zip s.core.slots := by
      apply List.mem_of_getElem?
      rw [List.getElem?_zip_eq_some]
      exact ⟨List.getElem?_zip_eq_some.mpr ⟨hs', ht'⟩, hp'⟩
    have hx : (decide (p.rounds.length = m + e ∧ p.terms.length = tm)
        && p.rounds.all (fun r => decide (r.length = deg + 1))) = true := h2 _ hmem
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hx
    exact ⟨hx.1.1, hx.2, hx.1.2⟩
  · have hx : decide (col.j < g.g.maskDom ∧ col.col.length = g.g.mRows ∧ col.path.length = g.g.maskPath) = true :=
      hcols col hcol
    exact of_decide_eq_true hx
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl
    · exact ⟨hA'.2.2.1, hA'.2.1, hA'.2.2.2.1, fun col hcol => ⟨(hA'.2.2.2.2 col hcol).1, (hA'.2.2.2.2 col hcol).2.2⟩⟩
    · exact ⟨hH'.2.2.1, hH'.2.1, hH'.2.2.2.1, fun col hcol => ⟨(hH'.2.2.2.2 col hcol).1, (hH'.2.2.2.2 col hcol).2.2⟩⟩

/-! ## 2. The installed IN-C opener's output -/

/-- INTERIM (ruling (c)): the owned IN-C slot producer's words are canonical. A law of the slot producer alone
(`OwnedSchedule.ownedIncSlots`), not of the stage output or of any verifier; open under route (b). -/
def SlotsCanon (H : HIn → Dig) (V : IncV) (roots : EndpointSlotRoots)
    (D : (ch : List Fp2) → (s : ℕ) → Fp2 →
      ZK60.HonestClassify.SlotData (atLog (V.bp (incCtx V.pub ch)) (incElog V.pub V.geo.bLogN s))) : Prop :=
  ∀ prepared pairs census t slots cur,
    OwnedSchedule.ownedIncSlots H V roots D prepared pairs census t = .ok (slots, cur) → ∀ p ∈ slots, SlotCanon p

/-- A witness table the opener reads: columns canonical and as long as the table has rows. -/
def TableOk (T : Table) : Prop := (∀ j, ∀ x ∈ T.cols j, x.Canon) ∧ ∀ j, (T.cols j).length = T.rows.length

/-- The stage `Dim` carries the commit shape's counts (a public instance fact). -/
def DimOf (logN : ℕ) (d : Dim) : Prop := d = ⟨d.checks, 2 ^ logN + d.checks, 2 ^ d.path, d.path⟩ ∧ 0 < d.checks

private theorem liftLocal_ok {A : Type} (x : Except Unit A) (y : A) (msg : String)
    (h : (match x with
      | Except.ok a => Except.ok a
      | Except.error _ => Except.error msg) = Except.ok y) : x = Except.ok y := by
  cases x with
  | error _ => cases h
  | ok a =>
    change Except.ok (ε := String) a = Except.ok y at h
    exact congrArg (Except.ok (ε := Unit)) (Except.ok.inj h)

/-- **The installed IN-C opener's output** (route (b)): the paths pre-checks, the canonical opening words, and the
four first columns authenticating to the head's roots and to `epRoot`. -/
theorem incSegProps {Source : Type} (H : HIn → Dig) (tag : MTag) {K : Type} [Field K] [Algebra GF K] (U : K)
    (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (V : IncV) (tb : OpeningBackends.StageTables)
    (tok : Table)
    (D : (ch : List Fp2) → (s : ℕ) → Fp2 →
      ZK60.HonestClassify.SlotData (atLog (V.bp (incCtx V.pub ch)) (incElog V.pub V.geo.bLogN s)))
    (epRoot : Dig) (entered : WireRun.RunState Source) (seg : StageSeg) (pairs : LivePairs) (c : Census)
    (ending : Tr)
    (hA : TableOk tb.a) (hH : ∀ ch, TableOk (tb.h ch)) (hT : TableOk tok)
    (hblk : DimOf V.pub.lt V.blk) (hed : DimOf V.pub.epLogN V.ed)
    (hSlots : SlotsCanon H V (OpeningBackends.endpointFrom H tag U hbij V.lay.ns
      (OpeningBackends.CommitShape.ofStage V.pub.lt V.blk) tb).roots D)
    (hw : OwnedEndpoints.inc H V
      (OpeningBackends.endpointFrom H tag U hbij V.lay.ns (OpeningBackends.CommitShape.ofStage V.pub.lt V.blk) tb).roots
      (OpeningBackends.endpointFrom H tag U hbij V.lay.ns
        (OpeningBackends.CommitShape.ofStage V.pub.lt V.blk) tb).openings
      D epRoot (OpeningBackends.tokenFrom H tag V tok) entered = .ok (seg, pairs, c, ending)) :
    ReadbackEndpoints.EndPaths V.blk.path seg
      ∧ pathsDepth "input token endpoint" V.ed.path 0 (seg.closes.headD IncV.ozk0).columns = .ok ()
      ∧ CoreCanon seg.core
      ∧ (∀ o ∈ seg.closes, HidingCanon o)
      ∧ InWire.FirstColRoot H tag Block.W16R2.maskPath seg.core.maskOpen.columns seg.core.maskRoot
      ∧ InWire.FirstColRoot H tag V.blk.path seg.core.aOpen.columns seg.core.aRoot
      ∧ InWire.FirstColRoot H tag V.blk.path seg.core.hOpen.columns seg.core.hRoot
      ∧ (∀ oT, seg.closes = [oT] → InWire.FirstColRoot H tag V.ed.path oT.columns epRoot) := by
  unfold OwnedEndpoints.inc at hw
  dsimp only at hw
  simp only [ex_bind_ok_iff] at hw
  obtain ⟨⟨slots, written⟩, hp, native, _, read, _, opened, ho, u, _, close, hClose, afterToken, _, hw⟩ := hw
  cases u
  split at hw
  · cases hw
  · simp only [Except.ok.injEq, Prod.mk.injEq] at hw
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hw
    have hsl := hSlots _ _ _ _ slots written (liftLocal_ok _ _ _ hp)
    obtain ⟨-, hm, -, ha, -, hh⟩ := OpenerLaws.openMAH_cuts _ _ _ _ _ _ _ _ _ opened ho
    obtain ⟨mC, -, mP, mF⟩ := OpenerLaws.maskFrom_laws H tag U hbij V.lay.ns tb.m _ _ _ _ hm
    obtain ⟨hbd, hbq⟩ := hblk
    obtain ⟨hed', heq⟩ := hed
    obtain ⟨aC, -, aP, aF⟩ := OpenerLaws.pcsFrom_laws H tag (OpeningBackends.CommitShape.ofStage V.pub.lt V.blk) V.blk hbd hbq tb.a
      hA.1 hA.2 _ _ _ _ ha
    obtain ⟨hC, -, hP, hF⟩ := OpenerLaws.pcsFrom_laws H tag (OpeningBackends.CommitShape.ofStage V.pub.lt V.blk) V.blk hbd hbq _
      (hH _).1 (hH _).2 _ _ _ _ hh
    obtain ⟨tC, -, tP, tF⟩ := OpenerLaws.pcsFrom_laws H tag (OpeningBackends.CommitShape.ofStage V.pub.epLogN V.ed) V.ed hed' heq tok
      hT.1 hT.2 _ _ _ _ hClose
    refine ⟨⟨aP "stage A" 0, hP "stage H" 0, mP "M" 0⟩, tP _ 0, ⟨hsl, mC, aC, hC⟩, ?_, mF, aF, hF, ?_⟩
    · intro o ho'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ho'
      rw [ho']
      exact tC
    · intro oT hoT
      cases (List.cons.inj hoT).1
      exact tF

/-! ## 3. The IN-C readback at the installed openers -/

/-- The IN-C writer's own shape check passed on the segment it wrote. -/
theorem encodeJIn_validate (H : HIn → Dig) (tag : MTag) (g : StageGeom) (s : StageSeg)
    (root binding start endTag : Dig) (wire : List UInt8)
    (h : InWire.encodeInstalledJIn H tag g s root binding start endTag = .ok wire) :
    InWire.validateStageWireShape g s = .ok () := by
  unfold InWire.encodeInstalledJIn at h
  split at h
  · cases h
  · simp only [ex_bind_ok_iff] at h
    obtain ⟨u, hVal, -⟩ := h
    cases u
    exact hVal

/-- **`EndpointWireReadback.emitJIn_readback` at the installed openers with `hSegProps` discharged**: `EndPaths`,
the token's path check, `CoreCanon` (mask, `A`, `H`), the close's `HidingCanon` and every `FirstColRoot` by route (b)
(`incSegProps`); `CoreShape`, the close's `HidingShape` and `hgt` by route (a) (`validate_shape` of the producer's own
writer check). Remaining: DATA premises on the witness tables, public `Dim` facts, and the INTERIM `SlotsCanon`. -/
theorem emitJIn_readbackN1 {Source : Type} (H : HIn → Dig) (stmtD : Dig → Dig) (tag : MTag)
    {K : Type} [Field K] [Algebra GF K] (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (V : IncV) (tb : OpeningBackends.StageTables) (tok : Table)
    (D : (ch : List Fp2) → (s : ℕ) → Fp2 →
      ZK60.HonestClassify.SlotData (atLog (V.bp (incCtx V.pub ch)) (incElog V.pub V.geo.bLogN s)))
    (epRoot : Dig) (before after : WireRun.RunState Source) (frame : JRunInterface.Frame)
    (hA : TableOk tb.a) (hH : ∀ ch, TableOk (tb.h ch)) (hT : TableOk tok)
    (hblk : DimOf V.pub.lt V.blk) (hed : DimOf V.pub.epLogN V.ed)
    (henc : V.blk.encCols ≤ 2 ^ 64) (hedc : V.ed.encCols ≤ 2 ^ 64)
    (hSlots : SlotsCanon H V (OpeningBackends.endpointFrom H tag U hbij V.lay.ns
      (OpeningBackends.CommitShape.ofStage V.pub.lt V.blk) tb).roots D)
    (hEmit : Bookends.emitJIn H stmtD tag (InWire.jInStageGeom V)
      (OwnedEndpoints.inc H V
        (OpeningBackends.endpointFrom H tag U hbij V.lay.ns (OpeningBackends.CommitShape.ofStage V.pub.lt V.blk) tb).roots
        (OpeningBackends.endpointFrom H tag U hbij V.lay.ns
          (OpeningBackends.CommitShape.ofStage V.pub.lt V.blk) tb).openings
        D epRoot (OpeningBackends.tokenFrom H tag V tok)) before = .ok (after, frame)) :
    ∃ seg rows,
      InWire.decodeInstalledJIn H tag (InWire.jInStageGeom V) epRoot before.binding
        (posTag H before.transcript) frame = .ok (seg, before.owner.sourceSeal.root, posTag H after.transcript) ∧
      jIncVerify H V epRoot seg
        (jBindRootC H stmtD before.binding before.owner.sourceSeal.root before.transcript) =
        .ok ((rows, []), after.transcript) ∧
      pushAll before.joint.census .inC rows = some after.joint.census := by
  -- the segment the writer checked
  have hE := hEmit
  unfold Bookends.emitJIn at hE
  simp only [ex_bind_ok_iff] at hE
  obtain ⟨opened, hEnter, ⟨seg0, pairs0, claims0, ending0⟩, hInc0, raw, hEnc, -⟩ := hE
  obtain ⟨-, hRoot, hTr, hBind, hOwn, hJoint⟩ := Bookends.enterJIn_cuts H stmtD before opened hEnter
  have hState : opened.state =
      ⟨before.cursor, jBindRootC H stmtD before.binding before.owner.sourceSeal.root before.transcript,
        before.binding, some before.owner.sourceSeal.root, before.joint, before.owner⟩ := by
    cases hs : opened.state
    · simp only [hs] at hRoot hTr hBind hOwn hJoint
      have hCur : opened.state.cursor = before.cursor := by
        unfold Bookends.enterJIn at hEnter
        split at hEnter
        · cases hEnter; rfl
        · cases hEnter
      simp only [hs] at hCur
      subst hCur hTr hBind hRoot hJoint hOwn
      rfl
  rw [hState] at hInc0
  have hVal := encodeJIn_validate H tag _ _ _ _ _ _ _ hEnc
  have hgeoA : (InWire.jInStageGeom V).g.maskDom ≤ 2 ^ 64 := by
    show Block.W16R2.maskDom ≤ 2 ^ 64
    decide
  obtain ⟨hgt, -, -, -⟩ := validate_shape _ _ hVal
  refine EndpointWireReadback.emitJIn_readback H stmtD tag V _ _ D epRoot _ before after frame hgt.symm hgeoA henc
    hEmit ?_
  intro seg pairs c ending hInc
  have hEq : seg = seg0 := by
    have h2 := hInc.symm.trans hInc0
    exact congrArg Prod.fst (Except.ok.inj h2)
  subst hEq
  obtain ⟨-, hsh, hcl, -⟩ := validate_shape _ _ hVal
  obtain ⟨hP, hTP, hCan, hCC, hM0, hA0, hH0, hT0⟩ :=
    incSegProps H tag U hbij V tb tok D epRoot _ seg pairs c ending hA hH hT hblk hed hSlots hInc
  refine ⟨hP, hTP, hCan, hsh, ?_, hM0, hA0, hH0, ?_⟩
  · change List.Forall₂ _ [(V.ed, 1, V.geo.epRows)] seg.closes at hcl
    change List.Forall₂ CloseOk [(V.ed, 1, V.geo.epRows)] seg.closes
    obtain ⟨o, os, ho, hos, hsplit⟩ := List.forall₂_cons_left_iff.mp hcl
    rw [List.forall₂_nil_left_iff] at hos
    subst hos
    rw [hsplit]
    exact List.Forall₂.cons ⟨hCC o (by rw [hsplit]; exact List.mem_cons_self), ho, hedc⟩ List.Forall₂.nil
  · intro d k r oT hd hoT
    change [(V.ed, 1, V.geo.epRows)] = [(d, k, r)] at hd
    obtain ⟨rfl, -⟩ := Prod.mk.inj (List.cons.inj hd).1
    exact hT0 oT hoT

/-! ## Witness and negative control -/

private def wsCol (j : ℕ) : Column := ⟨j, [], ⟨List.replicate 32 0, by simp⟩, []⟩

/-- A shape-checked opening at a one-column `Dim`. -/
private def fOpen : Block.OpeningZk := ⟨[], [], [wsCol 0]⟩
private def fDim : Dim := ⟨1, 0, 1, 0⟩

theorem fOpen_shape : HidingShape fDim 0 0 fOpen :=
  hidingShape_of_check fDim 0 0 fOpen (by decide)

/-- A column outside the declared index range fails the writer's check. -/
theorem fOpen_bad : (decide ((⟨[], [], [wsCol 1]⟩ : Block.OpeningZk).groupVecs.length = 0) &&
    (⟨[], [], [wsCol 1]⟩ : Block.OpeningZk).groupVecs.all (fun v => decide (v.length = fDim.vec)) &&
    decide ((⟨[], [], [wsCol 1]⟩ : Block.OpeningZk).proxVec.length = fDim.vec ∧
      (⟨[], [], [wsCol 1]⟩ : Block.OpeningZk).columns.length = fDim.checks) &&
    (⟨[], [], [wsCol 1]⟩ : Block.OpeningZk).columns.all
      (fun c => decide (c.j < fDim.encCols ∧ c.col.length = 0 ∧ c.path.length = fDim.path))) = false := by
  decide

def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Block.OpeningZk
  premises o := o = fOpen
  honestAccepts o := HidingShape fDim 0 0 o

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := ⟨fOpen, rfl, fOpen_shape⟩

end ZK60.Lib.SegmentRun.JHonest.WriterShape
