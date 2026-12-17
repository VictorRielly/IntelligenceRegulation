/- Cursor and opening-phase anchors, with a checked finite budget guard. -/
import ZK60Formal.Lib.SegmentRun.JHonest.AstOpenAt

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 200000
set_option maxRecDepth 512

namespace ZK60.Lib.SegmentRun.JHonest.AstOpenAnchor

open ZK60 ZK60.Exec ZK60.Exec.StageV ZK60.Circuit
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.AstOpenPhase
open ZK60.Lib.SegmentRun.JHonest.AstOpenData
open ZK60.Lib.SegmentRun.JHonest.AstOpenAt
open ZK60.Lib.SegmentRun.JHonest.NativeWiring (ShieldInstance NativeSample)
open ZK60.Lib.SegmentRun.JHonest.OwnedSchedule (SlotCursor)
open ZK60.Lib.SegmentRun.JHonest.ProverTower (Committed)
open ZK60.Lib.SegmentRun.JHonest.FreshStepJ
open ZK60.Lib.SegmentRun.JHonest.FreshStartJ (tcS)
open ZK60.Lib.SegmentRun.JHonest.TagFreeTraceJ (instG)
open ZK60.Lib.SegmentRun.JHonest.TraceStateRJ (inInstanceVR outInstanceVR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRun (shieldConfigR)
open ZK60.Lib.SegmentRun.JPrivacy.QLBase (obind obind_run obind_bounded ret_bounded)

variable {L : ℕ}

noncomputable def dataAt (out : Bool) (P : ShieldInstance) (s : NativeSample)
    (cur : SlotCursor) (draws : List Fp2) : Data :=
  if out then outData P s cur draws else inData P s cur draws

noncomputable def metaAt (out : Bool) (P : ShieldInstance) (cur : SlotCursor) (p : Phase) : ℕ × ℕ :=
  if out then outMeta P cur p else inMeta P cur p

noncomputable def cursorAt (out : Bool) (P : ShieldInstance) (s : NativeSample)
    (st : WireRun.RunState Committed) : Option SlotCursor :=
  if out then SiteOutCurJ.outCurAt P s st 8 else SiteInCurJ.inCurAt P s st 4

noncomputable def headAt (out : Bool) (P : ShieldInstance) (s : NativeSample)
    (st : WireRun.RunState Committed) : List Fp2 :=
  if out then (SiteOutCurJ.outHeadAt P s st).draws else (SiteInCurJ.inHeadAt P s st).draws

def honestAt (out : Bool) (P : ShieldInstance) (s : NativeSample) : Prop :=
  if out then OutOpenRJ.HonestOutDataR lrV2 P s else InOpenRJ.HonestInDataR lrV2 P s

theorem in_lay_instG (P : ShieldInstance) (G : QB L → Dig) :
    (inInstanceVR lrV2 (instG P G)).lay = (inInstanceVR lrV2 P).lay := by
  unfold IncV.lay
  rw [InSwapRJ.inVR_pub_nf, InSwapRJ.inVR_geo_nf, InSwapRJ.inVR_pub_nf, InSwapRJ.inVR_geo_nf]

theorem out_lay_instG (P : ShieldInstance) (G : QB L → Dig) :
    (outInstanceVR lrV2 (instG P G)).lay = (outInstanceVR lrV2 P).lay := by
  unfold OutcV.lay
  rw [OutSwapRJ.outVR_pub_nf, OutSwapRJ.outVR_geo_nf, OutSwapRJ.outVR_pub_nf, OutSwapRJ.outVR_geo_nf]

theorem dataAt_instG (out : Bool) (P : ShieldInstance) (G : QB L → Dig) (s : NativeSample)
    (cur : SlotCursor) (draws : List Fp2) : dataAt out (instG P G) s cur draws = dataAt out P s cur draws := by
  cases out with
  | false =>
    dsimp only [dataAt, inData]
    rw [in_lay_instG]
    rfl
  | true =>
    dsimp only [dataAt, outData]
    rw [out_lay_instG]
    rfl

theorem metaAt_instG (out : Bool) (P : ShieldInstance) (G : QB L → Dig) (cur : SlotCursor) (p : Phase) :
    metaAt out (instG P G) cur p = metaAt out P cur p := by
  cases out with
  | false =>
    simp only [metaAt, Bool.false_eq_true, ite_false]
    cases p <;> dsimp only [inMeta]
    all_goals rw [in_lay_instG]
  | true =>
    simp only [metaAt, ite_true]
    cases p <;> dsimp only [outMeta]
    all_goals rw [out_lay_instG]

theorem dataAt_rowOk (out : Bool) (P : ShieldInstance) (s : NativeSample) (cur : SlotCursor) (dr : List Fp2)
    (h : honestAt out P s) : (dataAt out P s cur dr).rowOk := by
  cases out with
  | false =>
    simp only [dataAt, honestAt, Bool.false_eq_true, ite_false] at h ⊢
    exact inData_rowOk P s cur dr h
  | true =>
    simp only [dataAt, honestAt, ite_true] at h ⊢
    exact outData_rowOk P s cur dr h

theorem dataAt_fits (out : Bool) (P : ShieldInstance) (s : NativeSample) (st : WireRun.RunState Committed)
    (cur : SlotCursor) (dr : List Fp2) (h : honestAt out P s) (hc : cursorAt out P s st = some cur) :
    (dataAt out P s cur dr).fits := by
  cases out with
  | false =>
    simp only [dataAt, honestAt, cursorAt, Bool.false_eq_true, ite_false] at h hc ⊢
    exact inData_fits P s st cur dr h hc
  | true =>
    simp only [dataAt, honestAt, cursorAt, ite_true] at h hc ⊢
    exact outData_fits P s st cur dr h hc

@[irreducible] noncomputable def cursorOC (out : Bool) (P : ShieldInstance) (s : NativeSample)
    (st : WireRun.RunState Committed) : OC (QB L) Dig (Option (SlotCursor × List Fp2)) :=
  if out then SiteOutCurJ.outCurOC (shieldConfigR lrV2 P) s st 8
  else SiteInCurJ.inCurOC (shieldConfigR lrV2 P) P.statementDigest s st 4

theorem cursorOC_run (out : Bool) (G : QB L → Dig) (P : ShieldInstance) (s : NativeSample)
    (st : WireRun.RunState Committed) :
    (cursorOC out P s st).run G =
      (cursorAt out (instG P G) s st).map (fun c => (c, headAt out (instG P G) s st)) := by
  cases out with
  | false =>
    simp only [cursorOC, cursorAt, headAt, Bool.false_eq_true, ite_false]
    exact SiteInCurJ.inCurOC_run G P s st 4
  | true =>
    simp only [cursorOC, cursorAt, headAt, ite_true]
    exact SiteOutCurJ.outCurOC_run G P s st 8

theorem cursorOC_bounded (out : Bool) (P : ShieldInstance) (s : NativeSample) (st : WireRun.RunState Committed) :
    (cursorOC (L := L) out P s st).Bounded 822928 := by
  cases out with
  | false =>
    unfold cursorOC
    exact OC.Bounded.mono (SiteInCurJ.inCurOC_bounded _ _ _ st 4)
      ((SiteInCurJ.inCurB_le P 4 (le_refl _)).trans (by decide))
  | true =>
    unfold cursorOC
    exact OC.Bounded.mono (SiteOutCurJ.outCurOC_bounded _ _ st 8) (SiteOutCurJ.outCurB_le P 8 (le_refl _))

theorem cursorOC_key (out : Bool) (G : QB L → Dig) (P : ShieldInstance) (s : NativeSample)
    (st : WireRun.RunState Committed) (a : SlotCursor × List Fp2) (h : (cursorOC out P s st).run G = some a) :
    a.1.tr.key = st.transcript.key := by
  unfold cursorOC at h
  cases out with
  | false => exact SiteInCurJ.inCurOC_key G P s st 4 a h
  | true => exact SiteOutCurJ.outCurOC_key G P s st 8 a h

theorem disc_cursorOC (out : Bool) (G : QB L → Dig) (k : Option Dig) (h47 : 47 ≤ L)
    (P : ShieldInstance) (s : NativeSample) (st : WireRun.RunState Committed)
    (hl : P.stageTag.leaf ≠ k) (hn : P.stageTag.node ≠ k) :
    Disc k G (tcS st) 0 (oC fun a : SlotCursor × List Fp2 => a.1.tr.counter.toNat) (cursorOC out P s st) := by
  unfold cursorOC
  cases out with
  | false => exact SiteInCurJ.disc_inCurOC G k h47 _ _ _ st 4 hl hn
  | true => exact SiteOutCurJ.disc_outCurOC G k h47 _ _ st 8 hl hn

@[irreducible] noncomputable def resultOC (d : Data) (p : Phase) (t : Tr) (y : ℕ × ℕ) :
    OC (QB L) Dig (Option (Tr × ℕ × ℕ)) :=
  (phaseOC d p t).bind fun r => .ret (r.toOption.map fun t' => (t', y))

theorem resultOC_run (G : QB L → Dig) (d : Data) (p : Phase) (t : Tr) (y : ℕ × ℕ) :
    (resultOC d p t y).run G = (phaseR (liftH G) d p t).toOption.map (fun t' => (t', y)) := by
  unfold resultOC
  rw [OC.run_bind, phaseOC_run]
  rfl

theorem resultOC_bounded (d : Data) (hd : d.fits) (p : Phase) (t : Tr) (y : ℕ × ℕ) :
    (resultOC (L := L) d p t y).Bounded 120000 := by
  unfold resultOC
  refine OC.Bounded.bind (t := 120000) (q := 0) ?_ fun _ => ret_bounded _ 0
  exact phaseOC_bounded d hd p t

theorem resultOC_key (G : QB L → Dig) (d : Data) (p : Phase) (t t' : Tr) (y y' : ℕ × ℕ)
    (h : (resultOC d p t y).run G = some (t', y')) : t'.key = t.key := by
  unfold resultOC at h
  rw [OC.run_bind] at h
  change ((phaseOC d p t).run G).toOption.map (fun t' => (t', y)) = some (t', y') at h
  obtain ⟨a, ha, hp⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
  apply phaseOC_key G d p t a
  cases he : (phaseOC d p t).run G with
  | error e =>
    rw [he] at ha
    cases ha
  | ok b =>
    rw [he] at ha
    cases ha
    rfl

theorem disc_resultOC (G : QB L → Dig) (k : Option Dig) (h47 : 47 ≤ L) (d : Data)
    (hl : d.tag.leaf ≠ k) (hn : d.tag.node ≠ k) (hr : d.rowOk) (p : Phase) (t : Tr) (y : ℕ × ℕ) :
    Disc k G t.counter.toNat 0 (oC fun a : Tr × ℕ × ℕ => a.1.counter.toNat) (resultOC d p t y) := by
  unfold resultOC
  refine FreshStartJ.disc_post G k _ (disc_phaseOC G k h47 d hl hn hr p t) ?_
  intro m hm
  revert hm
  generalize (phaseOC d p t).run G = r
  cases r <;> intro hm
  · cases hm
  · exact hm

@[irreducible] noncomputable def anchorOC (out : Bool) (P : ShieldInstance) (s : NativeSample)
    (st : WireRun.RunState Committed) (p : Phase) : OC (QB L) Dig (Option (Tr × ℕ × ℕ)) :=
  obind (cursorOC out P s st) fun a =>
    if (dataAt out P s a.1 a.2).fits then
      resultOC (dataAt out P s a.1 a.2) p a.1.tr (metaAt out P a.1 p)
    else .ret none

theorem anchorOC_bounded (out : Bool) (P : ShieldInstance) (s : NativeSample)
    (st : WireRun.RunState Committed) (p : Phase) : (anchorOC (L := L) out P s st p).Bounded 942928 := by
  unfold anchorOC
  refine obind_bounded (a := 822928) (b := 120000) (cursorOC_bounded out P s st) ?_
  intro a
  split
  · rename_i h
    exact resultOC_bounded _ h _ _ _
  · exact ret_bounded _ _

theorem anchorOC_run (out : Bool) (G : QB L → Dig) (P : ShieldInstance) (s : NativeSample)
    (st : WireRun.RunState Committed) (p : Phase) (h : honestAt out (instG P G) s) :
    (anchorOC out P s st p).run G = (cursorAt out (instG P G) s st).bind fun cur =>
      (phaseR (liftH G) (dataAt out (instG P G) s cur (headAt out (instG P G) s st)) p cur.tr).toOption.map
        fun t => (t, metaAt out (instG P G) cur p) := by
  unfold anchorOC
  rw [obind_run, cursorOC_run]
  cases hc : cursorAt out (instG P G) s st with
  | none => rfl
  | some cur =>
    simp only [Option.map_some, Option.bind_some]
    have hf := dataAt_fits out (instG P G) s st cur (headAt out (instG P G) s st) h hc
    rw [dataAt_instG] at hf
    rw [ite_eq_left hf, resultOC_run, dataAt_instG, metaAt_instG]

theorem anchorOC_key (out : Bool) (G : QB L → Dig) (P : ShieldInstance) (s : NativeSample)
    (st : WireRun.RunState Committed) (p : Phase) (t : Tr) (y : ℕ × ℕ)
    (h : (anchorOC out P s st p).run G = some (t, y)) : t.key = st.transcript.key := by
  unfold anchorOC at h
  rw [obind_run] at h
  obtain ⟨a, ha, hb⟩ := Option.bind_eq_some_iff.mp h
  split at hb
  · exact (resultOC_key G _ p a.1.tr t _ y hb).trans (cursorOC_key out G P s st a ha)
  · cases hb

theorem disc_anchorOC (out : Bool) (G : QB L → Dig) (k : Option Dig) (h47 : 47 ≤ L)
    (P : ShieldInstance) (s : NativeSample) (st : WireRun.RunState Committed) (p : Phase)
    (hl : P.stageTag.leaf ≠ k) (hn : P.stageTag.node ≠ k) (h : honestAt out (instG P G) s) :
    Disc k G (tcS st) 0 (oC fun a : Tr × ℕ × ℕ => a.1.counter.toNat) (anchorOC out P s st p) := by
  unfold anchorOC
  refine disc_obind (e1 := 0) (e2 := 0) (disc_cursorOC out G k h47 P s st hl hn) fun a _ => ?_
  split
  · apply disc_resultOC G k h47
    · cases out <;> exact hl
    · cases out <;> exact hn
    · have hr := dataAt_rowOk out (instG P G) s a.1 a.2 h
      rwa [dataAt_instG] at hr
  · exact disc_ret _ fun _ hm => by cases hm

open ZK60.Lib (NonVacuitySpec NonVacuityWitness)

def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := ℕ
  premises b := b = 822928 + 120000
  honestAccepts b := b < 2 ^ 20 ∧ ¬ (2 ^ 20 : ℕ) < 2 ^ 20

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := ⟨(942928 : ℕ), rfl, by decide, by decide⟩

end ZK60.Lib.SegmentRun.JHonest.AstOpenAnchor
