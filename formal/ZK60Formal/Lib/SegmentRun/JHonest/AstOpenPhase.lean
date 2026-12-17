/-
The three opening anchors: after the mask, after A, and after H.
Each phase stops before its subsequent opening challenge checks.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.AstOpenTrees

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000

namespace ZK60.Lib.SegmentRun.JHonest.AstOpenPhase

open ZK60 ZK60.Exec ZK60.Circuit
open ZK60.HonestOpen (Table MTable)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.AstOpenTrees
open ZK60.Lib.SegmentRun.JHonest.FreshStepJ
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2 maskFieldR pcsAtR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleProver (maskFromR maskRootOfR pcsFromR rootOfR)
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (lrV2OC)
open ZK60.Lib.SegmentRun.JPrivacy.QLBase (ebind ebind_run ebind_bounded ret_bounded)

inductive Phase where
  | a | h | ep
  deriving DecidableEq

variable {L : ℕ}

/-- Shared opening data, supplied from the accepted slot cursor and its head. -/
structure Data where
  tag : MTag
  ns : ℕ
  mask : MTable
  a : Table
  h : Table
  aRows : ℕ
  hRows : ℕ
  fs : List Block.MaskFunctional
  ca : List Block.ZClaim
  ch : List Block.ZClaim

def Data.rowOk (d : Data) : Prop := d.a.rows.length = d.aRows ∧ d.h.rows.length = d.hRows

def Data.fits (d : Data) : Prop :=
  d.ns ≤ 8 ∧ d.a.rows.length ≤ 76 ∧ d.h.rows.length ≤ 76 ∧
    d.aRows ≤ 76 ∧ d.hRows ≤ 76 ∧ d.ca.length ≤ 40 ∧ d.ch.length ≤ 40

instance (d : Data) : Decidable d.fits := inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))

@[irreducible] noncomputable def phaseOC (d : Data) (p : Phase) (t : Tr) : OC (QB L) Dig (Except String Tr) :=
  ebind (maskTreePrefixOC lrV2OC d.tag d.ns d.mask d.fs t) fun tm =>
    match p with
    | .a => .ret (.ok tm)
    | .h => pcsTreePrefixOC lrV2OC d.tag ⟨12, 14, 256⟩ d.a 12 2 256 d.aRows d.ca tm
    | .ep => ebind (pcsTreePrefixOC lrV2OC d.tag ⟨12, 14, 256⟩ d.a 12 2 256 d.aRows d.ca tm) fun ta =>
        pcsTreePrefixOC lrV2OC d.tag ⟨12, 14, 256⟩ d.h 12 2 256 d.hRows d.ch ta

/-- The oracle evaluation of the same three prefixes at the tables' actual roots. -/
noncomputable def phaseR (H : HIn → Dig) (d : Data) (p : Phase) (t : Tr) : Except String Tr :=
  ((maskFromR lrV2 H d.tag ZK60.ProtocolClassify.shdP_U ZK60.ProtocolClassify.shdP_hbij
      d.ns d.mask (maskRootOfR lrV2 H d.tag d.ns d.mask) d.fs t).bind fun mp =>
    maskFieldR lrV2 d.tag d.ns H (maskRootOfR lrV2 H d.tag d.ns d.mask) d.fs mp t).bind fun tm =>
    match p with
    | .a => .ok tm
    | .h => (pcsFromR lrV2 H d.tag ⟨12, 14, 256⟩ d.a (rootOfR lrV2 H d.tag 14 d.a) d.ca tm).bind fun po =>
        pcsAtR lrV2 d.tag 12 2 256 H (rootOfR lrV2 H d.tag 14 d.a) d.aRows d.ca po tm
    | .ep => ((pcsFromR lrV2 H d.tag ⟨12, 14, 256⟩ d.a (rootOfR lrV2 H d.tag 14 d.a) d.ca tm).bind fun po =>
        pcsAtR lrV2 d.tag 12 2 256 H (rootOfR lrV2 H d.tag 14 d.a) d.aRows d.ca po tm).bind fun ta =>
        (pcsFromR lrV2 H d.tag ⟨12, 14, 256⟩ d.h (rootOfR lrV2 H d.tag 14 d.h) d.ch ta).bind fun po =>
          pcsAtR lrV2 d.tag 12 2 256 H (rootOfR lrV2 H d.tag 14 d.h) d.hRows d.ch po ta

private theorem run_ret {α : Type} (G : QB L → Dig) (a : α) :
    (OC.ret a : OC (QB L) Dig α).run G = a := rfl

theorem phaseOC_run (G : QB L → Dig) (d : Data) (p : Phase) (t : Tr) :
    (phaseOC d p t).run G = phaseR (liftH G) d p t := by
  cases p <;> simp only [phaseOC, phaseR, ebind_run, maskTreePrefixOC_run, pcsTreePrefixOC_run, run_ret]

private theorem ok_bind {α β ε : Type} (a : α) (f : α → Except ε β) :
    (Except.ok a).bind f = f a := rfl

private theorem error_bind {α β ε : Type} (e : ε) (f : α → Except ε β) :
    (Except.error e).bind f = .error e := rfl

theorem phaseOC_key (G : QB L → Dig) (d : Data) (p : Phase) (t t' : Tr)
    (h : (phaseOC d p t).run G = .ok t') : t'.key = t.key := by
  unfold phaseOC at h
  rw [ebind_run] at h
  cases hm : (maskTreePrefixOC (L := L) lrV2OC d.tag d.ns d.mask d.fs t).run G with
  | error e => rw [hm, error_bind] at h; cases h
  | ok tm =>
    rw [hm, ok_bind] at h
    have hmk := maskTreePrefixOC_key lrV2OC G d.tag d.ns d.mask d.fs t tm hm
    cases p with
    | a => exact (Except.ok.inj h) ▸ hmk
    | h => exact (pcsTreePrefixOC_key lrV2OC G _ _ _ _ _ _ _ _ _ _ h).trans hmk
    | ep =>
      rw [ebind_run] at h
      cases ha : (pcsTreePrefixOC (L := L) lrV2OC d.tag ⟨12, 14, 256⟩ d.a 12 2 256 d.aRows d.ca tm).run G with
      | error e => rw [ha, error_bind] at h; cases h
      | ok ta =>
        rw [ha, ok_bind] at h
        exact (pcsTreePrefixOC_key lrV2OC G _ _ _ _ _ _ _ _ _ _ h).trans
          ((pcsTreePrefixOC_key lrV2OC G _ _ _ _ _ _ _ _ _ _ ha).trans hmk)

theorem disc_phaseOC (G : QB L → Dig) (k : Option Dig) (h47 : 47 ≤ L) (d : Data)
    (hl : d.tag.leaf ≠ k) (hn : d.tag.node ≠ k) (hr : d.rowOk) (p : Phase) (t : Tr) :
    Disc k G t.counter.toNat 0 (eC fun t' : Tr => t'.counter.toNat) (phaseOC d p t) := by
  unfold phaseOC
  refine disc_ebind (e1 := 0) (e2 := 0)
    (disc_maskTreePrefixOC G k h47 d.tag hl hn d.ns d.mask d.fs t) fun tm _ => ?_
  cases p with
  | a => exact disc_ret _ fun m hm => (Option.some.inj hm).symm
  | h => exact disc_pcsTreePrefixOC G k h47 d.tag hl hn _ d.a 12 2 256 d.aRows d.ca tm hr.1 rfl rfl
  | ep =>
    exact disc_ebind (e1 := 0) (e2 := 0)
      (disc_pcsTreePrefixOC G k h47 d.tag hl hn _ d.a 12 2 256 d.aRows d.ca tm hr.1 rfl rfl)
      (fun ta _ => disc_pcsTreePrefixOC G k h47 d.tag hl hn _ d.h 12 2 256 d.hRows d.ch ta hr.2 rfl rfl)

theorem maskTreeBudget_le (ns : ℕ) (hn : ns ≤ 8) : maskTreeBudget 1 ns ≤ 20000 := by
  unfold maskTreeBudget ZK60.Lib.SegmentRun.JPrivacy.QLMaskV.maskVB
  norm_num [ZK60.Exec.mQ]
  omega

theorem pcsTreeBudget_le (tr rows nc : ℕ) (ht : tr ≤ 76) (hr : rows ≤ 76) (hc : nc ≤ 40) :
    pcsTreeBudget 1 14 tr rows 12 2 256 nc 256 ≤ 50000 := by
  unfold pcsTreeBudget ZK60.Lib.SegmentRun.JPrivacy.QLOpenB.pStB ZK60.Lib.SegmentRun.JPrivacy.QLOpenB.pAtB
  omega

theorem phaseOC_bounded (d : Data) (hd : d.fits) (p : Phase) (t : Tr) :
    (phaseOC (L := L) d p t).Bounded 120000 := by
  obtain ⟨hn, hta, hth, hra, hrh, hca, hch⟩ := hd
  have hM : (maskTreePrefixOC (L := L) lrV2OC d.tag d.ns d.mask d.fs t).Bounded 20000 :=
    OC.Bounded.mono (maskTreePrefixOC_bounded lrV2OC _ _ _ _ _) (maskTreeBudget_le _ hn)
  have hA : ∀ t, (pcsTreePrefixOC (L := L) lrV2OC d.tag ⟨12, 14, 256⟩ d.a 12 2 256 d.aRows d.ca t).Bounded 50000 :=
    fun t => OC.Bounded.mono (pcsTreePrefixOC_bounded lrV2OC _ _ _ _ _ _ _ _ _)
      (pcsTreeBudget_le _ _ _ hta hra hca)
  have hH : ∀ t, (pcsTreePrefixOC (L := L) lrV2OC d.tag ⟨12, 14, 256⟩ d.h 12 2 256 d.hRows d.ch t).Bounded 50000 :=
    fun t => OC.Bounded.mono (pcsTreePrefixOC_bounded lrV2OC _ _ _ _ _ _ _ _ _)
      (pcsTreeBudget_le _ _ _ hth hrh hch)
  unfold phaseOC
  refine ebind_bounded (a := 20000) (b := 100000) hM ?_
  intro tm
  cases p with
  | a => exact ret_bounded _ 100000
  | h => exact OC.Bounded.mono (hA tm) (by omega)
  | ep => exact ebind_bounded (hA tm) hH

open ZK60.Lib (NonVacuitySpec NonVacuityWitness)

def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := ℕ
  premises ns := ns = 8
  honestAccepts ns := maskTreeBudget 1 ns ≤ 20000 ∧ ¬ maskTreeBudget 1 4000 ≤ 20000

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨(8 : ℕ), rfl, maskTreeBudget_le 8 (le_refl _), by decide⟩

end ZK60.Lib.SegmentRun.JHonest.AstOpenPhase
