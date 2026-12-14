/-
Opening-site anchors: the mask and PCS prefix computations, without the later
opening challenges. Each verifier replays its prover's reads from the same
transcript, preserving the run key and the counter discipline.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.FreshIncSJ
import ZK60Formal.Lib.SegmentRun.JHonest.KeyRJ
import ZK60Formal.Lib.SegmentRun.JPrivacy.QLOpenB

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000

namespace ZK60.Lib.SegmentRun.JHonest.AstOpenPrefix

open ZK60 ZK60.Exec ZK60.Circuit
open ZK60.HonestOpen (Table MTable mTab ofMO)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.OpeningBackends (CommitShape)
open ZK60.Lib.SegmentRun.JHonest.FreshLogJ
open ZK60.Lib.SegmentRun.JHonest.FreshStepJ
open ZK60.Lib.SegmentRun.JHonest.FreshOpenJ
open ZK60.Lib.SegmentRun.JHonest.FreshIncJ
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule maskFieldR pcsAtR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleProver (maskFromR maskRootOfR pcsFromR)
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (LeafOC readRoot)
open ZK60.Lib.SegmentRun.JPrivacy.QLOpen (tableTreeOC tableTree_path rhosBd)
open ZK60.Lib.SegmentRun.JPrivacy.QLMask (maskProveOC maskProveOC_run maskProveOC_bounded)
open ZK60.Lib.SegmentRun.JPrivacy.QLMaskV (maskFieldOC maskFieldOC_run maskFieldOC_bounded maskVB)
open ZK60.Lib.SegmentRun.JPrivacy.QLOpenAH (pcsStoredOC pcsStoredOC_run maskFromR_ok)
open ZK60.Lib.SegmentRun.JPrivacy.QLOpenB (pStB pAtB pcsStoredOC_bounded pcsAtOC_bounded')
open ZK60.Lib.SegmentRun.JPrivacy.QLEpV (pcsAtOC pcsAtOC_run)
open ZK60.Lib.SegmentRun.JPrivacy.QLBase (ebind ebind_run ebind_bounded)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TailRep (idxSq)

private theorem ok_bind {α β ε : Type} (a : α) (f : α → Except ε β) :
    (Except.ok a).bind f = f a := rfl

section Mask

variable {lr : LeafRule} {L : ℕ} (lo : LeafOC lr L) {K : Type} [Field K] [Algebra GF K]
  (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))

/-- The mask opening and its check, stopping at the A-opening anchor. -/
noncomputable def maskPrefixOC (tag : MTag) (Sv ns : ℕ) (Tm : MTable) (lv : List (Array Dig))
    (root : Dig) (fs : List Block.MaskFunctional) (t : Tr) : OC (QB L) Dig (Except String Tr) :=
  (maskProveOC U hbij (rootFp 9) (rootFp 12) lv Tm ns (fs.map toMF) t).bind fun mp =>
    maskFieldOC lo tag Sv root fs (ofMO mp.1) t

theorem maskPrefixOC_run (G : QB L → Dig) (tag : MTag) (Sv ns : ℕ) (Tm : MTable)
    (fs : List Block.MaskFunctional) (t : Tr) :
    (maskPrefixOC lo U hbij tag Sv ns Tm
        ((tableTreeOC lo tag 12 (mTab ns (cosetPt (rootFp 12)) Tm)).run G)
        (maskRootOfR lr (liftH G) tag ns Tm) fs t).run G
      = (maskFromR lr (liftH G) tag U hbij ns Tm (maskRootOfR lr (liftH G) tag ns Tm) fs t).bind
          (fun mp => maskFieldR lr tag Sv (liftH G) (maskRootOfR lr (liftH G) tag ns Tm) fs mp t) := by
  rw [maskFromR_ok U hbij G, ok_bind]
  unfold maskPrefixOC
  rw [OC.run_bind, maskProveOC_run U hbij (rootFp 9) (rootFp 12) G tag _ Tm ns _ _
    (fun j hj => tableTree_path lo G tag 12 _ j hj), maskFieldOC_run]

theorem maskPrefixOC_key (G : QB L → Dig) (tag : MTag) (Sv ns : ℕ) (Tm : MTable)
    (lv : List (Array Dig)) (root : Dig) (fs : List Block.MaskFunctional) (t t' : Tr)
    (h : (maskPrefixOC lo U hbij tag Sv ns Tm lv root fs t).run G = .ok t') : t'.key = t.key := by
  unfold maskPrefixOC at h
  rw [OC.run_bind, maskFieldOC_run] at h
  exact KeyRJ.maskFieldR_key lr (liftH G) tag Sv root fs _ t t' h

theorem maskPrefixOC_bounded (tag : MTag) (Sv ns : ℕ) (Tm : MTable) (lv : List (Array Dig))
    (root : Dig) (fs : List Block.MaskFunctional) (t : Tr) :
    (maskPrefixOC lo U hbij tag Sv ns Tm lv root fs t).Bounded
      ((1 + (1 + ((2 * ns + 2) + (1 + (mQ + 0))))) + (maskVB lo.bd Sv + 0)) := by
  unfold maskPrefixOC
  exact OC.Bounded.bind (maskProveOC_bounded U hbij _ _ lv Tm ns _ t)
    (fun mp => maskFieldOC_bounded lo tag Sv root fs (ofMO mp.1) t)

theorem disc_maskPrefixOC (G : QB L → Dig) (k : Option Dig) (h47 : 47 ≤ L)
    (tag : MTag) (hlo : ∀ s b m, LogBelow k m G (lo.oc tag s b)) (hn : tag.node ≠ k)
    (Sv ns : ℕ) (hns : ns ≤ Sv) (Tm : MTable) (lv : List (Array Dig))
    (root : Dig) (fs : List Block.MaskFunctional) (t : Tr) :
    Disc k G t.counter.toNat 0 (eC fun t' : Tr => t'.counter.toNat)
      (maskPrefixOC lo U hbij tag Sv ns Tm lv root fs t) := by
  unfold maskPrefixOC
  exact disc_mono_e (Nat.zero_le _) (disc_forkU
    (discU_maskProveOC G k h47 U hbij _ _ lv Tm ns _ t)
    (discX_maskFieldOC lo G k h47 tag hlo hn Sv root fs _ t).disc (by omega))

end Mask

section Pcs

variable {lr : LeafRule} {L : ℕ} (lo : LeafOC lr L)

/-- One stored PCS opening and its check, stopping before the next opening check. -/
def pcsPrefixOC (tag : MTag) (g : CommitShape) (T : Table) (lv : List (Array Dig))
    (logN lr' q rows : ℕ) (root : Dig) (cs : List Block.ZClaim) (t : Tr) :
    OC (QB L) Dig (Except String Tr) :=
  ebind (pcsStoredOC lv g T root cs t) fun po => pcsAtOC lo tag logN lr' q root rows cs po t

theorem pcsPrefixOC_run (G : QB L → Dig) (tag : MTag) (g : CommitShape) (T : Table)
    (logN lr' q rows : ℕ) (root : Dig) (cs : List Block.ZClaim) (t : Tr) :
    (pcsPrefixOC lo tag g T ((tableTreeOC lo tag g.depth T).run G) logN lr' q rows root cs t).run G
      = (pcsFromR lr (liftH G) tag g T root cs t).bind
          (fun po => pcsAtR lr tag logN lr' q (liftH G) root rows cs po t) := by
  unfold pcsPrefixOC
  rw [ebind_run, pcsStoredOC_run lo G]
  cases pcsFromR lr (liftH G) tag g T root cs t with
  | error e => rfl
  | ok po => exact pcsAtOC_run lo G tag logN lr' q root rows cs po t

theorem pcsPrefixOC_key (G : QB L → Dig) (tag : MTag) (g : CommitShape) (T : Table)
    (lv : List (Array Dig)) (logN lr' q rows : ℕ) (root : Dig) (cs : List Block.ZClaim) (t t' : Tr)
    (h : (pcsPrefixOC lo tag g T lv logN lr' q rows root cs t).run G = .ok t') : t'.key = t.key := by
  unfold pcsPrefixOC at h
  rw [ebind_run] at h
  cases hp : (pcsStoredOC (L := L) lv g T root cs t).run G with
  | error e => rw [hp] at h; cases h
  | ok po =>
    rw [hp] at h
    change (pcsAtOC lo tag logN lr' q root rows cs po t).run G = .ok t' at h
    rw [pcsAtOC_run] at h
    exact KeyRJ.pcsAtR_key lr (liftH G) tag logN lr' q root rows cs po t t' h

theorem pcsPrefixOC_bounded (tag : MTag) (g : CommitShape) (T : Table) (lv : List (Array Dig))
    (logN lr' q rows : ℕ) (root : Dig) (cs : List Block.ZClaim) (t : Tr) :
    (pcsPrefixOC lo tag g T lv logN lr' q rows root cs t).Bounded
      (pStB T.rows.length cs.length g.checks + pAtB lo.bd logN lr' q rows cs.length) := by
  unfold pcsPrefixOC
  exact ebind_bounded (pcsStoredOC_bounded lv g T root cs t)
    (fun po => pcsAtOC_bounded' lo tag logN lr' q root rows cs po t)

theorem disc_pcsPrefixOC (G : QB L → Dig) (k : Option Dig) (h47 : 47 ≤ L)
    (tag : MTag) (hlo : ∀ s b m, LogBelow k m G (lo.oc tag s b)) (hn : tag.node ≠ k)
    (g : CommitShape) (T : Table) (lv : List (Array Dig)) (logN lr' q rows : ℕ)
    (root : Dig) (cs : List Block.ZClaim) (t : Tr) (hT : T.rows.length = rows)
    (hg : g.logN = logN) (hc : g.checks = q) :
    Disc k G t.counter.toNat 0 (eC fun t' : Tr => t'.counter.toNat)
      (pcsPrefixOC lo tag g T lv logN lr' q rows root cs t) := by
  unfold pcsPrefixOC
  exact disc_mono_e (Nat.zero_le _) (disc_ebind_forkU
    (discU_pcsStoredOC G k h47 lv g T root cs t)
    (fun po _ => (discX_pcsAtOC lo G k h47 tag hlo hn logN lr' q root rows cs po t).disc)
    (le_of_eq (stored_eq g T (cs.map toZClaim) rows logN q hT hg hc)))

end Pcs

open ZK60.Lib (NonVacuitySpec NonVacuityWitness)

/-- The real four-slot mask prefix fits its replay; an extra prover slot does not. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := ℕ
  premises n := n = 4
  honestAccepts n :=
    1 + (2 * n + 2 + idxSq mQ mQ) ≤ 1 + (2 * 4 + 2 + idxSq mQ mQ) ∧
    ¬ 1 + (2 * 5 + 2 + idxSq mQ mQ) ≤ 1 + (2 * 4 + 2 + idxSq mQ mQ)

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := ⟨(4 : ℕ), rfl, by omega, by omega⟩

end ZK60.Lib.SegmentRun.JHonest.AstOpenPrefix
