/-
Opening prefixes with their stored Merkle trees. The trees use the salted
leaf rule and do not consume challenges under the run key.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.AstOpenPrefix
import ZK60Formal.Lib.SegmentRun.JHonest.FreshBlkJ

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000

namespace ZK60.Lib.SegmentRun.JHonest.AstOpenTrees

open ZK60 ZK60.Exec ZK60.Circuit
open ZK60.ProtocolClassify (shdP_U shdP_hbij)
open ZK60.HonestOpen (Table MTable mTab)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.OpeningBackends (CommitShape)
open ZK60.Lib.SegmentRun.JHonest.FreshLogJ
open ZK60.Lib.SegmentRun.JHonest.FreshStepJ
open ZK60.Lib.SegmentRun.JHonest.AstOpenPrefix
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule lrV2 maskFieldR pcsAtR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleProver (maskFromR maskRootOfR pcsFromR rootOfR)
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (LeafOC lrV2OC readRoot)
open ZK60.Lib.SegmentRun.JPrivacy.QLOpen (tableTreeOC tableTree_root tableTreeOC_bounded)
open ZK60.Lib.SegmentRun.JPrivacy.QLMaskV (maskVB)
open ZK60.Lib.SegmentRun.JPrivacy.QLOpenB (pStB pAtB)

section Generic

variable {lr : LeafRule} {L : ℕ} (lo : LeafOC lr L)

/-- The mask tree, its opening, and the verifier's replay from the same start. -/
@[irreducible] noncomputable def maskTreePrefixOC (tag : MTag) (ns : ℕ) (Tm : MTable)
    (fs : List Block.MaskFunctional) (t : Tr) : OC (QB L) Dig (Except String Tr) :=
  (tableTreeOC lo tag 12 (mTab ns (cosetPt (rootFp 12)) Tm)).bind fun lv =>
    maskPrefixOC lo shdP_U shdP_hbij tag ns ns Tm lv ((readRoot lv).getD zeroDig) fs t

theorem maskTreePrefixOC_run (G : QB L → Dig) (tag : MTag) (ns : ℕ) (Tm : MTable)
    (fs : List Block.MaskFunctional) (t : Tr) :
    (maskTreePrefixOC lo tag ns Tm fs t).run G =
      (maskFromR lr (liftH G) tag shdP_U shdP_hbij ns Tm
        (maskRootOfR lr (liftH G) tag ns Tm) fs t).bind fun mp =>
          maskFieldR lr tag ns (liftH G) (maskRootOfR lr (liftH G) tag ns Tm) fs mp t := by
  unfold maskTreePrefixOC
  rw [OC.run_bind, tableTree_root, Option.getD_some,
    ZK60.Lib.SegmentRun.JPrivacy.QLBlock.rootOf_mask, maskPrefixOC_run]

theorem maskTreePrefixOC_key (G : QB L → Dig) (tag : MTag) (ns : ℕ) (Tm : MTable)
    (fs : List Block.MaskFunctional) (t t' : Tr)
    (h : (maskTreePrefixOC lo tag ns Tm fs t).run G = .ok t') : t'.key = t.key := by
  unfold maskTreePrefixOC at h
  rw [OC.run_bind] at h
  exact maskPrefixOC_key lo shdP_U shdP_hbij G tag ns ns Tm _ _ fs t t' h

def maskTreeBudget (bd ns : ℕ) : ℕ :=
  (2 ^ 12 * bd + 2 ^ 12) +
    ((1 + (1 + ((2 * ns + 2) + (1 + (mQ + 0))))) + (maskVB bd ns + 0))

theorem maskTreePrefixOC_bounded (tag : MTag) (ns : ℕ) (Tm : MTable)
    (fs : List Block.MaskFunctional) (t : Tr) :
    (maskTreePrefixOC lo tag ns Tm fs t).Bounded (maskTreeBudget lo.bd ns) := by
  unfold maskTreePrefixOC maskTreeBudget
  exact OC.Bounded.bind (tableTreeOC_bounded lo tag 12 _) fun lv =>
    maskPrefixOC_bounded lo shdP_U shdP_hbij tag ns ns Tm lv _ fs t

/-- A table tree, its stored PCS opening, and the verifier's replay. -/
@[irreducible] def pcsTreePrefixOC (tag : MTag) (g : CommitShape) (T : Table) (logN lr' q rows : ℕ)
    (cs : List Block.ZClaim) (t : Tr) : OC (QB L) Dig (Except String Tr) :=
  (tableTreeOC lo tag g.depth T).bind fun lv =>
    pcsPrefixOC lo tag g T lv logN lr' q rows ((readRoot lv).getD zeroDig) cs t

theorem pcsTreePrefixOC_run (G : QB L → Dig) (tag : MTag) (g : CommitShape) (T : Table)
    (logN lr' q rows : ℕ) (cs : List Block.ZClaim) (t : Tr) :
    (pcsTreePrefixOC lo tag g T logN lr' q rows cs t).run G =
      (pcsFromR lr (liftH G) tag g T (rootOfR lr (liftH G) tag g.depth T) cs t).bind fun po =>
        pcsAtR lr tag logN lr' q (liftH G) (rootOfR lr (liftH G) tag g.depth T) rows cs po t := by
  unfold pcsTreePrefixOC
  rw [OC.run_bind, tableTree_root, Option.getD_some, pcsPrefixOC_run]

theorem pcsTreePrefixOC_key (G : QB L → Dig) (tag : MTag) (g : CommitShape) (T : Table)
    (logN lr' q rows : ℕ) (cs : List Block.ZClaim) (t t' : Tr)
    (h : (pcsTreePrefixOC lo tag g T logN lr' q rows cs t).run G = .ok t') : t'.key = t.key := by
  unfold pcsTreePrefixOC at h
  rw [OC.run_bind] at h
  exact pcsPrefixOC_key lo G tag g T _ logN lr' q rows _ cs t t' h

def pcsTreeBudget (bd depth tRows rows logN lr' q nc chk : ℕ) : ℕ :=
  (2 ^ depth * bd + 2 ^ depth) + (pStB tRows nc chk + pAtB bd logN lr' q rows nc)

theorem pcsTreePrefixOC_bounded (tag : MTag) (g : CommitShape) (T : Table)
    (logN lr' q rows : ℕ) (cs : List Block.ZClaim) (t : Tr) :
    (pcsTreePrefixOC lo tag g T logN lr' q rows cs t).Bounded
      (pcsTreeBudget lo.bd g.depth T.rows.length rows logN lr' q cs.length g.checks) := by
  unfold pcsTreePrefixOC pcsTreeBudget
  exact OC.Bounded.bind (tableTreeOC_bounded lo tag g.depth T) fun lv =>
    pcsPrefixOC_bounded lo tag g T lv logN lr' q rows _ cs t

end Generic

section Salted

variable {L : ℕ} (G : QB L → Dig) (k : Option Dig) (h47 : 47 ≤ L)
  (tag : MTag) (hl : tag.leaf ≠ k) (hn : tag.node ≠ k)

include h47 hl hn

theorem disc_maskTreePrefixOC (ns : ℕ) (Tm : MTable) (fs : List Block.MaskFunctional) (t : Tr) :
    Disc k G t.counter.toNat 0 (eC fun t' : Tr => t'.counter.toNat)
      (maskTreePrefixOC lrV2OC tag ns Tm fs t) := by
  unfold maskTreePrefixOC
  refine FreshBlkJ.disc_bind_freeV (fun m => FreshTreeJ.logBelow_tableTreeOC G tag hl hn _ _) fun lv => ?_
  exact disc_maskPrefixOC lrV2OC shdP_U shdP_hbij G k h47 tag
    (fun s b m => logBelow_liftHashOC_key G k m _ hl) hn ns ns (le_refl _) Tm lv _ fs t

theorem disc_pcsTreePrefixOC (g : CommitShape) (T : Table) (logN lr' q rows : ℕ)
    (cs : List Block.ZClaim) (t : Tr) (hT : T.rows.length = rows)
    (hg : g.logN = logN) (hc : g.checks = q) :
    Disc k G t.counter.toNat 0 (eC fun t' : Tr => t'.counter.toNat)
      (pcsTreePrefixOC lrV2OC tag g T logN lr' q rows cs t) := by
  unfold pcsTreePrefixOC
  refine FreshBlkJ.disc_bind_freeV (fun m => FreshTreeJ.logBelow_tableTreeOC G tag hl hn _ _) fun lv => ?_
  exact disc_pcsPrefixOC lrV2OC G k h47 tag
    (fun s b m => logBelow_liftHashOC_key G k m _ hl) hn g T lv logN lr' q rows _ cs t hT hg hc

end Salted

open ZK60.Lib (NonVacuitySpec NonVacuityWitness)

/-- The actual opening dimensions fit a million-query budget, including the trees. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := ℕ
  premises nc := nc = 40
  honestAccepts nc := pcsTreeBudget 1 14 76 76 12 2 256 nc 256 < 2 ^ 20 ∧
    ¬ pcsTreeBudget 1 20 76 76 12 2 256 nc 256 < 2 ^ 20

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := ⟨(40 : ℕ), rfl, by decide, by decide⟩

end ZK60.Lib.SegmentRun.JHonest.AstOpenTrees
