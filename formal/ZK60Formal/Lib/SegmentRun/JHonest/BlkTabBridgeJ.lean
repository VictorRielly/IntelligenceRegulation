/-
Item 5 of the J8 lane, the block `α` bridge: the corrected spine S's block refusal (`LeafRuleRunC.jBlkTabBad`, the
deployed zero-denominator test) and the legacy guard the honest block arithmetic carries
(`HonestShieldU1.blkU1AlphaBad = false`) are the same event at canonical `α`.

* `jBlkTabBad_eq`: under `ShieldU1Run`, block `k`'s test is `tabBadAt` at `shdU1_layer k` and `shdU1_blkPub`
  (the same `min k 25` index and the same `cast` of the public data).
* **`blkU1AlphaBad_false_of_tab`**: `jBlkTabBad = false` and `α` canonical give `blkU1AlphaBad = false` (a legacy hit
  is an active entry `i < 2^14` of some column `t < 16` with `α = foldWd β γ (tabTupU1 ..)`, i.e. a `tabBadAt` hit).
* The probability side needs no new term: S's refused `α` set is inside the counted set `BlkAlphaSiteJ.blkAlphaBadJ`
  (`BlkTabBadJ.foldWd_mem_badJ`), of size `≤ 2^17` (`BlkAlphaSiteJ.blkAlphaBadJ_card`), already charged at block
  `k`'s kind-5 site.

Non-vacuity: at the layer-0 table, `α` equal to the fold of entry `0` of column `0` makes the test fire (failure
control), and the bridge's premise is then false; `α` off every fold is the honest branch (the generic statement).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.LeafRuleRunC
import ZK60Formal.HonestShieldU1BlockTables

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JHonest.BlkTabBridgeJ

open ZK60 ZK60.Exec ZK60.Circuit
open ZK60.ProtocolClassify ZK60.HonestClassify
open ZK60.RunShape
open ZK60.RunShape.Shield (ShieldLayer shieldS0 shieldShape shieldCal)
open ZK60.RunShape.ShieldU1 (shieldExportU1 shieldExportU1_uniform shieldExportU1_length ShieldU1Run)
open ZK60.HonestShieldU1 (blkU1AlphaBad shdU1_layer shdU1_layer_mem shdU1_blkPub blkU1TabActiveLen_le)
open ZK60.Block (BlockPublic)
open ZK60.Exec.Block.Join.W16.Tab (foldWd)
open ZK60.Exec.Block.Join.W16U1.Tab (tabTupU1)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRunC (tabBadAt jBlkTabBad tabBadAt_iff)

/-- **Block `k`'s deployed test is `tabBadAt` at the honest layer and public data.** -/
theorem jBlkTabBad_eq (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp) (k : ℕ) (hk : k < 26)
    (bga : Fp2 × Fp2 × Fp2) :
    jBlkTabBad Rp k bga = tabBadAt (shdU1_layer k hk) (shdU1_blkPub Rp hR k hk) bga := by
  have hmin : min k 25 = k := by omega
  have he : k < shieldExportU1.length := by rw [shieldExportU1_length]; exact hk
  have hb : k < Rp.blks.length := by rw [shdU1_blks_length hR]; exact hk
  unfold jBlkTabBad
  simp only [hmin, List.getElem?_eq_getElem he, List.getElem?_eq_getElem hb]
  rw [dite_cond_eq_true (eq_true (shdU1_blk_cal_eq hR k hk))]
  rfl

/-- **The bridge**: S's block test not firing gives the legacy guard, at canonical `α`. -/
theorem blkU1AlphaBad_false_of_tab (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp) (k : ℕ) (hk : k < 26)
    (bga : Fp2 × Fp2 × Fp2) (ha : bga.2.2.Canon) (h : jBlkTabBad Rp k bga = false) :
    blkU1AlphaBad (shdU1_layer k hk) (shdU1_blkPub Rp hR k hk) bga = false := by
  cases hbad : blkU1AlphaBad (shdU1_layer k hk) (shdU1_blkPub Rp hR k hk) bga with
  | false => rfl
  | true =>
    exfalso
    have hnG := (shieldExportU1_uniform _ (shdU1_layer_mem k hk)).2.2.2.2.2.2.2
    unfold blkU1AlphaBad at hbad
    obtain ⟨t, -, ht⟩ := List.any_eq_true.mp hbad
    obtain ⟨i, hiMem, hiZ⟩ := List.any_eq_true.mp ht
    have hi14 : i < 2 ^ 14 := lt_of_lt_of_le (List.mem_range.mp hiMem) (blkU1TabActiveLen_le _ hnG t)
    have hcanF : (foldWd bga.1 bga.2.1 (tabTupU1 (shdU1_blkPub Rp hR k hk) (shdU1_layer k hk).nG t.val i)).Canon :=
      Fp2.canon_add _ _
    have h0 := (isZero_iff_toK shdP_U shdP_hU _ (Fp2.canon_sub _ _ ha hcanF)).mp hiZ
    rw [Fp2.toK_sub shdP_U _ _ ha hcanF, sub_eq_zero] at h0
    have heq := Fp2.toK_injective shdP_U shdP_hU ha hcanF h0
    have hT : tabBadAt (shdU1_layer k hk) (shdU1_blkPub Rp hR k hk) bga = true :=
      (tabBadAt_iff _ _ bga).mpr ⟨t, ⟨i, hi14⟩, heq.symm⟩
    rw [jBlkTabBad_eq Rp hR k hk bga, hT] at h
    cases h

/-! ## Non-vacuity -/

/-- Non-vacuity. Fixture: the triple `(β, γ, α) = (0, 0, foldWd 0 0 (tabTupU1 Pb nG 0 0))` at any layer and public
data. Failure control: the test fires there (`tabBadAt = true`), so the bridge's premise fails; the honest branch is
the generic statement `blkU1AlphaBad_false_of_tab`. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Fp2 × Fp2
  premises x := x = (Fp2.zero, Fp2.zero)
  honestAccepts x :=
    (∀ (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp) (k : ℕ) (hk : k < 26) (bga : Fp2 × Fp2 × Fp2),
      bga.2.2.Canon → jBlkTabBad Rp k bga = false →
        blkU1AlphaBad (shdU1_layer k hk) (shdU1_blkPub Rp hR k hk) bga = false) ∧
    ∀ (Ly : ShieldLayer) (Pb : BlockPublic (shieldShape Ly)),
      tabBadAt Ly Pb (x.1, x.2, foldWd x.1 x.2 (tabTupU1 Pb (shieldShape Ly).nG 0 0)) = true

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  refine ⟨_, rfl, blkU1AlphaBad_false_of_tab, fun Ly Pb => ?_⟩
  exact (tabBadAt_iff _ _ _).mpr ⟨0, 0, rfl⟩

end ZK60.Lib.SegmentRun.JHonest.BlkTabBridgeJ
