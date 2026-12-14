/-
The block `α` refusal's table test against the counted bad set (item 5 of the J8 lane record, session 16): if `α` is
the fold of ANY entry (column `t < 16`, index `i < 2^14`) of block `k`'s table columns, then `α` lies in
`BlkAlphaSiteJ.blkAlphaBadJ P k β γ`, the set counted at `≤ 2^17` (`blkAlphaBadJ_card`). So the `α` values S's
corrected refusal rejects (`α` equals a folded table entry), read in `K`, are among the counted ones: the refusal's
probability is bounded by the existing count, with no re-accounting.

* **`foldWd_mem_badJ`**: a folded entry is in the counted set (so the refused `α` values, read in `K`, are among
  the counted ones).

Non-vacuity: `msbIndex 14 (msbBits 14 5) = 5` (the index bijection the bridge reads); failure control: `5 ≠ 6`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.BlkWireJ

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JHonest.BlkTabBadJ

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Circuit ZK60.J
open ZK60.ProtocolClassify (shdP_U shdP_hU shdP_K)
open ZK60.RunShape.Shield (ShieldLayer shieldShape shieldS0)
open ZK60.RunShape.ShieldU1 (ShieldU1Run)
open ZK60.HonestShieldU1 (blkU1AlphaBadSet_mem_TU1 shdU1_layer shdU1_blkPub)
open ZK60.Exec.Block.Join.W16.Tab (foldWd toK_foldWd)
open ZK60.Exec.Block.Join.W16U1.Tab (tabTupU1)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.BlkAlphaSiteJ (blkAlphaBadJ)

variable (P : NativeWiring.ShieldInstance) (hR : ShieldU1Run P.statement) (k : Fin blocks)

/-- **A folded table entry of block `k` lies in the counted bad set.** -/
theorem foldWd_mem_badJ (b g : Fp2) (t : Fin 16) (i : ℕ) (hi : i < 2 ^ 14) :
    (foldWd b g (tabTupU1 (shdU1_blkPub P.statement hR k.val k.isLt) (shieldShape (shdU1_layer k.val k.isLt)).nG
      t.val i)).toK shdP_U ∈ blkAlphaBadJ P k b g := by
  unfold blkAlphaBadJ
  split
  · rw [toK_foldWd shdP_U shdP_hU]
    have hm := blkU1AlphaBadSet_mem_TU1 (shdU1_layer k.val k.isLt) (shdU1_blkPub P.statement hR k.val k.isLt) [b, g]
      (t, msbBits 14 i)
    unfold ZK60.Exec.Block.Join.W16U1.Look.TU1 at hm
    rw [msbIndex_msbBits 14 i hi] at hm
    exact hm
  · exact absurd hR ‹_›

/-! ## Non-vacuity -/

def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := ℕ
  premises i := i = 5
  honestAccepts i := msbIndex 14 (msbBits 14 i) = i ∧ i ≠ 6

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨(5 : ℕ), rfl, msbIndex_msbBits 14 5 (by norm_num), by decide⟩

end ZK60.Lib.SegmentRun.JHonest.BlkTabBadJ
