/-
Item 4 of the J8 lane record, block `openingInput`, part 1: the LogUp balance and the reduction to the two site maps.
`OwnedBlock.openingInput v.srcEval csA (csH ++ [sum])` at J's block `k` returns as soon as the source claim map
`BlockSources.mapShieldClaims` accepts the `A` and `H` claim lists (`siteClaims`); the balance (J's block LogUp sum
claim, the closed claim `logupSumW16 c0` at every layer) passes `balanceOk` and every part of it is a data part of `H`.

* `splitLast_snoc`; `blk_srcEval` (J's block source map is `mapShieldClaims`); **`blk_sum_eq`** (the block's LogUp sum
  claim is `logupSumW16 c0`, through `BlkWireJ.blkP_eq` and `W16U1.logupSumW16_cfgU1`).
* **`bal_ok`**, **`bal_terms`**: closed evaluations of the balance claim.
* **`mapShield_of_sites`**, **`blk_openingInput_of_sites`**: the reduction.

Non-vacuity: the balance claim has `88` parts, value `0`; failure control: the empty `A` list is refused by
`siteClaims` (the schedule's `111` sites).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.BlkWireJ
import ZK60Formal.Lib.SegmentRun.JHonest.BlockSources
import ZK60Formal.Lib.SegmentRun.JHonest.OwnedBlock
import ZK60Formal.BlockW16U1Base

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JHonest.BlkBalJ

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.J ZK60.J.Run
open ZK60.RunShape ZK60.RunShape.Shield ZK60.RunShape.ShieldU1
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.BlockSources
open ZK60.B6b.TowerExec (TermJ)
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28Base (cfgAlgs)
open ZK60.Lib.SegmentRun.JHonest.BlkWireJ (blkP_eq)
open ZK60.J.Blk (splitLast balanceOk)
open private dataPart from ZK60Formal.Lib.SegmentRun.JHonest.BlockSources

/-! ## 1. The balance -/

theorem splitLast_snoc {α : Type} (l : List α) (x : α) : splitLast (l ++ [x]) = some (l, x) := by
  unfold splitLast
  rw [List.getLast?_append, List.getLast?_singleton, Option.some_or, Option.map_some, List.dropLast_concat]

/-- J's block source map is `mapShieldClaims`. -/
theorem blk_srcEval (P : NativeWiring.ShieldInstance) (k : Fin blocks) :
    ((cfgAlgs P).middle k).srcEval = mapShieldClaims := rfl

/-- **The block's LogUp sum claim is the closed claim `logupSumW16 c0`.** -/
theorem blk_sum_eq (P : NativeWiring.ShieldInstance) (hR : ShieldU1Run P.statement) (k : Fin blocks) :
    ((cfgAlgs P).middle k).P.logupSumClaim = DefW16.logupSumW16 Join.W16U1.c0 := by
  rw [blkP_eq P hR k]
  exact Join.W16U1.logupSumW16_cfgU1 _ _

set_option maxRecDepth 16000 in
/-- **The balance passes `balanceOk`.** -/
theorem bal_ok : balanceOk (DefW16.logupSumW16 Join.W16U1.c0) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
/-- **Every part of the balance is a data part of `H`.** -/
theorem bal_terms : ((DefW16.logupSumW16 Join.W16U1.c0).parts.mapM (fun p => dataPart shieldH p false)).isSome = true := by
  decide +kernel

/-! ## 2. The reduction to the site maps -/

set_option maxRecDepth 16000 in
/-- The balance has `88` parts (two per `H` plane). -/
theorem bal_len : (DefW16.logupSumW16 Join.W16U1.c0).parts.length = 88 := by
  decide +kernel

/-- **`mapShieldClaims` accepts** wherever both site maps do. -/
theorem mapShield_of_sites (ac hc : List Block.ZClaim) (a h : List (List TermJ × Fp2))
    (ha : siteClaims shieldA ac = some a) (hh : siteClaims shieldH hc = some h) :
    ∃ src, mapShieldClaims ac hc (DefW16.logupSumW16 Join.W16U1.c0) = some src := by
  obtain ⟨ts, hts⟩ := Option.isSome_iff_exists.mp bal_terms
  have hb := bal_ok
  unfold balanceOk at hb
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
  have hne : (DefW16.logupSumW16 Join.W16U1.c0).parts ≠ [] :=
    List.ne_nil_of_length_pos (by rw [bal_len]; decide)
  refine ⟨⟨a, h ++ [(ts.flatten, Fp2.zero)], true⟩, ?_⟩
  simp [mapShieldClaims, mapBlockClaims, ha, hh, hts, hb.1, hne]

/-- **J's block `openingInput` returns** wherever both site maps accept the loop's claim lists. -/
theorem blk_openingInput_of_sites (P : NativeWiring.ShieldInstance) (hR : ShieldU1Run P.statement) (k : Fin blocks)
    (csA hs : List Block.ZClaim) (a h : List (List TermJ × Fp2))
    (ha : siteClaims shieldA csA = some a) (hh : siteClaims shieldH hs = some h) :
    ∃ src va vh, OwnedBlock.openingInput ((cfgAlgs P).middle k).srcEval csA
      (hs ++ [((cfgAlgs P).middle k).P.logupSumClaim]) = .ok (src, va, vh) := by
  obtain ⟨src, hsrc⟩ := mapShield_of_sites csA hs a h ha hh
  refine ⟨src, csA.map Block.ZClaim.value, hs.map Block.ZClaim.value ++ [Fp2.zero], ?_⟩
  rw [blk_sum_eq P hR k, blk_srcEval]
  simp [OwnedBlock.openingInput, splitLast_snoc, bal_ok, hsrc, Bind.bind, Except.bind]

/-! ## Non-vacuity -/

/-- Non-vacuity. Fixture: the block balance claim: `88` parts, value `0`, every part a data part of `H`. Failure
control: `siteClaims` refuses the empty `A` list (the layout has `111` sites). -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Block.ZClaim
  premises z := z = DefW16.logupSumW16 Join.W16U1.c0
  honestAccepts z := z.parts.length = 88 ∧ balanceOk z = true ∧ siteClaims shieldA [] = none

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  refine ⟨_, rfl, ?_⟩
  exact ⟨bal_len, bal_ok, by decide⟩

end ZK60.Lib.SegmentRun.JHonest.BlkBalJ
