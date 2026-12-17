/-
Profile J (`w16b6j-dev-v1`), lane J7 instance (D108), `J7FixedStmtVerifyData` pieces: **the joint tower's later-rung
code facts at J**, the code premises of `LaterJointJ.hLaterJ_inst` / `KnowJT.jcs_census_bound_J7_tight` discharged.

* `twoAdicRoot18_toGF`, `twoAdicRoot14_toGF`, `twoAdicRoot15_toGF` and `ptsK_inj_of`: the evaluation points of W2
  (`2^18`), W3 (`2^14`) and BASE (`2^15`) are distinct in any `K ⊇ GF`;
* `ljCode_facts`: for a later shape `s` with distinct points, `ljEncB s` is injective, its range has distance
  `2^codeLog − (width + pads − 1)`, `2·ljRad s` is below it, and BBCIKS20's mutual bound holds with `2^codeLog` bad
  values (`B6bFirstSound.firstCode_facts`);
* `ljCodeJ`: the bundle at J: `henc2 hd2 h22 hmca2` (W2), `henc3 hd3 h23 hmca3` (W3), `hAJ hcaB hencB hdB h2B heBA`
  (BASE, `A = 2^15`, `eB = eA = ljRad sBJ`) and `hcap` (`ConstJT.ljCapL_J_le`), at `e2J = ljRad s2J`, `B2J = 2^18`,
  `e3J = ljRad s3J`, `B3J = 2^14`.

No premise: every fact is proved at J's public shapes.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the radii are positive and twice each is below its distance at J;
failure fixture `ljRad_fail`: one more than W3's radius breaks `2e < d`, so the radius is the largest admissible.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.ConstJT
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.LaterCodeJ

open ZK60 ZK60.Exec
open ZK60.B6b ZK60.B6b.TowerExec
open Code (MinDist MCA CAOn)
open ZK60.Circuit (GF gP)
open ZK60.Lib.SegmentRun.JTowerSound.LaterSixJ (ljEncB)
open ZK60.Lib.SegmentRun.JTowerSound.LaterJointJ (s2J s3J sBJ hn2J hn3J hnBJ)
open ZK60.Lib.SegmentRun.JTowerSound.LaterPlug (ljCapL)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJ (uJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJT (ljRad capLJ ljCapL_J_le)

/-! ## 1. Distinct evaluation points -/

section Pts

theorem twoAdicRoot18_toGF : (twoAdicRoot 18).toGF = rootGF 18 := by
  have h1 : ((P64 - 1) >>> 32).toNat = 4294967295 := by decide
  have h2 : (UInt64.ofNat (2 ^ (32 - 18))).toNat = 16384 := by decide
  have h3 : (gP - 1) / 2 ^ 18 = 4294967295 * 16384 := by
    rw [gP_div_two_pow (by norm_num : 18 ≤ 32)]
    norm_num
  rw [twoAdicRoot, Fp.toGF_pow, Fp.toGF_pow, h1, h2, rootGF, h3, pow_mul]
  rw [show (⟨7⟩ : Fp) = seven from rfl, seven_toGF]

theorem twoAdicRoot14_toGF : (twoAdicRoot 14).toGF = rootGF 14 := by
  have h1 : ((P64 - 1) >>> 32).toNat = 4294967295 := by decide
  have h2 : (UInt64.ofNat (2 ^ (32 - 14))).toNat = 262144 := by decide
  have h3 : (gP - 1) / 2 ^ 14 = 4294967295 * 262144 := by
    rw [gP_div_two_pow (by norm_num : 14 ≤ 32)]
    norm_num
  rw [twoAdicRoot, Fp.toGF_pow, Fp.toGF_pow, h1, h2, rootGF, h3, pow_mul]
  rw [show (⟨7⟩ : Fp) = seven from rfl, seven_toGF]

theorem twoAdicRoot15_toGF : (twoAdicRoot 15).toGF = rootGF 15 := by
  have h1 : ((P64 - 1) >>> 32).toNat = 4294967295 := by decide
  have h2 : (UInt64.ofNat (2 ^ (32 - 15))).toNat = 131072 := by decide
  have h3 : (gP - 1) / 2 ^ 15 = 4294967295 * 131072 := by
    rw [gP_div_two_pow (by norm_num : 15 ≤ 32)]
    norm_num
  rw [twoAdicRoot, Fp.toGF_pow, Fp.toGF_pow, h1, h2, rootGF, h3, pow_mul]
  rw [show (⟨7⟩ : Fp) = seven from rfl, seven_toGF]

/-- **The `2^k` evaluation points are distinct in `K`**, given the root reads as `rootGF k`. -/
theorem ptsK_inj_of {K : Type} [Field K] [Algebra GF K] {k : ℕ} (hk : k ≤ 32)
    (hr : (twoAdicRoot k).toGF = rootGF k) : Function.Injective (ptsK (K := K) k) := by
  have key : ∀ j : Fin (2 ^ k), (evalPt k j).toGF = 7 * rootGF k ^ (j : ℕ) := by
    intro j
    have hj : (j : ℕ) < 2 ^ 64 := lt_of_lt_of_le j.isLt (Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [evalPt, Fp.toGF_mul, Fp.toGF_pow, hr, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hj,
      show cosetGen = seven from rfl, seven_toGF]
  have hf : (fun j : Fin (2 ^ k) => (evalPt k j).toGF) = cosetPts (N := 2 ^ k) (7 : GF) (rootGF k) := funext key
  have hinj : Function.Injective (fun j : Fin (2 ^ k) => (evalPt k j).toGF) := by
    rw [hf]
    exact cosetPts_injective seven_ne_zero_GF (rootGF_isPrimitiveRoot hk)
  intro i j hij
  have hi : (algebraMap GF K) ((evalPt k i).toGF) = ptsK (K := K) k i := rfl
  have hj : (algebraMap GF K) ((evalPt k j).toGF) = ptsK (K := K) k j := rfl
  rw [← hi, ← hj] at hij
  exact hinj ((algebraMap GF K).injective hij)

end Pts

/-! ## 2. The later rungs' codes -/

section Code

variable {K : Type} [Field K] [Fintype K] [Algebra GF K]

/-- **A later rung's RS code facts** at its unique-decoding radius `ljRad s`. -/
theorem ljCode_facts (s : Shp) (hn : 0 < s.width) (hfit : s.width + s.pads ≤ 2 ^ s.codeLog)
    (hpts : Function.Injective (ptsK (K := K) s.codeLog)) :
    Function.Injective (ljEncB (K := K) s hn)
      ∧ MinDist (LinearMap.range (ljEncB (K := K) s hn)) (2 ^ s.codeLog - (s.width + s.pads - 1))
      ∧ 2 * ljRad s < 2 ^ s.codeLog - (s.width + s.pads - 1)
      ∧ MCA (LinearMap.range (ljEncB (K := K) s hn)) (ljRad s) (2 ^ s.codeLog) :=
  firstCode_facts ⟨s.width, s.pads, s.pads, s.codeLog, s.rows, 0⟩ hn hfit (ptsK (K := K) s.codeLog) hpts

/-- **BASE's correlated agreement at J** (`A = 2^15` exceptions on lines, from the mutual bound). -/
theorem ljCodeB_ca (hpts : Function.Injective (ptsK (K := K) sBJ.codeLog)) :
    CAOn Unit (LinearMap.range (ljEncB (K := K) sBJ hnBJ)) (ljRad sBJ) (2 ^ sBJ.codeLog) :=
  Code.MCAOn.caOn ((ljCode_facts sBJ hnBJ (by decide) hpts).2.2.2 Unit)

/-- **The joint tower's later-rung code premises at J**, all proved. -/
theorem ljCodeJ :
    (Function.Injective (ljEncB (K := K) s2J hn2J)
      ∧ MinDist (LinearMap.range (ljEncB (K := K) s2J hn2J)) (2 ^ s2J.codeLog - (s2J.width + s2J.pads - 1))
      ∧ 2 * ljRad s2J < 2 ^ s2J.codeLog - (s2J.width + s2J.pads - 1)
      ∧ MCA (LinearMap.range (ljEncB (K := K) s2J hn2J)) (ljRad s2J) (2 ^ s2J.codeLog))
    ∧ (Function.Injective (ljEncB (K := K) s3J hn3J)
      ∧ MinDist (LinearMap.range (ljEncB (K := K) s3J hn3J)) (2 ^ s3J.codeLog - (s3J.width + s3J.pads - 1))
      ∧ 2 * ljRad s3J < 2 ^ s3J.codeLog - (s3J.width + s3J.pads - 1)
      ∧ MCA (LinearMap.range (ljEncB (K := K) s3J hn3J)) (ljRad s3J) (2 ^ s3J.codeLog))
    ∧ (1 ≤ 2 ^ sBJ.codeLog
      ∧ CAOn Unit (LinearMap.range (ljEncB (K := K) sBJ hnBJ)) (ljRad sBJ) (2 ^ sBJ.codeLog)
      ∧ Function.Injective (ljEncB (K := K) sBJ hnBJ)
      ∧ MinDist (LinearMap.range (ljEncB (K := K) sBJ hnBJ)) (2 ^ sBJ.codeLog - (sBJ.width + sBJ.pads - 1))
      ∧ 2 * ljRad sBJ < 2 ^ sBJ.codeLog - (sBJ.width + sBJ.pads - 1)) := by
  have p2 : Function.Injective (ptsK (K := K) s2J.codeLog) := ptsK_inj_of (k := 18) (by norm_num) twoAdicRoot18_toGF
  have p3 : Function.Injective (ptsK (K := K) s3J.codeLog) := ptsK_inj_of (k := 14) (by norm_num) twoAdicRoot14_toGF
  have pB : Function.Injective (ptsK (K := K) sBJ.codeLog) := ptsK_inj_of (k := 15) (by norm_num) twoAdicRoot15_toGF
  have fB := ljCode_facts sBJ hnBJ (by decide) pB
  exact ⟨ljCode_facts s2J hn2J (by decide) p2, ljCode_facts s3J hn3J (by decide) p3,
    Nat.one_le_two_pow, ljCodeB_ca pB, fB.1, fB.2.1, fB.2.2.1⟩

/-- **The later-rung cap premise at J** (`hcap` at `εmax := capLJ·uJ`). -/
theorem hcapJ (hcardK : Fintype.card K = gP ^ 2) :
    ljCapL K s2J s3J sBJ (2 ^ s2J.codeLog) (2 ^ s3J.codeLog) (ljRad s2J) (ljRad s3J) (2 ^ sBJ.codeLog) (ljRad sBJ)
      ≤ ((capLJ : ℕ) : ENNReal) * uJ :=
  ljCapL_J_le K hcardK

end Code

/-! ## Non-vacuity -/

/-- **Failure fixture**: one more than W3's radius breaks unique decoding (`2e < d`). -/
theorem ljRad_fail : ¬ (2 * (ljRad s3J + 1) < 2 ^ s3J.codeLog - (s3J.width + s3J.pads - 1)) := by decide

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := ljRad s2J = 122820 ∧ ljRad s3J = 7620 ∧ ljRad sBJ = 15300
  honestAccepts _ := (0 < ljRad s2J ∧ 0 < ljRad s3J ∧ 0 < ljRad sBJ)
    ∧ 2 * ljRad s3J < 2 ^ s3J.codeLog - (s3J.width + s3J.pads - 1)
    ∧ ¬ (2 * (ljRad s3J + 1) < 2 ^ s3J.codeLog - (s3J.width + s3J.pads - 1))

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), ⟨ConstJT.ljRad_s2J, ConstJT.ljRad_s3J, ConstJT.ljRad_sBJ⟩, ⟨by decide, by decide, by decide⟩, by decide,
    ljRad_fail⟩

end ZK60.Lib.SegmentRun.JRunSoundClosure.LaterCodeJ
