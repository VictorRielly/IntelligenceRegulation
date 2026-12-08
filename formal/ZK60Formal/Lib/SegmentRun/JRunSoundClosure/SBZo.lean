/-
Profile J v2 (D109), lane J7b, ruling (a) on FINDING J7b-hd1, the census window's step list, part 3: **the census
window's offsets and head counts** at the census step list `SBZc.Zc`.

* `foldOpsT_len`, **`fjOps_len`** (the joint first rung's operation count), **`bOps_len`** (BASE's);
* the constants, in closed form in the public geometry: `fjN` (the first rung's operations), `lN s` (one later
  rung's, `SBOf.lStps_cnt` at its shape), **`a2C`** (`8 + fjN + 4`: the census chain's first `K2` read position),
  **`b2aC`**, **`a3C`**, **`b3aC`**, **`aBC`**, **`aPC`** (`SBOf.offsets_of_pin`'s closed forms from `a2C`),
  **`sHdC`** (the steps before the second rung's fourth absorb), **`nHC`** (all census operations);
* **`cenOps_len`**: at the shape's lengths the census step list has `nHC` operations; `ord_C` (`a2C ≤ b2aC ≤ a3C ≤
  b3aC ≤ aBC ≤ aPC`, `9 ≤ a2C`).

No premise carries a conclusion. No probability bound; the constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): BASE's operation count at `m2 = 3` is `10` at every shape, root, batch
and BASE part (`bOps_len`); failure control: it is not `9`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBZc
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SBZo

open ZK60 ZK60.Sound ZK60.Exec ZK60.J ZK60.J.Run
open ZK60.B6b ZK60.B6b.TowerExec
open ZK60.Lib.SegmentRun.JTower
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatRecJ (foldOpsT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBRec (fjStpsC fjStpsC_ops bStps_ops)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBZc (Zc)
open ZK60.Lib.SegmentRun.JTowerSound.FirstJointJ (sJ)
open ZK60.Lib.SegmentRun.JTowerSound.FirstJointJCov (jointChildOps jointChildOps_length jointT3Ops_length)
open ZK60.Lib.SegmentRun.JTowerSound.LaterRd (lStps)
open ZK60.Lib.SegmentRun.JTowerSound.LaterBaseRd (bStps)

/-! ## 1. Operation counts -/

section Cnt

theorem foldOpsT_len : ∀ ms : List (Fp2 × Fp2), (foldOpsT ms).length = 2 * ms.length
  | [] => rfl
  | m :: ms => by
    have ih := foldOpsT_len ms
    unfold foldOpsT at ih ⊢
    rw [List.flatMap_cons, List.length_append, ih, List.length_cons]
    simp only [List.length_cons, List.length_nil]
    omega

theorem fjOps_len (ms : Fp2) (rs : List (Fp2 × Fp2)) (w2 : Dig) (tgt pt : Fp2) (gens : List (ℕ × Fp2 × Fp2)) :
    (Link.stpsOps (fjStpsC ms rs w2 tgt pt gens)).length
      = 7 + 2 * rs.length + idxCnt sJ.checks sJ.checks + 4 * gens.length := by
  rw [fjStpsC_ops]
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_replicate, foldOpsT_len,
    jointT3Ops_length]
  omega

theorem bOps_len (s : Shp) (root : Dig) (b : Batch) (p : BaseP) (m2 : ℕ) :
    (Link.stpsOps (bStps s root b p m2)).length = 7 + m2 := by
  rw [bStps_ops]
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_replicate]
  omega

end Cnt

/-! ## 2. The constants -/

section Const

/-- The joint first rung's operation count. -/
def fjN : ℕ := 7 + 2 * sJ.rowVars + idxCnt sJ.checks sJ.checks + 4 * sJ.checks

/-- One later rung's operation count at its source shape `s` (BAT draws `1 + 2·checks`). -/
def lN (s : Shp) : ℕ :=
  4 + (2 + 2 * s.rowVars + (1 + idxCnt s.checks s.checks)) + (1 + 2 * s.checks) + (1 + (1 + 2 * s.checks))

/-- **The census chain's `K2` read position**: the child's `8` absorbs, the first rung, then `4`. -/
def a2C : ℕ := 8 + fjN + 4

/-- **The census head count**: the steps before the second rung's fourth absorb. -/
def sHdC : ℕ := 19 + 2 * sJ.rowVars + 2 * sJ.checks

variable (Gm : LaterGeo)

def b2aC : ℕ := a2C + (2 + 2 * Gm.w2.rowVars + (1 + idxCnt Gm.w2.checks Gm.w2.checks) + (1 + 2 * Gm.w2.checks))

def a3C : ℕ := a2C + lN Gm.w2

def b3aC : ℕ := a3C Gm + (2 + 2 * Gm.w3.rowVars + (1 + idxCnt Gm.w3.checks Gm.w3.checks) + (1 + 2 * Gm.w3.checks))

def aBC : ℕ := a3C Gm + lN Gm.w3 - 1

def aPC : ℕ := aBC Gm + 3

/-- **All census operations.** -/
def nHC : ℕ := 8 + fjN + lN Gm.w2 + lN Gm.w3 + (7 + idxCnt Gm.w4.checks Gm.w4.checks)

theorem ord_C : 9 ≤ a2C ∧ a2C ≤ b2aC Gm ∧ b2aC Gm ≤ a3C Gm ∧ a3C Gm ≤ b3aC Gm ∧ b3aC Gm ≤ aBC Gm
    ∧ aBC Gm ≤ aPC Gm := by
  unfold aPC aBC b3aC a3C b2aC a2C lN
  omega

end Const

/-! ## 3. The census step list's operation count -/

section Len

variable (kJ key : Dig) (J : JointGeo) (root : Dig) (trial : Tr) (ms : Fp2) (rs : List (Fp2 × Fp2)) (w2 : Dig)
  (tgt pt : Fp2) (gens : List (ℕ × Fp2 × Fp2)) (b2 b3 b4 : Batch) (tl : LaterTail) (pt2 pt3 : Fp2)
  (gens2 gens3 : List (ℕ × Fp2 × Fp2))

/-- **At the shape's lengths the census step list has `nHC` operations.** -/
theorem cenOps_len (h1 : rs.length = sJ.rowVars) (h2 : gens.length = sJ.checks)
    (h3 : tl.second.fold.rounds.length = J.later.w2.rowVars) (g2 : gens2.length = J.later.w2.checks)
    (h4 : tl.third.fold.rounds.length = J.later.w3.rowVars) (g3 : gens3.length = J.later.w3.checks) :
    (Link.stpsOps (Zc kJ key J root trial ms rs w2 tgt pt gens b2 b3 b4 tl pt2 pt3 gens2 gens3)).length
      = nHC J.later := by
  unfold Zc
  rw [Link.stpsOps_append, Link.stpsOps_opsStps, Link.stpsOps_append, Link.stpsOps_append, Link.stpsOps_append]
  simp only [List.length_append, jointChildOps_length, fjOps_len, SBOf.lStps_cnt, bOps_len, h1, h2, h3, h4, g2, g3]
  unfold nHC fjN lN
  omega

end Len

/-! ## Non-vacuity -/

section NonVac

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises m := m = 3
  honestAccepts m := ∀ (s : Shp) (root : Dig) (b : Batch) (p : BaseP),
    (Link.stpsOps (bStps s root b p m)).length = 10 ∧ (Link.stpsOps (bStps s root b p m)).length ≠ 9

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(3 : ℕ), rfl, fun s root b p => by rw [bOps_len]; exact ⟨rfl, by decide⟩⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.SBZo
