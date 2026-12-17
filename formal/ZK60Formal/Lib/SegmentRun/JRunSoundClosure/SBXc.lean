/-
Profile J v2 (D109), lane J7b, ruling (a) on FINDING J7b-cen4 (the coordinator's ruling): the later chain at a
first-rung statement reader `xF` in place of `JFirst.childX` (the joint and block first rungs' bind draws are on
another transcript, so `childX` is `none` on their towers; `SBCx`). Twin of `LaterTgtJ.w2T_pos` (`w2T_posG`).

Every declaration is its original with `xF` for `J.childX` (same proof). No premise carries a conclusion. No
probability bound; the constant does not change.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the source module's.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JTowerSound.LaterTgtJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBXa
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBXb
import ZK60Formal.Lib.NonVacuity
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SBXc

open ZK60
open ZK60.Lib
open ZK60.Lib.SegmentRun
open ZK60.Lib.SegmentRun.JTowerSound
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JTowerSound.LaterTgtJ
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBXa
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBXb

open ZK60.Sound
open ZK60.Exec
open ZK60.B6b
open ZK60.B6b.TowerExec
open ZK60.Lib.SegmentRun.JTower
open ZK60.Lib.SegmentRun.JTowerSound.LaterWeights (rowBits)
open ZK60.Lib.SegmentRun.JTowerSound.LaterJ
open ZK60.Lib.SegmentRun.JTowerSound.LaterSixJ
open ZK60.Lib.SegmentRun.JTowerSound.LaterExec (exRd drawField_eq)
open ZK60.Lib.SegmentRun.JTowerSound.LaterRd (lPre lStps rsL lt3Stps rsLB)
open ZK60.Lib.SegmentRun.JTowerSound.LaterW2X
open ZK60.Lib.SegmentRun.JTowerSound.LaterW2E
open ZK60.Lib.SegmentRun.JTowerSound.LaterTgt (nextT_exec)
open ZK60.Circuit (GF gP)

/-! ## 1. An accepting `replay`'s data at the named fold, positions and columns -/

section Rep

variable (H : HIn → Dig) (tags : Role → MTag) (nttLog : ℕ)

end Rep

/-! ## 2. `hT` of the inclusion -/

section Tgt

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K) (hU : U ^ 2 = algebraMap GF K 7)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
variable {μ ν Qc M₁ M₂ SxF Q : Type} [Fintype μ] [Fintype Qc]
variable (xF : List (ZK60.Exec.TItem × ZK60.Exec.Dig) → Option (SxF × (Qc → K))) (J : JFirst K μ ν Qc M₁ M₂ SxF Q) (a₃F : ℕ) (labF : List UInt8) (nttLog : ℕ) (s : Shp) (mw : ℕ)
  (tsOf : SxF × (Qc → K) → List WTerm)
variable (s2 s3 sB : Shp) (hn2 : 0 < s2.width) (hn3 : 0 < s3.width) (hnB : 0 < sB.width)
  (hq2 : s2.checks ≤ idxCnt s2.checks s2.checks * 4) (hq3 : s3.checks ≤ idxCnt s3.checks s3.checks * 4)
  (e2 e3 B2 B3 : ℕ) (W : UInt64 → ℕ) (a2 b2a a3 b3a : ℕ) (kk : Option Dig)
  (Vr : Option (List UInt8) → (Fin s2.rowVars → Bool) → Fin (2 ^ s2.codeLog) → K)
  (ur : Option (List UInt8) → Fin (2 ^ s2.codeLog) → K)
  (Vn : List UInt8 → (Fin s3.rowVars → Bool) → Fin (2 ^ s3.codeLog) → K)
  (eB : ℕ) (Dn : List UInt8 → Fin (2 ^ sB.codeLog) → K) (un : List UInt8 → Fin (2 ^ s3.codeLog) → K)
variable (H : HIn → Dig) (tags : Role → MTag)

/-- **W2's statement target on the chain is `b2.target`** (in `K`): the bytes at `a2 − 1 = |pre| + 3` are W2's
incoming target's (`absAt_lPre`), read back by `Fp2::from_bytes`. -/
theorem w2T_posG (T2 : Trans) (w2Root : Dig) (b2 : Batch) (rest : List Link.Stp) (off : Option Dig → UInt64)
    (pre ZZ τ : List (TItem × Dig))
    (hτ : τ = pre ++ ((opTrace H b2.tr (Link.stpsOps (lPre T2 w2Root b2 ++ rest))).map (keyE kk off) ++ ZZ))
    (ha2 : a2 = pre.length + 4) :
    (w2Dat U Vr ur (w2XG (xF := xF) J a₃F labF a2 (τ.take a2))).T = b2.target.toK U := by
  have hpos2 := absAt_lPre H b2.tr T2 w2Root b2 rest kk off pre ZZ
  rw [← hτ] at hpos2
  have htgb : Block.absAt (τ.take a2) (a2 - 1) = some (fpB [b2.target]) := by
    rw [show a2 - 1 = pre.length + 3 by omega, Link.absAt_take τ _ _ (by omega)]
    exact hpos2.2
  show (tgW (w2XG (xF := xF) J a₃F labF a2 (τ.take a2))).toK U = b2.target.toK U
  unfold tgW
  rw [show (w2XG (xF := xF) J a₃F labF a2 (τ.take a2)).2.2 = Block.absAt (τ.take a2) (a2 - 1) from rfl, htgb]
  show (Fp2.fromBytes (fpB [b2.target])).toK U = b2.target.toK U
  rw [show fpB [b2.target] = b2.target.toBytes by simp [fpB]]
  exact toK_fromBytes_toBytes U b2.target

end Tgt

end ZK60.Lib.SegmentRun.JRunSoundClosure.SBXc

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SBXc

open ZK60
open ZK60.Lib
open ZK60.Lib.SegmentRun
open ZK60.Lib.SegmentRun.JTowerSound
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JTowerSound.LaterTgtJ
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBXa
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBXb

open ZK60.Exec
open ZK60.B6b.TowerExec

/-! ## Non-vacuity -/

/-- The source module's non-vacuity (`ZK60.Lib.SegmentRun.JTowerSound.LaterTgtJ`). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := ZK60.Lib.SegmentRun.JTowerSound.LaterTgtJ.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := ZK60.Lib.SegmentRun.JTowerSound.LaterTgtJ.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.SBXc
