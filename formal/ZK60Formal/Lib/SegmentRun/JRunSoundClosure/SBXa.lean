/-
Profile J v2 (D109), lane J7b, ruling (a) on FINDING J7b-cen4 (the coordinator's ruling): the later chain at a
first-rung statement reader `xF` in place of `JFirst.childX` (the joint and block first rungs' bind draws are on
another transcript, so `childX` is `none` on their towers; `SBCx`). Twin of `LaterW2X.w2X` / `w2x_doomed`: **`w2XG xF J a₃F labB a hdr`**, W2's statement with the first rung's statement `xF (hdr.take J.a₂)` (the reading is still `fL J`'s; `readAll` does not read the statement); `w2x_doomedG`.

Every declaration is its original with `xF` for `J.childX` (same proof). No premise carries a conclusion. No
probability bound; the constant does not change.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the source module's.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JTowerSound.LaterW2X
import ZK60Formal.Lib.NonVacuity
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SBXa

open ZK60
open ZK60.Lib
open ZK60.Lib.SegmentRun
open ZK60.Lib.SegmentRun.JTowerSound
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JTowerSound.LaterW2X

open ZK60.Sound
open ZK60.Exec
open ZK60.Exec.Block (absAt)
open ZK60.B6b
open ZK60.B6b.TowerExec (Batch Shp WTerm generatorWeights ptsK)
open ZK60.Lib.SegmentRun.JTower
open ZK60.Lib.SegmentRun.JTowerSound.LaterWeights (rowBits)
open ZK60.Lib.SegmentRun.JTowerSound.LaterHw
open ZK60.Lib.SegmentRun.JTowerSound.LaterJ
open ZK60.Lib.SegmentRun.JTowerSound.LaterSixJ
open ZK60.Circuit (GF)
open Finset

/-! ## 1. The first rung as a reading record -/

section FL

variable {F μ ν Qc M₁ M₂ Sx Q : Type} [Field F] [Fintype F] [DecidableEq F] [Fintype μ] [Fintype Qc]

variable (xF : List (ZK60.Exec.TItem × ZK60.Exec.Dig) → Option (Sx × (Qc → F))) (J : JFirst F μ ν Qc M₁ M₂ Sx Q) (a₃F : ℕ) (labB : List UInt8)

end FL

/-! ## 2. The reader -/

section Reader

variable {F μ ν Qc M₁ M₂ Sx Q : Type} [Field F] [Fintype F] [DecidableEq F] [Fintype μ] [Fintype Qc]

/-- **W2's statement reader at `xF`**: the first rung's reading with the statement `xF`, the root at `a − 2`, the target at `a − 1`. -/
noncomputable def w2XG (xF : List (ZK60.Exec.TItem × ZK60.Exec.Dig) → Option (Sx × (Qc → F))) (J : JFirst F μ ν Qc M₁ M₂ Sx Q) (a₃F : ℕ) (labB : List UInt8) (a : ℕ)
    (hdr : List (TItem × Dig)) : SxW F Sx Qc :=
  (((fL J a₃F labB).readAll hdr).map (fun r => (xF (hdr.take J.a₂), r)), absAt hdr (a - 2), absAt hdr (a - 1))

end Reader

section Batch

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
variable {μ ν Qc M₁ M₂ Sx Q : Type} [Fintype μ] [Fintype Qc]
variable (xF : List (ZK60.Exec.TItem × ZK60.Exec.Dig) → Option (Sx × (Qc → K))) (J : JFirst K μ ν Qc M₁ M₂ Sx Q) (a₃F : ℕ) (labB : List UInt8) (nttLog : ℕ) (s nxt : Shp) (mw : ℕ)
  (tsOf : Sx × (Qc → K) → List WTerm)

variable {h k : ℕ}

end Batch

/-! ## 3. `BatchGood` under normalising, and W2's doomed start at the reader -/

section Good

variable {K : Type} [Field K] [Algebra GF K] {R μ ι : Type} [Fintype R] [Fintype μ] [DecidableEq R] [DecidableEq μ]
  [Fintype ι]

variable [Fintype K] [DecidableEq K]

end Good

section Doom

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
variable {μ ν Qc M₁ M₂ Sx Q : Type} [Fintype μ] [Fintype Qc]
variable (xF : List (ZK60.Exec.TItem × ZK60.Exec.Dig) → Option (Sx × (Qc → K))) (J : JFirst K μ ν Qc M₁ M₂ Sx Q) (a₃F : ℕ) (labB : List UInt8) (nttLog : ℕ) (s : Shp) (mw : ℕ)
  (tsOf : Sx × (Qc → K) → List WTerm)
variable (s2 : Shp) (hn2 : 0 < s2.width) (hq2 : s2.checks ≤ idxCnt s2.checks s2.checks * 4) (e2 B2 : ℕ)
  (W : UInt64 → ℕ) (a2 b2 : ℕ) (kk : Option Dig)
  (Vr : Option (List UInt8) → (Fin s2.rowVars → Bool) → Fin (2 ^ s2.codeLog) → K)
  (ur : Option (List UInt8) → Fin (2 ^ s2.codeLog) → K)

/-- **W2's head starts DOOMED at the reader** when the statement names a batch that is not `BatchGood` of the table
its root names: `LaterStart.w2h_doomed` at `ljW2` with the reader `w2X`, claim weights `ljWt2` at `w2BIn` and data
`w2Dat`. -/
theorem w2x_doomedG (gY : List UInt8 → ℕ → K) (hdr : List (TItem × Dig))
    (hng : ¬ BatchGood U (encLin (ptsK s2.codeLog) (coefForm hn2)) e2 (rowBits s2.rowVars)
      (ljCol s2.width s2.pads hn2) (w2BIn U hbij J a₃F labB nttLog s s2 mw tsOf (w2XG (xF := xF) J a₃F labB a2 (hdr.take a2)))
      (Vr (w2XG (xF := xF) J a₃F labB a2 (hdr.take a2)).2.1)) :
    ¬ ((ljW2 U hbij s2 hn2 hq2 e2 B2 W a2 b2 kk (w2XG (xF := xF) J a₃F labB a2)).head gY
      (ljWt2 U s2 hn2 (w2BIn U hbij J a₃F labB nttLog s s2 mw tsOf)) (w2Dat U Vr ur)).St (hdr.take a2) [] :=
  w2h_doomed U (ljW2 U hbij s2 hn2 hq2 e2 B2 W a2 b2 kk (w2XG (xF := xF) J a₃F labB a2)) gY
    (w2BIn U hbij J a₃F labB nttLog s s2 mw tsOf) (rowBits s2.rowVars) (ljCol s2.width s2.pads hn2)
    (w2Dat U Vr ur) (fun _ => rfl) hdr hng

end Doom

/-! ## 4. The W-message decoder check -/

section Check

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
variable {μ ν M Sx : Type} [Fintype μ] (L : LRungP K μ ν M Sx) (gY gY' : M → ν → K)

end Check

/-! ## Fixtures -/

/-! ## Non-vacuity -/

/-- The source module's non-vacuity (`ZK60.Lib.SegmentRun.JTowerSound.LaterW2X`). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := ZK60.Lib.SegmentRun.JTowerSound.LaterW2X.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := ZK60.Lib.SegmentRun.JTowerSound.LaterW2X.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.SBXa
