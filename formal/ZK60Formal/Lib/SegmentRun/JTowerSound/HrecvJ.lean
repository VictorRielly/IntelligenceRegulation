/-
D102 step 7, lane J7 tower soundness, the first rung's window core, part (2): **the receiver's link `hrecv` of
`BatChainX.batChain_JX` (and `BatFinJ.batFin_J`) from the W2 batch's `BatchGood`**.

`batChain_JX` named, for every prover log `Pl`, the link `hrecv`: the receiver's claim `dotK (firstW ..) Y` on the W2
message `Y = gYP Pl w2Root` the first rung reads off the log is the BAT's target `tg`. The first rung's statement is
the W2 rung's `Good` on the batch the tower hands on; here `hrecv` is proved from that batch's `BatchGood`
(`W2Good.BatchGood`, what `W2GoodB` asserts of every batch the tower computes; its failure `¬ W2Good` is the LATER
rungs' event `evLater`, a cover case of the later windows, and `evFirst` carries `W2Good` as a conjunct):

* **`xW2D`**: the W2 message read from a cut log and a root, cell `n` the decoded W2 table's entry at row `n / wd`,
  column `n % wd` (row-major, `replay_eq_some_iff`'s order) at the row and column readings `rowOf`, `colOf`; the
  export for `jfJL`'s `xW2` at the W2 table `Vx.xW2J`;
* **`gYP_w2`**: at `jfJL` with `xW2 := xW2D .. (xW2J ..)`, on the log `(A.runLog G).2 ++ R`, the W2 message the first
  rung reads at the root bytes `r.toList` is `xW2D` of `Vx.Vw2J` (the table `W2GoodB` reads) at `r`;
* **`hrecv_good`**: for a batch `b2` whose weights are `firstW ..`, target `tg`, width `wd` and weights of the shape's
  length, `BatchGood` of `b2` on `Vw2J .. (A.runLog G).2 r` gives `hrecv` at `r` (`LaterNext.batchClaim_dotK`).

Premises (none carries the conclusion): the batch's identification (`hwt`, `htg`, `hwd`: `RdAcc.firstBatchW_eq` on
the executable's accepting BAT), its length (`hl`: `LaterIncl.firstW_shp` on the canonical BAT pairs), and
`BatchGood` (the W2 rung's statement, `W2GoodB`'s conclusion at the tower's hand-off).

No new probability bound. Witness `nonVacuity`: the row-major reading at width `2` sends cell `3` to row `1`, column
`1`; failure fixture: the column-major reading sends cell `1` to row `1`, column `0`, not row `0`, column `1`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JTowerSound.ColAuthJ
import ZK60Formal.Lib.SegmentRun.JTowerSound.LaterNext

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JTowerSound.HrecvJ

open ZK60.Sound
open ZK60.Exec
open ZK60.Exec.Block
open ZK60.B6b.TowerExec (Shp Role WTerm Batch absLbl)
open ZK60.Lib.SegmentRun.JTower
open ZK60.Lib.SegmentRun.JTowerSound.FirstJ
open ZK60.Lib.SegmentRun.JTowerSound.LaterWeights (dotK)
open ZK60.Circuit (GF gP)

section Recv

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
variable {L : ℕ} {μ ι Rw : Type} [Fintype ι]

/-- **The W2 message from a cut log and a root**: cell `n` is the decoded table's entry at row `n / wd`, column
`n % wd`. -/
noncomputable def xW2D (enc : (μ → K) →ₗ[K] (ι → K)) (e : ℕ) (rowOf : ℕ → Rw) (colOf : ℕ → μ) (wd : ℕ)
    (tab : List (QB L × Dig) → Dig → Rw → ι → K) : List (QB L × Dig) → Dig → ℕ → K :=
  fun cut r n => decodeRows enc e (tab cut r) (rowOf (n / wd)) (colOf (n % wd))

variable (s : Shp) (hn : 0 < s.width) (hnQ : s.checks ≤ idxCnt s.checks s.checks * 4)
  (mw e kr B wT : ℕ) (W : UInt64 → ℕ) (a₁ a₂ : ℕ) (kk : Option Dig) (xOf : List (TItem × Dig) → SxJ)
variable (tags : Role → MTag) (h64 : 64 ≤ L) (absOf : QB L → Option Dig) (nA dA dH : ℕ)
  (posT : Fin (2 ^ s.codeLog) → ℕ) (rows : ℕ)
  (coef : Cm → Block.ZClaim → (Fin kr → Bool) → Fin (s.width + s.pads) → K) (Pb : BlockParams)
  (enc : (μ → K) →ₗ[K] (ι → K)) (eW : ℕ) (rowOf : ℕ → Rw) (colOf : ℕ → μ) (wd : ℕ)
  (rd : List Fp → Rw → K) (pos : ι → ℕ) (depth : ℕ)

/-- J's first rung with the W2 message reader `xW2D .. (xW2J ..)`. -/
local notation "jRW" A => jfJL U hbij s hn hnQ mw e kr B wT W a₁ a₂ kk xOf tags h64 A absOf nA dA dH posT rows coef Pb
  (xW2D enc eW rowOf colOf wd (xW2J tags L h64 rd pos depth))

/-- **The W2 message the first rung reads on the run's log is the decoded W2 table `W2GoodB` reads** (at the root
bytes `r.toList`). -/
theorem gYP_w2 {γ : Type} (A : OC (QB L) Dig γ) (G : QB L → Dig) (R : List (QB L × Dig)) (r : Dig) :
    (jRW A).gYP ((A.runLog G).2 ++ R) r.toList
      = fun n => decodeRows enc eW
          (Vw2J tags L h64 (ascii "b6b-bind-w2-before-old-positions") rd pos depth (A.runLog G).2 r)
          (rowOf (n / wd)) (colOf (n % wd)) := by
  show ZK60.B6b.gYlog (absLbl (ascii "b6b-bind-w2-before-old-positions")) digOf?
    (xW2D enc eW rowOf colOf wd (xW2J tags L h64 rd pos depth)) (proverLog A ((A.runLog G).2 ++ R)) r.toList = _
  rw [proverLog_runLog]
  unfold ZK60.B6b.gYlog
  rw [digOf?_toList]
  rfl

/-- **`hrecv` from the W2 batch's `BatchGood`** (module header): for a batch `b2` with weights `firstW ..`, target
`tg`, width `wd` and weights of the shape's length, `BatchGood` of `b2` on the W2 table at `r` gives the receiver's
claim on the W2 message the first rung reads at `r`. -/
theorem hrecv_good {γ : Type} (A : OC (QB L) Dig γ) (G : QB L → Dig) (R : List (QB L × Dig)) (r : Dig)
    (wg : List Fp2) (ts : List WTerm) (sc eps : Fp2) (point : List Fp2) (tg : Fp2) (b2 : Batch)
    (hwt : b2.weights = firstW s wg ts sc eps point) (htg : b2.target = tg) (hwd : b2.width = wd)
    (hl : b2.weights.length = b2.rows * b2.width)
    (hbg : BatchGood U enc eW rowOf colOf b2
      (Vw2J tags L h64 (ascii "b6b-bind-w2-before-old-positions") rd pos depth (A.runLog G).2 r)) :
    dotK U (firstW s wg ts sc eps point) ((jRW A).gYP ((A.runLog G).2 ++ R) r.toList) = tg.toK U := by
  rw [gYP_w2 U hbij s hn hnQ mw e kr B wT W a₁ a₂ kk xOf tags h64 absOf nA dA dH posT rows coef Pb enc eW rowOf colOf
    wd rd pos depth A G R r, ← hwt, ← htg, ← hwd]
  refine Eq.trans ?_ hbg.2
  rw [ZK60.Lib.SegmentRun.JTowerSound.LaterNext.batchClaim_dotK U b2 _ hl]

end Recv

/-! ## Fixtures -/

/-- The component's non-vacuity (gate convention, module header): the row-major reading at width `2` sends cell `3`
to row `1`, column `1`; failure fixture: the column-major reading of cell `1` (row `1 % 2`, column `1 / 2`) is not
the row-major one (row `0`, column `1`). -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := 0 < (2 : ℕ)
  honestAccepts _ := ((3 : ℕ) / 2, (3 : ℕ) % 2) = (1, 1) ∧ ((1 : ℕ) % 2, (1 : ℕ) / 2) ≠ ((1 : ℕ) / 2, (1 : ℕ) % 2)

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨(), by dsimp only [nonVacuitySpec]; decide, by dsimp only [nonVacuitySpec]; decide⟩

end ZK60.Lib.SegmentRun.JTowerSound.HrecvJ
