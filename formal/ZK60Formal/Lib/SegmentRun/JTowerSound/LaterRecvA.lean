/-
D102 step 7, lane J7 later rungs (bridge B7; D63, profile J `w16b6j-dev-v1`), piece L40: **the first rung's W2
message at the `absAny` table** (the twin of `HrecvJ` at `LaterW2Any.Vw2A`, one W2 table for the first and the later
side).

The first rung's W2 reader is `FirstJ.jfJL`'s `gYlog (absLbl "b6b-bind-w2-before-old-positions") digOf? xW2`: it cuts
the prover's log at the W2 root's first absorb under the W2-root label and hands the cut to the table argument `xW2`.
`HrecvJ` instantiated `xW2` at `Vx.xW2J` (the table `Vx.Vw2J`, cut under that label). Here `xW2` is
`xW2D .. (Vw2A ..)`: the table re-cuts its input at the root's first absorb under ANY keyed label. Because an absorb
under one label is an absorb (**`absAny_of_absLbl`**), the label-free cut of the labelled cut is the label-free cut
(**`cutAt_any_lbl`**), so the message `jfJL` reads IS the `Vw2A` table on the run's log (**`gYP_w2A`**). The reader
itself stays `jfJL`'s: its stability (`gYlog_stable` at `absLbl`, FirstCtStab / FirstNest / Adapt3 / FirstAdapt) is
uniform in `xW2` and needs no twin.

* **`take_findIdx_mono`**: for `q → p`, cutting before `p`'s first hit inside the cut before `q`'s first hit is the cut
  before `p`'s first hit;
* **`absAny_of_absLbl`**, **`cutAt_any_lbl`**: the cut identity above at the logs' readers;
* **`gYP_w2A`**: on `(A.runLog G).2 ++ R`, at the root bytes `r.toList`, `jfJL`'s W2 message at the table argument
  `xW2D .. (Vw2A ..)` is the decoded `Vw2A` table of the run log at `r`;
* **`hrecv_goodA`**: `BatchGood` of the tower's batch on `Vw2A (A.runLog G).2 r` (what `LaterW2Any.W2GoodA` asserts)
  gives `batChain_JX`'s link `hrecv` at that reader (twin of `HrecvJ.hrecv_good`).

Premises (none carries the conclusion): as `HrecvJ.hrecv_good` (`hwt`, `htg`, `hwd`, `hl`, `hbg`), at `Vw2A`.
No new probability bound.

Witness (`nonVacuity`): `lra_cut`, the cut identity on a three-entry list where the label-free predicate hits first
(position 1) and the labelled one later (position 2): both sides are the first entry; failure fixture `lra_fail`: the
labelled cut (two entries) is NOT the label-free cut (one entry), so re-cutting is what moves the table.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JTowerSound.HrecvJ
import ZK60Formal.Lib.SegmentRun.JTowerSound.LaterW2Any

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JTowerSound.LaterRecvA

open ZK60.Sound
open ZK60.Exec
open ZK60.Exec.Block
open ZK60.B6b.TowerExec (Shp Role WTerm Batch absLbl)
open ZK60.Lib.SegmentRun.JTower
open ZK60.Lib.SegmentRun.JTowerSound.FirstJ
open ZK60.Lib.SegmentRun.JTowerSound.HrecvJ (xW2D)
open ZK60.Lib.SegmentRun.JTowerSound.LaterFamJ (absAny)
open ZK60.Lib.SegmentRun.JTowerSound.LaterW2Any (Vw2A)
open ZK60.Lib.SegmentRun.JTowerSound.LaterWeights (dotK)
open ZK60.Circuit (GF gP)

/-! ## 1. The label-free cut of the labelled cut -/

section Cut

/-- **Nested first-hit cuts** (`q → p`): inside the cut before `q`'s first hit, the cut before `p`'s first hit is the
cut before `p`'s first hit. -/
theorem take_findIdx_mono {α : Type} (p q : α → Bool) (hqp : ∀ x, q x = true → p x = true) :
    ∀ l : List α, (l.take (l.findIdx q)).take ((l.take (l.findIdx q)).findIdx p) = l.take (l.findIdx p)
  | [] => rfl
  | a :: t => by
    by_cases hq : q a = true
    · have hp := hqp a hq
      simp [List.findIdx_cons, hq, hp]
    · by_cases hp : p a = true
      · simp [List.findIdx_cons, hq, hp]
      · have ih := take_findIdx_mono p q hqp t
        simp only [Bool.not_eq_true] at hq hp
        simp only [List.findIdx_cons, hq, hp, Bool.false_eq_true, ↓reduceIte, List.take_succ_cons]
        rw [ih]

/-- **An absorb under one label is an absorb** (the digest read back is the same). -/
theorem absAny_of_absLbl (lbl : List UInt8) {L : ℕ} (y : QB L) (r : Dig) (h : absLbl lbl y = some r) :
    absAny y = some r := by
  unfold absLbl at h
  unfold absAny
  split at h
  · rename_i l x _ hd
    rw [hd]
    by_cases hl : l = lbl
    · simp only [hl, ↓reduceIte] at h
      exact h
    · simp [hl] at h
  all_goals cases h

/-- **The label-free cut of the labelled cut is the label-free cut.** -/
theorem cutAt_any_lbl (lbl : List UInt8) {L : ℕ} (r : Dig) (P : List (QB L × Dig)) :
    cutAt absAny r (cutAt (absLbl lbl) r P) = cutAt absAny r P := by
  unfold cutAt
  refine take_findIdx_mono (isAbsAt absAny r) (isAbsAt (absLbl lbl) r) ?_ P
  intro x hx
  unfold isAbsAt at hx ⊢
  rw [decide_eq_true_eq] at hx ⊢
  exact absAny_of_absLbl lbl x.1 r hx

end Cut

/-! ## 2. The first rung's W2 message at `Vw2A`, and `hrecv` -/

section Recv

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
variable {L : ℕ} {μ : Type}

variable (s : Shp) (hn : 0 < s.width) (hnQ : s.checks ≤ idxCnt s.checks s.checks * 4)
  (mw e kr B wT : ℕ) (W : UInt64 → ℕ) (a₁ a₂ : ℕ) (kk : Option Dig) (xOf : List (TItem × Dig) → SxJ)
variable (tags : Role → MTag) (h64 : 64 ≤ L) (absOf : QB L → Option Dig) (nA dA dH : ℕ)
  (posT : Fin (2 ^ s.codeLog) → ℕ) (rows : ℕ)
  (coef : Cm → Block.ZClaim → (Fin kr → Bool) → Fin (s.width + s.pads) → K) (Pb : BlockParams)
  (ro : Role) (dep kv rw2 : ℕ) (enc : (μ → K) →ₗ[K] (Fin (2 ^ dep) → K)) (eW : ℕ) (rowOf : ℕ → (Fin kv → Bool))
  (colOf : ℕ → μ) (wd : ℕ)

/-- J's first rung with the W2 message reader `xW2D .. (Vw2A ..)` (the `absAny` table). -/
local notation "jRWA" A => jfJL U hbij s hn hnQ mw e kr B wT W a₁ a₂ kk xOf tags h64 A absOf nA dA dH posT rows coef
  Pb (xW2D enc eW rowOf colOf wd (Vw2A tags L h64 U ro dep kv rw2))

/-- **The W2 message the first rung reads on the run's log is the decoded `Vw2A` table** (at the root bytes
`r.toList`): `jfJL`'s labelled cut, re-cut label-free by the table, is the label-free cut of the run log. -/
theorem gYP_w2A {γ : Type} (A : OC (QB L) Dig γ) (G : QB L → Dig) (R : List (QB L × Dig)) (r : Dig) :
    (jRWA A).gYP ((A.runLog G).2 ++ R) r.toList
      = fun n => decodeRows enc eW (Vw2A tags L h64 U ro dep kv rw2 (A.runLog G).2 r)
          (rowOf (n / wd)) (colOf (n % wd)) := by
  show ZK60.B6b.gYlog (absLbl (ascii "b6b-bind-w2-before-old-positions")) digOf?
    (xW2D enc eW rowOf colOf wd (Vw2A tags L h64 U ro dep kv rw2)) (proverLog A ((A.runLog G).2 ++ R)) r.toList = _
  rw [proverLog_runLog]
  unfold ZK60.B6b.gYlog
  rw [digOf?_toList]
  show (fun n => decodeRows enc eW
      (Vw2A tags L h64 U ro dep kv rw2 (cutAt (absLbl (ascii "b6b-bind-w2-before-old-positions")) r (A.runLog G).2) r)
      (rowOf (n / wd)) (colOf (n % wd))) = _
  have hc : Vw2A tags L h64 U ro dep kv rw2
      (cutAt (absLbl (ascii "b6b-bind-w2-before-old-positions")) r (A.runLog G).2) r
      = Vw2A tags L h64 U ro dep kv rw2 (A.runLog G).2 r := by
    show ZK60.Lib.SegmentRun.JTowerSound.LaterXCol.xLat tags L h64 U ro dep kv rw2
        (cutAt absAny r (cutAt (absLbl (ascii "b6b-bind-w2-before-old-positions")) r (A.runLog G).2)) r
      = ZK60.Lib.SegmentRun.JTowerSound.LaterXCol.xLat tags L h64 U ro dep kv rw2 (cutAt absAny r (A.runLog G).2) r
    rw [cutAt_any_lbl]
  rw [hc]

/-- **`hrecv` from the W2 batch's `BatchGood` at `Vw2A`** (twin of `HrecvJ.hrecv_good`): for a batch `b2` with weights
`firstW ..`, target `tg`, width `wd` and weights of the shape's length, `BatchGood` of `b2` on `Vw2A` of the run log at
`r` gives the receiver's claim on the W2 message the first rung reads at `r`. -/
theorem hrecv_goodA {γ : Type} (A : OC (QB L) Dig γ) (G : QB L → Dig) (R : List (QB L × Dig)) (r : Dig)
    (wg : List Fp2) (ts : List WTerm) (sc eps : Fp2) (point : List Fp2) (tg : Fp2) (b2 : Batch)
    (hwt : b2.weights = firstW s wg ts sc eps point) (htg : b2.target = tg) (hwd : b2.width = wd)
    (hl : b2.weights.length = b2.rows * b2.width)
    (hbg : BatchGood U enc eW rowOf colOf b2 (Vw2A tags L h64 U ro dep kv rw2 (A.runLog G).2 r)) :
    dotK U (firstW s wg ts sc eps point) ((jRWA A).gYP ((A.runLog G).2 ++ R) r.toList) = tg.toK U := by
  rw [gYP_w2A U hbij s hn hnQ mw e kr B wT W a₁ a₂ kk xOf tags h64 absOf nA dA dH posT rows coef Pb ro dep kv rw2 enc
    eW rowOf colOf wd A G R r, ← hwt, ← htg, ← hwd]
  refine Eq.trans ?_ hbg.2
  rw [ZK60.Lib.SegmentRun.JTowerSound.LaterNext.batchClaim_dotK U b2 _ hl]

end Recv

/-! ## Fixtures -/

/-- **Witness**: the label-free predicate (`· ≥ 1`) hits at position 1, the labelled one (`· ≥ 2`, which implies it)
at position 2; the nested cut equals the label-free cut, `[0]`. -/
theorem lra_cut :
    (([0, 1, 2] : List ℕ).take (([0, 1, 2] : List ℕ).findIdx (fun x => decide (2 ≤ x)))).take
      ((([0, 1, 2] : List ℕ).take (([0, 1, 2] : List ℕ).findIdx (fun x => decide (2 ≤ x)))).findIdx
        (fun x => decide (1 ≤ x)))
      = ([0, 1, 2] : List ℕ).take (([0, 1, 2] : List ℕ).findIdx (fun x => decide (1 ≤ x))) :=
  take_findIdx_mono (fun x => decide (1 ≤ x)) (fun x => decide (2 ≤ x))
    (fun x h => by simp only [decide_eq_true_eq] at h ⊢; omega) _

/-- **Failure fixture**: the labelled cut alone (`[0, 1]`) is not the label-free cut (`[0]`): without the re-cut the
two tables would read different prefixes. -/
theorem lra_fail :
    ([0, 1, 2] : List ℕ).take (([0, 1, 2] : List ℕ).findIdx (fun x => decide (2 ≤ x)))
      ≠ ([0, 1, 2] : List ℕ).take (([0, 1, 2] : List ℕ).findIdx (fun x => decide (1 ≤ x))) := by
  decide

/-- The component's non-vacuity (gate convention): `lra_cut` (the nested cut is the label-free cut on a list where the
two predicates hit at different positions) and `lra_fail` (the labelled cut alone differs). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := (([0, 1, 2] : List ℕ).take (([0, 1, 2] : List ℕ).findIdx (fun x => decide (2 ≤ x)))).take
      ((([0, 1, 2] : List ℕ).take (([0, 1, 2] : List ℕ).findIdx (fun x => decide (2 ≤ x)))).findIdx
        (fun x => decide (1 ≤ x)))
      = ([0, 1, 2] : List ℕ).take (([0, 1, 2] : List ℕ).findIdx (fun x => decide (1 ≤ x)))
  honestAccepts _ := ([0, 1, 2] : List ℕ).take (([0, 1, 2] : List ℕ).findIdx (fun x => decide (2 ≤ x)))
      ≠ ([0, 1, 2] : List ℕ).take (([0, 1, 2] : List ℕ).findIdx (fun x => decide (1 ≤ x)))

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), lra_cut, lra_fail⟩

end ZK60.Lib.SegmentRun.JTowerSound.LaterRecvA
