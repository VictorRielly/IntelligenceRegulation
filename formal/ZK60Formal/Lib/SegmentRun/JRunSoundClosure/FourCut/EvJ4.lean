/-
D102 step 7, lane J7 closure, the installed per-block instance's ports, part 3: **`hdeg` and `hEval` of `JcBlk4N`** in
their exact field forms, for an instance whose slot polynomials are masked
(`hF4 : bi.F4 cu c4 jr rt = maskedF U (R cu rt) P (Poly4 cu c4 jr rt)`).

* **`jcHdeg4`**: `JcBlk4N.hdeg` from the table side's degree (`maskedF_indDeg_all`; every slot has degree at least one,
  `hd`, which `InstGeo.jcInst_hgeom` gives at installed J);
* **`jcHdeg4_polyS`**: the same with the table side `polyS U P (Dof4 cu c4 jr rt) prog pubs` of a program that passes
  its check (`polyS_indDeg`; at installed J the check is `progW16_shieldU1_okP`), so `hP` is discharged;
* **`jcHEval4`**: `JcBlk4N.hEval` (`SlotEvalN`, finding L31-1) from the table side meeting the interface with the zero
  `M` semantics (`maskedF_slotEvalN`; `msX` linear on the rows `R`, every slot's `(n + e)·d + 2` mask coefficients fit).

Added premises, named and strictly weaker than the fields: `hF4` (the instance's definition), `hd`, `hprog`, `hlin`,
`hN`; `hPoly4` (the table side's interface, adversary-free) stays open for the installed instance.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `jcMasked_zero_deg`, at the empty parameters (no slot) every slot index
has no variable, so `hdeg` holds of any table side (`maskedF_indDeg_all` past the slots), and the failure fixture
`jcMasked_mask_term`: the masked polynomial is NOT the table side alone; it adds the slot's `c` times the mask row
(at `Poly := 0`, its value is exactly that term).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FourCut.Base
import ZK60Formal.SlotPolyInstEval
import ZK60Formal.BlockDefinePoly
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.EvJ4

open ZK60.Sound
open ZK60.Exec
open ZK60.Exec.Block
open ZK60.J.Blk
open ZK60.J
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Base
open ZK60.Circuit (gP GF)

section Four

variable {K : Type} [Field K] [Algebra GF K] {L : ℕ}
variable {S : ZK60.Block.BlockShape} {Ct Cw Cg Cj Cd Cf : Type}
variable {SrcC FP : Type} {Lay : ZK60.Layout.W16Layout S Ct Cw Cg Cj Cd Cf}

/-- **`JcBlk4N.hdeg` for masked slot polynomials**, from the table side's degree. -/
theorem jcHdeg4 (U : K) (bi : BlkInst4 K L SrcC FP S Lay) (R : Cuts3 L → RootsO → ℕ → ℕ → K)
    (Poly4 : Cuts3 L → List (QB L × Dig) → Option (List UInt8) → RootsO → (j : ℕ) → Seen →
      (Fin ((slotShape bi.jp.P j).1 + (slotShape bi.jp.P j).2.1) → K) → K)
    (hF4 : ∀ cu c4 jr rt, bi.F4 cu c4 jr rt = maskedF U (R cu rt) bi.jp.P (Poly4 cu c4 jr rt))
    (hd : ∀ j, j < bi.jp.P.geom.slots.length → 1 ≤ (slotShape bi.jp.P j).2.2)
    (hP : ∀ cu c4 jr rt j sn, IndDegLE (slotShape bi.jp.P j).2.2 (Poly4 cu c4 jr rt j sn)) :
    ∀ cu c4 jr rt j sn, IndDegLE (slotShape bi.jp.P j).2.2 (bi.F4 cu c4 jr rt j sn) := by
  intro cu c4 jr rt j sn
  rw [hF4]
  exact maskedF_indDeg_all U (R cu rt) bi.jp.P (Poly4 cu c4 jr rt) hd (hP cu c4 jr rt) j sn

/-- **`JcBlk4N.hdeg` with the table side `polyS` of a checked program** (`polyS_indDeg` discharges `hP`). -/
theorem jcHdeg4_polyS (U : K) (bi : BlkInst4 K L SrcC FP S Lay) (R : Cuts3 L → RootsO → ℕ → ℕ → K)
    (Dof4 : Cuts3 L → List (QB L × Dig) → Option (List UInt8) → RootsO → CmData K bi.jp.P) (prog : List SlotS)
    (pubs : PubTabs)
    (hF4 : ∀ cu c4 jr rt, bi.F4 cu c4 jr rt = maskedF U (R cu rt) bi.jp.P (polyS U bi.jp.P (Dof4 cu c4 jr rt) prog pubs))
    (hd : ∀ j, j < bi.jp.P.geom.slots.length → 1 ≤ (slotShape bi.jp.P j).2.2)
    (hprog : progOKb (rowLog bi.jp.P) prog bi.jp.P.geom.slots = true) :
    ∀ cu c4 jr rt j sn, IndDegLE (slotShape bi.jp.P j).2.2 (bi.F4 cu c4 jr rt j sn) :=
  jcHdeg4 U bi R (fun cu c4 jr rt => polyS U bi.jp.P (Dof4 cu c4 jr rt) prog pubs) hF4 hd
    (fun cu c4 jr rt j sn => polyS_indDeg U bi.jp.P (Dof4 cu c4 jr rt) prog pubs hprog j sn)

/-- **`JcBlk4N.hEval` for masked slot polynomials** (`maskedF_slotEvalN`), from the table side meeting the interface
with the zero `M` semantics. -/
theorem jcHEval4 (U : K) (hU : U ^ 2 = algebraMap GF K 7) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (bi : BlkInst4 K L SrcC FP S Lay) (R : Cuts3 L → RootsO → ℕ → ℕ → K) (Wd : ℕ)
    (Poly4 : Cuts3 L → List (QB L × Dig) → Option (List UInt8) → RootsO → (j : ℕ) → Seen →
      (Fin ((slotShape bi.jp.P j).1 + (slotShape bi.jp.P j).2.1) → K) → K)
    (hF4 : ∀ cu c4 jr rt, bi.F4 cu c4 jr rt = maskedF U (R cu rt) bi.jp.P (Poly4 cu c4 jr rt))
    (hlin : ∀ cu rt, MLin U (bi.msX cu rt) (R cu rt) Wd)
    (hN : ∀ j, j < bi.jp.P.geom.slots.length → 0 < (slotShape bi.jp.P j).1 + (slotShape bi.jp.P j).2.1
      ∧ ((slotShape bi.jp.P j).1 + (slotShape bi.jp.P j).2.1) * (slotShape bi.jp.P j).2.2 + 2 ≤ Wd)
    (hPoly4 : ∀ cu c4 jr rt, SlotEvalN U bi.jp.P (bi.csX4 cu c4 jr rt) (fun _ => 0) (Poly4 cu c4 jr rt)) :
    ∀ cu c4 jr rt, SlotEvalN U bi.jp.P (bi.csX4 cu c4 jr rt) (bi.msX cu rt) (bi.F4 cu c4 jr rt) := by
  intro cu c4 jr rt
  rw [hF4]
  exact maskedF_slotEvalN U hU hbij bi.jp.P _ _ (R cu rt) Wd (hlin cu rt) hN (Poly4 cu c4 jr rt) (hPoly4 cu c4 jr rt)

end Four

/-! ## Non-vacuity -/

section NonVac

/-- At parameters with no slot, every slot index has no variable: `hdeg` holds of the masked polynomial of ANY table
side (the `maskedF_indDeg_all` branch past the shape's slots). -/
theorem jcMasked_zero_deg {K : Type} [Field K] [Algebra GF K] (U : K) (R : ℕ → ℕ → K) (P : BlockParams)
    (h0 : P.geom.slots = [])
    (Poly : (k : ℕ) → Seen → (Fin ((slotShape P k).1 + (slotShape P k).2.1) → K) → K) (k : ℕ) (sn : Seen) :
    IndDegLE (slotShape P k).2.2 (maskedF U R P Poly k sn) := by
  intro i
  have hi : (i : ℕ) < (slotShape P k).1 + (slotShape P k).2.1 := i.isLt
  have e : slotShape P k = (0, 0, 0) := by
    unfold slotShape
    rw [h0]
    rfl
  have e2 : (slotShape P k).1 + (slotShape P k).2.1 = 0 := by simp [e]
  exfalso
  omega

/-- **Failure fixture**: the masked polynomial is not the table side alone; at `Poly := 0` its value is the slot's
`c` times the mask row. -/
theorem jcMasked_mask_term {K : Type} [Field K] [Algebra GF K] (U : K) (R : ℕ → ℕ → K) (P : BlockParams) (k : ℕ)
    (sn : Seen) (x : Fin ((slotShape P k).1 + (slotShape P k).2.1) → K) :
    maskedF U R P (fun _ _ _ => 0) k sn x
      = ((sn.2.getD k ([], Fp2.zero, [])).2.1).toK U
        * Link.maskPoly R k ((slotShape P k).1 + (slotShape P k).2.1) (slotShape P k).2.2 x := by
  show 0 + _ = _
  rw [zero_add]

/-- The component's non-vacuity (gate convention). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := True
  honestAccepts _ := (∀ (K : Type) [Field K] [Algebra GF K] (U : K) (R : ℕ → ℕ → K) (P : BlockParams),
      P.geom.slots = [] → ∀ (Poly : (k : ℕ) → Seen → (Fin ((slotShape P k).1 + (slotShape P k).2.1) → K) → K)
        (k : ℕ) (sn : Seen), IndDegLE (slotShape P k).2.2 (maskedF U R P Poly k sn))
    ∧ (∀ (K : Type) [Field K] [Algebra GF K] (U : K) (R : ℕ → ℕ → K) (P : BlockParams) (k : ℕ) (sn : Seen)
      (x : Fin ((slotShape P k).1 + (slotShape P k).2.1) → K),
      maskedF U R P (fun _ _ _ => 0) k sn x
        = ((sn.2.getD k ([], Fp2.zero, [])).2.1).toK U
          * Link.maskPoly R k ((slotShape P k).1 + (slotShape P k).2.1) (slotShape P k).2.2 x)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), trivial, fun _ _ _ U R P h0 Poly k sn => jcMasked_zero_deg U R P h0 Poly k sn,
    fun _ _ _ U R P k sn x => jcMasked_mask_term U R P k sn x⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.EvJ4
