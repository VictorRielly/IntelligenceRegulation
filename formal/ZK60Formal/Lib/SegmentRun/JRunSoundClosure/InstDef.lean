/-
D102 step 7, lane J7 CLOSURE (profile J, `w16b6j-dev-v1`), the concrete per-block instance, part 2: **`JcBlk.hpolyC`
at J's installed block parameters**: every accepted slot definition's polynomial returns a canonical word.

* **`jcInst_hpolyC`**: at every block `k`, J's installed `define` (`covParamsW16`'s `defineS (progW16 …) …`, via
  `jPk_cov`) meets `JcBlk.hpolyC` (the existing `defineS_polyC`, `BlockDefinePoly.lean`).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `irEvalW` on the IR with no terms returns `Fp2.zero`, canonical; the
failure fixture `ncFp2_not_canon` (the word with first coordinate `p` is NOT canonical) shows the property is not
trivial.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.InstGeo
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.InstDef

open ZK60.Sound
open ZK60.Exec
open ZK60.Exec.Block
open ZK60.J.Blk
open ZK60.J
open ZK60.J.Run
open ZK60.Lib.SegmentRun.JRunSoundClosure.InstGeo
open ZK60.B6b.TowerExec (BlockCfg FirstBlock Role)

/-! ## 1. At J's installed parameters -/

section Inst

variable {SrcC FP : Type}
variable (tag : MTag) (ioIn ioOut : ℕ) (checkOpening : (HIn → Dig) → Cm → List Block.ZClaim → Tr → Except String Unit)
  (Rp : ZK60.RunShape.ClassifyRunPublicP ZK60.RunShape.Shield.shieldS0)
  (srcEval : ℕ → List Block.ZClaim → List Block.ZClaim → Block.ZClaim → Option SrcC) (tags : Role → MTag)
  (kOpen : Dig) (nttLog : ℕ) (first : SrcC → FirstBlock FP)

/-- **`JcBlk.hpolyC` at J's installed parameters**, every block. -/
theorem jcInst_hpolyC (k : ℕ) :
    ∀ (j : ℕ) (hist : Hist) (dr : List Fp2) (df : SlotDef),
      (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first k).P.define j hist dr = .ok df →
      ∀ vs, (df.poly vs).Canon := by
  obtain ⟨Ly, Pb, e⟩ := jPk_cov tag ioIn ioOut checkOpening Rp k
  rw [jcInst_P, e]
  exact defineS_polyC _ _ _ rfl

end Inst

/-! ## Non-vacuity -/

section NonVac

/-- The IR with no nodes and no terms. -/
def ncIr : Slot.Ir Fp2 := ⟨[], []⟩

theorem ncIr_eval (v : List Fp2) : Slot.irEvalW ncIr v = Fp2.zero ∧ (Slot.irEvalW ncIr v).Canon :=
  ⟨rfl, Slot.canon_irEvalW _ v⟩

/-- **Failure fixture**: the word `(p, 0)` is not canonical. -/
theorem ncFp2_not_canon : ¬ (⟨⟨18446744069414584321⟩, Fp.zero⟩ : Fp2).Canon := by decide

/-- The component's non-vacuity (gate convention): the empty IR evaluates to the canonical zero; `(p, 0)` is not
canonical. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := List Fp2
  premises _ := True
  honestAccepts v := Slot.irEvalW ncIr v = Fp2.zero ∧ (Slot.irEvalW ncIr v).Canon
    ∧ ¬ (⟨⟨18446744069414584321⟩, Fp.zero⟩ : Fp2).Canon

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨[], trivial, (ncIr_eval []).1, (ncIr_eval []).2, ncFp2_not_canon⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.InstDef
