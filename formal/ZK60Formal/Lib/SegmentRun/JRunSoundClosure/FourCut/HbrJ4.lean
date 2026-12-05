/-
D102 step 7, lane J7 closure, the installed per-block instance's ports, part 2: **`hbr` at J's output type** (`JcBlk4N.hbr`
in its exact field form).

The existing `hcov_u1` (`BlockW16U1LookCov.lean`) is typed for `A : OC (QB L) Dig (List Op × Core)`; its only typed step
is `dofAU1_aPl`, whose proof (`rootOfCut_cutsOf`) is generic in the output's first component. This file:
* `jcDofAU1_aPl`: `dofAU1_aPl` for any `A : OC (QB L) Dig (β × Core)` (so at `JOut`);
* **`jcHcov_u1`**: `hcov_u1` at any `β` (at `JOut`): every logical query of the extracted planes `xtU1 … (dXof …)` is an
  entry of `AlkU1` over the data the `A` cut fixes (`dofAU1 … A`);
* **`jcHbr4`**: `JcBlk4N.hbr` from a code table (`hTtab`) and a cover (`hcov`), on `AccTJ4` (`hbr_w16_of_cover`);
* **`jcHbr4_u1`**: `JcBlk4N.hbr` at `export_u1`'s planes (`bi.xtE cu rt = xtU1 U P (dXof … cu rt)`, the instance's
  definition), `Alk := AlkU1 … (dofAU1 … bi.A)`, `T := TU1 bi.Pb S.nG`, `fams := famsLogUpW16U1`, from the shape's
  precision `PrecR (cfgU1 cnA cnM) S` (`precR_shieldU1` at every `shieldExportU1` layer) and `0 < S.nG`.

Added premises (named, strictly weaker than the field): `hxtE` (the instance's definition of its planes), `hS`, `hnG`
(facts of the block shape, met by every installed layer).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `jcRootOfCut_nil`, the cut reader at an oracle computation that answers at
once reads the output's own `A` root (the `.inr` branch `jcDofAU1_aPl` relies on), and the failure fixture
`jcRootOfCut_ask`: at a computation that asks first, the empty cut reads the asked input's bytes (`absOf`), not a root.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FourCut.Base
import ZK60Formal.BlockW16U1LookCov
import ZK60Formal.BlockAlgLkW16
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.HbrJ4

open ZK60.Sound
open ZK60.Exec
open ZK60.Exec.Block
open ZK60.J.Blk
open ZK60.J
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Base
open ZK60.Exec.Block.Join.W16 (aPl)
open ZK60.Exec.Block.Join.W16.Look (ocNext rootOfCut rootOfCut_cutsOf)
open ZK60.Exec.Block.Join.W16U1 (CtU1 CwU1 CgU1 CjU1 CdU1 CfU1 xtU1 cfgU1 dXof_base_w16U1)
open ZK60.Exec.Block.Join.W16U1.Look (dofAU1 AlkU1 TU1 hcov_u1 hTtab_u1 cover_xtU1_query SgIxU1 PrIxU1 TbIxU1)
open ZK60.Exec.Block.Join.R13H (PrecR)
open ZK60.RunShape.ShieldU1 (famsLogUpW16U1)
open ZK60.Layout (W16Layout W16Pub W16Lookups)
open ZK60.Circuit (gP GF CodeTable)

section Cov

variable {K : Type} [Field K] [Algebra GF K] {L : ℕ}

/-- **The `A` planes of the cut's data are the real ones, at any output type** (`dofAU1_aPl` with `β` free). -/
theorem jcDofAU1_aPl (U : K) (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (tag : MTag) (hL20 : 2 ^ 20 ≤ L) (P : BlockParams) (hlc : P.logCols = 14)
    (rE QE : Cm → ℕ) (XE : Cuts3 L → RootsO → (cm : Cm) → Fin (rE cm) → Fin (2 ^ rowLog P cm + QE cm) → K)
    {β : Type} (A : OC (QB L) Dig (β × Core)) (G : QB L → Dig) (off log : ℕ) (b : Fin log → Bool) :
    aPl U P (dofAU1 tag hL20 P hlc rE QE XE (absOfC (chainEncB key domain hs L hL)) A (cutsOf key domain hs hL A G).1)
        off log b
      = aPl U P (dXof tag hL20 P hlc 15 280 8052 2504 2606 rE QE XE (cutsOf key domain hs hL A G)
          (rootsOf (A.run G).2)) off log b := by
  unfold dofAU1
  rw [rootOfCut_cutsOf key domain hs hL A G]
  rfl

/-- **`hcov` at `export_u1`, at any output type** (`hcov_u1` with `β` free; at `JOut` for J). -/
theorem jcHcov_u1 (U : K) (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L) (tag : MTag) (hL20 : 2 ^ 20 ≤ L)
    (P : BlockParams) (hlc : P.logCols = 14) (rE QE : Cm → ℕ)
    (XE : Cuts3 L → RootsO → (cm : Cm) → Fin (rE cm) → Fin (2 ^ rowLog P cm + QE cm) → K)
    {S : ZK60.Block.BlockShape} (Pb : ZK60.Block.BlockPublic S)
    (Lay : W16Layout S CtU1 CwU1 CgU1 CjU1 CdU1 CfU1) (B : W16Pub S Pb Lay)
    {cnA cnM : ℕ} (hS : PrecR (cfgU1 cnA cnM) S) {β : Type} (A : OC (QB L) Dig (β × Core)) :
    ∀ G q, W16Query Pb Lay B (xtU1 U P (dXof tag hL20 P hlc 15 280 8052 2504 2606 rE QE XE
        (cutsOf key domain hs hL A G) (rootsOf (A.run G).2))) q →
      ∃ l, AlkU1 U P Pb Lay B (dofAU1 tag hL20 P hlc rE QE XE (absOfC (chainEncB key domain hs L hL)) A)
        (cutsOf key domain hs hL A G).1 l = tupK q := by
  intro G q hq
  exact cover_xtU1_query U P Pb Lay B
    (dofAU1 tag hL20 P hlc rE QE XE (absOfC (chainEncB key domain hs L hL)) A)
    (cutsOf key domain hs hL A G).1
    (dXof tag hL20 P hlc 15 280 8052 2504 2606 rE QE XE (cutsOf key domain hs hL A G) (rootsOf (A.run G).2))
    (fun off log b => jcDofAU1_aPl U key domain hs hL tag hL20 P hlc rE QE XE A G off log b)
    (dXof_base_w16U1 tag hL20 P hlc rE QE XE (cutsOf key domain hs hL A G) (rootsOf (A.run G).2)) hS hlc q hq

end Cov

/-! ## `JcBlk4N.hbr` on `AccTJ4` -/

section Hbr

variable {K : Type} [Field K] [Algebra GF K] {L : ℕ}
variable {S : ZK60.Block.BlockShape} {Ct Cw Cg Cj Cd Cf : Type}
variable {SrcC FP : Type}

/-- **`JcBlk4N.hbr` from a code table and a cover**, in the field's exact form (`hbr_w16_of_cover`). -/
theorem jcHbr4 {Lay : W16Layout S Ct Cw Cg Cj Cd Cf} {ι π κ : Type} (U : K) (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L) (k : ℕ)
    (bi : BlkInst4 K L SrcC FP S Lay) (fams : List (ℕ × ℕ))
    (Alk : List (QB L × Dig) → ι ⊕ (π ⊕ π) → Tup K) (T : κ → Tup K)
    (hTtab : ∀ j, ∃ t0, CodeTable fams bi.Pb.exp bi.Pb.act S.nG t0 ∧ T j = tupK t0)
    (hcov : ∀ G q, W16Query bi.Pb Lay bi.Bp (bi.xtE (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2)) q →
      ∃ l, Alk (cutsOf key domain hs hL bi.A G).1 l = tupK q) :
    ∀ G bga rs acc, AccTJ4 U key domain hs hL k bi G bga rs acc →
      ¬ W16Lookups S bi.Pb Lay bi.Bp (bi.xtE (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2)) fams →
      ∃ l, ∀ j, T j ≠ Alk (cutsOf key domain hs hL bi.A G).1 l :=
  fun G _ _ _ _ hn => hbr_w16_of_cover (Alk (cutsOf key domain hs hL bi.A G).1) T hTtab (hcov G) hn

/-- **`JcBlk4N.hbr` at `export_u1`'s planes**, with `Alk := AlkU1 … (dofAU1 … bi.A)`, `T := TU1 bi.Pb S.nG`,
`fams := famsLogUpW16U1`: from the instance's definition of its planes (`hxtE`), the shape's precision (`hS`) and
`0 < S.nG` (`hnG`). -/
theorem jcHbr4_u1 {Lay : W16Layout S CtU1 CwU1 CgU1 CjU1 CdU1 CfU1} (U : K) (key : Option Dig)
    (domain : List UInt8) (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L) (k : ℕ)
    (bi : BlkInst4 K L SrcC FP S Lay) (tag : MTag) (hL20 : 2 ^ 20 ≤ L) (P : BlockParams) (hlc : P.logCols = 14)
    (rE QE : Cm → ℕ) (XE : Cuts3 L → RootsO → (cm : Cm) → Fin (rE cm) → Fin (2 ^ rowLog P cm + QE cm) → K)
    (hxtE : ∀ cu rt, bi.xtE cu rt = xtU1 U P (dXof tag hL20 P hlc 15 280 8052 2504 2606 rE QE XE cu rt))
    {cnA cnM : ℕ} (hS : PrecR (cfgU1 cnA cnM) S) (hnG : 0 < S.nG) :
    ∀ G bga rs acc, AccTJ4 U key domain hs hL k bi G bga rs acc →
      ¬ W16Lookups S bi.Pb Lay bi.Bp (bi.xtE (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2))
        famsLogUpW16U1 →
      ∃ l, ∀ j, TU1 (K := K) bi.Pb S.nG j
        ≠ AlkU1 U P bi.Pb Lay bi.Bp (dofAU1 tag hL20 P hlc rE QE XE (absOfC (chainEncB key domain hs L hL)) bi.A)
          (cutsOf key domain hs hL bi.A G).1 l :=
  jcHbr4 U key domain hs hL k bi famsLogUpW16U1
    (AlkU1 U P bi.Pb Lay bi.Bp (dofAU1 tag hL20 P hlc rE QE XE (absOfC (chainEncB key domain hs L hL)) bi.A))
    (TU1 bi.Pb S.nG) (hTtab_u1 bi.Pb hnG)
    (fun G q hq => by
      rw [hxtE] at hq
      exact jcHcov_u1 U key domain hs hL tag hL20 P hlc rE QE XE bi.Pb Lay bi.Bp hS bi.A G q hq)

end Hbr

/-! ## Non-vacuity -/

section NonVac

/-- At a computation that answers at once, the empty cut reads the output's own `A` root. -/
theorem jcRootOfCut_nil {β : Type} (absOf : ℕ → Option (List UInt8)) (out : β × Core) :
    rootOfCut absOf (OC.ret out : OC ℕ ℕ (β × Core)) [] = (rootsOf out.2).1 :=
  rfl

/-- **Failure fixture**: at a computation that asks first, the empty cut reads the asked input's bytes, not a root. -/
theorem jcRootOfCut_ask {β : Type} (absOf : ℕ → Option (List UInt8)) (out : β × Core) :
    rootOfCut absOf (OC.ask 5 (fun _ => OC.ret out) : OC ℕ ℕ (β × Core)) [] = absOf 5 :=
  rfl

/-- The component's non-vacuity (gate convention). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := True
  honestAccepts _ := (∀ (β : Type) (absOf : ℕ → Option (List UInt8)) (out : β × Core),
      rootOfCut absOf (OC.ret out : OC ℕ ℕ (β × Core)) [] = (rootsOf out.2).1)
    ∧ (∀ (β : Type) (absOf : ℕ → Option (List UInt8)) (out : β × Core),
      rootOfCut absOf (OC.ask 5 (fun _ => OC.ret out) : OC ℕ ℕ (β × Core)) [] = absOf 5)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), trivial, fun _ absOf out => jcRootOfCut_nil absOf out, fun _ absOf out => jcRootOfCut_ask absOf out⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.HbrJ4
