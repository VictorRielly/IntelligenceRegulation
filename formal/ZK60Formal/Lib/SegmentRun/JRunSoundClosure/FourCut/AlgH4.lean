/-
D102 step 7, lane J7 closure, item 5 (first pieces): **the per-outcome facts of `BridgeH.End4.JcBlk4NH` (diagonal: the
outcome's own oracle's first rung, `jcAt4H bi fH G`) from this lane's ports**.

`AlgJ4.jcHvR4`/`jcHvH4` take `hdec` at a FIXED instance for EVERY oracle; `JcBlk4NH`'s `hdec` is diagonal (`JBlockAcc` at
`jcJpH bi.jp fH G` for the oracle `G` at hand), so they cannot be applied at `jcAt4H bi fH G₀` and `G₀ := G` as stated.
Their proofs use `hdec` only at the outcome's oracle, so this file restates them with the diagonal `hdec`:
* **`jcHvR4H`**: `JcBlk4NH.hvR` at `nR := 4`, `DR := w16r2DR P (algSp …)`;
* **`jcHvH4H`**: `JcBlk4NH.hvH` at `nH := 1`, `DH := w16r2DH P spH`;
* **`jcHbr4H`**: `JcBlk4NH.hbr` from a code table and a cover (`HbrJ4.jcHbr4` at `jcAt4H bi fH G`; the cover does not
  read the first rung).
Premises exactly those of `jcHvR4`/`jcHvH4`/`jcHbr4` with `hdec` diagonal (as `End4`'s own `hdec`, installed by R1b
`jcDec_inst` at `jcJpH (bi k).jp fH G`, whose `P` is `bi.jp.P`). Nothing added.

`jcAt4H_P`: the first rung at the oracle keeps the block parameters (`(jcAt4H bi fH G).jp.P = bi.jp.P`, rfl), the reason
the slot facts transfer.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `AlgJ4`'s (the empty slot loop and its failure fixture).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FourCut.AlgJ4
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FourCut.HbrJ4
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BridgeH.Blk4
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.AlgH4

open ZK60.Sound
open ZK60.Exec
open ZK60.Exec.Block
open ZK60.J.Blk
open ZK60.J
open ZK60.B6b.TowerExec (FirstBlock)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Base
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.AlgJ4
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.HbrJ4
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Run (jcJpH)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Blk4 (jcAt4H)
open ZK60.Layout (W16Layout W16Lookups)
open ZK60.Circuit (gP GF CodeTable)

section Four

variable {K : Type} [Field K] [Algebra GF K] {L : ℕ}
variable {S : ZK60.Block.BlockShape} {Ct Cw Cg Cj Cd Cf : Type}
variable {SrcC FP : Type} {Lay : ZK60.Layout.W16Layout S Ct Cw Cg Cj Cd Cf}

/-- The first rung at the oracle keeps the block parameters. -/
theorem jcAt4H_P (bi : BlkInst4 K L SrcC FP S Lay) (fH : (HIn → Dig) → SrcC → FirstBlock FP) (G : QB L → Dig) :
    (jcAt4H bi fH G).jp.P = bi.jp.P := rfl

/-- **`JcBlk4NH.hvR` at `nR := 4`, `DR := w16r2DR P (algSp …)`** (diagonal `hdec`). -/
theorem jcHvR4H [Fintype K] [DecidableEq K] (U : K) (hU : U ^ 2 = algebraMap GF K 7)
    (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (k : ℕ) (bi : BlkInst4 K L SrcC FP S Lay)
    (fH : (HIn → Dig) → SrcC → FirstBlock FP)
    (R : Cuts3 L → RootsO → ℕ → ℕ → K) (Wd : ℕ)
    (Poly4 : Cuts3 L → List (QB L × Dig) → Option (List UInt8) → RootsO → (j : ℕ) → Seen →
      (Fin ((slotShape bi.jp.P j).1 + (slotShape bi.jp.P j).2.1) → K) → K)
    (hF4 : ∀ cu c4 jr rt, bi.F4 cu c4 jr rt = maskedF U (R cu rt) bi.jp.P (Poly4 cu c4 jr rt))
    (hlin : ∀ cu rt, MLin U (bi.msX cu rt) (R cu rt) Wd)
    (hN : ∀ j, j < bi.jp.P.geom.slots.length → 0 < (slotShape bi.jp.P j).1 + (slotShape bi.jp.P j).2.1
      ∧ (slotShape bi.jp.P j).1 + (slotShape bi.jp.P j).2.1 < 64
      ∧ ((slotShape bi.jp.P j).1 + (slotShape bi.jp.P j).2.1) * (slotShape bi.jp.P j).2.2 + 2 ≤ Wd)
    (hdec : ∀ G : QB L → Dig, JBlockAcc key domain (jcJpH bi.jp fH G) k bi.hdrLen G (bi.A.run G) →
      CoreCanon (bi.A.run G).2 ∧ CoreShape bi.jp.P.geom (bi.A.run G).2)
    (sh : AlgShape bi.jp.P) (dt : AlgData K L sh) (hcard : 78 < Fintype.card K)
    (hform : ∀ cu c4 jr rt bga rs, JcSlotsDef bi.jp.P bga rs → ∀ j ∈ algHosts,
      FormAt U bi.jp.P (Poly4 cu c4 jr rt) (fun j h => (algSp U sh dt hcard 0 cu rt j h).Φ) bga rs j) :
    ∀ G bga rs acc, AccTJ4 U key domain hs hL k (jcAt4H bi fH G) G bga rs acc → ∀ i, i < 4 →
      (∀ j, j < i → SchedGd (w16r2DR bi.jp.P (algSp U sh dt hcard) j) (cutsOf key domain hs hL bi.A G)
        (rootsOf (bi.A.run G).2) bga rs) →
      SchedVan U bi.jp.P (w16r2DR bi.jp.P (algSp U sh dt hcard) i) (cutsOf key domain hs hL bi.A G)
        (rootsOf (bi.A.run G).2) bga rs := by
  intro G bga rs acc hT
  have hT' := jcAccTJ4_masked U key domain hs hL k (jcAt4H bi fH G) R Poly4 hF4 G bga rs acc hT
  exact jcAlg_hvR U hU hbij key domain hs hL (jcJpH bi.jp fH G) k bi.hdrLen R Wd
    (fun cu rt => Poly4 cu (cut4 key domain hs hL bi.jpos bi.A G) (jr4 bi.jpos bi.A G) rt) _ bi.msX hlin hN bi.A sh
    dt hcard G bga rs acc hT' (hdec G hT.1.1)
    (hform _ _ _ _ bga rs (jcSlotsDef_of key domain (jcJpH bi.jp fH G) k bi.hdrLen G (bi.A.run G) bga rs acc hT.1))

/-- **`JcBlk4NH.hvH` at `nH := 1`, `DH := w16r2DH P spH`** (diagonal `hdec`). -/
theorem jcHvH4H (U : K) (hU : U ^ 2 = algebraMap GF K 7)
    (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (k : ℕ) (bi : BlkInst4 K L SrcC FP S Lay)
    (fH : (HIn → Dig) → SrcC → FirstBlock FP)
    (R : Cuts3 L → RootsO → ℕ → ℕ → K) (Wd : ℕ)
    (Poly4 : Cuts3 L → List (QB L × Dig) → Option (List UInt8) → RootsO → (j : ℕ) → Seen →
      (Fin ((slotShape bi.jp.P j).1 + (slotShape bi.jp.P j).2.1) → K) → K)
    (hF4 : ∀ cu c4 jr rt, bi.F4 cu c4 jr rt = maskedF U (R cu rt) bi.jp.P (Poly4 cu c4 jr rt))
    (hlin : ∀ cu rt, MLin U (bi.msX cu rt) (R cu rt) Wd)
    (hN : ∀ j, j < bi.jp.P.geom.slots.length → 0 < (slotShape bi.jp.P j).1 + (slotShape bi.jp.P j).2.1
      ∧ (slotShape bi.jp.P j).1 + (slotShape bi.jp.P j).2.1 < 64
      ∧ ((slotShape bi.jp.P j).1 + (slotShape bi.jp.P j).2.1) * (slotShape bi.jp.P j).2.2 + 2 ≤ Wd)
    (hdec : ∀ G : QB L → Dig, JBlockAcc key domain (jcJpH bi.jp fH G) k bi.hdrLen G (bi.A.run G) →
      CoreCanon (bi.A.run G).2 ∧ CoreShape bi.jp.P.geom (bi.A.run G).2)
    (spH : Cuts3 L → RootsO → (j : ℕ) → Hist → ZK60.Sound.SlotW16.SlotPoly K (bi.jp.P.draws j))
    (hformH : ∀ cu c4 jr rt bga rs, JcSlotsDef bi.jp.P bga rs → ∀ j ∈ w16r2RelKs 0,
      FormAt U bi.jp.P (Poly4 cu c4 jr rt) (fun j h => (spH cu rt j h).Φ) bga rs j) :
    ∀ G bga rs acc, AccTJ4 U key domain hs hL k (jcAt4H bi fH G) G bga rs acc → ∀ i, i < 1 →
      (∀ j, j < i → SchedGd (w16r2DH bi.jp.P spH j) (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2) bga
        rs) →
      SchedVan U bi.jp.P (w16r2DH bi.jp.P spH i) (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2) bga rs := by
  intro G bga rs acc hT i _ _
  have hT' := jcAccTJ4_masked U key domain hs hL k (jcAt4H bi fH G) R Poly4 hF4 G bga rs acc hT
  exact jcAlg_hvH U hU hbij key domain hs hL (jcJpH bi.jp fH G) k bi.hdrLen R Wd
    (fun cu rt => Poly4 cu (cut4 key domain hs hL bi.jpos bi.A G) (jr4 bi.jpos bi.A G) rt) _ bi.msX hlin hN bi.A spH
    G bga rs acc hT' (hdec G hT.1.1)
    (hformH _ _ _ _ bga rs (jcSlotsDef_of key domain (jcJpH bi.jp fH G) k bi.hdrLen G (bi.A.run G) bga rs acc hT.1))

/-- **`JcBlk4NH.hbr` from a code table and a cover** (`jcHbr4` at `jcAt4H bi fH G`). -/
theorem jcHbr4H {ι π κ : Type} (U : K) (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L) (k : ℕ)
    (bi : BlkInst4 K L SrcC FP S Lay) (fH : (HIn → Dig) → SrcC → FirstBlock FP) (fams : List (ℕ × ℕ))
    (Alk : List (QB L × Dig) → ι ⊕ (π ⊕ π) → Tup K) (T : κ → Tup K)
    (hTtab : ∀ j, ∃ t0, CodeTable fams bi.Pb.exp bi.Pb.act S.nG t0 ∧ T j = tupK t0)
    (hcov : ∀ G q, W16Query bi.Pb Lay bi.Bp (bi.xtE (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2)) q →
      ∃ l, Alk (cutsOf key domain hs hL bi.A G).1 l = tupK q) :
    ∀ G bga rs acc, AccTJ4 U key domain hs hL k (jcAt4H bi fH G) G bga rs acc →
      ¬ W16Lookups S bi.Pb Lay bi.Bp (bi.xtE (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2)) fams →
      ∃ l, ∀ j, T j ≠ Alk (cutsOf key domain hs hL bi.A G).1 l :=
  fun G bga rs acc hT hn => jcHbr4 U key domain hs hL k (jcAt4H bi fH G) fams Alk T hTtab hcov G bga rs acc hT hn

end Four

/-! ## Non-vacuity -/

section NonVac

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.AlgJ4.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.AlgJ4.nonVacuity

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.AlgH4
