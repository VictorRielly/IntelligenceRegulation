/-
D102 step 7, lane J7 closure, item 3 of session 9: **`HbrJ4`'s `hbr` restated over ANY committed-data family**
(additively; `HbrJ4.jcHbr4_u1` reads the legacy `dXof` and is left unchanged).

`JcBlk4N.hbr` (and its diagonal twin in `BridgeH.End4.JcBlk4NH`) at `export_u1`'s planes needs: the instance's planes
`bi.xtE cu rt = xtU1 U P (D4 cu rt)` for a data family `D4` (the new four-cut data in place of `dXof`); a data reading
`DofA` of the `A` cut ALONE whose `A` planes agree with `D4`'s at the run's cuts (`hDA`: the lookup's entries `AlkU1` are
fixed before the lookup challenges); `D4`'s `A` matrix base-valued (`hX`). This file:
* **`jcHbr4_D`**: `JcBlk4N.hbr` in the field's exact form from `hxtE`, `hDA`, `hX`, the shape's precision and `0 < S.nG`
  (`cover_xtU1_query` is generic in the data; `HbrJ4.jcHbr4`);
* **`jcHbr4_D_dXof`**: the legacy instance (`D4 := dXof …`, `DofA := dofAU1 …`): `hDA` by `HbrJ4.jcDofAU1_aPl`, `hX` by
  `dXof_base_w16U1`, so `jcHbr4_D`'s premises are inhabited and it recovers `jcHbr4_u1`.

**Finding (for the new data, not a premise of this file).** At the four-cut data whose `A` matrix is the tower's extracted
table `VxJ` read through `LayJ4.jcLayA`, `hDA` is NOT available as `VxJ` is defined: `JTower.wAH` returns `[]` unless BOTH
the A and the H column extract, so the table's `A` rows at a position depend on the H cut, while `AlkU1` must read the A
cut alone. Options: (a) Dof4's `A` matrix from A's extraction alone (`colXR .a` at the A cut), with a pointwise agreement
with `VxJ`'s A rows where H's column also extracts (inside the existing extraction events); (b) the tower lane's `wAH`
keeps A's words when H's are missing (`a.1 ++ []`), so `VxJ`'s A rows read the A cut alone and `DofA` is the read-through
at `(cutA, [], [])`.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `HbrJ4`'s (the cut reader's two branches).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FourCut.HbrJ4
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.HbrD4

open ZK60.Sound
open ZK60.Exec
open ZK60.Exec.Block
open ZK60.J.Blk
open ZK60.J
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Base
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.HbrJ4
open ZK60.Exec.Block.Join.W16 (aPl)
open ZK60.Exec.Block.Join.W16U1 (CtU1 CwU1 CgU1 CjU1 CdU1 CfU1 xtU1 cfgU1 dXof_base_w16U1)
open ZK60.Exec.Block.Join (baseR)
open ZK60.Exec.Block.Join.W16U1.Look (dofAU1 AlkU1 TU1 hTtab_u1 cover_xtU1_query)
open ZK60.Exec.Block.Join.R13H (PrecR)
open ZK60.RunShape.ShieldU1 (famsLogUpW16U1)
open ZK60.Layout (W16Layout W16Pub W16Lookups)
open ZK60.Circuit (gP GF CodeTable)

section Hbr

variable {K : Type} [Field K] [Algebra GF K] {L : ℕ}
variable {S : ZK60.Block.BlockShape} {SrcC FP : Type}

/-- **`JcBlk4N.hbr` over any committed-data family** `D4`, with the lookup's entries read off `DofA` at the A cut. -/
theorem jcHbr4_D {Lay : W16Layout S CtU1 CwU1 CgU1 CjU1 CdU1 CfU1} (U : K) (key : Option Dig)
    (domain : List UInt8) (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L) (k : ℕ)
    (bi : BlkInst4 K L SrcC FP S Lay) (P : BlockParams) (hlc : P.logCols = 14)
    (D4 : Cuts3 L → RootsO → CmData K P) (DofA : List (QB L × Dig) → CmData K P)
    (hxtE : ∀ cu rt, bi.xtE cu rt = xtU1 U P (D4 cu rt))
    (hDA : ∀ G off log b, aPl U P (DofA (cutsOf key domain hs hL bi.A G).1) off log b
      = aPl U P (D4 (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2)) off log b)
    (hX : ∀ cu rt i t, (D4 cu rt).X .a i t ∈ baseR K)
    {cnA cnM : ℕ} (hS : PrecR (cfgU1 cnA cnM) S) (hnG : 0 < S.nG) :
    ∀ G bga rs acc, AccTJ4 U key domain hs hL k bi G bga rs acc →
      ¬ W16Lookups S bi.Pb Lay bi.Bp (bi.xtE (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2))
        famsLogUpW16U1 →
      ∃ l, ∀ j, TU1 (K := K) bi.Pb S.nG j ≠ AlkU1 U P bi.Pb Lay bi.Bp DofA (cutsOf key domain hs hL bi.A G).1 l :=
  jcHbr4 U key domain hs hL k bi famsLogUpW16U1 (AlkU1 U P bi.Pb Lay bi.Bp DofA) (TU1 bi.Pb S.nG)
    (hTtab_u1 bi.Pb hnG)
    (fun G q hq => by
      rw [hxtE] at hq
      exact cover_xtU1_query U P bi.Pb Lay bi.Bp DofA (cutsOf key domain hs hL bi.A G).1
        (D4 (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2)) (hDA G) (hX _ _) hS hlc q hq)

/-- **The legacy instance**: at `D4 := dXof …`, `DofA := dofAU1 …` the premises `hDA`, `hX` hold, so `jcHbr4_D` gives
`HbrJ4.jcHbr4_u1`'s conclusion. -/
theorem jcHbr4_D_dXof {Lay : W16Layout S CtU1 CwU1 CgU1 CjU1 CdU1 CfU1} (U : K) (key : Option Dig)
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
  jcHbr4_D U key domain hs hL k bi P hlc (dXof tag hL20 P hlc 15 280 8052 2504 2606 rE QE XE)
    (dofAU1 tag hL20 P hlc rE QE XE (absOfC (chainEncB key domain hs L hL)) bi.A) hxtE
    (fun G off log b => jcDofAU1_aPl U key domain hs hL tag hL20 P hlc rE QE XE bi.A G off log b)
    (fun cu rt => dXof_base_w16U1 tag hL20 P hlc rE QE XE cu rt) hS hnG

end Hbr

/-! ## Non-vacuity -/

section NonVac

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.HbrJ4.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.HbrJ4.nonVacuity

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.HbrD4
