/-
D108, the J7 instance lane, the bind window at S, piece 2: **the recorded block operations split as `BatSZ`'s `hops`
takes them**.

The recording pass at a block computation `TwTerm.jcBlkOCT J mS …` (S's pass `VSingT.vOCJsTG` is one, at
`blkOCJT = jcBlkOCT J (fun _ => 23) …`) records for a decoded block `k` (`RunPassJ.pass_blk`'s second disjunct) the
operations `opsK ++ (jStageOps k d ++ (jcPreOps J mS k fr ++ jTowerOps aRoot hRoot va vh term))` and the block output
`((opsK ++ jStageOps k d, fr.2), fr.1)`. Here, for any such list:

* **`vSJ_rec`**: at a profile `pr : JMProf (J k)` with `pr.S = mS k`, `vSJ`'s operations at that block output are the
  run through block `k`'s frame, `opsK ++ (jStageOps k d ++ jcPreOps J mS k fr)`;
* **`towerOps_split`**: the tower's operations are the bind's four absorbs, `|va| + |vh|` squeezes as one step, and the
  two closing absorbs (`CBHdrJ.towAb1`, `towAb2`); `abOnly_ab1`, `abOnly_ab2` (both absorb-only);
* **`rec_split`**: the recorded list is `stpsOps (vSJ pr jo) ++ stpsOps (ab ++ [.sq (|va| + |vh|)]) ++ stpsOps T`
  with `ab := opsStps (towAb1 …)`, `T := opsStps (towAb2 term)` (`BatSZ.bindHdZ_zJS`'s `hops`);
* **`bindAb_ab1`**, **`rec_splitB`**: the same at `ab := bindAb o` for a header `o` holding the block's roots and
  values (`BatSZ.fstZ_zJS`'s `hops`).

Premises: `pr.S = mS k` (the profile's spec count is the block computation's; `23` at S) and, for `rec_splitB`, the
header's roots, values and block output. None carries a conclusion; no probability bound.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the tower's operations at empty values and a zero terminal are six
absorbs (`fxSO_len`), and the split's middle step there squeezes `0` times; failure control `fxSO_fail`: with one
value the squeeze step is not empty (the value count is load-bearing).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.CBHdrJ
import ZK60Formal.Lib.SegmentRun.JTowerSound.SegJ
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.BatSO

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.J.Blk
open ZK60.J.Run (jTowerOps jStageOps)
open ZK60.Lib.SegmentRun.JTower (JHd bindAb fpB AbOnly)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BlkRep (jcPreOps)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBHdrJ (towAb1 towAb2)

section Split

variable {SrcC FP : Type} (J : ℕ → JParams SrcC FP) (mS : ℕ → ℕ) (k : ℕ) (pr : JMProf (J k))
  (opsK : List Op) (d : Dig) (fr : Core × Option (List UInt8))

/-- **`vSJ`'s operations at the recorded block output** are the run through block `k`'s frame. -/
theorem vSJ_rec (hS : pr.S = mS k) :
    Link.stpsOps (vSJ pr ((opsK ++ jStageOps k d, fr.2), fr.1)) = opsK ++ (jStageOps k d ++ jcPreOps J mS k fr) := by
  rw [vSJ, Link.stpsOps_append, Link.stpsOps_opsStps, jAllOps, jcPreOps, hS]
  simp only [List.append_assoc]

variable (aR hR : Dig) (va vh : List Fp2) (term : Tr)

theorem abOnly_ab1 : AbOnly (Link.opsStps (towAb1 aR hR va vh)) := by
  intro s hs
  simp only [towAb1, Link.opsStps, List.map_cons, List.map_nil, List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl <;> exact ⟨_, _, rfl⟩

theorem abOnly_ab2 : AbOnly (Link.opsStps (towAb2 term)) := by
  intro s hs
  simp only [towAb2, Link.opsStps, List.map_cons, List.map_nil, List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl <;> exact ⟨_, _, rfl⟩

/-- **The tower's operations as steps**: four absorbs, one squeeze step of `|va| + |vh|`, two absorbs. -/
theorem towerOps_split :
    jTowerOps aR hR va vh term = Link.stpsOps (Link.opsStps (towAb1 aR hR va vh) ++ [.sq (va.length + vh.length)])
      ++ Link.stpsOps (Link.opsStps (towAb2 term)) := by
  rw [Link.stpsOps_append, Link.stpsOps_opsStps, Link.stpsOps_opsStps]
  simp only [jTowerOps, towAb1, towAb2, Link.stpsOps, List.flatMap_cons, List.flatMap_nil, Link.Stp.ops,
    List.append_nil, List.cons_append, List.nil_append]

/-- **THE RECORDED LIST SPLITS** as `BatSZ.bindHdZ_zJS`'s `hops`. -/
theorem rec_split (hS : pr.S = mS k) (l : List Op)
    (hl : l = opsK ++ (jStageOps k d ++ (jcPreOps J mS k fr ++ jTowerOps aR hR va vh term))) :
    l = Link.stpsOps (vSJ pr ((opsK ++ jStageOps k d, fr.2), fr.1))
      ++ Link.stpsOps (Link.opsStps (towAb1 aR hR va vh) ++ [.sq (va.length + vh.length)])
      ++ Link.stpsOps (Link.opsStps (towAb2 term)) := by
  rw [hl, vSJ_rec J mS k pr opsK d fr hS, towerOps_split aR hR va vh term]
  simp only [List.append_assoc]

/-- **`bindAb` is the bind's four absorbs** at a header holding the roots and values. -/
theorem bindAb_ab1 (o : JHd) (ha : o.aRoot = aR) (hh : o.hRoot = hR) (hva : o.va = va) (hvh : o.vh = vh) :
    bindAb o = Link.opsStps (towAb1 aR hR va vh) := by
  subst ha hh hva hvh
  rfl

/-- **THE RECORDED LIST SPLITS** as `BatSZ.fstZ_zJS`'s `hops`, at a header `o` of the block. -/
theorem rec_splitB (hS : pr.S = mS k) (l : List Op)
    (hl : l = opsK ++ (jStageOps k d ++ (jcPreOps J mS k fr ++ jTowerOps aR hR va vh term)))
    (o : JHd) (hjo : o.jo = ((opsK ++ jStageOps k d, fr.2), fr.1)) (ha : o.aRoot = aR) (hh : o.hRoot = hR)
    (hva : o.va = va) (hvh : o.vh = vh) :
    l = Link.stpsOps (vSJ pr o.jo) ++ Link.stpsOps (bindAb o ++ [.sq (va.length + vh.length)])
      ++ Link.stpsOps (Link.opsStps (towAb2 term)) := by
  rw [hjo, bindAb_ab1 aR hR va vh o ha hh hva hvh]
  exact rec_split J mS k pr opsK d fr aR hR va vh term hS l hl

end Split

/-! ## Non-vacuity -/

section NonVac

/-- **Witness**: at empty values and the zero terminal the tower's operations are six absorbs, and the split's middle
squeeze step is empty. -/
theorem fxSO_len : (jTowerOps zeroDig zeroDig [] [] (⟨zeroDig, 0, none⟩ : Tr)).length = 6
    ∧ Link.stpsOps [Link.Stp.sq (([] : List Fp2).length + ([] : List Fp2).length)] = [] :=
  ⟨rfl, rfl⟩

/-- **Failure control**: with one value the squeeze step is not empty. -/
theorem fxSO_fail : Link.stpsOps [Link.Stp.sq ([Fp2.zero].length + ([] : List Fp2).length)] ≠ [] := by
  simp [Link.stpsOps, Link.Stp.ops]

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := Link.stpsOps [Link.Stp.sq ([Fp2.zero].length + ([] : List Fp2).length)] ≠ []
  honestAccepts _ := (jTowerOps zeroDig zeroDig [] [] (⟨zeroDig, 0, none⟩ : Tr)).length = 6
    ∧ Link.stpsOps [Link.Stp.sq (([] : List Fp2).length + ([] : List Fp2).length)] = []

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), fxSO_fail, fxSO_len⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.BatSO
