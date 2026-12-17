/-
Profile J v2 (D109), the S bundle's `hposN` at the pass's own listings, part 6: **the recording loop's state is the
replay state `sA`**, and the listing bridge's prefix algebra (generic).

* **`spLoopT_sA`**: the recording loop `VSingT.spLoopT`'s transcript and operations after `n` blocks are
  `RepSRun.sA` at the projected block computation (`TwPrim.prj`): the state `root_trpRP` / `SWRepA.root_passTP` speak
  about is the state the recording pass carries;
* **`map_prefix_inj`** (a prefix of mapped lists under an injective map is a prefix), **`items_pfx_of_map`** (on J's
  forest the projection `fun y => y.1.1` is injective, so the items of two listings compare by their transcript items).

No premise carries a conclusion. No probability bound; the constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `RungFitJ`'s (the parent absorb fits under the empty predicate; failure
control as there).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWRepA
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.VSingT
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SWLpA

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.B6b.TowerExec
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwPrim (prj prj_run)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RepSRun (sA)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RepOC (jcLoopOC)

/-! ## 1. The recording loop's state -/

section Loop

variable {L : ℕ} {Bytes : Type} (G : QB L → Dig)
  (decFC : ℕ → Bytes → Dig → Dig → OC (QB L) Dig (Option ((Core × Option (List UInt8)) × Dig)))
  (posC : Tr → OC (QB L) Dig Dig) (b : Dig)
  (blkOCT : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig ((List Op × Tr) × List Op)) (bdig0 : ℕ → Dig)
  (o0 : JOut) (segs : List Bytes)

/-- **THE RECORDING LOOP CARRIES `sA`**: after `n` blocks its transcript and operations are `sA` at the projected
block computation. -/
theorem spLoopT_sA (x : Tr × List Op) : ∀ n,
    ((VSingT.spLoopT decFC posC b blkOCT bdig0 o0 segs x n).run G).1.1
      = sA G decFC posC b (fun j fr t => prj (blkOCT j fr t)) segs x n
  | 0 => rfl
  | n + 1 => by
    have ih := spLoopT_sA x n
    unfold sA at ih ⊢
    rw [VSingT.spLoopT, OC.run_bind, jcLoopOC, OC.run_bind, ← ih]
    generalize (VSingT.spLoopT decFC posC b blkOCT bdig0 o0 segs x n).run G = y
    unfold VSingT.spStepT
    split
    · rename_i h
      simp only [h]
      rfl
    · rename_i raw h
      simp only [h, OC.run_bind]
      split
      · rename_i hd
        simp only [hd]
        rfl
      · rename_i d hd
        simp only [hd, OC.run_bind]
        rw [← prj_run]
        rfl

end Loop

/-! ## 2. Prefixes under an injective map -/

section Pfx

theorem map_prefix_inj {α β : Type} (f : α → β) (hf : Function.Injective f) :
    ∀ (l1 l2 : List α), l1.map f <+: l2.map f → l1 <+: l2
  | [], _, _ => List.nil_prefix
  | _ :: _, [], h => by
    simp at h
  | a :: l1, c :: l2, h => by
    rw [List.map_cons, List.map_cons, List.cons_prefix_cons] at h
    rw [hf h.1]
    exact List.cons_prefix_cons.mpr ⟨rfl, map_prefix_inj f hf l1 l2 h.2⟩

variable {L : ℕ} (R : List UInt8 → Bool) (Ks : Option Dig → Prop)

/-- On J's forest the transcript-item projection is injective. -/
theorem itF_inj : Function.Injective (fun y : ItF R Ks L => y.1.1) := by
  intro a c h
  exact Subtype.ext (Subtype.ext h)

/-- **Items of two listings compare by their transcript items.** -/
theorem items_pfx_of_map (l1 l2 : List (ItF R Ks L)) (h : l1.map (fun y => y.1.1) <+: l2.map (fun y => y.1.1)) :
    l1 <+: l2 :=
  map_prefix_inj _ (itF_inj R Ks) l1 l2 h

end Pfx

/-! ## Non-vacuity -/

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := RungFitJ.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := RungFitJ.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.SWLpA
