/-
Profile J (`w16b6j-dev-v1`), lane J7 instance (D108), `RungTrJ.TermW`'s fit clauses: **the plan's, the anchor's and
the rung parent's absorbs fit J's forest items** under the rekey pins on `R`.

The twin chains of a block's terminal part (FINDING 21, option (a)) absorb the hand-off digests as PLAIN items on
separate roots (the plan, the anchor), not as rekey links, so the forest's rekey predicate `R` must not accept their
labels (a 32-byte absorb under an accepted label is rekey-shaped and does not fit as a plain item):

* **`RmPins R`**: `b6b-tower-parent`, `b6b-outer-profile-key`, `b6b-outer-state`, `b6b-native-rung-parent` are not
  rekey labels of `R`; `rmPins_false` (the empty predicate meets them);
* `fits_ab` (a plain absorb fits when its label and data are short, the item within `L`, and it is not rekey-shaped);
* **`ctx_fits`** (the tower plan's three absorbs, `TermPos.ctxOps`), **`anchor_fits`** (the outer anchor's three,
  `TermPos.anchorOps`), **`parent_fits`** (the rung's parent absorb): at `256 ≤ L` and the pins.

No premise carries a conclusion: the pins and the bound are public facts of the forest. Non-vacuity
(`nonVacuitySpec`, `nonVacuity`): the empty predicate meets the pins and the parent absorb fits there (`fxPar_ok`);
failure fixture: the code's own hand-off predicate `rekeyR` accepts `b6b-native-rung-parent`, so the parent absorb is
rekey-shaped and does not fit (`fxPar_fail`): the pins are load-bearing. No probability bound.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.TermPos
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.RungFitJ

open ZK60 ZK60.Exec ZK60.B6b.TowerExec
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermPos (ctxOps anchorOps)

/-! ## 1. The pins -/

/-- **The rung trace-back pins on `R`**: none of the four hand-off labels the twin chains absorb as plain items is a
rekey label. -/
structure RmPins (R : List UInt8 → Bool) : Prop where
  parent : R (ascii "b6b-tower-parent") = false
  key : R (ascii "b6b-outer-profile-key") = false
  state : R (ascii "b6b-outer-state") = false
  rung : R (ascii "b6b-native-rung-parent") = false

theorem rmPins_false : RmPins (fun _ => false) := ⟨rfl, rfl, rfl, rfl⟩

/-! ## 2. Fits -/

/-- **A plain absorb fits** when its label and data are short, the item within `L` and it is not rekey-shaped. -/
theorem fits_ab (R : List UInt8 → Bool) (L : ℕ) (k : Option Dig) (l x : List UInt8) (hl : l.length < 2 ^ 64)
    (hx : x.length < 2 ^ 64) (hL : 48 + l.length + x.length ≤ L) (hR : R l = false ∨ x.length ≠ 32) :
    (NIt.std k (.absorb l x)).Fits R L := by
  refine ⟨⟨hl, hx⟩, hL, ?_⟩
  rintro ⟨h1, h2⟩
  rcases hR with h | h
  · rw [h] at h1
    exact Bool.false_ne_true h1
  · exact h h2

theorem shpBytes_len40 (s : Shp) : s.bytes.length = 40 := by
  unfold Shp.bytes
  simp only [List.length_append, length_le64]

variable (R : List UInt8 → Bool) (L : ℕ) (hR : RmPins R) (hL : 256 ≤ L) (k : Option Dig)

include hR hL in
/-- **The tower plan's three absorbs fit.** -/
theorem ctx_fits (Gm : LaterGeo) (parent : Dig) :
    ∀ t ∈ opItems 0 (ctxOps Gm parent), (NIt.std k t).Fits R L := by
  intro t ht
  have e : opItems 0 (ctxOps Gm parent) = [.absorb (ascii "b6b-tower-parent") parent.toList,
      .absorb (ascii "b6b-tower-w3-geometry") Gm.w3.bytes, .absorb (ascii "b6b-tower-w4-geometry") Gm.w4.bytes] :=
    rfl
  have l1 : (ascii "b6b-tower-parent").length = 16 := by decide +kernel
  have l2 : (ascii "b6b-tower-w3-geometry").length = 21 := by decide +kernel
  have l3 : (ascii "b6b-tower-w4-geometry").length = 21 := by decide +kernel
  rw [e] at ht
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · refine fits_ab R L k _ _ (by rw [l1]; decide) (by rw [List.Vector.toList_length]; decide) ?_ (Or.inl hR.parent)
    rw [l1, List.Vector.toList_length]
    omega
  · refine fits_ab R L k _ _ (by rw [l2]; decide) (by rw [shpBytes_len40]; decide) ?_
      (Or.inr (by rw [shpBytes_len40]; decide))
    rw [l2, shpBytes_len40]
    omega
  · refine fits_ab R L k _ _ (by rw [l3]; decide) (by rw [shpBytes_len40]; decide) ?_
      (Or.inr (by rw [shpBytes_len40]; decide))
    rw [l3, shpBytes_len40]
    omega

include hR hL in
/-- **The outer anchor's three absorbs fit.** -/
theorem anchor_fits (key : Dig) (t : Tr) :
    ∀ it ∈ opItems 0 (anchorOps key t), (NIt.std k it).Fits R L := by
  intro it hit
  have e : opItems 0 (anchorOps key t) = [.absorb (ascii "b6b-outer-profile-key") key.toList,
      .absorb (ascii "b6b-outer-state") t.state.toList, .absorb (ascii "b6b-outer-counter") (le64 t.counter)] :=
    rfl
  have l1 : (ascii "b6b-outer-profile-key").length = 21 := by decide +kernel
  have l2 : (ascii "b6b-outer-state").length = 15 := by decide +kernel
  have l3 : (ascii "b6b-outer-counter").length = 17 := by decide +kernel
  rw [e] at hit
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hit
  rcases hit with rfl | rfl | rfl
  · refine fits_ab R L k _ _ (by rw [l1]; decide) (by rw [List.Vector.toList_length]; decide) ?_ (Or.inl hR.key)
    rw [l1, List.Vector.toList_length]
    omega
  · refine fits_ab R L k _ _ (by rw [l2]; decide) (by rw [List.Vector.toList_length]; decide) ?_ (Or.inl hR.state)
    rw [l2, List.Vector.toList_length]
    omega
  · refine fits_ab R L k _ _ (by rw [l3]; decide) (by rw [length_le64]; decide) ?_
      (Or.inr (by rw [length_le64]; decide))
    rw [l3, length_le64]
    omega

include hR hL in
/-- **The rung's parent absorb fits.** -/
theorem parent_fits (cx : Dig) : (NIt.std k (.absorb (ascii "b6b-native-rung-parent") cx.toList)).Fits R L := by
  have l1 : (ascii "b6b-native-rung-parent").length = 22 := by decide +kernel
  refine fits_ab R L k _ _ (by rw [l1]; decide) (by rw [List.Vector.toList_length]; decide) ?_ (Or.inl hR.rung)
  rw [l1, List.Vector.toList_length]
  omega

/-! ## Non-vacuity -/

section NonVac

/-- **Witness**: under the empty predicate the parent absorb fits. -/
theorem fxPar_ok (cx : Dig) :
    (NIt.std none (.absorb (ascii "b6b-native-rung-parent") cx.toList)).Fits (fun _ => false) 256 :=
  parent_fits (fun _ => false) 256 rmPins_false le_rfl none cx

/-- **Failure fixture**: under the code's hand-off predicate `rekeyR` the parent absorb is rekey-shaped, so it does not
fit. -/
theorem fxPar_fail (cx : Dig) :
    ¬ (NIt.std none (.absorb (ascii "b6b-native-rung-parent") cx.toList)).Fits rekeyR 256 := by
  rintro ⟨-, -, h⟩
  refine h ⟨?_, ?_⟩
  · decide +kernel
  · exact List.Vector.toList_length cx

/-- The component's non-vacuity (gate convention): the empty predicate meets the pins and the parent absorb fits there;
under `rekeyR` it does not fit, so the pins are load-bearing. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Dig
  premises _ := RmPins (fun _ => false)
  honestAccepts cx := (NIt.std none (.absorb (ascii "b6b-native-rung-parent") cx.toList)).Fits (fun _ => false) 256
    ∧ ¬ (NIt.std none (.absorb (ascii "b6b-native-rung-parent") cx.toList)).Fits rekeyR 256

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨zeroDig, rmPins_false, fxPar_ok zeroDig, fxPar_fail zeroDig⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.RungFitJ
