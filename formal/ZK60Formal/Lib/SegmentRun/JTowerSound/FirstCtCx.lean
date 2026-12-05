/-
D102 step 7, lane J7 tower soundness, the first rung's split (option (a)), part (4), second piece: **the child's
statement is fixed once the bind's round is read** (a tool for piece (g), `FirstCtCarry.batCt_carry`'s `hrun`).

`JFirst.childX hdr` reads only the header's first `a₁` entries (the bind's statement and the whole-step check) and the
bind reader `cRd J.R₁ J.W` from `a₁` on (its draws). A round reader that has read all its rounds is frozen
(`ExecComposeFS.foldl_cRdStep_frozen`), so appending entries to a header whose bind round is already read changes
nothing:

* `cRd_append_frozen` (generic): a reader that has read its `n` rounds on `X` reads the same on `X ++ Y`;
* **`childX_append`**: `J.childX (hdr ++ Y) = J.childX hdr` when `a₁ ≤ |hdr|` and the bind reader has read its rounds
  on `hdr.drop a₁`;
* **`childX_prefix`**: the same for `hdr₁ <+: hdr₂`.

At assembly: `hrd_jB` gives `stM = childX τB` (the bind window's reading on the run root); `batCt_carry` asks for
`stM = childX (τN.take J.a₂)` (the nest chain's prefix). With `τB <+: τN.take J.a₂` (both readings start at the block
transcript's start query; the bind window's heads are a prefix of the nest heads) and the bind's round read on `τB`,
`childX_prefix` gives the equation. Named premises only; no probability bound.

Witness (`nonVacuity`): a reader with no rounds is frozen at the start, so `cRd_append_frozen` applies at the empty
header (`fxFrozen`); failure fixture `fxNotFrozen`: a one-round reader that has read nothing on `[]` reads a round
once a squeeze is appended, so the "rounds read" premise is load-bearing.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JTowerSound.FirstCtCarry

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JTowerSound.FirstCtCx

open ZK60 ZK60.Sound ZK60.Exec
open ZK60.Lib.SegmentRun.JTower (JFirst)

section Gen

variable {D : Type}

/-- **A reader that has read its rounds is frozen under appending.** -/
theorem cRd_append_frozen (R : Rounds) (W : UInt64 → ℕ) (X Y : List (TItem × D)) {ptr : List (List UInt8 × List D)}
    {pm : Option (List UInt8)} {ds : List D} (hX : cRd R W X = some (ptr, pm, ds)) (hn : R.n ≤ ptr.length) :
    cRd R W (X ++ Y) = some (ptr, pm, ds) := by
  unfold cRd at hX ⊢
  rw [List.foldl_append, hX]
  exact foldl_cRdStep_frozen R W hn Y

end Gen

section Child

variable {F μ ν Qc M₁ M₂ Sx Q : Type} [Field F] [Fintype F] [DecidableEq F] [Fintype μ] [Fintype Qc]

/-- **THE CHILD'S STATEMENT IS FIXED ONCE THE BIND'S ROUND IS READ** (appending). -/
theorem childX_append (J : JFirst F μ ν Qc M₁ M₂ Sx Q) (hdr Y : List (TItem × Dig)) (hla : J.a₁ ≤ hdr.length)
    {ptr : List (List UInt8 × List Dig)} {pm : Option (List UInt8)} {ds : List Dig}
    (hc : cRd J.R₁ J.W (hdr.drop J.a₁) = some (ptr, pm, ds)) (hn : J.R₁.n ≤ ptr.length) :
    J.childX (hdr ++ Y) = J.childX hdr := by
  have h1 : (hdr ++ Y).take J.a₁ = hdr.take J.a₁ := List.take_append_of_le_length hla
  have h2 : (hdr ++ Y).drop J.a₁ = hdr.drop J.a₁ ++ Y := List.drop_append_of_le_length hla
  unfold JFirst.childX JFirst.bindDraws
  rw [h1, h2, cRd_append_frozen J.R₁ J.W _ Y hc hn, hc]

/-- **The child's statement on a longer header** (prefix form of `childX_append`). -/
theorem childX_prefix (J : JFirst F μ ν Qc M₁ M₂ Sx Q) {hdr₁ hdr₂ : List (TItem × Dig)} (hp : hdr₁ <+: hdr₂)
    (hla : J.a₁ ≤ hdr₁.length) {ptr : List (List UInt8 × List Dig)} {pm : Option (List UInt8)} {ds : List Dig}
    (hc : cRd J.R₁ J.W (hdr₁.drop J.a₁) = some (ptr, pm, ds)) (hn : J.R₁.n ≤ ptr.length) :
    J.childX hdr₂ = J.childX hdr₁ := by
  obtain ⟨Y, rfl⟩ := hp
  exact childX_append J hdr₁ Y hla hc hn

end Child

/-! ## Fixtures -/

section NonVac

/-- A reader with no rounds. -/
def fxR0 : Rounds := ⟨0, fun _ => 1, fun _ => false, fun _ => []⟩

/-- A one-round reader of width `1` with no message. -/
def fxR1 : Rounds := ⟨1, fun _ => 1, fun _ => false, fun _ => []⟩

/-- **Witness**: the no-round reader is frozen at the empty header, so `cRd_append_frozen` applies (its premises hold
jointly at `X = []`). -/
theorem fxFrozen (Y : List (TItem × Fin 2)) : cRd fxR0 (fun _ => 1) ([] ++ Y) = some ([], none, []) :=
  cRd_append_frozen fxR0 (fun _ => 1) [] Y rfl (le_refl 0)

/-- **Failure fixture**: a one-round reader that has read nothing on `[]` reads a round once a squeeze is appended,
so the reading is NOT frozen without the "rounds read" premise. -/
theorem fxNotFrozen :
    cRd fxR1 (fun _ => 1) ([] ++ [(TItem.squeeze 0, (0 : Fin 2))]) ≠ cRd fxR1 (fun _ => 1) [] := by
  decide

/-- The component's non-vacuity (gate convention, module header): `fxFrozen`; failure fixture `fxNotFrozen`. No
probability bound. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := cRd fxR1 (fun _ => 1) ([] ++ [(TItem.squeeze 0, (0 : Fin 2))]) ≠ cRd fxR1 (fun _ => 1) []
  honestAccepts _ := cRd fxR0 (fun _ => 1) ([] ++ ([] : List (TItem × Fin 2))) = some ([], none, [])

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), fxNotFrozen, fxFrozen []⟩

end NonVac

end ZK60.Lib.SegmentRun.JTowerSound.FirstCtCx
