/-
D102 step 7, lane J7 tower soundness, answer to closure B's request for a fixed block marker on the tower chains
(the ruling on FINDING 15, item (3)): **no fixed marker exists when two blocks' tower heads can coincide**.

Closure B asked for `mkT : Fin blocks → List E → Prop` with
* `MkTDisj`: `k ≠ k' → mkT k its → ¬ mkT k' its`, and
* `MkTCov hdT items s`: for every output `o`, every split `hdT k o = pre ++ it :: post` with `s ≤ |pre.flatMap items|`
  gives `mkT k (pre.flatMap items)`.

Both quantify over a FIXED predicate on item lists. If two blocks' heads coincide on some pair of outputs past the entry
start, the same item list must then satisfy `mkT k` and `mkT k'`, so the two conditions contradict each other:

* **`mkT_none`**: `hdT k o = hdT k' o'` with `k ≠ k'` and one split of it past `s` excludes every such `mkT`;
* **`mkT_none_unif`**: the same for BLOCK-UNIFORM heads, `hdT k o = g (sel k o)` (one head function `g` of the block's
  own data `sel k o`), as soon as two blocks' data agree on some pair of outputs.

At J the tower chain of block `k` has the shared root `(some kOpen, startMsg firstOpeningProfile)`; its items are the
parent absorb (`b6b-native-rung-parent`, the plan's last digest: an oracle answer), the geometry absorbs of the one
first-rung shape, the fold shape, the A / H roots, the batched target and mask sum (read off the bind's draws), `ε`,
the fold rounds, the W2 root, the positions, the old columns and the BAT; every label is a constant and no item
absorbs the block index (`B6bFirstExec.firstT0`, `firstStartT`, `blockT3`; the run model's first rung
`BridgeH.Base.FirstOC` is one value for every block). So J's tower heads are block-uniform in the sense of
`mkT_none_unif`, and the restriction closure B asked for is not expressible as a fixed range.

No probability bound. Witness (`nonVacuity`): heads that carry the block in their first item (`fxHdK`) have a marker
(`fxMkT_ok`: `MkTDisj` and `MkTCov` at `s = 1`); failure fixture `fxMkT_none`: block-uniform heads (`fxHdU`) have none.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false

namespace ZK60.Lib.SegmentRun.JTowerSound.CtMark

/-! ## 1. Closure B's two conditions and why they cannot both hold -/

section Gen

variable {B O It E : Type}

/-- **Disjointness** of a block marker on item lists. -/
def MkTDisj (mkT : B → List E → Prop) : Prop :=
  ∀ k k', k ≠ k' → ∀ its, mkT k its → ¬ mkT k' its

/-- **Coverage** of a block marker: every split of block `k`'s heads past the entry start `s` is marked `k`. -/
def MkTCov (hdT : B → O → List It) (items : It → List E) (s : Nat) (mkT : B → List E → Prop) : Prop :=
  ∀ k o pre it post, hdT k o = pre ++ it :: post → s ≤ (pre.flatMap items).length → mkT k (pre.flatMap items)

/-- **No fixed marker when two blocks' heads coincide** past the entry start. -/
theorem mkT_none (hdT : B → O → List It) (items : It → List E) (s : Nat) {k k' : B} (hk : k ≠ k') {o o' : O}
    (he : hdT k o = hdT k' o') {pre : List It} {it : It} {post : List It} (hsp : hdT k o = pre ++ it :: post)
    (hs : s ≤ (pre.flatMap items).length) (mkT : B → List E → Prop) :
    ¬ (MkTDisj mkT ∧ MkTCov hdT items s mkT) := by
  rintro ⟨hD, hC⟩
  exact hD k k' hk _ (hC k o pre it post hsp hs) (hC k' o' pre it post (he.symm.trans hsp) hs)

/-- **No fixed marker for block-uniform heads** (`hdT k o = g (sel k o)`) once two blocks' data agree. -/
theorem mkT_none_unif {D : Type} (g : D → List It) (sel : B → O → D) (hdT : B → O → List It)
    (hu : ∀ k o, hdT k o = g (sel k o)) (items : It → List E) (s : Nat) {k k' : B} (hk : k ≠ k') {o o' : O}
    (hsel : sel k o = sel k' o') {pre : List It} {it : It} {post : List It} (hsp : g (sel k o) = pre ++ it :: post)
    (hs : s ≤ (pre.flatMap items).length) (mkT : B → List E → Prop) :
    ¬ (MkTDisj mkT ∧ MkTCov hdT items s mkT) :=
  mkT_none hdT items s hk (by rw [hu, hu, hsel]) ((hu k o).trans hsp) hs mkT

end Gen

/-! ## 2. Fixtures -/

section Fx

/-- Heads carrying the block in their first item. -/
def fxHdK (k : Bool) (_ : Unit) : List (List Bool) := [[k], [k]]

/-- Block-uniform heads. -/
def fxHdU (_ : Bool) (_ : Unit) : List (List Bool) := [[true], [true]]

/-- The marker read off the first entry. -/
def fxMkT (k : Bool) (its : List Bool) : Prop := its.head? = some k

/-- **The block-carrying heads have a marker** at entry start `1`. -/
theorem fxMkT_ok : MkTDisj fxMkT ∧ MkTCov fxHdK (fun x => x) 1 fxMkT := by
  refine ⟨fun k k' hk its h1 h2 => hk ?_, ?_⟩
  · unfold fxMkT at h1 h2
    rw [h1] at h2
    exact Option.some.inj h2
  · intro k o pre it post hsp hs
    rcases pre with _ | ⟨a, _ | ⟨b, pre⟩⟩
    · simp at hs
    · simp only [fxHdK, List.cons_append, List.nil_append, List.cons.injEq] at hsp
      rw [← hsp.1]
      rfl
    · simp only [fxHdK, List.cons_append, List.cons.injEq] at hsp
      exact absurd hsp.2.2 (by simp)

/-- **Failure fixture: block-uniform heads have no marker** (`mkT_none_unif`). -/
theorem fxMkT_none : ∀ mkT : Bool → List Bool → Prop, ¬ (MkTDisj mkT ∧ MkTCov fxHdU (fun x => x) 1 mkT) :=
  fun mkT => mkT_none_unif (fun (_ : Unit) => [[true], [true]]) (fun _ _ => ()) fxHdU (fun _ _ => rfl)
    (fun x => x) 1 (k := false) (k' := true) Bool.false_ne_true (o := ()) (o' := ()) rfl
    (pre := [[true]]) (it := [true]) (post := []) rfl (by decide) mkT

end Fx

section NonVac

/-- Gate convention: the marker exists for block-carrying heads and not for block-uniform ones. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := MkTDisj fxMkT ∧ MkTCov fxHdK (fun x => x) 1 fxMkT
  honestAccepts _ := ∀ mkT : Bool → List Bool → Prop, ¬ (MkTDisj mkT ∧ MkTCov fxHdU (fun x => x) 1 mkT)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), fxMkT_ok, fxMkT_none⟩

end NonVac

end ZK60.Lib.SegmentRun.JTowerSound.CtMark
