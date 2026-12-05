/-
D102 step 7, lane J7 tower soundness, bridge B4 (D63, profile J `w16b6j-dev-v1`), record item 3 (a): **segmented head
programs**, the form of J's verifier head program `hfJ` for `nxtJ := nxtOf S hfJ` (`NxtDet.lean`).

J's first-rung verifier emits its transcript heads in SEGMENTS: most segments are read off the prover's output alone
(the header through `M`, the bind's absorbs and draw run, the hand-offs with the `prev` digests the wrapper prover
queried, `firstT0`, the rounds' messages, the BAT label and run); a few read digests ALREADY ON THE CHAIN (the batched
target `tgt` from the bind's draws; `blockT3`'s absorbs from the positions' squeezes). A segment is therefore a pair
`(k, f)`: it reads the first `k` chain entries and emits `f` of them. Such a program is prefix-stable whenever each
segment reads only entries that the segments before it have already put on the chain, so `adaptHeads_of_stable`
applies with no per-head argument:

* `HSeg`, **`segProg`** (the program: every segment applied to the chain cut at its read length), **`segHeads`** (the
  heads it emits under an oracle, each segment reading the chain of the heads before it), **`SegOK`** (each segment's
  read length is within the items of the heads before it);
* `segHeads_ext`, **`chainTake_pre`** (a chain cut within a head prefix's items is that prefix's chain cut);
* **`segProg_stable`**: the program is prefix-stable on `segHeads` (`segProg_stable_gen`, any prefix of fixed heads);
* **`adaptHeads_seg`**: the adaptive heads of `nxtOf S (segProg ∘ segs)` ARE `segHeads` (at most `n` of them).

No probability bound. Witness `nonVacuity`: a two-segment program on `Adapt.lean`'s chain whose second segment reads
the first digest has adaptive heads `[true, false]`; a segment reading past the heads before it violates `SegOK`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JTowerSound.NxtDet
import ZK60Formal.FSPathWide

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JTower

open ZK60.Sound

section HeadSeg

variable {It Q D α : Type} (C : ChainEnc It Q D) (S : Steps It)

/-- **A segment of a head program**: it reads the first `k` chain entries and emits `f` of them. -/
abbrev HSeg (It D : Type) := ℕ × (List (It × D) → List It)

/-- **The segmented head program**: each segment applied to the chain cut at its read length. -/
def segProg (ss : List (HSeg It D)) (τ : List (It × D)) : List It :=
  ss.flatMap (fun s => s.2 (τ.take s.1))

/-- **The heads a segmented program emits** under the oracle `H`, after the fixed heads `pre`: each segment reads the
chain of the heads before it. -/
def segHeads (H : Q → D) : List (HSeg It D) → List It → List It
  | [], pre => pre
  | s :: ss, pre => segHeads H ss (pre ++ s.2 ((C.chainFrom H [] (pre.flatMap S.items)).take s.1))

/-- **Each segment reads only entries already on the chain**: its read length is within the items of the heads
before it. -/
def SegOK (H : Q → D) : List (HSeg It D) → List It → Prop
  | [], _ => True
  | s :: ss, pre => s.1 ≤ (pre.flatMap S.items).length
      ∧ SegOK H ss (pre ++ s.2 ((C.chainFrom H [] (pre.flatMap S.items)).take s.1))

/-- The emitted heads extend the fixed heads. -/
theorem segHeads_ext (H : Q → D) : ∀ (ss : List (HSeg It D)) (pre : List It), ∃ r, segHeads C S H ss pre = pre ++ r
  | [], pre => ⟨[], by rw [segHeads, List.append_nil]⟩
  | s :: ss, pre => by
    obtain ⟨r, hr⟩ := segHeads_ext H ss (pre ++ s.2 ((C.chainFrom H [] (pre.flatMap S.items)).take s.1))
    exact ⟨s.2 ((C.chainFrom H [] (pre.flatMap S.items)).take s.1) ++ r, by rw [segHeads, hr, List.append_assoc]⟩

/-- **A chain cut within a head prefix's items is that prefix's chain cut.** -/
theorem chainTake_pre (H : Q → D) (pre r : List It) (k : ℕ) (hk : k ≤ (pre.flatMap S.items).length) :
    (C.chainFrom H [] ((pre ++ r).flatMap S.items)).take k = (C.chainFrom H [] (pre.flatMap S.items)).take k := by
  rw [List.flatMap_append, C.chainFrom_take H _ k (by rw [List.length_append]; omega),
    C.chainFrom_take H _ k hk, List.take_append_of_le_length hk]

/-- **Prefix stability after fixed heads**: on the chain of the first `i ≥ |pre|` emitted heads, the fixed heads
followed by the program agree with the emitted heads on their first `i + 1`. -/
theorem segProg_stable_gen (H : Q → D) : ∀ (ss : List (HSeg It D)) (pre : List It), SegOK C S H ss pre →
    ∀ i, pre.length ≤ i → i ≤ (segHeads C S H ss pre).length →
      (pre ++ segProg ss (C.chainFrom H [] (((segHeads C S H ss pre).take i).flatMap S.items))).take (i + 1)
        = (segHeads C S H ss pre).take (i + 1)
  | [], pre, _, i, hi, hi' => by
    rw [segHeads] at hi' ⊢
    rw [show i = pre.length by omega]
    simp [segProg]
  | s :: ss, pre, hok, i, hi, hi' => by
    obtain ⟨hk, hok'⟩ := hok
    set h₁ := s.2 ((C.chainFrom H [] (pre.flatMap S.items)).take s.1) with hh₁
    have hseg : segHeads C S H (s :: ss) pre = segHeads C S H ss (pre ++ h₁) := rfl
    rw [hseg] at hi' ⊢
    obtain ⟨r, hr⟩ := segHeads_ext C S H ss (pre ++ h₁)
    -- the chain of the first `i` heads starts with `pre`'s
    have hpre : (segHeads C S H ss (pre ++ h₁)).take i = pre ++ ((h₁ ++ r).take (i - pre.length)) := by
      rw [hr, List.append_assoc, List.take_append, List.take_of_length_le hi]
    have hread : (C.chainFrom H [] (((segHeads C S H ss (pre ++ h₁)).take i).flatMap S.items)).take s.1
        = (C.chainFrom H [] (pre.flatMap S.items)).take s.1 := by
      rw [hpre]
      exact chainTake_pre C S H pre _ s.1 hk
    have hprog : pre ++ segProg (s :: ss) (C.chainFrom H [] (((segHeads C S H ss (pre ++ h₁)).take i).flatMap S.items))
        = (pre ++ h₁) ++ segProg ss (C.chainFrom H [] (((segHeads C S H ss (pre ++ h₁)).take i).flatMap S.items)) := by
      unfold segProg
      rw [List.flatMap_cons, hread, ← hh₁, List.append_assoc]
    rw [hprog]
    rcases Nat.lt_or_ge i (pre ++ h₁).length with hlt | hge
    · have h1 : i + 1 ≤ (pre ++ h₁).length := hlt
      rw [List.take_append_of_le_length h1, hr, List.take_append_of_le_length h1]
    · exact segProg_stable_gen H ss (pre ++ h₁) hok' i hge hi'

/-- **The segmented program is prefix-stable on its emitted heads.** -/
theorem segProg_stable (H : Q → D) (ss : List (HSeg It D)) (hok : SegOK C S H ss []) :
    ∀ i, i ≤ (segHeads C S H ss []).length →
      (segProg ss (C.chainFrom H [] (((segHeads C S H ss []).take i).flatMap S.items))).take (i + 1)
        = (segHeads C S H ss []).take (i + 1) := fun i hi => by
  simpa using segProg_stable_gen C S H ss [] hok i (Nat.zero_le i) hi

/-- **The adaptive heads of a segmented head program are its emitted heads** (at most `n` of them, every segment
reading only entries already on the chain). -/
theorem adaptHeads_seg (H : Q → D) (segs : α → List (HSeg It D)) (o : α) (n : ℕ)
    (hl : (segHeads C S H (segs o) []).length ≤ n) (hok : SegOK C S H (segs o) []) :
    adaptHeads C S H (nxtOf S (fun o τ => segProg (segs o) τ)) o n [] = segHeads C S H (segs o) [] :=
  adaptHeads_of_stable C S H (fun o τ => segProg (segs o) τ) o _ n hl (segProg_stable C S H (segs o) hok)

end HeadSeg

end ZK60.Lib.SegmentRun.JTower

namespace ZK60.Lib.SegmentRun.JTowerSound.HeadSeg

open ZK60.Sound ZK60.Lib.SegmentRun.JTower ZK60.Lib.SegmentRun.JTowerSound.Adapt

/-- The fixture's segments: the head `true` (reads nothing), then one head equal to the first chain entry's digest
(reads one entry: J's `tgt` reads the bind's draws the same way). -/
def nvSegs : List (HSeg Bool Bool) :=
  [(0, fun _ => [true]), (1, fun τ => τ.map Prod.snd)]

/-- The component's non-vacuity (gate convention): on `Adapt.lean`'s chain (one item per step) under the all-`false`
oracle, `nvSegs` meets `SegOK`, emits `[true, false]` (its second head is the first digest), and the adaptive heads of
its program at `n = 3` are those; the same second segment placed FIRST reads an entry not yet on the chain and violates
`SegOK`. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := SegOK nvC nvS (fun _ => false) nvSegs []
  honestAccepts _ := segHeads nvC nvS (fun _ => false) nvSegs [] = [true, false]
    ∧ adaptHeads nvC nvS (fun _ => false) (nxtOf nvS (fun (_ : Unit) τ => segProg nvSegs τ)) () 3 [] = [true, false]
    ∧ ¬ SegOK nvC nvS (fun _ => false) [(1, fun τ => τ.map Prod.snd), (0, fun _ => [true])] []

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  have hok : SegOK nvC nvS (fun _ => false) nvSegs [] := ⟨Nat.zero_le _, by decide, trivial⟩
  have he : segHeads nvC nvS (fun _ => false) nvSegs [] = [true, false] := by decide
  refine ⟨(), hok, he, ?_, fun h => absurd h.1 (by decide)⟩
  rw [← he]
  exact adaptHeads_seg nvC nvS (fun _ => false) (fun (_ : Unit) => nvSegs) () 3 (by rw [he]; decide) hok

end ZK60.Lib.SegmentRun.JTowerSound.HeadSeg
