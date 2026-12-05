/-
D102 step 7, lane J7 later rungs (bridge B7; D63, profile J `w16b6j-dev-v1`), piece L26: **the step-family stability
`hfam` of the later rungs' hand-off schedule, reduced to its members**, and the members' state congruences (the
log readers enter each member only through named values).

`LaterKWin.lK_stabF` takes `hfam : JFamEq C toTFK stepsF s (fun P X => allSt Wf (handL Wf (cs P)) X)`: the combined
state of the hand-off schedule at the log `P` is frozen on the step family. The schedule's members read the log only
through their log readers (`Vn`, `un`, `Dn`, `Mn`, the W2 data `dat`), so the freezing is a member-by-member fact.

**What is proved.**
* `lf_allSt_cons`; **`LMemEq`** (two members read the same at a chain: same window, same `rdAlive`, same start claim);
  `lf_relOf_congr`; **`lf_handL_congr`** (members pairwise `LMemEq` at a chain give the same combined state of the
  hand-off schedules); **`lf_fam`** (`hfam` from members pairwise `LMemEq` on the step family);
* **`lMemEq_of_St`** (`LMemEq` from the members' states agreeing at the header on the rounds the reader reads, and at
  the start);
* the members' state congruences, each in the values the member reads: **`lf_rungSt_congr`** (a rung's rounds read
  the statement's rung and data and the W-message `y` only: `rungSt` at `withY g`/`withY g'`), `lf_rungCSub_St`
  (`rungCSub`'s state is `rungSt` at the code reading's `withY`), **`lf_lbaseSt_congr`** (BASE reads the mask row
  only after round 0: at the start only `Good` of `d₀`, `T`), `lf_lbaseCSub_St`, **`lf_tail_congr`**,
  **`lf_tailE_congr`** (the BAT tail and BASE's positions tail read their head's state only on the rounds the head's
  reader reads in the header).
No premise carries a conclusion: `lf_fam`'s `hmem` is the member-wise form of `hfam` itself, the congruences' premises
are equalities of the values read.

Witness (`nonVacuity`): the reflexive member relation at the empty chain for a zero-round member `lfT` (state
`True`) holds, and the hand-off schedule `[lfT]` is alive there; failure fixture `lf_fail`: the member `lfF` (state
`False`, same window and rounds) makes the schedule dead at the same chain, so the members' agreement is needed.
No probability bound.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JTowerSound.LaterKWin

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JTowerSound.LaterFam

open ZK60.Sound
open ZK60.Exec
open ZK60.B6b
open ZK60.Lib.SegmentRun.JTower
open ZK60.Lib.SegmentRun.JTowerSound.LaterWin
open scoped ENNReal

/-! ## 1. The hand-off schedule's combined state, member by member -/

section Hand

variable {D : Type} (W : UInt64 → ℕ)

theorem lf_allSt_cons (c : CSub D) (cs : List (CSub D)) (τ : List (TItem × D)) :
    allSt W (c :: cs) τ ↔ subSt W c τ ∧ allSt W cs τ := by
  constructor
  · intro h
    exact ⟨h 0 c rfl, fun k c' hc => h (k + 1) c' hc⟩
  · rintro ⟨h0, h1⟩ k c' hc
    rcases k with _ | k
    · rw [List.getElem?_cons_zero, Option.some.injEq] at hc
      subst hc
      exact h0
    · exact h1 k c' hc

/-- **Two members read the same at the chain `τ`**: the same window, the same `rdAlive`, the same start claim. -/
structure LMemEq (τ : List (TItem × D)) (c c' : CSub D) : Prop where
  a_eq : c.a = c'.a
  al : rdAlive W c τ ↔ rdAlive W c' τ
  st0 : c.St (τ.take c.a) [] ↔ c'.St (τ.take c'.a) []

theorem lf_relOf_congr (τ : List (TItem × D)) {cs cs' : List (CSub D)} (h : List.Forall₂ (LMemEq W τ) cs cs') :
    relOf W cs τ ↔ relOf W cs' τ := by
  cases h with
  | nil => exact Iff.rfl
  | @cons c c' _ _ hc _ =>
    show handRel W c.a c.St τ ↔ handRel W c'.a c'.St τ
    unfold handRel
    rw [← hc.a_eq]
    refine and_congr Iff.rfl (and_congr Iff.rfl (not_congr ?_))
    have h := hc.st0
    rw [← hc.a_eq] at h
    exact h

/-- **Members pairwise read the same at `τ`: the hand-off schedules' combined states agree at `τ`.** -/
theorem lf_handL_congr (τ : List (TItem × D)) {cs cs' : List (CSub D)} (h : List.Forall₂ (LMemEq W τ) cs cs') :
    allSt W (handL W cs) τ ↔ allSt W (handL W cs') τ := by
  induction h with
  | nil => exact Iff.rfl
  | @cons c c' cs cs' hc ht ih =>
    rw [handL, handL, lf_allSt_cons, lf_allSt_cons, ih]
    refine and_congr ?_ Iff.rfl
    show (τ.length < c.a ∨ rdAlive W c τ ∨ relOf W cs τ) ↔ (τ.length < c'.a ∨ rdAlive W c' τ ∨ relOf W cs' τ)
    rw [hc.a_eq]
    exact or_congr Iff.rfl (or_congr hc.al (lf_relOf_congr W τ ht))

/-- **`hfam` of `LaterKWin.lK_stabF` from the members**: at two logs of the step family's premises, the schedule's
members pairwise read the same on every reading of the family. -/
theorem lf_fam [Fintype D] [Nonempty D] [DecidableEq D] {It' Q : Type} (C : ChainEnc It' Q D) (toT : It' → TItem)
    (S : Steps It') (s : ℕ) (cs : List (Q × D) → List (CSub D))
    (hmem : ∀ (H : Q → D) (P P' : List (Q × D)) (τ : List (It' × D)) (qs : List Q), C.Chain H τ qs →
      s ≤ τ.length → (∀ y ∈ qs, y ∈ P.map Prod.fst) → P <+: P' → (∀ e ∈ P', e.2 = H e.1) →
        ∀ L, JFam toT S τ L → List.Forall₂ (LMemEq W L) (cs P) (cs P')) :
    JFamEq C toT S s (fun P X => allSt W (handL W (cs P)) X) :=
  fun H P P' τ qs hc hs hq hpre hans L hL =>
    propext (lf_handL_congr W L (hmem H P P' τ qs hc hs hq hpre hans L hL))

/-- **`LMemEq` from the states**: same window and rounds, and the states agree at the header on the rounds the
reader reads from the window on (and at the start). -/
theorem lMemEq_of_St (τ : List (TItem × D)) (c c' : CSub D) (ha : c.a = c'.a) (hR : c.R = c'.R)
    (hS : ∀ ptr, (ptr = [] ∨ ∃ pm ds, cRd c.R W (τ.drop c.a) = some (ptr, pm, ds)) →
      (c.St (τ.take c.a) ptr ↔ c'.St (τ.take c.a) ptr)) : LMemEq W τ c c' := by
  refine ⟨ha, ?_, ?_⟩
  · unfold rdAlive
    rw [← ha, ← hR]
    refine and_congr Iff.rfl ?_
    rcases h : cRd c.R W (τ.drop c.a) with _ | ⟨ptr, pm, ds⟩
    · exact Iff.rfl
    · exact hS ptr (Or.inr ⟨pm, ds, h⟩)
  · rw [← ha]
    exact hS [] (Or.inl rfl)

end Hand

/-! ## 2. The members' states read named values only -/

section Rung

variable {E ι μ ν R Msg M D Sx : Type} [Field E] [Fintype ι] [Fintype R]

/-- **A rung's state reads the statement's rung, its data and the W-message `y` only.** -/
theorem lf_rungSt_congr (Rd : RungRd E ι ν Msg M D) (g g' : M → ν → E) (G G' : Sx → LaterRung E ι μ ν R Msg)
    (dat dat' : Sx → RungData E ι R) (x : Sx) (τ : List (M × List D)) (hG : G x = G' x) (hd : dat x = dat' x)
    (hy : (Rd.withY g).y τ = (Rd.withY g').y τ) :
    rungSt (Rd.withY g) G dat x τ ↔ rungSt (Rd.withY g') G' dat' x τ := by
  unfold rungSt
  rw [hG, hd, hy]
  exact Iff.rfl

end Rung

section RungCode

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- **`rungCSub`'s state is `rungSt` at the code reading with its W-message reader** (`withY`). -/
theorem lf_rungCSub_St {μ ν R Msg M Sx : Type} [Fintype R] (p : ℕ) (eF : ZMod p × ZMod p ≃ F) (h k t m2 : ℕ)
    (hnQ : t ≤ m2 * 4) (gM : M → F) (gR : M → Msg) (gY : M → ν → F) (G : Sx → LaterRung F (Fin (2 ^ h)) μ ν R Msg)
    (dat : Sx → RungData F (Fin (2 ^ h)) R) (B dg e : ℕ) (a : ℕ) (hasMsg : ℕ → Bool) (lab : ℕ → List UInt8)
    (xOf : List (TItem × Dig) → Sx) (dec : List UInt8 → M) (rel : List (TItem × Dig) → Prop)
    (hdr : List (TItem × Dig)) (ptr : List (List UInt8 × List Dig)) :
    (rungCSub p eF h k t m2 hnQ gM gR gY G dat B dg e a hasMsg lab xOf dec rel).St hdr ptr
      ↔ rungSt ((rungRdCode p eF h k t m2 hnQ gM gR (fun _ => 0)).withY gY) G dat (xOf hdr)
        (ptr.map (fun q => (dec q.1, q.2.map halves))) :=
  Iff.rfl

end RungCode

section Base

variable {E ι μ M D Sx : Type} [Field E] [Fintype ι]

/-- **BASE's state reads the mask row only after round 0**: at the start only `Good` of the data row and target. -/
theorem lf_lbaseSt_congr (Rd : LBaseRd E ι μ M D) (H H' : Sx → BaseRung E ι μ) (dat dat' : Sx → LBaseData E ι) (x : Sx)
    (τ : List (M × List D)) (hH : H x = H' x) (hd : (dat x).d₀ = (dat' x).d₀) (hT : (dat x).T = (dat' x).T)
    (hm : τ ≠ [] → (dat x).m = (dat' x).m) :
    lbaseSt Rd H dat x τ ↔ lbaseSt Rd H' dat' x τ := by
  rcases τ with _ | ⟨e, τ⟩
  · rw [lbaseSt_nil, lbaseSt_nil, hH, hd, hT]
  · have hm' := hm (List.cons_ne_nil e τ)
    unfold lbaseSt
    rw [hH, hd, hT, hm']

end Base

section BaseCode

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {μ M Sx : Type} [Fintype μ]

/-- **`lbaseCSub`'s state is `lbaseSt` at the statement read off the header.** -/
theorem lf_lbaseCSub_St (p : ℕ) (eF : ZMod p × ZMod p ≃ F) (h t m2 : ℕ) (hnQ : t ≤ m2 * 4) (gMt : M → F)
    (gR : M → μ → F) (H : Sx → BaseRung F (Fin (2 ^ h)) μ) (dat : Sx → LBaseData F (Fin (2 ^ h))) (A e : ℕ)
    (a : ℕ) (hasMsg : ℕ → Bool) (lab : ℕ → List UInt8) (xOf : List (TItem × Dig) → Sx) (dec : List UInt8 → M)
    (rel : List (TItem × Dig) → Prop) (hdr : List (TItem × Dig)) (ptr : List (List UInt8 × List Dig)) :
    (lbaseCSub p eF h t m2 hnQ gMt gR H dat A e a hasMsg lab xOf dec rel).St hdr ptr
      ↔ lbaseSt (lbaseRdCode p eF h t m2 hnQ gMt gR) H dat (xOf hdr) (ptr.map (fun q => (dec q.1, q.2.map halves))) :=
  Iff.rfl

end BaseCode

section Tail

variable {D : Type} (W : UInt64 → ℕ)

/-- **The BAT tail reads its head's state only on the rounds the head's reader reads in the header.** -/
theorem lf_tail_congr (c c' : CSub D) (m a₃ : ℕ) (hm : ℕ → Bool) (lab : ℕ → List UInt8) (ha : c.a = c'.a)
    (hR : c.R = c'.R) (hdr : List (TItem × D)) (ρ : List (List UInt8 × List D))
    (h : ∀ ptr pm ds, cRd (headSub c m).R W (hdr.drop c.a) = some (ptr, pm, ds) → ptr.length = m →
      (c.St (hdr.take c.a) (ptr ++ ρ) ↔ c'.St (hdr.take c.a) (ptr ++ ρ))) :
    (tailSub W c m a₃ hm lab).St hdr ρ ↔ (tailSub W c' m a₃ hm lab).St hdr ρ := by
  show tailSt W c m hdr ρ ↔ tailSt W c' m hdr ρ
  unfold tailSt
  have hR' : (headSub c' m).R = (headSub c m).R := by
    show ({ c'.R with n := m } : Rounds) = { c.R with n := m }
    rw [hR]
  rw [hR', ← ha]
  refine and_congr Iff.rfl (exists_congr fun ptr => exists_congr fun pm => exists_congr fun ds => ?_)
  constructor
  · rintro ⟨hc, hl, hs⟩
    exact ⟨hc, hl, (h ptr pm ds hc hl).mp hs⟩
  · rintro ⟨hc, hl, hs⟩
    exact ⟨hc, hl, (h ptr pm ds hc hl).mpr hs⟩

/-- **BASE's positions tail (header-read message) reads its head's state only on the rounds the head's reader reads
in the header.** -/
theorem lf_tailE_congr (c c' : CSub D) (m a₃ : ℕ) (hm : ℕ → Bool) (lab : ℕ → List UInt8)
    (ext : List (TItem × D) → List UInt8 → List UInt8) (ha : c.a = c'.a) (hR : c.R = c'.R)
    (hdr : List (TItem × D)) (ρ : List (List UInt8 × List D))
    (h : ∀ ptr pm ds, cRd (headSub c m).R W (hdr.drop c.a) = some (ptr, pm, ds) → ptr.length = m →
      (c.St (hdr.take c.a) (ptr ++ ρ.map (fun r => (ext hdr r.1, r.2)))
        ↔ c'.St (hdr.take c.a) (ptr ++ ρ.map (fun r => (ext hdr r.1, r.2))))) :
    (tailSubE W c m a₃ hm lab ext).St hdr ρ ↔ (tailSubE W c' m a₃ hm lab ext).St hdr ρ := by
  show tailStE W c m ext hdr ρ ↔ tailStE W c' m ext hdr ρ
  unfold tailStE
  have hR' : (headSub c' m).R = (headSub c m).R := by
    show ({ c'.R with n := m } : Rounds) = { c.R with n := m }
    rw [hR]
  rw [hR', ← ha]
  refine and_congr Iff.rfl (exists_congr fun ptr => exists_congr fun pm => exists_congr fun ds => ?_)
  constructor
  · rintro ⟨hc, hl, hs⟩
    exact ⟨hc, hl, (h ptr pm ds hc hl).mp hs⟩
  · rintro ⟨hc, hl, hs⟩
    exact ⟨hc, hl, (h ptr pm ds hc hl).mpr hs⟩

end Tail

/-! ## 3. Fixtures -/

section NonVac

open ZK60.Lib.SegmentRun.JRunSoundClosure.WinCs (w1 wcR1 wcE1)

/-- A zero-window member whose state is `True`. -/
noncomputable def lfT : CSub (Fin 64) := ⟨0, wcR1, wcE1, fun _ _ => True, fun _ => False⟩

/-- The same member with state `False`. -/
noncomputable def lfF : CSub (Fin 64) := ⟨0, wcR1, wcE1, fun _ _ => False, fun _ => False⟩

theorem lf_memT : List.Forall₂ (LMemEq w1 ([] : List (TItem × Fin 64))) [lfT] [lfT] :=
  List.Forall₂.cons ⟨rfl, Iff.rfl, Iff.rfl⟩ List.Forall₂.nil

theorem lf_aliveT : allSt w1 (handL w1 [lfT]) ([] : List (TItem × Fin 64)) := by
  rw [handL, handL, lf_allSt_cons]
  exact ⟨Or.inr (Or.inl ⟨rfl, trivial⟩), fun k c hc => by simp at hc⟩

/-- **Failure fixture**: the member with state `False` (same window and rounds) makes the schedule dead at the empty
chain, so the combined state does read the members' states. -/
theorem lf_fail : ¬ allSt w1 (handL w1 [lfF]) ([] : List (TItem × Fin 64)) := by
  rw [handL, handL, lf_allSt_cons]
  rintro ⟨h, -⟩
  rcases h with h | h | h
  · exact absurd h (by decide)
  · exact h.2
  · exact h

/-- The component's non-vacuity (gate convention): at the empty chain the member relation holds for `[lfT]` against
itself, and `lf_handL_congr`'s schedule `[lfT]` is alive; failure fixture `lf_fail` (`[lfF]` is dead there). No
probability bound. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := List.Forall₂ (LMemEq w1 ([] : List (TItem × Fin 64))) [lfT] [lfT]
    ∧ ¬ allSt w1 (handL w1 [lfF]) ([] : List (TItem × Fin 64))
  honestAccepts _ := allSt w1 (handL w1 [lfT]) ([] : List (TItem × Fin 64))
    ∧ (allSt w1 (handL w1 [lfT]) ([] : List (TItem × Fin 64)) ↔ allSt w1 (handL w1 [lfT]) [])

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), ⟨lf_memT, lf_fail⟩, lf_aliveT, lf_handL_congr w1 [] lf_memT⟩

end NonVac

end ZK60.Lib.SegmentRun.JTowerSound.LaterFam
