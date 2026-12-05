/-
D102 step 7, lane J7 later rungs (bridge B7; D63, profile J `w16b6j-dev-v1`), piece L27: **what a reading of the
step family shows**, the family-side half of `hfam` (`LaterFam.lf_fam`) on the forest read with keys.

`FirstFS.JFam toTFK stepsF τ L`: `L` is a prefix of the logged chain's keyed reading `τ'`, or of `τ'` and one more
step's entries. On the forest a step is ONE absorb or a squeeze run, and its continuation past its width keeps the
kind (`contN` returns an absorb item itself, a squeeze's next counter): so the extra entries are all absorbs or all
squeezes. A scheduled reader never completes a round on an absorb, so every round a reader has completed on `L` has
its message among `τ'`'s absorbs, i.e. among the logged chain's: the cut readers' roots are logged.

**What is proved.**
* **`lf_cRd_absorbs`**: absorbs appended to a reader's entries do not change the rounds it has read;
* `lf_zip_mem`, **`lf_ents_kind`** (a forest step's entries, at any number of digests, are all absorbs or all
  squeezes);
* **`lf_fam_shape`** (a family reading is `τ'.take j ++ ext` with `ext = []`, or `j = |τ|` and `ext` all absorbs or
  all squeezes);
* **`lf_fam_msg`** (on a family reading, from ANY window `a`, every round message a reader has read is an absorb of
  `τ'` under the round's label: the premise the cut readers' freezing needs);
* **`lf_fam_take`** (the first `n ≤ |τ|` entries of a family reading are a prefix of `τ'`: header readers within the
  logged segment read logged entries).
No premise carries a conclusion. No probability bound.

Witness (`nonVacuity`): `lf_cRd_absorbs` at the one-round fixture (`WinCs.wcR1`, no message): the reader of one
squeeze completes its round (`[([], [0])]`), and an appended absorb keeps that round; failure fixture `lf_sqFail`: an
appended SQUEEZE does change the reader (the reader of two squeezes at the one-round schedule has read the same round
but the reader of none has read none), so the absorb hypothesis is needed.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JTowerSound.LaterFam

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JTowerSound.LaterFamRd

open ZK60.Sound
open ZK60.Exec
open ZK60.B6b.TowerExec (NIt NItB contN keyBytes)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF)
open ZK60.Lib.SegmentRun.JTower (JFam toTK)
open ZK60.Lib.SegmentRun.JTowerSound.LaterKWin (toTFK)

/-! ## 1. Appended absorbs do not change a reader's rounds -/

section Rd

variable {D : Type} (R : Rounds) (W : UInt64 → ℕ)

/-- **Absorbs appended to a reader's entries do not change the rounds it has read.** -/
theorem lf_cRd_absorbs : ∀ (as es : List (TItem × D)), (∀ e ∈ as, ∃ l x, e.1 = TItem.absorb l x) →
    ∀ {ptr : List (List UInt8 × List D)} {pm : Option (List UInt8)} {ds : List D},
      cRd R W (es ++ as) = some (ptr, pm, ds) → ∃ pm' ds', cRd R W es = some (ptr, pm', ds')
  | [], es, _, ptr, pm, ds, h => ⟨pm, ds, by rwa [List.append_nil] at h⟩
  | a :: as, es, has, ptr, pm, ds, h => by
    have h' : cRd R W ((es ++ [a]) ++ as) = some (ptr, pm, ds) := by
      rwa [List.append_assoc, List.singleton_append]
    obtain ⟨pm1, ds1, h1⟩ := lf_cRd_absorbs as (es ++ [a]) (fun e he => has e (List.mem_cons_of_mem _ he)) h'
    obtain ⟨l, x, hax⟩ := has a List.mem_cons_self
    unfold cRd at h1 ⊢
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil] at h1
    rcases hc : es.foldl (cRdStep R W) (some ([], none, [])) with _ | ⟨ptr0, pm0, ds0⟩
    · rw [hc] at h1
      exact absurd h1 (by simp [cRdStep])
    · rw [hc] at h1
      obtain ⟨a1, a2⟩ := a
      simp only at hax
      subst hax
      simp only [cRdStep] at h1
      by_cases hn : R.n ≤ ptr0.length
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hn), Option.some.injEq, Prod.mk.injEq] at h1
        obtain ⟨rfl, -, -⟩ := h1
        exact ⟨_, _, rfl⟩
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hn)] at h1
        rcases pm0 with _ | m0 <;> rcases ds0 with _ | ⟨d0, ds0⟩
        · by_cases hg : R.hasMsg ptr0.length = true ∧ l = R.lab ptr0.length
          · rw [ite_eq_left_of_eq_true _ _ (eq_true hg), Option.some.injEq, Prod.mk.injEq] at h1
            obtain ⟨rfl, -, -⟩ := h1
            exact ⟨none, [], rfl⟩
          · rw [ite_eq_right_of_eq_false _ _ (eq_false hg)] at h1
            cases h1
        · cases h1
        · cases h1
        · cases h1

end Rd

/-! ## 2. The forest's step entries keep their kind -/

section Ents

variable {It D : Type}

theorem lf_zip_mem (f : ℕ → It) : ∀ (j : ℕ) (ds : List D) (e : It × D), e ∈ zipItems f j ds → ∃ i, e.1 = f i
  | _, [], e, h => by simp [zipItems] at h
  | j, d :: ds, e, h => by
    rw [zipItems, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨j, rfl⟩
    · exact lf_zip_mem f (j + 1) ds e h

variable (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] (L : ℕ) (off : Option Dig → UInt64)
  (Wf : UInt64 → ℕ) (hW : ∀ k, 0 < Wf k) (hW64 : ∀ k, Wf k ≤ 2 ^ 64)

/-- **A forest step's entries, at any number of digests, are all absorbs or all squeezes** (keyed reading). -/
theorem lf_ents_kind (it : ItF R Ks L) (ds : List Dig) :
    (∀ e ∈ ((stepsF R Ks L off Wf hW hW64).ents it ds).map (toTE (toTFK R Ks L off)), ∃ l x, e.1 = TItem.absorb l x)
      ∨ ∀ e ∈ ((stepsF R Ks L off Wf hW hW64).ents it ds).map (toTE (toTFK R Ks L off)), ∃ c, e.1 = TItem.squeeze c := by
  obtain ⟨⟨t, ht⟩, hk⟩ := it
  have key : ∀ (P : TItem → Prop), (∀ i, P (toTFK R Ks L off (stepItem (contF R Ks L) ⟨⟨t, ht⟩, hk⟩ i))) →
      ∀ e ∈ ((stepsF R Ks L off Wf hW hW64).ents ⟨⟨t, ht⟩, hk⟩ ds).map (toTE (toTFK R Ks L off)), P e.1 := by
    intro P hP e he
    obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he
    obtain ⟨i, hi⟩ := lf_zip_mem _ 0 ds e0 he0
    show P (toTFK R Ks L off e0.1)
    rw [hi]
    exact hP i
  cases t with
  | std k t =>
    cases t with
    | absorb l x =>
      refine Or.inl (key (fun t => ∃ l x, t = TItem.absorb l x) fun i => ?_)
      rcases i with _ | j
      · exact ⟨keyBytes k ++ l, x, rfl⟩
      · exact ⟨keyBytes k ++ l, x, rfl⟩
    | squeeze c =>
      refine Or.inr (key (fun t => ∃ c, t = TItem.squeeze c) fun i => ?_)
      rcases i with _ | j
      · exact ⟨c + off k, rfl⟩
      · exact ⟨c + 1 + UInt64.ofNat j + off k, rfl⟩
  | rekey k prev l =>
    refine Or.inl (key (fun t => ∃ l x, t = TItem.absorb l x) fun i => ?_)
    rcases i with _ | j
    · exact ⟨l, keyBytes k ++ prev.toList, rfl⟩
    · exact ⟨l, keyBytes k ++ prev.toList, rfl⟩

/-- **A reading of the step family**: a prefix of the logged chain's keyed reading, or that whole reading followed by
entries all absorbs or all squeezes. -/
theorem lf_fam_shape (τ : List (ItF R Ks L × Dig)) (Lr : List (TItem × Dig))
    (hL : JFam (toTFK R Ks L off) (stepsF R Ks L off Wf hW hW64) τ Lr) :
    ∃ j ext, Lr = (τ.map (toTE (toTFK R Ks L off))).take j ++ ext
      ∧ (ext = [] ∨ (j = τ.length ∧ ((∀ e ∈ ext, ∃ l x, e.1 = TItem.absorb l x)
        ∨ ∀ e ∈ ext, ∃ c, e.1 = TItem.squeeze c))) := by
  rcases hL with ⟨j, rfl⟩ | ⟨it, ds, j, rfl⟩
  · exact ⟨j, [], (List.append_nil _).symm, Or.inl rfl⟩
  · set τ' := τ.map (toTE (toTFK R Ks L off)) with hτ'
    set E := ((stepsF R Ks L off Wf hW hW64).ents it ds).map (toTE (toTFK R Ks L off)) with hE
    have e : ((τ ++ (stepsF R Ks L off Wf hW hW64).ents it ds).map (toTE (toTFK R Ks L off))).take j
        = τ'.take j ++ E.take (j - τ'.length) := by
      rw [List.map_append, List.take_append]
    rw [e]
    by_cases hj : j ≤ τ'.length
    · refine ⟨j, [], ?_, Or.inl rfl⟩
      rw [Nat.sub_eq_zero_of_le hj, List.take_zero]
    · have hl : τ'.length = τ.length := List.length_map _
      refine ⟨τ.length, E.take (j - τ'.length), ?_, Or.inr ⟨rfl, ?_⟩⟩
      · rw [List.take_of_length_le (by omega), ← hl, List.take_length]
      · rcases lf_ents_kind R Ks L off Wf hW hW64 it ds with h | h
        · exact Or.inl fun e he => h e (List.mem_of_mem_take he)
        · exact Or.inr fun e he => h e (List.mem_of_mem_take he)

/-- **On a reading of the step family, every round message a reader has read is an absorb of the logged chain's
keyed reading** (from any window `a`), under the round's label. -/
theorem lf_fam_msg (τ : List (ItF R Ks L × Dig)) (Lr : List (TItem × Dig))
    (hL : JFam (toTFK R Ks L off) (stepsF R Ks L off Wf hW hW64) τ Lr) (Rr : Rounds) (W : UInt64 → ℕ) (a : ℕ)
    {ptr : List (List UInt8 × List Dig)} {pm : Option (List UInt8)} {ds : List Dig}
    (h : cRd Rr W (Lr.drop a) = some (ptr, pm, ds)) (i : ℕ) (x : List UInt8) (ds' : List Dig)
    (hi : ptr[i]? = some (x, ds')) (hm : Rr.hasMsg i = true) :
    ∃ d, (TItem.absorb (Rr.lab i) x, d) ∈ τ.map (toTE (toTFK R Ks L off)) := by
  obtain ⟨j, ext, rfl, hx⟩ := lf_fam_shape R Ks L off Wf hW hW64 τ Lr hL
  set τ' := τ.map (toTE (toTFK R Ks L off)) with hτ'
  rcases hx with rfl | ⟨rfl, hk | hk⟩
  · rw [List.append_nil] at h
    obtain ⟨d, hd⟩ := cRd_msg_mem Rr W _ h i x ds' hi hm
    exact ⟨d, List.mem_of_mem_take (List.mem_of_mem_drop hd)⟩
  · have hl : τ'.length = τ.length := List.length_map _
    rw [← hl, List.take_length, List.drop_append] at h
    obtain ⟨pm', ds'', h'⟩ := lf_cRd_absorbs Rr W _ _ (fun e he => hk e (List.mem_of_mem_drop he)) h
    obtain ⟨d, hd⟩ := cRd_msg_mem Rr W _ h' i x ds' hi hm
    exact ⟨d, List.mem_of_mem_drop hd⟩
  · obtain ⟨d, hd⟩ := cRd_msg_mem Rr W _ h i x ds' hi hm
    refine ⟨d, ?_⟩
    rcases List.mem_append.mp (List.mem_of_mem_drop hd) with hd | hd
    · exact List.mem_of_mem_take hd
    · obtain ⟨c, hc⟩ := hk _ hd
      cases hc

/-- **The first `n ≤ |τ|` entries of a family reading are a prefix of the logged chain's keyed reading.** -/
theorem lf_fam_take (τ : List (ItF R Ks L × Dig)) (Lr : List (TItem × Dig))
    (hL : JFam (toTFK R Ks L off) (stepsF R Ks L off Wf hW hW64) τ Lr) (n : ℕ) (hn : n ≤ τ.length) :
    Lr.take n <+: τ.map (toTE (toTFK R Ks L off)) := by
  obtain ⟨j, ext, rfl, hx⟩ := lf_fam_shape R Ks L off Wf hW hW64 τ Lr hL
  set τ' := τ.map (toTE (toTFK R Ks L off)) with hτ'
  have hl : τ'.length = τ.length := List.length_map _
  rcases hx with rfl | ⟨rfl, -⟩
  · rw [List.append_nil, List.take_take]
    exact List.take_prefix _ _
  · rw [← hl, List.take_length, List.take_append_of_le_length (by omega)]
    exact List.take_prefix _ _

end Ents

/-! ## 3. Fixtures -/

section NonVac

open ZK60.Lib.SegmentRun.JRunSoundClosure.WinCs (w1 wcR1)

theorem lf_rd1 : cRd wcR1 w1 ([(TItem.squeeze 0, (0 : Fin 64))] : List (TItem × Fin 64))
    = some ([([], [0])], none, []) := rfl

theorem lf_rd1abs : ∃ pm ds, cRd wcR1 w1 ([(TItem.squeeze 0, (0 : Fin 64))] : List (TItem × Fin 64))
    = some ([([], [0])], pm, ds) :=
  lf_cRd_absorbs wcR1 w1 [(TItem.absorb [] [], (0 : Fin 64))] [(TItem.squeeze 0, (0 : Fin 64))]
    (fun e he => by rw [List.mem_singleton] at he; subst he; exact ⟨[], [], rfl⟩) rfl

/-- **Failure fixture**: an appended SQUEEZE changes the rounds read (one squeeze completes the one-round schedule's
round; the empty entries have read none), so `lf_cRd_absorbs` needs its absorb hypothesis. -/
theorem lf_sqFail : cRd wcR1 w1 (([] : List (TItem × Fin 64)) ++ [(TItem.squeeze 0, (0 : Fin 64))])
    ≠ cRd wcR1 w1 ([] : List (TItem × Fin 64)) := by
  rw [List.nil_append, lf_rd1]
  intro h
  cases h

/-- The component's non-vacuity (gate convention): `lf_cRd_absorbs` at the one-round fixture keeps the completed
round `[([], [0])]` under an appended absorb; failure fixture `lf_sqFail` (an appended squeeze changes the reader). No
probability bound. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := cRd wcR1 w1 ([(TItem.squeeze 0, (0 : Fin 64))] ++ [(TItem.absorb [] [], (0 : Fin 64))])
      = some ([([], [0])], none, [])
    ∧ cRd wcR1 w1 (([] : List (TItem × Fin 64)) ++ [(TItem.squeeze 0, (0 : Fin 64))])
      ≠ cRd wcR1 w1 ([] : List (TItem × Fin 64))
  honestAccepts _ := ∃ pm ds, cRd wcR1 w1 ([(TItem.squeeze 0, (0 : Fin 64))] : List (TItem × Fin 64))
    = some ([([], [0])], pm, ds)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), ⟨rfl, lf_sqFail⟩, lf_rd1abs⟩

end NonVac

end ZK60.Lib.SegmentRun.JTowerSound.LaterFamRd
