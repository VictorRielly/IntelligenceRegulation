/-
D102 step 7, lane J7 tower soundness, fix (E) step E2 and the first half of E3 (Neon ruling 2026-12-05T03:35:30Z):
**J's first rung read as THREE sub-protocols on the code's chain**, the bind, the rung's rounds `0 … kr + 1`, and the
BAT round, its window at the BAT label absorb (its message).

The executable first rung absorbs, between its positions round and its BAT draws, `blockT3`'s scalar target, two items
per opened column and `draws`' BAT label; the one-sub-protocol child reader leaves the schedule there
(`ChildW.rdAlive_two_absorbs`). Here the child is split (`RbrSplit.lean`): its first `m` rounds (`headSub`, the same
state, the reader frozen after `m` rounds) and its remaining rounds (`tailSub`, window `a₃`, statement the head's
reading of the chain between the two windows). Everything between the head's last round and `a₃` is then ignored by
both readers: the head is frozen, the tail has not started.

**Generic split (any sub-protocol `c`, any `m`).**
* `headSub c m` (rounds `0 … m − 1`), **`headSub_rbr`** (`rbrWide_take`);
* `tailR`, `tailSt` (the head's step parse and its `m`-round reading of the header's window, and `c`'s state of that
  reading followed by the tail's rounds), `tailSub`, **`tailSub_rbr`** (`RbrWide` with `c`'s error, from `c`'s);
* **`tail_hand`**: the tail's start claim at `a₃` makes the head alive on the whole chain (the hand-off premise);
* **`split_alive`**: on a chain `hd ++ es ++ ins ++ bat` (header, the head's rounds, ANY interstitial entries, the
  tail's rounds) the tail is alive when `c`'s state of the two readings is: the converse of `rdAlive_two_absorbs`.

**J's first rung.** `JFirst.R₂h` (`kr + 2` rounds), `JFirst.R₃` (one round, a message under the BAT label `labB`, width
`R₂`'s at `kr + 2`), `JFirst.headJ`, `JFirst.batJ`; the stability premises `rd_head`, `rd_bat`, `st0_bat` from the same
data premise `hdat` as `first_fs` and the W2-message premise `hgy` on the HEAD reader; **`JFirst.first_fs3`**: for a
`q`-query prover, the bind entering its window with its source statement false while the BAT round is alive at the
end has probability at most `q·max(εB, εR) + (εB + (kr + 3)·εR) + collBound (q + ℓ + 1) Dig + collBound (q + ℓ + 2) Dig`,
`first_fs`'s bound unchanged (`(kr + 2)·εR + 1·εR`).

Fixtures: `first_fs3_J_lt_one` (the bound at J's installed first rung, `q, kr ≤ 2^60`, `q + ℓ + 1 ≤ 2^77`, is below
`1`); `nonVacuity`: on ChildW's two-round schedule the J-shaped chain "message, squeeze, interstitial absorb, BAT label
absorb, squeeze" is alive for the tail (window 3) while the unsplit reader is `none` on it.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JTowerSound.Hand3

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JTower

open ZK60.Sound
open ZK60.Exec
open scoped ENNReal

/-! ## 1. The split of a sub-protocol on the code's chain -/

section Split3

variable {D : Type}

/-- **The first `m` rounds** of a sub-protocol (same window, state, error). -/
def headSub (c : CSub D) (m : ℕ) : CSub D := { c with R := { c.R with n := m } }

/-- **The tail's rounds**: rounds `m …` of `c` (widths `c.R.w (m + i)`), messages and labels the tail's own. -/
def tailR (R : Rounds) (m : ℕ) (hm : ℕ → Bool) (lab : ℕ → List UInt8) : Rounds :=
  ⟨R.n - m, fun i => R.w (m + i), hm, lab⟩

/-- **The tail's state** on its header `hdr` (the chain before its window) and its own rounds `ρ`: the head's window is
at a step's end, the head's reader has read exactly `m` rounds `ptr` of `hdr`'s part from the head's window on, and
`c`'s state of `ptr ++ ρ` is alive. -/
def tailSt (W : UInt64 → ℕ) (c : CSub D) (m : ℕ) (hdr : List (TItem × D)) (ρ : List (List UInt8 × List D)) : Prop :=
  tRem W (hdr.take c.a) = some 0 ∧ ∃ ptr pm ds, cRd (headSub c m).R W (hdr.drop c.a) = some (ptr, pm, ds)
    ∧ ptr.length = m ∧ c.St (hdr.take c.a) (ptr ++ ρ)

/-- **The tail** of a sub-protocol: window `a₃`, rounds `tailR`, `c`'s error, state `tailSt`, never released. -/
def tailSub (W : UInt64 → ℕ) (c : CSub D) (m a₃ : ℕ) (hm : ℕ → Bool) (lab : ℕ → List UInt8) : CSub D :=
  ⟨a₃, tailR c.R m hm lab, c.ε, tailSt W c m, fun _ => False⟩

/-- **The head is round-by-round sound** when `c` is (`m ≤ n`). -/
theorem headSub_rbr [Fintype D] [Nonempty D] (c : CSub D) (h : RbrWide c.R.n c.R.w c.St c.ε) (m : ℕ)
    (hm : m ≤ c.R.n) :
    RbrWide (headSub c m).R.n (headSub c m).R.w (headSub c m).St (headSub c m).ε :=
  rbrWide_take h m hm

/-- **The tail is round-by-round sound** when `c` is, with `c`'s error. -/
theorem tailSub_rbr [Fintype D] [Nonempty D] (W : UInt64 → ℕ) (c : CSub D) (h : RbrWide c.R.n c.R.w c.St c.ε)
    (m a₃ : ℕ) (hm : ℕ → Bool) (lab : ℕ → List UInt8) :
    RbrWide (tailSub W c m a₃ hm lab).R.n (tailSub W c m a₃ hm lab).R.w (tailSub W c m a₃ hm lab).St
      (tailSub W c m a₃ hm lab).ε := by
  refine ⟨fun hdr τ msg hl hns => ?_⟩
  have hl' : τ.length < c.R.n - m := hl
  by_cases hg : tRem W (hdr.take c.a) = some 0
      ∧ ∃ ptr pm ds, cRd (headSub c m).R W (hdr.drop c.a) = some (ptr, pm, ds) ∧ ptr.length = m
  · obtain ⟨ht, ptr, pm, ds, hc, hlen⟩ := hg
    have hdoom : ¬ c.St (hdr.take c.a) (ptr ++ τ) := fun hs => hns ⟨ht, ptr, pm, ds, hc, hlen, hs⟩
    have hr := h.round (hdr.take c.a) (ptr ++ τ) msg (by rw [List.length_append]; omega) hdoom
    have key : ∀ (L : ℕ) (_ : (ptr ++ τ).length = L),
        (PMF.uniformOfFintype (Fin (c.R.w L) → D)).toOuterMeasure
          {b | c.St (hdr.take c.a) ((ptr ++ τ) ++ [(msg, List.ofFn b)])} ≤ c.ε := by
      intro L hL'
      subst hL'
      exact hr
    refine le_trans (MeasureTheory.OuterMeasure.mono _ (fun b hb => ?_))
      (key (m + τ.length) (by rw [List.length_append, hlen]))
    obtain ⟨-, ptr', pm', ds', hc', -, hs⟩ := hb
    rw [hc] at hc'
    cases hc'
    show c.St (hdr.take c.a) ((ptr ++ τ) ++ [(msg, List.ofFn b)])
    simpa [List.append_assoc] using hs
  · have he : {b : Fin ((tailSub W c m a₃ hm lab).R.w τ.length) → D |
        (tailSub W c m a₃ hm lab).St hdr (τ ++ [(msg, List.ofFn b)])} = ∅ := by
      ext b
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨ht, ptr, pm, ds, hc, hlen, -⟩
      exact hg ⟨ht, ptr, pm, ds, hc, hlen⟩
    rw [he, MeasureTheory.measure_empty]
    exact zero_le

/-- **The hand-off**: the tail's start claim at its window `a₃ ≥ c.a` makes the head alive on the whole chain (the
head's reader is frozen after its `m` rounds). -/
theorem tail_hand (W : UInt64 → ℕ) (c : CSub D) (m a₃ : ℕ) (hm : ℕ → Bool) (lab : ℕ → List UInt8)
    (ha : c.a ≤ a₃) (τ : List (TItem × D)) (hlen : a₃ ≤ τ.length)
    (hst : (tailSub W c m a₃ hm lab).St (τ.take a₃) []) : rdAlive W (headSub c m) τ := by
  obtain ⟨ht, ptr, pm, ds, hc, hl, hs⟩ := hst
  have hta : (τ.take a₃).take c.a = τ.take c.a := by rw [List.take_take, Nat.min_eq_left ha]
  rw [hta] at ht hs
  have hdrop : τ.drop c.a = (τ.take a₃).drop c.a ++ τ.drop a₃ := by
    conv_lhs => rw [← List.take_append_drop a₃ τ]
    exact List.drop_append_of_le_length (by rw [List.length_take]; omega)
  refine ⟨ht, ?_⟩
  show liftC (c.St (τ.take c.a)) (cRd (headSub c m).R W (τ.drop c.a))
  rw [hdrop]
  unfold cRd
  rw [List.foldl_append]
  unfold cRd at hc
  rw [hc, foldl_cRdStep_frozen (headSub c m).R W (by show m ≤ ptr.length; omega)]
  show c.St (τ.take c.a) ptr
  simpa using hs

/-- **A J-shaped chain is in the tail's event**: on `hd ++ es ++ ins ++ bat` (the header up to `c`'s window, the head's
`m` rounds, ANY interstitial entries, the tail's rounds), with the tail's window at `|hd ++ es ++ ins|`, the tail is
alive when the header and the window up to the tail are whole steps and `c`'s state of the head's reading followed by
the tail's is alive. -/
theorem split_alive (W : UInt64 → ℕ) (c : CSub D) (m : ℕ) (hm : ℕ → Bool) (lab : ℕ → List UInt8)
    (hd es ins bat : List (TItem × D)) (hhd : hd.length = c.a) (ht : tRem W hd = some 0)
    (ht₃ : tRem W (hd ++ es ++ ins) = some 0) {ptr : List (List UInt8 × List D)} {pm : Option (List UInt8)}
    {ds : List D} (hc : cRd (headSub c m).R W es = some (ptr, pm, ds)) (hl : ptr.length = m)
    {ρ : List (List UInt8 × List D)} {pm' : Option (List UInt8)} {ds' : List D}
    (hb : cRd (tailR c.R m hm lab) W bat = some (ρ, pm', ds')) (hs : c.St hd (ptr ++ ρ)) :
    rdAlive W (tailSub W c m (hd ++ es ++ ins).length hm lab) (hd ++ es ++ ins ++ bat) := by
  have hX : hd ++ es ++ ins = hd ++ (es ++ ins) := List.append_assoc _ _ _
  refine ⟨?_, ?_⟩
  · show tRem W ((hd ++ es ++ ins ++ bat).take (hd ++ es ++ ins).length) = some 0
    rw [List.take_left' rfl]
    exact ht₃
  · show liftC (tailSt W c m ((hd ++ es ++ ins ++ bat).take (hd ++ es ++ ins).length))
      (cRd (tailR c.R m hm lab) W ((hd ++ es ++ ins ++ bat).drop (hd ++ es ++ ins).length))
    rw [List.take_left' rfl, List.drop_left' rfl, hb]
    show tailSt W c m (hd ++ es ++ ins) ρ
    refine ⟨?_, ptr, pm, ds, ?_, hl, ?_⟩
    · rw [hX, List.take_left' hhd]
      exact ht
    · rw [hX, List.drop_left' hhd]
      unfold cRd
      rw [List.foldl_append]
      unfold cRd at hc
      rw [hc, foldl_cRdStep_frozen (headSub c m).R W (by show m ≤ ptr.length; omega)]
    · rw [hX, List.take_left' hhd]
      exact hs

end Split3

/-! ## 2. J's first rung as three sub-protocols -/

/-- A prefix of a family reading is a family reading. -/
theorem jfam_take {D It' : Type} (toT : It' → TItem) (S : Steps It') (τ : List (It' × D)) (L : List (TItem × D))
    (k : ℕ) (h : JFam toT S τ L) : JFam toT S τ (L.take k) := by
  rcases h with ⟨j, rfl⟩ | ⟨it, ds, j, rfl⟩
  · exact Or.inl ⟨min k j, by rw [List.take_take]⟩
  · exact Or.inr ⟨it, ds, min k j, by rw [List.take_take]⟩

namespace JFirst

variable {F μ ν Qc M₁ M₂ Sx Q : Type} [Field F] [Fintype F] [DecidableEq F] [Fintype μ] [Fintype Qc]
variable (J : JFirst F μ ν Qc M₁ M₂ Sx Q)

/-- The head's rounds: the first rung's rounds `0 … kr + 1` (`ε`, the fold rounds, the positions). -/
def R₂h : Rounds := { J.R₂ with n := J.kr + 2 }

/-- The BAT round: one round of `R₂`'s width at `kr + 2`, its message the BAT label absorb (label `labB`). -/
def R₃ (labB : List UInt8) : Rounds := tailR J.R₂ (J.kr + 2) (fun _ => true) (fun _ => labB)

/-- **The first rung's rounds `0 … kr + 1`** on the code's chain at the log `P`. -/
noncomputable def headJ (P : List (Q × Dig)) : CSub Dig := headSub (J.childSub P) (J.kr + 2)

/-- **The first rung's BAT round** on the code's chain at the log `P`, its window at `a₃` (the BAT label absorb). -/
noncomputable def batJ (a₃ : ℕ) (labB : List UInt8) (P : List (Q × Dig)) : CSub Dig :=
  tailSub J.W (J.childSub P) (J.kr + 2) a₃ (fun _ => true) (fun _ => labB)

theorem head_sk (P : List (Q × Dig)) : (J.headJ P).sk = ⟨J.a₂, J.R₂h, J.errR⟩ := rfl

theorem bat_sk (a₃ : ℕ) (labB : List UInt8) (P : List (Q × Dig)) :
    (J.batJ a₃ labB P).sk = ⟨a₃, J.R₃ labB, J.errR⟩ := rfl

/-- The child's state at the bind's header agrees under two logs when the bind's data, U's row and the W2 message the
reading's round `kr + 1` names agree. -/
theorem childSt_eq (ha : J.a₁ ≤ J.a₂) (P P' : List (Q × Dig)) (L : List (TItem × Dig))
    (hd : J.datB P (J.xOf₁ (L.take J.a₁)) = J.datB P' (J.xOf₁ (L.take J.a₁)))
    (hu : J.uB P (J.xOf₁ (L.take J.a₁)) = J.uB P' (J.xOf₁ (L.take J.a₁))) (ρ : List (List UInt8 × List Dig))
    (hy : (ρ[J.kr + 1]?).map (fun r => J.gYP P (J.dec₂ r.1)) = (ρ[J.kr + 1]?).map (fun r => J.gYP P' (J.dec₂ r.1))) :
    (J.childSub P).St (L.take J.a₂) ρ = (J.childSub P').St (L.take J.a₂) ρ := by
  obtain ⟨hG, hD⟩ := J.child_dat_eq ha P P' L hd hu
  show ZK60.B6b.rungSt (ZK60.B6b.rungRdCode J.p J.eF J.h J.kr J.t J.m2 J.hnQ J.gM J.gR (J.gYP P))
      (J.childG P) (J.childDat P) (J.childX (L.take J.a₂)) (ρ.map (fun p => (J.dec₂ p.1, p.2.map halves)))
    = ZK60.B6b.rungSt (ZK60.B6b.rungRdCode J.p J.eF J.h J.kr J.t J.m2 J.hnQ J.gM J.gR (J.gYP P'))
      (J.childG P') (J.childDat P') (J.childX (L.take J.a₂)) (ρ.map (fun p => (J.dec₂ p.1, p.2.map halves)))
  rw [J.rungSt_dat_congr (J.childG P) (J.childG P') (J.childDat P) (J.childDat P') _ hG hD]
  refine propext (ZK60.B6b.rungSt_withY_congr
    (ZK60.B6b.rungRdCode (ν := ν) J.p J.eF J.h J.kr J.t J.m2 J.hnQ J.gM J.gR (fun _ _ => 0)) (J.gYP P) (J.gYP P')
    (J.childG P') (J.childDat P') _ _ ?_)
  show (((ρ.map (fun p => (J.dec₂ p.1, p.2.map halves)))[J.kr + 1]?).map (fun e => J.gYP P e.1)).getD 0
    = (((ρ.map (fun p => (J.dec₂ p.1, p.2.map halves)))[J.kr + 1]?).map (fun e => J.gYP P' e.1)).getD 0
  simp only [List.getElem?_map, Option.map_map, Function.comp_def]
  rw [hy]

variable {It' : Type}

/-- **`hrd₂` for the head** from the data premise and the W2-message premise on the head's reader. -/
theorem rd_head (ha : J.a₁ ≤ J.a₂) (C : ChainEnc It' Q Dig) (toT : It' → TItem) (S : Steps It') (s : ℕ)
    (hdat : JFamEq C toT S s (fun P L => (J.datB P (J.xOf₁ (L.take J.a₁)), J.uB P (J.xOf₁ (L.take J.a₁)))))
    (hgy : JFamEq C toT S s (fun P L => (cRd J.R₂h J.W (L.drop J.a₂)).map
      (fun st => (st.1[J.kr + 1]?).map (fun r => J.gYP P (J.dec₂ r.1))))) :
    JFamEq C toT S s (fun P L => rdAlive J.W (J.headJ P) L) := by
  intro H P P' τ qs hc hl hq hpre hans L hL
  have hdu := hdat H P P' τ qs hc hl hq hpre hans L hL
  simp only [Prod.mk.injEq] at hdu
  have hy := hgy H P P' τ qs hc hl hq hpre hans L hL
  show (tRem J.W (L.take J.a₂) = some 0 ∧ liftC ((J.childSub P).St (L.take J.a₂)) (cRd J.R₂h J.W (L.drop J.a₂)))
    = (tRem J.W (L.take J.a₂) = some 0 ∧ liftC ((J.childSub P').St (L.take J.a₂)) (cRd J.R₂h J.W (L.drop J.a₂)))
  rcases hcr : cRd J.R₂h J.W (L.drop J.a₂) with _ | ⟨ptr, pm, ds⟩
  · rfl
  · beta_reduce at hy
    rw [hcr] at hy
    simp only [Option.map_some, Option.some.injEq] at hy
    show (tRem J.W (L.take J.a₂) = some 0 ∧ (J.childSub P).St (L.take J.a₂) ptr)
      = (tRem J.W (L.take J.a₂) = some 0 ∧ (J.childSub P').St (L.take J.a₂) ptr)
    rw [J.childSt_eq ha P P' L hdu.1 hdu.2 ptr hy]

/-- The BAT round's state, unfolded at J's windows and the head's rounds. -/
theorem batSt_iff (a₃ : ℕ) (labB : List UInt8) (P : List (Q × Dig)) (hdr : List (TItem × Dig))
    (ρ : List (List UInt8 × List Dig)) :
    (J.batJ a₃ labB P).St hdr ρ ↔ tRem J.W (hdr.take J.a₂) = some 0
      ∧ ∃ ptr pm ds, cRd J.R₂h J.W (hdr.drop J.a₂) = some (ptr, pm, ds) ∧ ptr.length = J.kr + 2
        ∧ (J.childSub P).St (hdr.take J.a₂) (ptr ++ ρ) := Iff.rfl

/-- The BAT round's state at its header agrees under two logs (data at the bind's header, the W2 message the head's
reading of the header names). -/
theorem bat_st_eq (a₃ : ℕ) (labB : List UInt8) (ha : J.a₁ ≤ J.a₂) (ha' : J.a₂ ≤ a₃) (P P' : List (Q × Dig))
    (L : List (TItem × Dig))
    (hd : J.datB P (J.xOf₁ (L.take J.a₁)) = J.datB P' (J.xOf₁ (L.take J.a₁)))
    (hu : J.uB P (J.xOf₁ (L.take J.a₁)) = J.uB P' (J.xOf₁ (L.take J.a₁)))
    (hy : (cRd J.R₂h J.W ((L.take a₃).drop J.a₂)).map
        (fun st => (st.1[J.kr + 1]?).map (fun r => J.gYP P (J.dec₂ r.1)))
      = (cRd J.R₂h J.W ((L.take a₃).drop J.a₂)).map
        (fun st => (st.1[J.kr + 1]?).map (fun r => J.gYP P' (J.dec₂ r.1)))) :
    (J.batJ a₃ labB P).St (L.take a₃) = (J.batJ a₃ labB P').St (L.take a₃) := by
  funext ρ
  have hta : (L.take a₃).take J.a₂ = L.take J.a₂ := by rw [List.take_take, Nat.min_eq_left ha']
  have side : ∀ (X Y : List (Q × Dig)),
      (cRd J.R₂h J.W ((L.take a₃).drop J.a₂)).map
          (fun st => (st.1[J.kr + 1]?).map (fun r => J.gYP X (J.dec₂ r.1)))
        = (cRd J.R₂h J.W ((L.take a₃).drop J.a₂)).map
          (fun st => (st.1[J.kr + 1]?).map (fun r => J.gYP Y (J.dec₂ r.1))) →
      J.datB X (J.xOf₁ (L.take J.a₁)) = J.datB Y (J.xOf₁ (L.take J.a₁)) →
      J.uB X (J.xOf₁ (L.take J.a₁)) = J.uB Y (J.xOf₁ (L.take J.a₁)) →
      (J.batJ a₃ labB X).St (L.take a₃) ρ → (J.batJ a₃ labB Y).St (L.take a₃) ρ := by
    intro X Y hyXY hdXY huXY hX
    obtain ⟨ht, ptr, pm, ds, hc, hl, hs⟩ := (J.batSt_iff a₃ labB X (L.take a₃) ρ).mp hX
    refine (J.batSt_iff a₃ labB Y (L.take a₃) ρ).mpr ⟨ht, ptr, pm, ds, hc, hl, ?_⟩
    rw [hc] at hyXY
    simp only [Option.map_some, Option.some.injEq] at hyXY
    have hix : (ptr ++ ρ)[J.kr + 1]? = ptr[J.kr + 1]? := List.getElem?_append_left (by omega)
    rw [hta] at hs ⊢
    rw [← J.childSt_eq ha X Y L hdXY huXY (ptr ++ ρ) (by rw [hix]; exact hyXY)]
    exact hs
  exact propext ⟨side P P' hy hd hu, side P' P hy.symm hd.symm hu.symm⟩

/-- **`hrd₃` for the BAT round.** -/
theorem rd_bat (a₃ : ℕ) (labB : List UInt8) (ha : J.a₁ ≤ J.a₂) (ha' : J.a₂ ≤ a₃) (C : ChainEnc It' Q Dig)
    (toT : It' → TItem) (S : Steps It') (s : ℕ)
    (hdat : JFamEq C toT S s (fun P L => (J.datB P (J.xOf₁ (L.take J.a₁)), J.uB P (J.xOf₁ (L.take J.a₁)))))
    (hgy : JFamEq C toT S s (fun P L => (cRd J.R₂h J.W (L.drop J.a₂)).map
      (fun st => (st.1[J.kr + 1]?).map (fun r => J.gYP P (J.dec₂ r.1))))) :
    JFamEq C toT S s (fun P L => rdAlive J.W (J.batJ a₃ labB P) L) := by
  intro H P P' τ qs hc hl hq hpre hans L hL
  have hdu := hdat H P P' τ qs hc hl hq hpre hans L hL
  simp only [Prod.mk.injEq] at hdu
  have hy := hgy H P P' τ qs hc hl hq hpre hans (L.take a₃) (jfam_take toT S τ L a₃ hL)
  have e := J.bat_st_eq a₃ labB ha ha' P P' L hdu.1 hdu.2 hy
  show (tRem J.W (L.take a₃) = some 0 ∧ liftC ((J.batJ a₃ labB P).St (L.take a₃)) (cRd (J.R₃ labB) J.W (L.drop a₃)))
    = (tRem J.W (L.take a₃) = some 0 ∧ liftC ((J.batJ a₃ labB P').St (L.take a₃)) (cRd (J.R₃ labB) J.W (L.drop a₃)))
  rw [e]

/-- **`hst₃` for the BAT round.** -/
theorem st0_bat (a₃ : ℕ) (labB : List UInt8) (ha : J.a₁ ≤ J.a₂) (ha' : J.a₂ ≤ a₃) (C : ChainEnc It' Q Dig)
    (toT : It' → TItem) (S : Steps It') (s : ℕ)
    (hdat : JFamEq C toT S s (fun P L => (J.datB P (J.xOf₁ (L.take J.a₁)), J.uB P (J.xOf₁ (L.take J.a₁)))))
    (hgy : JFamEq C toT S s (fun P L => (cRd J.R₂h J.W (L.drop J.a₂)).map
      (fun st => (st.1[J.kr + 1]?).map (fun r => J.gYP P (J.dec₂ r.1))))) :
    JFamEq C toT S s (fun P L => (J.batJ a₃ labB P).St (L.take a₃) []) := by
  intro H P P' τ qs hc hl hq hpre hans L hL
  have hdu := hdat H P P' τ qs hc hl hq hpre hans L hL
  simp only [Prod.mk.injEq] at hdu
  have hy := hgy H P P' τ qs hc hl hq hpre hans (L.take a₃) (jfam_take toT S τ L a₃ hL)
  exact congrFun (J.bat_st_eq a₃ labB ha ha' P P' L hdu.1 hdu.2 hy) []

/-- **Fix (E), E2–E3: the first rung's Fiat–Shamir bound with the BAT round split off.** For a `q`-query prover, the
bind entering its window with its source statement FALSE of the log-read data while the BAT round (window `a₃`, the
BAT label absorb) is alive at the end has probability at most
`q·max(εB, εR) + (εB + (kr + 3)·εR) + collBound (q + ℓ + 1) Dig + collBound (q + ℓ + 2) Dig` (`first_fs`'s bound). -/
theorem first_fs3 [NeZero J.p] [DecidableEq Qc] [Fintype Q] [DecidableEq Q] (a₃ : ℕ) (labB : List UInt8)
    (hh : J.h ≤ 64) {d : ℕ}
    (henc : Function.Injective J.enc) (hd : Code.MinDist (LinearMap.range J.enc) d) (h2 : 2 * J.e < d)
    (hmca : Code.MCA (LinearMap.range J.enc) J.e J.B) (ha : J.a₁ ≤ J.a₂) (ha' : J.a₂ ≤ a₃) (hW : ∀ k, 0 < J.W k)
    (C : ChainEnc It' Q Dig) (toT : It' → TItem) (S : Steps It') (hS : StepsOK J.W toT S)
    {α : Type} (heads : α → List It') (ℓ : ℕ) (hℓ : ∀ o, ((heads o).flatMap S.items).length ≤ ℓ)
    (s : ℕ) (hs₁ : s < J.a₁) (hhd : ∀ o, (((heads o).take s).flatMap S.items).length ≤ s)
    (hdat : JFamEq C toT S s (fun P L => (J.datB P (J.xOf₁ (L.take J.a₁)), J.uB P (J.xOf₁ (L.take J.a₁)))))
    (hgy : JFamEq C toT S s (fun P L => (cRd J.R₂h J.W (L.drop J.a₂)).map
      (fun st => (st.1[J.kr + 1]?).map (fun r => J.gYP P (J.dec₂ r.1)))))
    (q : ℕ) (A : OC Q Dig α) (hA : A.Bounded q) :
    prH (fun H => a₃ ≤ (cChain C toT S H (heads (A.run H))).length
        ∧ tRem J.W ((cChain C toT S H (heads (A.run H))).take J.a₁) = some 0
        ∧ tRem J.W ((cChain C toT S H (heads (A.run H))).take J.a₂) = some 0
        ∧ tRem J.W ((cChain C toT S H (heads (A.run H))).take a₃) = some 0
        ∧ ¬ ZK60.B6b.FirstSrcGood J.enc J.e
            (J.datB ((C.stepRun S heads A).runLog H).2 (J.xOf₁ ((cChain C toT S H (heads (A.run H))).take J.a₁))).C
            (J.datB ((C.stepRun S heads A).runLog H).2 (J.xOf₁ ((cChain C toT S H (heads (A.run H))).take J.a₁))).v
            (J.datB ((C.stepRun S heads A).runLog H).2 (J.xOf₁ ((cChain C toT S H (heads (A.run H))).take J.a₁))).V
        ∧ rdAlive J.W (J.batJ a₃ labB ((C.stepRun S heads A).runLog H).2) (cChain C toT S H (heads (A.run H))))
      ≤ (q : ℝ≥0∞) * max J.errB J.errR + (J.errB + ((J.kr + 3 : ℕ) : ℝ≥0∞) * J.errR)
        + collBound (q + ℓ + 1) Dig + collBound (q + ℓ + 1 + 1) Dig := by
  have hOk : ∀ P x, (J.childG P x).Ok d J.B := by
    intro P x
    rcases x with _ | ⟨x, θ⟩
    · exact ZK60.B6b.firstRung_ok J.enc J.e _ _ J.uw J.src J.upart henc hd h2 hmca
    · exact ZK60.B6b.firstRung_ok J.enc J.e _ _ J.uw J.src J.upart henc hd h2 hmca
  have hk : ∀ P x, (J.childG P x).k = J.kr := by
    intro P x
    rcases x with _ | ⟨x, θ⟩ <;> rfl
  have hdeg : ∀ P x, (J.childG P x).deg ≤ 2 := by
    intro P x
    rcases x with _ | ⟨x, θ⟩ <;> exact le_rfl
  have he : ∀ P x, (J.childG P x).e = J.e := by
    intro P x
    rcases x with _ | ⟨x, θ⟩ <;> rfl
  have hRc : ∀ P, RbrWide (J.childSub P).R.n (J.childSub P).R.w (J.childSub P).St (J.childSub P).ε := fun P =>
    ZK60.B6b.rungCSub_rbr J.p J.eF hh J.kr J.t J.m2 J.hnQ J.gM J.gR (J.gYP P) (J.childG P)
      (J.childDat P) (hOk P) (hk P) (hdeg P) (he P) J.a₂ J.hasMsg₂ J.lab₂ J.childX J.dec₂ J.rel₂
  have hmain := jfs_handoff3_fam J.W hW J.bindSub J.headJ (J.batJ a₃ labB) J.a₁ J.a₂ a₃ (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) ha ha' ⟨J.a₁, J.R₁, J.errB⟩ ⟨J.a₂, J.R₂h, J.errR⟩ ⟨a₃, J.R₃ labB, J.errR⟩
    J.bind_sk J.head_sk (J.bat_sk a₃ labB) (max J.errB J.errR)
    (fun P => ZK60.B6b.bindCSub_rbr J.p J.eF J.enc J.e J.uw J.src J.upart (J.datB P) J.eQ J.a₁ J.hasMsg₁ J.lab₁
      J.xOf₁ J.dec₁ J.rel₁)
    (fun P => headSub_rbr (J.childSub P) (hRc P) (J.kr + 2) (by show J.kr + 2 ≤ J.kr + 3; omega))
    (fun P => tailSub_rbr J.W (J.childSub P) (hRc P) (J.kr + 2) a₃ (fun _ => true) (fun _ => labB))
    (fun _ => le_max_left _ _) (fun _ => le_max_right _ _) (fun _ => le_max_right _ _) C toT S hS heads ℓ hℓ s hs₁
    hhd (J.rd_bind C toT S s hdat) (J.rd_head ha C toT S s hdat hgy) (J.rd_bat a₃ labB ha ha' C toT S s hdat hgy)
    (J.st0_child ha C toT S s hdat) (J.st0_bat a₃ labB ha ha' C toT S s hdat hgy)
    (fun P τ hl ht hst => J.hand ha P τ hl ht hst)
    (fun P τ hl _ hst => tail_hand J.W (J.childSub P) (J.kr + 2) a₃ (fun _ => true) (fun _ => labB) ha' τ hl hst)
    q A hA
  refine le_trans hmain (le_of_eq ?_)
  have h1 : J.kr + 3 - (J.kr + 2) = 1 := by omega
  have hsum : ([(⟨J.a₁, J.R₁, J.errB⟩ : CSk), ⟨J.a₂, J.R₂h, J.errR⟩, ⟨a₃, J.R₃ labB, J.errR⟩].map
      (fun k => (k.R.n : ℝ≥0∞) * k.ε)).sum = J.errB + ((J.kr + 3 : ℕ) : ℝ≥0∞) * J.errR := by
    show ((1 : ℕ) : ℝ≥0∞) * J.errB + (((J.kr + 2 : ℕ) : ℝ≥0∞) * J.errR
      + (((J.kr + 3 - (J.kr + 2) : ℕ) : ℝ≥0∞) * J.errR + 0)) = _
    rw [h1, add_zero]
    push_cast
    ring
  rw [hsum]

end JFirst

/-! ## 3. Fixtures -/

/-- **`first_fs3`'s bound at J's installed first rung is below `1`** (`q, kr ≤ 2^60`, `q + ℓ + 1 ≤ 2^77`, at most
`2^30` claims): `first_fs_J_le` then `first_fs_J_lt_one` (the bound is `first_fs`'s, unchanged by the split). -/
theorem first_fs3_J_lt_one {F : Type} [Fintype F] (hF : Fintype.card F = ZK60.Circuit.gP ^ 2) {wT : ℕ}
    (hw : wT ≤ 2 ^ 30) (q ℓ kr : ℕ) (hT : q + ℓ + 1 ≤ 2 ^ 77) (hq : q ≤ 2 ^ 60) (hk : kr ≤ 2 ^ 60) :
    (q : ℝ≥0∞) * max ((1 : ℝ≥0∞) / Fintype.card F * ZK60.B6b.fp2Bias ZK60.Circuit.gP ^ (2 * wT))
        (ZK60.B6b.rungErr F (Fin (2 ^ 20)) (2 ^ 20) 2 ZK60.J.sourceRung.radius 275
          (ZK60.B6b.fp2Bias ZK60.Circuit.gP ^ 2) (ZK60.B6b.fp2Bias ZK60.Circuit.gP ^ 2) 1
          (ZK60.B6b.fp2Bias ZK60.Circuit.gP ^ (2 * (1 + 2 * 275))))
      + ((1 : ℝ≥0∞) / Fintype.card F * ZK60.B6b.fp2Bias ZK60.Circuit.gP ^ (2 * wT)
        + ((kr + 3 : ℕ) : ℝ≥0∞) * ZK60.B6b.rungErr F (Fin (2 ^ 20)) (2 ^ 20) 2 ZK60.J.sourceRung.radius 275
          (ZK60.B6b.fp2Bias ZK60.Circuit.gP ^ 2) (ZK60.B6b.fp2Bias ZK60.Circuit.gP ^ 2) 1
          (ZK60.B6b.fp2Bias ZK60.Circuit.gP ^ (2 * (1 + 2 * 275))))
      + collBound (q + ℓ + 1) Dig + collBound (q + ℓ + 1 + 1) Dig < 1 :=
  lt_of_le_of_lt (first_fs_J_le hF hw q ℓ kr hT) (first_fs_J_lt_one q kr hq hk)

end ZK60.Lib.SegmentRun.JTower

namespace ZK60.Lib.SegmentRun.JTowerSound.First3

open ZK60.Sound ZK60.Exec ZK60.Lib.SegmentRun.JTower
open scoped ENNReal

/-- The fixture's sub-protocol: ChildW's two-round schedule (`nvR`: a message under `[1]`, then one squeeze, per
round), window `0`, every state alive. -/
def nvC3 : CSub ℕ := ⟨0, ZK60.Lib.SegmentRun.JTowerSound.ChildW.nvR, 0, fun _ _ => True, fun _ => False⟩

/-- The J-shaped fixture chain: round 0 (message `[5]`, one squeeze), an interstitial absorb (label `[2]`), the BAT
label absorb (label `[1]`, the tail's message), one squeeze. -/
def nvChain : List (TItem × ℕ) :=
  [(TItem.absorb [1] [5], 0), (TItem.squeeze 0, 0), (TItem.absorb [2] [6], 0), (TItem.absorb [1] [7], 0),
    (TItem.squeeze 0, 0)]

/-- The component's non-vacuity (gate convention): (1) `first_fs3`'s bound at J's installed first rung (`2^60`
queries, `5` row bits, `ℓ = 0`, `|F| = p²` over `GF × GF`... stated through `first_fs3_J_lt_one`) is below `1`; (2)
the event's statement conjunct has a member (`src_false_unit`: one claim of value `1`, zero coefficients); (3) on the
J-shaped chain (`nvChain`: round 0, an interstitial absorb, the BAT label absorb, its squeeze) the BAT tail (`m = 1`,
window `3`, label `[1]`) is ALIVE, while the unsplit sub-protocol is NOT (`rdAlive_two_absorbs`'s case). -/
noncomputable def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := ((2 ^ 60 + 5 + 4 : ℕ) : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 106 + (2⁻¹ : ℝ≥0∞) ^ 100 < 1
  honestAccepts _ := ¬ ZK60.B6b.FirstSrcGood (LinearMap.id : (Fin 1 → ZK60.Circuit.GF) →ₗ[ZK60.Circuit.GF] _) 0
      (fun (_ : Unit) (_ : Fin 0 → Bool) _ => (0 : ZK60.Circuit.GF)) (fun _ => 1) (fun _ _ => 0)
    ∧ rdAlive (fun _ => 1) (tailSub (fun _ => 1) nvC3 1 3 (fun _ => true) (fun _ => [1])) nvChain
    ∧ ¬ rdAlive (fun _ => 1) nvC3 nvChain

/-- **The J-shaped fixture chain is in the BAT tail's event** (`split_alive` at `hd = []`, the head's round 0, one
interstitial absorb, the tail's round). -/
theorem nvChain_bat_alive :
    rdAlive (fun _ => 1) (tailSub (fun _ => 1) nvC3 1 3 (fun _ => true) (fun _ => [1])) nvChain := by
  have hhead : cRd (headSub nvC3 1).R (fun _ => 1) [(TItem.absorb [1] [5], (0 : ℕ)), (TItem.squeeze 0, 0)]
      = some ([([5], [0])], none, []) := by decide
  have htail : cRd (tailR nvC3.R 1 (fun _ => true) (fun _ => [1])) (fun _ => 1)
      [(TItem.absorb [1] [7], (0 : ℕ)), (TItem.squeeze 0, 0)] = some ([([7], [0])], none, []) := by decide
  exact split_alive (fun _ => 1) nvC3 1 (fun _ => true) (fun _ => [1]) []
    [(TItem.absorb [1] [5], (0 : ℕ)), (TItem.squeeze 0, 0)] [(TItem.absorb [2] [6], 0)]
    [(TItem.absorb [1] [7], 0), (TItem.squeeze 0, 0)] rfl rfl (by decide) hhead rfl htail trivial

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  refine ⟨(), first_fs_J_lt_one (2 ^ 60) 5 le_rfl (by norm_num), src_false_unit _ _ _, nvChain_bat_alive, ?_⟩
  have hl : ∀ ρ pm ds, cRd nvC3.R (fun _ => 1) [(TItem.absorb [1] [5], (0 : ℕ)), (TItem.squeeze 0, 0)]
      = some (ρ, pm, ds) → ρ.length < nvC3.R.n := by
    intro ρ pm ds h
    have e : cRd nvC3.R (fun _ => 1) [(TItem.absorb [1] [5], (0 : ℕ)), (TItem.squeeze 0, 0)]
        = some ([([5], [0])], none, []) := by decide
    rw [e] at h
    cases h
    decide
  exact rdAlive_two_absorbs (fun _ => 1) nvC3 nvChain [(TItem.absorb [1] [5], 0), (TItem.squeeze 0, 0)]
    [(TItem.squeeze 0, 0)] [2] [6] [1] [7] 0 0 rfl hl

end ZK60.Lib.SegmentRun.JTowerSound.First3
