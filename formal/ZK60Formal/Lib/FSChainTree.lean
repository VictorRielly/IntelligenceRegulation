/-
D102 step 3.4 (`ZK60_D102_LEAN_COMPONENTS.md` §3.2 "Trees", `Lib/Fork.lean`'s open item): **the tree of chains on a
code chain, each round at its own error.** `FSTreeCodec.lean`'s `fs_tree_codec_sound` and `Lib/Fork.lean`'s
`fork_sound` charge every hash position of the run one error `ε`: `(q + ℓT)·ε + collisions`. Here the tree runs on the
one chain theorem (`Lib/FSChain.lean`'s `chain_sound_sched`), so the verifier's own positions are charged each its own
round's error, along its own chains:

  `q·εmax + (Σ_{k < nf} Bb (fk k) + Bb jn) + collBound (q + ℓT) D + collBound (q + ℓT + 1) D`,

`Bb b` a bound on branch `b`'s round errors summed along any of its transcripts (for components: `Σ_i err i`).
**Caveat:** the query-free term sums the round errors along every verifier chain (all forks and the join); it is not
the tighter hand-off-path sum (the doomed fork and the join only), which would need a cross-chain zone state.
No statement here takes a `ChainEnc (PItem ..)` / `(TItem ..)` premise: the tree runs on any chain `C : ChainEnc It Q D`
through a codec, and the branch charge lemma `tree_vSum_le` is stated on the free chain `freeEnc` (deterministic, no
probability).

* `seqChainsOC`, `seqRd`, `seqVSum`: a verifier hashing chains one after another, each chain's items read off the
  chains before it (the join's head reads the forks' chains); its reader (the chain its next query extends, read off
  its own log) and its charge. `seqRd_ok`, `seqRd_sum`: the reader meets `chain_sound_sched`'s `hrd`, and its charges
  are the chains' `vSumFrom`. `constThen`, `seqConst_queries`, `seqConst_bounded`, `seqVSum_const`: the forks, then the
  join.
* `erB`, `eTr`, `eT`, `eT_le`: the tree's charge of a chain item (after the trunk, the branch head's schedule's `eW`
  with the branch's errors). **`liftT_roundT`**: `FSTreeRbr.lean`'s `liftT_round` with each round at its own error
  (after the trunk, `FSPathRbr.lean`'s `liftStW_roundT`). `vSumFrom_cons_shift`, `vSumFrom_congr_from`,
  `trSumFrom_congr`, **`tree_vSum_le`**: a branch chain's charge is at most its branch's bound
  (`vSumFrom_roundHeads`).
* **`tree_codec_sound_pos`**: the tree theorem on a code chain with the per-round count.
* **`fork_sound_pos`**: the same for components (`Lib/Fork.lean`'s `fork_sound`), error `forkErrPos D ℓT q εmax Bt`,
  `Bt = Σ_k Σ_i err_{fk k} i + Σ_i err_{jn} i`.

**Non-vacuity** (on the code's chain `bitChain`, `chainEncB` on `QB 64`, with `treeCodec`): `luckyIOP`, a one-round
component whose challenge can revive a false claim (error `1/|D|`); `luckyTree`, one fork and the join, one round each.
`nonVacuity`: `fork_sound_pos`'s premises and the honest run (trunk `true`) accepted under the chosen oracle `zOracle`.
False-claim fixture: `lucky_event` (the trunk `false`, and the tree verifier accepts under `zOracle`: every branch's
digest revives it), `luckyFixture` (`fork_sound_pos` applied, zero-query prover), `lucky_bound_lt_one` (the bound,
`2/2^256 + collBound 10 + collBound 11`, below `1`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.FSChain
import ZK60Formal.FSTreeCodec
import ZK60Formal.Lib.Fork
import ZK60Formal.Lib.Sumcheck
import ZK60Formal.FSPathCodec

set_option autoImplicit false

namespace ZK60.Lib

open scoped ENNReal
open Finset ZK60.Sound


/-! ## Chains hashed one after another, and their reader -/

section Seq

variable {It Q D : Type}

/-- **Chains hashed one after another**: the verifier hashes, from the start query each, the items `f prev` of every
`f` in turn, `prev` the chains hashed before it (a join's items read the forks' chains). It returns all the chains. -/
def seqChainsOC (C : ChainEnc It Q D) : List (List (List (It × D)) → List It) → List (List (It × D)) →
    OC Q D (List (List (It × D)))
  | [], prev => .ret prev
  | f :: fs, prev => (C.chainOC (f prev)).bind (fun τ => seqChainsOC C fs (prev ++ [τ]))

/-- **The reader of chains hashed one after another**: the chain the verifier's next query extends, read off its log
(`vChainOf` inside the current chain's log; the chains before it read back whole). -/
def seqRd : List (List (List (It × D)) → List It) → List (List (It × D)) → List (Q × D) → Option (List (It × D))
  | [], _, _ => none
  | f :: fs, prev, P =>
    if P.length ≤ (f prev).length then some (ChainEnc.vChainOf (f prev) P)
    else seqRd fs (prev ++ [ChainEnc.vChainOf (f prev) (P.take ((f prev).length + 1))]) (P.drop ((f prev).length + 1))

/-- **The verifier's charge along chains hashed one after another**: each chain's `vSumFrom`. -/
noncomputable def seqVSum (C : ChainEnc It Q D) (e : List (It × D) → It → ℝ≥0∞) (H : Q → D) :
    List (List (List (It × D)) → List It) → List (List (It × D)) → ℝ≥0∞
  | [], _ => 0
  | f :: fs, prev => C.vSumFrom e H [] (f prev) + seqVSum C e H fs (prev ++ [C.chainFrom H [] (f prev)])

theorem seqChainsOC_runLog (C : ChainEnc It Q D) (H : Q → D) (f : List (List (It × D)) → List It)
    (fs : List (List (List (It × D)) → List It)) (prev : List (List (It × D))) :
    ((seqChainsOC C (f :: fs) prev).runLog H).2
      = ((C.chainOC (f prev)).runLog H).2 ++ ((seqChainsOC C fs (prev ++ [C.chainFrom H [] (f prev)])).runLog H).2 := by
  rw [seqChainsOC, OC.runLog_bind, C.chainOC_run]

/-- The log of a chain, cut at its own length, read back, is the whole chain. -/
theorem vChainOf_full (C : ChainEnc It Q D) (H : Q → D) (its : List It) :
    ChainEnc.vChainOf its ((C.chainOC its).runLog H).2 = C.chainFrom H [] its := by
  have h := C.vChainOf_take H its its.length le_rfl
  rw [List.take_of_length_le (by rw [C.chainOC_runLog_length]), List.take_length] at h
  exact h

/-- **Chains hashed one after another make at most the sum of their bounds of queries.** -/
theorem seqChainsOC_bounded (C : ChainEnc It Q D) {fs : List (List (List (It × D)) → List It)} {bs : List ℕ}
    (h : List.Forall₂ (fun f b => ∀ prev, (f prev).length + 1 ≤ b) fs bs) :
    ∀ prev, (seqChainsOC C fs prev).Bounded bs.sum := by
  induction h with
  | nil => exact fun _ => trivial
  | @cons f b fs bs hfb _ ih =>
    intro prev
    rw [List.sum_cons]
    exact ((C.chainOC_bounded (f prev)).bind (fun τ => ih (prev ++ [τ]))).mono (by have := hfb prev; omega)

/-- **The reader names a logged chain ending at the queried digest** (`hrd` of `chain_sound_sched`). -/
theorem seqRd_ok (C : ChainEnc It Q D) (ℓ : ℕ) (H : Q → D) : ∀ (fs : List (List (List (It × D)) → List It))
    (prev : List (List (It × D))), (∀ f ∈ fs, ∀ prev', (f prev').length ≤ ℓ) →
    ∀ (t : ℕ) (en : Q × D), ((seqChainsOC C fs prev).runLog H).2[t]? = some en →
      ∀ ρ, seqRd fs prev (((seqChainsOC C fs prev).runLog H).2.take t) = some ρ → ∀ d it, C.ldec en.1 = some (d, it) →
        ρ.length ≤ ℓ ∧ C.lastD H ρ = d
          ∧ ∃ qs, C.Chain H ρ qs ∧ ∀ z ∈ qs, z ∈ (((seqChainsOC C fs prev).runLog H).2.take t).map Prod.fst
  | [], prev, _, t, en, hen, _, _, _, _, _ => by
    simp [seqChainsOC, OC.runLog] at hen
  | f :: fs, prev, hℓ, t, en, hen, ρ, hρ, d, it, hy => by
    rw [seqChainsOC_runLog] at hen hρ ⊢
    set L1 := ((C.chainOC (f prev)).runLog H).2 with hL1
    set L2 := ((seqChainsOC C fs (prev ++ [C.chainFrom H [] (f prev)])).runLog H).2 with hL2
    have hlen1 : L1.length = (f prev).length + 1 := C.chainOC_runLog_length H (f prev)
    by_cases ht : t < L1.length
    · -- inside the first chain
      have htake : (L1 ++ L2).take t = L1.take t := List.take_append_of_le_length ht.le
      have hget : (L1 ++ L2)[t]? = L1[t]? := List.getElem?_append_left ht
      rw [htake] at hρ ⊢
      rw [hget] at hen
      have hlt : (L1.take t).length ≤ (f prev).length := by rw [List.length_take]; omega
      simp only [seqRd, hlt, ↓reduceIte] at hρ
      exact oneRd_ok C (fun (_ : Unit) => f prev) ℓ (fun _ => hℓ f List.mem_cons_self prev) H () t en hen ρ hρ d it hy
    · -- in a later chain: the first chain is read back whole
      have hge : L1.length ≤ t := by omega
      have htake : (L1 ++ L2).take t = L1 ++ L2.take (t - L1.length) := by
        rw [List.take_append, List.take_of_length_le hge]
      have hget : (L1 ++ L2)[t]? = L2[t - L1.length]? := List.getElem?_append_right hge
      rw [htake] at hρ ⊢
      rw [hget] at hen
      have hnlt : ¬ (L1 ++ L2.take (t - L1.length)).length ≤ (f prev).length := by
        rw [List.length_append]; omega
      have hpre : (L1 ++ L2.take (t - L1.length)).take ((f prev).length + 1) = L1 := by
        rw [← hlen1, List.take_left' rfl]
      have hdrop : (L1 ++ L2.take (t - L1.length)).drop ((f prev).length + 1) = L2.take (t - L1.length) := by
        rw [← hlen1, List.drop_left' rfl]
      simp only [seqRd, hnlt, ↓reduceIte, hpre, hdrop] at hρ
      rw [hL1, vChainOf_full C H (f prev)] at hρ
      obtain ⟨h1, h2, qs, h3, h4⟩ := seqRd_ok C ℓ H fs (prev ++ [C.chainFrom H [] (f prev)])
        (fun f' hf' => hℓ f' (List.mem_cons_of_mem _ hf')) (t - L1.length) en hen ρ hρ d it hy
      refine ⟨h1, h2, qs, h3, fun z hz => ?_⟩
      rw [List.map_append]
      exact List.mem_append_right _ (h4 z hz)

/-- **The reader's charges are the chains' charges** (`hB` of `chain_sound_sched`). -/
theorem seqRd_sum (C : ChainEnc It Q D) (e : List (It × D) → It → ℝ≥0∞) (εmax : ℝ≥0∞) (H : Q → D) :
    ∀ (fs : List (List (List (It × D)) → List It)) (prev : List (List (It × D))) (v : ℕ),
      ((seqChainsOC C fs prev).runLog H).2.length ≤ v →
      ∑ t ∈ range v, gpos (rdErr C e εmax (fun (_ : Unit) (P : List (Q × D)) => seqRd fs prev P) ())
          ((seqChainsOC C fs prev).runLog H).2 t
        = seqVSum C e H fs prev
  | [], prev, v, _ => by
    rw [show seqVSum C e H [] prev = 0 from rfl]
    refine sum_eq_zero (fun t _ => ?_)
    simp [seqChainsOC, OC.runLog, gpos]
  | f :: fs, prev, v, hv => by
    rw [seqChainsOC_runLog] at hv ⊢
    set L1 := ((C.chainOC (f prev)).runLog H).2 with hL1
    set L2 := ((seqChainsOC C fs (prev ++ [C.chainFrom H [] (f prev)])).runLog H).2 with hL2
    have hlen1 : L1.length = (f prev).length + 1 := C.chainOC_runLog_length H (f prev)
    rw [List.length_append] at hv
    obtain ⟨v', rfl⟩ : ∃ v', v = L1.length + v' := ⟨v - L1.length, by omega⟩
    rw [Finset.sum_range_add, seqVSum]
    congr 1
    · -- the first chain: the one-chain reader's charges
      have h1 := oneRd_sum C e εmax (fun (_ : Unit) => f prev) H () L1.length hlen1.ge
      beta_reduce at h1
      rw [← h1, ← hL1]
      refine sum_congr rfl (fun t ht => ?_)
      have ht' : t < L1.length := mem_range.mp ht
      unfold gpos
      rw [List.getElem?_append_left ht', List.take_append_of_le_length ht'.le]
      rcases L1[t]? with _ | en
      · rfl
      · have hlt : (L1.take t).length ≤ (f prev).length := by rw [List.length_take]; omega
        simp only [rdErr, seqRd, hlt, ↓reduceIte, oneRd]
    · -- the later chains: the first read back whole
      rw [← seqRd_sum C e εmax H fs (prev ++ [C.chainFrom H [] (f prev)]) v' (by rw [← hL2]; omega), ← hL2]
      refine sum_congr rfl (fun t _ => ?_)
      unfold gpos
      rw [List.getElem?_append_right (by omega), show L1.length + t - L1.length = t by omega, List.take_append,
        List.take_of_length_le (by omega), show L1.length + t - L1.length = t by omega]
      rcases L2[t]? with _ | en
      · rfl
      · have hnlt : ¬ (L1 ++ L2.take t).length ≤ (f prev).length := by rw [List.length_append]; omega
        have hpre : (L1 ++ L2.take t).take ((f prev).length + 1) = L1 := by rw [← hlen1, List.take_left' rfl]
        have hdrop : (L1 ++ L2.take t).drop ((f prev).length + 1) = L2.take t := by
          rw [← hlen1, List.drop_left' rfl]
        simp only [rdErr, seqRd, hnlt, ↓reduceIte, hpre, hdrop]
        rw [hL1, vChainOf_full C H (f prev)]

end Seq

/-! ## Fork chains, then a join chain -/

section Const

variable {It Q D : Type}

/-- **Fork chains, then a join**: the forks' items fixed, the join's items read off the chains before it. -/
def constThen (ls : List (List It)) (g : List (List (It × D)) → List It) : List (List (List (It × D)) → List It) :=
  ls.map (fun its (_ : List (List (It × D))) => its) ++ [g]

theorem seqChainsOC_queries (C : ChainEnc It Q D) (H : Q → D) (f : List (List (It × D)) → List It)
    (fs : List (List (List (It × D)) → List It)) (prev : List (List (It × D))) :
    OC.queries H (seqChainsOC C (f :: fs) prev)
      = OC.queries H (C.chainOC (f prev)) ++ OC.queries H (seqChainsOC C fs (prev ++ [C.chainFrom H [] (f prev)])) := by
  rw [seqChainsOC, OC.queries_bind, C.chainOC_run]

/-- **Every fork's and the join's queries are the verifier's.** -/
theorem seqConst_queries (C : ChainEnc It Q D) (H : Q → D) (g : List (List (It × D)) → List It) :
    ∀ (ls : List (List It)) (prev : List (List (It × D))),
      (∀ its ∈ ls, ∀ y ∈ OC.queries H (C.chainOC its), y ∈ OC.queries H (seqChainsOC C (constThen ls g) prev))
      ∧ ∀ y ∈ OC.queries H (C.chainOC (g (prev ++ ls.map (C.chainFrom H [])))),
          y ∈ OC.queries H (seqChainsOC C (constThen ls g) prev)
  | [], prev => by
    refine ⟨fun its h => absurd h List.not_mem_nil, fun y hy => ?_⟩
    rw [show constThen [] g = [g] from rfl, seqChainsOC_queries]
    rw [List.map_nil, List.append_nil] at hy
    exact List.mem_append_left _ hy
  | its :: ls, prev => by
    obtain ⟨ih1, ih2⟩ := seqConst_queries C H g ls (prev ++ [C.chainFrom H [] its])
    rw [show constThen (its :: ls) g = (fun _ => its) :: constThen ls g from rfl, seqChainsOC_queries]
    refine ⟨fun its' h y hy => ?_, fun y hy => ?_⟩
    · rcases List.mem_cons.mp h with rfl | h
      · exact List.mem_append_left _ hy
      · exact List.mem_append_right _ (ih1 its' h y hy)
    · refine List.mem_append_right _ (ih2 y ?_)
      rw [List.append_assoc, List.singleton_append]
      exact hy

/-- **The forks and the join make at most their chains' queries.** -/
theorem seqConst_bounded (C : ChainEnc It Q D) (g : List (List (It × D)) → List It) (L : ℕ)
    (hg : ∀ prev, (g prev).length + 1 ≤ L) :
    ∀ (ls : List (List It)) (prev : List (List (It × D))),
      (seqChainsOC C (constThen ls g) prev).Bounded ((ls.map (fun its => its.length + 1)).sum + L)
  | [], prev => by
    have h := (C.chainOC_bounded (g prev)).bind
      (fun τ => (show (seqChainsOC C ([] : List (List (List (It × D)) → List It)) (prev ++ [τ])).Bounded 0 from trivial))
    exact h.mono (by have := hg prev; simp only [List.map_nil, List.sum_nil, zero_add]; omega)
  | its :: ls, prev => by
    have h := (C.chainOC_bounded its).bind (fun τ => seqConst_bounded C g L hg ls (prev ++ [τ]))
    exact h.mono (by simp only [List.map_cons, List.sum_cons]; omega)

/-- **The charge along the forks and the join** is the forks' charges plus the join's. -/
theorem seqVSum_const (C : ChainEnc It Q D) (e : List (It × D) → It → ℝ≥0∞) (H : Q → D)
    (g : List (List (It × D)) → List It) : ∀ (ls : List (List It)) (prev : List (List (It × D))),
      seqVSum C e H (constThen ls g) prev
        = (ls.map (C.vSumFrom e H [])).sum + C.vSumFrom e H [] (g (prev ++ ls.map (C.chainFrom H [])))
  | [], prev => by
    show C.vSumFrom e H [] (g prev) + seqVSum C e H [] (prev ++ [C.chainFrom H [] (g prev)]) = _
    simp [seqVSum]
  | its :: ls, prev => by
    show C.vSumFrom e H [] its + seqVSum C e H (constThen ls g) (prev ++ [C.chainFrom H [] its]) = _
    rw [seqVSum_const C e H g ls, List.map_cons, List.sum_cons, List.map_cons, add_assoc, List.append_assoc,
      List.singleton_append]

end Const

/-! ## The tree's charge: each branch's rounds at their own errors -/

section TreeCharge

variable {X J M D B : Type}

/-- A branch's errors on the statements `X ⊕ J` after the trunk `x` (`0` on a trunk statement). -/
noncomputable def erB (er : B → X × J → List (M × List D) → M → ℝ≥0∞) (b : B) (x : X) :
    (X ⊕ J) → List (M × List D) → M → ℝ≥0∞ :=
  fun xj τ m => Sum.elim (fun _ => 0) (fun j' => er b (x, j') τ m) xj

/-- **The branch charge after the trunk `x`**: on a chain starting with the branch head `j`, `FSPathRbr.lean`'s `eW`
with the head's branch's schedule and errors. -/
noncomputable def eTr (brOf : J → B) (n : B → ℕ) (w : B → ℕ → ℕ) (hasMsg : B → ℕ → Bool) (m₀ : M)
    (er : B → X × J → List (M × List D) → M → ℝ≥0∞) (x : X) : List (TItem X J M × D) → TItem X J M → ℝ≥0∞
  | (PItem.stmt (Sum.inr j), d) :: rest, it =>
    eW (n (brOf j)) (w (brOf j)) (hasMsg (brOf j)) m₀ (erB er (brOf j) x) ((PItem.stmt (Sum.inr j), d) :: rest) it
  | _, _ => 0

/-- **The tree's charge of a chain item**: after the trunk, the branch charge (`0` elsewhere). -/
noncomputable def eT (brOf : J → B) (n : B → ℕ) (w : B → ℕ → ℕ) (hasMsg : B → ℕ → Bool) (m₀ : M)
    (er : B → X × J → List (M × List D) → M → ℝ≥0∞) : List (TItem X J M × D) → TItem X J M → ℝ≥0∞
  | (PItem.stmt (Sum.inl x), _) :: rest, it => eTr brOf n w hasMsg m₀ er x rest it
  | _, _ => 0

/-- The charge is at most the largest round error. -/
theorem eT_le (brOf : J → B) (n : B → ℕ) (w : B → ℕ → ℕ) (hasMsg : B → ℕ → Bool) (m₀ : M)
    (er : B → X × J → List (M × List D) → M → ℝ≥0∞) (εmax : ℝ≥0∞)
    (hε : ∀ b xj τ m, τ.length < n b → er b xj τ m ≤ εmax) (τ : List (TItem X J M × D)) (it : TItem X J M) :
    eT brOf n w hasMsg m₀ er τ it ≤ εmax := by
  unfold eT
  split
  · unfold eTr
    split
    · exact eW_le (fun xj τ' m hτ => by
        cases xj with
        | inl _ => exact zero_le
        | inr j' => exact hε _ _ _ _ hτ) _ _
    · exact zero_le
  · exact zero_le

/-- **The tree's state is round by round with the tree's charge** (`FSTreeRbr.lean`'s `liftT_round` with each round
at its own error: after the trunk item, `FSPathRbr.lean`'s `liftStW_roundT` for the branch). -/
theorem liftT_roundT (brOf : J → B) (b₀ : B) (n : B → ℕ) (w : B → ℕ → ℕ) (hw : ∀ b i, 0 < w b i)
    (hasMsg : B → ℕ → Bool) (m₀ : M) (St : B → X × J → List (M × List D) → Prop)
    (er : B → X × J → List (M × List D) → M → ℝ≥0∞) [Fintype D] [Nonempty D]
    (hR : ∀ b, RbrWideT (n b) (w b) (St b) (er b)) {Q : Type} (P : List (Q × D)) (τ : List (TItem X J M × D))
    (it : TItem X J M) (hlen : 2 ≤ τ.length)
    (hbd : ∃ hs : List (TItem X J M), τ.map Prod.fst
      = hs.flatMap (pSteps (n (brT brOf b₀ (τ.map Prod.fst))) (w (brT brOf b₀ (τ.map Prod.fst))) (hw _)).items)
    (hns : ¬ liftT brOf n w hasMsg m₀ St τ) :
    (PMF.uniformOfFintype (Fin ((pSteps (n (brT brOf b₀ (τ.map Prod.fst))) (w (brT brOf b₀ (τ.map Prod.fst)))
        (hw _)).wd it) → D)).toOuterMeasure
      {b | liftT brOf n w hasMsg m₀ St (τ ++ (pSteps (n (brT brOf b₀ (τ.map Prod.fst)))
        (w (brT brOf b₀ (τ.map Prod.fst))) (hw _)).ents it (List.ofFn b))} ≤ eT brOf n w hasMsg m₀ er τ it := by
  obtain ⟨e0, e1, rest, rfl⟩ : ∃ e0 e1 rest, τ = e0 :: e1 :: rest := by
    match τ, hlen with
    | e0 :: e1 :: rest, _ => exact ⟨e0, e1, rest, rfl⟩
  generalize hb : brT brOf b₀ ((e0 :: e1 :: rest).map Prod.fst) = b at hbd ⊢
  by_cases hm : ∃ x j, e0.1 = PItem.stmt (Sum.inl x) ∧ e1.1 = PItem.stmt (Sum.inr j)
  · obtain ⟨x, j, h0, h1⟩ := hm
    obtain ⟨i0, d0⟩ := e0
    obtain ⟨i1, d1⟩ := e1
    simp only at h0 h1
    subst h0 h1
    have hbj : brOf j = b := hb
    subst hbj
    let St' : List (Q × D) → (X ⊕ J) → List (M × List D) → Prop :=
      fun _ xj τ' => Sum.elim (fun _ => False) (fun j' => St (brOf j) (x, j') τ') xj
    have hR' : ∀ P', RbrWideT (n (brOf j)) (w (brOf j)) (St' P') (erB er (brOf j) x) := fun P' =>
      ⟨fun xj τ' m h1 h2 => by
        cases xj with
        | inl x' =>
          have hE : {b' : Fin (w (brOf j) τ'.length) → D | St' P' (Sum.inl x') (τ' ++ [(m, List.ofFn b')])} = ∅ :=
            Set.eq_empty_iff_forall_notMem.mpr (fun _ hb' => hb')
          rw [hE, MeasureTheory.measure_empty]
          exact zero_le
        | inr j' => exact (hR (brOf j)).round (x, j') τ' m h1 h2⟩
    have hbd' : ∃ hs : List (TItem X J M), ((PItem.stmt (Sum.inr j), d1) :: rest).map Prod.fst
        = hs.flatMap (pSteps (n (brOf j)) (w (brOf j)) (hw (brOf j))).items := by
      obtain ⟨hs, hhs⟩ := hbd
      obtain ⟨h0, hs', rfl⟩ : ∃ h0 hs', hs = h0 :: hs' := by
        cases hs with
        | nil => simp at hhs
        | cons h0 hs' => exact ⟨h0, hs', rfl⟩
      obtain ⟨r0, hr0⟩ := (pSteps (X := X ⊕ J) (M := M) (n (brOf j)) (w (brOf j)) (hw (brOf j))).items_cons h0
      rw [List.map_cons, List.flatMap_cons, hr0, List.cons_append, List.cons.injEq] at hhs
      obtain ⟨rfl, hhs⟩ := hhs
      rw [pSteps_items_stmt, List.cons.injEq] at hr0
      rw [← hr0.2, List.nil_append] at hhs
      exact ⟨hs', hhs⟩
    have key := liftStW_roundT (n := n (brOf j)) (w := w (brOf j)) (hasMsg := hasMsg (brOf j)) (m₀ := m₀)
      (hw (brOf j)) St' (erB er (brOf j) x) hR' P ((PItem.stmt (Sum.inr j), d1) :: rest) it (by simp) hbd'
      (fun h => hns h)
    refine le_of_eq_of_le ?_ key
    congr 1
  · have hE : {b' : Fin ((pSteps (n b) (w b) (hw b)).wd it) → D | liftT brOf n w hasMsg m₀ St
        ((e0 :: e1 :: rest) ++ (pSteps (n b) (w b) (hw b)).ents it (List.ofFn b'))} = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.mpr (fun b' hb' => hm ?_)
      rw [Set.mem_ofPred_eq, List.cons_append, List.cons_append, liftT_cons_cons] at hb'
      obtain ⟨x, j, h0, h1, -⟩ := hb'
      exact ⟨x, j, h0, h1⟩
    rw [hE, MeasureTheory.measure_empty]
    exact zero_le

end TreeCharge

/-! ## The verifier's charge along a branch chain -/

section ChargeSum

variable {It Q D : Type}

/-- Dropping a first entry that the charge ignores. -/
theorem vSumFrom_cons_shift (C : ChainEnc It Q D) (e e' : List (It × D) → It → ℝ≥0∞) (H : Q → D) (p : It × D)
    (he : ∀ τ it, e (p :: τ) it = e' τ it) :
    ∀ (τ : List (It × D)) (its : List It), τ ≠ [] → C.vSumFrom e H (p :: τ) its = C.vSumFrom e' H τ its
  | _, [], _ => rfl
  | τ, it :: its, hτ => by
    have hl : C.lastD H (p :: τ) = C.lastD H τ := by
      obtain ⟨b, l, rfl⟩ := List.exists_cons_of_ne_nil hτ
      simp [ChainEnc.lastD]
    rw [ChainEnc.vSumFrom, ChainEnc.vSumFrom, he, hl, List.cons_append,
      vSumFrom_cons_shift C e e' H p he _ its (by simp)]

/-- Two charges that agree on every extension of `τ₀` charge alike from `τ₀`. -/
theorem vSumFrom_congr_from (C : ChainEnc It Q D) (e e' : List (It × D) → It → ℝ≥0∞) (H : Q → D)
    (τ₀ : List (It × D)) (he : ∀ τ' it, e (τ₀ ++ τ') it = e' (τ₀ ++ τ') it) :
    ∀ (τ' : List (It × D)) (its : List It), C.vSumFrom e H (τ₀ ++ τ') its = C.vSumFrom e' H (τ₀ ++ τ') its
  | _, [] => rfl
  | τ', it :: its => by
    rw [ChainEnc.vSumFrom, ChainEnc.vSumFrom, he, List.append_assoc, vSumFrom_congr_from C e e' H τ₀ he _ its]

end ChargeSum

/-- Two errors that agree at the statements read give the same transcript sum. -/
theorem trSumFrom_congr {X₁ X₂ M D : Type} (er₁ : X₁ → List (M × List D) → M → ℝ≥0∞)
    (er₂ : X₂ → List (M × List D) → M → ℝ≥0∞) (x₁ : X₁) (x₂ : X₂) (h : ∀ τ m, er₁ x₁ τ m = er₂ x₂ τ m) :
    ∀ (ptr τ : List (M × List D)), trSumFrom er₁ x₁ ptr τ = trSumFrom er₂ x₂ ptr τ
  | _, [] => rfl
  | ptr, r :: rs => by rw [trSumFrom, trSumFrom, h, trSumFrom_congr er₁ er₂ x₁ x₂ h _ rs]

section TreeSum

variable {X J M D B : Type}

/-- **The verifier's charge along a branch chain is at most the branch's bound**: the trunk and the head are charged
nothing; the rounds are charged their own errors along the transcript they read (`vSumFrom_roundHeads`). -/
theorem tree_vSum_le (T : Tree X J M D B) (er : B → X × J → List (M × List D) → M → ℝ≥0∞) (Bb : B → ℝ≥0∞)
    (hBb : ∀ b xj τ, τ.length ≤ T.n b → trSumFrom (er b) xj [] τ ≤ Bb b)
    (G : Option (D × TItem X J M) → D) (x : X) (j : J) (ms : List M) :
    (freeEnc (X ⊕ J) M D).vSumFrom (eT T.brOf T.n T.w T.hasMsg T.m₀ er) G [] (T.items (T.brOf j) x j ms)
      ≤ Bb (T.brOf j) := by
  set C := freeEnc (X ⊕ J) M D with hC
  rw [show T.items (T.brOf j) x j ms = PItem.stmt (Sum.inl x) :: PItem.stmt (Sum.inr j)
      :: (roundHeads (T.w (T.brOf j)) (T.hasMsg (T.brOf j)) 0 (ms.take (T.n (T.brOf j)))).flatMap
        (pSteps (T.n (T.brOf j)) (T.w (T.brOf j)) (T.w_pos (T.brOf j))).items
    from tHeads_items _ _ (T.w_pos _) _ x j ms]
  rw [ChainEnc.vSumFrom, List.nil_append, ChainEnc.vSumFrom]
  set d0 := G (C.link (C.lastD G []) (PItem.stmt (Sum.inl x))) with hd0
  set d1 := G (C.link (C.lastD G [(PItem.stmt (Sum.inl x), d0)]) (PItem.stmt (Sum.inr j))) with hd1
  have h0 : eT T.brOf T.n T.w T.hasMsg T.m₀ er [] (PItem.stmt (Sum.inl x)) = 0 := rfl
  have h1 : eT T.brOf T.n T.w T.hasMsg T.m₀ er [(PItem.stmt (Sum.inl x), d0)] (PItem.stmt (Sum.inr j)) = 0 := rfl
  rw [h0, h1, zero_add, zero_add, List.singleton_append,
    vSumFrom_cons_shift C (eT T.brOf T.n T.w T.hasMsg T.m₀ er) (eTr T.brOf T.n T.w T.hasMsg T.m₀ er x) G
      (PItem.stmt (Sum.inl x), d0) (fun _ _ => rfl) _ _ (by simp)]
  have hcg := vSumFrom_congr_from C (eTr T.brOf T.n T.w T.hasMsg T.m₀ er x)
    (eW (T.n (T.brOf j)) (T.w (T.brOf j)) (T.hasMsg (T.brOf j)) T.m₀ (erB er (T.brOf j) x)) G
    [(PItem.stmt (Sum.inr j), d1)] (fun _ _ => rfl) []
    ((roundHeads (T.w (T.brOf j)) (T.hasMsg (T.brOf j)) 0 (ms.take (T.n (T.brOf j)))).flatMap
      (pSteps (T.n (T.brOf j)) (T.w (T.brOf j)) (T.w_pos (T.brOf j))).items)
  rw [List.append_nil] at hcg
  rw [hcg]
  obtain ⟨new, hlen, hsum⟩ := vSumFrom_roundHeads (n := T.n (T.brOf j)) (w := T.w (T.brOf j))
    (hasMsg := T.hasMsg (T.brOf j)) (m₀ := T.m₀) (T.w_pos (T.brOf j)) C (erB er (T.brOf j) x) G (Sum.inr j) d1
    (ms.take (T.n (T.brOf j))) 0 [] [] rfl rfl (by rw [List.length_take, zero_add]; exact min_le_left _ _)
  rw [hsum, trSumFrom_congr (erB er (T.brOf j) x) (er (T.brOf j)) (Sum.inr j) (x, j) (fun _ _ => rfl)]
  exact hBb _ _ _ (by rw [hlen, List.length_take]; exact min_le_left _ _)

end TreeSum

/-! ## The tree on a code chain, each round at its own error -/

section TreeCodec

variable {X J M D B It Q : Type} [Fintype Q] [DecidableEq Q] [Fintype D] [Nonempty D] [DecidableEq D]

/-- **Fiat–Shamir soundness of a tree of chains on a code chain, each round charged its own error** (`FSTreeCodec.lean`'s
`fs_tree_codec_sound` with the count of `chain_sound_sched`). Every branch is round-by-round sound with per-round
errors `er b ≤ εmax` (`RbrWideT`), whose sums along every transcript of the branch are at most `Bb b`. A false
statement dooms some fork at its start (`hstart`); a fork that ends doomed and is accepted dooms the join at its start
(`hhand`); the join's verifier rejects when the join ends doomed (`hfinal`). A prover making at most `q` hash queries
gets the tree verifier on `C`'s chains to accept a false statement with probability at most
`q·εmax + (Σ_{k < nf} Bb (fk k) + Bb jn) + collBound (q + ℓT) D + collBound (q + ℓT + 1) D`: the prover's queries at
the largest error, the verifier's own hash positions each at its own round's error (no `ℓT·ε` term). The query-free
term sums the round errors along EVERY verifier chain (all forks and the join); it is not the tighter hand-off-path sum
(the doomed fork and the join only), which would need a state across the chains (a cross-chain zone). -/
theorem tree_codec_sound_pos (T : Tree X J M D B) {K : ℕ} (cd : PCodec (X ⊕ J) M It K)
    (hK : ∀ b, ctr (T.w b) (T.n b) ≤ K) (C : ChainEnc It Q D) {Mf : Type} {Lg : X → Prop}
    (accF : ℕ → X × J → List (M × List D) → Mf → Prop) (accJ : X × J → List (M × List D) → Mf → Prop)
    (St : B → X × J → List (M × List D) → Prop) (er : B → X × J → List (M × List D) → M → ℝ≥0∞)
    (hR : ∀ b, RbrWideT (T.n b) (T.w b) (St b) (er b)) (εmax : ℝ≥0∞)
    (hε : ∀ b xj τ m, τ.length < T.n b → er b xj τ m ≤ εmax) (Bb : B → ℝ≥0∞)
    (hBb : ∀ b xj τ, τ.length ≤ T.n b → trSumFrom (er b) xj [] τ ≤ Bb b)
    (hstart : ∀ x, ¬ Lg x → ∃ k < T.nf, ¬ St (T.fk k) (x, T.fkHead k) [])
    (hhand : ∀ x (τs : List (List (TItem X J M × D))) k τ ptr mf, k < T.nf → τs[k]? = some τ →
      T.decode (T.fk k) τ = some (ptr, none, []) → ptr.length = T.n (T.fk k) →
      ¬ St (T.fk k) (x, T.fkHead k) ptr → accF k (x, T.fkHead k) ptr mf → ¬ St T.jn (x, T.joinOf x τs) [])
    (hfinal : ∀ x j ptr mf, ptr.length = T.n T.jn → ¬ St T.jn (x, j) ptr → ¬ accJ (x, j) ptr mf)
    (q : ℕ) (A : OC Q D (X × (ℕ → List M) × List M × Mf)) (hA : A.Bounded q) :
    prH (fun H => ¬ Lg (A.run H).1
        ∧ T.AcceptsC cd C accF accJ H (A.run H).1 (A.run H).2.1 (A.run H).2.2.1 (A.run H).2.2.2)
      ≤ (q : ℝ≥0∞) * εmax + (∑ k ∈ range T.nf, Bb (T.fk k) + Bb T.jn)
        + collBound (q + T.ℓT) D + collBound (q + T.ℓT + 1) D := by
  classical
  let S' : B → Steps It := fun b => cd.steps (T.n b) (T.w b) (T.w_pos b) (hK b)
  let br' : List It → B := fun its => brT T.brOf T.jn (its.map cd.view)
  let St' : List (Q × D) → List (It × D) → Prop :=
    fun _ τ => liftT T.brOf T.n T.w T.hasMsg T.m₀ St (τ.map (Prod.map cd.view id))
  let e' : List (It × D) → It → ℝ≥0∞ :=
    fun τ it => eT T.brOf T.n T.w T.hasMsg T.m₀ er (τ.map (Prod.map cd.view id)) (cd.view it)
  let headsC : B → X → J → List M → List It := fun b x j ms => (T.heads b x j ms).map cd.enc
  have hitemsC : ∀ b x j ms, (headsC b x j ms).flatMap (S' b).items = T.itemsC cd b x j ms := fun b x j ms =>
    cd.flatMap_steps_enc (T.n b) (T.w b) (T.w_pos b) (hK b) _ (T.heads_faithful cd (hK b) x j ms)
  have hkey : ∀ b x j ms, ((headsC b x j ms).take 2).flatMap (S' b).items
      = [cd.enc (PItem.stmt (Sum.inl x)), cd.enc (PItem.stmt (Sum.inr j))] := by
    intro b x j ms
    show ([cd.enc (PItem.stmt (Sum.inl x)), cd.enc (PItem.stmt (Sum.inr j))] : List It).flatMap (S' b).items = _
    rw [List.flatMap_cons, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      cd.steps_items_enc (T.n b) (T.w b) (T.w_pos b) (hK b) _ (cd.view_stmt _),
      cd.steps_items_enc (T.n b) (T.w b) (T.w_pos b) (hK b) _ (cd.view_stmt _), pSteps_items_stmt, pSteps_items_stmt]
    rfl
  -- the chains the verifier hashes: every fork, then the join with the head computed from the forks
  let chains : (Q → D) → (X × (ℕ → List M) × List M × Mf) → List (B × List It) := fun H o =>
    (List.range T.nf).map (fun k => (T.fk k, headsC (T.fk k) o.1 (T.fkHead k) (o.2.1 k)))
      ++ [(T.jn, headsC T.jn o.1 (T.joinHeadC cd C H o.1 o.2.1) o.2.2.1)]
  have hmem : ∀ H o c, c ∈ chains H o → (∃ k < T.nf, c = (T.fk k, headsC (T.fk k) o.1 (T.fkHead k) (o.2.1 k)))
      ∨ c = (T.jn, headsC T.jn o.1 (T.joinHeadC cd C H o.1 o.2.1) o.2.2.1) := by
    intro H o c hc
    rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hc
      exact Or.inl ⟨k, List.mem_range.mp hk, rfl⟩
    · exact Or.inr (List.mem_singleton.mp hc)
  have hlenC : ∀ b x j ms, (T.itemsC cd b x j ms).length ≤ ℓW (T.n b) (T.w b) + 1 := fun b x j ms => by
    rw [Tree.itemsC, List.length_map]
    exact T.items_length_le b x j ms
  have hℓ : ∀ H o, ∀ c ∈ chains H o, (c.2.flatMap (S' c.1).items).length ≤ T.ℓT := by
    intro H o c hc
    rcases hmem H o c hc with ⟨k, hk, rfl⟩ | rfl
    · show ((headsC (T.fk k) o.1 (T.fkHead k) (o.2.1 k)).flatMap (S' (T.fk k)).items).length ≤ T.ℓT
      rw [hitemsC]
      exact le_trans (hlenC (T.fk k) o.1 (T.fkHead k) (o.2.1 k)) (by have := T.fork_le_ℓT hk; omega)
    · show ((headsC T.jn o.1 (T.joinHeadC cd C H o.1 o.2.1) o.2.2.1).flatMap (S' T.jn).items).length ≤ T.ℓT
      rw [hitemsC]
      exact le_trans (hlenC T.jn o.1 (T.joinHeadC cd C H o.1 o.2.1) o.2.2.1) (by have := T.join_le_ℓT; omega)
  have hbr : ∀ H o, ∀ c ∈ chains H o, ∀ its : List It, br' ((c.2.take 2).flatMap (S' c.1).items ++ its) = c.1 := by
    intro H o c hc its
    rcases hmem H o c hc with ⟨k, hk, rfl⟩ | rfl
    · show br' (((headsC (T.fk k) o.1 (T.fkHead k) (o.2.1 k)).take 2).flatMap (S' (T.fk k)).items ++ its) = T.fk k
      rw [hkey]
      show brT T.brOf T.jn (cd.view (cd.enc (PItem.stmt (Sum.inl o.1)))
        :: cd.view (cd.enc (PItem.stmt (Sum.inr (T.fkHead k)))) :: its.map cd.view) = T.fk k
      rw [cd.view_stmt, cd.view_stmt]
      exact T.br_fk k
    · show br' (((headsC T.jn o.1 (T.joinHeadC cd C H o.1 o.2.1) o.2.2.1).take 2).flatMap (S' T.jn).items ++ its)
        = T.jn
      rw [hkey]
      show brT T.brOf T.jn (cd.view (cd.enc (PItem.stmt (Sum.inl o.1)))
        :: cd.view (cd.enc (PItem.stmt (Sum.inr (T.joinHeadC cd C H o.1 o.2.1)))) :: its.map cd.view) = T.jn
      rw [cd.view_stmt, cd.view_stmt]
      exact T.br_jn _ _
  -- the verifier: the forks' chains, then the join's, one after another
  let gJ : (X × (ℕ → List M) × List M × Mf) → List (List (It × D)) → List It := fun o prev =>
    T.itemsC cd T.jn o.1 (T.joinOf o.1 (prev.map (fun τ => τ.map (Prod.map cd.view id)))) o.2.2.1
  let fsOf : (X × (ℕ → List M) × List M × Mf) → List (List (List (It × D)) → List It) := fun o =>
    constThen (T.forkItemsC cd o.1 o.2.1) (gJ o)
  let V : (X × (ℕ → List M) × List M × Mf) → OC Q D (List (List (It × D))) := fun o => seqChainsOC C (fsOf o) []
  have hjoinItems : ∀ H o, gJ o ([] ++ (T.forkItemsC cd o.1 o.2.1).map (C.chainFrom H []))
      = T.itemsC cd T.jn o.1 (T.joinHeadC cd C H o.1 o.2.1) o.2.2.1 := fun H o => by
    rw [List.nil_append]
    rfl
  have hqV : ∀ H o, ∀ c ∈ chains H o, ∀ y ∈ OC.queries H (C.chainOC (c.2.flatMap (S' c.1).items)),
      y ∈ OC.queries H (V o) := by
    intro H o c hc y hy
    obtain ⟨hF, hJ⟩ := seqConst_queries C H (gJ o) (T.forkItemsC cd o.1 o.2.1) []
    rcases hmem H o c hc with ⟨k, hk, rfl⟩ | rfl
    · have hy' : y ∈ OC.queries H (C.chainOC (T.itemsC cd (T.fk k) o.1 (T.fkHead k) (o.2.1 k))) := by
        rw [← hitemsC]
        exact hy
      exact hF _ (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩) y hy'
    · have hy' : y ∈ OC.queries H (C.chainOC (T.itemsC cd T.jn o.1 (T.joinHeadC cd C H o.1 o.2.1) o.2.2.1)) := by
        rw [← hitemsC]
        exact hy
      rw [← hjoinItems] at hy'
      exact hJ y hy'
  have hV : ∀ o, (V o).Bounded T.ℓT := by
    intro o
    have h1 : ((T.forkItemsC cd o.1 o.2.1).map (fun its => its.length + 1)).sum
        ≤ ((List.range T.nf).map (fun k => ℓW (T.n (T.fk k)) (T.w (T.fk k)) + 2)).sum := by
      rw [Tree.forkItemsC, List.map_map]
      refine sum_map_range_le _ _ (fun k => ?_) T.nf
      have := hlenC (T.fk k) o.1 (T.fkHead k) (o.2.1 k)
      simp only [Function.comp]
      omega
    exact (seqConst_bounded C (gJ o) (ℓW (T.n T.jn) (T.w T.jn) + 2)
      (fun prev => by
        have := hlenC T.jn o.1 (T.joinOf o.1 (prev.map (fun τ => τ.map (Prod.map cd.view id)))) o.2.2.1
        show (T.itemsC cd T.jn o.1 (T.joinOf o.1 (prev.map (fun τ => τ.map (Prod.map cd.view id)))) o.2.2.1).length + 1
          ≤ _
        omega) _ []).mono (by unfold Tree.ℓT; omega)
  -- the round bound: the tree's charge
  have hround : ∀ (P : List (Q × D)) (τ : List (It × D)) (it : It), 2 ≤ τ.length →
      (∃ hs : List It, τ.map Prod.fst = hs.flatMap (S' (br' (τ.map Prod.fst))).items) → ¬ St' P τ →
      (PMF.uniformOfFintype (Fin ((S' (br' (τ.map Prod.fst))).wd it) → D)).toOuterMeasure
        {b | St' P (τ ++ (S' (br' (τ.map Prod.fst))).ents it (List.ofFn b))} ≤ e' τ it := by
    intro P τ it hlen hbd hns
    have hbr_eq : brT T.brOf T.jn ((τ.map (Prod.map cd.view id)).map Prod.fst) = br' (τ.map Prod.fst) := by
      show _ = brT T.brOf T.jn ((τ.map Prod.fst).map cd.view)
      rw [List.map_map, List.map_map]
      exact congrArg _ (List.map_congr_left (fun p _ => by simp))
    generalize hb : br' (τ.map Prod.fst) = b at hbd ⊢
    rw [hb] at hbr_eq
    have hbd' : ∃ hs : List (TItem X J M), (τ.map (Prod.map cd.view id)).map Prod.fst
        = hs.flatMap (pSteps (T.n (brT T.brOf T.jn ((τ.map (Prod.map cd.view id)).map Prod.fst)))
          (T.w (brT T.brOf T.jn ((τ.map (Prod.map cd.view id)).map Prod.fst)))
          (T.w_pos (brT T.brOf T.jn ((τ.map (Prod.map cd.view id)).map Prod.fst)))).items := by
      rw [hbr_eq]
      obtain ⟨hs, hhs⟩ := hbd
      refine ⟨hs.map cd.view, ?_⟩
      rw [← cd.flatMap_steps_view (T.n b) (T.w b) (T.w_pos b) (hK b) hs, ← hhs, List.map_map, List.map_map]
      exact List.map_congr_left (fun p _ => by simp)
    have key := liftT_roundT T.brOf T.jn T.n T.w T.w_pos T.hasMsg T.m₀ St er hR P (τ.map (Prod.map cd.view id))
      (cd.view it) (by rw [List.length_map]; exact hlen) hbd' hns
    rw [hbr_eq] at key
    have hset : ∀ b' : Fin ((S' b).wd it) → D, St' P (τ ++ (S' b).ents it (List.ofFn b'))
        ↔ liftT T.brOf T.n T.w T.hasMsg T.m₀ St (τ.map (Prod.map cd.view id)
          ++ (pSteps (T.n b) (T.w b) (T.w_pos b)).ents (cd.view it) (List.ofFn b')) := by
      intro b'
      show liftT T.brOf T.n T.w T.hasMsg T.m₀ St ((τ ++ (S' b).ents it (List.ofFn b')).map (Prod.map cd.view id)) ↔ _
      rw [List.map_append, cd.steps_ents_view (T.n b) (T.w b) (T.w_pos b) (hK b) it (List.ofFn b')
        (by rw [List.length_ofFn]; exact le_rfl)]
    have hsetEq : {b' : Fin ((S' b).wd it) → D | St' P (τ ++ (S' b).ents it (List.ofFn b'))}
        = {b' | liftT T.brOf T.n T.w T.hasMsg T.m₀ St (τ.map (Prod.map cd.view id)
          ++ (pSteps (T.n b) (T.w b) (T.w_pos b)).ents (cd.view it) (List.ofFn b'))} := Set.ext hset
    rw [hsetEq]
    exact key
  -- the reader and the verifier's charge
  let rd : (X × (ℕ → List M) × List M × Mf) → List (Q × D) → Option (List (It × D)) := fun o P => seqRd (fsOf o) [] P
  have hrd : ∀ (H : Q → D) (o : X × (ℕ → List M) × List M × Mf) (t : ℕ) (en : Q × D),
      ((V o).runLog H).2[t]? = some en → ∀ ρ, rd o (((V o).runLog H).2.take t) = some ρ →
        ∀ d it, C.ldec en.1 = some (d, it) → ρ.length ≤ T.ℓT ∧ C.lastD H ρ = d
          ∧ ∃ qs, C.Chain H ρ qs ∧ ∀ z ∈ qs, z ∈ (((V o).runLog H).2.take t).map Prod.fst := by
    intro H o
    refine seqRd_ok C T.ℓT H (fsOf o) [] (fun f hf prev => ?_)
    rcases List.mem_append.mp hf with hf | hf
    · obtain ⟨its, hits, rfl⟩ := List.mem_map.mp hf
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hits
      exact le_trans (hlenC (T.fk k) o.1 (T.fkHead k) (o.2.1 k))
        (by have := T.fork_le_ℓT (List.mem_range.mp hk); omega)
    · rw [List.mem_singleton.mp hf]
      exact le_trans (hlenC T.jn o.1 _ o.2.2.1) (by have := T.join_le_ℓT; omega)
  have hchain : ∀ (H : Q → D) (b : B) (x : X) (j : J) (ms : List M), T.brOf j = b →
      C.vSumFrom e' H [] (T.itemsC cd b x j ms) ≤ Bb b := by
    intro H b x j ms hj
    subst hj
    have h := cd.vSumFrom_enc C H (eT T.brOf T.n T.w T.hasMsg T.m₀ er) (T.items (T.brOf j) x j ms) []
      (by simp) (T.items_faithful cd (hK _) x j ms)
    rw [List.map_nil] at h
    show C.vSumFrom e' H [] ((T.items (T.brOf j) x j ms).map cd.enc) ≤ _
    rw [h]
    exact tree_vSum_le T er Bb hBb (cd.hOf C H) x j ms
  have hB : ∀ (H : Q → D) (o : X × (ℕ → List M) × List M × Mf),
      ∑ t ∈ range T.ℓT, gpos (rdErr C e' εmax rd o) ((V o).runLog H).2 t ≤ ∑ k ∈ range T.nf, Bb (T.fk k) + Bb T.jn := by
    intro H o
    have hsum := seqRd_sum C e' εmax H (fsOf o) [] T.ℓT (OC.runLog_length_le H _ T.ℓT (hV o))
    rw [show (∑ t ∈ range T.ℓT, gpos (rdErr C e' εmax rd o) ((V o).runLog H).2 t)
        = ∑ t ∈ range T.ℓT, gpos (rdErr C e' εmax (fun (_ : Unit) (P : List (Q × D)) => seqRd (fsOf o) [] P) ())
          ((seqChainsOC C (fsOf o) []).runLog H).2 t from rfl, hsum, seqVSum_const, hjoinItems]
    refine add_le_add ?_ (hchain H T.jn o.1 _ o.2.2.1 (T.br_jn _ _))
    rw [Tree.forkItemsC, List.map_map, IOPComponent.lsum_map_range]
    exact Finset.sum_le_sum (fun k _ => hchain H (T.fk k) o.1 (T.fkHead k) (o.2.1 k) (T.br_fk k))
  have he : ∀ τ it, e' τ it ≤ εmax := fun τ it => eT_le T.brOf T.n T.w T.hasMsg T.m₀ er εmax hε _ _
  have key := chain_sound_sched C S' br' T.jn St' 2 e' εmax he hround
    (fun _ _ _ _ _ _ _ _ _ _ => ⟨Iff.rfl, fun _ _ => Iff.rfl⟩) V T.ℓT hV chains T.ℓT hℓ hbr hqV rd hrd
    (∑ k ∈ range T.nf, Bb (T.fk k) + Bb T.jn) hB q A hA
  refine le_trans (MeasureTheory.measure_mono ?_) key
  rintro H ⟨hL, hF, hlenJ, ptrJ, hdecJ, haccJ⟩
  have hview2 : ∀ b x j ms, (C.chainFrom H [] (((headsC b x j ms).take 2).flatMap (S' b).items)).map
      (Prod.map cd.view id) = (freeEnc (X ⊕ J) M D).chainFrom (cd.hOf C H) []
        (((T.heads b x j ms).take 2).flatMap (T.steps b).items) := by
    intro b x j ms
    rw [hkey b x j ms, show ((T.heads b x j ms).take 2).flatMap (T.steps b).items
      = [PItem.stmt (Sum.inl x), PItem.stmt (Sum.inr j)] from tHeads_take_two (T.n b) (T.w b) (T.w_pos b) (T.hasMsg b)
        x j ms]
    exact cd.chain_view C H [PItem.stmt (Sum.inl x), PItem.stmt (Sum.inr j)] (by
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> exact cd.view_stmt _)
  have hjoin := T.joinHeadC_eq cd C hK H (A.run H).1 (A.run H).2.1
  obtain ⟨k, hk, hk0⟩ := hstart _ hL
  obtain ⟨hlen_k, ptr_k, hdec_k, hacc_k⟩ := hF k hk
  have hdec_k' : T.decode (T.fk k) ((freeEnc (X ⊕ J) M D).chainFrom (cd.hOf C H) []
      (T.items (T.fk k) (A.run H).1 (T.fkHead k) ((A.run H).2.1 k))) = some (ptr_k, none, []) := by
    rw [← T.chain_view_items cd C (hK _) H]
    exact hdec_k
  have hdecJ' : T.decode T.jn ((freeEnc (X ⊕ J) M D).chainFrom (cd.hOf C H) []
      (T.items T.jn (A.run H).1 (T.joinHead (freeEnc (X ⊕ J) M D) (cd.hOf C H) (A.run H).1 (A.run H).2.1)
        (A.run H).2.2.1)) = some (ptrJ, none, []) := by
    rw [← hjoin, ← T.chain_view_items cd C (hK _) H]
    exact hdecJ
  by_cases halive : St (T.fk k) ((A.run H).1, T.fkHead k) ptr_k
  · -- fork `k` was doomed at its start and is not at its end
    refine ⟨(T.fk k, headsC (T.fk k) (A.run H).1 (T.fkHead k) ((A.run H).2.1 k)),
      List.mem_append_left _ (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩), ?_, ?_⟩
    · show ¬ liftT T.brOf T.n T.w T.hasMsg T.m₀ St ((C.chainFrom H []
        (((headsC (T.fk k) (A.run H).1 (T.fkHead k) ((A.run H).2.1 k)).take 2).flatMap (S' (T.fk k)).items)).map
          (Prod.map cd.view id))
      rw [hview2]
      exact (T.liftT_two (freeEnc (X ⊕ J) M D) St (cd.hOf C H) (T.fk k) (A.run H).1 (T.fkHead k)
        ((A.run H).2.1 k)).not.mpr (by rw [T.br_fk k]; exact hk0)
    · show liftT T.brOf T.n T.w T.hasMsg T.m₀ St ((C.chainFrom H []
        ((headsC (T.fk k) (A.run H).1 (T.fkHead k) ((A.run H).2.1 k)).flatMap (S' (T.fk k)).items)).map
          (Prod.map cd.view id))
      rw [hitemsC, T.chain_view_items cd C (hK _) H]
      have hd : rDecodeW (T.n (T.fk k)) (T.w (T.fk k)) (T.hasMsg (T.fk k)) T.m₀
          (((freeEnc (X ⊕ J) M D).chainFrom (cd.hOf C H) []
            (T.items (T.fk k) (A.run H).1 (T.fkHead k) ((A.run H).2.1 k))).drop 2) = some (ptr_k, none, []) :=
        hdec_k'
      exact (T.liftT_chain (freeEnc (X ⊕ J) M D) St (cd.hOf C H) (T.fk k) (A.run H).1 (T.fkHead k)
        ((A.run H).2.1 k)).mpr (by rw [T.br_fk k, hd]; exact halive)
  · -- fork `k` ends doomed and is accepted: the join starts doomed, and ends accepted
    have hlp := T.decode_length (freeEnc (X ⊕ J) M D) (cd.hOf C H) (T.fk k) _ (T.fkHead k) _ ptr_k hlen_k hdec_k'
    have hτk : (T.forkChains (freeEnc (X ⊕ J) M D) (cd.hOf C H) (A.run H).1 (A.run H).2.1)[k]?
        = some (T.forkChain (freeEnc (X ⊕ J) M D) (cd.hOf C H) (A.run H).1 k ((A.run H).2.1 k)) := by
      simp [Tree.forkChains, Tree.forkItems, Tree.forkChain, hk]
    have hJ0 := hhand _ (T.forkChains (freeEnc (X ⊕ J) M D) (cd.hOf C H) (A.run H).1 (A.run H).2.1) k _ ptr_k _ hk
      hτk hdec_k' hlp halive hacc_k
    have hlJ := T.decode_length (freeEnc (X ⊕ J) M D) (cd.hOf C H) T.jn _ _ _ ptrJ hlenJ hdecJ'
    rw [hjoin] at haccJ
    have hJalive : St T.jn ((A.run H).1, T.joinHead (freeEnc (X ⊕ J) M D) (cd.hOf C H) (A.run H).1 (A.run H).2.1)
        ptrJ := by
      by_contra h
      exact hfinal _ _ _ _ hlJ h haccJ
    refine ⟨(T.jn, headsC T.jn (A.run H).1 (T.joinHeadC cd C H (A.run H).1 (A.run H).2.1) (A.run H).2.2.1),
      List.mem_append_right _ (List.mem_singleton_self _), ?_, ?_⟩
    · show ¬ liftT T.brOf T.n T.w T.hasMsg T.m₀ St ((C.chainFrom H []
        (((headsC T.jn (A.run H).1 (T.joinHeadC cd C H (A.run H).1 (A.run H).2.1) (A.run H).2.2.1).take 2).flatMap
          (S' T.jn).items)).map (Prod.map cd.view id))
      rw [hview2, hjoin]
      exact (T.liftT_two (freeEnc (X ⊕ J) M D) St (cd.hOf C H) T.jn (A.run H).1
        (T.joinHead (freeEnc (X ⊕ J) M D) (cd.hOf C H) (A.run H).1 (A.run H).2.1) (A.run H).2.2.1).not.mpr
        (by rw [T.br_joinHead (freeEnc (X ⊕ J) M D)]; exact hJ0)
    · show liftT T.brOf T.n T.w T.hasMsg T.m₀ St ((C.chainFrom H []
        ((headsC T.jn (A.run H).1 (T.joinHeadC cd C H (A.run H).1 (A.run H).2.1) (A.run H).2.2.1).flatMap
          (S' T.jn).items)).map (Prod.map cd.view id))
      rw [hitemsC, T.chain_view_items cd C (hK _) H, hjoin]
      have hd : rDecodeW (T.n T.jn) (T.w T.jn) (T.hasMsg T.jn) T.m₀
          (((freeEnc (X ⊕ J) M D).chainFrom (cd.hOf C H) [] (T.items T.jn (A.run H).1
            (T.joinHead (freeEnc (X ⊕ J) M D) (cd.hOf C H) (A.run H).1 (A.run H).2.1) (A.run H).2.2.1)).drop 2)
          = some (ptrJ, none, []) := hdecJ'
      exact (T.liftT_chain (freeEnc (X ⊕ J) M D) St (cd.hOf C H) T.jn (A.run H).1
        (T.joinHead (freeEnc (X ⊕ J) M D) (cd.hOf C H) (A.run H).1 (A.run H).2.1) (A.run H).2.2.1).mpr
        (by rw [T.br_joinHead (freeEnc (X ⊕ J) M D), hd]; exact hJalive)

end TreeCodec

/-! ## Components on the tree, each round at its own error -/

section ForkPos

variable {X J M D B It Q : Type} [Fintype Q] [DecidableEq Q] [Fintype D] [Nonempty D] [DecidableEq D]

/-- **The tree's error with each round at its own error**, a function of the parameters (D103): the prover's queries
at the largest round error, the verifier's own positions at the branches' round-error sums `Bt`, and the collision terms
at the tree's query budget `ℓT`. -/
noncomputable def forkErrPos (D : Type) [Fintype D] (ℓT : ℕ) (q : ℕ) (εmax Bt : ℝ≥0∞) : ℝ≥0∞ :=
  (q : ℝ≥0∞) * εmax + Bt + collBound (q + ℓT) D + collBound (q + ℓT + 1) D

/-- **Fiat–Shamir soundness of components on a tree of code chains, each round at its own error** (`Lib/Fork.lean`'s
`fork_sound` with the count of `chain_sound_sched`): the bound is `forkErrPos` at
`Bt = Σ_{k < nf} Σ_i err_{fk k} i + Σ_i err_{jn} i`, in place of `(q + ℓT)·ε`. `Bt` sums every verifier chain (all
forks and the join), not the tighter hand-off-path sum, which would need a cross-chain zone state. -/
theorem fork_sound_pos (T : Tree X J M D B) {K : ℕ} (cd : PCodec (X ⊕ J) M It K)
    (hK : ∀ b, ctr (T.w b) (T.n b) ≤ K) (C : ChainEnc It Q D) {Mf : Type} {Lg : X → Prop}
    (comp : B → IOPComponent (X × J) M D) (hn : ∀ b, T.n b = (comp b).rounds) (hw : ∀ b, T.w b = (comp b).width)
    (εmax : ℝ≥0∞) (hε : ∀ b i, i < (comp b).rounds → (comp b).err i ≤ εmax)
    (accF : ℕ → X × J → List (M × List D) → Mf → Prop)
    (hstart : ∀ x, ¬ Lg x → ∃ k < T.nf, ¬ (comp (T.fk k)).state (x, T.fkHead k) [])
    (hhand : ∀ x (τs : List (List (TItem X J M × D))) k τ ptr mf, k < T.nf → τs[k]? = some τ →
      T.decode (T.fk k) τ = some (ptr, none, []) → ptr.length = T.n (T.fk k) →
      ¬ (comp (T.fk k)).state (x, T.fkHead k) ptr → accF k (x, T.fkHead k) ptr mf →
        ¬ (comp T.jn).state (x, T.joinOf x τs) [])
    (q : ℕ) (A : OC Q D (X × (ℕ → List M) × List M × Mf)) (hA : A.Bounded q) :
    prH (fun H => ¬ Lg (A.run H).1
        ∧ T.AcceptsC cd C accF (fun xj ptr (_ : Mf) => (comp T.jn).accepts xj ptr) H (A.run H).1 (A.run H).2.1
          (A.run H).2.2.1 (A.run H).2.2.2)
      ≤ forkErrPos D T.ℓT q εmax (∑ k ∈ range T.nf, ∑ i ∈ range (comp (T.fk k)).rounds, (comp (T.fk k)).err i
          + ∑ i ∈ range (comp T.jn).rounds, (comp T.jn).err i) := by
  refine tree_codec_sound_pos T cd hK C accF _ (fun b => (comp b).state) (fun b _ τ _ => (comp b).err τ.length)
    (fun b => ?_) εmax (fun b _ τ _ hτ => hε b τ.length (by rw [← hn b]; exact hτ))
    (fun b => ∑ i ∈ range (comp b).rounds, (comp b).err i)
    (fun b xj τ hτ => (comp b).trSum_le xj τ (by rw [← hn b]; exact hτ)) hstart hhand
    (fun x j ptr mf hl hns ha => hns ((comp T.jn).final (x, j) ptr (by rw [← hn]; exact hl) ha)) q A hA
  rw [hn b, hw b]
  exact (comp b).rbr

end ForkPos

/-! ## Non-vacuity: a tree whose challenges can revive a false claim -/

/-- **A one-round component whose challenge can revive a false claim**: alive when the claim holds or the round's one
digest is `z`. One digest escapes, so its round error is `1/|D|`. -/
noncomputable def luckyIOP {Stmt Msg D : Type} [Fintype D] [Nonempty D] (lang : Stmt → Prop) (z : D) :
    IOPComponent Stmt Msg D where
  rounds := 1
  width _ := 1
  width_pos _ := Nat.one_pos
  hasMsg _ := true
  lang := lang
  state x τ := lang x ∨ ∃ r ∈ τ, r.2 = [z]
  err _ := ((1 : ℕ) : ℝ≥0∞) / Fintype.card D
  rbr := ⟨fun x τ m hτ hns => by
    classical
    have hτ0 : τ = [] := List.eq_nil_of_length_eq_zero (by have : τ.length < 1 := hτ; omega)
    subst hτ0
    have hl : ¬ lang x := fun h => hns (Or.inl h)
    show (PMF.uniformOfFintype (Fin 1 → D)).toOuterMeasure
      {b | lang x ∨ ∃ r ∈ [] ++ [(m, List.ofFn b)], r.2 = [z]} ≤ _
    have hset : {b : Fin 1 → D | lang x ∨ ∃ r ∈ [] ++ [(m, List.ofFn b)], r.2 = [z]}
        = {b | (fun d : D => d = z) (Equiv.funUnique (Fin 1) D b)} := by
      ext b
      have h1 : List.ofFn b = [b 0] := by simp [List.ofFn_succ]
      have h2 : Equiv.funUnique (Fin 1) D b = b 0 := by simp [Equiv.funUnique_apply, Fin.default_eq_zero]
      simp only [Set.mem_ofPred_eq, h1, h2, List.nil_append, List.mem_singleton, exists_eq_left,
        List.cons.injEq, and_true]
      exact ⟨fun h => h.resolve_left hl, fun h => Or.inr h⟩
    rw [hset, prob_equiv_comp (Equiv.funUnique (Fin 1) D) (fun d : D => d = z)]
    exact (show EscapesWithin (fun d : D => d = z) 1 from
      ⟨{z}, by simp, fun d hd => Finset.mem_singleton.mpr hd⟩).prob_le⟩
  start x hx h := by
    rcases h with h | ⟨r, hr, -⟩
    · exact hx h
    · exact absurd hr List.not_mem_nil
  accepts x τ := (lang x ∨ ∃ r ∈ τ, r.2 = [z]) ∧ τ.length = 1
  final _ _ _ h := h.1

namespace FSChainTree

/-- The constant digest of the chosen challenge. -/
def zDig : ZK60.Exec.Dig := List.Vector.replicate 32 0

/-- **A one-fork tree of one-round branches** on bits: fork `0` is branch `false`, the join branch `true`; each branch one
round of a message and one squeeze. -/
def luckyTree : Tree Bool Bool Unit ZK60.Exec.Dig Bool where
  nf := 1
  fk _ := false
  jn := true
  fkHead _ := false
  joinOf _ _ := true
  brOf := id
  br_fk _ := rfl
  br_jn _ _ := rfl
  n _ := 1
  w _ _ := 1
  w_pos _ _ := Nat.one_pos
  hasMsg _ _ := true
  m₀ := ()

/-- The branch components: the claim "the trunk bit is set", revived by the digest `zDig`. -/
noncomputable def luckyComp (_ : Bool) : IOPComponent (Bool × Bool) Unit ZK60.Exec.Dig :=
  luckyIOP (fun xj : Bool × Bool => xj.1 = true) zDig

/-- The oracle answering `zDig` everywhere: the chosen challenge. -/
def zOracle : ZK60.Exec.QB 64 → ZK60.Exec.Dig := fun _ => zDig

/-- A branch's items: the trunk, the head, the message, the one squeeze. -/
theorem lucky_items (b x j : Bool) :
    luckyTree.items b x j [()] = [PItem.stmt (Sum.inl x), PItem.stmt (Sum.inr j), PItem.msg (), PItem.sq 0] := by
  rw [show luckyTree.items b x j [()] = PItem.stmt (Sum.inl x) :: PItem.stmt (Sum.inr j)
      :: (roundHeads (luckyTree.w b) (luckyTree.hasMsg b) 0 ([()].take (luckyTree.n b))).flatMap
        (pSteps (luckyTree.n b) (luckyTree.w b) (luckyTree.w_pos b)).items
    from tHeads_items _ _ (luckyTree.w_pos b) _ x j [()]]
  have hsq : (pSteps (X := Bool ⊕ Bool) (M := Unit) (luckyTree.n b) (luckyTree.w b) (luckyTree.w_pos b)).items
      (PItem.sq (ctr (luckyTree.w b) 0)) = [PItem.sq 0] := by
    rw [pSteps_items_sq, sqWidth_ctr (luckyTree.w_pos b) (show 0 < luckyTree.n b from Nat.one_pos)]
    rfl
  show PItem.stmt (Sum.inl x) :: PItem.stmt (Sum.inr j)
      :: ([PItem.msg (), PItem.sq (ctr (luckyTree.w b) 0)] : List (PItem (Bool ⊕ Bool) Unit)).flatMap
        (pSteps (luckyTree.n b) (luckyTree.w b) (luckyTree.w_pos b)).items = _
  simp only [List.flatMap_cons, List.flatMap_nil, pSteps_items_msg, hsq, List.cons_append, List.nil_append,
    List.append_nil]

/-- **Under the chosen oracle every branch reads one round whose digest is `zDig`.** -/
theorem lucky_decode (b x j : Bool) :
    luckyTree.decode b ((bitChain.chainFrom zOracle [] (luckyTree.itemsC treeCodec b x j [()])).map
      (Prod.map treeCodec.view id)) = some ([((), [zDig])], none, []) := by
  rw [luckyTree.chain_view_items treeCodec bitChain (b := b) (by cases b <;> decide) zOracle x j [()], lucky_items]
  rfl

/-- **The tree verifier accepts under the chosen oracle**, whatever the trunk bit: each branch's digest is `zDig`. -/
theorem lucky_accepts (x : Bool) :
    luckyTree.AcceptsC treeCodec bitChain (fun _ xj ptr (_ : Unit) => (luckyComp false).accepts xj ptr)
      (fun xj ptr (_ : Unit) => (luckyComp luckyTree.jn).accepts xj ptr) zOracle x (fun _ => [()]) [()] () := by
  refine ⟨fun k hk => ?_, rfl, [((), [zDig])], lucky_decode _ _ _, Or.inr ⟨_, List.mem_singleton_self _, rfl⟩, rfl⟩
  obtain rfl : k = 0 := by
    have : k < 1 := hk
    omega
  exact ⟨rfl, [((), [zDig])], lucky_decode _ _ _, Or.inr ⟨_, List.mem_singleton_self _, rfl⟩, rfl⟩

/-- **Premises and honest acceptance of `fork_sound_pos`** on the code's chain (`bitChain`, `chainEncB` on `QB 64`): the
branches are the components (`hn`, `hw`), `treeCodec` is faithful below every branch's last counter (`hK`), every round
error is within `εmax = 1/|Dig|` (`hε`); the tree verifier accepts the honest run (trunk bit `true`) under the oracle. -/
noncomputable def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := ZK60.Exec.QB 64 → ZK60.Exec.Dig
  premises _ := (∀ b, luckyTree.n b = (luckyComp b).rounds ∧ luckyTree.w b = (luckyComp b).width)
    ∧ (∀ b, ctr (luckyTree.w b) (luckyTree.n b) ≤ 2 ^ 64)
    ∧ ∀ b i, i < (luckyComp b).rounds → (luckyComp b).err i ≤ ((1 : ℕ) : ℝ≥0∞) / Fintype.card ZK60.Exec.Dig
  honestAccepts G := luckyTree.AcceptsC treeCodec bitChain
    (fun _ xj ptr (_ : Unit) => (luckyComp false).accepts xj ptr)
    (fun xj ptr (_ : Unit) => (luckyComp luckyTree.jn).accepts xj ptr) G true (fun _ => [()]) [()] ()

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨zOracle, ⟨fun _ => ⟨rfl, rfl⟩, fun b => by cases b <;> decide, fun _ _ _ => le_rfl⟩, lucky_accepts true⟩

/-- The zero-query prover of the false claim: the trunk bit `false`, one message per branch. -/
def luckyProver : OC (ZK60.Exec.QB 64) ZK60.Exec.Dig (Bool × (ℕ → List Unit) × List Unit × Unit) :=
  .ret (false, fun _ => [()], [()], ())

/-- **The cheating run is accepted at the chosen challenge**: the trunk bit is `false` (the claim is false) and the tree
verifier accepts under `zOracle`. -/
theorem lucky_event : ¬ ((luckyProver.run zOracle).1 = true)
    ∧ luckyTree.AcceptsC treeCodec bitChain (fun _ xj ptr (_ : Unit) => (luckyComp false).accepts xj ptr)
      (fun xj ptr (_ : Unit) => (luckyComp luckyTree.jn).accepts xj ptr) zOracle (luckyProver.run zOracle).1
      (luckyProver.run zOracle).2.1 (luckyProver.run zOracle).2.2.1 (luckyProver.run zOracle).2.2.2 :=
  ⟨by decide, lucky_accepts false⟩

/-- **`fork_sound_pos` applied to the false claim**: `hstart` (a false trunk dooms fork `0` at its start: its state is
the claim, no round yet) and `hhand` (vacuous: the fork's acceptance is its state alive) discharged. -/
theorem luckyFixture :
    prH (fun H => ¬ ((luckyProver.run H).1 = true)
        ∧ luckyTree.AcceptsC treeCodec bitChain (fun _ xj ptr (_ : Unit) => (luckyComp false).accepts xj ptr)
          (fun xj ptr (_ : Unit) => (luckyComp luckyTree.jn).accepts xj ptr) H (luckyProver.run H).1
          (luckyProver.run H).2.1 (luckyProver.run H).2.2.1 (luckyProver.run H).2.2.2)
      ≤ forkErrPos ZK60.Exec.Dig luckyTree.ℓT 0 (((1 : ℕ) : ℝ≥0∞) / Fintype.card ZK60.Exec.Dig)
          (∑ k ∈ range luckyTree.nf, ∑ i ∈ range (luckyComp (luckyTree.fk k)).rounds, (luckyComp (luckyTree.fk k)).err i
            + ∑ i ∈ range (luckyComp luckyTree.jn).rounds, (luckyComp luckyTree.jn).err i) :=
  fork_sound_pos (Lg := fun x : Bool => x = true) luckyTree treeCodec (fun b => by cases b <;> decide) bitChain luckyComp
    (fun _ => rfl) (fun _ => rfl) _ (fun _ _ _ => le_rfl)
    (fun _ xj ptr (_ : Unit) => (luckyComp false).accepts xj ptr)
    (fun x hx => ⟨0, by decide, fun h => by
      rcases h with h | ⟨r, hr, -⟩
      · exact hx h
      · exact absurd hr List.not_mem_nil⟩)
    (fun _ _ _ _ _ _ _ _ _ _ hns hacc => absurd hacc.1 hns) 0 luckyProver trivial

end FSChainTree


namespace FSChainTree

/-- **The evaluated bound of the false-claim fixture is below `1`**: two rounds at `1/2^256` and the collision terms
at `ℓT = 10`. -/
theorem lucky_bound_lt_one : forkErrPos ZK60.Exec.Dig luckyTree.ℓT 0 (((1 : ℕ) : ℝ≥0∞) / Fintype.card ZK60.Exec.Dig)
    (∑ k ∈ range luckyTree.nf, ∑ i ∈ range (luckyComp (luckyTree.fk k)).rounds, (luckyComp (luckyTree.fk k)).err i
      + ∑ i ∈ range (luckyComp luckyTree.jn).rounds, (luckyComp luckyTree.jn).err i) < 1 := by
  unfold forkErrPos
  rw [collBound_card_eq card_Dig, collBound_card_eq card_Dig]
  refine fs_bound_lt_one 2 ?_ (by norm_num) (by decide)
  show ∑ k ∈ range 1, ∑ i ∈ range 1, (((1 : ℕ) : ℝ≥0∞) / Fintype.card ZK60.Exec.Dig)
      + ∑ i ∈ range 1, (((1 : ℕ) : ℝ≥0∞) / Fintype.card ZK60.Exec.Dig) ≤ _
  simp only [Finset.sum_range_one]
  rw [card_Dig, ENNReal.div_add_div_same, ← Nat.cast_add]
  exact natCast_div_le_div (by positivity) (by norm_num) (by norm_num)

end FSChainTree

end ZK60.Lib
