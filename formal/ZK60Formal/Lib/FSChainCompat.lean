/-
D102 step 3.3 (`ZK60_D102_LEAN_COMPONENTS.md` §1.4, §4 row 3): **the chain theorems, round-by-round notions and
schedules of §1.4 as corollaries of the one chain theorem** (`Lib/FSChain.lean`'s `chain_sound_sched`).

Each corollary has the EXACT statement of the original, under the original's short name in namespace
`ZK60.Lib.FSCompat` (the originals stay where they are, coordinator's ruling 2026-12-04: no old proof is moved and no
import is added outside the FS chain modules this lane owns; `tree_sound_wide` alone is retired in place, in
`FSTreeRbr.lean`).

**The seven chain theorems.**
* `chain_sound` (`FSChain.lean`): `chain_sound_one` with single-item steps (`oneSteps`) and the step error `k/|D|`
  (`escapes_oneSteps_le`, `EscapesWithin.prob_le` through `Fin 1 → D ≃ D`).
* `chain_sound_wide` (`FSWide.lean`): `chain_sound_one` at a constant error, `B = ℓ·ε`.
* `chain_sound_wide_seq` (`FSPathWide.lean`): `chain_sound_one` with the stability premise read step-locally;
  `chain_sound_wide_seq_step` is `chain_sound_one` itself.
* `fs_chain_sound_of_rbrWideT` (`FSPathRbr.lean`) and `fs_chain_sound_of_rbr_wide` (`FSWideRbr.lean`): the codec
  theorem on the real chain, `FSCodec.lean`'s `fs_codec_sound_of_rbrWideT`, read with the identity codec (`idCodec`);
  the constant error gives `B = n·ε ≤ (ℓW + 1)·ε` (`trSumFrom_const`, `le_ℓW`). These two forms
  take a `ChainEnc (PItem ..)` on a finite oracle domain, which cannot exist (D103); here they are DERIVED from the
  real chain, never assumed.
* `fs_code_chain_ever`, `fs_code_chain_sound_sched` (`ExecComposeFS.lean`): their proofs with `chain_sound_wide`
  replaced by the corollary above.
* `fs_tree_sound` (`FSTreeRbr.lean`): its own proof now runs through `chain_sound_sched` (`FSTreeRbr.lean`'s
  `tree_sound_wide` is the one-line `chain_sound_tree`); `tree_sound_wide` here is the same one line.
* `wideHit_prob_le`, `wideHit_prob_le_pos`, `wideHitP_prob_le` (the three hit lemmas): `Lib/FSChainHit.lean`.

**The six round-by-round notions, as the one notion `RbrWideT`.** `rbrWide_iff_rbrWideT` (`RbrWide`),
`rbrSound_rbrWideT` (`RbrSound`, single challenges through a derivation), `composed_rbrWideT` (`Composed`, one zone),
`zcomposed_rbrWideT` (`ZComposed`), `codeRbr_hround` (`CodeRbr`: the one theorem's step hypothesis on code-item
chains), `iop_rbrWideT` (`IOPComponent.rbr`).

**The four schedules.** `sched_rbrWideT` (`SubProt`), `schedP_rbrWideT` (`SubProtP`, zones and per-round errors),
`csub_hround` (`CSub`: the scheduled composition on the code's chain gives the step hypothesis), and the tree
(`Tree`): `chain_sound_tree`, the family of chains of `chain_sound_sched`.

**Non-vacuity**: `nonVacuity` (the premises of `chain_sound` on `smallChain`: at most one escaping digest, `0`; the
chain of the honest heads alive under the oracle `0`); false-claim fixture `compatFixture` (`chain_sound` applied to
the zero-query prover whose heads `[true]` have a doomed empty prefix), `compat_event` (the event happens under the
oracle `0`), `compat_bound_lt_one` (`2/8 + 1/8 + 3/8 = 6/8 < 1`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.FSChain
import ZK60Formal.Lib.IOPComponent
import ZK60Formal.FSPathSched
import ZK60Formal.FSTreeRbr
import ZK60Formal.ExecComposeFS

set_option autoImplicit false

namespace ZK60.Lib

open scoped ENNReal
open Finset ZK60.Sound
open ZK60.Exec (CSub tRem tWd subSt stE StepsOK cChain everSt allSt toTE codeRbr_step everSt_rbr allSt_rbr CodeRbr)

namespace FSCompat

/-! ## Item level -/

section Items

/-- **A single-item step escapes as its one digest does.** -/
theorem escapes_oneSteps_le {It D : Type} [Fintype D] [Nonempty D] (St : List (It × D) → Prop)
    (τ : List (It × D)) (it : It) (k : ℕ) (h : EscapesWithin (fun d : D => St (τ ++ [(it, d)])) k) :
    (PMF.uniformOfFintype (Fin ((oneSteps It).wd it) → D)).toOuterMeasure
      {b | St (τ ++ (oneSteps It).ents it (List.ofFn b))} ≤ (k : ℝ≥0∞) / Fintype.card D := by
  show (PMF.uniformOfFintype (Fin 1 → D)).toOuterMeasure {b | St (τ ++ (oneSteps It).ents it (List.ofFn b))} ≤ _
  have hset : {b : Fin 1 → D | St (τ ++ (oneSteps It).ents it (List.ofFn b))}
      = {b | St (τ ++ [(it, Equiv.funUnique (Fin 1) D b)])} := by
    ext b
    have h1 : List.ofFn b = [b 0] := by simp [List.ofFn_succ]
    have h2 : Equiv.funUnique (Fin 1) D b = b 0 := by simp [Equiv.funUnique_apply, Fin.default_eq_zero]
    simp only [Set.mem_ofPred_eq, h1, oneSteps_ents, h2]
  rw [hset, prob_equiv_comp (Equiv.funUnique (Fin 1) D) (fun d => St (τ ++ [(it, d)]))]
  exact h.prob_le

variable {It Q D : Type} [Fintype Q] [DecidableEq Q] [Fintype D] [Nonempty D] [DecidableEq D]

/-- `FSChain.lean`'s `chain_sound`, from `chain_sound_one` (single-item steps, error `k/|D|`). -/
theorem chain_sound (C : ChainEnc It Q D) (St : List (It × D) → Prop) (s k : ℕ)
    (hround : ∀ τ it, s ≤ τ.length → ¬ St τ → EscapesWithin (fun d : D => St (τ ++ [(it, d)])) k)
    {α : Type} (q ℓ : ℕ) (A : OC Q D (List It × α)) (hA : A.Bounded q) :
    prH (fun H => ¬ St (C.chainFrom H [] (((A.run H).1.take ℓ).take s))
        ∧ St (C.chainFrom H [] ((A.run H).1.take ℓ)))
      ≤ (((q + ℓ + 1) * k : ℕ) : ℝ≥0∞) / Fintype.card D + collBound (q + ℓ + 1) D
        + collBound (q + ℓ + 1 + 1) D := by
  set ε : ℝ≥0∞ := (k : ℝ≥0∞) / Fintype.card D with hε
  have hlen : ∀ o : List It × α, (((o.1.take ℓ)).flatMap (oneSteps It).items).length ≤ ℓ := fun o => by
    rw [flatMap_oneSteps, List.length_take]
    exact min_le_left _ _
  have h := chain_sound_one C (oneSteps It) (fun _ τ => St τ) s (fun _ _ => ε) ε (fun _ _ => le_rfl)
    (fun _ τ it hs _ hns => escapes_oneSteps_le St τ it k (hround τ it hs hns))
    (fun _ _ _ _ _ _ _ _ _ _ => ⟨Iff.rfl, fun _ _ => Iff.rfl⟩)
    (fun o : List It × α => o.1.take ℓ) ℓ hlen ((ℓ : ℝ≥0∞) * ε)
    (fun H o => (vSumFrom_const_le C ε H [] _).trans (mul_le_mul' (by exact_mod_cast hlen o) le_rfl))
    q A hA
  refine le_trans (MeasureTheory.measure_mono ?_) (h.trans ?_)
  · intro H hH
    rw [Set.mem_ofPred_eq] at hH ⊢
    simp only [flatMap_oneSteps]
    exact hH
  · refine add_le_add (add_le_add ?_ le_rfl) le_rfl
    calc (q : ℝ≥0∞) * ε + (ℓ : ℝ≥0∞) * ε = ((q + ℓ : ℕ) : ℝ≥0∞) * ε := by rw [Nat.cast_add, add_mul]
      _ ≤ ((q + ℓ + 1 : ℕ) : ℝ≥0∞) * ε := mul_le_mul' (by exact_mod_cast Nat.le_succ _) le_rfl
      _ = (((q + ℓ + 1) * k : ℕ) : ℝ≥0∞) / Fintype.card D := by rw [hε, Nat.cast_mul, mul_div_assoc]

/-- `FSWide.lean`'s `chain_sound_wide`, from `chain_sound_one` (constant error, `B = ℓ·ε`). -/
theorem chain_sound_wide (C : ChainEnc It Q D) (S : Steps It) (St : List (Q × D) → List (It × D) → Prop)
    (s : ℕ) (ε : ℝ≥0∞)
    (hround : ∀ P τ it, s ≤ τ.length → (∃ hs : List It, τ.map Prod.fst = hs.flatMap S.items) → ¬ St P τ →
      (PMF.uniformOfFintype (Fin (S.wd it) → D)).toOuterMeasure {b | St P (τ ++ S.ents it (List.ofFn b))} ≤ ε)
    (hstab : ∀ (H : Q → D) (P P' : List (Q × D)) (τ : List (It × D)) (qs : List Q) (ext : List (It × D)),
      C.Chain H τ qs → s ≤ τ.length → (∀ y ∈ qs, y ∈ P.map Prod.fst) → P <+: P' → (∀ e ∈ P', e.2 = H e.1) →
        (St P (τ ++ ext) ↔ St P' (τ ++ ext)))
    {α : Type} (heads : α → List It) (ℓ : ℕ) (hℓ : ∀ o, ((heads o).flatMap S.items).length ≤ ℓ)
    (q : ℕ) (A : OC Q D α) (hA : A.Bounded q) :
    prH (fun H => ¬ St ((C.stepRun S heads A).runLog H).2
          (C.chainFrom H [] (((heads (A.run H)).take s).flatMap S.items))
        ∧ St ((C.stepRun S heads A).runLog H).2 (C.chainFrom H [] ((heads (A.run H)).flatMap S.items)))
      ≤ ((q + ℓ + 1 : ℕ) : ℝ≥0∞) * ε + collBound (q + ℓ + 1) D + collBound (q + ℓ + 1 + 1) D := by
  refine (chain_sound_one C S St s (fun _ _ => ε) ε (fun _ _ => le_rfl) hround
    (fun H P P' τ qs hc hs hq hpre hans =>
      ⟨by simpa using hstab H P P' τ qs [] hc hs hq hpre hans, fun _ _ => hstab H P P' τ qs _ hc hs hq hpre hans⟩)
    heads ℓ hℓ ((ℓ : ℝ≥0∞) * ε)
    (fun H o => (vSumFrom_const_le C ε H [] _).trans (mul_le_mul' (by exact_mod_cast hℓ o) le_rfl)) q A hA).trans ?_
  refine add_le_add (add_le_add ?_ le_rfl) le_rfl
  rw [← add_mul]
  exact mul_le_mul' (by exact_mod_cast (by omega : q + ℓ ≤ q + ℓ + 1)) le_rfl

/-- `FSPathWide.lean`'s `chain_sound_wide_seq`, from `chain_sound_one` (the strong stability premise gives the
step-local one). -/
theorem chain_sound_wide_seq (C : ChainEnc It Q D) (S : Steps It) (St : List (Q × D) → List (It × D) → Prop)
    (s : ℕ) (e : List (It × D) → It → ℝ≥0∞) (εmax : ℝ≥0∞) (he : ∀ τ it, e τ it ≤ εmax)
    (hround : ∀ P τ it, s ≤ τ.length → (∃ hs : List It, τ.map Prod.fst = hs.flatMap S.items) → ¬ St P τ →
      (PMF.uniformOfFintype (Fin (S.wd it) → D)).toOuterMeasure {b | St P (τ ++ S.ents it (List.ofFn b))}
        ≤ e τ it)
    (hstab : ∀ (H : Q → D) (P P' : List (Q × D)) (τ : List (It × D)) (qs : List Q) (ext : List (It × D)),
      C.Chain H τ qs → s ≤ τ.length → (∀ y ∈ qs, y ∈ P.map Prod.fst) → P <+: P' → (∀ e ∈ P', e.2 = H e.1) →
        (St P (τ ++ ext) ↔ St P' (τ ++ ext)))
    {α : Type} (heads : α → List It) (ℓ : ℕ) (hℓ : ∀ o, ((heads o).flatMap S.items).length ≤ ℓ)
    (B : ℝ≥0∞) (hB : ∀ (H : Q → D) (o : α), C.vSumFrom e H [] ((heads o).flatMap S.items) ≤ B)
    (q : ℕ) (A : OC Q D α) (hA : A.Bounded q) :
    prH (fun H => ¬ St ((C.stepRun S heads A).runLog H).2
          (C.chainFrom H [] (((heads (A.run H)).take s).flatMap S.items))
        ∧ St ((C.stepRun S heads A).runLog H).2 (C.chainFrom H [] ((heads (A.run H)).flatMap S.items)))
      ≤ (q : ℝ≥0∞) * εmax + B + collBound (q + ℓ + 1) D + collBound (q + ℓ + 1 + 1) D :=
  chain_sound_one C S St s e εmax he hround
    (fun H P P' τ qs hc hs hq hpre hans =>
      ⟨by simpa using hstab H P P' τ qs [] hc hs hq hpre hans, fun _ _ => hstab H P P' τ qs _ hc hs hq hpre hans⟩)
    heads ℓ hℓ B hB q A hA

/-- `FSPathWide.lean`'s `chain_sound_wide_seq_step`: `chain_sound_one`. -/
theorem chain_sound_wide_seq_step (C : ChainEnc It Q D) (S : Steps It) (St : List (Q × D) → List (It × D) → Prop)
    (s : ℕ) (e : List (It × D) → It → ℝ≥0∞) (εmax : ℝ≥0∞) (he : ∀ τ it, e τ it ≤ εmax)
    (hround : ∀ P τ it, s ≤ τ.length → (∃ hs : List It, τ.map Prod.fst = hs.flatMap S.items) → ¬ St P τ →
      (PMF.uniformOfFintype (Fin (S.wd it) → D)).toOuterMeasure {b | St P (τ ++ S.ents it (List.ofFn b))}
        ≤ e τ it)
    (hstab : ∀ (H : Q → D) (P P' : List (Q × D)) (τ : List (It × D)) (qs : List Q),
      C.Chain H τ qs → s ≤ τ.length → (∀ y ∈ qs, y ∈ P.map Prod.fst) → P <+: P' → (∀ e ∈ P', e.2 = H e.1) →
        (St P τ ↔ St P' τ) ∧ ∀ (it : It) (ds : List D), (St P (τ ++ S.ents it ds) ↔ St P' (τ ++ S.ents it ds)))
    {α : Type} (heads : α → List It) (ℓ : ℕ) (hℓ : ∀ o, ((heads o).flatMap S.items).length ≤ ℓ)
    (B : ℝ≥0∞) (hB : ∀ (H : Q → D) (o : α), C.vSumFrom e H [] ((heads o).flatMap S.items) ≤ B)
    (q : ℕ) (A : OC Q D α) (hA : A.Bounded q) :
    prH (fun H => ¬ St ((C.stepRun S heads A).runLog H).2
          (C.chainFrom H [] (((heads (A.run H)).take s).flatMap S.items))
        ∧ St ((C.stepRun S heads A).runLog H).2 (C.chainFrom H [] ((heads (A.run H)).flatMap S.items)))
      ≤ (q : ℝ≥0∞) * εmax + B + collBound (q + ℓ + 1) D + collBound (q + ℓ + 1 + 1) D :=
  chain_sound_one C S St s e εmax he hround hstab heads ℓ hℓ B hB q A hA

end Items

section TreeItems

variable {It Q D B : Type} [Fintype Q] [DecidableEq Q] [Fintype D] [Nonempty D] [DecidableEq D]

/-- `FSTree.lean`'s `tree_sound_wide`: `chain_sound_tree` (the legacy binder order: `{It Q D B}`, then the instances). -/
theorem tree_sound_wide (C : ChainEnc It Q D) (S : B → Steps It) (br : List It → B) (b₀ : B)
    (St : List (Q × D) → List (It × D) → Prop) (s : ℕ) (ε : ℝ≥0∞)
    (hround : ∀ P τ it, s ≤ τ.length →
      (∃ hs : List It, τ.map Prod.fst = hs.flatMap (S (br (τ.map Prod.fst))).items) → ¬ St P τ →
      (PMF.uniformOfFintype (Fin ((S (br (τ.map Prod.fst))).wd it) → D)).toOuterMeasure
        {b | St P (τ ++ (S (br (τ.map Prod.fst))).ents it (List.ofFn b))} ≤ ε)
    (hstab : ∀ (H : Q → D) (P P' : List (Q × D)) (τ : List (It × D)) (qs : List Q) (ext : List (It × D)),
      C.Chain H τ qs → s ≤ τ.length → (∀ y ∈ qs, y ∈ P.map Prod.fst) → P <+: P' → (∀ e ∈ P', e.2 = H e.1) →
        (St P (τ ++ ext) ↔ St P' (τ ++ ext)))
    {α β : Type} (V : α → OC Q D β) (v : ℕ) (hV : ∀ o, (V o).Bounded v)
    (chains : (Q → D) → α → List (B × List It)) (ℓ : ℕ)
    (hℓ : ∀ H o, ∀ c ∈ chains H o, (c.2.flatMap (S c.1).items).length ≤ ℓ)
    (hbr : ∀ H o, ∀ c ∈ chains H o, ∀ its : List It, br ((c.2.take s).flatMap (S c.1).items ++ its) = c.1)
    (hqV : ∀ H o, ∀ c ∈ chains H o, ∀ y ∈ OC.queries H (C.chainOC (c.2.flatMap (S c.1).items)),
      y ∈ OC.queries H (V o))
    (q : ℕ) (A : OC Q D α) (hA : A.Bounded q) :
    prH (fun H => ∃ c ∈ chains H (A.run H),
        ¬ St ((A.bind V).runLog H).2 (C.chainFrom H [] ((c.2.take s).flatMap (S c.1).items))
        ∧ St ((A.bind V).runLog H).2 (C.chainFrom H [] (c.2.flatMap (S c.1).items)))
      ≤ ((q + v : ℕ) : ℝ≥0∞) * ε + collBound (q + v) D + collBound (q + v + 1) D :=
  chain_sound_tree C S br b₀ St s ε hround hstab V v hV chains ℓ hℓ hbr hqV q A hA

end TreeItems

/-! ## Protocol level: the real chain, read with the identity codec -/

section Codec

/-- **The identity codec**: protocol items hashed as themselves, faithful below any bound. -/
def idCodec (X M : Type) (K : ℕ) : PCodec X M (PItem X M) K where
  enc := id
  view := id
  view_stmt _ := rfl
  view_msg _ := rfl
  view_sq _ _ := rfl

variable {X M Q D : Type}

/-- A constant error sums along a transcript to its length times the error. -/
theorem trSumFrom_const (ε : ℝ≥0∞) (x : X) : ∀ (ptr τ : List (M × List D)),
    trSumFrom (fun (_ : X) (_ : List (M × List D)) (_ : M) => ε) x ptr τ = (τ.length : ℝ≥0∞) * ε
  | _, [] => by simp [trSumFrom]
  | ptr, r :: rs => by
    rw [trSumFrom, trSumFrom_const ε x _ rs, List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
      add_comm]

/-- The verifier's item bound is at least the number of rounds. -/
theorem le_ℓW (n : ℕ) (w : ℕ → ℕ) : n ≤ ℓW n w := by
  unfold ℓW
  have h : ∑ _i ∈ range n, 1 ≤ ∑ i ∈ range n, (1 + w i) := Finset.sum_le_sum (fun i _ => Nat.le_add_right 1 (w i))
  simp only [sum_const, card_range, smul_eq_mul, mul_one] at h
  omega

variable [Fintype Q] [DecidableEq Q] [Fintype D] [Nonempty D] [DecidableEq D]
variable {n : ℕ} {w : ℕ → ℕ} {hasMsg : ℕ → Bool} {m₀ : M}

/-- `FSPathRbr.lean`'s `fs_chain_sound_of_rbrWideT`, from `FSCodec.lean`'s `fs_codec_sound_of_rbrWideT` (the real
chain) with the identity codec. -/
theorem fs_chain_sound_of_rbrWideT (hw : ∀ i, 0 < w i) (C : ChainEnc (PItem X M) Q D) {Mf : Type}
    {L : X → Prop} {accept : X → List (M × List D) → Mf → Prop} {St : X → List (M × List D) → Prop}
    {er : X → List (M × List D) → M → ℝ≥0∞} (hR : RbrWideT n w St er) (εmax : ℝ≥0∞)
    (hε : ∀ x τ m, τ.length < n → er x τ m ≤ εmax) (B : ℝ≥0∞)
    (hB : ∀ x τ, τ.length ≤ n → trSumFrom er x [] τ ≤ B) (hstart : ∀ x, ¬ L x → ¬ St x [])
    (hfinal : ∀ x τ mf, τ.length = n → ¬ St x τ → ¬ accept x τ mf)
    (q : ℕ) (A : OC Q D (X × List M × Mf)) (hA : A.Bounded q) :
    prH (fun H => ¬ L (A.run H).1
        ∧ chainAcceptsW n w hw hasMsg m₀ accept C H (A.run H).1 (A.run H).2.1 (A.run H).2.2)
      ≤ (q : ℝ≥0∞) * εmax + B + collBound (q + ℓW n w + 1) D + collBound (q + ℓW n w + 1 + 1) D := by
  -- through the identity codec the codec's verifier is the chain verifier (a local fact: no new statement takes a
  -- `ChainEnc (PItem ..)` premise)
  have hid : ∀ (H : Q → D) (x : X) (ms : List M) (mf : Mf), chainAcceptsW n w hw hasMsg m₀ accept C H x ms mf →
      (idCodec X M (ctr w n)).acceptsW n w hw hasMsg m₀ accept C H x ms mf := by
    intro H x ms mf h
    unfold PCodec.acceptsW
    unfold chainAcceptsW at h
    rw [show (idCodec X M (ctr w n)).enc = id from rfl, show (idCodec X M (ctr w n)).view = id from rfl, List.map_id,
      Prod.map_id, List.map_id]
    exact h
  refine le_trans (MeasureTheory.measure_mono ?_)
    (fs_codec_sound_of_rbrWideT (hasMsg := hasMsg) (m₀ := m₀) hw (idCodec X M (ctr w n)) le_rfl C hR εmax hε B hB
      hstart hfinal q A hA)
  intro H hH
  rw [Set.mem_ofPred_eq] at hH ⊢
  exact ⟨hH.1, hid H _ _ _ hH.2⟩

end Codec

section CodecWide

variable {X M Q D : Type}
variable {n : ℕ} {w : ℕ → ℕ} {hasMsg : ℕ → Bool} {m₀ : M}
variable [Fintype Q] [DecidableEq Q] [Fintype D] [Nonempty D] [DecidableEq D]

/-- `FSWideRbr.lean`'s `fs_chain_sound_of_rbr_wide`, from the corollary above at a constant error (`B = n·ε`,
`n ≤ ℓW n w`); the legacy binder order (`{n w hasMsg m₀}` before the instances). -/
theorem fs_chain_sound_of_rbr_wide (hw : ∀ i, 0 < w i) (C : ChainEnc (PItem X M) Q D) {Mf : Type}
    {L : X → Prop} {accept : X → List (M × List D) → Mf → Prop} {St : X → List (M × List D) → Prop}
    (ε : ℝ≥0∞) (hR : RbrWide n w St ε) (hstart : ∀ x, ¬ L x → ¬ St x [])
    (hfinal : ∀ x τ mf, τ.length = n → ¬ St x τ → ¬ accept x τ mf)
    (q : ℕ) (A : OC Q D (X × List M × Mf)) (hA : A.Bounded q) :
    prH (fun H => ¬ L (A.run H).1
        ∧ chainAcceptsW n w hw hasMsg m₀ accept C H (A.run H).1 (A.run H).2.1 (A.run H).2.2)
      ≤ ((q + ℓW n w + 1 : ℕ) : ℝ≥0∞) * ε + collBound (q + ℓW n w + 1) D
        + collBound (q + ℓW n w + 1 + 1) D := by
  refine (ZK60.Lib.FSCompat.fs_chain_sound_of_rbrWideT (hasMsg := hasMsg) (m₀ := m₀) hw C hR.toT ε
    (fun _ _ _ _ => le_rfl) ((n : ℝ≥0∞) * ε)
    (fun x τ hτ => by
      rw [trSumFrom_const]
      exact mul_le_mul' (by exact_mod_cast hτ) le_rfl) hstart hfinal q A hA).trans ?_
  refine add_le_add (add_le_add ?_ le_rfl) le_rfl
  rw [← add_mul]
  exact mul_le_mul' (by exact_mod_cast (by have := le_ℓW n w; omega : q + n ≤ q + ℓW n w + 1)) le_rfl

end CodecWide

/-! ## The code's chain: `ExecComposeFS.lean`'s scheduled composition -/

section CodeChain

variable {D It' : Type} [Fintype D] [Nonempty D] [DecidableEq D] {Q : Type} [Fintype Q] [DecidableEq Q]

/-- `ExecComposeFS.lean`'s `fs_code_chain_ever`, its proof with `chain_sound_wide` the corollary above. -/
theorem fs_code_chain_ever (W : UInt64 → ℕ) (hW : ∀ k, 0 < W k) (cs : List (CSub D)) (ε : ℝ≥0∞)
    (hR : ∀ c ∈ cs, RbrWide c.R.n c.R.w c.St c.ε) (hε : ∀ c ∈ cs, c.ε ≤ ε)
    (hframe : ∀ (k : ℕ) (c : CSub D) (τ : List (ZK60.Exec.TItem × D)) (h : ZK60.Exec.TItem) (ks : List UInt64)
      (ds : List D),
      cs[k]? = some c → tRem W τ = some 0 → ks.length + 1 = tWd W h → ds.length = ks.length + 1 →
      ¬ subSt W c τ → c.rel (τ ++ stE h ks ds) → ∃ k' c', k < k' ∧ cs[k']? = some c' ∧ ¬ subSt W c' τ)
    (C : ChainEnc It' Q D) (toT : It' → ZK60.Exec.TItem) (S : Steps It') (hS : StepsOK W toT S)
    {α : Type} (heads : α → List It') (ℓ : ℕ) (hℓ : ∀ o, ((heads o).flatMap S.items).length ≤ ℓ)
    (q : ℕ) (A : OC Q D α) (hA : A.Bounded q) :
    prH (fun H => everSt W cs (cChain C toT S H (heads (A.run H))))
      ≤ ((q + ℓ + 1 : ℕ) : ℝ≥0∞) * ε + collBound (q + ℓ + 1) D + collBound (q + ℓ + 1 + 1) D := by
  have hE := everSt_rbr W cs ε (allSt_rbr W hW cs ε hR hε hframe)
  refine le_trans (MeasureTheory.measure_mono ?_)
    (ZK60.Lib.FSCompat.chain_sound_wide C S (fun _ τ => everSt W cs (τ.map (toTE toT))) 0 ε
      (fun _ τ it _ h2 h3 => codeRbr_step W toT S hS hE τ it h2 h3) (fun _ _ _ _ _ _ _ _ _ _ _ => Iff.rfl)
      heads ℓ hℓ q A hA)
  intro H hH
  rw [Set.mem_ofPred_eq] at hH ⊢
  refine ⟨?_, hH⟩
  simp only [List.take_zero, List.flatMap_nil, ChainEnc.chainFrom, List.map_nil]
  rintro ⟨h1, j, hj, -, h2⟩
  simp only [List.length_nil, Nat.le_zero] at hj
  subst hj
  exact h2 h1

/-- `ExecComposeFS.lean`'s `fs_code_chain_sound_sched`, from the corollary above. -/
theorem fs_code_chain_sound_sched (W : UInt64 → ℕ) (hW : ∀ k, 0 < W k) (cs : List (CSub D)) (ε : ℝ≥0∞)
    (hR : ∀ c ∈ cs, RbrWide c.R.n c.R.w c.St c.ε) (hε : ∀ c ∈ cs, c.ε ≤ ε)
    (hframe : ∀ (k : ℕ) (c : CSub D) (τ : List (ZK60.Exec.TItem × D)) (h : ZK60.Exec.TItem) (ks : List UInt64)
      (ds : List D),
      cs[k]? = some c → tRem W τ = some 0 → ks.length + 1 = tWd W h → ds.length = ks.length + 1 →
      ¬ subSt W c τ → c.rel (τ ++ stE h ks ds) → ∃ k' c', k < k' ∧ cs[k']? = some c' ∧ ¬ subSt W c' τ)
    (C : ChainEnc It' Q D) (toT : It' → ZK60.Exec.TItem) (S : Steps It') (hS : StepsOK W toT S)
    {α : Type} (heads : α → List It') (ℓ : ℕ) (hℓ : ∀ o, ((heads o).flatMap S.items).length ≤ ℓ)
    (q : ℕ) (A : OC Q D α) (hA : A.Bounded q) :
    prH (fun H => (∃ (k : ℕ) (c : CSub D), cs[k]? = some c ∧ c.a ≤ (cChain C toT S H (heads (A.run H))).length
          ∧ tRem W ((cChain C toT S H (heads (A.run H))).take c.a) = some 0
          ∧ ¬ c.St ((cChain C toT S H (heads (A.run H))).take c.a) []
          ∧ ¬ c.rel ((cChain C toT S H (heads (A.run H))).take c.a))
        ∧ allSt W cs (cChain C toT S H (heads (A.run H))))
      ≤ ((q + ℓ + 1 : ℕ) : ℝ≥0∞) * ε + collBound (q + ℓ + 1) D + collBound (q + ℓ + 1 + 1) D := by
  refine le_trans (MeasureTheory.measure_mono ?_)
    (ZK60.Lib.FSCompat.fs_code_chain_ever W hW cs ε hR hε hframe C toT S hS heads ℓ hℓ q A hA)
  intro H hH
  rw [Set.mem_ofPred_eq] at hH ⊢
  obtain ⟨⟨k, c, hc, ha, hal, hst, hrel⟩, hall⟩ := hH
  refine ⟨hall, c.a, ha, hal, fun h' => ?_⟩
  rcases h' k c hc with h1 | ⟨-, h1⟩ | h1
  · rw [List.length_take, min_eq_left ha] at h1
    omega
  · rw [List.take_take, min_self, List.drop_eq_nil_of_le (by rw [List.length_take]; omega)] at h1
    exact hst h1
  · exact hrel h1

end CodeChain

/-! ## The tree -/

/-- `FSTreeRbr.lean`'s `Tree.fs_tree_sound`. Its own proof runs through the one theorem: it applies `tree_sound_wide`,
which `FSTreeRbr.lean` now proves as the one-line `chain_sound_tree`. -/
theorem fs_tree_sound {X J M D B : Type} (T : Tree X J M D B) {Q : Type} (C : ChainEnc (ZK60.Sound.TItem X J M) Q D)
    [Fintype Q] [DecidableEq Q] [Fintype D] [Nonempty D] [DecidableEq D] {Mf : Type}
    {Lg : X → Prop} (accF : ℕ → X × J → List (M × List D) → Mf → Prop)
    (accJ : X × J → List (M × List D) → Mf → Prop) (St : B → X × J → List (M × List D) → Prop) (ε : ℝ≥0∞)
    (hR : ∀ b, RbrWide (T.n b) (T.w b) (St b) ε)
    (hstart : ∀ x, ¬ Lg x → ∃ k < T.nf, ¬ St (T.fk k) (x, T.fkHead k) [])
    (hhand : ∀ x (τs : List (List (ZK60.Sound.TItem X J M × D))) k τ ptr mf, k < T.nf → τs[k]? = some τ →
      T.decode (T.fk k) τ = some (ptr, none, []) → ptr.length = T.n (T.fk k) →
      ¬ St (T.fk k) (x, T.fkHead k) ptr → accF k (x, T.fkHead k) ptr mf → ¬ St T.jn (x, T.joinOf x τs) [])
    (hfinal : ∀ x j ptr mf, ptr.length = T.n T.jn → ¬ St T.jn (x, j) ptr → ¬ accJ (x, j) ptr mf)
    (q : ℕ) (A : OC Q D (X × (ℕ → List M) × List M × Mf)) (hA : A.Bounded q) :
    prH (fun H => ¬ Lg (A.run H).1
        ∧ T.Accepts C accF accJ H (A.run H).1 (A.run H).2.1 (A.run H).2.2.1 (A.run H).2.2.2)
      ≤ ((q + T.ℓT : ℕ) : ℝ≥0∞) * ε + collBound (q + T.ℓT) D + collBound (q + T.ℓT + 1) D :=
  T.fs_tree_sound C accF accJ St ε hR hstart hhand hfinal q A hA

/-! ## The round-by-round notions, as `RbrWideT` -/

section Notions

variable {X M D : Type} [Fintype D] [Nonempty D]

/-- `RbrWide` is `RbrWideT` at a constant error. -/
theorem rbrWide_iff_rbrWideT {n : ℕ} {w : ℕ → ℕ} {St : X → List (M × List D) → Prop} {ε : ℝ≥0∞} :
    RbrWide n w St ε ↔ RbrWideT n w St (fun _ _ _ => ε) :=
  ⟨RbrWide.toT, fun h => ⟨h.round⟩⟩

/-- `RbrSound` (single challenges read through a derivation `chal`) as `RbrWideT`. -/
theorem rbrSound_rbrWideT {Ch Mf : Type} [DecidableEq Ch] {n e : ℕ} {L : X → Prop}
    {accept : X → List (M × Ch) → Mf → Prop} {St : X → List (M × Ch) → Prop} (hR : RbrSound n L accept St e)
    (chal : D → Ch) (K : ℕ) (hK : ∀ c, (univ.filter (fun dg : D => chal dg = c)).card ≤ K) (d₀ : D) :
    RbrWideT n (fun _ => 1) (fun x τ => St x (chalTr chal d₀ τ))
      (fun _ _ _ => ((e * K : ℕ) : ℝ≥0∞) / Fintype.card D) :=
  (rbrWide_of_rbrSound hR chal K hK d₀).toT

/-- `Composed` (one zone: the sub-protocols that can be doomed) as `RbrWideT`, each round charged when owned. -/
theorem composed_rbrWideT {J : Type} [LinearOrder J] {n : ℕ} {w : ℕ → ℕ} {own : ℕ → J}
    {S : J → X → List (M × List D) → Prop} {er : ℕ → ℝ≥0∞} (h : Composed n w own S er) (B : Finset J)
    (hB : ∀ j x τ, ¬ S j x τ → j ∈ B) :
    RbrWideT n w (ZAlive S (fun _ => B) (fun _ _ _ => B)) (zEr own er (fun _ _ _ => B)) :=
  (h.toZ B hB).rbrWideT

/-- `ZComposed` as `RbrWideT`. -/
theorem zcomposed_rbrWideT {J : Type} [LinearOrder J] {n : ℕ} {w : ℕ → ℕ} {own : ℕ → J}
    {S : J → X → List (M × List D) → Prop} {pre : J → X → List (M × List D) → M → Prop} {er : ℕ → ℝ≥0∞}
    {zone₀ : X → Finset J} {zone : X → List (M × List D) → M → Finset J}
    (h : ZComposed n w own S pre er zone₀ zone) :
    RbrWideT n w (ZAlive S zone₀ zone) (zEr own er zone) :=
  h.rbrWideT

/-- An `IOPComponent`'s round-by-round soundness is `RbrWideT`. -/
theorem iop_rbrWideT {Stmt Msg : Type} (c : IOPComponent Stmt Msg D) :
    RbrWideT c.rounds c.width c.state (fun _ τ _ => c.err τ.length) :=
  c.rbr

/-- `FSCompose.lean`'s schedule (`SubProt`) as `RbrWideT`, at any error above its sub-protocols'. -/
theorem sched_rbrWideT (cs : List (SubProt X M D)) (ε : ℝ≥0∞) (hε : ∀ c ∈ cs, c.ε ≤ ε)
    (hframe : ∀ k x τ m (b : Fin (wOf cs τ.length) → D), τ.length < nOf cs → ownOf cs τ.length ≠ k →
      ¬ SOf cs k x τ → SOf cs k x (τ ++ [(m, List.ofFn b)]) → ∃ k', k < k' ∧ ¬ SOf cs k' x τ) :
    RbrWideT (nOf cs) (wOf cs) (AllAlive (SOf cs)) (fun _ _ _ => ε) :=
  ((sched_composed cs ε hε hframe).rbrWide (range cs.length) (SOf_doomed_mem cs) ε (fun _ _ => le_rfl)).toT

/-- `FSPathSched.lean`'s schedule (`SubProtP`: zones, per-round errors) as `RbrWideT`. -/
theorem schedP_rbrWideT (cs : List (SubProtP X M D)) (zone₀ : X → Finset ℕ)
    (zone : X → List (M × List D) → M → Finset ℕ)
    (hhand : ∀ x τ m, τ.length < nOfP cs → (∃ j ∈ lastZone zone₀ zone x τ, ¬ SOfP cs j x τ) →
      ∃ j ∈ zone x τ m, ¬ POfP cs j x τ m)
    (hframe : ∀ j x τ m (b : Fin (wOfP cs τ.length) → D), τ.length < nOfP cs → ownOfP cs τ.length ≠ j →
      j ∈ zone x τ m → ¬ POfP cs j x τ m → SOfP cs j x (τ ++ [(m, List.ofFn b)]) →
        ∃ j' ∈ zone x τ m, j < j' ∧ ¬ POfP cs j' x τ m) :
    RbrWideT (nOfP cs) (wOfP cs) (ZAlive (SOfP cs) zone₀ zone) (zEr (ownOfP cs) (erOfP cs) zone) :=
  (schedP_zcomposed cs zone₀ zone hhand hframe).rbrWideT

end Notions

section CodeNotion

variable {D It' Q : Type} [Fintype D] [Nonempty D]

/-- `CodeRbr` is the one theorem's step hypothesis on code-item chains (`codeRbr_step`). -/
theorem codeRbr_hround (W : UInt64 → ℕ) (toT : It' → ZK60.Exec.TItem) (S : Steps It') (hS : StepsOK W toT S)
    {Φ : List (ZK60.Exec.TItem × D) → Prop} {ε : ℝ≥0∞} (hΦ : CodeRbr W Φ ε) :
    ∀ (_ : List (Q × D)) (τ : List (It' × D)) (it : It'), 0 ≤ τ.length →
      (∃ hs : List It', τ.map Prod.fst = hs.flatMap S.items) → ¬ Φ (τ.map (toTE toT)) →
      (PMF.uniformOfFintype (Fin (S.wd it) → D)).toOuterMeasure
        {b | Φ ((τ ++ S.ents it (List.ofFn b)).map (toTE toT))} ≤ ε :=
  fun _ τ it _ h2 h3 => codeRbr_step W toT S hS hΦ τ it h2 h3

/-- `ExecComposeFS.lean`'s schedule (`CSub`) gives the one theorem's step hypothesis at its largest error
(`allSt_rbr`, `everSt_rbr`, `codeRbr_hround`). -/
theorem csub_hround (W : UInt64 → ℕ) (hW : ∀ k, 0 < W k) (cs : List (CSub D)) (ε : ℝ≥0∞)
    (hR : ∀ c ∈ cs, RbrWide c.R.n c.R.w c.St c.ε) (hε : ∀ c ∈ cs, c.ε ≤ ε)
    (hframe : ∀ (k : ℕ) (c : CSub D) (τ : List (ZK60.Exec.TItem × D)) (h : ZK60.Exec.TItem) (ks : List UInt64)
      (ds : List D),
      cs[k]? = some c → tRem W τ = some 0 → ks.length + 1 = tWd W h → ds.length = ks.length + 1 →
      ¬ subSt W c τ → c.rel (τ ++ stE h ks ds) → ∃ k' c', k < k' ∧ cs[k']? = some c' ∧ ¬ subSt W c' τ)
    (toT : It' → ZK60.Exec.TItem) (S : Steps It') (hS : StepsOK W toT S) :
    ∀ (_ : List (Q × D)) (τ : List (It' × D)) (it : It'), 0 ≤ τ.length →
      (∃ hs : List It', τ.map Prod.fst = hs.flatMap S.items) → ¬ everSt W cs (τ.map (toTE toT)) →
      (PMF.uniformOfFintype (Fin (S.wd it) → D)).toOuterMeasure
        {b | everSt W cs ((τ ++ S.ents it (List.ofFn b)).map (toTE toT))} ≤ ε :=
  codeRbr_hround W toT S hS (everSt_rbr W cs ε (allSt_rbr W hW cs ε hR hε hframe))

end CodeNotion

end FSCompat

/-! ## Non-vacuity -/

namespace FSChainCompat

open FSChain

/-- The state of `chain_sound`'s fixture: some digest is `0`. -/
def compatSt : List (Bool × Fin 8) → Prop := fun τ => ∃ e ∈ τ, e.2 = 0

/-- **At most one digest (`0`) revives a doomed chain.** -/
theorem compat_escapes (τ : List (Bool × Fin 8)) (it : Bool) (hns : ¬ compatSt τ) :
    EscapesWithin (fun d : Fin 8 => compatSt (τ ++ [(it, d)])) 1 := by
  refine ⟨{0}, by simp, fun d hd => ?_⟩
  obtain ⟨e, he, he0⟩ := hd
  rcases List.mem_append.mp he with h | h
  · exact absurd ⟨e, h, he0⟩ hns
  · rw [List.mem_singleton] at h
    rw [h] at he0
    exact Finset.mem_singleton.mpr he0

/-- **Premises and honest acceptance of `FSCompat.chain_sound`** on `smallChain`: every doomed chain escapes through at
most one digest (premises); the chain of the honest heads `[true]` is alive at its end (honest acceptance). -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Option (Fin 8 × Bool) → Fin 8
  premises _ := ∀ τ it, 0 ≤ τ.length → ¬ compatSt τ → EscapesWithin (fun d : Fin 8 => compatSt (τ ++ [(it, d)])) 1
  honestAccepts H := compatSt (smallChain.chainFrom H [] (([true] : List Bool).take 1))

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨zeroOracle, fun τ it _ hns => compat_escapes τ it hns, ⟨(true, 0), List.mem_singleton.mpr rfl, rfl⟩⟩

/-- The zero-query prover of the false claim: the heads `[true]`. -/
def compatProver : OC (Option (Fin 8 × Bool)) (Fin 8) (List Bool × Unit) := .ret ([true], ())

/-- **The cheating transcript at the chosen challenge**: the empty prefix is doomed, the chain alive under `0`. -/
theorem compat_event :
    ¬ compatSt (smallChain.chainFrom zeroOracle [] (((compatProver.run zeroOracle).1.take 1).take 0))
      ∧ compatSt (smallChain.chainFrom zeroOracle [] ((compatProver.run zeroOracle).1.take 1)) := by
  refine ⟨?_, ⟨(true, 0), List.mem_singleton.mpr rfl, rfl⟩⟩
  rintro ⟨e, he, -⟩
  cases he

/-- **`FSCompat.chain_sound` applied to the false claim** (`s = 0`, `k = 1`, `ℓ = 1`, `q = 0`). -/
theorem compatFixture :
    prH (fun H => ¬ compatSt (smallChain.chainFrom H [] (((compatProver.run H).1.take 1).take 0))
        ∧ compatSt (smallChain.chainFrom H [] ((compatProver.run H).1.take 1)))
      ≤ (((0 + 1 + 1) * 1 : ℕ) : ℝ≥0∞) / Fintype.card (Fin 8) + collBound (0 + 1 + 1) (Fin 8)
        + collBound (0 + 1 + 1 + 1) (Fin 8) :=
  FSCompat.chain_sound smallChain compatSt 0 1 (fun τ it _ hns => compat_escapes τ it hns) 0 1 compatProver trivial

/-- **The evaluated bound is below `1`**: `2/8 + 1/8 + 3/8 = 6/8`. -/
theorem compat_bound_lt_one :
    (((0 + 1 + 1) * 1 : ℕ) : ℝ≥0∞) / Fintype.card (Fin 8) + collBound (0 + 1 + 1) (Fin 8)
        + collBound (0 + 1 + 1 + 1) (Fin 8) < 1 := by
  rw [Fintype.card_fin, collBound_fin8, collBound_fin8, ENNReal.div_add_div_same, ENNReal.div_add_div_same,
    ← Nat.cast_add, ← Nat.cast_add]
  refine ENNReal.div_lt_of_lt_mul ?_
  rw [one_mul]
  exact_mod_cast (by decide : (0 + 1 + 1) * 1 + (0 + 1 + 1) * (0 + 1 + 1 - 1) / 2
    + (0 + 1 + 1 + 1) * (0 + 1 + 1 + 1 - 1) / 2 < 8)

end FSChainCompat

end ZK60.Lib
