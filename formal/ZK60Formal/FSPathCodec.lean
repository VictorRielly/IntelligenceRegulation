/-
D103 vacuity fix, J's budget item (coordinator, 2026-12-03): **the run's path-wise accounting with the first rungs, on
the code's chain.** `FSPathSched.lean`'s `fs_chain_sound_schedP_path`, `FSPathBlock.lean`'s `fs_path_run_8B_target`
and `B6bFirstRound.lean`'s first-rung accounting take, or feed, a `ChainEnc (PItem ..)` on a finite oracle domain,
which cannot exist (the vacuity finding). Here the schedule runs on a code chain through a codec (`FSCodec.lean`).

* **`fs_codec_sound_schedP_path`**: `fs_chain_sound_schedP_path` on `fs_codec_sound_of_zpath`: a schedule of
  sub-protocols (`SubProtP`) with zones meeting `hand` and `frame`, hashed through a codec faithful below the run's last
  squeeze counter on any chain `C`: `q·εmax + B + collBound T D + collBound (T + 1) D`, `T = q + ℓW + 1`.
* `collBound_card_eq`, `card_Dig`: the code's digests (`ZK60.Exec.Dig`, 32 bytes) and `Dg` both have `2^256`
  elements, so their collision terms agree.
* `path_first_le_target`: `q·2^-100 + (εZone8B + εb + εj) + collisions ≤ εsTarget q` for `T ≤ 2^76`, from
  `B6bFirstRound.lean`'s `zone_block_first_le` (`412/2^110 ≈ 2^-101.31` for the query-free part).
* **`fs_codec_path_run_first_target`**: **the first-rung path-wise accounting as a theorem about a real chain.** A
  run whose every round error is at most `2^-100`, whose zone charges along every transcript sum to at most
  `εZone8B + εb + εj` (one block's zone, that block's first rung `εb ≤ 23/2^108`, J's source rung `εj ≤ 9/2^108`), with
  `ℓW + 1 ≤ 2^75` and digests of `2^256` elements, accepts a false statement from a prover making `q ≤ 2^75` queries
  with probability at most `εsTarget q = q·2^-100 + 2^-100`.
* **`fs_codec_path_run_first_target_J`**: the same at the code's types: statements and messages of at most
  `2^20 - 49` bytes, `jBytesCodec`, `jBytesChain` (`chainEncB` on `QB (2^20)`), the code's digests.

The zone structure (`hhand`, `hframe`, `hstart`, `hfinal`, and `hpath`: the charged rounds of every transcript lie in
one block-local zone) stays a premise, as in `FSPathBlock.lean`; the per-round bound `2^-100` and the first-rung totals
`εb`, `εj` are premises discharged by `B6bFirstRound.lean`'s `firstRoundV2_tot_le` and `firstRoundJ_tot_le` for the
first rungs.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.FSCodecBytes
import ZK60Formal.B6bFirstRound

set_option autoImplicit false

namespace ZK60.Sound

open scoped ENNReal
open Finset

section SchedPCodec

variable {X M D Q It : Type} [Fintype D] [Nonempty D] [Fintype Q] [DecidableEq Q] [DecidableEq D]

/-- **A schedule on a code chain, path-wise** (`fs_chain_sound_schedP_path` through a codec). -/
theorem fs_codec_sound_schedP_path (cs : List (SubProtP X M D)) (hwpos : ∀ c ∈ cs, ∀ i, 0 < c.w i) {m₀ : M}
    {K : ℕ} (cd : PCodec X M It K) (hK : ctr (wOfP cs) (nOfP cs) ≤ K)
    (C : ChainEnc It Q D) {Mf : Type} {L : X → Prop} {accept : X → List (M × List D) → Mf → Prop}
    (zone₀ : X → Finset ℕ) (zone : X → List (M × List D) → M → Finset ℕ)
    (hhand : ∀ x τ m, τ.length < nOfP cs → (∃ j ∈ lastZone zone₀ zone x τ, ¬ SOfP cs j x τ) →
      ∃ j ∈ zone x τ m, ¬ POfP cs j x τ m)
    (hframe : ∀ j x τ m (b : Fin (wOfP cs τ.length) → D), τ.length < nOfP cs → ownOfP cs τ.length ≠ j →
      j ∈ zone x τ m → ¬ POfP cs j x τ m → SOfP cs j x (τ ++ [(m, List.ofFn b)]) →
        ∃ j' ∈ zone x τ m, j < j' ∧ ¬ POfP cs j' x τ m)
    (εmax : ℝ≥0∞) (hε : ∀ c ∈ cs, ∀ i, i < c.n → c.er i ≤ εmax) (B : ℝ≥0∞)
    (hpath : ∀ x (τ : List (M × List D)), τ.length ≤ nOfP cs → ∃ Zb : Finset ℕ,
      (∀ i (hi : i < τ.length), ownOfP cs i ∈ zone x (τ.take i) (τ[i]).1 → ownOfP cs i ∈ Zb)
      ∧ ∑ k ∈ range cs.length, (if k ∈ Zb then totAtP cs k else 0) ≤ B)
    (hstart : ∀ x, ¬ L x → ∃ j ∈ zone₀ x, ¬ SOfP cs j x [])
    (hfinal : ∀ x τ mf, τ.length = nOfP cs → (∃ j ∈ lastZone zone₀ zone x τ, ¬ SOfP cs j x τ) →
      ¬ accept x τ mf)
    (q : ℕ) (A : OC Q D (X × List M × Mf)) (hA : A.Bounded q) :
    prH (fun H => ¬ L (A.run H).1
        ∧ cd.acceptsW (nOfP cs) (wOfP cs) (wOfP_pos cs hwpos) (msgOfP cs) m₀ accept C H (A.run H).1
          (A.run H).2.1 (A.run H).2.2)
      ≤ (q : ℝ≥0∞) * εmax + B + collBound (q + ℓW (nOfP cs) (wOfP cs) + 1) D
        + collBound (q + ℓW (nOfP cs) (wOfP cs) + 1 + 1) D := by
  classical
  refine fs_codec_sound_of_zpath (wOfP_pos cs hwpos) cd hK C (schedP_zcomposed cs zone₀ zone hhand hframe) εmax
    (fun i hi => erOfP_le cs εmax hε i hi) B (fun x τ hτ => ?_) hstart hfinal q A hA
  obtain ⟨Zb, hZ, hsum⟩ := hpath x τ hτ
  refine ⟨Zb, hZ, le_of_eq_of_le ?_ hsum⟩
  have h := sumErOfP_zone cs (fun k => decide (k ∈ Zb))
  simp only [decide_eq_true_eq] at h
  exact h

end SchedPCodec

/-! ## The numbers: the first rungs in one block-local zone, in the approved target's form -/

/-- **The code's digests have `2^256` elements.** -/
theorem card_Dig : Fintype.card ZK60.Exec.Dig = 2 ^ 256 := by
  rw [card_vector, ← FinEnum.card_eq_fintypeCard]
  show (256 : ℕ) ^ 32 = 2 ^ 256
  norm_num

/-- Two digest types of `2^256` elements give the same collision terms. -/
theorem collBound_card_eq {D : Type} [Fintype D] (hD : Fintype.card D = 2 ^ 256) (T : ℕ) :
    collBound T D = collBound T Dg := by
  unfold collBound
  rw [hD, show Fintype.card Dg = 2 ^ 128 * 2 ^ 128 by simp [Dg]]
  norm_num

/-- **The first rungs' zone in the approved target's form**: with digests of `2^256` elements and `T ≤ 2^76`,
`q·2^-100 + (εZone8B + εb + εj) + collBound T + collBound (T + 1) ≤ εsTarget q` (`zone_block_first_le`). -/
theorem path_first_le_target {q T : ℕ} (hT : T ≤ 2 ^ 76) {εb εj : ℝ≥0∞}
    (hb : εb ≤ ((23 : ℕ) : ℝ≥0∞) / ((2 ^ 108 : ℕ) : ℝ≥0∞)) (hj : εj ≤ ((9 : ℕ) : ℝ≥0∞) / ((2 ^ 108 : ℕ) : ℝ≥0∞))
    {D : Type} [Fintype D] (hD : Fintype.card D = 2 ^ 256) :
    (q : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 100 + (εZone8B + εb + εj) + collBound T D + collBound (T + 1) D ≤ εsTarget q := by
  rw [collBound_card_eq hD, collBound_card_eq hD, εsTarget, add_assoc, add_assoc]
  refine add_le_add le_rfl ?_
  have h := ZK60.B6b.zone_block_first_le hT hb hj
  simpa only [add_assoc] using h

/-! ## The run with its first rungs on a code chain -/

section RunFirst

variable {X M D Q It : Type} [Fintype D] [Nonempty D] [Fintype Q] [DecidableEq Q] [DecidableEq D]

/-- **The first-rung path-wise accounting on a code chain, in the approved target's form.** A schedule of
sub-protocols hashed through a codec on a chain `C`, every round error at most `2^-100`, the zone charges along every
transcript at most `εZone8B + εb + εj` (one block's zone with that block's first rung and J's source rung), digests of
`2^256` elements, `ℓW + 1 ≤ 2^75`: a prover making `q ≤ 2^75` hash queries gets a false statement accepted with
probability at most `εsTarget q = q·2^-100 + 2^-100`. -/
theorem fs_codec_path_run_first_target (cs : List (SubProtP X M D)) (hwpos : ∀ c ∈ cs, ∀ i, 0 < c.w i) {m₀ : M}
    {K : ℕ} (cd : PCodec X M It K) (hK : ctr (wOfP cs) (nOfP cs) ≤ K)
    (C : ChainEnc It Q D) (hD : Fintype.card D = 2 ^ 256) {Mf : Type} {L : X → Prop}
    {accept : X → List (M × List D) → Mf → Prop}
    (zone₀ : X → Finset ℕ) (zone : X → List (M × List D) → M → Finset ℕ)
    (hhand : ∀ x τ m, τ.length < nOfP cs → (∃ j ∈ lastZone zone₀ zone x τ, ¬ SOfP cs j x τ) →
      ∃ j ∈ zone x τ m, ¬ POfP cs j x τ m)
    (hframe : ∀ j x τ m (b : Fin (wOfP cs τ.length) → D), τ.length < nOfP cs → ownOfP cs τ.length ≠ j →
      j ∈ zone x τ m → ¬ POfP cs j x τ m → SOfP cs j x (τ ++ [(m, List.ofFn b)]) →
        ∃ j' ∈ zone x τ m, j < j' ∧ ¬ POfP cs j' x τ m)
    (hε : ∀ c ∈ cs, ∀ i, i < c.n → c.er i ≤ (2⁻¹ : ℝ≥0∞) ^ 100)
    {εb εj : ℝ≥0∞} (hb : εb ≤ ((23 : ℕ) : ℝ≥0∞) / ((2 ^ 108 : ℕ) : ℝ≥0∞))
    (hj : εj ≤ ((9 : ℕ) : ℝ≥0∞) / ((2 ^ 108 : ℕ) : ℝ≥0∞))
    (hpath : ∀ x (τ : List (M × List D)), τ.length ≤ nOfP cs → ∃ Zb : Finset ℕ,
      (∀ i (hi : i < τ.length), ownOfP cs i ∈ zone x (τ.take i) (τ[i]).1 → ownOfP cs i ∈ Zb)
      ∧ ∑ k ∈ range cs.length, (if k ∈ Zb then totAtP cs k else 0) ≤ εZone8B + εb + εj)
    (hstart : ∀ x, ¬ L x → ∃ j ∈ zone₀ x, ¬ SOfP cs j x [])
    (hfinal : ∀ x τ mf, τ.length = nOfP cs → (∃ j ∈ lastZone zone₀ zone x τ, ¬ SOfP cs j x τ) →
      ¬ accept x τ mf)
    (hℓ : ℓW (nOfP cs) (wOfP cs) + 1 ≤ 2 ^ 75)
    (q : ℕ) (hq : q ≤ 2 ^ 75) (A : OC Q D (X × List M × Mf)) (hA : A.Bounded q) :
    prH (fun H => ¬ L (A.run H).1
        ∧ cd.acceptsW (nOfP cs) (wOfP cs) (wOfP_pos cs hwpos) (msgOfP cs) m₀ accept C H (A.run H).1
          (A.run H).2.1 (A.run H).2.2)
      ≤ εsTarget q :=
  (fs_codec_sound_schedP_path cs hwpos cd hK C zone₀ zone hhand hframe _ hε _ hpath hstart hfinal q A hA).trans
    (path_first_le_target (by rw [show (2 : ℕ) ^ 76 = 2 ^ 75 + 2 ^ 75 by norm_num]; omega) hb hj hD)

end RunFirst

section RunFirstJ

/-- **J's first-rung path-wise accounting on the code's chain at the code's types**: statements and messages of at
most `2^20 - 49` bytes hashed through `jBytesCodec` on `jBytesChain` (`chainEncB` on `QB (2^20)`), the code's
digests; `fs_codec_path_run_first_target` with those. -/
theorem fs_codec_path_run_first_target_J (cs : List (SubProtP (ByteStr (jL - 49)) (ByteStr (jL - 49)) ZK60.Exec.Dig))
    (hwpos : ∀ c ∈ cs, ∀ i, 0 < c.w i) {m₀ : ByteStr (jL - 49)} (hK : ctr (wOfP cs) (nOfP cs) ≤ 2 ^ 64)
    {Mf : Type} {L : ByteStr (jL - 49) → Prop}
    {accept : ByteStr (jL - 49) → List (ByteStr (jL - 49) × List ZK60.Exec.Dig) → Mf → Prop}
    (zone₀ : ByteStr (jL - 49) → Finset ℕ)
    (zone : ByteStr (jL - 49) → List (ByteStr (jL - 49) × List ZK60.Exec.Dig) → ByteStr (jL - 49) → Finset ℕ)
    (hhand : ∀ x τ m, τ.length < nOfP cs → (∃ j ∈ lastZone zone₀ zone x τ, ¬ SOfP cs j x τ) →
      ∃ j ∈ zone x τ m, ¬ POfP cs j x τ m)
    (hframe : ∀ j x τ m (b : Fin (wOfP cs τ.length) → ZK60.Exec.Dig), τ.length < nOfP cs → ownOfP cs τ.length ≠ j →
      j ∈ zone x τ m → ¬ POfP cs j x τ m → SOfP cs j x (τ ++ [(m, List.ofFn b)]) →
        ∃ j' ∈ zone x τ m, j < j' ∧ ¬ POfP cs j' x τ m)
    (hε : ∀ c ∈ cs, ∀ i, i < c.n → c.er i ≤ (2⁻¹ : ℝ≥0∞) ^ 100)
    {εb εj : ℝ≥0∞} (hb : εb ≤ ((23 : ℕ) : ℝ≥0∞) / ((2 ^ 108 : ℕ) : ℝ≥0∞))
    (hj : εj ≤ ((9 : ℕ) : ℝ≥0∞) / ((2 ^ 108 : ℕ) : ℝ≥0∞))
    (hpath : ∀ x (τ : List (ByteStr (jL - 49) × List ZK60.Exec.Dig)), τ.length ≤ nOfP cs → ∃ Zb : Finset ℕ,
      (∀ i (hi : i < τ.length), ownOfP cs i ∈ zone x (τ.take i) (τ[i]).1 → ownOfP cs i ∈ Zb)
      ∧ ∑ k ∈ range cs.length, (if k ∈ Zb then totAtP cs k else 0) ≤ εZone8B + εb + εj)
    (hstart : ∀ x, ¬ L x → ∃ j ∈ zone₀ x, ¬ SOfP cs j x [])
    (hfinal : ∀ x τ mf, τ.length = nOfP cs → (∃ j ∈ lastZone zone₀ zone x τ, ¬ SOfP cs j x τ) →
      ¬ accept x τ mf)
    (hℓ : ℓW (nOfP cs) (wOfP cs) + 1 ≤ 2 ^ 75)
    (q : ℕ) (hq : q ≤ 2 ^ 75)
    (A : OC (ZK60.Exec.QB jL) ZK60.Exec.Dig (ByteStr (jL - 49) × List (ByteStr (jL - 49)) × Mf))
    (hA : A.Bounded q) :
    prH (fun H => ¬ L (A.run H).1
        ∧ jBytesCodec.acceptsW (nOfP cs) (wOfP cs) (wOfP_pos cs hwpos) (msgOfP cs) m₀ accept jBytesChain H
          (A.run H).1 (A.run H).2.1 (A.run H).2.2)
      ≤ εsTarget q :=
  fs_codec_path_run_first_target cs hwpos jBytesCodec hK jBytesChain card_Dig zone₀ zone hhand hframe hε hb hj hpath
    hstart hfinal hℓ q hq A hA

end RunFirstJ

/-! ## A worked instance at the code's types, every premise proved -/

section Witness

/-- **A one-round sub-protocol at the code's types** for the claim "the statement is empty": its state is the claim,
so its round error is `0`. -/
noncomputable def emptyClaimP : SubProtP (ByteStr (jL - 49)) (ByteStr (jL - 49)) ZK60.Exec.Dig where
  n := 1
  w _ := 1
  hasMsg _ := true
  er _ := 0
  St y _ := y.1.1 = []
  pre y _ _ := y.1.1 = []
  rbr _ _ _ _ hns := le_of_eq
    (MeasureTheory.measure_mono_null (fun _ hb => (hns hb).elim) MeasureTheory.measure_empty)
  pend _ _ := True
  pendM _ _ _ := True
  post _ _ := True

theorem emptyClaimP_wpos : ∀ c ∈ [emptyClaimP], ∀ i, 0 < c.w i := by
  intro c hc i
  rw [List.mem_singleton] at hc
  subst hc
  exact Nat.one_pos

theorem emptyClaimP_S (x : ByteStr (jL - 49)) (τ : List (ByteStr (jL - 49) × List ZK60.Exec.Dig)) (h : τ.length ≤ 1) :
    SOfP [emptyClaimP] 0 x τ ↔ x.1 = [] := by
  simp [SOfP, winStP, offsP, emptyClaimP, h]

theorem emptyClaimP_P (x : ByteStr (jL - 49)) (τ : List (ByteStr (jL - 49) × List ZK60.Exec.Dig))
    (m : ByteStr (jL - 49)) (h : τ.length < 1) : POfP [emptyClaimP] 0 x τ m ↔ x.1 = [] := by
  simp [POfP, winPreP, offsP, emptyClaimP, h]

theorem emptyClaimP_own (i : ℕ) (h : i < 1) : ownOfP [emptyClaimP] i = 0 := by
  simp [ownOfP, emptyClaimP, h]

/-- The zero-query prover at the code's types: a one-byte (non-empty, so false) statement and one empty message. -/
def emptyClaimProver : OC (ZK60.Exec.QB jL) ZK60.Exec.Dig (ByteStr (jL - 49) × List (ByteStr (jL - 49)) × Unit) :=
  .ret (⟨[7], by decide⟩, [⟨[], Nat.zero_le _⟩], ())

/-- **`fs_codec_path_run_first_target_J` applied, every premise proved**: the one-round schedule `[emptyClaimP]` in
one zone `{0}`, the claim "the statement is empty", zero first-rung terms, the zero-query prover. -/
theorem fs_codec_path_run_first_target_J_witness :
    prH (fun H => ¬ ((emptyClaimProver.run H).1.1 = [])
        ∧ jBytesCodec.acceptsW (nOfP [emptyClaimP]) (wOfP [emptyClaimP]) (wOfP_pos [emptyClaimP] emptyClaimP_wpos)
          (msgOfP [emptyClaimP]) ⟨[], Nat.zero_le _⟩
          (fun x (_ : List (ByteStr (jL - 49) × List ZK60.Exec.Dig)) (_ : Unit) => x.1 = []) jBytesChain H
          (emptyClaimProver.run H).1 (emptyClaimProver.run H).2.1 (emptyClaimProver.run H).2.2)
      ≤ εsTarget 0 := by
  have hz : ∀ (x : ByteStr (jL - 49)) (τ : List (ByteStr (jL - 49) × List ZK60.Exec.Dig)) j,
      j ∈ lastZone (fun _ : ByteStr (jL - 49) => ({0} : Finset ℕ))
        (fun (_ : ByteStr (jL - 49)) (_ : List (ByteStr (jL - 49) × List ZK60.Exec.Dig)) (_ : ByteStr (jL - 49)) =>
          ({0} : Finset ℕ)) x τ → j = 0 := by
    intro x τ j hj
    rw [lastZone_const, Finset.mem_singleton] at hj
    exact hj
  refine fs_codec_path_run_first_target_J [emptyClaimP] emptyClaimP_wpos (by decide)
    (L := fun x => x.1 = []) (zone₀ := fun _ => {0}) (zone := fun _ _ _ => {0})
    (fun x τ m hτ ⟨j, hj, hns⟩ => ⟨0, Finset.mem_singleton_self 0, by
      rw [hz x τ j hj] at hns
      have h1 : nOfP [emptyClaimP] = 1 := rfl
      rw [h1] at hτ
      exact fun hp => hns ((emptyClaimP_S x τ (by omega)).mpr ((emptyClaimP_P x τ m hτ).mp hp))⟩)
    (fun j x τ m _ hτ hown hj _ _ => by
      have h1 : nOfP [emptyClaimP] = 1 := rfl
      rw [h1] at hτ
      rw [Finset.mem_singleton] at hj
      exact absurd (by rw [emptyClaimP_own _ hτ, hj]) hown)
    (fun c hc i _ => by
      rw [List.mem_singleton] at hc
      subst hc
      exact zero_le)
    (εb := 0) (εj := 0) zero_le zero_le
    (fun x τ hτ => ⟨{0}, fun i hi _ => by
      have h1 : nOfP [emptyClaimP] = 1 := rfl
      rw [h1] at hτ
      rw [emptyClaimP_own i (by omega)]
      exact Finset.mem_singleton_self 0, by
        simp [totAtP, SubProtP.tot, emptyClaimP]⟩)
    (fun x hx => ⟨0, Finset.mem_singleton_self 0, (emptyClaimP_S x [] (by simp)).not.mpr hx⟩)
    (fun x τ _ hl ⟨j, hj, hns⟩ hacc => by
      rw [hz x τ j hj] at hns
      have h1 : nOfP [emptyClaimP] = 1 := rfl
      rw [h1] at hl
      exact hns ((emptyClaimP_S x τ (by omega)).mpr hacc))
    (by simp [ℓW, nOfP, wOfP, emptyClaimP]) 0 (Nat.zero_le _) emptyClaimProver trivial

end Witness

end ZK60.Sound
