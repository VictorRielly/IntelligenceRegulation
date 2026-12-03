/-
D103 fix of the vacuity finding (2026-12-03), steps (ii)-(iii): **the round-by-round and path-wise Fiat–Shamir bounds on
a chain that exists.** `FSPathRbr.lean`'s `fs_chain_sound_of_rbrWideT` and `FSPath.lean`'s `fs_chain_sound_of_zcomposed`
/ `fs_chain_sound_of_zpath` take `C : ChainEnc (PItem X M) Q D` with `[Fintype Q]`. `ChainEnc`'s link has a left
inverse, so it is injective, and `PItem X M` is infinite (its squeeze counter is a natural number): no such `C` exists
and those theorems cannot be applied. Here the protocol's items are hashed through a CODEC into any chain item type
`It` with any `C : ChainEnc It Q D`, e.g. the code's bounded chain `ZK60.Exec.chainEncB` on `ItB L` / `QB L`.

* **`PCodec X M It K`**: an encoding `enc` of protocol items into chain items with a reading back `view`, faithful
  (`view (enc p) = p`) on the statements, the messages and the squeeze counters below `K`. A run of `n` rounds of
  widths `w` uses only the counters below `ctr w n`, so `ctr w n ≤ K` is all the bounds need.
* **`PCodec.steps`**: the protocol's steps (`pSteps`) carried to `It` through the codec; their items read back as the
  protocol's (`steps_items_view`, `steps_ents_view`).
* **`freeEnc`**: the free chain on protocol items (oracle domain `Option (D × PItem X M)`, infinite). No probability
  is taken on it; it carries `FSPathRbr.lean`'s deterministic lemmas (`vSumFrom_pHeadsW_le`, `chainAcceptsW_length`)
  to the codec's chain through `chainFrom_enc` / `vSumFrom_enc`, so they are reused, not restated.
* **`PCodec.acceptsW`**: the verifier: it hashes the encodings of its items on `C`'s chain and reads them back.
* **`fs_codec_sound_of_rbrWideT`**: `q·εmax + B + collBound T D + collBound (T + 1) D`, `T = q + ℓW n w + 1`, the bound
  of `fs_chain_sound_of_rbrWideT`, through `FSPathWide.lean`'s `chain_sound_wide_seq_step` (item-generic).
* **`fs_codec_sound_of_zcomposed`**, **`fs_codec_sound_of_zpath`**: the path-wise forms on `ZComposed` and
  `trSum_zone_le` (unchanged, chain-free).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.FSPath

set_option autoImplicit false

namespace ZK60.Sound

open scoped ENNReal
open Finset

/-! ## The free chain on protocol items -/

/-- **The free chain on protocol items**: the start query is `none`, the link of `d` and `it` is `some (d, it)`. Its
oracle domain is infinite; it only carries deterministic bookkeeping. -/
def freeEnc (X M D : Type) : ChainEnc (PItem X M) (Option (D × PItem X M)) D where
  start := none
  link d it := some (d, it)
  ldec y := y
  ldec_link _ _ := rfl
  ldec_start := rfl

/-! ## Codecs -/

/-- **A codec of protocol items into chain items**, faithful on the statements, the messages and the squeeze counters
below `K`. -/
structure PCodec (X M It : Type) (K : ℕ) where
  enc : PItem X M → It
  view : It → PItem X M
  view_stmt : ∀ x, view (enc (.stmt x)) = .stmt x
  view_msg : ∀ m, view (enc (.msg m)) = .msg m
  view_sq : ∀ c, c < K → view (enc (.sq c)) = .sq c

namespace PCodec

section Steps

variable {X M It : Type} {K : ℕ} (cd : PCodec X M It K)

/-- A squeeze step's continuation stays below `ctr w n`, where the codec is faithful. -/
theorem view_pCont (n : ℕ) (w : ℕ → ℕ) (hw : ∀ i, 0 < w i) (hK : ctr w n ≤ K) (it : It) (k : ℕ)
    (hk : k + 1 < pWd n w (cd.view it)) : cd.view (cd.enc (pCont (cd.view it) k)) = pCont (cd.view it) k := by
  cases h : cd.view it with
  | stmt x =>
    rw [h] at hk
    simp [pWd] at hk
  | msg m =>
    rw [h] at hk
    simp [pWd] at hk
  | sq c =>
    rw [h] at hk
    simp only [pWd, sqWidth] at hk
    split_ifs at hk with hex
    · obtain ⟨hi, hc⟩ := Classical.choose_spec hex
      have h1 : ctr w (Classical.choose hex + 1) ≤ ctr w n := (ctr_strictMono hw).monotone (by omega)
      have h2 : ctr w (Classical.choose hex + 1) = ctr w (Classical.choose hex) + w (Classical.choose hex) := rfl
      exact cd.view_sq _ (by omega)
    · omega

/-- The step items, read back, are the protocol's. -/
theorem view_stepItem (n : ℕ) (w : ℕ → ℕ) (hw : ∀ i, 0 < w i) (hK : ctr w n ≤ K) (it : It) :
    ∀ i, i < pWd n w (cd.view it) →
      cd.view (stepItem (fun it j => cd.enc (pCont (cd.view it) j)) it i) = stepItem pCont (cd.view it) i
  | 0, _ => rfl
  | k + 1, hk => cd.view_pCont n w hw hK it k hk

/-- **The protocol's steps through the codec.** -/
noncomputable def steps (n : ℕ) (w : ℕ → ℕ) (hw : ∀ i, 0 < w i) (hK : ctr w n ≤ K) : Steps It where
  wd it := pWd n w (cd.view it)
  wd_pos it := (pSteps (X := X) (M := M) n w hw).wd_pos (cd.view it)
  cont it j := cd.enc (pCont (cd.view it) j)
  distinct it i j hi hj h := by
    have h' := congrArg cd.view h
    rw [cd.view_stepItem n w hw hK it i hi, cd.view_stepItem n w hw hK it j hj] at h'
    exact (pSteps (X := X) (M := M) n w hw).distinct (cd.view it) i j hi hj h'

variable (n : ℕ) (w : ℕ → ℕ) (hw : ∀ i, 0 < w i) (hK : ctr w n ≤ K)

/-- A step's items read back as the protocol step's. -/
theorem steps_items_view (it : It) :
    ((cd.steps n w hw hK).items it).map cd.view = (pSteps (X := X) (M := M) n w hw).items (cd.view it) := by
  simp only [Steps.items, List.map_map]
  exact List.map_congr_left (fun i hi => cd.view_stepItem n w hw hK it i (List.mem_range.mp hi))

/-- The step of a faithfully encoded item is the encoding of the protocol's step. -/
theorem steps_items_enc (h : PItem X M) (hf : cd.view (cd.enc h) = h) :
    (cd.steps n w hw hK).items (cd.enc h) = ((pSteps (X := X) (M := M) n w hw).items h).map cd.enc := by
  simp only [Steps.items, List.map_map]
  show (List.range (pWd n w (cd.view (cd.enc h)))).map _ = (List.range (pWd n w h)).map _
  rw [hf]
  refine List.map_congr_left (fun i _ => ?_)
  cases i with
  | zero => rfl
  | succ k =>
    show cd.enc (pCont (cd.view (cd.enc h)) k) = cd.enc (pCont h k)
    rw [hf]

/-- Entries read back position by position. -/
theorem zipItems_map_congr {It₁ It₂ D : Type} (g : It₁ → It₂) (f : ℕ → It₁) (f' : ℕ → It₂) :
    ∀ (j : ℕ) (ds : List D), (∀ k, j ≤ k → k < j + ds.length → g (f k) = f' k) →
      (zipItems f j ds).map (Prod.map g id) = zipItems f' j ds
  | _, [], _ => rfl
  | j, d :: ds, h => by
    simp only [zipItems, List.map_cons, Prod.map_apply, id_eq]
    rw [h j le_rfl (by simp), zipItems_map_congr g f f' (j + 1) ds
      (fun k h1 h2 => h k (by omega) (by simp only [List.length_cons]; omega))]

/-- A step's entries, read back, are the protocol step's. -/
theorem steps_ents_view {D : Type} (it : It) (ds : List D) (hds : ds.length ≤ pWd n w (cd.view it)) :
    ((cd.steps n w hw hK).ents it ds).map (Prod.map cd.view id)
      = (pSteps (X := X) (M := M) n w hw).ents (cd.view it) ds :=
  zipItems_map_congr cd.view _ _ 0 ds (fun k _ hk => cd.view_stepItem n w hw hK it k (by omega))

/-- Items of whole steps read back as items of whole protocol steps. -/
theorem flatMap_steps_view : ∀ hs : List It,
    (hs.flatMap (cd.steps n w hw hK).items).map cd.view
      = (hs.map cd.view).flatMap (pSteps (X := X) (M := M) n w hw).items
  | [] => rfl
  | h :: hs => by
    rw [List.flatMap_cons, List.map_append, cd.steps_items_view n w hw hK h, flatMap_steps_view hs, List.map_cons,
      List.flatMap_cons]

/-- Faithfully encoded heads give the encoding of the protocol's items. -/
theorem flatMap_steps_enc : ∀ hs : List (PItem X M), (∀ h ∈ hs, cd.view (cd.enc h) = h) →
    (hs.map cd.enc).flatMap (cd.steps n w hw hK).items
      = (hs.flatMap (pSteps (X := X) (M := M) n w hw).items).map cd.enc
  | [], _ => rfl
  | h :: hs, hf => by
    rw [List.map_cons, List.flatMap_cons, cd.steps_items_enc n w hw hK h (hf h List.mem_cons_self),
      flatMap_steps_enc hs (fun h' hh => hf h' (List.mem_cons_of_mem _ hh)), List.flatMap_cons, List.map_append]

include hK in
/-- The rounds' items are encoded faithfully. -/
theorem faithful_roundHeads {hasMsg : ℕ → Bool} : ∀ (ms : List M) (i : ℕ), i + ms.length ≤ n →
    ∀ p ∈ (roundHeads (X := X) w hasMsg i ms).flatMap (pSteps n w hw).items, cd.view (cd.enc p) = p
  | [], _, _ => by simp [roundHeads]
  | m :: ms, i, hn => by
    intro p hp
    have hi : i < n := by simp only [List.length_cons] at hn; omega
    rw [roundHeads, List.flatMap_append, List.flatMap_cons, List.mem_append, List.mem_append] at hp
    rcases hp with hp | hp | hp
    · by_cases hh : hasMsg i = true
      · rw [ite_eq_left hh, List.flatMap_cons, List.flatMap_nil, List.append_nil, pSteps_items_msg,
          List.mem_singleton] at hp
        rw [hp]
        exact cd.view_msg m
      · rw [ite_eq_right hh, List.flatMap_nil] at hp
        simp at hp
    · rw [pSteps_items_sq, sqWidth_ctr hw hi, List.mem_map] at hp
      obtain ⟨j, hj, rfl⟩ := hp
      rw [List.mem_range] at hj
      have h1 : ctr w (i + 1) ≤ ctr w n := (ctr_strictMono hw).monotone hi
      have h2 : ctr w (i + 1) = ctr w i + w i := rfl
      exact cd.view_sq _ (by omega)
    · exact faithful_roundHeads ms (i + 1) (by simp only [List.length_cons] at hn; omega) p hp

include hK in
/-- The verifier's items are encoded faithfully. -/
theorem faithful_pHeadsW {hasMsg : ℕ → Bool} (x : X) (ms : List M) :
    ∀ p ∈ (pHeadsW n w hasMsg x ms).flatMap (pSteps n w hw).items, cd.view (cd.enc p) = p := by
  intro p hp
  rw [pHeadsW, List.flatMap_cons, pSteps_items_stmt, List.singleton_append, List.mem_cons] at hp
  rcases hp with rfl | hp
  · exact cd.view_stmt x
  · exact cd.faithful_roundHeads n w hw hK (ms.take n) 0 (by rw [List.length_take]; omega) p hp

include hw hK in
/-- The verifier's heads are encoded faithfully. -/
theorem faithful_heads {hasMsg : ℕ → Bool} (x : X) (ms : List M) :
    ∀ h ∈ pHeadsW n w hasMsg x ms, cd.view (cd.enc h) = h := by
  intro h hh
  refine cd.faithful_pHeadsW n w hw hK x ms h (List.mem_flatMap.mpr ⟨h, hh, ?_⟩)
  simp only [Steps.items, List.mem_map, List.mem_range]
  exact ⟨0, (pSteps (X := X) (M := M) n w hw).wd_pos h, rfl⟩

end Steps

section Chain

variable {X M It Q D : Type} {K : ℕ} (cd : PCodec X M It K)

/-- The free chain's oracle, answered through a code chain `C` under `G`. -/
def hOf (C : ChainEnc It Q D) (G : Q → D) : Option (D × PItem X M) → D
  | none => G C.start
  | some (d, p) => G (C.link d (cd.enc p))

theorem lastD_enc (C : ChainEnc It Q D) (G : Q → D) (τ : List (PItem X M × D)) :
    C.lastD G (τ.map (Prod.map cd.enc id)) = (freeEnc X M D).lastD (cd.hOf C G) τ := by
  unfold ChainEnc.lastD
  rw [List.getLast?_map]
  cases τ.getLast? with
  | none => rfl
  | some p => rfl

/-- **The code chain of encoded items is the free chain, encoded.** -/
theorem chainFrom_enc (C : ChainEnc It Q D) (G : Q → D) :
    ∀ (its : List (PItem X M)) (τ : List (PItem X M × D)),
      C.chainFrom G (τ.map (Prod.map cd.enc id)) (its.map cd.enc)
        = ((freeEnc X M D).chainFrom (cd.hOf C G) τ its).map (Prod.map cd.enc id)
  | [], _ => rfl
  | it :: its, τ => by
    rw [List.map_cons, ChainEnc.chainFrom, ChainEnc.chainFrom, cd.lastD_enc C G τ]
    have h : (τ ++ [(it, cd.hOf C G ((freeEnc X M D).link ((freeEnc X M D).lastD (cd.hOf C G) τ) it))]).map
        (Prod.map cd.enc id)
        = τ.map (Prod.map cd.enc id) ++ [(cd.enc it, G (C.link ((freeEnc X M D).lastD (cd.hOf C G) τ) (cd.enc it)))] := by
      rw [List.map_append]
      rfl
    rw [← h]
    exact chainFrom_enc C G its _

/-- The free chain's items are the given items. -/
theorem free_chainFrom_fst (G : Option (D × PItem X M) → D) (its : List (PItem X M)) :
    ((freeEnc X M D).chainFrom G [] its).map Prod.fst = its := by
  obtain ⟨ext, hext, hmap⟩ := (freeEnc X M D).chainFrom_eq_append G its []
  rw [hext, List.nil_append, hmap]

/-- **Read back, the code chain of faithfully encoded items is the free chain.** -/
theorem chain_view (C : ChainEnc It Q D) (G : Q → D) (its : List (PItem X M))
    (hf : ∀ p ∈ its, cd.view (cd.enc p) = p) :
    (C.chainFrom G [] (its.map cd.enc)).map (Prod.map cd.view id) = (freeEnc X M D).chainFrom (cd.hOf C G) [] its := by
  have h := cd.chainFrom_enc C G its []
  rw [List.map_nil] at h
  rw [h, List.map_map]
  conv_rhs => rw [← List.map_id ((freeEnc X M D).chainFrom (cd.hOf C G) [] its)]
  refine List.map_congr_left (fun p hp => ?_)
  have hp1 : p.1 ∈ its := by
    rw [← free_chainFrom_fst (cd.hOf C G) its]
    exact List.mem_map_of_mem hp
  obtain ⟨a, b⟩ := p
  exact congrArg (fun z => (z, b)) (hf a hp1)

/-- **The charge along the code chain of encoded items, read back, is the free chain's.** -/
theorem vSumFrom_enc (C : ChainEnc It Q D) (G : Q → D) (e : List (PItem X M × D) → PItem X M → ℝ≥0∞) :
    ∀ (its : List (PItem X M)) (τ : List (PItem X M × D)),
      (∀ p ∈ τ, cd.view (cd.enc p.1) = p.1) → (∀ p ∈ its, cd.view (cd.enc p) = p) →
        C.vSumFrom (fun τ' it => e (τ'.map (Prod.map cd.view id)) (cd.view it)) G (τ.map (Prod.map cd.enc id))
            (its.map cd.enc)
          = (freeEnc X M D).vSumFrom e (cd.hOf C G) τ its
  | [], _, _, _ => rfl
  | it :: its, τ, hτ, hits => by
    have hτ' : (τ.map (Prod.map cd.enc id)).map (Prod.map cd.view id) = τ := by
      rw [List.map_map]
      conv_rhs => rw [← List.map_id τ]
      refine List.map_congr_left (fun p hp => ?_)
      obtain ⟨a, b⟩ := p
      exact congrArg (fun z => (z, b)) (hτ (a, b) hp)
    rw [List.map_cons, ChainEnc.vSumFrom, ChainEnc.vSumFrom, hτ', hits it List.mem_cons_self, cd.lastD_enc C G τ]
    congr 1
    have h : (τ ++ [(it, cd.hOf C G ((freeEnc X M D).link ((freeEnc X M D).lastD (cd.hOf C G) τ) it))]).map
        (Prod.map cd.enc id)
        = τ.map (Prod.map cd.enc id) ++ [(cd.enc it, G (C.link ((freeEnc X M D).lastD (cd.hOf C G) τ) (cd.enc it)))] := by
      rw [List.map_append]
      rfl
    rw [← h]
    refine vSumFrom_enc C G e its _ (fun p hp => ?_) (fun p hp => hits p (List.mem_cons_of_mem _ hp))
    rcases List.mem_append.mp hp with hp | hp
    · exact hτ p hp
    · rw [List.mem_singleton] at hp
      rw [hp]
      exact hits it List.mem_cons_self

end Chain

/-! ## The verifier on the codec's chain -/

section Verifier

variable {X M It Q D : Type} {K : ℕ} (cd : PCodec X M It K)

/-- **The verifier on a code chain**: exactly `n` messages; it hashes the encodings of its items (the statement, then
per round the message and the round's squeezes) on `C`'s chain under `G`, reads the chain back through the codec as a
transcript of rounds, and the protocol's verifier accepts it. -/
def acceptsW (n : ℕ) (w : ℕ → ℕ) (hw : ∀ i, 0 < w i) (hasMsg : ℕ → Bool) (m₀ : M) {Mf : Type}
    (accept : X → List (M × List D) → Mf → Prop) (C : ChainEnc It Q D) (G : Q → D) (x : X) (ms : List M)
    (mf : Mf) : Prop :=
  ms.length = n ∧ ∃ ptr, rDecodeW n w hasMsg m₀ (((C.chainFrom G []
    (((pHeadsW n w hasMsg x ms).flatMap (pSteps n w hw).items).map cd.enc)).map (Prod.map cd.view id)).drop 1)
      = some (ptr, none, []) ∧ accept x ptr mf

end Verifier

end PCodec

/-! ## Fiat–Shamir on the codec's chain -/

section FS

variable {X M It Q D : Type} [Fintype Q] [DecidableEq Q] [Fintype D] [Nonempty D] [DecidableEq D]
variable {n : ℕ} {w : ℕ → ℕ} {hasMsg : ℕ → Bool} {m₀ : M}

/-- **Fiat–Shamir soundness with per-round errors on a code chain.** A protocol that is round-by-round sound with
per-round errors `er x τ m ≤ εmax` (`RbrWideT`, with the start and final conditions), whose round errors sum to at most
`B` along every transcript, hashed through a codec faithful below `ctr w n` on any chain `C`, accepts a false statement
from a prover making at most `q` hash queries with probability at most `q·εmax + B + collBound T D + collBound (T + 1) D`,
`T = q + ℓW n w + 1`. -/
theorem fs_codec_sound_of_rbrWideT (hw : ∀ i, 0 < w i) {K : ℕ} (cd : PCodec X M It K) (hK : ctr w n ≤ K)
    (C : ChainEnc It Q D) {Mf : Type} {L : X → Prop} {accept : X → List (M × List D) → Mf → Prop}
    {St : X → List (M × List D) → Prop} {er : X → List (M × List D) → M → ℝ≥0∞} (hR : RbrWideT n w St er)
    (εmax : ℝ≥0∞) (hε : ∀ x τ m, τ.length < n → er x τ m ≤ εmax) (B : ℝ≥0∞)
    (hB : ∀ x τ, τ.length ≤ n → trSumFrom er x [] τ ≤ B) (hstart : ∀ x, ¬ L x → ¬ St x [])
    (hfinal : ∀ x τ mf, τ.length = n → ¬ St x τ → ¬ accept x τ mf)
    (q : ℕ) (A : OC Q D (X × List M × Mf)) (hA : A.Bounded q) :
    prH (fun H => ¬ L (A.run H).1
        ∧ cd.acceptsW n w hw hasMsg m₀ accept C H (A.run H).1 (A.run H).2.1 (A.run H).2.2)
      ≤ (q : ℝ≥0∞) * εmax + B + collBound (q + ℓW n w + 1) D + collBound (q + ℓW n w + 1 + 1) D := by
  set St' : List (Q × D) → List (It × D) → Prop :=
    fun _ τ => liftStW (Q := Q) n w hasMsg m₀ (fun _ => St) [] (τ.map (Prod.map cd.view id)) with hSt'
  set e' : List (It × D) → It → ℝ≥0∞ :=
    fun τ it => eW n w hasMsg m₀ er (τ.map (Prod.map cd.view id)) (cd.view it) with he'
  set heads : X × List M × Mf → List It := fun o => (pHeadsW n w hasMsg o.1 o.2.1).map cd.enc with hheads
  have hitems : ∀ o, (heads o).flatMap (cd.steps n w hw hK).items
      = ((pHeadsW n w hasMsg o.1 o.2.1).flatMap (pSteps (X := X) (M := M) n w hw).items).map cd.enc :=
    fun o => cd.flatMap_steps_enc n w hw hK _ (cd.faithful_heads n w hw hK o.1 o.2.1)
  have hround : ∀ (P : List (Q × D)) (τ : List (It × D)) (it : It), 1 ≤ τ.length →
      (∃ hs : List It, τ.map Prod.fst = hs.flatMap (cd.steps n w hw hK).items) → ¬ St' P τ →
      (PMF.uniformOfFintype (Fin ((cd.steps n w hw hK).wd it) → D)).toOuterMeasure
          {b | St' P (τ ++ (cd.steps n w hw hK).ents it (List.ofFn b))}
        ≤ e' τ it := by
    intro P τ it hlen ⟨hs, hhs⟩ hns
    have hbd : ∃ hs' : List (PItem X M), (τ.map (Prod.map cd.view id)).map Prod.fst
        = hs'.flatMap (pSteps (X := X) (M := M) n w hw).items := by
      refine ⟨hs.map cd.view, ?_⟩
      rw [← cd.flatMap_steps_view n w hw hK hs, ← hhs, List.map_map, List.map_map]
      exact List.map_congr_left (fun p _ => by simp)
    have key := liftStW_roundT (Q := Q) hw (fun _ => St) er (fun _ => hR) [] (τ.map (Prod.map cd.view id)) (cd.view it)
      (by rw [List.length_map]; exact hlen) hbd hns
    have hset : ∀ b : Fin ((cd.steps n w hw hK).wd it) → D,
        St' P (τ ++ (cd.steps n w hw hK).ents it (List.ofFn b))
          ↔ liftStW (Q := Q) n w hasMsg m₀ (fun _ => St) [] (τ.map (Prod.map cd.view id)
            ++ (pSteps (X := X) (M := M) n w hw).ents (cd.view it) (List.ofFn b)) := by
      intro b
      show liftStW (Q := Q) n w hasMsg m₀ (fun _ => St) []
        ((τ ++ (cd.steps n w hw hK).ents it (List.ofFn b)).map (Prod.map cd.view id)) ↔ _
      rw [List.map_append, cd.steps_ents_view n w hw hK it (List.ofFn b) (by rw [List.length_ofFn]; exact le_rfl)]
    have hsetEq : {b : Fin ((cd.steps n w hw hK).wd it) → D | St' P (τ ++ (cd.steps n w hw hK).ents it (List.ofFn b))}
        = {b | liftStW (Q := Q) n w hasMsg m₀ (fun _ => St) [] (τ.map (Prod.map cd.view id)
            ++ (pSteps (X := X) (M := M) n w hw).ents (cd.view it) (List.ofFn b))} := Set.ext hset
    rw [hsetEq]
    exact key
  have hB' : ∀ (H : Q → D) (o : X × List M × Mf),
      C.vSumFrom e' H [] ((heads o).flatMap (cd.steps n w hw hK).items) ≤ B := by
    intro H o
    rw [hitems o]
    have h := cd.vSumFrom_enc C H (eW n w hasMsg m₀ er) ((pHeadsW n w hasMsg o.1 o.2.1).flatMap
      (pSteps (X := X) (M := M) n w hw).items) [] (by simp) (cd.faithful_pHeadsW n w hw hK o.1 o.2.1)
    rw [List.map_nil] at h
    exact h.trans_le (vSumFrom_pHeadsW_le hw (freeEnc X M D) er B hB (cd.hOf C H) o.1 o.2.1)
  have hℓ : ∀ o, ((heads o).flatMap (cd.steps n w hw hK).items).length ≤ ℓW n w := fun o => by
    rw [hitems o, List.length_map]
    exact pHeadsW_length_le hw _ _
  have hmain := chain_sound_wide_seq_step C (cd.steps n w hw hK) St' 1 e' εmax (fun τ it => eW_le hε _ _) hround
    (fun _ _ _ _ _ _ _ _ _ _ => ⟨Iff.rfl, fun _ _ => Iff.rfl⟩) heads (ℓW n w) hℓ B hB' q A hA
  refine le_trans (MeasureTheory.measure_mono ?_) hmain
  rintro H ⟨hL, hlen, ptr, hdec, hacc⟩
  have hview := cd.chain_view C H ((pHeadsW n w hasMsg (A.run H).1 (A.run H).2.1).flatMap
    (pSteps (X := X) (M := M) n w hw).items) (cd.faithful_pHeadsW n w hw hK (A.run H).1 (A.run H).2.1)
  rw [hview] at hdec
  have hn := chainAcceptsW_length hw (freeEnc X M D) (cd.hOf C H) (A.run H).1 (A.run H).2.1 ptr hlen hdec
  obtain ⟨ext, hext, -⟩ := (freeEnc X M D).chainFrom_eq_append (cd.hOf C H)
    ((roundHeads w hasMsg 0 ((A.run H).2.1.take n)).flatMap (pSteps (X := X) (M := M) n w hw).items)
    [(PItem.stmt (A.run H).1, cd.hOf C H ((freeEnc X M D).link ((freeEnc X M D).lastD (cd.hOf C H) [])
      (PItem.stmt (A.run H).1)))]
  have hfull : (freeEnc X M D).chainFrom (cd.hOf C H) []
      ((pHeadsW n w hasMsg (A.run H).1 (A.run H).2.1).flatMap (pSteps n w hw).items)
      = (PItem.stmt (A.run H).1, cd.hOf C H ((freeEnc X M D).link ((freeEnc X M D).lastD (cd.hOf C H) [])
          (PItem.stmt (A.run H).1))) :: ext := by
    rw [pHeadsW, List.flatMap_cons, pSteps_items_stmt, List.singleton_append, ChainEnc.chainFrom,
      List.nil_append, hext, List.singleton_append]
  rw [hfull, List.drop_one, List.tail_cons] at hdec
  constructor
  · show ¬ liftStW (Q := Q) n w hasMsg m₀ (fun _ => St) []
      ((C.chainFrom H [] (((heads (A.run H)).take 1).flatMap (cd.steps n w hw hK).items)).map (Prod.map cd.view id))
    have h1 : ((heads (A.run H)).take 1).flatMap (cd.steps n w hw hK).items = [cd.enc (PItem.stmt (A.run H).1)] := by
      rw [show (heads (A.run H)).take 1 = [cd.enc (PItem.stmt (A.run H).1)] from rfl, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, cd.steps_items_enc n w hw hK _ (cd.view_stmt _), pSteps_items_stmt,
        List.map_singleton]
    rw [h1, ChainEnc.chainFrom, ChainEnc.chainFrom, List.nil_append, List.map_singleton, Prod.map_apply,
      cd.view_stmt]
    exact fun h => hstart _ hL h
  · show liftStW (Q := Q) n w hasMsg m₀ (fun _ => St) []
      ((C.chainFrom H [] ((heads (A.run H)).flatMap (cd.steps n w hw hK).items)).map (Prod.map cd.view id))
    rw [hitems, hview, hfull]
    show liftOfW St (A.run H).1 (rDecodeW n w hasMsg m₀ ext)
    rw [hdec]
    show St (A.run H).1 ptr
    by_contra hns
    exact hfinal _ _ _ hn hns hacc

end FS

/-! ## The path-wise bounds on the codec's chain -/

section ZoneFS

variable {X M It D J Q : Type} [Fintype D] [Nonempty D] [Fintype Q] [DecidableEq Q] [DecidableEq D]
variable {n : ℕ} {w : ℕ → ℕ} {hasMsg : ℕ → Bool} {m₀ : M}

/-- **The path-wise bound on a code chain** (`fs_chain_sound_of_zcomposed` on a chain that exists): a false statement
is accepted with probability at most `q·εmax + B + collBound T D + collBound (T + 1) D`, `εmax` the largest round error,
`B` a bound on the zone charges along every transcript. -/
theorem fs_codec_sound_of_zcomposed [LinearOrder J] (hw : ∀ i, 0 < w i) {K : ℕ} (cd : PCodec X M It K)
    (hK : ctr w n ≤ K) (C : ChainEnc It Q D) {Mf : Type} {L : X → Prop}
    {accept : X → List (M × List D) → Mf → Prop} {own : ℕ → J} {S : J → X → List (M × List D) → Prop}
    {pre : J → X → List (M × List D) → M → Prop} {er : ℕ → ℝ≥0∞} {zone₀ : X → Finset J}
    {zone : X → List (M × List D) → M → Finset J} (h : ZComposed n w own S pre er zone₀ zone)
    (εmax : ℝ≥0∞) (hε : ∀ i, i < n → er i ≤ εmax) (B : ℝ≥0∞)
    (hB : ∀ x τ, τ.length ≤ n → trSumFrom (zEr own er zone) x [] τ ≤ B)
    (hstart : ∀ x, ¬ L x → ∃ j ∈ zone₀ x, ¬ S j x [])
    (hfinal : ∀ x τ mf, τ.length = n → (∃ j ∈ lastZone zone₀ zone x τ, ¬ S j x τ) → ¬ accept x τ mf)
    (q : ℕ) (A : OC Q D (X × List M × Mf)) (hA : A.Bounded q) :
    prH (fun H => ¬ L (A.run H).1
        ∧ cd.acceptsW n w hw hasMsg m₀ accept C H (A.run H).1 (A.run H).2.1 (A.run H).2.2)
      ≤ (q : ℝ≥0∞) * εmax + B + collBound (q + ℓW n w + 1) D + collBound (q + ℓW n w + 1 + 1) D :=
  fs_codec_sound_of_rbrWideT hw cd hK C h.rbrWideT εmax
    (fun x τ m hτ => (zEr_le own er zone x τ m).trans (hε _ hτ)) B hB
    (fun x hx hall => by
      obtain ⟨j, hj, hd⟩ := hstart x hx
      exact hd (hall j (by rw [lastZone_nil]; exact hj)))
    (fun x τ mf hl hns => hfinal x τ mf hl (by
      by_contra hno
      push Not at hno
      exact hns hno)) q A hA

/-- **The path-wise bound on a code chain, in its path form** (`fs_chain_sound_of_zpath` on a chain that exists): if
along every transcript the rounds charged are owned by the sub-protocols of one set `Zb` whose round errors sum to at
most `B`, the query-free part is `B`. -/
theorem fs_codec_sound_of_zpath [LinearOrder J] (hw : ∀ i, 0 < w i) {K : ℕ} (cd : PCodec X M It K)
    (hK : ctr w n ≤ K) (C : ChainEnc It Q D) {Mf : Type} {L : X → Prop}
    {accept : X → List (M × List D) → Mf → Prop} {own : ℕ → J} {S : J → X → List (M × List D) → Prop}
    {pre : J → X → List (M × List D) → M → Prop} {er : ℕ → ℝ≥0∞} {zone₀ : X → Finset J}
    {zone : X → List (M × List D) → M → Finset J} (h : ZComposed n w own S pre er zone₀ zone)
    (εmax : ℝ≥0∞) (hε : ∀ i, i < n → er i ≤ εmax) (B : ℝ≥0∞)
    (hpath : ∀ x (τ : List (M × List D)), τ.length ≤ n → ∃ Zb : Finset J,
      (∀ i (hi : i < τ.length), own i ∈ zone x (τ.take i) (τ[i]).1 → own i ∈ Zb)
      ∧ ∑ i ∈ range n, (if own i ∈ Zb then er i else 0) ≤ B)
    (hstart : ∀ x, ¬ L x → ∃ j ∈ zone₀ x, ¬ S j x [])
    (hfinal : ∀ x τ mf, τ.length = n → (∃ j ∈ lastZone zone₀ zone x τ, ¬ S j x τ) → ¬ accept x τ mf)
    (q : ℕ) (A : OC Q D (X × List M × Mf)) (hA : A.Bounded q) :
    prH (fun H => ¬ L (A.run H).1
        ∧ cd.acceptsW n w hw hasMsg m₀ accept C H (A.run H).1 (A.run H).2.1 (A.run H).2.2)
      ≤ (q : ℝ≥0∞) * εmax + B + collBound (q + ℓW n w + 1) D + collBound (q + ℓW n w + 1 + 1) D :=
  fs_codec_sound_of_zcomposed hw cd hK C h εmax hε B
    (fun x τ hτ => by
      obtain ⟨Zb, hZ, hsum⟩ := hpath x τ hτ
      exact (trSum_zone_le own er zone x τ n hτ Zb hZ).trans hsum) hstart hfinal q A hA

end ZoneFS

end ZK60.Sound
