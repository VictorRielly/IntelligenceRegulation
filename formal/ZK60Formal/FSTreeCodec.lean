/-
D103 fix of the vacuity finding (2026-12-03), step (ii): **the tree of chains on a chain that exists.**
`FSTreeRbr.lean`'s `Tree.fs_tree_sound` takes `C : ChainEnc (TItem X J M) Q D` with `[Fintype Q]`; `TItem X J M` is
`PItem (X ⊕ J) M`, infinite, so no such `C` exists (the vacuity finding). Here the tree's items are hashed through a codec
(`FSCodec.lean`'s `PCodec`) into any chain item type `It` with any `C : ChainEnc It Q D`, e.g. the code's bounded chain
`ZK60.Exec.chainEncB` on `ItB L` / `QB L`.

* `Tree.itemsC`, `forkItemsC`, `forkChainC`, `joinHeadC`, `joinChainC`, `verOCC`, `AcceptsC`: the tree verifier on
  the codec's chain; the join's head is computed from the forks' code chains read back through the codec.
* `items_faithful`, `chain_view_items`, `joinHeadC_eq`: read back, the code chains are the free chain's
  (`FSCodec.lean`'s `freeEnc`), so `FSTreeRbr.lean`'s deterministic lemmas (`decode_length`, `liftT_two`,
  `liftT_chain`) apply to them unchanged.
* **`Tree.fs_tree_codec_sound`**: `fs_tree_sound`'s bound, `(q + ℓT)·ε + collBound (q + ℓT) D + collBound (q + ℓT + 1) D`,
  through `FSTree.lean`'s item-generic `tree_sound_wide`, for a codec faithful below every branch's last squeeze counter.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.FSTreeRbr
import ZK60Formal.FSCodec

set_option autoImplicit false

namespace ZK60.Sound

open scoped ENNReal
open Finset

namespace Tree

section Codec

variable {X J M D B It Q : Type} (T : Tree X J M D B) {K : ℕ} (cd : PCodec (X ⊕ J) M It K)

/-- A branch chain's items, encoded. -/
noncomputable def itemsC (b : B) (x : X) (j : J) (ms : List M) : List It := (T.items b x j ms).map cd.enc

/-- The forks' encoded item lists. -/
noncomputable def forkItemsC (x : X) (msF : ℕ → List M) : List (List It) :=
  (List.range T.nf).map (fun k => T.itemsC cd (T.fk k) x (T.fkHead k) (msF k))

variable (C : ChainEnc It Q D)

/-- Fork `k`'s code chain. -/
noncomputable def forkChainC (H : Q → D) (x : X) (k : ℕ) (ms : List M) : List (It × D) :=
  C.chainFrom H [] (T.itemsC cd (T.fk k) x (T.fkHead k) ms)

/-- **The join's head on the code chains**: computed from the forks' code chains, read back through the codec. -/
noncomputable def joinHeadC (H : Q → D) (x : X) (msF : ℕ → List M) : J :=
  T.joinOf x (((T.forkItemsC cd x msF).map (C.chainFrom H [])).map (fun τ => τ.map (Prod.map cd.view id)))

/-- The join's code chain. -/
noncomputable def joinChainC (H : Q → D) (x : X) (msF : ℕ → List M) (msJ : List M) : List (It × D) :=
  C.chainFrom H [] (T.itemsC cd T.jn x (T.joinHeadC cd C H x msF) msJ)

/-- **The verifier's hashing on the code chains**: every fork chain, then the join chain, whose head it computes from
the forks' chains read back. -/
noncomputable def verOCC {Mf : Type} (o : X × (ℕ → List M) × List M × Mf) : OC Q D (List (It × D)) :=
  (C.chainsOC (T.forkItemsC cd o.1 o.2.1)).bind (fun τs =>
    C.chainOC (T.itemsC cd T.jn o.1 (T.joinOf o.1 (τs.map (fun τ => τ.map (Prod.map cd.view id)))) o.2.2.1))

/-- **The tree verifier on the code chains accepts**: every fork `k < nf` and the join, read back through the codec,
read as whole transcripts of their branches that their verifiers accept. -/
def AcceptsC {Mf : Type} (accF : ℕ → X × J → List (M × List D) → Mf → Prop)
    (accJ : X × J → List (M × List D) → Mf → Prop) (H : Q → D) (x : X) (msF : ℕ → List M) (msJ : List M)
    (mf : Mf) : Prop :=
  (∀ k < T.nf, (msF k).length = T.n (T.fk k)
      ∧ ∃ ptr, T.decode (T.fk k) ((T.forkChainC cd C H x k (msF k)).map (Prod.map cd.view id)) = some (ptr, none, [])
        ∧ accF k (x, T.fkHead k) ptr mf)
    ∧ msJ.length = T.n T.jn
    ∧ ∃ ptr, T.decode T.jn ((T.joinChainC cd C H x msF msJ).map (Prod.map cd.view id)) = some (ptr, none, [])
      ∧ accJ (x, T.joinHeadC cd C H x msF) ptr mf

/-- A branch's heads are encoded faithfully. -/
theorem heads_faithful {b : B} (hK : ctr (T.w b) (T.n b) ≤ K) (x : X) (j : J) (ms : List M) :
    ∀ h ∈ T.heads b x j ms, cd.view (cd.enc h) = h := by
  intro h hh
  rw [Tree.heads, tHeads, List.mem_cons] at hh
  rcases hh with rfl | hh
  · exact cd.view_stmt _
  · exact cd.faithful_heads (T.n b) (T.w b) (T.w_pos b) hK (Sum.inr j) ms h hh

/-- A branch's items are encoded faithfully. -/
theorem items_faithful {b : B} (hK : ctr (T.w b) (T.n b) ≤ K) (x : X) (j : J) (ms : List M) :
    ∀ p ∈ T.items b x j ms, cd.view (cd.enc p) = p := by
  intro p hp
  have h : T.items b x j ms = PItem.stmt (Sum.inl x)
      :: (pHeadsW (T.n b) (T.w b) (T.hasMsg b) (Sum.inr j) ms).flatMap (pSteps (T.n b) (T.w b) (T.w_pos b)).items := by
    show (tHeads (T.n b) (T.w b) (T.hasMsg b) x j ms).flatMap (pSteps (T.n b) (T.w b) (T.w_pos b)).items = _
    rw [tHeads, List.flatMap_cons, pSteps_items_stmt, List.singleton_append]
  rw [h, List.mem_cons] at hp
  rcases hp with rfl | hp
  · exact cd.view_stmt _
  · exact cd.faithful_pHeadsW (T.n b) (T.w b) (T.w_pos b) hK (Sum.inr j) ms p hp

/-- **Read back, a branch's code chain is the free chain's.** -/
theorem chain_view_items {b : B} (hK : ctr (T.w b) (T.n b) ≤ K) (H : Q → D) (x : X) (j : J) (ms : List M) :
    (C.chainFrom H [] (T.itemsC cd b x j ms)).map (Prod.map cd.view id)
      = (freeEnc (X ⊕ J) M D).chainFrom (cd.hOf C H) [] (T.items b x j ms) :=
  cd.chain_view C H _ (T.items_faithful cd hK x j ms)

/-- **The join's head on the code chains is the free chain's.** -/
theorem joinHeadC_eq (hK : ∀ b, ctr (T.w b) (T.n b) ≤ K) (H : Q → D) (x : X) (msF : ℕ → List M) :
    T.joinHeadC cd C H x msF = T.joinHead (freeEnc (X ⊕ J) M D) (cd.hOf C H) x msF := by
  unfold Tree.joinHeadC Tree.joinHead Tree.forkChains Tree.forkItemsC Tree.forkItems
  congr 1
  simp only [List.map_map]
  exact List.map_congr_left (fun k _ => T.chain_view_items cd C (hK _) H x (T.fkHead k) (msF k))

/-- **Fiat–Shamir soundness of a tree of chains on a code chain** (`fs_tree_sound` on a chain that exists): for a codec
faithful below every branch's last squeeze counter, a `q`-query prover gets the tree verifier on `C`'s chains to accept
a false statement with probability at most `(q + ℓT)·ε + collBound (q + ℓT) D + collBound (q + ℓT + 1) D`. -/
theorem fs_tree_codec_sound [Fintype Q] [DecidableEq Q] [Fintype D] [Nonempty D] [DecidableEq D] {Mf : Type}
    (hK : ∀ b, ctr (T.w b) (T.n b) ≤ K)
    {Lg : X → Prop} (accF : ℕ → X × J → List (M × List D) → Mf → Prop)
    (accJ : X × J → List (M × List D) → Mf → Prop) (St : B → X × J → List (M × List D) → Prop) (ε : ℝ≥0∞)
    (hR : ∀ b, RbrWide (T.n b) (T.w b) (St b) ε)
    (hstart : ∀ x, ¬ Lg x → ∃ k < T.nf, ¬ St (T.fk k) (x, T.fkHead k) [])
    (hhand : ∀ x (τs : List (List (TItem X J M × D))) k τ ptr mf, k < T.nf → τs[k]? = some τ →
      T.decode (T.fk k) τ = some (ptr, none, []) → ptr.length = T.n (T.fk k) →
      ¬ St (T.fk k) (x, T.fkHead k) ptr → accF k (x, T.fkHead k) ptr mf → ¬ St T.jn (x, T.joinOf x τs) [])
    (hfinal : ∀ x j ptr mf, ptr.length = T.n T.jn → ¬ St T.jn (x, j) ptr → ¬ accJ (x, j) ptr mf)
    (q : ℕ) (A : OC Q D (X × (ℕ → List M) × List M × Mf)) (hA : A.Bounded q) :
    prH (fun H => ¬ Lg (A.run H).1
        ∧ T.AcceptsC cd C accF accJ H (A.run H).1 (A.run H).2.1 (A.run H).2.2.1 (A.run H).2.2.2)
      ≤ ((q + T.ℓT : ℕ) : ℝ≥0∞) * ε + collBound (q + T.ℓT) D + collBound (q + T.ℓT + 1) D := by
  classical
  let S' : B → Steps It := fun b => cd.steps (T.n b) (T.w b) (T.w_pos b) (hK b)
  let br' : List It → B := fun its => brT T.brOf T.jn (its.map cd.view)
  let St' : List (Q × D) → List (It × D) → Prop :=
    fun _ τ => liftT T.brOf T.n T.w T.hasMsg T.m₀ St (τ.map (Prod.map cd.view id))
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
  have hqV : ∀ H o, ∀ c ∈ chains H o, ∀ y ∈ OC.queries H (C.chainOC (c.2.flatMap (S' c.1).items)),
      y ∈ OC.queries H (T.verOCC cd C o) := by
    intro H o c hc y hy
    unfold Tree.verOCC
    rw [OC.queries_bind]
    rcases hmem H o c hc with ⟨k, hk, rfl⟩ | rfl
    · have hy' : y ∈ OC.queries H (C.chainOC (T.itemsC cd (T.fk k) o.1 (T.fkHead k) (o.2.1 k))) := by
        rw [← hitemsC]
        exact hy
      refine List.mem_append_left _ (C.chainsOC_queries H _ (T.itemsC cd (T.fk k) o.1 (T.fkHead k) (o.2.1 k)) ?_ y hy')
      exact List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩
    · have hy' : y ∈ OC.queries H (C.chainOC (T.itemsC cd T.jn o.1 (T.joinHeadC cd C H o.1 o.2.1) o.2.2.1)) := by
        rw [← hitemsC]
        exact hy
      refine List.mem_append_right _ ?_
      rw [C.chainsOC_run]
      exact hy'
  have hround : ∀ (P : List (Q × D)) (τ : List (It × D)) (it : It), 2 ≤ τ.length →
      (∃ hs : List It, τ.map Prod.fst = hs.flatMap (S' (br' (τ.map Prod.fst))).items) → ¬ St' P τ →
      (PMF.uniformOfFintype (Fin ((S' (br' (τ.map Prod.fst))).wd it) → D)).toOuterMeasure
        {b | St' P (τ ++ (S' (br' (τ.map Prod.fst))).ents it (List.ofFn b))} ≤ ε := by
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
    have key := liftT_round T.brOf T.jn T.n T.w T.w_pos T.hasMsg T.m₀ St ε hR P (τ.map (Prod.map cd.view id))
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
  have hV : ∀ o : X × (ℕ → List M) × List M × Mf, (T.verOCC cd C o).Bounded T.ℓT := by
    intro o
    have h1 : ((T.forkItemsC cd o.1 o.2.1).map (fun its => its.length + 1)).sum
        ≤ ((List.range T.nf).map (fun k => ℓW (T.n (T.fk k)) (T.w (T.fk k)) + 2)).sum := by
      rw [Tree.forkItemsC, List.map_map]
      refine sum_map_range_le _ _ (fun k => ?_) T.nf
      have := hlenC (T.fk k) o.1 (T.fkHead k) (o.2.1 k)
      simp only [Function.comp]
      omega
    have hJ : ∀ τs : List (List (It × D)), (C.chainOC (T.itemsC cd T.jn o.1
        (T.joinOf o.1 (τs.map (fun τ => τ.map (Prod.map cd.view id)))) o.2.2.1)).Bounded
        (ℓW (T.n T.jn) (T.w T.jn) + 2) := fun τs =>
      (C.chainOC_bounded _).mono (by
        have := hlenC T.jn o.1 (T.joinOf o.1 (τs.map (fun τ => τ.map (Prod.map cd.view id)))) o.2.2.1
        omega)
    exact ((C.chainsOC_bounded _).bind hJ).mono (by unfold Tree.ℓT; omega)
  have key := tree_sound_wide C S' br' T.jn St' 2 ε hround (fun _ _ _ _ _ _ _ _ _ _ _ => Iff.rfl) (T.verOCC cd C)
    T.ℓT hV chains T.ℓT hℓ hbr hqV q A hA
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

end Codec

end Tree

end ZK60.Sound
