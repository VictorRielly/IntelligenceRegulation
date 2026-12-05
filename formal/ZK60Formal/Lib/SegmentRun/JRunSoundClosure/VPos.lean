/-
D102 step 7, J7 closure, item 3, first piece: **the log algebra for `ChgJ.run_chain_sound_FR`'s premise `hpos`**, and
the replay's transcript queries as REPLAYED STEPS of a chain on J's forest (`ForestJ.forestJ`).

`hpos` asks, of every position of the verifier components' log, that its query is a non-link (`ldec = none`), or at a
counted position (`X`, charged `εmax`), or a replayed step (`ChgJ.RepAt`). Here:

* `PosOK` (`hpos` for one log segment after a log prefix), `repAt_mono`, `posOK_mono`, `posOK_nil`, `posOK_all`
  (every position counted), `posOK_ldec` (every query a non-link), `shiftX`, `card_shiftX_le`, **`posOK_append`** (two
  segments, the second's counted positions shifted by the first's length): the components compose segment by segment;
* `chainOC_queries_snoc` (generic);
* on the forest: **`posOK_keys`** (every query under a key outside `Ks`: no position counted, the decoders' Merkle
  queries under key separation), `forestJ_link_std`, **`jOpsOC_posOK`** (the replay `jOpsOC t ops` of operations whose
  items are the next items of a listed replay chain, from the transcript at that chain's position: no position
  counted, every query a replayed step; and the transcript, the chain's queries afterwards), **`jcNewOC_posOK`** (the
  fresh transcript's start query is a non-link, and it starts the chain of the root whose start it is), and
  **`posOC_posOK`** (the position tag's two squeezes: two counted positions).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): on `ForestJ.fxForest` (one root, keys `(· = none)`, `L = 64`), the
replay `jcNewOC [] none` followed by `jOpsOC t [squeeze]` meets `PosOK` with NO counted position at every oracle, the
replay chain being the root's one-item chain (`fxV_ok`). Failure fixture (`fxV_fail`): the one-entry log of that
squeeze query does NOT meet `PosOK` with no counted position and no replay chain (it is a link, `fxForest_some`), and
meets it with one counted position (`fxV_counted`): the counted positions are load-bearing, as for the position tag.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.ChgJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.ForestJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.Replay
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.PosOC

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.VPos

open ZK60 ZK60.Sound ZK60.Exec ZK60.B6b.TowerExec ZK60.J.Run
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS
open ZK60.Lib.SegmentRun.JRunSoundClosure.ChgJ (RepAt)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ
open ZK60.Lib.SegmentRun.JRunSoundClosure.Replay (jcNewOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.PosOC (posOC posOC_bounded)
open ZK60.Lib (oneSteps flatMap_oneSteps)
open Finset

/-! ## 1. The log algebra (generic) -/

section Gen

variable {ι It Q D : Type} [DecidableEq Q] [DecidableEq D]

/-- **`hpos` for one log segment** `LV` after the log prefix `P`: every entry's query is a non-link, at a counted
position of `X`, or a replayed step of a chain of `rep`. -/
def PosOK (C : ChainEncF ι It Q D) (S : Steps It) (H : Q → D) (rep : List (ι × List It)) (X : Finset ℕ)
    (P LV : List (Q × D)) : Prop :=
  ∀ t e, LV[t]? = some e → C.ldec e.1 = none ∨ t ∈ X ∨ RepAt C S H rep (P ++ LV.take t) e.1

variable (C : ChainEncF ι It Q D) (S : Steps It) (H : Q → D)

/-- A replayed step stays one under more replay chains and a longer log. -/
theorem repAt_mono {rep rep' : List (ι × List It)} {P P' : List (Q × D)} (hr : ∀ p ∈ rep, p ∈ rep')
    (hP : ∀ z ∈ P.map Prod.fst, z ∈ P'.map Prod.fst) {y : Q} (h : RepAt C S H rep P y) : RepAt C S H rep' P' y := by
  obtain ⟨j, c, hds, m, it, hj, hit, hy, hpre⟩ := h
  obtain ⟨j', hj'⟩ := List.mem_iff_getElem?.mp (hr _ (List.mem_of_getElem? hj))
  exact ⟨j', c, hds, m, it, hj', hit, hy, fun z hz => hP z (hpre z hz)⟩

theorem posOK_mono {rep rep' : List (ι × List It)} {X X' : Finset ℕ} {P P' LV : List (Q × D)}
    (hr : ∀ p ∈ rep, p ∈ rep') (hX : X ⊆ X') (hP : ∀ z ∈ P.map Prod.fst, z ∈ P'.map Prod.fst)
    (h : PosOK C S H rep X P LV) : PosOK C S H rep' X' P' LV := by
  intro t e he
  rcases h t e he with h0 | hx | hR
  · exact Or.inl h0
  · exact Or.inr (Or.inl (hX hx))
  · refine Or.inr (Or.inr (repAt_mono C S H hr ?_ hR))
    intro z hz
    rw [List.map_append] at hz ⊢
    rcases List.mem_append.mp hz with h1 | h1
    · exact List.mem_append_left _ (hP z h1)
    · exact List.mem_append_right _ h1

theorem posOK_nil (rep : List (ι × List It)) (X : Finset ℕ) (P : List (Q × D)) : PosOK C S H rep X P [] :=
  fun t e he => by simp at he

/-- **Every position counted.** -/
theorem posOK_all (rep : List (ι × List It)) (P LV : List (Q × D)) : PosOK C S H rep (range LV.length) P LV := by
  intro t e he
  refine Or.inr (Or.inl (mem_range.mpr ?_))
  by_contra h
  rw [List.getElem?_eq_none (by omega)] at he
  cases he

/-- **Every query a non-link**: no position counted. -/
theorem posOK_ldec (rep : List (ι × List It)) (P LV : List (Q × D)) (h : ∀ e ∈ LV, C.ldec e.1 = none) :
    PosOK C S H rep ∅ P LV :=
  fun _ e he => Or.inl (h e (List.mem_of_getElem? he))

/-- Counted positions shifted by `n`. -/
def shiftX (n : ℕ) (X : Finset ℕ) : Finset ℕ := X.image (n + ·)

theorem card_shiftX_le (n : ℕ) (X : Finset ℕ) : (shiftX n X).card ≤ X.card := card_image_le

theorem shiftX_empty (n : ℕ) : shiftX n ∅ = ∅ := image_empty _

/-- **Two segments**: the first's counted positions, and the second's shifted by the first's length. -/
theorem posOK_append {rep : List (ι × List It)} {X1 X2 : Finset ℕ} {P L1 L2 : List (Q × D)}
    (h1 : PosOK C S H rep X1 P L1) (h2 : PosOK C S H rep X2 (P ++ L1) L2) :
    PosOK C S H rep (X1 ∪ shiftX L1.length X2) P (L1 ++ L2) := by
  intro t e he
  by_cases ht : t < L1.length
  · rw [List.getElem?_append_left ht] at he
    rcases h1 t e he with h0 | hx | hR
    · exact Or.inl h0
    · exact Or.inr (Or.inl (mem_union_left _ hx))
    · refine Or.inr (Or.inr ?_)
      rw [List.take_append_of_le_length ht.le]
      exact hR
  · rw [List.getElem?_append_right (by omega)] at he
    rcases h2 (t - L1.length) e he with h0 | hx | hR
    · exact Or.inl h0
    · exact Or.inr (Or.inl (mem_union_right _ (mem_image.mpr ⟨t - L1.length, hx, by omega⟩)))
    · refine Or.inr (Or.inr ?_)
      rw [List.take_append, List.take_of_length_le (by omega), ← List.append_assoc]
      exact hR

/-- The recomputation's queries of a chain with one more item: one more query, the item's link. -/
theorem chainOC_queries_snoc {It' : Type} (E : ChainEnc It' Q D) (its : List It') (it : It') :
    OC.queries H (E.chainOC (its ++ [it]))
      = OC.queries H (E.chainOC its) ++ [E.link (E.lastD H (E.chainFrom H [] its)) it] := by
  rw [ChainEnc.chainOC, ChainEnc.chainOC, OC.queries_ask, OC.queries_ask, E.chainOCFrom_queries_append,
    List.cons_append]
  congr 2

end Gen

/-- **The position tag's two squeezes: two counted positions** (any chain encoding). -/
theorem posOC_posOK {ι It : Type} {L : ℕ} (C : ChainEncF ι It (QB L) Dig) (S : Steps It) (H : QB L → Dig)
    (rep : List (ι × List It)) (P : List (QB L × Dig)) (t : Tr) :
    PosOK C S H rep (range 2) P ((posOC (L := L) t).runLog H).2 :=
  posOK_mono C S H (fun _ hp => hp)
    (range_subset_range.mpr (OC.runLog_length_le H _ 2 (posOC_bounded t))) (fun _ hz => hz)
    (posOK_all C S H rep P _)

/-! ## 2. On J's forest: the decoders, the transcript replay, the start -/

section Forest

variable {R : List UInt8 → Bool} {Ks : Option Dig → Prop} [DecidablePred Ks] {L : ℕ}
  {ι : Type} {st : ι → QB L} {hinj : Function.Injective st} {hst : ∀ c, decodeLink (st c).2.1 = none}

/-- **Queries under keys outside `Ks` (the decoders' Merkle queries, under key separation): no position counted.** -/
theorem posOK_keys (S : Steps (ItF R Ks L)) (H : QB L → Dig) (rep : List (ι × List (ItF R Ks L)))
    (P LV : List (QB L × Dig)) (h : ∀ e ∈ LV, ¬ Ks e.1.1) :
    PosOK (forestJ R Ks L st hinj hst) S H rep ∅ P LV :=
  posOK_ldec _ S H rep P LV (fun e he => forestJ_ldec_none e.1 (h e he))

/-- A forest item that is the plain item `ti` under the key `k`: its link is `ti`'s hash input under `k`. -/
theorem forestJ_link_std (d : Dig) (it : ItF R Ks L) (k : Option Dig) (ti : TItem) (h : it.1.1 = NIt.std k ti)
    (hl : (ti.msg d).length ≤ L) :
    (forestJ R Ks L st hinj hst).link d it = (k, ⟨ti.msg d, hl⟩) := by
  refine Prod.ext ?_ (Subtype.ext ?_)
  · show it.1.1.nkey = k
    rw [h]
    rfl
  · show it.1.1.nbytes d = ti.msg d
    rw [h]
    rfl

/-- One replayed step: the step query at position `m` of a listed chain, its earlier queries logged; afterwards the
chain one longer, its queries logged with the step's entry. -/
theorem step_posOK (S : Steps (ItF R Ks L)) (H : QB L → Dig) (rep : List (ι × List (ItF R Ks L))) (c : ι)
    (hds : List (ItF R Ks L)) (hc : (c, hds) ∈ rep) (m : ℕ) (hm : m < (hds.flatMap S.items).length)
    (P : List (QB L × Dig)) (q : QB L)
    (hq : q = (forestJ R Ks L st hinj hst).link (((forestJ R Ks L st hinj hst).toEnc c).lastD H
      (((forestJ R Ks L st hinj hst).toEnc c).chainFrom H [] ((hds.flatMap S.items).take m)))
      (hds.flatMap S.items)[m])
    (hpre : ∀ z ∈ OC.queries H (((forestJ R Ks L st hinj hst).toEnc c).chainOC ((hds.flatMap S.items).take m)),
      z ∈ P.map Prod.fst) :
    PosOK (forestJ R Ks L st hinj hst) S H rep ∅ P [(q, H q)]
    ∧ H q = ((forestJ R Ks L st hinj hst).toEnc c).lastD H
        (((forestJ R Ks L st hinj hst).toEnc c).chainFrom H [] ((hds.flatMap S.items).take (m + 1)))
    ∧ ∀ z ∈ OC.queries H (((forestJ R Ks L st hinj hst).toEnc c).chainOC ((hds.flatMap S.items).take (m + 1))),
        z ∈ (P ++ [(q, H q)]).map Prod.fst := by
  set its := hds.flatMap S.items with hits
  set E := (forestJ R Ks L st hinj hst).toEnc c with hE
  have htk : its.take (m + 1) = its.take m ++ [its[m]] := List.take_succ_eq_append_getElem hm
  refine ⟨?_, ?_, ?_⟩
  · intro t e he
    cases t with
    | succ t => simp at he
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at he
      subst he
      refine Or.inr (Or.inr ?_)
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hc
      refine ⟨j, c, hds, m, its[m], hj, List.getElem?_eq_getElem hm, hq, ?_⟩
      intro z hz
      rw [List.take_zero, List.append_nil]
      exact hpre z hz
  · rw [htk, E.chainFrom_append]
    simp only [ChainEnc.chainFrom, ChainEnc.lastD_snoc]
    exact congrArg H hq
  · intro z hz
    rw [htk, chainOC_queries_snoc H E] at hz
    rw [List.map_append]
    rcases List.mem_append.mp hz with h1 | h1
    · exact List.mem_append_left _ (hpre z h1)
    · rw [List.mem_singleton] at h1
      refine List.mem_append_right _ ?_
      simp only [List.map_cons, List.map_nil, List.mem_singleton]
      exact h1.trans hq.symm

/-- **THE TRANSCRIPT REPLAY ON THE FOREST**: from a transcript under the key `k` at position `m` of a listed replay
chain (its state the chain's last digest, the chain's queries so far logged), replaying operations whose items are the
chain's next items asks only replayed steps (no position counted); afterwards the transcript is at position
`m + |ops|` and the chain's queries so far are logged. -/
theorem jOpsOC_posOK (S : Steps (ItF R Ks L)) (H : QB L → Dig) (rep : List (ι × List (ItF R Ks L))) (c : ι)
    (hds : List (ItF R Ks L)) (hc : (c, hds) ∈ rep) (k : Option Dig) :
    ∀ (ops : List Op) (t : Tr) (m : ℕ) (P : List (QB L × Dig)), t.key = k →
      t.state = ((forestJ R Ks L st hinj hst).toEnc c).lastD H
        (((forestJ R Ks L st hinj hst).toEnc c).chainFrom H [] ((hds.flatMap S.items).take m)) →
      (ZK60.Exec.opItems t.counter ops).map (NIt.std k) <+: ((hds.flatMap S.items).drop m).map (fun x => x.1.1) →
      (∀ z ∈ OC.queries H (((forestJ R Ks L st hinj hst).toEnc c).chainOC ((hds.flatMap S.items).take m)),
        z ∈ P.map Prod.fst) →
      PosOK (forestJ R Ks L st hinj hst) S H rep ∅ P ((jOpsOC t ops).runLog H).2
      ∧ ((jOpsOC t ops).run H).key = k
      ∧ ((jOpsOC t ops).run H).state = ((forestJ R Ks L st hinj hst).toEnc c).lastD H
          (((forestJ R Ks L st hinj hst).toEnc c).chainFrom H [] ((hds.flatMap S.items).take (m + ops.length)))
      ∧ ∀ z ∈ OC.queries H (((forestJ R Ks L st hinj hst).toEnc c).chainOC
          ((hds.flatMap S.items).take (m + ops.length))), z ∈ (P ++ ((jOpsOC t ops).runLog H).2).map Prod.fst
  | [], t, m, P, hk, hs, _, hpre => by
    refine ⟨posOK_nil _ S H rep ∅ P, hk, hs, fun z hz => ?_⟩
    have h := hpre z hz
    simpa [jOpsOC, OC.runLog] using h
  | op :: ops, t, m, P, hk, hs, hpfx, hpre => by
    set its := hds.flatMap S.items with hits
    have hm : m < its.length := by
      by_contra hcon
      rw [List.drop_eq_nil_of_le (by omega), List.map_nil] at hpfx
      cases op <;> simp [ZK60.Exec.opItems] at hpfx
    rw [List.drop_eq_getElem_cons hm, List.map_cons] at hpfx
    -- the step's item, the query, the next transcript
    obtain ⟨t1, hpfx1, hrun, hlog, hk1, hs1⟩ : ∃ t1 : Tr,
        (ZK60.Exec.opItems t1.counter ops).map (NIt.std k) <+: (its.drop (m + 1)).map (fun x => x.1.1)
        ∧ (jOpsOC t (op :: ops)).run H = (jOpsOC t1 ops).run H
        ∧ ((jOpsOC t (op :: ops)).runLog H).2
            = ((forestJ R Ks L st hinj hst).link t.state its[m], H ((forestJ R Ks L st hinj hst).link t.state its[m]))
              :: ((jOpsOC t1 ops).runLog H).2
        ∧ t1.key = k ∧ t1.state = H ((forestJ R Ks L st hinj hst).link t.state its[m]) := by
      cases op with
      | absorb l x =>
        simp only [ZK60.Exec.opItems, List.map_cons] at hpfx
        obtain ⟨hit, hpfx'⟩ := List.cons_prefix_cons.mp hpfx
        have hfit : (TItem.absorb l x).len ≤ L := by
          have h := its[m].1.2
          rw [← hit] at h
          exact h.2.1
        have hL' : (absorbMsg t.state l x).length ≤ L := by
          have := TItem.msg_length t.state (.absorb l x)
          simp only [TItem.msg] at this
          omega
        have hlk : (forestJ R Ks L st hinj hst).link t.state its[m] = (t.key, ⟨absorbMsg t.state l x, hL'⟩) := by
          rw [forestJ_link_std t.state its[m] k (.absorb l x) hit.symm hL', hk]
          rfl
        refine ⟨{ t with state := H (t.key, ⟨absorbMsg t.state l x, hL'⟩) }, hpfx', ?_, ?_, hk, ?_⟩
        · simp only [jOpsOC, hL', ↓reduceDIte]
          rfl
        · rw [hlk]
          simp only [jOpsOC, hL', ↓reduceDIte]
          rfl
        · rw [hlk]
      | squeeze =>
        simp only [ZK60.Exec.opItems, List.map_cons] at hpfx
        obtain ⟨hit, hpfx'⟩ := List.cons_prefix_cons.mp hpfx
        have hfit : (TItem.squeeze t.counter).len ≤ L := by
          have h := its[m].1.2
          rw [← hit] at h
          exact h.2.1
        have hL' : (squeezeMsg t.state t.counter).length ≤ L := by
          have := TItem.msg_length t.state (.squeeze t.counter)
          simp only [TItem.msg] at this
          omega
        have hlk : (forestJ R Ks L st hinj hst).link t.state its[m]
            = (t.key, ⟨squeezeMsg t.state t.counter, hL'⟩) := by
          rw [forestJ_link_std t.state its[m] k (.squeeze t.counter) hit.symm hL', hk]
          rfl
        refine ⟨{ t with state := H (t.key, ⟨squeezeMsg t.state t.counter, hL'⟩), counter := t.counter + 1 },
          hpfx', ?_, ?_, hk, ?_⟩
        · simp only [jOpsOC, hL', ↓reduceDIte]
          rfl
        · rw [hlk]
          simp only [jOpsOC, hL', ↓reduceDIte]
          rfl
        · rw [hlk]
    have hq' : (forestJ R Ks L st hinj hst).link t.state its[m]
        = (forestJ R Ks L st hinj hst).link (((forestJ R Ks L st hinj hst).toEnc c).lastD H
          (((forestJ R Ks L st hinj hst).toEnc c).chainFrom H [] (its.take m))) its[m] := by
      rw [← hs]
    obtain ⟨hp0, hs0, hpre0⟩ := step_posOK S H rep c hds hc m hm P _ hq' hpre
    obtain ⟨ih1, ih2, ih3, ih4⟩ := jOpsOC_posOK S H rep c hds hc k ops t1 (m + 1)
      (P ++ [((forestJ R Ks L st hinj hst).link t.state its[m], H ((forestJ R Ks L st hinj hst).link t.state its[m]))])
      hk1 (hs1.trans hs0) hpfx1 hpre0
    have hlen : m + (op :: ops).length = m + 1 + ops.length := by
      rw [List.length_cons]
      omega
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hlog, ← List.singleton_append]
      have h := posOK_append _ S H hp0 ih1
      rwa [shiftX_empty, union_empty] at h
    · rw [hrun]
      exact ih2
    · rw [hrun, hlen]
      exact ih3
    · intro z hz
      rw [hlen] at hz
      rw [hlog, ← List.singleton_append, ← List.append_assoc]
      exact ih4 z hz

/-- **The fresh transcript**: its start query is a non-link (no position counted); it is the start of the root `c`
whose start query it is, at position `0` of that root's chain, the chain's (start) query logged. -/
theorem jcNewOC_posOK (S : Steps (ItF R Ks L)) (H : QB L → Dig) (rep : List (ι × List (ItF R Ks L))) (c : ι)
    (hds : List (ItF R Ks L)) (domain : List UInt8) (key : Option Dig) (hL : (startMsg domain).length ≤ L)
    (hcst : st c = (key, ⟨startMsg domain, hL⟩)) (P : List (QB L × Dig)) :
    PosOK (forestJ R Ks L st hinj hst) S H rep ∅ P ((jcNewOC (L := L) domain key).runLog H).2
    ∧ ((jcNewOC (L := L) domain key).run H).key = key
    ∧ ((jcNewOC (L := L) domain key).run H).counter = 0
    ∧ ((jcNewOC (L := L) domain key).run H).state = ((forestJ R Ks L st hinj hst).toEnc c).lastD H
        (((forestJ R Ks L st hinj hst).toEnc c).chainFrom H [] ((hds.flatMap S.items).take 0))
    ∧ ∀ z ∈ OC.queries H (((forestJ R Ks L st hinj hst).toEnc c).chainOC ((hds.flatMap S.items).take 0)),
        z ∈ (P ++ ((jcNewOC (L := L) domain key).runLog H).2).map Prod.fst := by
  have hlog : ((jcNewOC (L := L) domain key).runLog H).2 = [(st c, H (st c))] := by
    rw [hcst]
    unfold jcNewOC
    simp only [hL, ↓reduceDIte]
    rfl
  have hrun : (jcNewOC (L := L) domain key).run H = ⟨H (st c), 0, key⟩ := by
    rw [hcst]
    unfold jcNewOC
    simp only [hL, ↓reduceDIte]
    rfl
  refine ⟨?_, by rw [hrun], by rw [hrun], ?_, ?_⟩
  · rw [hlog]
    exact posOK_ldec _ S H rep P _ (fun e he => by
      rw [List.mem_singleton] at he
      rw [he]
      exact (forestJ R Ks L st hinj hst).ldec_start c)
  · rw [hrun, List.take_zero]
    rfl
  · intro z hz
    rw [List.take_zero] at hz
    simp only [ChainEnc.chainOC, ChainEnc.chainOCFrom, OC.queries, OC.runLog, List.map_cons, List.map_nil,
      List.mem_singleton] at hz
    rw [hlog, List.map_append, hz]
    exact List.mem_append_right _ (List.mem_singleton_self _)

end Forest

/-! ## Non-vacuity -/

section NonVac

/-- The fixture's forest item: `squeeze 0` under the key `none`. -/
def fxItV : ItF (fun _ => false) (· = none) 64 := ⟨fxIt none, rfl⟩

/-- The fixture's replay: the fresh transcript of the empty domain (key `none`), then one squeeze. -/
def fxRepV : OC (QB 64) Dig Tr := (jcNewOC (L := 64) [] none).bind fun t => jOpsOC t [.squeeze]

/-- **The fixture's replay meets `PosOK` with no counted position at every oracle**, the replay chain being the
root's one-item chain. -/
theorem fxV_ok (H : QB 64 → Dig) :
    PosOK fxForest (oneSteps _) H [((), [fxItV])] ∅ [] (fxRepV.runLog H).2 := by
  obtain ⟨n1, n2, n3, n4, n5⟩ := jcNewOC_posOK (R := fun _ => false) (Ks := (· = none)) (L := 64)
    (st := fun _ : Unit => (none, ⟨startMsg [], by decide⟩)) (hinj := fun _ _ _ => rfl) (hst := fun _ => rfl)
    (oneSteps _) H [((), [fxItV])] () [fxItV] [] none (by decide) rfl []
  have hpfx : (ZK60.Exec.opItems ((jcNewOC (L := 64) [] none).run H).counter [Op.squeeze]).map (NIt.std none)
      <+: (([fxItV].flatMap (oneSteps _).items).drop 0).map (fun x => x.1.1) := by
    rw [n3, flatMap_oneSteps]
    exact List.prefix_refl _
  obtain ⟨o1, -, -, -⟩ := jOpsOC_posOK (R := fun _ => false) (Ks := (· = none)) (L := 64)
    (st := fun _ : Unit => (none, ⟨startMsg [], by decide⟩)) (hinj := fun _ _ _ => rfl) (hst := fun _ => rfl)
    (oneSteps _) H [((), [fxItV])] () [fxItV] List.mem_cons_self none [Op.squeeze] _ 0
    ([] ++ ((jcNewOC (L := 64) [] none).runLog H).2) n2 n4 hpfx n5
  have h := posOK_append fxForest (oneSteps _) H n1 o1
  rw [shiftX_empty, union_empty] at h
  unfold fxRepV
  rw [OC.runLog_bind]
  exact h

/-- **Failure fixture**: the one-entry log of the squeeze query does NOT meet `PosOK` with no counted position and no
replay chain: it is a link of the forest. -/
theorem fxV_fail (H : QB 64 → Dig) :
    ¬ PosOK fxForest (oneSteps _) H [] ∅ [] [(fxQ none, H (fxQ none))] := by
  intro h
  rcases h 0 _ rfl with h0 | hx | hR
  · rw [fxForest_some] at h0
    cases h0
  · simp at hx
  · obtain ⟨_, _, _, _, _, hj, _⟩ := hR
    simp at hj

/-- **With one counted position it does.** -/
theorem fxV_counted (H : QB 64 → Dig) :
    PosOK fxForest (oneSteps _) H [] (range 1) [] [(fxQ none, H (fxQ none))] :=
  posOK_all fxForest (oneSteps _) H [] [] _

/-- The component's non-vacuity (gate convention): at every oracle the fixture's replay meets `PosOK` with no counted
position, and the bare squeeze query's log needs a counted position. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := QB 64 → Dig
  premises _ := True
  honestAccepts H := PosOK fxForest (oneSteps _) H [((), [fxItV])] ∅ [] (fxRepV.runLog H).2
    ∧ ¬ PosOK fxForest (oneSteps _) H [] ∅ [] [(fxQ none, H (fxQ none))]
    ∧ PosOK fxForest (oneSteps _) H [] (range 1) [] [(fxQ none, H (fxQ none))]

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨fun _ => zeroDig, trivial, fxV_ok _, fxV_fail _, fxV_counted _⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.VPos
