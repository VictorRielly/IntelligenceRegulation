/-
D102 step 7, lane J7 tower soundness, the first rung's split (option (a)), part (3), first piece: **the guess event
and the ordering lemma** for the first-rung window on `c_T`.

The end of the `c_T` window reads the child's statement (`FirstCtSub.stM`) on the log CUT at the parent digest's first
absorption. It is the true statement (`FirstCtRun.stM_some`) when the plan, anchor and run chains behind the parent
lie in that cut. That fails only if some query names a digest (links from it, or absorbs it) before the query that
answers it was first asked: a GUESS. This file names that event, bounds it, and proves the ordering it buys.

* `tgtLA ld ab P y` (the digests the log `P` and the query `y` name: the digest each links from, `ld`, and the digest
  each absorbs, `ab`), `tgtLA_card` (at most `2 (|P| + 1)`), `freshHitQ_mono`;
* **`guess_prob_le`**: for a computation with at most `T` queries on every path, the probability of a fresh hit on
  `tgtLA ld ab` is at most `T (T + 1) / |D|` (`FSChain.freshHitQ_prob_le_gen` at `m t = 2 (t + 1)`, `sum_two_succ`);
* **`inorder_abs`**: no guess, so a logged query is asked before any position whose query ABSORBS its answer (the
  absorbed-digest twin of `FSChain.ChainEnc.inorder_step`);
* forest form (`ldF C`, the digest a forest query links from): `tgtF_sub` (the forest's link targets are among
  `tgtLA`), `noGuess_enc`, **`chain_before_abs`**: no guess, so every query of a logged chain is asked before any
  position whose query absorbs the chain's last digest;
* at J (`guessTgtJ`: `ldF` of J's forest and `LaterFamJ.absAny`): `absAtR_logged` (a digest a chain absorbs is the absorb of
  one of its queries), **`chains_in_cut`**: no guess, so the plan, anchor and run chains' queries lie in the cut at the
  plan's last digest; `guessJ_prob_le` (the bound at J); **`stM_run`**: on the whole run's log (`A` = the prover
  followed by the verifier, whose replay logs the three chains), no guess and no collision there, the statement on
  `c_T` IS `JFirst.childX` of the run chain's reading.

Named premises (none carrying a conclusion): the answers are the oracle's (`hL`), no guess (`hng`), the chains with
their queries logged, the absorbed digests (`hiP`, `hiA`), no collision (`hnc`), the parent message (`hm`), the fuel
bounds. The guess event is the bad event of `guess_prob_le`, a side event of the cover at `.first`.

Witness (`nonVacuity`): at `Q = Fin 2`, `D = Fin 4`, query `1` absorbing digest `0`: on the log `[(0, 0), (1, 1)]`
there is no guess (`ord_noGuess`) and `inorder_abs` places query `0` before position `1` (`ord_ok`); the one-query
computation asking `1` has a guess exactly when `H 1 = 0`: the event has strictly positive probability, and the
evaluated bound `guess_prob_le` gives is `2/4 < 1` (`gs_pos`, `gs_lt`, `gsFixture`). Failure fixture: on the log
`[(1, 0), (0, 0)]` query `1` absorbs `H 0 = 0` before `0` is asked: query `0` is NOT before position `1`
(`ord_fail`), and this log has a guess (`ord_guess`): the no-guess premise is load-bearing.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JTowerSound.FirstCtRun
import ZK60Formal.Lib.SegmentRun.JTowerSound.LaterFamJ

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JTowerSound.FirstCtOrd

open ZK60 ZK60.Sound ZK60.Exec
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (ChainEncF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SharpFS (NoCollL)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF forestJ)
open ZK60.Lib.SegmentRun.JTower (JFirst)
open ZK60.Lib.SegmentRun.JTowerSound.LaterKWin (toTFK)
open ZK60.Lib.SegmentRun.JTowerSound.LaterCut (absK lc_absorb_logged cutRd)
open ZK60.Lib.SegmentRun.JTowerSound.LaterFamJ (absAny absAny_of_absK)
open ZK60.Lib.SegmentRun.JTowerSound.FirstCtRd (absAtR)
open ZK60.Lib.SegmentRun.JTowerSound.FirstCtSub (stM cutL)
open ZK60.Lib.SegmentRun.JTowerSound.FirstCtRun (stM_some cutL_sub)
open scoped ENNReal
open Finset

/-! ## 1. The guess targets and their bound -/

section Gen

variable {Q D : Type} [DecidableEq Q] [DecidableEq D]

/-- **The guess targets**: for each query of the log `P` and for the query `y` itself, the digest it links from
(`ld`) and the digest it absorbs (`ab`). A first-time answer in this set is a guess. -/
def tgtLA (ld ab : Q → Option D) (P : List (Q × D)) (y : Q) : Finset D :=
  (P.map Prod.fst).toFinset.biUnion (fun y' => (ld y').toFinset ∪ (ab y').toFinset)
    ∪ ((ld y).toFinset ∪ (ab y).toFinset)

theorem opt2_card (a b : Option D) : (a.toFinset ∪ b.toFinset).card ≤ 2 :=
  (card_union_le _ _).trans
    (Nat.add_le_add (ChainEnc.option_card_toFinset_le a) (ChainEnc.option_card_toFinset_le b))

/-- At most two targets per logged query and two for the query itself. -/
theorem tgtLA_card (ld ab : Q → Option D) (P : List (Q × D)) (y : Q) :
    (tgtLA ld ab P y).card ≤ 2 * (P.length + 1) := by
  unfold tgtLA
  refine (card_union_le _ _).trans ?_
  have h1 : ((P.map Prod.fst).toFinset.biUnion (fun y' => (ld y').toFinset ∪ (ab y').toFinset)).card
      ≤ 2 * P.length := by
    refine card_biUnion_le.trans ?_
    calc ∑ y' ∈ (P.map Prod.fst).toFinset, ((ld y').toFinset ∪ (ab y').toFinset).card
        ≤ ∑ _y' ∈ (P.map Prod.fst).toFinset, 2 := sum_le_sum (fun y' _ => opt2_card _ _)
      _ = 2 * (P.map Prod.fst).toFinset.card := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ 2 * P.length := Nat.mul_le_mul_left _ ((List.toFinset_card_le _).trans (by simp))
  have h2 := opt2_card (ld y) (ab y)
  omega

/-- A fresh hit on smaller sets is a fresh hit on larger ones. -/
theorem freshHitQ_mono {F F' : List (Q × D) → Q → Finset D} (h : ∀ P y, F P y ⊆ F' P y) {L : List (Q × D)}
    (hF : FreshHitQ F L) : FreshHitQ F' L := by
  obtain ⟨t, e, h1, h2, h3⟩ := hF
  exact ⟨t, e, h1, h2, h _ _ h3⟩

/-- `∑_{t < T} 2 (t + 1) = T (T + 1)`. -/
theorem sum_two_succ : ∀ T : ℕ, ∑ t ∈ range T, 2 * (t + 1) = T * (T + 1)
  | 0 => rfl
  | T + 1 => by
    rw [sum_range_succ, sum_two_succ T]
    ring

/-- **One step in order, for absorbed digests.** Unless a guess occurs, a logged query `y` is asked before any
position `t` whose query absorbs `H y`. -/
theorem inorder_abs (ld ab : Q → Option D) (H : Q → D) {L : List (Q × D)} (hL : ∀ e ∈ L, e.2 = H e.1)
    (hng : ¬ FreshHitQ (tgtLA ld ab) L) {y : Q} (hy : y ∈ L.map Prod.fst) {t : ℕ} {e : Q × D}
    (ht : L[t]? = some e) (hname : ab e.1 = some (H y)) : y ∈ (L.take t).map Prod.fst := by
  by_contra hny
  obtain ⟨ty, ey, h1, h2, h3⟩ := exists_first hy
  have hle : t ≤ ty := le_of_not_mem_take hny h1 h2
  apply hng
  refine ⟨ty, ey, h1, by rw [h2]; exact h3, ?_⟩
  rw [hL ey (List.mem_of_getElem? h1), h2]
  rcases Nat.lt_or_ge t ty with hlt | hge
  · have hmem : e.1 ∈ (L.take ty).map Prod.fst := mem_take_of_getElem? ht hlt
    refine mem_union_left _ (mem_biUnion.mpr ⟨e.1, List.mem_toFinset.mpr hmem, ?_⟩)
    rw [hname]
    simp
  · have hteq : t = ty := le_antisymm hle hge
    subst hteq
    have hee : e = ey := by
      rw [h1] at ht
      exact (Option.some.inj ht).symm
    rw [hee, h2] at hname
    refine mem_union_right _ ?_
    rw [hname]
    simp

/-- A question among the first `t` entries sits at a position below `t`. -/
theorem pos_of_mem_take {L : List (Q × D)} {t : ℕ} {v : Q} (h : v ∈ (L.take t).map Prod.fst) :
    ∃ s e, s < t ∧ L[s]? = some e ∧ e.1 = v := by
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
  obtain ⟨s, hs⟩ := List.mem_iff_getElem?.mp he
  rw [List.getElem?_take] at hs
  split_ifs at hs with hlt
  exact ⟨s, e, hlt, hs, rfl⟩

variable [Fintype Q] [Fintype D] [Nonempty D]

/-- **The guess bound**: for a computation with at most `T` queries on every path, the probability that some query,
the first time it is asked, gets a digest the log or the query names (links from or absorbs) is at most
`T (T + 1) / |D|`. -/
theorem guess_prob_le (ld ab : Q → Option D) {α : Type} (A : OC Q D α) (T : ℕ) (hA : A.Bounded T) :
    prH (fun H => FreshHitQ (tgtLA ld ab) (A.runLog H).2) ≤ ((T * (T + 1) : ℕ) : ℝ≥0∞) / Fintype.card D := by
  have h := freshHitQ_prob_le_gen A T hA (tgtLA ld ab) (fun t => 2 * (t + 1)) (fun P y => tgtLA_card ld ab P y)
  rwa [sum_two_succ] at h

end Gen

/-! ## 2. The forest form -/

section Forest

variable {ι It Q D : Type} [DecidableEq Q] [DecidableEq D] (C : ChainEncF ι It Q D) (ab : Q → Option D)

/-- The digest a forest query links from. -/
def ldF (y : Q) : Option D := (C.ldec y).map Prod.fst

/-- The forest's link targets are guess targets. -/
theorem tgtF_sub (P : List (Q × D)) (y : Q) : C.tgtF P y ⊆ tgtLA (ldF C) ab P y := by
  intro d hd
  unfold ChainEncF.tgtF at hd
  unfold tgtLA ldF
  rcases mem_union.mp hd with hd | hd
  · obtain ⟨y', hy', hd'⟩ := mem_biUnion.mp hd
    exact mem_union_left _ (mem_biUnion.mpr ⟨y', hy', mem_union_left _ hd'⟩)
  · exact mem_union_right _ (mem_union_left _ hd)

/-- No guess on `tgtLA`: no guess on any root's chain targets. -/
theorem noGuess_enc (c : ι) {L : List (Q × D)} (hng : ¬ FreshHitQ (tgtLA (ldF C) ab) L) :
    ¬ FreshHitQ (C.toEnc c).chainTargets L := fun h =>
  hng (freshHitQ_mono (fun P y => by rw [C.tgtF_eq c]; exact tgtF_sub C ab P y) h)

/-- **A logged chain lies before any absorption of its last digest**: unless a guess occurs, every query of a chain
(all logged) is asked before any position whose query absorbs the chain's last digest. -/
theorem chain_before_abs (H : Q → D) {L : List (Q × D)} (hL : ∀ e ∈ L, e.2 = H e.1)
    (hng : ¬ FreshHitQ (tgtLA (ldF C) ab) L) (c : ι) {τ : List (It × D)} {qs : List Q}
    (hc : (C.toEnc c).Chain H τ qs) (hq : ∀ y ∈ qs, y ∈ L.map Prod.fst) {t : ℕ} {e : Q × D}
    (ht : L[t]? = some e) (hab : ab e.1 = some ((C.toEnc c).lastD H τ)) :
    ∀ y ∈ qs, y ∈ (L.take t).map Prod.fst := by
  cases hc with
  | nil =>
    intro y hy
    rw [List.mem_singleton] at hy
    subst hy
    exact inorder_abs (ldF C) ab H hL hng (hq _ List.mem_cons_self) ht (by rw [hab, ChainEnc.lastD_nil])
  | @snoc τ' qs' it hc' =>
    have hyl : (C.toEnc c).link ((C.toEnc c).lastD H τ') it ∈ L.map Prod.fst :=
      hq _ (List.mem_append_right _ List.mem_cons_self)
    have hlast : (C.toEnc c).link ((C.toEnc c).lastD H τ') it ∈ (L.take t).map Prod.fst :=
      inorder_abs (ldF C) ab H hL hng hyl ht (by rw [hab, ChainEnc.lastD_snoc])
    intro y hy
    rcases List.mem_append.mp hy with hy | hy
    · obtain ⟨tp, ep, hp1, hp2, hp3⟩ := exists_first hyl
      have htp : tp < t := first_lt_of_mem_take hlast hp3
      exact mem_take_mono ((C.toEnc c).chain_ordered H hL (noGuess_enc C ab c hng) hc'
        (fun z hz => hq z (List.mem_append_left _ hz)) it hp1 hp2 y hy) htp.le
    · rw [List.mem_singleton] at hy
      rw [hy]
      exact hlast

end Forest

/-! ## 3. At J: the three chains lie in the cut -/

section J

variable (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] {L : ℕ} (off : Option Dig → UInt64)
  {ι : Type} (st : ι → QB L) (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none)

/-- **The guess targets at J**: the digest a query links from in J's forest, and the digest it absorbs (any label). -/
noncomputable def guessTgtJ : List (QB L × Dig) → QB L → Finset Dig :=
  tgtLA (ldF (forestJ R Ks L st hinj hst)) absAny

/-- **A digest a forest chain absorbs is absorbed by one of its queries** (any label). -/
theorem absAtR_logged (G : QB L → Dig) (c : ι) {τ : List (ItF R Ks L × Dig)} {qs : List (QB L)}
    (hc : ((forestJ R Ks L st hinj hst).toEnc c).Chain G τ qs) (i : ℕ) (a : Dig)
    (h : absAtR (τ.map (toTE (toTFK R Ks L off))) i = some a) : ∃ y ∈ qs, absAny y = some a := by
  unfold absAtR at h
  rcases hi : (τ.map (toTE (toTFK R Ks L off)))[i]? with _ | ⟨t, d⟩
  · rw [hi] at h
    cases h
  · rw [hi] at h
    cases t with
    | absorb l x =>
      obtain ⟨y, hy, hy'⟩ := lc_absorb_logged R Ks L off st hinj hst G c l x a h hc d (List.mem_of_getElem? hi)
      exact ⟨y, hy, absAny_of_absK l y a hy'⟩
    | squeeze _ => cases h

/-- The cut, when nothing absorbs the digest, is the whole log. -/
theorem cutAt_none {Q D β : Type} [DecidableEq β] (absOf : Q → Option β) (r : β) (P : List (Q × D))
    (h : ¬ ∃ e ∈ P, absOf e.1 = some r) : cutAt absOf r P = P := by
  unfold cutAt
  rw [List.findIdx_eq_length.mpr (fun e he => by simpa [isAbsAt] using fun h' => h ⟨e, he, h'⟩), List.take_length]

/-- The cut, when something absorbs the digest, ends just before an entry that absorbs it. -/
theorem cutAt_some {Q D β : Type} [DecidableEq β] (absOf : Q → Option β) (r : β) (P : List (Q × D))
    (h : ∃ e ∈ P, absOf e.1 = some r) :
    ∃ t e, P[t]? = some e ∧ absOf e.1 = some r ∧ cutAt absOf r P = P.take t := by
  have hlt : P.findIdx (isAbsAt absOf r) < P.length := by
    obtain ⟨e, he, h⟩ := h
    exact List.findIdx_lt_length_of_exists ⟨e, he, by simp [isAbsAt, h]⟩
  refine ⟨P.findIdx (isAbsAt absOf r), P[P.findIdx (isAbsAt absOf r)], List.getElem?_eq_getElem hlt, ?_, rfl⟩
  have := List.findIdx_getElem (w := hlt)
  simpa [isAbsAt] using this

/-- **The plan, anchor and run chains lie in the cut at the plan's last digest**, unless a guess occurs: the plan's
queries come before the parent's first absorption (`chain_before_abs`), the anchor's before the plan query absorbing
the anchor's last digest, the run chain's before the anchor query absorbing its last digest. -/
theorem chains_in_cut (H : QB L → Dig) {Lg : List (QB L × Dig)} (hLg : ∀ e ∈ Lg, e.2 = H e.1)
    (hng : ¬ FreshHitQ (guessTgtJ R Ks st hinj hst) Lg) (lbl : List UInt8) (iP iA : ℕ) (cp ca cr : ι)
    {τp τa τr : List (ItF R Ks L × Dig)} {qsp qsa qsr : List (QB L)}
    (hp : ((forestJ R Ks L st hinj hst).toEnc cp).Chain H τp qsp)
    (ha : ((forestJ R Ks L st hinj hst).toEnc ca).Chain H τa qsa)
    (hr : ((forestJ R Ks L st hinj hst).toEnc cr).Chain H τr qsr) (hqp : ∀ y ∈ qsp, y ∈ Lg.map Prod.fst)
    (hqa : ∀ y ∈ qsa, y ∈ Lg.map Prod.fst) (hqr : ∀ y ∈ qsr, y ∈ Lg.map Prod.fst)
    (hiP : absAtR (τp.map (toTE (toTFK R Ks L off))) iP
      = some (((forestJ R Ks L st hinj hst).toEnc ca).lastD H τa))
    (hiA : absAtR (τa.map (toTE (toTFK R Ks L off))) iA
      = some (((forestJ R Ks L st hinj hst).toEnc cr).lastD H τr)) :
    (∀ y ∈ qsp, y ∈ (cutAt (absK lbl) (((forestJ R Ks L st hinj hst).toEnc cp).lastD H τp) Lg).map Prod.fst)
      ∧ (∀ y ∈ qsa, y ∈ (cutAt (absK lbl) (((forestJ R Ks L st hinj hst).toEnc cp).lastD H τp) Lg).map Prod.fst)
      ∧ (∀ y ∈ qsr, y ∈ (cutAt (absK lbl) (((forestJ R Ks L st hinj hst).toEnc cp).lastD H τp) Lg).map Prod.fst) := by
  by_cases hex : ∃ e ∈ Lg, absK lbl e.1 = some (((forestJ R Ks L st hinj hst).toEnc cp).lastD H τp)
  · obtain ⟨t, e, ht, he, hcut⟩ := cutAt_some (absK lbl) _ Lg hex
    rw [hcut]
    have hP := chain_before_abs (forestJ R Ks L st hinj hst) absAny H hLg hng cp hp hqp ht
      (absAny_of_absK lbl e.1 _ he)
    obtain ⟨yP, hyP, hyP'⟩ := absAtR_logged R Ks off st hinj hst H cp hp iP _ hiP
    obtain ⟨s, es, hs, hes, hes1⟩ := pos_of_mem_take (hP yP hyP)
    have hA : ∀ y ∈ qsa, y ∈ (Lg.take t).map Prod.fst := fun y hy =>
      mem_take_mono (chain_before_abs (forestJ R Ks L st hinj hst) absAny H hLg hng ca ha hqa hes
        (by rw [hes1]; exact hyP') y hy) hs.le
    obtain ⟨yA, hyA, hyA'⟩ := absAtR_logged R Ks off st hinj hst H ca ha iA _ hiA
    obtain ⟨s', es', hs', hes', hes1'⟩ := pos_of_mem_take (hA yA hyA)
    refine ⟨hP, hA, fun y hy => ?_⟩
    exact mem_take_mono (chain_before_abs (forestJ R Ks L st hinj hst) absAny H hLg hng cr hr hqr hes'
      (by rw [hes1']; exact hyA') y hy) hs'.le
  · rw [cutAt_none (absK lbl) _ Lg hex]
    exact ⟨hqp, hqa, hqr⟩

/-- **The guess bound at J** (`guess_prob_le` at `guessTgtJ`): for a run of at most `T` queries, at most
`T (T + 1) / |Dig|`. -/
theorem guessJ_prob_le {α : Type} (A : OC (QB L) Dig α) (T : ℕ) (hA : A.Bounded T) :
    prH (fun H => FreshHitQ (guessTgtJ R Ks st hinj hst) (A.runLog H).2)
      ≤ ((T * (T + 1) : ℕ) : ℝ≥0∞) / Fintype.card Dig :=
  guess_prob_le _ _ A T hA

/-- On the whole run's log, the prover-log recovery is the log itself. -/
theorem proverLog_self {γ : Type} (A : OC (QB L) Dig γ) (H : QB L → Dig) :
    proverLog A (A.runLog H).2 = (A.runLog H).2 := by
  simpa using proverLog_runLog A H []

/-- No collision in a log: none in a sub-log. -/
theorem noColl_sub {Q D : Type} {P P' : List (Q × D)} (h : ∀ e ∈ P, e ∈ P') (hnc : NoCollL P') : NoCollL P :=
  fun a ha b hb hab => hnc a (h a ha) b (h b hb) hab

variable {F μ ν Qc M₁ M₂ Sx : Type} [Field F] [Fintype F] [DecidableEq F] [Fintype μ] [Fintype Qc]
variable (J : JFirst F μ ν Qc M₁ M₂ Sx (QB L))

/-- **The statement on `c_T` IS the run chain's on the whole run** (`A` = the prover followed by the verifier, whose
replay logs the plan, anchor and run chains): no guess and no collision in the run's log, the three chains logged,
the parent message naming the plan's last digest, enough fuel. -/
theorem stM_run {γ : Type} (A : OC (QB L) Dig γ) (iP iA f : ℕ) (lbl : List UInt8) (H : QB L → Dig)
    (hng : ¬ FreshHitQ (guessTgtJ R Ks st hinj hst) (A.runLog H).2) (hnc : NoCollL (A.runLog H).2) (m : List UInt8)
    (cp ca cr : ι) {τp τa τr : List (ItF R Ks L × Dig)} {qsp qsa qsr : List (QB L)}
    (hp : ((forestJ R Ks L st hinj hst).toEnc cp).Chain H τp qsp)
    (ha : ((forestJ R Ks L st hinj hst).toEnc ca).Chain H τa qsa)
    (hr : ((forestJ R Ks L st hinj hst).toEnc cr).Chain H τr qsr)
    (hqp : ∀ y ∈ qsp, y ∈ (A.runLog H).2.map Prod.fst) (hqa : ∀ y ∈ qsa, y ∈ (A.runLog H).2.map Prod.fst)
    (hqr : ∀ y ∈ qsr, y ∈ (A.runLog H).2.map Prod.fst)
    (hiP : absAtR (τp.map (toTE (toTFK R Ks L off))) iP
      = some (((forestJ R Ks L st hinj hst).toEnc ca).lastD H τa))
    (hiA : absAtR (τa.map (toTE (toTFK R Ks L off))) iA
      = some (((forestJ R Ks L st hinj hst).toEnc cr).lastD H τr))
    (hm : digOf? m = some (((forestJ R Ks L st hinj hst).toEnc cp).lastD H τp))
    (hfp : τp.length + 1 ≤ f) (hfa : τa.length + 1 ≤ f) (hfr : τr.length + 1 ≤ f) :
    stM J R Ks off st hinj hst A iP iA f lbl (A.runLog H).2 m = J.childX (τr.map (toTE (toTFK R Ks L off))) := by
  have hL := OC.runLog_answer H A
  have hcut : cutL A lbl (A.runLog H).2 m
      = cutAt (absK lbl) (((forestJ R Ks L st hinj hst).toEnc cp).lastD H τp) (A.runLog H).2 := by
    unfold cutL cutRd
    rw [hm]
    dsimp only
    rw [proverLog_self]
  obtain ⟨h1, h2, h3⟩ := chains_in_cut R Ks off st hinj hst H hL hng lbl iP iA cp ca cr hp ha hr hqp hqa hqr hiP hiA
  rw [← hcut] at h1 h2 h3
  have hsub := cutL_sub A lbl (A.runLog H).2 m
  exact stM_some J R Ks off st hinj hst A iP iA f lbl H (A.runLog H).2 m (fun e he => hL e (hsub e he))
    (noColl_sub hsub hnc) cp ca cr hp ha hr h1 h2 h3 hiP hiA hm hfp hfa hfr

end J

/-! ## Fixtures -/

section NonVac

/-- The fixture's absorb reader: query `1` absorbs digest `0`. -/
def abX (q : Fin 2) : Option (Fin 4) := if q = 1 then some 0 else none

/-- The fixture's link reader: nothing links. -/
def ldX (_ : Fin 2) : Option (Fin 4) := none

/-- The fixture's oracle: `H 0 = 0`, `H 1 = 1`. -/
def hX (q : Fin 2) : Fin 4 := ⟨q.val, by omega⟩

/-- **Witness**: on `[(0, 0), (1, 1)]` there is no guess (query `1` absorbs `0`, already answered at position `0`). -/
theorem ord_noGuess : ¬ FreshHitQ (tgtLA ldX abX) [((0 : Fin 2), (0 : Fin 4)), (1, 1)] := by
  rintro ⟨t, e, h1, h2, h3⟩
  rcases t with _ | _ | t
  · simp only [List.getElem?_cons_zero, Option.some.injEq] at h1
    subst h1
    revert h3
    decide
  · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at h1
    subst h1
    revert h3
    decide
  · simp at h1

/-- **`inorder_abs` at the witness**: query `0` is asked before position `1`, whose query absorbs `H 0`. -/
theorem ord_ok : (0 : Fin 2) ∈ (([((0 : Fin 2), (0 : Fin 4)), (1, 1)]).take 1).map Prod.fst :=
  inorder_abs ldX abX hX (by decide) ord_noGuess (by decide) (t := 1) (e := (1, 1)) rfl rfl

/-- **Failure fixture**: on `[(1, 0), (0, 0)]` query `1` absorbs `H 0 = 0` before `0` is asked; `0` is not before
position `1`. -/
theorem ord_fail : (0 : Fin 2) ∉ (([((1 : Fin 2), (0 : Fin 4)), (0, 0)]).take 1).map Prod.fst := by decide

/-- That log has a guess (the no-guess premise is load-bearing): at position `1`, query `0` first asked, answer `0`,
named by query `1`'s absorb. -/
theorem ord_guess : FreshHitQ (tgtLA ldX abX) [((1 : Fin 2), (0 : Fin 4)), (0, 0)] :=
  ⟨1, (0, 0), rfl, by decide, by decide⟩

/-- The one-query computation asking `1`. -/
def gsA : OC (Fin 2) (Fin 4) Unit := .ask 1 (fun _ => .ret ())

theorem gsA_bounded : gsA.Bounded 1 := fun _ => trivial

/-- **The bound at the fixture**: `1·2/4`. -/
theorem gsFixture : prH (fun H => FreshHitQ (tgtLA ldX abX) (gsA.runLog H).2)
    ≤ ((1 * (1 + 1) : ℕ) : ℝ≥0∞) / Fintype.card (Fin 4) :=
  guess_prob_le ldX abX gsA 1 gsA_bounded

/-- The oracle answering `0` everywhere. -/
def hZ : Fin 2 → Fin 4 := fun _ => 0

/-- At `hZ` the computation guesses: query `1`, first asked, gets `0`, the digest it absorbs. -/
theorem gs_event : FreshHitQ (tgtLA ldX abX) (gsA.runLog hZ).2 :=
  ⟨0, (1, 0), rfl, by decide, by decide⟩

/-- **The guess event has strictly positive probability** at the fixture. -/
theorem gs_pos : 0 < prH (fun H => FreshHitQ (tgtLA ldX abX) (gsA.runLog H).2) := by
  let μ := (PMF.uniformOfFintype (Fin 2 → Fin 4)).toOuterMeasure
  have hmem : ({hZ} : Set (Fin 2 → Fin 4)) ⊆ {H | FreshHitQ (tgtLA ldX abX) (gsA.runLog H).2} :=
    Set.singleton_subset_iff.mpr gs_event
  have hp : 0 < μ {hZ} := by
    dsimp only [μ]
    rw [PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply]
    exact ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)
  exact hp.trans_le (μ.mono hmem)

/-- **The evaluated bound is below one**: `2/4 < 1`. -/
theorem gs_lt : ((1 * (1 + 1) : ℕ) : ℝ≥0∞) / Fintype.card (Fin 4) < 1 := by
  rw [Fintype.card_fin]
  apply ENNReal.div_lt_of_lt_mul
  rw [one_mul]
  exact_mod_cast (by norm_num : (1 * (1 + 1) : ℕ) < 4)

/-- The component's non-vacuity (gate convention): the no-guess premise holds at the witness log and `inorder_abs`
applies there (`ord_noGuess`, `ord_ok`); `guess_prob_le` at the one-query fixture, whose event has strictly positive
probability, with evaluated bound `2/4 < 1` (`gsFixture`, `gs_pos`, `gs_lt`); failure fixture `ord_fail` with
`ord_guess` (a guess moves the absorbing query before the answered one). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Fin 2 → Fin 4
  premises _ := FreshHitQ (tgtLA ldX abX) [((1 : Fin 2), (0 : Fin 4)), (0, 0)]
    ∧ (0 : Fin 2) ∉ (([((1 : Fin 2), (0 : Fin 4)), (0, 0)]).take 1).map Prod.fst
  honestAccepts H := FreshHitQ (tgtLA ldX abX) (gsA.runLog H).2
    ∧ ¬ FreshHitQ (tgtLA ldX abX) [((0 : Fin 2), (0 : Fin 4)), (1, 1)]
    ∧ (0 : Fin 2) ∈ (([((0 : Fin 2), (0 : Fin 4)), (1, 1)]).take 1).map Prod.fst
    ∧ 0 < prH (fun H => FreshHitQ (tgtLA ldX abX) (gsA.runLog H).2)
    ∧ prH (fun H => FreshHitQ (tgtLA ldX abX) (gsA.runLog H).2)
      ≤ ((1 * (1 + 1) : ℕ) : ℝ≥0∞) / Fintype.card (Fin 4)
    ∧ ((1 * (1 + 1) : ℕ) : ℝ≥0∞) / Fintype.card (Fin 4) < 1

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨hZ, ⟨ord_guess, ord_fail⟩, gs_event, ord_noGuess, ord_ok, gs_pos, gsFixture, gs_lt⟩

end NonVac

end ZK60.Lib.SegmentRun.JTowerSound.FirstCtOrd
