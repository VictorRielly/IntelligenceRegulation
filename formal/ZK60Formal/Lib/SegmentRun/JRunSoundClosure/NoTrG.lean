/-
Profile J v2 (D109), the reduction lane, NoTraceC part 1 (generic): **a replay query traces to no joint bind segment
and to no joint first-rung data when its decoded squeeze state is the answer of a logged query that is not a trailing
bind absorb, and its key is not the joint key**; the triple calculus that carries this through a replay.

The census input `hPre_no_trace` (`CenFirstASG.hFirstJ_ASG`) asks, at every fresh replay query `y` over a
collision-free log `P ++ prefix`, `traceBindAbs … y = none` and `traceFirstFromSq kJ … y = none`. Both read `y` only
when it decodes as a squeeze under a key `some k`; `traceFirstFromSq` then needs `k = kJ`, and `traceBindAbs` traces
back from the squeeze's state `d`. The traced items END with the item decoded from the query answered by `d`
(`traceBackUntil_last`), and a decoded bind segment ends with an absorb labelled `final-part-count` or `term-point`
(`decBindOps_last`). So it suffices that `d` is the answer of a logged query that does not decode as such an absorb:
under collision freedom that query is the one `findPre` returns. The length argument is load-bearing elsewhere: only a
`47`-byte query decodes as a squeeze (`noSq_of_len`).

* `BadL`, `obSome`, `bindG_some`, `decTermOps_tp`, `decTermsOps_split`, `decSiteOps_split`, `decSitesOps_nil`,
  `decSitesOps_last`, **`decBindOps_last`**;
* `traceBackUntil_last`, `absPairsOf_last`;
* `BadAbs`, `ShapeOK`, `NoSq`, **`NTq`**, `ntq_mono`, `ntq_of_noSq`, `nestDec_of_ldecF`, `nestPick_sq`,
  `decodeLink_sq_len`, **`noSq_of_len`**, `noSq_of_none`, **`traceBindAbs_none`**, **`traceFirstFromSq_none`**;
* `NTAfter`, `ntAfter_nil`, `ntAfter_append`, `ntAfter_cons`, **`noTrace_of_ntAfter`** (the census input's exact form
  from `NTAfter` of every replay log);
* the triples **`TrpN`**, `trpN_ret`, **`trpN_bind`**, `trpN_mono`, `trpN_ask`, **`trpN_allQ`** (a computation asking only
  `NoSq` queries keeps every append-monotone fact), **`trpN_log`** (`TrpN` from the empty log gives `NTAfter`);
* the transcript invariant **`TrOK`** (key not the joint key; state the answer of a logged query that is not a
  trailing bind absorb), `trOK_mono`; the items `itAbs`, `itSq` and `ldecF_abs`, `ldecF_sq`;
  **`jOpsOC_trp`**, `jcOpsN_trp`, **`jcNewOC_trp`**, **`posOC_trp`**.

No premise carries a conclusion: the triples' pre- and post-conditions are facts of the log and the transcript. No
probability bound; the constant is untouched.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): a `47`-byte squeeze query under a non-joint key whose state is the answer
of the logged start query meets `NTq` (`fx_ntq`); failure control: with the empty log it does not (`fx_ntq_fail`), so
the provenance clause is load-bearing.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JTowerSound.FirstJointJCov
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.KeysQ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.PosOC
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.NoTrG

open ZK60 ZK60.Sound ZK60.Exec ZK60.J ZK60.J.Run
open ZK60.B6b ZK60.B6b.TowerExec
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (ChainEncF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF ldecF ldecF_link)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SharpFS (NoCollL)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Replay (jcNewOC jcOpsN)
open ZK60.Lib.SegmentRun.JRunSoundClosure.KeysQ (AllQ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.PosOC (posOC)
open ZK60.Lib.SegmentRun.JHonest.RetainedFrontierOC (liftHashOC)
open ZK60.Lib.SegmentRun.JTowerSound.FirstJointJCov (R_J Ks_J forestJ1 noCollB noCollB_iff traceBindAbs
  traceFirstFromSq traceBackUntil absPairsOf decBindOps decSitesOps decSiteOps decTermsOps decTermOps digOfNat)

/-! ## 1. A decoded bind segment ends with a trailing label -/

section Dec

/-- The two labels that can end a decoded bind segment. -/
def BadL (l : List UInt8) : Prop :=
  l = ascii "joint-classifier-final-part-count" ∨ l = ascii "joint-classifier-term-point"

theorem obSome {α β : Type} {x : Option α} {f : α → Option β} {y : β} (h : x >>= f = some y) :
    ∃ a, x = some a ∧ f a = some y := by
  cases x with
  | none => cases h
  | some a => exact ⟨a, rfl, h⟩

theorem bindG_some {p : Prop} [Decidable p] {β : Type} {f : Unit → Option β} {y : β}
    (h : (guard p : Option Unit) >>= f = some y) : p ∧ f () = some y := by
  by_cases hp : p
  · refine ⟨hp, ?_⟩
    simpa [guard, hp] using h
  · simp [guard, hp] at h

abbrev Pr8 := List UInt8 × List UInt8

theorem decTermOps_tp (l : List Pr8) (m : TermJ) (h : decTermOps l = some m) :
    ∃ x, l.getLast? = some (ascii "joint-classifier-term-point", x) := by
  unfold decTermOps at h
  split at h
  · rename_i l0 b0 l1 b1 l2 b2 l3 b3 l4 b4 l5 b5
    obtain ⟨-, h⟩ := bindG_some h
    obtain ⟨-, h⟩ := bindG_some h
    obtain ⟨-, h⟩ := bindG_some h
    obtain ⟨-, h⟩ := bindG_some h
    obtain ⟨-, h⟩ := bindG_some h
    obtain ⟨h5, -⟩ := bindG_some h
    exact ⟨b5, by rw [h5]; rfl⟩
  · cases h

theorem decTermsOps_split : ∀ (n : ℕ) (l r : List Pr8) (ts : List TermJ),
    decTermsOps n l = some (ts, r) →
    ∃ c, l = c ++ r ∧ (c = [] ∨ ∃ x, c.getLast? = some (ascii "joint-classifier-term-point", x))
  | 0, l, r, ts, h => by
    simp only [decTermsOps, Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨[], by rw [h.2]; rfl, Or.inl rfl⟩
  | n + 1, l, r, ts, h => by
    simp only [decTermsOps] at h
    obtain ⟨h6, h⟩ := bindG_some h
    obtain ⟨m, hm, h⟩ := obSome h
    obtain ⟨⟨ms, rest⟩, hr, h⟩ := obSome h
    simp only [pure, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    obtain ⟨c', hc', -⟩ := decTermsOps_split n (l.drop 6) rest ms hr
    obtain ⟨x, hx⟩ := decTermOps_tp (l.take 6) m hm
    refine ⟨l.take 6 ++ c', ?_, Or.inr ?_⟩
    · rw [List.append_assoc, ← hc', List.take_append_drop]
    · obtain ⟨c'', hc'', hor⟩ := decTermsOps_split n (l.drop 6) rest ms hr
      have hcc : c' = c'' := by
        have := hc'.symm.trans hc''
        exact List.append_cancel_right this
      subst hcc
      rcases hor with rfl | ⟨x', hx'⟩
      · exact ⟨x, by rw [List.append_nil]; exact hx⟩
      · exact ⟨x', by rw [List.getLast?_append, hx']; rfl⟩

theorem decSiteOps_split (idx : ℕ) (l r : List Pr8) (s : SiteJ) (h : decSiteOps idx l = some (s, r)) :
    ∃ c, l = c ++ r ∧ ∃ lab x, c.getLast? = some (lab, x) ∧ BadL lab := by
  unfold decSiteOps at h
  split at h
  · rename_i l0 b0 l1 b1 l2 b2 rest
    obtain ⟨-, h⟩ := bindG_some h
    obtain ⟨-, h⟩ := bindG_some h
    obtain ⟨h2, h⟩ := bindG_some h
    obtain ⟨k, -, h⟩ := obSome h
    obtain ⟨-, h⟩ := bindG_some h
    obtain ⟨val, -, h⟩ := obSome h
    obtain ⟨nt, -, h⟩ := obSome h
    obtain ⟨⟨ts, rest'⟩, hr, h⟩ := obSome h
    simp only [pure, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    obtain ⟨c', hc', hor⟩ := decTermsOps_split nt rest rest' ts hr
    refine ⟨(l0, b0) :: (l1, b1) :: (l2, b2) :: c', by rw [hc']; rfl, ?_⟩
    rcases hor with rfl | ⟨x', hx'⟩
    · exact ⟨l2, b2, rfl, Or.inl h2⟩
    · refine ⟨ascii "joint-classifier-term-point", x', ?_, Or.inr rfl⟩
      have : (l0, b0) :: (l1, b1) :: (l2, b2) :: c' = [(l0, b0), (l1, b1), (l2, b2)] ++ c' := rfl
      rw [this, List.getLast?_append, hx']
      rfl
  · cases h

theorem decSitesOps_nil (idx : ℕ) (l : List Pr8) (ss : List SiteJ) (h : decSitesOps idx 0 l = some ss) :
    l = [] := by
  cases l with
  | nil => rfl
  | cons a l => simp [decSitesOps] at h

theorem decSitesOps_last : ∀ (n idx : ℕ) (l : List Pr8) (ss : List SiteJ),
    decSitesOps idx (n + 1) l = some ss → ∃ lab x, l.getLast? = some (lab, x) ∧ BadL lab
  | n, idx, l, ss, h => by
    simp only [decSitesOps] at h
    obtain ⟨⟨s, rest⟩, hs, h⟩ := obSome h
    obtain ⟨ss', hss, -⟩ := obSome h
    obtain ⟨c, hc, lab, x, hlast, hb⟩ := decSiteOps_split idx l rest s hs
    cases n with
    | zero =>
      have := decSitesOps_nil (idx + 1) rest ss' hss
      subst this
      rw [List.append_nil] at hc
      subst hc
      exact ⟨lab, x, hlast, hb⟩
    | succ n =>
      obtain ⟨lab', x', hl', hb'⟩ := decSitesOps_last n (idx + 1) rest ss' hss
      refine ⟨lab', x', ?_, hb'⟩
      rw [hc, List.getLast?_append, hl']
      rfl

/-- **A decoded bind segment ends with a `BadL` absorb.** -/
theorem decBindOps_last (ps : List Pr8) (v : Dig × List SiteJ) (h : decBindOps ps = some v) :
    ∃ lab x, ps.getLast? = some (lab, x) ∧ BadL lab := by
  unfold decBindOps at h
  split at h
  · rename_i l0 b0 l1 b1 rest
    obtain ⟨-, h⟩ := bindG_some h
    obtain ⟨-, h⟩ := bindG_some h
    obtain ⟨root, -, h⟩ := obSome h
    obtain ⟨cnt, -, h⟩ := obSome h
    obtain ⟨-, h⟩ := bindG_some h
    obtain ⟨wc, hwc, -⟩ := obSome h
    obtain ⟨lab, x, hl, hb⟩ := decSitesOps_last 53 0 rest wc hwc
    refine ⟨lab, x, ?_, hb⟩
    have : (l0, b0) :: (l1, b1) :: rest = [(l0, b0), (l1, b1)] ++ rest := rfl
    rw [this, List.getLast?_append, hl]
    rfl
  · cases h

end Dec

/-! ## 2. The trace-back's last item -/

section Trace

variable {L : ℕ}

theorem traceBackUntil_last {ι : Type} (C : ChainEncF ι (ItF R_J Ks_J L) (QB L) Dig) (P : List (QB L × Dig))
    (stop : ItF R_J Ks_J L → Bool) (fuel : ℕ) (d : Dig) (its : List (ItF R_J Ks_J L × Dig)) (d0 : Dig)
    (h : traceBackUntil C P stop fuel d = some (its, d0)) :
    ∃ y d' it, findPre P d = some y ∧ C.ldec y = some (d', it) ∧ its.getLast? = some (it, d) := by
  cases fuel with
  | zero => simp [traceBackUntil] at h
  | succ fuel =>
    simp only [traceBackUntil] at h
    obtain ⟨y, hy, h⟩ := obSome h
    obtain ⟨⟨d', it⟩, hd, h⟩ := obSome h
    refine ⟨y, d', it, hy, hd, ?_⟩
    dsimp only at h
    split at h
    · simp only [pure, Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.1]
      rfl
    · obtain ⟨r, -, h⟩ := obSome h
      simp only [pure, Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.1, List.getLast?_append]
      rfl

theorem absPairsOf_last : ∀ (its : List (ItF R_J Ks_J L × Dig)) (ps : List Pr8) (it : ItF R_J Ks_J L) (d : Dig),
    absPairsOf its = some ps → its.getLast? = some (it, d) →
    ∃ k l x, it.1.1 = NIt.std k (TItem.absorb l x) ∧ ps.getLast? = some (l, x)
  | [], _, _, _, _, hl => by cases hl
  | (it0, d0) :: rest, ps, it, d, h, hl => by
    simp only [absPairsOf] at h
    split at h
    · rename_i k l x hit
      obtain ⟨ps', hps', rfl⟩ := Option.map_eq_some_iff.mp h
      cases rest with
      | nil =>
        simp only [List.getLast?_singleton, Option.some.injEq, Prod.mk.injEq] at hl
        obtain ⟨rfl, -⟩ := hl
        simp only [absPairsOf, Option.some.injEq] at hps'
        subst hps'
        exact ⟨k, l, x, hit, rfl⟩
      | cons e rest' =>
        have hl' : (e :: rest').getLast? = some (it, d) := by
          rw [List.getLast?_cons_cons] at hl; exact hl
        obtain ⟨k', l', x', hit', hps⟩ := absPairsOf_last (e :: rest') ps' it d hps' hl'
        refine ⟨k', l', x', hit', ?_⟩
        have hne : ps' ≠ [] := by
          intro h0; rw [h0] at hps; cases hps
        obtain ⟨a, ps'', rfl⟩ := List.exists_cons_of_ne_nil hne
        rw [List.getLast?_cons_cons]
        exact hps
    · cases h

end Trace

/-! ## 3. The per-query condition -/

section Q

variable {L : ℕ}

/-- The decoded item is an absorb under a `BadL` label. -/
def BadAbs (it : ItF R_J Ks_J L) : Prop := ∃ k l x, it.1.1 = NIt.std k (TItem.absorb l x) ∧ BadL l

/-- A query that does not decode as a trailing bind absorb. -/
def ShapeOK (q : QB L) : Prop := ∀ d it, ldecF R_J Ks_J L q = some (d, it) → ¬ BadAbs it

/-- A query that does not decode as a squeeze under a key `some k`. -/
def NoSq (q : QB L) : Prop :=
  ∀ d (it : ItF R_J Ks_J L), ldecF R_J Ks_J L q = some (d, it) → ∀ k c, it.1.1 ≠ NIt.std (some k) (TItem.squeeze c)

/-- **THE PER-QUERY CONDITION**: if `y` decodes as a squeeze under `some k` from the state `d`, then `k ≠ kJ` and `d`
is the answer of a logged query that is not a trailing bind absorb. -/
def NTq (kJ : Dig) (Q : List (QB L × Dig)) (y : QB L) : Prop :=
  ∀ d (it : ItF R_J Ks_J L), ldecF R_J Ks_J L y = some (d, it) → ∀ k c,
    it.1.1 = NIt.std (some k) (TItem.squeeze c) → k ≠ kJ ∧ ∃ e ∈ Q, e.2 = d ∧ ShapeOK e.1

theorem ntq_mono {kJ : Dig} {Q Q' : List (QB L × Dig)} (hQ : ∀ e ∈ Q, e ∈ Q') {y : QB L} (h : NTq kJ Q y) :
    NTq kJ Q' y := by
  intro d it hd k c hit
  obtain ⟨hk, e, he, he2, hs⟩ := h d it hd k c hit
  exact ⟨hk, e, hQ e he, he2, hs⟩

theorem ntq_of_noSq (kJ : Dig) (Q : List (QB L × Dig)) {y : QB L} (h : NoSq y) : NTq kJ Q y :=
  fun d it hd k c hit => absurd hit (h d it hd k c)

theorem nestDec_of_ldecF {y : QB L} {d : Dig} {it : ItF R_J Ks_J L} (h : ldecF R_J Ks_J L y = some (d, it)) :
    nestDec R_J L y = some (d, it.1) := by
  unfold ldecF at h
  rw [if_pos (show Ks_J y.1 from trivial)] at h
  cases hn : nestDec R_J L y with
  | none => rw [hn] at h; cases h
  | some p =>
    rw [hn] at h
    change (if hk : Ks_J p.2.1.nkey then some (p.1, ⟨p.2, hk⟩) else none) = some (d, it) at h
    rw [dif_pos (show Ks_J p.2.1.nkey from trivial)] at h
    cases h
    rfl

theorem nestPick_sq {k : Option Dig} {s d : Dig} {it : It} {nit : NItB R_J L}
    (h : nestPick R_J L k s it = some (d, nit)) {k' : Option Dig} {c : UInt64}
    (hn : nit.1 = NIt.std k' (TItem.squeeze c)) : it.1 = TItem.squeeze c := by
  obtain ⟨ti, hok⟩ := it
  cases ti with
  | absorb l x =>
    exfalso
    simp only [nestPick, R_J, Bool.false_eq_true, false_and, ↓reduceDIte] at h
    split at h
    · cases h; cases hn
    · cases h
  | squeeze c' =>
    simp only [nestPick] at h
    split at h
    · cases h
      simp only [NIt.std.injEq, TItem.squeeze.injEq] at hn
      rw [hn.2]
    · cases h

theorem decodeLink_sq_len {m : List UInt8} {d : Dig} {c : UInt64} {hok : (TItem.squeeze c).Ok}
    (h : decodeLink m = some (d, ⟨TItem.squeeze c, hok⟩)) : m.length = 47 := by
  unfold decodeLink at h
  split at h
  · cases h
  · rename_i d' hd
    have h32 : (m.take 32).length = 32 := by
      unfold digOf? at hd
      split at hd
      · assumption
      · cases hd
    dsimp only at h
    split_ifs at h with h1 h2
    · rw [List.length_drop] at h1
      rw [List.length_take] at h32
      omega
    all_goals cases h

theorem noSq_of_len {y : QB L} (hl : y.2.1.length ≠ 47) : NoSq y := by
  intro d it hd k c hit
  have hn := nestDec_of_ldecF hd
  unfold nestDec at hn
  obtain ⟨⟨d', it'⟩, hdl, hp⟩ := obSome hn
  have hsq := nestPick_sq hp hit
  obtain ⟨ti, hok⟩ := it'
  simp only at hsq
  subst hsq
  exact hl (decodeLink_sq_len hdl)

theorem noSq_of_none {y : QB L} (h : ldecF R_J Ks_J L y = none) : NoSq y := by
  intro d it hd
  rw [h] at hd
  cases hd

variable {ι : Type} (C : ChainEncF ι (ItF R_J Ks_J L) (QB L) Dig) (hC : ∀ q, C.ldec q = ldecF R_J Ks_J L q)

include hC in
/-- **`traceBindAbs` refuses a query meeting `NTq`** at a collision-free log. -/
theorem traceBindAbs_none (kJ : Dig) (Q : List (QB L × Dig)) (hnc : noCollB Q = true) (y : QB L)
    (hy : NTq kJ Q y) : traceBindAbs C Q y = none := by
  have hnc' := (noCollB_iff Q).mp hnc
  cases hv : traceBindAbs C Q y with
  | none => rfl
  | some v =>
    exfalso
    unfold traceBindAbs at hv
    obtain ⟨⟨d, it⟩, hd, hv⟩ := obSome hv
    dsimp only at hv
    rw [hC] at hd
    split at hv
    · rename_i k c hit
      obtain ⟨-, e, he, he2, hs⟩ := hy d it hd k c hit
      obtain ⟨⟨its, d0⟩, htb, hv⟩ := obSome hv
      obtain ⟨ps, hps, hv⟩ := obSome hv
      obtain ⟨y', d', it', hf, hl, hlast⟩ := traceBackUntil_last C Q _ _ d its d0 htb
      obtain ⟨k', l, x, hit', hpl⟩ := absPairsOf_last its ps it' d hps hlast
      obtain ⟨lab, x', hpl', hb⟩ := decBindOps_last ps v hv
      rw [hpl] at hpl'
      simp only [Option.some.injEq, Prod.mk.injEq] at hpl'
      obtain ⟨rfl, rfl⟩ := hpl'
      obtain ⟨e', he', he'1, he'2⟩ := findPre_some hf
      have hq : e'.1 = e.1 := by
        by_contra hne
        exact hnc' e' he' e he hne (he'2.trans he2.symm)
      rw [hC, ← he'1, hq] at hl
      exact hs d' it' hl ⟨k', l, x, hit', hb⟩
    · cases hv

include hC in
/-- **`traceFirstFromSq` refuses a query meeting `NTq`**. -/
theorem traceFirstFromSq_none (kJ : Dig) (Q : List (QB L × Dig)) (y : QB L) (hy : NTq kJ Q y) :
    traceFirstFromSq kJ C Q y = none := by
  cases hv : traceFirstFromSq kJ C Q y with
  | none => rfl
  | some v =>
    exfalso
    unfold traceFirstFromSq at hv
    obtain ⟨⟨d, it⟩, hd, hv⟩ := obSome hv
    dsimp only at hv
    rw [hC] at hd
    split at hv
    · rename_i k c hit
      obtain ⟨hk, -⟩ := hy d it hd k c hit
      obtain ⟨hkk, -⟩ := bindG_some hv
      exact hk hkk
    · cases hv

end Q

/-! ## 4. Logs: every entry after a base meets `NTq` at its prefix -/

section Log

variable {L : ℕ}

/-- Every entry of `new`, logged after `pre`, meets `NTq` at the log before it. -/
def NTAfter (kJ : Dig) (pre new : List (QB L × Dig)) : Prop :=
  ∀ t (ht : t < new.length), NTq kJ (pre ++ new.take t) new[t].1

theorem ntAfter_nil (kJ : Dig) (pre : List (QB L × Dig)) : NTAfter kJ pre [] := fun t ht => absurd ht (by simp)

theorem ntAfter_append {kJ : Dig} {pre a b : List (QB L × Dig)} (ha : NTAfter kJ pre a)
    (hb : NTAfter kJ (pre ++ a) b) : NTAfter kJ pre (a ++ b) := by
  intro t ht
  by_cases hta : t < a.length
  · have h1 : (a ++ b).take t = a.take t := List.take_append_of_le_length hta.le
    have h2 : (a ++ b)[t] = a[t] := List.getElem_append_left hta
    rw [h1, h2]
    exact ha t hta
  · push_neg at hta
    have htb : t - a.length < b.length := by rw [List.length_append] at ht; omega
    have h1 : (a ++ b).take t = a ++ b.take (t - a.length) := by
      rw [List.take_append, List.take_of_length_le hta]
    have h2 : (a ++ b)[t] = b[t - a.length] := List.getElem_append_right hta
    rw [h1, h2, ← List.append_assoc]
    exact hb _ htb

theorem ntAfter_cons {kJ : Dig} {pre : List (QB L × Dig)} {e : QB L × Dig} {rest : List (QB L × Dig)}
    (he : NTq kJ pre e.1) (hr : NTAfter kJ (pre ++ [e]) rest) : NTAfter kJ pre (e :: rest) := by
  have : e :: rest = [e] ++ rest := rfl
  rw [this]
  refine ntAfter_append ?_ hr
  intro t ht
  have ht0 : t = 0 := by simp at ht; omega
  subst ht0
  simpa using he

/-- **THE CENSUS INPUT'S FORM FROM `NTAfter`**: a replay whose every log meets `NTAfter` from the empty log meets
`hPre_no_trace` (`CenFirstASG.hFirstJ_ASG`'s exact premise) at every prover log `P`. -/
theorem noTrace_of_ntAfter {β α : Type} (kJ : Dig) (hLJ : (startMsg (ascii jointOpening)).length ≤ L)
    (M : β → OC (QB L) Dig α) (h : ∀ b G, NTAfter kJ [] ((M b).runLog G).2) :
    ∀ o G t (ht : t < ((M o).runLog G).2.length) (P : List (QB L × Dig)),
      noCollB (P ++ ((M o).runLog G).2.take t) = true →
      ((M o).runLog G).2[t].1 ∉ (P ++ ((M o).runLog G).2.take t).map Prod.fst →
      traceBindAbs (forestJ1 (L := L) kJ hLJ) (P ++ ((M o).runLog G).2.take t) ((M o).runLog G).2[t].1
        = none ∧
      traceFirstFromSq kJ (forestJ1 (L := L) kJ hLJ) (P ++ ((M o).runLog G).2.take t)
        ((M o).runLog G).2[t].1 = none := by
  intro o G t ht P hnc _
  have hq : NTq kJ (P ++ ((M o).runLog G).2.take t) ((M o).runLog G).2[t].1 := by
    refine ntq_mono (fun e he => List.mem_append_right P he) ?_
    simpa using h o G t ht
  exact ⟨traceBindAbs_none (forestJ1 (L := L) kJ hLJ) (fun _ => rfl) kJ _ hnc _ hq,
    traceFirstFromSq_none (forestJ1 (L := L) kJ hLJ) (fun _ => rfl) kJ _ _ hq⟩

end Log

/-! ## 5. Triples -/

section TrpN

variable {L : ℕ}

abbrev Lg (L : ℕ) := List (QB L × Dig)

/-- **The triple**: from every log `pre` meeting `Pre`, the computation's entries meet `NTq` at their prefixes and
`Post` holds of the longer log and the value. -/
def TrpN (kJ : Dig) {α : Type} (Pre : Lg L → Prop) (x : OC (QB L) Dig α) (Post : Lg L → α → Prop) : Prop :=
  ∀ (G : QB L → Dig) (pre : Lg L), Pre pre → NTAfter kJ pre (x.runLog G).2 ∧ Post (pre ++ (x.runLog G).2) (x.run G)

variable {kJ : Dig}

theorem trpN_ret {α : Type} {Pre : Lg L → Prop} {Post : Lg L → α → Prop} (a : α) (h : ∀ lg, Pre lg → Post lg a) :
    TrpN kJ Pre (OC.ret a) Post := by
  intro G pre hp
  refine ⟨ntAfter_nil kJ pre, ?_⟩
  simpa [OC.runLog, OC.run] using h pre hp

theorem trpN_bind {α β : Type} {Pre : Lg L → Prop} {Mid : Lg L → α → Prop} {Post : Lg L → β → Prop}
    {x : OC (QB L) Dig α} {f : α → OC (QB L) Dig β} (hx : TrpN kJ Pre x Mid)
    (hf : ∀ a, TrpN kJ (fun lg => Mid lg a) (f a) Post) : TrpN kJ Pre (x.bind f) Post := by
  intro G pre hp
  obtain ⟨h1, h2⟩ := hx G pre hp
  obtain ⟨h3, h4⟩ := hf (x.run G) G _ h2
  rw [OC.runLog_bind, OC.run_bind]
  exact ⟨ntAfter_append h1 h3, by rw [← List.append_assoc]; exact h4⟩

theorem trpN_mono {α : Type} {Pre Pre' : Lg L → Prop} {Post Post' : Lg L → α → Prop} {x : OC (QB L) Dig α}
    (h : TrpN kJ Pre x Post) (hpre : ∀ lg, Pre' lg → Pre lg) (hpost : ∀ lg a, Post lg a → Post' lg a) :
    TrpN kJ Pre' x Post' := by
  intro G pre hp
  obtain ⟨h1, h2⟩ := h G pre (hpre pre hp)
  exact ⟨h1, hpost _ _ h2⟩

theorem trpN_ask {α : Type} {Pre : Lg L → Prop} {Post : Lg L → α → Prop} (q : QB L) (k : Dig → OC (QB L) Dig α)
    (hq : ∀ lg, Pre lg → NTq kJ lg q)
    (hk : ∀ o, TrpN kJ (fun lg => ∃ lg0, Pre lg0 ∧ lg = lg0 ++ [(q, o)]) (k o) Post) :
    TrpN kJ Pre (OC.ask q k) Post := by
  intro G pre hp
  obtain ⟨h1, h2⟩ := hk (G q) G (pre ++ [(q, G q)]) ⟨pre, hp, rfl⟩
  simp only [OC.runLog, OC.run]
  refine ⟨ntAfter_cons (hq pre hp) h1, ?_⟩
  have : pre ++ (q, G q) :: ((k (G q)).runLog G).2 = pre ++ [(q, G q)] ++ ((k (G q)).runLog G).2 := by simp
  rw [this]
  exact h2

/-- An append-monotone fact of logs. -/
def AppM (F : Lg L → Prop) : Prop := ∀ lg l', F lg → F (lg ++ l')

/-- **A computation asking only `NoSq` queries keeps every append-monotone fact.** -/
theorem trpN_allQ {α : Type} {F : Lg L → Prop} (hF : AppM F) :
    ∀ (x : OC (QB L) Dig α), AllQ NoSq x → TrpN kJ F x (fun lg _ => F lg)
  | .ret a, _ => trpN_ret a (fun _ h => h)
  | .ask q k, hx => by
    refine trpN_ask q k (fun lg _ => ntq_of_noSq kJ lg hx.1) fun o => ?_
    refine trpN_mono (trpN_allQ hF (k o) (hx.2 o)) ?_ (fun _ _ h => h)
    rintro lg ⟨lg0, h0, rfl⟩
    exact hF _ _ h0

/-- **`TrpN` from the empty log gives `NTAfter` of every run's log.** -/
theorem trpN_log {α : Type} {Post : Lg L → α → Prop} {x : OC (QB L) Dig α}
    (h : TrpN kJ (fun lg => lg = []) x Post) (G : QB L → Dig) : NTAfter kJ [] (x.runLog G).2 :=
  (h G [] rfl).1

end TrpN

/-! ## 6. Transcripts -/

section Tr

variable {L : ℕ} {kJ : Dig}

/-- **THE TRANSCRIPT INVARIANT**: the key is not the joint key, and the state is the answer of a logged query that is
not a trailing bind absorb. -/
def TrOK (kJ : Dig) (lg : Lg L) (t : Tr) : Prop :=
  (∀ k, t.key = some k → k ≠ kJ) ∧ ∃ e ∈ lg, e.2 = t.state ∧ ShapeOK e.1

theorem trOK_mono {lg : Lg L} {t : Tr} (h : TrOK kJ lg t) (l' : Lg L) : TrOK kJ (lg ++ l') t := by
  obtain ⟨hk, e, he, h2, hs⟩ := h
  exact ⟨hk, e, List.mem_append_left l' he, h2, hs⟩

/-- An absorb item under key `k` (`L < 2^64`, the message fits). -/
def itAbs (k : Option Dig) (l x : List UInt8) (hL64 : L < 2 ^ 64) (hfit : 48 + l.length + x.length ≤ L) :
    ItF R_J Ks_J L :=
  ⟨⟨NIt.std k (TItem.absorb l x), ⟨⟨by omega, by omega⟩, hfit, fun h => by simp [rekeyShaped, R_J] at h⟩⟩, trivial⟩

/-- A squeeze item under key `k` (`47 ≤ L`). -/
def itSq (k : Option Dig) (c : UInt64) (h47 : 47 ≤ L) : ItF R_J Ks_J L :=
  ⟨⟨NIt.std k (TItem.squeeze c), ⟨trivial, h47, fun h => h⟩⟩, trivial⟩

theorem ldecF_abs (k : Option Dig) (s : Dig) (l x : List UInt8) (hL64 : L < 2 ^ 64)
    (h : (absorbMsg s l x).length ≤ L) :
    ldecF R_J Ks_J L (k, ⟨absorbMsg s l x, h⟩) = some (s, itAbs k l x hL64 (by
      have := TItem.msg_length s (TItem.absorb l x); simp only [TItem.msg, TItem.len] at this; omega)) := by
  have := ldecF_link R_J Ks_J L s (itAbs k l x hL64 (by
      have := TItem.msg_length s (TItem.absorb l x); simp only [TItem.msg, TItem.len] at this; omega))
  exact this

theorem ldecF_sq (k : Option Dig) (s : Dig) (c : UInt64) (h47 : 47 ≤ L) (h : (squeezeMsg s c).length ≤ L) :
    ldecF R_J Ks_J L (k, ⟨squeezeMsg s c, h⟩) = some (s, itSq k c h47) :=
  ldecF_link R_J Ks_J L s (itSq k c h47)

theorem absMsg_len (s : Dig) (l x : List UInt8) : (absorbMsg s l x).length = 48 + l.length + x.length := by
  have := TItem.msg_length s (TItem.absorb l x); simpa only [TItem.msg, TItem.len] using this

theorem sqMsg_len (s : Dig) (c : UInt64) : (squeezeMsg s c).length = 47 := by
  have := TItem.msg_length s (TItem.squeeze c); simpa only [TItem.msg, TItem.len] using this

theorem shapeOK_abs (k : Option Dig) (s : Dig) (l x : List UInt8) (hL64 : L < 2 ^ 64)
    (h : (absorbMsg s l x).length ≤ L) (hb : ¬ BadL l) : ShapeOK (L := L) (k, ⟨absorbMsg s l x, h⟩) := by
  intro d it hd hbad
  rw [ldecF_abs k s l x hL64 h] at hd
  simp only [Option.some.injEq, Prod.mk.injEq] at hd
  obtain ⟨-, rfl⟩ := hd
  obtain ⟨k', l', x', heq, hb'⟩ := hbad
  simp only [itAbs, NIt.std.injEq, TItem.absorb.injEq] at heq
  rw [← heq.2.1] at hb'
  exact hb hb'

theorem shapeOK_sq (k : Option Dig) (s : Dig) (c : UInt64) (h47 : 47 ≤ L) (h : (squeezeMsg s c).length ≤ L) :
    ShapeOK (L := L) (k, ⟨squeezeMsg s c, h⟩) := by
  intro d it hd hbad
  rw [ldecF_sq k s c h47 h] at hd
  simp only [Option.some.injEq, Prod.mk.injEq] at hd
  obtain ⟨-, rfl⟩ := hd
  obtain ⟨k', l', x', heq, -⟩ := hbad
  simp [itSq] at heq

theorem ntq_abs (Q : Lg L) (k : Option Dig) (s : Dig) (l x : List UInt8) (hL64 : L < 2 ^ 64)
    (h : (absorbMsg s l x).length ≤ L) : NTq kJ Q (k, ⟨absorbMsg s l x, h⟩) := by
  intro d it hd k' c hit
  rw [ldecF_abs k s l x hL64 h] at hd
  simp only [Option.some.injEq, Prod.mk.injEq] at hd
  obtain ⟨-, rfl⟩ := hd
  simp [itAbs] at hit

theorem ntq_sq (Q : Lg L) (t : Tr) (h47 : 47 ≤ L) (h : (squeezeMsg t.state t.counter).length ≤ L)
    (ht : TrOK kJ Q t) : NTq kJ Q (t.key, ⟨squeezeMsg t.state t.counter, h⟩) := by
  intro d it hd k c hit
  rw [ldecF_sq t.key t.state t.counter h47 h] at hd
  simp only [Option.some.injEq, Prod.mk.injEq] at hd
  obtain ⟨rfl, rfl⟩ := hd
  simp only [itSq, NIt.std.injEq] at hit
  obtain ⟨hk, e, he, h2, hs⟩ := ht
  exact ⟨hk k hit.1, e, he, h2, hs⟩

/-- An operation the replay can carry: it fits, and an absorb's label is not a trailing bind label. -/
def OpOK (L : ℕ) (op : Op) : Prop := op.len ≤ L ∧ ∀ l x, op = Op.absorb l x → ¬ BadL l

/-- **`jOpsOC` keeps the transcript invariant** (and every append-monotone fact `F`), its queries meeting `NTq`. -/
theorem jOpsOC_trp (hL64 : L < 2 ^ 64) (h47 : 47 ≤ L) {F : Lg L → Prop} (hF : AppM F) :
    ∀ (ops : List Op) (t : Tr), (∀ op ∈ ops, OpOK L op) →
      TrpN kJ (fun lg => F lg ∧ TrOK kJ lg t) (jOpsOC t ops) (fun lg t' => F lg ∧ TrOK kJ lg t' ∧ t'.key = t.key)
  | [], t, _ => trpN_ret t (fun lg h => ⟨h.1, h.2, rfl⟩)
  | .absorb l x :: ops, t, hops => by
    obtain ⟨hlen, hlab⟩ := hops _ List.mem_cons_self
    have hfit : (absorbMsg t.state l x).length ≤ L := by rw [absMsg_len]; exact hlen
    rw [jOpsOC, dif_pos hfit]
    refine trpN_ask _ _ (fun lg _ => ntq_abs lg t.key t.state l x hL64 hfit) fun o => ?_
    refine trpN_mono (jOpsOC_trp hL64 h47 hF ops _ (fun op hop => hops op (List.mem_cons_of_mem _ hop))) ?_
      (fun lg t' h => ⟨h.1, h.2.1, h.2.2⟩)
    rintro lg ⟨lg0, ⟨hF0, ht0⟩, rfl⟩
    refine ⟨hF _ _ hF0, ht0.1, _, List.mem_append_right _ (List.mem_singleton_self _), rfl, ?_⟩
    exact shapeOK_abs t.key t.state l x hL64 hfit (hlab l x rfl)
  | .squeeze :: ops, t, hops => by
    have hfit : (squeezeMsg t.state t.counter).length ≤ L := by rw [sqMsg_len]; exact h47
    rw [jOpsOC, dif_pos hfit]
    refine trpN_ask _ _ (fun lg h => ntq_sq lg t h47 hfit h.2) fun o => ?_
    refine trpN_mono (jOpsOC_trp hL64 h47 hF ops _ (fun op hop => hops op (List.mem_cons_of_mem _ hop))) ?_
      (fun lg t' h => ⟨h.1, h.2.1, h.2.2⟩)
    rintro lg ⟨lg0, ⟨hF0, ht0⟩, rfl⟩
    refine ⟨hF _ _ hF0, ht0.1, _, List.mem_append_right _ (List.mem_singleton_self _), rfl, ?_⟩
    exact shapeOK_sq t.key t.state t.counter h47 hfit

theorem jcOpsN_trp (hL64 : L < 2 ^ 64) (h47 : 47 ≤ L) {F : Lg L → Prop} (hF : AppM F) (n : ℕ) (ops : List Op)
    (t : Tr) (hops : ∀ op ∈ ops, OpOK L op) :
    TrpN kJ (fun lg => F lg ∧ TrOK kJ lg t) (jcOpsN n t ops) (fun lg t' => F lg ∧ TrOK kJ lg t' ∧ t'.key = t.key) :=
  jOpsOC_trp hL64 h47 hF (ops.take n) t (fun op hop => hops op (List.mem_of_mem_take hop))

/-- **The fresh transcript** (its start query decodes as no link; the key is not the joint key). -/
theorem jcNewOC_trp {F : Lg L → Prop} (hF : AppM F) (domain : List UInt8) (key : Option Dig)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)
    (hkey : ∀ k, key = some k → k ≠ kJ) :
    TrpN kJ F (jcNewOC domain key) (fun lg t => F lg ∧ TrOK kJ lg t ∧ t.key = key) := by
  have hnone : ldecF R_J Ks_J L (key, ⟨startMsg domain, hL⟩) = none :=
    ForestJ.ldecF_start R_J Ks_J L _ hs
  unfold jcNewOC
  rw [dif_pos hL]
  refine trpN_ask _ _ (fun lg _ => ntq_of_noSq kJ lg (noSq_of_none hnone)) fun o => ?_
  refine trpN_ret _ ?_
  rintro lg ⟨lg0, h0, rfl⟩
  refine ⟨hF _ _ h0, ⟨hkey, _, List.mem_append_right _ (List.mem_singleton_self _), rfl, ?_⟩, rfl⟩
  intro d it hd
  rw [hnone] at hd
  cases hd

/-- **The position tag** (two squeezes from `t`, the second from the first's answer) keeps every append-monotone fact
that implies `TrOK t`. -/
theorem posOC_trp (h47 : 47 ≤ L) {F : Lg L → Prop} (hF : AppM F) (t : Tr) (hFt : ∀ lg, F lg → TrOK kJ lg t) :
    TrpN kJ F (posOC (L := L) t) (fun lg _ => F lg) := by
  have hfit : (squeezeMsg t.state t.counter).length ≤ L := by rw [sqMsg_len]; exact h47
  unfold posOC liftHashOC
  simp only [dif_pos hfit]
  refine trpN_bind (Mid := fun lg a => F lg ∧ ∃ e ∈ lg, e.2 = a ∧ ShapeOK e.1)
    (trpN_ask _ _ (fun lg h => ntq_sq lg t h47 hfit (hFt lg h)) fun o => trpN_ret o ?_) fun a => ?_
  · rintro lg ⟨lg0, h0, rfl⟩
    exact ⟨hF _ _ h0, _, List.mem_append_right _ (List.mem_singleton_self _), rfl,
      shapeOK_sq t.key t.state t.counter h47 hfit⟩
  · have hfit2 : (squeezeMsg a (t.counter + 1)).length ≤ L := by rw [sqMsg_len]; exact h47
    simp only [dif_pos hfit2]
    refine trpN_bind (Mid := fun lg _ => F lg) (trpN_ask _ _ ?_ fun o => trpN_ret o ?_) fun b => trpN_ret _ (fun _ h => h)
    · rintro lg ⟨hF0, e, he, h2, hs⟩
      have ht' : TrOK kJ lg ⟨a, t.counter + 1, t.key⟩ := ⟨(hFt lg hF0).1, e, he, h2, hs⟩
      exact ntq_sq lg ⟨a, t.counter + 1, t.key⟩ h47 hfit2 ht'
    · rintro lg ⟨lg0, h0, rfl⟩
      exact hF _ _ h0.1

end Tr

/-! ## 7. Non-vacuity -/

section NonVac

/-- The fixture's squeeze query at `L = 64`: state `zeroDig`, counter `0`, key `some zeroDig`. -/
def fxSqN : QB 64 := (some zeroDig, ⟨squeezeMsg zeroDig 0, by rw [sqMsg_len]; omega⟩)

/-- The fixture's start query (no link). -/
def fxStN : QB 64 := (none, ⟨startMsg [], by decide⟩)

theorem fx_ntq (kJ : Dig) (hk : zeroDig ≠ kJ) : NTq kJ [(fxStN, zeroDig)] fxSqN := by
  have h := ntq_sq (kJ := kJ) [(fxStN, zeroDig)] ⟨zeroDig, 0, some zeroDig⟩ (by omega)
    (by rw [sqMsg_len]; omega)
  refine h ⟨fun k hk' => by cases hk'; exact hk, (fxStN, zeroDig), (List.mem_singleton_self _), rfl, ?_⟩
  intro d it hd
  have hn : decodeLink (startMsg []) = none := by decide +kernel
  rw [ForestJ.ldecF_start R_J Ks_J 64 fxStN hn] at hd
  cases hd

theorem fx_ntq_fail (kJ : Dig) : ¬ NTq kJ [] fxSqN := by
  intro h
  have := h zeroDig (itSq (some zeroDig) 0 (by omega)) (ldecF_sq (some zeroDig) zeroDig 0 (by omega) _) zeroDig 0 rfl
  obtain ⟨-, e, he, -⟩ := this
  cases he

/-- Honest: at a key other than the fixture's (`some zeroDig`), the squeeze query meets `NTq` on the log holding the
start query; control: it does not on the empty log (the provenance clause is load-bearing). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Dig
  premises kJ := zeroDig ≠ kJ
  honestAccepts kJ := NTq kJ [(fxStN, zeroDig)] fxSqN ∧ ¬ NTq kJ [] fxSqN

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := by
  obtain ⟨kJ, hk⟩ : ∃ kJ : Dig, zeroDig ≠ kJ := ⟨digOfNat 1, by decide +kernel⟩
  exact ⟨kJ, hk, fx_ntq kJ hk, fx_ntq_fail kJ⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.NoTrG
