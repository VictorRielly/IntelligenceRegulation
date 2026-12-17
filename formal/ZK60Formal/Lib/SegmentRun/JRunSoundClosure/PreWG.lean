/-
Profile J v2 (D109), D105's own-query route (3), the reduction lane, ruling red-W (a): **the census's W2 table read at a
later root is unchanged by the replay on the prediction good event** (`¬ PredW.PredW`), given the replay's
root-after-absorb invariant.

* §1 (generic, any salted encoding `M`): **`findPre_append_of`** (a first-answer search over `P ++ X` finds `P`'s when
  every `X` answer `t` is also a `P` answer), `sNode_append_of`, `sLeaf_append_of`, **`sDescP_append_of`**,
  `sDescP_end`, **`sOpenX_append_of`**: the checked salted extraction over `P ++ X` is `P`'s when every `X` answer in a
  digest set `Sd` closed under the found nodes' children (and holding the root) is also a `P` answer;
* §2 (the bounded salted encoding): **`digs2_nodeQ`** (a node query's two children are its `PredW.digs2` digests),
  **`sNode_children`**;
* §3 (the W2 table at S): **`xAns_of_good`** (on `¬ PredW qa (P ++ X)` with `|P| ≤ qa` and an oracle-consistent log,
  every `X` answer that is a child digest of a `P` question is a `P` answer), **`vw2AS_append_good`**:
  `CenSrcSJ.Vw2AS … (P ++ X) r = Vw2AS … P r` when moreover no question of `X` before its first absorb of `r`
  is answered by `r` unless a `P` question is (`hroot`: the replay answers the root only after absorbing it, or the
  prover asked it).

`hroot` is the replay's own invariant (open at S's replay `PreOCS`, shared with `NoTraceC`); it is an input of the
generic statement, not a premise of a final theorem. No premise carries a conclusion. No probability bound here: the
bad event is `PredW` (gated, at most one unit of `2^-128` per query); the constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the extraction over a log with an extra answer equal to the searched digest
CHANGES when that answer is first (failure control: the transfer hypothesis is load-bearing); with an empty append it
does not change (honest).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SaltXJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.CenSrcSJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.PredW
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.OwnLogJ
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.PreWG

open ZK60 ZK60.Sound ZK60.Exec
open ZK60.B6b ZK60.B6b.TowerExec
open ZK60.Circuit (GF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SaltXJ (sNode sDescP sLeaf sOpenX)
open ZK60.Lib.SegmentRun.JRunSoundClosure.PredW (digs2 digsP PredW)

/-! ## 1. Generic: an appended log that answers only what the prefix answers -/

section Gen

variable {Q D S Col : Type} (M : SaltedMerkleEnc Q D S Col) [DecidableEq Q] [DecidableEq D]

/-- **The first-answer search over `P ++ X` is `P`'s** when every `X` answer `t` is also a `P` answer. -/
theorem findPre_append_of (P X : List (Q × D)) (t : D) (h : ∀ e ∈ X, e.2 = t → ∃ e' ∈ P, e'.2 = t) :
    findPre (P ++ X) t = findPre P t := by
  unfold findPre
  rw [List.find?_append]
  cases hP : P.find? (fun e => decide (e.2 = t)) with
  | some e => rfl
  | none =>
    have hX : X.find? (fun e => decide (e.2 = t)) = none := by
      rw [List.find?_eq_none]
      intro e he het
      obtain ⟨e', he', h'⟩ := h e he (of_decide_eq_true het)
      have hn := List.find?_eq_none.mp hP e' he'
      exact hn (decide_eq_true h')
    rw [hX]
    rfl

theorem sNode_append_of (P X : List (Q × D)) (t : D) (h : ∀ e ∈ X, e.2 = t → ∃ e' ∈ P, e'.2 = t) :
    sNode M (P ++ X) t = sNode M P t := by
  unfold sNode
  rw [findPre_append_of P X t h]

theorem sLeaf_append_of (P X : List (Q × D)) (t : D) (h : ∀ e ∈ X, e.2 = t → ∃ e' ∈ P, e'.2 = t) :
    sLeaf M (P ++ X) t = sLeaf M P t := by
  unfold sLeaf
  rw [findPre_append_of P X t h]

variable (P X : List (Q × D)) (Sd : D → Prop)
  (hcl : ∀ t lr, sNode M P t = some lr → Sd lr.1 ∧ Sd lr.2)
  (hX : ∀ e ∈ X, Sd e.2 → ∃ e' ∈ P, e'.2 = e.2)

include hcl hX in
/-- **The checked descent over `P ++ X` is `P`'s** from a digest of `Sd`. -/
theorem sDescP_append_of : ∀ (h j : ℕ) (t : D), Sd t → sDescP M (P ++ X) h j t = sDescP M P h j t
  | 0, _, _, _ => rfl
  | h + 1, j, t, ht => by
    have hn : sNode M (P ++ X) t = sNode M P t :=
      sNode_append_of M P X t (fun e he het => by
        obtain ⟨e', he', h'⟩ := hX e he (by rw [het]; exact ht)
        exact ⟨e', he', h'.trans het⟩)
    rw [sDescP.eq_2, sDescP.eq_2, hn]
    cases hs : sNode M P t with
    | none => rfl
    | some lr =>
      obtain ⟨h1, h2⟩ := hcl t lr hs
      have hc : Sd (if (j / 2 ^ h) % 2 = 0 then lr.1 else lr.2) := by
        split
        · exact h1
        · exact h2
      show Option.map _ (sDescP M (P ++ X) h j _) = Option.map _ (sDescP M P h j _)
      rw [sDescP_append_of h j _ hc]

include hcl in
/-- **The descent ends in `Sd`.** -/
theorem sDescP_end : ∀ (h j : ℕ) (t : D), Sd t → ∀ lp, sDescP M P h j t = some lp → Sd lp.1
  | 0, _, t, ht, lp, hd => by
    rw [sDescP.eq_1] at hd
    cases hd
    exact ht
  | h + 1, j, t, ht, lp, hd => by
    rw [sDescP.eq_2] at hd
    cases hs : sNode M P t with
    | none =>
      rw [hs] at hd
      cases hd
    | some lr =>
      rw [hs] at hd
      obtain ⟨h1, h2⟩ := hcl t lr hs
      have hc : Sd (if (j / 2 ^ h) % 2 = 0 then lr.1 else lr.2) := by
        split
        · exact h1
        · exact h2
      obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp hd
      exact sDescP_end h j _ hc r hr

include hcl hX in
/-- **THE CHECKED SALTED EXTRACTION OVER `P ++ X` IS `P`'S** from a root of `Sd`. -/
theorem sOpenX_append_of (h j : ℕ) (root : D) (hr : Sd root) :
    sOpenX M (P ++ X) h j root = sOpenX M P h j root := by
  unfold sOpenX
  rw [sDescP_append_of M P X Sd hcl hX h j root hr]
  cases hd : sDescP M P h j root with
  | none => rfl
  | some lp =>
    have hend := sDescP_end M P Sd hcl h j root hr lp hd
    show Option.map _ (sLeaf M (P ++ X) lp.1) = Option.map _ (sLeaf M P lp.1)
    rw [sLeaf_append_of M P X lp.1 (fun e he het => by
      obtain ⟨e', he', h'⟩ := hX e he (by rw [het]; exact hend)
      exact ⟨e', he', h'.trans het⟩)]

end Gen

/-! ## 2. The bounded salted encoding: a node's children are its question's digests -/

section Enc

variable {L : ℕ} (tag : MTag) (rows : ℕ) (h64 : 64 ≤ L) (hr : 32 + 8 * rows ≤ L)

/-- **A node query's two children are its `digs2` digests.** -/
theorem digs2_nodeQ (l r d : Dig) :
    l ∈ digs2 ((saltedMerkleEncB tag L rows h64 hr).nodeQ l r, d)
      ∧ r ∈ digs2 ((saltedMerkleEncB tag L rows h64 hr).nodeQ l r, d) := by
  have hl : l.toList.length = 32 := l.toList_length
  have hr' : r.toList.length = 32 := r.toList_length
  have e1 : (l.toList ++ r.toList).take 32 = l.toList := List.take_left' hl
  have e2 : ((l.toList ++ r.toList).drop 32).take 32 = r.toList := by
    rw [List.drop_left' hl, List.take_of_length_le (le_of_eq hr')]
  have hq : ((saltedMerkleEncB tag L rows h64 hr).nodeQ l r).2.1 = l.toList ++ r.toList := rfl
  unfold digs2
  rw [hq, e1, e2, digOf?_toList, digOf?_toList]
  exact ⟨List.mem_append_left _ (List.mem_singleton_self _), List.mem_append_right _ (List.mem_singleton_self _)⟩

/-- **A found node's children are digests of a logged question.** -/
theorem sNode_children (P : List (QB L × Dig)) (t : Dig) (lr : Dig × Dig)
    (h : sNode (saltedMerkleEncB tag L rows h64 hr) P t = some lr) :
    (∃ e ∈ P, lr.1 ∈ digs2 e) ∧ (∃ e ∈ P, lr.2 ∈ digs2 e) := by
  unfold sNode at h
  cases hf : findPre P t with
  | none =>
    rw [hf] at h
    cases h
  | some y =>
    rw [hf] at h
    obtain ⟨e, he, hy, -⟩ := findPre_some hf
    cases hd : (saltedMerkleEncB tag L rows h64 hr).nodeDec y with
    | none =>
      rw [Option.bind_some, hd] at h
      cases h
    | some lr' =>
      rw [Option.bind_some, hd, Option.bind_some] at h
      by_cases hq : (saltedMerkleEncB tag L rows h64 hr).nodeQ lr'.1 lr'.2 = y
      · rw [if_pos hq] at h
        have hlr : lr' = lr := Option.some.inj h
        subst hlr
        have hc := digs2_nodeQ tag rows h64 hr lr'.1 lr'.2 e.2
        rw [hq, ← hy] at hc
        exact ⟨⟨e, he, hc.1⟩, ⟨e, he, hc.2⟩⟩
      · rw [if_neg hq] at h
        cases h

end Enc

/-! ## 3. The W2 table at S on the prediction good event -/

section W2

variable {L : ℕ}

/-- **On `¬ PredW`, an appended answer that is a child digest of a prefix question is a prefix answer** (for an
oracle-consistent log whose prefix has at most `qa` entries). -/
theorem xAns_of_good (G : QB L → Dig) (P X : List (QB L × Dig)) (qa : ℕ) (hP : P.length ≤ qa)
    (hG : ∀ e ∈ P ++ X, e.2 = G e.1) (hnp : ¬ PredW qa (P ++ X)) (e : QB L × Dig) (he : e ∈ X)
    (hd : ∃ e1 ∈ P, e.2 ∈ digs2 e1) : ∃ e' ∈ P, e'.2 = e.2 := by
  have hmem : e.1 ∈ (P ++ X).map Prod.fst := List.mem_map.mpr ⟨e, List.mem_append_right _ he, rfl⟩
  obtain ⟨t0, e0, h0, h01, hfresh⟩ := exists_first hmem
  have he0 : e0 ∈ P ++ X := List.mem_of_getElem? h0
  have hans : e0.2 = e.2 := by
    rw [hG e0 he0, hG e (List.mem_append_right _ he), h01]
  by_cases ht : t0 < P.length
  · refine ⟨e0, ?_, hans⟩
    rw [List.getElem?_append_left ht] at h0
    exact List.mem_of_getElem? h0
  · exfalso
    apply hnp
    refine ⟨t0, e0, h0, by rw [h01]; exact hfresh, ?_⟩
    obtain ⟨e1, he1, hd1⟩ := hd
    have hpre : ∀ m, P.length ≤ m → e1 ∈ (P ++ X).take m := by
      intro m hm
      have hPe : P = ((P ++ X).take m).take P.length := by
        rw [List.take_take, min_eq_left hm, List.take_left' rfl]
      have h2 : e1 ∈ ((P ++ X).take m).take P.length := by
        rw [← hPe]
        exact he1
      exact List.mem_of_mem_take h2
    have hin : e1 ∈ ((P ++ X).take t0).take qa := by
      rw [List.take_take]
      exact hpre _ (le_min hP (not_lt.mp ht))
    unfold digsP
    rw [List.mem_toFinset, hans]
    exact List.mem_flatMap.mpr ⟨e1, hin, hd1⟩

variable (tags : Role → MTag) (h64 : 64 ≤ L)
variable {K : Type} [Field K] [Algebra GF K] (U : K)

open ZK60.Lib.SegmentRun.JTowerSound.LaterFamJ (absAny)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CenSrcSJ (Vw2AS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CenXSJ (encS colXS wXS xLatS)

/-- **THE W2 TABLE AT A LATER ROOT IS UNCHANGED BY AN APPENDED REPLAY ON THE GOOD EVENT**: for an oracle-consistent log
`P ++ X` with `|P| ≤ qa`, outside `PredW qa (P ++ X)`, when every question of `X` before its first absorb of `r`
answered by `r` has a `P` question answered by `r` (`hroot`), `Vw2AS … (P ++ X) r = Vw2AS … P r`. -/
theorem vw2AS_append_good (ro : Role) (depth k rows nw : ℕ) (hr : 32 + 8 * nw ≤ L) (G : QB L → Dig)
    (P X : List (QB L × Dig)) (r : Dig) (qa : ℕ) (hP : P.length ≤ qa) (hG : ∀ e ∈ P ++ X, e.2 = G e.1)
    (hnp : ¬ PredW qa (P ++ X)) (hroot : ∀ e ∈ cutAt absAny r X, e.2 = r → ∃ e' ∈ P, e'.2 = r) :
    Vw2AS tags L h64 U ro depth k rows nw hr (P ++ X) r = Vw2AS tags L h64 U ro depth k rows nw hr P r := by
  by_cases habs : ∃ e ∈ P, absAny e.1 = some r
  · unfold Vw2AS
    rw [cutAt_append absAny r P X habs]
  · have hc : cutAt absAny r (P ++ X) = P ++ cutAt absAny r X :=
      OwnLogJ.cutAt_append_none absAny r P X habs
    have hc0 : cutAt absAny r P = P := by
      have h := OwnLogJ.cutAt_append_none absAny r P [] habs
      rw [List.append_nil] at h
      rw [show cutAt absAny r ([] : List (QB L × Dig)) = [] from rfl, List.append_nil] at h
      exact h
    unfold Vw2AS
    rw [hc, hc0]
    have hX' : ∀ e ∈ cutAt absAny r X, (e.2 = r ∨ ∃ e1 ∈ P, e.2 ∈ digs2 e1) → ∃ e' ∈ P, e'.2 = e.2 := by
      intro e he hd
      rcases hd with h | h
      · obtain ⟨e', he', h'⟩ := hroot e he h
        exact ⟨e', he', h'.trans h.symm⟩
      · have heX : e ∈ X := List.mem_of_mem_take he
        exact xAns_of_good G P X qa hP hG hnp e heX h
    have hcl : ∀ t lr, sNode (encS tags L h64 ro nw hr) P t = some lr →
        (lr.1 = r ∨ ∃ e1 ∈ P, lr.1 ∈ digs2 e1) ∧ (lr.2 = r ∨ ∃ e1 ∈ P, lr.2 ∈ digs2 e1) := by
      intro t lr h
      obtain ⟨h1, h2⟩ := sNode_children (tags ro) nw h64 hr P t lr h
      exact ⟨Or.inr h1, Or.inr h2⟩
    have hw : ∀ j : ℕ, wXS tags L h64 ro depth nw hr (P ++ cutAt absAny r X) r j
        = wXS tags L h64 ro depth nw hr P r j := by
      intro j
      unfold wXS colXS
      rw [sOpenX_append_of (encS tags L h64 ro nw hr) P (cutAt absAny r X)
        (fun t => t = r ∨ ∃ e1 ∈ P, t ∈ digs2 e1) hcl hX' depth j r (Or.inl rfl)]
    unfold xLatS
    simp only [hw]

/-- Every logged answer is the oracle's answer to its question. -/
theorem runLog_ans {α : Type} (G : QB L → Dig) (A : OC (QB L) Dig α) : ∀ e ∈ (A.runLog G).2, e.2 = G e.1 := by
  induction A with
  | ret a => intro e he; simp [OC.runLog] at he
  | ask i c ih =>
    intro e he
    have he' : e ∈ (i, G i) :: ((c (G i)).runLog G).2 := he
    rcases List.mem_cons.mp he' with h | h
    · rw [h]
    · exact ih (G i) e h

/-- **THE GUARDED `hPreW` SHAPE** (ruling red-W (a)): for a `qa`-query prover `Adv` followed by a replay `Rp`, outside
`PredW qa` on the combined log, the W2 table at `r` read on the combined log is the one read on the prover's log, when
the replay answers `r` before absorbing it only where the prover's log also does (`hroot`). -/
theorem preWC_good {α β : Type} (ro : Role) (depth k rows nw : ℕ) (hr : 32 + 8 * nw ≤ L)
    (Adv : OC (QB L) Dig α) (Rp : α → OC (QB L) Dig β) (qa : ℕ) (hA : Adv.Bounded qa) (G : QB L → Dig) (r : Dig)
    (hnp : ¬ PredW qa ((Adv.bind Rp).runLog G).2)
    (hroot : ∀ e ∈ cutAt absAny r ((Rp (Adv.run G)).runLog G).2, e.2 = r → ∃ e' ∈ (Adv.runLog G).2, e'.2 = r) :
    Vw2AS tags L h64 U ro depth k rows nw hr ((Adv.bind Rp).runLog G).2 r
      = Vw2AS tags L h64 U ro depth k rows nw hr (Adv.runLog G).2 r := by
  have hlog := OC.runLog_bind G Adv Rp
  rw [hlog] at hnp ⊢
  refine vw2AS_append_good tags h64 U ro depth k rows nw hr G _ _ r qa (OC.runLog_length_le G Adv qa hA) ?_ hnp hroot
  rw [← hlog]
  exact runLog_ans G _

end W2

/-! ## Non-vacuity -/

section NonVac

/-- Premises (failure control): over `[(0, 1)] ++ [(1, 2)]` the first-answer search for `2` finds `1`, while over
`[(0, 1)]` it finds nothing (an appended answer not answered by the prefix moves the search: `h` is load-bearing).
Honest: with an empty append the search is unchanged. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises n := findPre ([(n, 1)] ++ [(n + 1, 2)] : List (ℕ × ℕ)) 2 ≠ findPre ([(n, 1)] : List (ℕ × ℕ)) 2
  honestAccepts n := findPre ([(n, 1)] ++ ([] : List (ℕ × ℕ))) 2 = findPre ([(n, 1)] : List (ℕ × ℕ)) 2

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(0 : ℕ), (by decide : findPre ([((0 : ℕ), 1)] ++ [(0 + 1, 2)] : List (ℕ × ℕ)) 2
    ≠ findPre ([((0 : ℕ), 1)] : List (ℕ × ℕ)) 2), rfl⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.PreWG
