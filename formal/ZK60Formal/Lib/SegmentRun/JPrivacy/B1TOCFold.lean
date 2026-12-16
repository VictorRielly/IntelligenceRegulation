/-
Route (b1), D110: the fold's re-reads ask the fold rounds' transcript again.

The masked fold (`QLFold.proveMaskedFoldOC`) asks its rounds once (`makeRoundsOC`: per round the sum check, no query,
then `advance`, two queries), then re-reads them (`replayFoldOC`, which IS `jcFoldRoundsOC` on the words it wrote). A
later rung's verifier re-run (`QLAuth.replayOC`, its fold `B1TOCReplay.rpFold`) asks `jcFoldRoundsOC` on the proof's
rounds too. Both re-ask the rounds' queries. Here, by induction on the rounds (each step `advance` against
`jcAdvanceOC`; no `rfl` across the two recursions):

* `makeRoundOC_some` (a round that returns asks exactly its `advance`, and the next state is `advance`'s);
* **`foldRounds_eq_makeRounds`**: if `makeRoundsOC … n s` returns `(words, s')`, then `jcFoldRoundsOC words` from `s`
  asks EXACTLY the same queries and returns `s'`'s point, sum, transcript and coefficients;
* **`replayFoldOC_queries_eq`** (the prover's re-read asks the rounds' log) and **`replayFoldOC_reaskOk`** (its twin
  re-asking the rounds' block `o, o + 1, …` is honest, so it adds no fresh point).

Fixture: zero rounds (`foldRounds_eq_makeRounds` at `n = 0`: both logs empty, the same state). Failure fixture: a word
that is not canonical (not one `makeRounds` wrote) makes the re-read refuse while `makeRounds` at zero rounds returns.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.QLFold
import ZK60Formal.Lib.SegmentRun.JPrivacy.B1TOCChain

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000

namespace ZK60.Lib.SegmentRun.JPrivacy.B1TOCFold

open ZK60 ZK60.Exec
open ZK60.B6b.TowerExec
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)
open ZK60.Lib.SegmentRun.JHonest.ProverFold
open ZK60.Lib.SegmentRun.JPrivacy.QLBase (obind obind_run obind_queries queries_ret)
open ZK60.Lib.SegmentRun.JPrivacy.QLFold (makeRoundOC makeRoundsOC replayFoldOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermPrim
open ZK60.Lib.SegmentRun.JPrivacy.B1Tagged.TOC (ReaskOk)
open ZK60.Lib.SegmentRun.JPrivacy.B1TOCAuth (b1QBInhabited)
open ZK60.Lib.SegmentRun.JPrivacy.B1TOCBase (listOk_range reaskOk_of_prefix)
open private stepCoefficients transmitted from ZK60Formal.Lib.SegmentRun.JHonest.ProverFold

variable {L : ℕ}

/-! ## 1. One round -/

/-- **A round that returns** asks exactly its `advance`; the next state's point, sum, transcript and coefficients
are `advance`'s. -/
theorem makeRoundOC_some (G : QB L → Dig) (k : ℕ) (u : List Fp2) (eps : Fp2) (s : RoundState) (w : Fp2 × Fp2)
    (s1 : RoundState) (h : (makeRoundOC (L := L) k u eps s).run G = some (w, s1)) :
    ∃ x, (jcAdvanceOC (L := L) w s.sum s.tr).run G = some (x, s1.sum, s1.tr) ∧ s1.point = s.point ++ [x] ∧
      s1.coeff = shrink s.coeff x ∧
      OC.queries G (makeRoundOC (L := L) k u eps s) = OC.queries G (jcAdvanceOC (L := L) w s.sum s.tr) := by
  unfold makeRoundOC at h ⊢
  by_cases hc : cubeSumQuadratic (stepCoefficients k u eps s) ≠ s.sum
  · rw [if_pos hc] at h
    exact absurd h (by simp [OC.run])
  · rw [if_neg hc] at h ⊢
    rw [OC.run_bind] at h
    rw [OC.queries_bind]
    generalize transmitted (stepCoefficients k u eps s) = m at h ⊢
    cases ha : (jcAdvanceOC (L := L) m s.sum s.tr).run G with
    | none =>
      rw [ha] at h
      exact absurd h (by simp [OC.run])
    | some r =>
      obtain ⟨x, target, tr⟩ := r
      rw [ha] at h
      simp only [OC.run, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨x, ha, rfl, rfl, ?_⟩
      simp only [queries_ret, List.append_nil]

/-! ## 2. The rounds -/

theorem makeRoundsOC_zero (k : ℕ) (u : List Fp2) (eps : Fp2) (s : RoundState) :
    makeRoundsOC (L := L) k u eps 0 s = .ret (some ([], s)) := by
  rw [makeRoundsOC]

theorem makeRoundsOC_succ (k : ℕ) (u : List Fp2) (eps : Fp2) (n : ℕ) (s : RoundState) :
    makeRoundsOC (L := L) k u eps (n + 1) s = obind (makeRoundOC k u eps s) fun r =>
      obind (makeRoundsOC k u eps n r.2) fun r' => .ret (some (r.1 :: r'.1, r'.2)) := by
  rw [makeRoundsOC]

theorem jcFoldRoundsOC_nil (pt : List Fp2) (tgt : Fp2) (t : Tr) (c : List Fp2) :
    jcFoldRoundsOC (L := L) [] pt tgt t c = .ret (some (pt, tgt, t, c)) := by
  rw [jcFoldRoundsOC]

/-- One fold step whose `advance` returns: its log is `advance`'s followed by the rest's, and it runs as the rest. -/
theorem jcFoldRoundsOC_cons (G : QB L → Dig) (m : Fp2 × Fp2) (ms : List (Fp2 × Fp2)) (pt : List Fp2) (tgt : Fp2)
    (t : Tr) (c : List Fp2) (x tgt' : Fp2) (t' : Tr)
    (ha : (jcAdvanceOC (L := L) m tgt t).run G = some (x, tgt', t')) :
    OC.queries G (jcFoldRoundsOC (L := L) (m :: ms) pt tgt t c)
        = OC.queries G (jcAdvanceOC (L := L) m tgt t) ++
          OC.queries G (jcFoldRoundsOC (L := L) ms (pt ++ [x]) tgt' t' (shrink c x)) ∧
      (jcFoldRoundsOC (L := L) (m :: ms) pt tgt t c).run G
        = (jcFoldRoundsOC (L := L) ms (pt ++ [x]) tgt' t' (shrink c x)).run G := by
  rw [jcFoldRoundsOC, OC.queries_bind, OC.run_bind, ha]
  exact ⟨rfl, rfl⟩

/-- The statement at `n` rounds. -/
def FoldEq (G : QB L → Dig) (k : ℕ) (u : List Fp2) (eps : Fp2) (n : ℕ) : Prop :=
  ∀ (s : RoundState) (words : List (Fp2 × Fp2)) (s' : RoundState),
    (makeRoundsOC (L := L) k u eps n s).run G = some (words, s') →
    OC.queries G (jcFoldRoundsOC (L := L) words s.point s.sum s.tr s.coeff)
        = OC.queries G (makeRoundsOC (L := L) k u eps n s) ∧
      (jcFoldRoundsOC (L := L) words s.point s.sum s.tr s.coeff).run G = some (s'.point, s'.sum, s'.tr, s'.coeff)

theorem foldEq_zero (G : QB L → Dig) (k : ℕ) (u : List Fp2) (eps : Fp2) : FoldEq G k u eps 0 := by
  intro s words s' h
  rw [makeRoundsOC_zero] at h
  have h' : ([], s) = (words, s') := Option.some.inj h
  rw [Prod.mk.injEq] at h'
  obtain ⟨rfl, rfl⟩ := h'
  rw [jcFoldRoundsOC_nil, makeRoundsOC_zero, queries_ret, queries_ret]
  exact ⟨rfl, rfl⟩

theorem makeRoundsOC_succ_some (G : QB L → Dig) (k : ℕ) (u : List Fp2) (eps : Fp2) (n : ℕ) (s : RoundState)
    (words : List (Fp2 × Fp2)) (s' : RoundState)
    (h : (makeRoundsOC (L := L) k u eps (n + 1) s).run G = some (words, s')) :
    ∃ w s1 ws, (makeRoundOC (L := L) k u eps s).run G = some (w, s1) ∧
      (makeRoundsOC (L := L) k u eps n s1).run G = some (ws, s') ∧ words = w :: ws := by
  rw [makeRoundsOC_succ, obind_run] at h
  cases h1 : (makeRoundOC (L := L) k u eps s).run G with
  | none =>
    rw [h1] at h
    exact absurd h (by simp)
  | some r =>
    obtain ⟨w, s1⟩ := r
    rw [h1, Option.bind_some, obind_run] at h
    cases h2 : (makeRoundsOC (L := L) k u eps n s1).run G with
    | none =>
      rw [h2] at h
      exact absurd h (by simp)
    | some r' =>
      obtain ⟨ws, s2⟩ := r'
      rw [h2, Option.bind_some] at h
      have h' : (w :: ws, s2) = (words, s') := Option.some.inj h
      rw [Prod.mk.injEq] at h'
      refine ⟨w, s1, ws, rfl, ?_, h'.1.symm⟩
      rw [← h'.2]
      exact h2

/-- The log of an `obind` whose first part returns. -/
theorem obind_queries_some {I O α β : Type} (G : I → O) (A : OC I O (Option α)) (k : α → OC I O (Option β)) (a : α)
    (h : A.run G = some a) : OC.queries G (obind A k) = OC.queries G A ++ OC.queries G (k a) := by
  rw [obind_queries, h]

theorem makeRoundsOC_succ_queries (G : QB L → Dig) (k : ℕ) (u : List Fp2) (eps : Fp2) (n : ℕ) (s : RoundState)
    (w : Fp2 × Fp2) (s1 : RoundState) (ws : List (Fp2 × Fp2)) (s' : RoundState)
    (h1 : (makeRoundOC (L := L) k u eps s).run G = some (w, s1))
    (h2 : (makeRoundsOC (L := L) k u eps n s1).run G = some (ws, s')) :
    OC.queries G (makeRoundsOC (L := L) k u eps (n + 1) s)
      = OC.queries G (makeRoundOC (L := L) k u eps s) ++ OC.queries G (makeRoundsOC (L := L) k u eps n s1) := by
  rw [makeRoundsOC_succ, obind_queries_some G _ _ _ h1, obind_queries_some G _ _ _ h2, queries_ret, List.append_nil]

theorem foldEq_succ (G : QB L → Dig) (k : ℕ) (u : List Fp2) (eps : Fp2) (n : ℕ) (ih : FoldEq G k u eps n) :
    FoldEq G k u eps (n + 1) := by
  intro s words s' h
  obtain ⟨w, s1, ws, h1, h2, rfl⟩ := makeRoundsOC_succ_some G k u eps n s words s' h
  obtain ⟨x, hadv, hpt, hco, hq⟩ := makeRoundOC_some G k u eps s w s1 h1
  obtain ⟨ihq, ihr⟩ := ih s1 ws s' h2
  rw [hpt, hco] at ihq ihr
  obtain ⟨cq, cr⟩ := jcFoldRoundsOC_cons G w ws s.point s.sum s.tr s.coeff x s1.sum s1.tr hadv
  refine ⟨?_, cr.trans ihr⟩
  rw [cq, ihq, makeRoundsOC_succ_queries G k u eps n s w s1 ws s' h1 h2, hq]

/-- **The fold re-read asks the rounds' queries**: if `makeRoundsOC` returns `(words, s')` from `s`, the fold over
`words` from `s` asks exactly the same queries and returns `s'`'s point, sum, transcript and coefficients. -/
theorem foldRounds_eq_makeRounds (G : QB L → Dig) (k : ℕ) (u : List Fp2) (eps : Fp2) (n : ℕ) :
    FoldEq G k u eps n := by
  induction n with
  | zero => exact foldEq_zero G k u eps
  | succ n ih => exact foldEq_succ G k u eps n ih

/-! ## 3. The prover's re-read -/

/-- **The prover's re-read asks the rounds' log.** -/
theorem replayFoldOC_queries_eq (G : QB L → Dig) (k : ℕ) (u : List Fp2) (eps : Fp2) (n : ℕ) (s : RoundState)
    (words : List (Fp2 × Fp2)) (s' after : RoundState)
    (h : (makeRoundsOC (L := L) k u eps n s).run G = some (words, s')) :
    OC.queries G (replayFoldOC (L := L) s after words) = OC.queries G (makeRoundsOC (L := L) k u eps n s) := by
  obtain ⟨hq, hr⟩ := foldRounds_eq_makeRounds G k u eps n s words s' h
  rw [replayFoldOC, obind_queries, hr]
  simp only [queries_ret, List.append_nil]
  exact hq

/-- **The re-read's twin is honest**: it re-asks the rounds' block `o, o + 1, …` of the log. -/
theorem replayFoldOC_reaskOk (G : QB L → Dig) (k : ℕ) (u : List Fp2) (eps : Fp2) (n : ℕ) (s : RoundState)
    (words : List (Fp2 × Fp2)) (s' after : RoundState)
    (h : (makeRoundsOC (L := L) k u eps n s).run G = some (words, s')) (o : ℕ) (log : List (QB L))
    (hseg : ∀ i < (OC.queries G (makeRoundsOC (L := L) k u eps n s)).length,
      log[o + i]? = (OC.queries G (makeRoundsOC (L := L) k u eps n s))[i]?) :
    ReaskOk G ((List.range (OC.queries G (makeRoundsOC (L := L) k u eps n s)).length).map (o + ·))
      (replayFoldOC (L := L) s after words) log :=
  reaskOk_of_prefix G _ _ _ log (by rw [replayFoldOC_queries_eq G k u eps n s words s' after h])
    (listOk_range o _ log hseg)

/-! ## 4. Fixture and failure fixture -/

section NonVac

/-- A word that is not canonical: `makeRounds` never writes it. -/
def ncBad : Fp2 := ⟨⟨0xFFFFFFFFFFFFFFFF⟩, ⟨0⟩⟩

theorem ncBad_not_canon : (canon ncBad && canon ncBad) = false := by decide

/-- **Failure fixture**: a re-read of a non-canonical word refuses at every oracle. -/
theorem ncBad_refuses (G : QB 64 → Dig) (s : RoundState) :
    (jcFoldRoundsOC (L := 64) [(ncBad, ncBad)] s.point s.sum s.tr s.coeff).run G = none := by
  rw [jcFoldRoundsOC, OC.run_bind, jcAdvanceOC_run_neg G _ _ _ (by decide)]
  rfl

/-- **Non-vacuity**: at zero rounds the re-read and the rounds ask the same (empty) log and give the same state; the
failure control: a non-canonical word, which `makeRounds` never writes, makes the re-read refuse while `makeRounds`
at zero rounds returns. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := ℕ
  premises n := n = 0
  honestAccepts n := ∀ (G : QB 64 → Dig) (s : RoundState),
    (OC.queries G (jcFoldRoundsOC (L := 64) [] s.point s.sum s.tr s.coeff)
        = OC.queries G (makeRoundsOC (L := 64) 0 [] Fp2.zero n s) ∧
      (jcFoldRoundsOC (L := 64) [] s.point s.sum s.tr s.coeff).run G = some (s.point, s.sum, s.tr, s.coeff)) ∧
    (jcFoldRoundsOC (L := 64) [(ncBad, ncBad)] s.point s.sum s.tr s.coeff).run G = none ∧
    (makeRoundsOC (L := 64) 0 [] Fp2.zero 0 s).run G = some ([], s)

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  have h0 : ∀ (G : QB 64 → Dig) (s : RoundState), (makeRoundsOC (L := 64) 0 [] Fp2.zero 0 s).run G = some ([], s) := by
    intro G s
    rw [makeRoundsOC_zero]
    rfl
  exact ⟨(0 : ℕ), rfl, fun G s => ⟨foldRounds_eq_makeRounds G 0 [] Fp2.zero 0 s [] s (h0 G s), ncBad_refuses G s,
    h0 G s⟩⟩

end NonVac

end ZK60.Lib.SegmentRun.JPrivacy.B1TOCFold
