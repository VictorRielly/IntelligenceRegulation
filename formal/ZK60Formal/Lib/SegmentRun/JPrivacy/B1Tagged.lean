/-
Route (b1), D110: points from a STRUCTURALLY tagged query program (first visits vs re-queries of a named earlier
point), for the (b1) receipt model.

The honest prover re-asks queries it asked before (it re-runs its own verifier: `replay`, `verifyBase`). A model point
must be asked once. Keying the model's memo by the query VALUE breaks the conditioning lemma (`B1Exposure`): moving
one fresh answer along its line almost always makes some later query equal an earlier one for one value of the
answer, which shifts every later point index, so the selector is not line-invariant. So the memo is STRUCTURAL: each
query of the program is tagged `fresh` (a new point) or `again p` (a re-query of the `p`-th fresh point), and the
model answers by the tag, whatever the query value.

* `TOC Q D α`: a query program with tagged queries; `TOC.run` (the real run: every query goes to the oracle),
  `TOC.mrun` (the model run on answers `v : ℕ → D`: the `n`-th fresh query is answered `v n`, `again p` is answered
  `v p`; it returns the result and the log of fresh queries), `TOC.rlog` (the fresh queries of the real run).
* `TOC.WF`: structural well-formedness (`again p` only for an earlier fresh point), for every answer.
* `TOC.Honest H`: along the real run every `again p q` asks exactly the `p`-th fresh query (the prover's re-run
  recomputes the same input).
* **`TOC.mrun_eq_run`**: on an honest program, the model run with the real answers `v i = H (rlog i)` returns the real
  result and the real fresh log. This is `FSModel`'s `hP` for the tagged model: the values are the chain's.
* **`TOC.mrun_log_take`**: the first `m + 1` fresh queries of the model run depend only on the answers below `m`
  (the model's points are causal, `ZKW16.Causal`).
* Fixture `toyT`: a salted leaf, a node over it, a re-query of the leaf (the verifier's recomputation), then a point
  whose input is the leaf's or the node's answer by a coin (branch-dependent). Honest at every oracle
  (`toyT_honest`); its fresh log has three points (`toyT_rlog_length`), the re-query is not a point; the model run
  with the real answers is the real run. Failure fixture `toyBadT`: a re-query that names the wrong point is not
  honest, and its model run differs from the real run at a concrete oracle.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.B1Exposure

set_option autoImplicit false

namespace ZK60.Lib.SegmentRun.JPrivacy.B1Tagged

open ZK60.Lib (NonVacuitySpec NonVacuityWitness)

/-- **A query program with structurally tagged queries.** -/
inductive TOC (Q D α : Type) : Type where
  | ret : α → TOC Q D α
  | fresh : Q → (D → TOC Q D α) → TOC Q D α
  | again : ℕ → Q → (D → TOC Q D α) → TOC Q D α

namespace TOC

variable {Q D α : Type}

/-- The real run: every query goes to the oracle. -/
def run (H : Q → D) : TOC Q D α → α
  | ret a => a
  | fresh q k => run H (k (H q))
  | again _ q k => run H (k (H q))

/-- The fresh queries of the real run, in order. -/
def rlog (H : Q → D) : TOC Q D α → List Q
  | ret _ => []
  | fresh q k => q :: rlog H (k (H q))
  | again _ q k => rlog H (k (H q))

/-- The model run on answers `v`: the `n`-th fresh query is answered `v n`, a re-query of point `p` is answered `v p`.
It returns the result and the log of fresh queries (appended to `log`). -/
def mrun (v : ℕ → D) : TOC Q D α → ℕ → List Q → α × List Q
  | ret a, _, log => (a, log)
  | fresh q k, n, log => mrun v (k (v n)) (n + 1) (log ++ [q])
  | again p _ k, n, log => mrun v (k (v p)) n log

/-- Structural well-formedness: every re-query names an earlier fresh point, whatever the answers. -/
def WF : TOC Q D α → ℕ → Prop
  | ret _, _ => True
  | fresh _ k, n => ∀ d, WF (k d) (n + 1)
  | again p _ k, n => p < n ∧ ∀ d, WF (k d) n

/-- Honesty along the real run: every re-query asks exactly the fresh query it names. -/
def Honest [Inhabited Q] (H : Q → D) : TOC Q D α → List Q → Prop
  | ret _, _ => True
  | fresh q k, log => Honest H (k (H q)) (log ++ [q])
  | again p q k, log => p < log.length ∧ log.getD p default = q ∧ Honest H (k (H q)) log

/-- **The model run with the real answers is the real run** (generalized over the position and the log so far). -/
theorem mrun_eq_run_gen [Inhabited Q] (H : Q → D) :
    ∀ (t : TOC Q D α) (log : List Q) (v : ℕ → D),
      (∀ i, i < log.length + (rlog H t).length → v i = H ((log ++ rlog H t).getD i default)) →
      Honest H t log → mrun v t log.length log = (run H t, log ++ rlog H t)
  | ret a, log, v, _, _ => by simp [mrun, run, rlog]
  | fresh q k, log, v, hv, hh => by
    have hvn : v log.length = H q := by
      have := hv log.length (by simp [rlog])
      rw [this]
      simp [rlog, List.getD_eq_getElem?_getD]
    simp only [mrun, run, rlog]
    rw [hvn]
    have ih := mrun_eq_run_gen H (k (H q)) (log ++ [q]) v (fun i hi => by
      have := hv i (by simp [rlog] at hi ⊢; omega)
      rw [this]
      simp [rlog]) hh
    simp only [List.length_append, List.length_singleton] at ih
    rw [ih]
    simp
  | again p q k, log, v, hv, hh => by
    obtain ⟨hp, hq, hh'⟩ := hh
    have hvp : v p = H q := by
      have := hv p (by omega)
      rw [this, ← hq]
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hp]
    simp only [mrun, run, rlog]
    rw [hvp]
    exact mrun_eq_run_gen H (k (H q)) log v (fun i hi => hv i (by simp [rlog] at hi ⊢; omega)) hh'

/-- **`hP` for the tagged model**: on an honest program, the model run with the real answers `v i = H (rlog i)`
returns the real result and the real fresh log. -/
theorem mrun_eq_run [Inhabited Q] (H : Q → D) (t : TOC Q D α) (v : ℕ → D)
    (hv : ∀ i, i < (rlog H t).length → v i = H ((rlog H t).getD i default)) (hh : Honest H t []) :
    mrun v t 0 [] = (run H t, rlog H t) := by
  have := mrun_eq_run_gen H t [] v (by simpa using hv) hh
  simpa using this

/-- The log so far is a prefix of the model run's log. -/
theorem mrun_prefix (v : ℕ → D) : ∀ (t : TOC Q D α) (n : ℕ) (log : List Q), log <+: (mrun v t n log).2
  | ret _, _, _ => List.prefix_refl _
  | fresh q k, n, log => (List.prefix_append log [q]).trans (mrun_prefix v (k (v n)) (n + 1) (log ++ [q]))
  | again p _ k, n, log => mrun_prefix v (k (v p)) n log

/-- A prefix of length at least `n` fixes the first `n` entries. -/
theorem take_of_prefix {l₁ l₂ : List Q} (h : l₁ <+: l₂) {n : ℕ} (hn : n ≤ l₁.length) :
    l₂.take n = l₁.take n := by
  obtain ⟨t, rfl⟩ := h
  exact List.take_append_of_le_length hn

/-- **Causality of the points**: answers that agree below `m` give model logs that agree on their first `m + 1`
fresh queries. -/
theorem mrun_log_take (m : ℕ) (v v' : ℕ → D) (hvv : ∀ j, j < m → v j = v' j) :
    ∀ (t : TOC Q D α) (log : List Q), WF t log.length →
      ((mrun v t log.length log).2).take (m + 1) = ((mrun v' t log.length log).2).take (m + 1)
  | ret _, _, _ => rfl
  | fresh q k, log, hwf => by
    simp only [mrun]
    by_cases hn : log.length < m
    · rw [hvv _ hn]
      have := mrun_log_take m v v' hvv (k (v' log.length)) (log ++ [q])
        (by simpa using hwf (v' log.length))
      simpa using this
    · -- the fresh query is at position `≥ m`: both logs start with `log ++ [q]`, of length `≥ m + 1`
      have h1 := mrun_prefix v (k (v log.length)) (log.length + 1) (log ++ [q])
      have h2 := mrun_prefix v' (k (v' log.length)) (log.length + 1) (log ++ [q])
      have hl : m + 1 ≤ (log ++ [q]).length := by simp; omega
      rw [take_of_prefix h1 hl, take_of_prefix h2 hl]
  | again p _ k, log, hwf => by
    simp only [mrun]
    obtain ⟨hp, hk⟩ := hwf
    by_cases hpm : p < m
    · rw [hvv p hpm]
      exact mrun_log_take m v v' hvv (k (v' p)) log (hk _)
    · have h1 := mrun_prefix v (k (v p)) log.length log
      have h2 := mrun_prefix v' (k (v' p)) log.length log
      have hl : m + 1 ≤ log.length := by omega
      rw [take_of_prefix h1 hl, take_of_prefix h2 hl]

end TOC

/-! ## Fixture: a leaf, a node, the verifier's re-query of the leaf, a branch-dependent point -/

open TOC

/-- Queries: `(tag, a, b)`; tag `0` a salted leaf, `1` a node, `2` a chain point. -/
abbrev TQ := ℕ × Bool × Bool

/-- The toy prover on a salt `s` and a coin bit `b`: leaf `(0, s, s)`; node `(1, leaf answer, true)`; the verifier
re-asks the leaf (re-query of point `0`) and checks its answer; then a chain point on the leaf's answer (`b`) or the
node's answer (`¬ b`). -/
def toyT (s b : Bool) : TOC TQ Bool Bool :=
  .fresh (0, s, s) fun a =>
  .fresh (1, a, true) fun n =>
  .again 0 (0, s, s) fun a' =>
  .fresh (2, if b then a' else n, b) fun c =>
  .ret (c && (a' == a))

theorem toyT_wf (s b : Bool) : WF (toyT s b) 0 := by
  simp [toyT, WF]

theorem toyT_honest (s b : Bool) (H : TQ → Bool) : Honest H (toyT s b) [] := by
  simp [toyT, Honest]

theorem toyT_rlog_length (s b : Bool) (H : TQ → Bool) : (rlog H (toyT s b)).length = 3 := by
  simp [toyT, rlog]

/-- The model run with the real answers is the real run, at every oracle. -/
theorem toyT_model_eq (s b : Bool) (H : TQ → Bool) :
    mrun (fun i => H ((rlog H (toyT s b)).getD i default)) (toyT s b) 0 [] = (run H (toyT s b), rlog H (toyT s b)) :=
  mrun_eq_run H (toyT s b) _ (fun _ _ => rfl) (toyT_honest s b H)

/-- Failure fixture: the re-query names point `1` (the node) while asking the leaf's query. It is not honest, and at the
oracle answering `true` on leaves only, the model run returns `false` where the real run returns `true`. -/
def toyBadT : TOC TQ Bool Bool :=
  .fresh (0, true, true) fun a =>
  .fresh (1, a, true) fun _ =>
  .again 1 (0, true, true) fun a' =>
  .ret (a' == a)

def toyLeafOracle (q : TQ) : Bool := decide (q.1 = 0)

theorem toyBadT_fails :
    ¬ Honest toyLeafOracle toyBadT [] ∧
      (mrun (fun i => toyLeafOracle ((rlog toyLeafOracle toyBadT).getD i default)) toyBadT 0 []).1
        ≠ run toyLeafOracle toyBadT := by
  refine ⟨?_, ?_⟩
  · simp [toyBadT, Honest, toyLeafOracle]
  · simp [toyBadT, mrun, run, rlog, toyLeafOracle]

/-- **Non-vacuity**: the toy tagged program is well formed and honest at every oracle, has three points (the re-query
is not a point), and its model run is its real run; the branch bit changes the third point's input. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Bool × Bool
  premises p := WF (toyT p.1 p.2) 0 ∧ ∀ H, Honest H (toyT p.1 p.2) []
  honestAccepts p := ∀ H : TQ → Bool, (rlog H (toyT p.1 p.2)).length = 3 ∧
    mrun (fun i => H ((rlog H (toyT p.1 p.2)).getD i default)) (toyT p.1 p.2) 0 []
      = (run H (toyT p.1 p.2), rlog H (toyT p.1 p.2))

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨(true, true), ⟨toyT_wf true true, toyT_honest true true⟩,
    fun H => ⟨toyT_rlog_length true true H, toyT_model_eq true true H⟩⟩

end ZK60.Lib.SegmentRun.JPrivacy.B1Tagged
