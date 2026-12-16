/-
Route (b1), D110: re-asking a whole computation by a list of positions (the verifier re-run's tagged twin).

The prover's re-run of its own verifier (`QLAuth.authOC`, `replayOC`, `verifyBaseOC`, the joint and block verifiers)
asks again queries the prover asked before: the transcript inputs and the leaves and paths of the opened columns. Its
tagged twin re-asks them by position. Here, generically: **`reaskL ps A`** tags the `i`-th query of `A` as a re-query
of point `ps[i]`; past the end of `ps` every query is fresh (a verifier's tail the prover never asked, e.g. a later
rung's BAT draws, stays a fresh point). The fresh/re-query split is by query index, fixed by the list's length, so it is
structural (no value comparison, record section 1.5).

* `reaskL_nil` (= `ofOC`), **`toOC_reaskL`** (forgetting the tags gives `A` back, so `run`, the log and the budget are
  `A`'s), `run_reaskL`, `alog_reaskL`, **`rlog_reaskL`** (the fresh points are `A`'s log past `|ps|`),
  `rlog_reaskL_of_le` (no fresh point when the list covers the log), `wf_reaskL`.
* **`ReaskOk H ps A log`**: every listed position names a fresh point of `log` that asked the same query as `A`'s
  query at that index; **`honest_reaskL`** (it makes the twin honest), `reaskOk_bind` (concatenated lists for a
  sequential composition, the first list exactly as long as the first part's log), `reaskOk_of_queries` (a list
  naming the log's entries of `A`'s queries).

Fixture: a prover asks `a`, `b`; the verifier re-runs `b`, `a`, then asks a fresh `c`: with the list `[1, 0]` the twin
is honest and adds one fresh point. Failure fixture: the list `[0, 1]` is not honest.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.B1TOCFresh

set_option autoImplicit false

namespace ZK60.Lib.SegmentRun.JPrivacy.B1Tagged.TOC

open ZK60

variable {Q D α β : Type}

/-! ## 1. The twin -/

/-- **Re-ask by positions**: the `i`-th query of `A` is a re-query of point `ps[i]`; past the list, fresh. -/
def reaskL : List ℕ → OC Q D α → TOC Q D α
  | _, .ret a => ret a
  | [], .ask q k => fresh q fun d => reaskL [] (k d)
  | p :: ps, .ask q k => again p q fun d => reaskL ps (k d)

theorem reaskL_nil : ∀ A : OC Q D α, reaskL [] A = ofOC A
  | .ret _ => rfl
  | .ask q k => by
    show fresh q (fun d => reaskL [] (k d)) = fresh q fun d => ofOC (k d)
    congr 1
    funext d
    exact reaskL_nil (k d)

theorem toOC_reaskL : ∀ (ps : List ℕ) (A : OC Q D α), toOC (reaskL ps A) = A
  | _, .ret _ => rfl
  | [], .ask q k => by
    rw [reaskL_nil]
    exact toOC_ofOC _
  | p :: ps, .ask q k => by
    show OC.ask q (fun d => toOC (reaskL ps (k d))) = OC.ask q k
    congr 1
    funext d
    exact toOC_reaskL ps (k d)

theorem run_reaskL (H : Q → D) (ps : List ℕ) (A : OC Q D α) : (reaskL ps A).run H = A.run H := by
  rw [← toOC_run, toOC_reaskL]

theorem alog_reaskL (H : Q → D) (ps : List ℕ) (A : OC Q D α) : alog H (reaskL ps A) = OC.queries H A := by
  rw [← toOC_queries, toOC_reaskL]

/-- **The fresh points of the twin** are `A`'s queries past the list. -/
theorem rlog_reaskL (H : Q → D) : ∀ (ps : List ℕ) (A : OC Q D α),
    rlog H (reaskL ps A) = (OC.queries H A).drop ps.length
  | ps, .ret _ => by simp [reaskL, rlog, OC.queries, OC.runLog]
  | [], .ask q k => by
    rw [reaskL_nil, rlog_ofOC]
    rfl
  | p :: ps, .ask q k => by
    show rlog H (reaskL ps (k (H q))) = _
    rw [rlog_reaskL H ps (k (H q)), OC.queries_ask, List.length_cons, List.drop_succ_cons]

/-- No fresh point when the list covers the log. -/
theorem rlog_reaskL_of_le (H : Q → D) (ps : List ℕ) (A : OC Q D α) (h : (OC.queries H A).length ≤ ps.length) :
    rlog H (reaskL ps A) = [] := by
  rw [rlog_reaskL, List.drop_eq_nil_of_le h]

/-- Well formed when every listed position names an earlier point. -/
theorem wf_reaskL : ∀ (ps : List ℕ) (A : OC Q D α) (n : ℕ), (∀ p ∈ ps, p < n) → WF (reaskL ps A) n
  | _, .ret _, _, _ => trivial
  | [], .ask q k, n, _ => by
    rw [reaskL_nil]
    exact wf_ofOC _ n
  | p :: ps, .ask q k, n, h => ⟨h p (by simp), fun d => wf_reaskL ps (k d) n fun x hx => h x (by simp [hx])⟩

/-! ## 2. Honesty -/

/-- **The listed positions name the right fresh points**: for every index covered by both the list and `A`'s log,
the named point is in `log` and asked `A`'s query at that index. -/
def ReaskOk [Inhabited Q] (H : Q → D) (ps : List ℕ) (A : OC Q D α) (log : List Q) : Prop :=
  ∀ i (hi : i < ps.length), i < (OC.queries H A).length →
    ps[i] < log.length ∧ log.getD ps[i] default = (OC.queries H A).getD i default

/-- **The twin is honest** when the listed positions name the right fresh points. -/
theorem honest_reaskL [Inhabited Q] (H : Q → D) : ∀ (ps : List ℕ) (A : OC Q D α) (log : List Q),
    ReaskOk H ps A log → Honest H (reaskL ps A) log
  | _, .ret _, _, _ => trivial
  | [], .ask q k, log, _ => by
    rw [reaskL_nil]
    exact honest_ofOC H _ log
  | p :: ps, .ask q k, log, h => by
    have h0 := h 0 (by simp) (by simp [OC.queries_ask])
    simp only [List.getElem_cons_zero, OC.queries_ask, List.getD_cons_zero] at h0
    refine ⟨h0.1, h0.2, honest_reaskL H ps (k (H q)) log fun i hi hiA => ?_⟩
    have := h (i + 1) (by simp; omega) (by rw [OC.queries_ask, List.length_cons]; omega)
    simpa [OC.queries_ask] using this

/-- **Sequential composition**: concatenated lists, the first exactly as long as the first part's log. -/
theorem reaskOk_bind [Inhabited Q] (H : Q → D) (A : OC Q D α) (k : α → OC Q D β) (ps₁ ps₂ : List ℕ)
    (log : List Q) (hlen : ps₁.length = (OC.queries H A).length) (h₁ : ReaskOk H ps₁ A log)
    (h₂ : ReaskOk H ps₂ (k (A.run H)) log) : ReaskOk H (ps₁ ++ ps₂) (A.bind k) log := by
  intro i hi hiA
  rw [OC.queries_bind] at hiA ⊢
  by_cases hi1 : i < ps₁.length
  · have h := h₁ i hi1 (by omega)
    rw [List.getElem_append_left hi1]
    refine ⟨h.1, ?_⟩
    rw [h.2, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]
  · have hi2 : i - ps₁.length < ps₂.length := by rw [List.length_append] at hi; omega
    have h := h₂ (i - ps₁.length) hi2 (by rw [List.length_append] at hiA; omega)
    rw [List.getElem_append_right (by omega)]
    refine ⟨h.1, ?_⟩
    rw [h.2, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by omega), hlen]

/-- A list naming, entry by entry, positions of `log` holding `A`'s queries. -/
theorem reaskOk_of_queries [Inhabited Q] (H : Q → D) (ps : List ℕ) (A : OC Q D α) (log : List Q)
    (h : ∀ i (hi : i < ps.length), i < (OC.queries H A).length →
      ps[i] < log.length ∧ log[ps[i]]? = (OC.queries H A)[i]?) : ReaskOk H ps A log := by
  intro i hi hiA
  obtain ⟨h1, h2⟩ := h i hi hiA
  refine ⟨h1, ?_⟩
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, h2]

/-- A list for no query is always fine. -/
theorem reaskOk_nil [Inhabited Q] (H : Q → D) (A : OC Q D α) (log : List Q) : ReaskOk H [] A log :=
  fun _ hi _ => absurd hi (Nat.not_lt_zero _)

/-- A computation that asks nothing at `H` is fine with any list. -/
theorem reaskOk_of_queries_nil [Inhabited Q] (H : Q → D) (ps : List ℕ) (A : OC Q D α) (log : List Q)
    (h : OC.queries H A = []) : ReaskOk H ps A log := by
  intro i _ hiA
  rw [h] at hiA
  exact absurd hiA (Nat.not_lt_zero _)

/-- **Model run of the twin**: on an honest twin, the model with the real answers gives `A`'s result. -/
theorem mrun_reaskL_eq [Inhabited Q] (H : Q → D) (ps : List ℕ) (A : OC Q D α) (log : List Q) (v : ℕ → D)
    (hv : ∀ i, i < log.length + ((OC.queries H A).drop ps.length).length →
      v i = H ((log ++ (OC.queries H A).drop ps.length).getD i default))
    (hok : ReaskOk H ps A log) :
    mrun v (reaskL ps A) log.length log = (A.run H, log ++ (OC.queries H A).drop ps.length) := by
  have h := mrun_eq_run_gen H (reaskL ps A) log v (by rw [rlog_reaskL]; exact hv) (honest_reaskL H ps A log hok)
  rw [h, run_reaskL, rlog_reaskL]

end ZK60.Lib.SegmentRun.JPrivacy.B1Tagged.TOC

/-! ## 3. Fixture and failure fixture -/

namespace ZK60.Lib.SegmentRun.JPrivacy.B1TOCReask

open ZK60.Lib (NonVacuitySpec NonVacuityWitness)
open ZK60.Lib.SegmentRun.JPrivacy.B1Tagged
open ZK60.Lib.SegmentRun.JPrivacy.B1Tagged.TOC

/-- The verifier re-run: re-asks `(1, …)` and `(0, …)`, then a fresh `(2, …)`. -/
def toyV : ZK60.OC TQ Bool Bool :=
  .ask (1, true, true) fun b => .ask (0, true, true) fun a => .ask (2, a, b) fun c => .ret c

/-- The prover asked `(0, …)` then `(1, …)`; the verifier's twin follows with the list `ps`. -/
def toyP (ps : List ℕ) : TOC TQ Bool Bool :=
  ofOC (.ask (0, true, true) fun _ => .ask (1, true, true) fun _ => .ret ()) |>.bindC 0 fun _ _ => reaskL ps toyV

theorem toyP_honest (H : TQ → Bool) : Honest H (toyP [1, 0]) [] := by
  simp [toyP, toyV, ofOC, bindC, reaskL, Honest]

theorem toyP_wf : WF (toyP [1, 0]) 0 := by
  simp [toyP, toyV, ofOC, bindC, reaskL, WF]

theorem toyP_count (H : TQ → Bool) : (rlog H (toyP [1, 0])).length = 3 := by
  simp [toyP, toyV, ofOC, bindC, reaskL, rlog]

/-- **Failure fixture**: the list `[0, 1]` names the points in the wrong order: not honest. -/
theorem toyP_wrong (H : TQ → Bool) : ¬ Honest H (toyP [0, 1]) [] := by
  simp [toyP, toyV, ofOC, bindC, reaskL, Honest]

/-- **Non-vacuity**: a prover's two points and its verifier re-run re-asking them by the list `[1, 0]`, then one
fresh point: well formed, honest at every oracle, three fresh points; the failure control: the list `[0, 1]` is not
honest. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := List ℕ
  premises ps := ps = [1, 0] ∧ WF (toyP ps) 0
  honestAccepts ps := ∀ H : TQ → Bool, Honest H (toyP ps) [] ∧ (rlog H (toyP ps)).length = 3 ∧
    ¬ Honest H (toyP [0, 1]) []

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨[1, 0], ⟨rfl, toyP_wf⟩, fun H => ⟨toyP_honest H, toyP_count H, toyP_wrong H⟩⟩

end ZK60.Lib.SegmentRun.JPrivacy.B1TOCReask
