/-
Route (b1), D110: the generic layer of the tagged query program (step 2 of the (b1) plan): the forgetful map to oracle
computations, a bind that threads the fresh-point count, refusal-free total binds, and positions.

`B1Tagged.TOC` tags each query `fresh` (a new model point) or `again p` (a re-query of the `p`-th fresh point). This
file supplies what the tagged twin of the prover's query-log program (`pOC`) is built from:
* **`TOC.toOC`** (forget the tags): `toOC_run` (the same result at every oracle), `toOC_queries` (its log is the
  tagged program's log of ALL queries `alog`), `rlog_sublist` (the fresh queries are a sublist of all queries) and
  `rlog_length_le` (a query budget of the untagged program bounds the number of fresh points).
* **`TOC.bindC t c k`**: sequential composition where the continuation receives the fresh-point count at its start
  (`c` plus the fresh points of `t` on the path taken), so a sub-program can name the absolute position of a point
  committed earlier in its `again` tags. `run_bindC`, `rlog_bindC`, `alog_bindC`, `rlog_bindC_pos` (the `j`-th fresh
  point of the continuation sits at `|rlog t| + j`), `bounded_bindC`, **`honest_bindC`** (honesty splits along the
  real run), **`mrun_bindC`** (the model run splits the same way, with the count read off the model's own log),
  `WFC` and `wf_bindC` (well-formedness through a bind).
* **Refusal-free total binds** `tobind` (`Option`) and `tebind` (`Except`): after a refusal they still run the
  continuation (at a public default value) and return the refusal. `tobind_run` / `tebind_run`: the same result as
  the stopping binds `QLBase.obind` / `QLBase.ebind` (`toOC_tobind_run`); `tobind_bounded` / `tebind_bounded`: the same
  budget `a + b`; **`rlog_tobind`** / `rlog_tebind`: the fresh points are the first part's followed by the
  continuation's on EVERY path, refused or not (no point's index depends on a refusal decision).

Fixture: a one-leaf commit followed by a continuation that re-queries the leaf by its position and adds one fresh
point; honest and well formed; under the total bind it has two fresh points at an accepting AND at a refusing oracle,
and its model run with the real answers is the real run. Failure fixture: the stopping bind has one fresh point when
it refuses and two when it accepts (`toyStop_counts_differ`), the reason for the total binds.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.B1Tagged
import ZK60Formal.Lib.SegmentRun.JPrivacy.QLBase

set_option autoImplicit false

namespace ZK60.Lib.SegmentRun.JPrivacy.B1Tagged.TOC

open ZK60
open ZK60.Lib.SegmentRun.JPrivacy.QLBase (obind ebind obind_run ebind_run)

variable {Q D α β : Type}

/-! ## 1. Forgetting the tags -/

/-- **The untagged oracle computation**: every query, fresh or a re-query, is one `ask`. -/
def toOC : TOC Q D α → OC Q D α
  | ret a => .ret a
  | fresh q k => .ask q fun d => toOC (k d)
  | again _ q k => .ask q fun d => toOC (k d)

/-- All queries of the real run, fresh and re-queries, in order. -/
def alog (H : Q → D) : TOC Q D α → List Q
  | ret _ => []
  | fresh q k => q :: alog H (k (H q))
  | again _ q k => q :: alog H (k (H q))

theorem toOC_run (H : Q → D) : ∀ t : TOC Q D α, (toOC t).run H = t.run H
  | ret _ => rfl
  | fresh q k => toOC_run H (k (H q))
  | again _ q k => toOC_run H (k (H q))

theorem toOC_queries (H : Q → D) : ∀ t : TOC Q D α, OC.queries H (toOC t) = alog H t
  | ret _ => rfl
  | fresh q k => by
    show OC.queries H (.ask q fun d => toOC (k d)) = q :: alog H (k (H q))
    rw [OC.queries_ask, toOC_queries H (k (H q))]
  | again _ q k => by
    show OC.queries H (.ask q fun d => toOC (k d)) = q :: alog H (k (H q))
    rw [OC.queries_ask, toOC_queries H (k (H q))]

/-- The fresh queries are a sublist of all queries. -/
theorem rlog_sublist (H : Q → D) : ∀ t : TOC Q D α, (rlog H t).Sublist (alog H t)
  | ret _ => List.Sublist.slnil
  | fresh q k => (rlog_sublist H (k (H q))).cons_cons q
  | again _ q k => (rlog_sublist H (k (H q))).cons q

/-- **A query budget of the untagged program bounds the number of fresh points.** -/
theorem rlog_length_le (H : Q → D) (t : TOC Q D α) {n : ℕ} (hb : (toOC t).Bounded n) :
    (rlog H t).length ≤ n :=
  (rlog_sublist H t).length_le.trans (by
    rw [← toOC_queries H t]
    exact OC.length_queries_le H (toOC t) n hb)

/-! ## 2. A bind that threads the fresh-point count -/

/-- **Sequential composition with the count**: the continuation receives the fresh-point count at its start (`c` plus
the fresh points of `t` on the path taken). -/
def bindC : TOC Q D α → ℕ → (α → ℕ → TOC Q D β) → TOC Q D β
  | ret a, c, k => k a c
  | fresh q k', c, k => fresh q fun d => bindC (k' d) (c + 1) k
  | again p q k', c, k => again p q fun d => bindC (k' d) c k

theorem run_bindC (H : Q → D) :
    ∀ (t : TOC Q D α) (c : ℕ) (k : α → ℕ → TOC Q D β),
      (bindC t c k).run H = (k (t.run H) (c + (rlog H t).length)).run H
  | ret _, _, _ => rfl
  | fresh q k', c, k => by
    show (bindC (k' (H q)) (c + 1) k).run H = _
    rw [run_bindC H (k' (H q)) (c + 1) k]
    simp only [run, rlog, List.length_cons]
    rw [Nat.add_assoc, Nat.add_comm 1]
  | again _ q k', c, k => run_bindC H (k' (H q)) c k

theorem rlog_bindC (H : Q → D) :
    ∀ (t : TOC Q D α) (c : ℕ) (k : α → ℕ → TOC Q D β),
      rlog H (bindC t c k) = rlog H t ++ rlog H (k (t.run H) (c + (rlog H t).length))
  | ret _, _, _ => rfl
  | fresh q k', c, k => by
    show q :: rlog H (bindC (k' (H q)) (c + 1) k) = _
    rw [rlog_bindC H (k' (H q)) (c + 1) k]
    simp only [run, rlog, List.length_cons, List.cons_append]
    rw [Nat.add_assoc, Nat.add_comm 1]
  | again _ q k', c, k => rlog_bindC H (k' (H q)) c k

theorem alog_bindC (H : Q → D) :
    ∀ (t : TOC Q D α) (c : ℕ) (k : α → ℕ → TOC Q D β),
      alog H (bindC t c k) = alog H t ++ alog H (k (t.run H) (c + (rlog H t).length))
  | ret _, _, _ => rfl
  | fresh q k', c, k => by
    show q :: alog H (bindC (k' (H q)) (c + 1) k) = _
    rw [alog_bindC H (k' (H q)) (c + 1) k]
    simp only [run, rlog, alog, List.length_cons, List.cons_append]
    rw [Nat.add_assoc, Nat.add_comm 1]
  | again _ q k', c, k => by
    show q :: alog H (bindC (k' (H q)) c k) = _
    rw [alog_bindC H (k' (H q)) c k]
    rfl

/-- **Positions**: the `j`-th fresh point of the continuation is the `(|rlog t| + j)`-th fresh point of the bind. -/
theorem rlog_bindC_pos (H : Q → D) (t : TOC Q D α) (c : ℕ) (k : α → ℕ → TOC Q D β) (j : ℕ) :
    (rlog H (bindC t c k))[(rlog H t).length + j]? = (rlog H (k (t.run H) (c + (rlog H t).length)))[j]? := by
  rw [rlog_bindC, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]

/-- The budgets of a bind add up. -/
theorem bounded_bindC :
    ∀ (t : TOC Q D α) (c : ℕ) (k : α → ℕ → TOC Q D β) {a b : ℕ},
      (toOC t).Bounded a → (∀ x m, (toOC (k x m)).Bounded b) → (toOC (bindC t c k)).Bounded (a + b)
  | ret x, c, k, a, b, _, hk => (hk x c).mono (by omega)
  | fresh q k', c, k, a, b, ht, hk => by
    cases a with
    | zero => exact absurd ht (by simp [toOC, OC.Bounded])
    | succ a =>
      rw [show a + 1 + b = (a + b) + 1 by omega]
      exact fun d => bounded_bindC (k' d) (c + 1) k (ht d) hk
  | again p q k', c, k, a, b, ht, hk => by
    cases a with
    | zero => exact absurd ht (by simp [toOC, OC.Bounded])
    | succ a =>
      rw [show a + 1 + b = (a + b) + 1 by omega]
      exact fun d => bounded_bindC (k' d) c k (ht d) hk

/-- **Honesty splits along the real run.** -/
theorem honest_bindC [Inhabited Q] (H : Q → D) :
    ∀ (t : TOC Q D α) (c : ℕ) (k : α → ℕ → TOC Q D β) (log : List Q),
      Honest H (bindC t c k) log ↔
        Honest H t log ∧ Honest H (k (t.run H) (c + (rlog H t).length)) (log ++ rlog H t)
  | ret _, _, _, _ => by simp [bindC, Honest, run, rlog]
  | fresh q k', c, k, log => by
    show Honest H (bindC (k' (H q)) (c + 1) k) (log ++ [q]) ↔ _
    rw [honest_bindC H (k' (H q)) (c + 1) k (log ++ [q])]
    simp only [Honest, run, rlog, List.length_cons, List.append_assoc, List.singleton_append]
    rw [Nat.add_assoc, Nat.add_comm 1]
  | again p q k', c, k, log => by
    show (p < log.length ∧ log.getD p default = q ∧ Honest H (bindC (k' (H q)) c k) log) ↔ _
    rw [honest_bindC H (k' (H q)) c k log]
    simp only [Honest, run, rlog, and_assoc]

/-- **The model run splits the same way**; the continuation's count is read off the model's own log. -/
theorem mrun_bindC (v : ℕ → D) :
    ∀ (t : TOC Q D α) (c n : ℕ) (k : α → ℕ → TOC Q D β) (log : List Q),
      mrun v (bindC t c k) n log =
        mrun v (k (mrun v t n log).1 (c + ((mrun v t n log).2.length - log.length)))
          (n + ((mrun v t n log).2.length - log.length)) (mrun v t n log).2
  | ret a, c, n, k, log => by simp [bindC, mrun]
  | fresh q k', c, n, k, log => by
    show mrun v (bindC (k' (v n)) (c + 1) k) (n + 1) (log ++ [q]) = _
    rw [mrun_bindC v (k' (v n)) (c + 1) (n + 1) k (log ++ [q])]
    have hl := (mrun_prefix v (k' (v n)) (n + 1) (log ++ [q])).length_le
    simp only [List.length_append, List.length_singleton] at hl
    simp only [mrun, List.length_append, List.length_singleton]
    rw [show c + 1 + ((mrun v (k' (v n)) (n + 1) (log ++ [q])).2.length - (log.length + 1))
        = c + ((mrun v (k' (v n)) (n + 1) (log ++ [q])).2.length - log.length) by omega,
      show n + 1 + ((mrun v (k' (v n)) (n + 1) (log ++ [q])).2.length - (log.length + 1))
        = n + ((mrun v (k' (v n)) (n + 1) (log ++ [q])).2.length - log.length) by omega]
  | again p q k', c, n, k, log => by
    show mrun v (bindC (k' (v p)) c k) n log = _
    rw [mrun_bindC v (k' (v p)) c n k log]
    rfl

/-- Well-formedness with a condition at every return (`P a m`: the value and the fresh count there). -/
def WFC (P : α → ℕ → Prop) : TOC Q D α → ℕ → Prop
  | ret a, n => P a n
  | fresh _ k, n => ∀ d, WFC P (k d) (n + 1)
  | again p _ k, n => p < n ∧ ∀ d, WFC P (k d) n

theorem wf_bindC :
    ∀ (t : TOC Q D α) (n : ℕ) (k : α → ℕ → TOC Q D β),
      WFC (fun a m => WF (k a m) m) t n → WF (bindC t n k) n
  | ret _, _, _, h => h
  | fresh _ k', n, k, h => fun d => wf_bindC (k' d) (n + 1) k (h d)
  | again _ _ k', n, k, h => ⟨h.1, fun d => wf_bindC (k' d) n k (h.2 d)⟩

theorem wfc_of_wf : ∀ (t : TOC Q D α) (n : ℕ), WF t n → WFC (fun _ _ => True) t n
  | ret _, _, _ => trivial
  | fresh _ k, n, h => fun d => wfc_of_wf (k d) (n + 1) (h d)
  | again _ _ k, n, h => ⟨h.1, fun d => wfc_of_wf (k d) n (h.2 d)⟩

/-! ## 3. Refusal-free total binds -/

/-- **Total `Option` bind**: on `none` it still runs the continuation at the default `dflt` and returns `none`. -/
def tobind (A : TOC Q D (Option α)) (c : ℕ) (dflt : α) (k : α → ℕ → TOC Q D (Option β)) : TOC Q D (Option β) :=
  bindC A c fun o m => match o with
    | none => bindC (k dflt m) m fun _ _ => ret none
    | some a => k a m

/-- **Total `Except` bind**: on `.error e` it still runs the continuation at `dflt` and returns `.error e`. -/
def tebind {ε : Type} (A : TOC Q D (Except ε α)) (c : ℕ) (dflt : α) (k : α → ℕ → TOC Q D (Except ε β)) :
    TOC Q D (Except ε β) :=
  bindC A c fun e m => match e with
    | .error x => bindC (k dflt m) m fun _ _ => ret (.error x)
    | .ok a => k a m

theorem tobind_run (H : Q → D) (A : TOC Q D (Option α)) (c : ℕ) (dflt : α) (k : α → ℕ → TOC Q D (Option β)) :
    (tobind A c dflt k).run H = (A.run H).bind fun a => (k a (c + (rlog H A).length)).run H := by
  unfold tobind
  rw [run_bindC]
  cases A.run H with
  | none => simp only [run_bindC, run, Option.bind_none]
  | some a => rfl

theorem tebind_run {ε : Type} (H : Q → D) (A : TOC Q D (Except ε α)) (c : ℕ) (dflt : α)
    (k : α → ℕ → TOC Q D (Except ε β)) :
    (tebind A c dflt k).run H = (A.run H).bind fun a => (k a (c + (rlog H A).length)).run H := by
  unfold tebind
  rw [run_bindC]
  cases A.run H with
  | error x => simp only [run_bindC, run]; rfl
  | ok a => rfl

/-- **The total bind runs to the stopping bind's result** (`QLBase.obind`), with the continuation at the count. -/
theorem toOC_tobind_run (H : Q → D) (A : TOC Q D (Option α)) (c : ℕ) (dflt : α)
    (k : α → ℕ → TOC Q D (Option β)) :
    (toOC (tobind A c dflt k)).run H =
      (obind (toOC A) fun a => toOC (k a (c + (rlog H A).length))).run H := by
  rw [toOC_run, tobind_run, obind_run, toOC_run]
  simp only [toOC_run]

theorem toOC_tebind_run {ε : Type} (H : Q → D) (A : TOC Q D (Except ε α)) (c : ℕ) (dflt : α)
    (k : α → ℕ → TOC Q D (Except ε β)) :
    (toOC (tebind A c dflt k)).run H =
      (ebind (toOC A) fun a => toOC (k a (c + (rlog H A).length))).run H := by
  rw [toOC_run, tebind_run, ebind_run, toOC_run]
  simp only [toOC_run]

theorem tobind_bounded (A : TOC Q D (Option α)) (c : ℕ) (dflt : α) (k : α → ℕ → TOC Q D (Option β))
    {a b : ℕ} (hA : (toOC A).Bounded a) (hk : ∀ x m, (toOC (k x m)).Bounded b) :
    (toOC (tobind A c dflt k)).Bounded (a + b) :=
  bounded_bindC A c _ hA fun o m => by
    rcases o with _ | x
    · have := bounded_bindC (k dflt m) m (fun _ _ => (ret none : TOC Q D (Option β))) (hk dflt m)
        (b := 0) (fun _ _ => trivial)
      simpa using this
    · exact hk x m

theorem tebind_bounded {ε : Type} (A : TOC Q D (Except ε α)) (c : ℕ) (dflt : α)
    (k : α → ℕ → TOC Q D (Except ε β)) {a b : ℕ} (hA : (toOC A).Bounded a)
    (hk : ∀ x m, (toOC (k x m)).Bounded b) : (toOC (tebind A c dflt k)).Bounded (a + b) :=
  bounded_bindC A c _ hA fun e m => by
    rcases e with x | x
    · have := bounded_bindC (k dflt m) m (fun _ _ => (ret (.error x) : TOC Q D (Except ε β))) (hk dflt m)
        (b := 0) (fun _ _ => trivial)
      simpa using this
    · exact hk x m

/-- **Refusal-free**: on every path, the fresh points of the total bind are the first part's followed by the
continuation's, at the returned value or at the default after a refusal. -/
theorem rlog_tobind (H : Q → D) (A : TOC Q D (Option α)) (c : ℕ) (dflt : α) (k : α → ℕ → TOC Q D (Option β)) :
    rlog H (tobind A c dflt k) =
      rlog H A ++ rlog H (k ((A.run H).getD dflt) (c + (rlog H A).length)) := by
  unfold tobind
  rw [rlog_bindC]
  cases A.run H with
  | none => simp only [rlog_bindC, rlog, List.append_nil, Option.getD_none]
  | some a => rfl

theorem rlog_tebind {ε : Type} (H : Q → D) (A : TOC Q D (Except ε α)) (c : ℕ) (dflt : α)
    (k : α → ℕ → TOC Q D (Except ε β)) :
    rlog H (tebind A c dflt k) =
      rlog H A ++ rlog H (k (match A.run H with | .ok a => a | .error _ => dflt) (c + (rlog H A).length)) := by
  unfold tebind
  rw [rlog_bindC]
  cases A.run H with
  | error x => simp only [rlog_bindC, rlog, List.append_nil]
  | ok a => rfl

end ZK60.Lib.SegmentRun.JPrivacy.B1Tagged.TOC

/-! ## 4. Fixture and failure fixture -/

namespace ZK60.Lib.SegmentRun.JPrivacy.B1TOC

open ZK60.Lib (NonVacuitySpec NonVacuityWitness)
open ZK60.Lib.SegmentRun.JPrivacy.B1Tagged
open ZK60.Lib.SegmentRun.JPrivacy.B1Tagged.TOC

/-- A one-leaf commit `(0, s, s)` that refuses when the leaf's answer is `false`, returning its position `c`. -/
def toyCommit (s : Bool) (c : ℕ) : TOC TQ Bool (Option ℕ) :=
  .fresh (0, s, s) fun a => .ret (if a then some c else none)

/-- The continuation: re-query the leaf by its position `p`, then one fresh chain point on its answer. -/
def toyCont (s : Bool) (p : ℕ) (_ : ℕ) : TOC TQ Bool (Option Bool) :=
  .again p (0, s, s) fun a => .fresh (2, a, s) fun x => .ret (some x)

/-- The total program: commit, then the continuation (run at the default position `0` after a refusal). -/
def toyTotal (s : Bool) : TOC TQ Bool (Option Bool) := tobind (toyCommit s 0) 0 0 (toyCont s)

/-- The stopping program (the failure fixture's shape): nothing after a refusal. -/
def toyStop (s : Bool) : TOC TQ Bool (Option Bool) :=
  bindC (toyCommit s 0) 0 fun o m => match o with
    | none => .ret none
    | some p => toyCont s p m

/-- Oracles accepting / refusing the leaf. -/
def toyAccept (_ : TQ) : Bool := true
def toyRefuse (q : TQ) : Bool := decide (q.1 ≠ 0)

theorem toyTotal_wf (s : Bool) : WF (toyTotal s) 0 := by
  simp [toyTotal, tobind, toyCommit, toyCont, bindC, WF]

theorem toyTotal_honest (s : Bool) (H : TQ → Bool) : Honest H (toyTotal s) [] := by
  simp only [toyTotal, tobind, toyCommit, bindC]
  cases h : H (0, s, s) <;> simp [bindC, toyCont, Honest, h]

/-- **Refusal-free**: two fresh points at the accepting and at the refusing oracle. -/
theorem toyTotal_counts (s : Bool) :
    (rlog toyAccept (toyTotal s)).length = 2 ∧ (rlog toyRefuse (toyTotal s)).length = 2 := by
  simp [toyTotal, tobind, toyCommit, toyCont, bindC, rlog, toyAccept, toyRefuse]

/-- The model run with the real answers is the real run, at both oracles. -/
theorem toyTotal_model_eq (s : Bool) (H : TQ → Bool) :
    mrun (fun i => H ((rlog H (toyTotal s)).getD i default)) (toyTotal s) 0 []
      = (run H (toyTotal s), rlog H (toyTotal s)) :=
  mrun_eq_run H (toyTotal s) _ (fun _ _ => rfl) (toyTotal_honest s H)

/-- **Failure fixture**: the stopping bind has one fresh point when it refuses and two when it accepts, so a point's
kind would depend on the refusal decision. -/
theorem toyStop_counts_differ (s : Bool) :
    (rlog toyAccept (toyStop s)).length = 2 ∧ (rlog toyRefuse (toyStop s)).length = 1 := by
  simp [toyStop, toyCommit, toyCont, bindC, rlog, toyAccept, toyRefuse]

/-- Both programs return the same result (the total bind refuses where the stopping bind does). -/
theorem toy_runs_agree (s : Bool) (H : TQ → Bool) : run H (toyTotal s) = run H (toyStop s) := by
  simp only [toyTotal, toyStop, tobind, toyCommit, bindC]
  cases h : H (0, s, s) <;> simp [bindC, run, toyCont, h]

/-- **Non-vacuity**: the tagged commit-then-re-query program under the total bind is well formed and honest at every
oracle, has two fresh points at an accepting and at a refusing oracle, runs to the stopping bind's result, and its
model run is its real run; the failure control: the stopping bind's point count depends on the refusal (`1` vs `2`). -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Bool
  premises s := WF (toyTotal s) 0 ∧ ∀ H, Honest H (toyTotal s) []
  honestAccepts s :=
    ((rlog toyAccept (toyTotal s)).length = 2 ∧ (rlog toyRefuse (toyTotal s)).length = 2) ∧
      (∀ H : TQ → Bool, run H (toyTotal s) = run H (toyStop s) ∧
        mrun (fun i => H ((rlog H (toyTotal s)).getD i default)) (toyTotal s) 0 []
          = (run H (toyTotal s), rlog H (toyTotal s))) ∧
      (rlog toyAccept (toyStop s)).length ≠ (rlog toyRefuse (toyStop s)).length

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨true, ⟨toyTotal_wf true, toyTotal_honest true⟩,
    ⟨toyTotal_counts true, fun H => ⟨toy_runs_agree true H, toyTotal_model_eq true H⟩, by
      rw [(toyStop_counts_differ true).1, (toyStop_counts_differ true).2]; decide⟩⟩

end ZK60.Lib.SegmentRun.JPrivacy.B1TOC
