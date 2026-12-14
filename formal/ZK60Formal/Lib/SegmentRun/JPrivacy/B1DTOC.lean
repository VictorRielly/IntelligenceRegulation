/-
Route (b1), D110: structurally tagged query programs with direct-oracle public dependency queries (`DTOC`).

Extends `B1Tagged.TOC` (`ret | fresh | again`) with one constructor `dep q k` for public constant-prefix queries
(e.g. `clsStart`, `jcBindBlockOC`, `jcContextOC`, `jcFirstT0OC`, `bindJOC`) answered directly by `H q` rather than
consumed from the programmed answer vector `v`.

* `ofTOC`: lifts every existing `TOC` program unchanged (`rlog`, `run`, `Honest`, `mrun` preserved identically, with
  empty `dep` log);
* `markHeadDep n A`: marks the first `n` queries of an `OC` computation as `dep` and the remainder as `fresh`
  (`toOC_markHeadDep`, `rlog_markHeadDep`, `dlog_markHeadDep`);
* `mrun H v t n log` and `mdlog H v t n`: model execution and its dependency-query log;
* **`mrun_eq_run`**: on an honest `DTOC`, `mrun H v t 0 [] = (run H t, rlog H t)` at real answers;
* **`mrun_log_take`**: causality (the first `m + 1` fresh queries depend only on `v` below `m`);
* **`mrun_congr_H`**: oracle separation (if `H` and `H'` agree on `mdlog H v t n`, both `mrun` and `mdlog` agree).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): a length-2 `dep` chain followed by a `fresh` query and an `again 0`
re-query is honest, yields `mrun = (run, rlog)`, records both `dep` queries in `mdlog`, and satisfies `mrun_congr_H`;
failure control: a mis-indexed `again 1` is not honest and disagrees with `run`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.B1TOCBase

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000

namespace ZK60.Lib.SegmentRun.JPrivacy.B1DTOC

open ZK60.Lib (NonVacuitySpec NonVacuityWitness)
open ZK60.Lib.SegmentRun.JPrivacy.B1Tagged (TOC)

/-- **A query program with direct-oracle `dep` queries alongside `fresh` and `again` tags.** -/
inductive DTOC (Q D α : Type) : Type where
  | ret : α → DTOC Q D α
  | dep : Q → (D → DTOC Q D α) → DTOC Q D α
  | fresh : Q → (D → DTOC Q D α) → DTOC Q D α
  | again : ℕ → Q → (D → DTOC Q D α) → DTOC Q D α

namespace DTOC

variable {Q D α β : Type}

/-- Forget tags to a plain `OC`. -/
def toOC : DTOC Q D α → OC Q D α
  | ret a => .ret a
  | dep q k => .ask q fun d => toOC (k d)
  | fresh q k => .ask q fun d => toOC (k d)
  | again _ q k => .ask q fun d => toOC (k d)

/-- The real run: every query goes to the oracle. -/
def run (H : Q → D) : DTOC Q D α → α
  | ret a => a
  | dep q k => run H (k (H q))
  | fresh q k => run H (k (H q))
  | again _ q k => run H (k (H q))

/-- The fresh queries of the real run (`dep` and `again` are excluded). -/
def rlog (H : Q → D) : DTOC Q D α → List Q
  | ret _ => []
  | dep q k => rlog H (k (H q))
  | fresh q k => q :: rlog H (k (H q))
  | again _ q k => rlog H (k (H q))

/-- The direct-oracle `dep` queries of the real run. -/
def dlog (H : Q → D) : DTOC Q D α → List Q
  | ret _ => []
  | dep q k => q :: dlog H (k (H q))
  | fresh q k => dlog H (k (H q))
  | again _ q k => dlog H (k (H q))

/-- The model run: `dep q` is answered by `H q`, the `n`-th `fresh q` by `v n`, `again p` by `v p`. -/
def mrun (H : Q → D) (v : ℕ → D) : DTOC Q D α → ℕ → List Q → α × List Q
  | ret a, _, log => (a, log)
  | dep q k, n, log => mrun H v (k (H q)) n log
  | fresh q k, n, log => mrun H v (k (v n)) (n + 1) (log ++ [q])
  | again p _ k, n, log => mrun H v (k (v p)) n log

/-- The `dep` queries read during `mrun H v`. -/
def mdlog (H : Q → D) (v : ℕ → D) : DTOC Q D α → ℕ → List Q
  | ret _, _ => []
  | dep q k, n => q :: mdlog H v (k (H q)) n
  | fresh _ k, n => mdlog H v (k (v n)) (n + 1)
  | again p _ k, n => mdlog H v (k (v p)) n

/-- Structural well-formedness: every `again p` names an earlier fresh point. -/
def WF : DTOC Q D α → ℕ → Prop
  | ret _, _ => True
  | dep _ k, n => ∀ d, WF (k d) n
  | fresh _ k, n => ∀ d, WF (k d) (n + 1)
  | again p _ k, n => p < n ∧ ∀ d, WF (k d) n

/-- Honesty along the real run: every `again p q` asks the `p`-th fresh query. -/
def Honest [Inhabited Q] (H : Q → D) : DTOC Q D α → List Q → Prop
  | ret _, _ => True
  | dep q k, log => Honest H (k (H q)) log
  | fresh q k, log => Honest H (k (H q)) (log ++ [q])
  | again p q k, log => p < log.length ∧ log.getD p default = q ∧ Honest H (k (H q)) log

theorem run_eq_toOC (H : Q → D) : ∀ t : DTOC Q D α, t.run H = (t.toOC).run H
  | ret _ => rfl
  | dep q k => run_eq_toOC H (k (H q))
  | fresh q k => run_eq_toOC H (k (H q))
  | again _ q k => run_eq_toOC H (k (H q))

/-! ## 1. Lifting `TOC`, `OC`, and head-`dep` marking -/

/-- Lift an existing `TOC` unchanged (no `dep` queries). -/
def ofTOC : TOC Q D α → DTOC Q D α
  | .ret a => ret a
  | .fresh q k => fresh q fun d => ofTOC (k d)
  | .again p q k => again p q fun d => ofTOC (k d)

theorem toOC_ofTOC : ∀ t : TOC Q D α, (ofTOC t).toOC = t.toOC
  | .ret _ => rfl
  | .fresh q k => by
      show OC.ask q (fun d => (ofTOC (k d)).toOC) = OC.ask q (fun d => (k d).toOC)
      congr 1; funext d; exact toOC_ofTOC (k d)
  | .again p q k => by
      show OC.ask q (fun d => (ofTOC (k d)).toOC) = OC.ask q (fun d => (k d).toOC)
      congr 1; funext d; exact toOC_ofTOC (k d)

theorem run_ofTOC (H : Q → D) : ∀ t : TOC Q D α, (ofTOC t).run H = t.run H
  | .ret _ => rfl
  | .fresh q k => run_ofTOC H (k (H q))
  | .again _ q k => run_ofTOC H (k (H q))

theorem rlog_ofTOC (H : Q → D) : ∀ t : TOC Q D α, (ofTOC t).rlog H = t.rlog H
  | .ret _ => rfl
  | .fresh q k => congrArg (q :: ·) (rlog_ofTOC H (k (H q)))
  | .again _ q k => rlog_ofTOC H (k (H q))

theorem dlog_ofTOC (H : Q → D) : ∀ t : TOC Q D α, (ofTOC t).dlog H = []
  | .ret _ => rfl
  | .fresh q k => dlog_ofTOC H (k (H q))
  | .again _ q k => dlog_ofTOC H (k (H q))

theorem mdlog_ofTOC (H : Q → D) (v : ℕ → D) : ∀ (t : TOC Q D α) (n : ℕ), mdlog H v (ofTOC t) n = []
  | .ret _, _ => rfl
  | .fresh _ k, n => mdlog_ofTOC H v (k (v n)) (n + 1)
  | .again p _ k, n => mdlog_ofTOC H v (k (v p)) n

theorem mrun_ofTOC (H : Q → D) (v : ℕ → D) : ∀ (t : TOC Q D α) (n : ℕ) (log : List Q),
    mrun H v (ofTOC t) n log = TOC.mrun v t n log
  | .ret _, _, _ => rfl
  | .fresh q k, n, log => mrun_ofTOC H v (k (v n)) (n + 1) (log ++ [q])
  | .again p _ k, n, log => mrun_ofTOC H v (k (v p)) n log

theorem honest_ofTOC [Inhabited Q] (H : Q → D) : ∀ (t : TOC Q D α) (log : List Q),
    Honest H (ofTOC t) log ↔ TOC.Honest H t log
  | .ret _, _ => Iff.rfl
  | .fresh q k, log => honest_ofTOC H (k (H q)) (log ++ [q])
  | .again _ q k, log => and_congr_right fun _ => and_congr_right fun _ => honest_ofTOC H (k (H q)) log

theorem wf_ofTOC : ∀ (t : TOC Q D α) (n : ℕ), WF (ofTOC t) n ↔ TOC.WF t n
  | .ret _, _ => Iff.rfl
  | .fresh _ k, n => forall_congr' fun d => wf_ofTOC (k d) (n + 1)
  | .again _ _ k, n => and_congr_right fun _ => forall_congr' fun d => wf_ofTOC (k d) n

/-- Lift a plain `OC` with all queries fresh. -/
def ofOC : OC Q D α → DTOC Q D α
  | .ret a => ret a
  | .ask q k => fresh q fun d => ofOC (k d)

/-- Mark the first `n` queries of an `OC` computation as `dep` and the remainder as `fresh`. -/
def markHeadDep : ℕ → OC Q D α → DTOC Q D α
  | 0, A => ofOC A
  | _, .ret a => ret a
  | n + 1, .ask q k => dep q fun d => markHeadDep n (k d)

theorem toOC_ofOC : ∀ A : OC Q D α, (ofOC A).toOC = A
  | .ret _ => rfl
  | .ask q k => by
      show OC.ask q (fun d => (ofOC (k d)).toOC) = OC.ask q k
      congr 1; funext d; exact toOC_ofOC (k d)

theorem toOC_markHeadDep : ∀ (n : ℕ) (A : OC Q D α), (markHeadDep n A).toOC = A
  | 0, A => toOC_ofOC A
  | _ + 1, .ret _ => rfl
  | n + 1, .ask q k => by
      show OC.ask q (fun d => (markHeadDep n (k d)).toOC) = OC.ask q k
      congr 1; funext d; exact toOC_markHeadDep n (k d)

theorem rlog_ofOC (H : Q → D) : ∀ A : OC Q D α, (ofOC A).rlog H = OC.queries H A
  | .ret _ => rfl
  | .ask q k => by
      show q :: (ofOC (k (H q))).rlog H = OC.queries H (.ask q k)
      rw [OC.queries_ask, rlog_ofOC H (k (H q))]

theorem dlog_ofOC (H : Q → D) : ∀ A : OC Q D α, (ofOC A).dlog H = []
  | .ret _ => rfl
  | .ask q k => dlog_ofOC H (k (H q))

theorem rlog_markHeadDep (H : Q → D) : ∀ (n : ℕ) (A : OC Q D α),
    (markHeadDep n A).rlog H = (OC.queries H A).drop n
  | 0, A => by simp [markHeadDep, rlog_ofOC]
  | n + 1, .ret _ => by simp [markHeadDep, rlog, OC.queries, OC.runLog]
  | n + 1, .ask q k => by
      show (markHeadDep n (k (H q))).rlog H = (OC.queries H (.ask q k)).drop (n + 1)
      rw [OC.queries_ask, List.drop_succ_cons, rlog_markHeadDep H n (k (H q))]

theorem dlog_markHeadDep (H : Q → D) : ∀ (n : ℕ) (A : OC Q D α),
    (markHeadDep n A).dlog H = (OC.queries H A).take n
  | 0, A => by simp [markHeadDep, dlog_ofOC]
  | n + 1, .ret _ => by simp [markHeadDep, dlog, OC.queries, OC.runLog]
  | n + 1, .ask q k => by
      show q :: (markHeadDep n (k (H q))).dlog H = (OC.queries H (.ask q k)).take (n + 1)
      rw [OC.queries_ask, List.take_succ_cons, dlog_markHeadDep H n (k (H q))]

theorem honest_ofOC [Inhabited Q] (H : Q → D) : ∀ (A : OC Q D α) (log : List Q), Honest H (ofOC A) log
  | .ret _, _ => trivial
  | .ask q k, log => honest_ofOC H (k (H q)) (log ++ [q])

theorem honest_markHeadDep [Inhabited Q] (H : Q → D) : ∀ (n : ℕ) (A : OC Q D α) (log : List Q),
    Honest H (markHeadDep n A) log
  | 0, A, log => honest_ofOC H A log
  | _ + 1, .ret _, _ => trivial
  | n + 1, .ask q k, log => honest_markHeadDep H n (k (H q)) log

theorem wf_ofOC : ∀ (A : OC Q D α) (n : ℕ), WF (ofOC A) n
  | .ret _, _ => trivial
  | .ask _ k, n => fun d => wf_ofOC (k d) (n + 1)

theorem wf_markHeadDep : ∀ (m : ℕ) (A : OC Q D α) (n : ℕ), WF (markHeadDep m A) n
  | 0, A, n => wf_ofOC A n
  | _ + 1, .ret _, _ => trivial
  | m + 1, .ask _ k, n => fun d => wf_markHeadDep m (k d) n

/-- Filter out elements at indices where `isDep (i + j) = true`. -/
def filterStep (isDep : ℕ → Bool) : ℕ → List Q → List Q
  | _, [] => []
  | i, q :: qs => if isDep i then filterStep isDep (i + 1) qs else q :: filterStep isDep (i + 1) qs

/-- Keep only elements at indices where `isDep (i + j) = true`. -/
def pickStep (isDep : ℕ → Bool) : ℕ → List Q → List Q
  | _, [] => []
  | i, q :: qs => if isDep i then q :: pickStep isDep (i + 1) qs else pickStep isDep (i + 1) qs

/-- Mark queries of an `OC` at step indices where `isDep step = true` as `dep`, and all others as `fresh`. -/
def markDepAt (isDep : ℕ → Bool) : ℕ → OC Q D α → DTOC Q D α
  | _, .ret a => ret a
  | i, .ask q k =>
      if isDep i then dep q fun d => markDepAt isDep (i + 1) (k d)
      else fresh q fun d => markDepAt isDep (i + 1) (k d)

/-- Re-ask an `OC`: step indices where `isDep step = true` become `dep`; all other steps consume positions from `ps` as
`again` (falling back to `fresh` if `ps` runs out). -/
def reaskDepAt (isDep : ℕ → Bool) : ℕ → List ℕ → OC Q D α → DTOC Q D α
  | _, _, .ret a => ret a
  | i, ps, .ask q k =>
      if isDep i then dep q fun d => reaskDepAt isDep (i + 1) ps (k d)
      else match ps with
        | [] => fresh q fun d => reaskDepAt isDep (i + 1) [] (k d)
        | p :: rest => again p q fun d => reaskDepAt isDep (i + 1) rest (k d)

theorem toOC_markDepAt (isDep : ℕ → Bool) : ∀ (i : ℕ) (A : OC Q D α), (markDepAt isDep i A).toOC = A
  | _, .ret _ => rfl
  | i, .ask q k => by
      unfold markDepAt
      split_ifs <;>
        · show OC.ask q (fun d => (markDepAt isDep (i + 1) (k d)).toOC) = OC.ask q k
          congr 1; funext d; exact toOC_markDepAt isDep (i + 1) (k d)

theorem toOC_reaskDepAt (isDep : ℕ → Bool) : ∀ (i : ℕ) (ps : List ℕ) (A : OC Q D α),
    (reaskDepAt isDep i ps A).toOC = A
  | _, _, .ret _ => rfl
  | i, ps, .ask q k => by
      unfold reaskDepAt
      split_ifs
      · show OC.ask q (fun d => (reaskDepAt isDep (i + 1) ps (k d)).toOC) = OC.ask q k
        congr 1; funext d; exact toOC_reaskDepAt isDep (i + 1) ps (k d)
      · cases ps with
        | nil =>
            show OC.ask q (fun d => (reaskDepAt isDep (i + 1) [] (k d)).toOC) = OC.ask q k
            congr 1; funext d; exact toOC_reaskDepAt isDep (i + 1) [] (k d)
        | cons p rest =>
            show OC.ask q (fun d => (reaskDepAt isDep (i + 1) rest (k d)).toOC) = OC.ask q k
            congr 1; funext d; exact toOC_reaskDepAt isDep (i + 1) rest (k d)

theorem rlog_markDepAt (H : Q → D) (isDep : ℕ → Bool) : ∀ (i : ℕ) (A : OC Q D α),
    (markDepAt isDep i A).rlog H = filterStep isDep i (OC.queries H A)
  | _, .ret _ => rfl
  | i, .ask q k => by
      rw [OC.queries_ask]
      unfold markDepAt filterStep
      split_ifs
      · exact rlog_markDepAt H isDep (i + 1) (k (H q))
      · exact congrArg (q :: ·) (rlog_markDepAt H isDep (i + 1) (k (H q)))

theorem dlog_markDepAt (H : Q → D) (isDep : ℕ → Bool) : ∀ (i : ℕ) (A : OC Q D α),
    (markDepAt isDep i A).dlog H = pickStep isDep i (OC.queries H A)
  | _, .ret _ => rfl
  | i, .ask q k => by
      rw [OC.queries_ask]
      unfold markDepAt pickStep
      split_ifs
      · exact congrArg (q :: ·) (dlog_markDepAt H isDep (i + 1) (k (H q)))
      · exact dlog_markDepAt H isDep (i + 1) (k (H q))

theorem honest_markDepAt [Inhabited Q] (H : Q → D) (isDep : ℕ → Bool) :
    ∀ (i : ℕ) (A : OC Q D α) (log : List Q), Honest H (markDepAt isDep i A) log
  | _, .ret _, _ => trivial
  | i, .ask q k, log => by
      unfold markDepAt
      split_ifs
      · exact honest_markDepAt H isDep (i + 1) (k (H q)) log
      · exact honest_markDepAt H isDep (i + 1) (k (H q)) (log ++ [q])

theorem wf_markDepAt (isDep : ℕ → Bool) : ∀ (i : ℕ) (A : OC Q D α) (n : ℕ), WF (markDepAt isDep i A) n
  | _, .ret _, _ => trivial
  | i, .ask _ k, n => by
      unfold markDepAt
      split_ifs
      · exact fun d => wf_markDepAt isDep (i + 1) (k d) n
      · exact fun d => wf_markDepAt isDep (i + 1) (k d) (n + 1)

/-- **`reaskDepAt` is honest** whenever `ps` matches every non-`dep` query of `A` in `log`. -/
theorem honest_reaskDepAt [Inhabited Q] (H : Q → D) (isDep : ℕ → Bool) :
    ∀ (i : ℕ) (ps : List ℕ) (A : OC Q D α) (log : List Q),
      (∀ idx (hi : idx < ps.length), idx < (filterStep isDep i (OC.queries H A)).length →
        ps[idx] < log.length ∧ log.getD ps[idx] default = (filterStep isDep i (OC.queries H A)).getD idx default) →
      Honest H (reaskDepAt isDep i ps A) log
  | _, _, .ret _, _, _ => trivial
  | i, ps, .ask q k, log, hok => by
      rw [OC.queries_ask] at hok
      unfold reaskDepAt
      split_ifs with hd
      · simp only [filterStep, hd, ↓reduceIte] at hok
        exact honest_reaskDepAt H isDep (i + 1) ps (k (H q)) log hok
      · simp only [filterStep, hd, Bool.false_eq_true, ↓reduceIte] at hok
        cases ps with
        | nil =>
            exact honest_reaskDepAt H isDep (i + 1) [] (k (H q)) (log ++ [q]) (fun idx hi => by simp at hi)
        | cons p rest =>
            have h0 := hok 0 (by simp) (by simp)
            refine ⟨h0.1, h0.2, honest_reaskDepAt H isDep (i + 1) rest (k (H q)) log fun idx hi hlen => ?_⟩
            have hnext := hok (idx + 1) (by simpa using Nat.succ_lt_succ hi) (by simpa using Nat.succ_lt_succ hlen)
            simpa using hnext

/-- Asking a `DTOC` again from count `c`: `dep` stays `dep`, `fresh` becomes `again (c + j)`, `again` stays `again`. -/
def againOf : DTOC Q D α → ℕ → DTOC Q D α
  | ret a, _ => ret a
  | dep q k, c => dep q fun d => againOf (k d) c
  | fresh q k, c => again c q fun d => againOf (k d) (c + 1)
  | again p q k, c => again p q fun d => againOf (k d) c

theorem toOC_againOf : ∀ (T : DTOC Q D α) (c : ℕ), (againOf T c).toOC = T.toOC
  | ret _, _ => rfl
  | dep q k, c => by
      show OC.ask q (fun d => (againOf (k d) c).toOC) = OC.ask q (fun d => (k d).toOC)
      congr 1; funext d; exact toOC_againOf (k d) c
  | fresh q k, c => by
      show OC.ask q (fun d => (againOf (k d) (c + 1)).toOC) = OC.ask q (fun d => (k d).toOC)
      congr 1; funext d; exact toOC_againOf (k d) (c + 1)
  | again _ q k, c => by
      show OC.ask q (fun d => (againOf (k d) c).toOC) = OC.ask q (fun d => (k d).toOC)
      congr 1; funext d; exact toOC_againOf (k d) c

theorem rlog_againOf (H : Q → D) : ∀ (T : DTOC Q D α) (c : ℕ), (againOf T c).rlog H = []
  | ret _, _ => rfl
  | dep q k, c => rlog_againOf H (k (H q)) c
  | fresh q k, c => rlog_againOf H (k (H q)) (c + 1)
  | again _ q k, c => rlog_againOf H (k (H q)) c

theorem honest_againOf [Inhabited Q] (H : Q → D) :
    ∀ (T : DTOC Q D α) (log₀ log : List Q), Honest H T log₀ → log₀ ++ T.rlog H <+: log →
      Honest H (againOf T log₀.length) log
  | ret _, _, _, _, _ => trivial
  | dep q k, log₀, log, hT, hpre => honest_againOf H (k (H q)) log₀ log hT hpre
  | fresh q k, log₀, log, hT, hpre => by
      obtain ⟨u, rfl⟩ := hpre
      refine ⟨by simp [rlog], ?_, ?_⟩
      · show (log₀ ++ (q :: (k (H q)).rlog H) ++ u).getD log₀.length default = q
        simp
      · have ih := honest_againOf H (k (H q)) (log₀ ++ [q]) (log₀ ++ (fresh q k).rlog H ++ u) hT
          ⟨u, by simp [rlog, List.append_assoc]⟩
        rwa [List.length_append, List.length_singleton] at ih
  | again p q k, log₀, log, ⟨hp, hq, hT⟩, hpre => by
      refine ⟨lt_of_lt_of_le hp ((List.prefix_append _ _).trans hpre).length_le, ?_,
        honest_againOf H (k (H q)) log₀ log hT hpre⟩
      obtain ⟨u, rfl⟩ := hpre
      rw [List.getD_eq_getElem?_getD, List.append_assoc, List.getElem?_append_left hp, ← List.getD_eq_getElem?_getD, hq]

/-- Count-threading bind for `DTOC`. -/
def bindC : DTOC Q D α → ℕ → (α → ℕ → DTOC Q D β) → DTOC Q D β
  | ret a, c, k => k a c
  | dep q f, c, k => dep q fun d => bindC (f d) c k
  | fresh q f, c, k => fresh q fun d => bindC (f d) (c + 1) k
  | again p q f, c, k => again p q fun d => bindC (f d) c k

/-- Count-threading `Option` bind for `DTOC`. -/
def obindC (T : DTOC Q D (Option α)) (c : ℕ) (k : α → ℕ → DTOC Q D (Option β)) : DTOC Q D (Option β) :=
  bindC T c fun o m => match o with
    | none => ret none
    | some a => k a m

/-- Count-threading `Except` bind for `DTOC`. -/
def ebindC {ε : Type} (T : DTOC Q D (Except ε α)) (c : ℕ) (k : α → ℕ → DTOC Q D (Except ε β)) :
    DTOC Q D (Except ε β) :=
  bindC T c fun e m => match e with
    | .error x => ret (.error x)
    | .ok a => k a m

theorem toOC_bindC_eq {G : α → OC Q D β} : ∀ (t : DTOC Q D α) (c : ℕ) (k : α → ℕ → DTOC Q D β),
    (∀ a m, (k a m).toOC = G a) → (bindC t c k).toOC = t.toOC.bind G
  | ret a, c, k, hk => hk a c
  | dep q f, c, k, hk => by
      show OC.ask q (fun d => (bindC (f d) c k).toOC) = OC.ask q (fun d => (f d).toOC.bind G)
      congr 1; funext d; exact toOC_bindC_eq (f d) c k hk
  | fresh q f, c, k, hk => by
      show OC.ask q (fun d => (bindC (f d) (c + 1) k).toOC) = OC.ask q (fun d => (f d).toOC.bind G)
      congr 1; funext d; exact toOC_bindC_eq (f d) (c + 1) k hk
  | again _ q f, c, k, hk => by
      show OC.ask q (fun d => (bindC (f d) c k).toOC) = OC.ask q (fun d => (f d).toOC.bind G)
      congr 1; funext d; exact toOC_bindC_eq (f d) c k hk

theorem run_bindC (H : Q → D) : ∀ (t : DTOC Q D α) (c : ℕ) (k : α → ℕ → DTOC Q D β),
    (bindC t c k).run H = (k (t.run H) (c + (t.rlog H).length)).run H
  | ret _, _, _ => by simp [bindC, run, rlog]
  | dep q f, c, k => run_bindC H (f (H q)) c k
  | fresh q f, c, k => by
      show (bindC (f (H q)) (c + 1) k).run H = _
      rw [run_bindC H (f (H q)) (c + 1) k]
      simp [run, rlog, Nat.add_assoc, Nat.add_comm]
  | again _ q f, c, k => run_bindC H (f (H q)) c k

theorem rlog_bindC (H : Q → D) : ∀ (t : DTOC Q D α) (c : ℕ) (k : α → ℕ → DTOC Q D β),
    (bindC t c k).rlog H = t.rlog H ++ (k (t.run H) (c + (t.rlog H).length)).rlog H
  | ret _, _, _ => by simp [bindC, run, rlog]
  | dep q f, c, k => rlog_bindC H (f (H q)) c k
  | fresh q f, c, k => by
      show q :: (bindC (f (H q)) (c + 1) k).rlog H = _
      rw [rlog_bindC H (f (H q)) (c + 1) k]
      simp [run, rlog, Nat.add_assoc, Nat.add_comm]
  | again _ q f, c, k => rlog_bindC H (f (H q)) c k

theorem honest_bindC [Inhabited Q] (H : Q → D) : ∀ (t : DTOC Q D α) (c : ℕ) (k : α → ℕ → DTOC Q D β) (log : List Q),
    Honest H (bindC t c k) log ↔ Honest H t log ∧ Honest H (k (t.run H) (c + (t.rlog H).length)) (log ++ t.rlog H)
  | ret _, _, _, _ => by simp [bindC, Honest, run, rlog]
  | dep q f, c, k, log => honest_bindC H (f (H q)) c k log
  | fresh q f, c, k, log => by
      show Honest H (bindC (f (H q)) (c + 1) k) (log ++ [q]) ↔ _
      rw [honest_bindC H (f (H q)) (c + 1) k (log ++ [q])]
      simp [Honest, run, rlog, List.append_assoc, Nat.add_assoc, Nat.add_comm]
  | again p q f, c, k, log => by
      show (p < log.length ∧ log.getD p default = q ∧ Honest H (bindC (f (H q)) c k) log) ↔ _
      rw [honest_bindC H (f (H q)) c k log]
      simp only [Honest, run, rlog]
      tauto

/-! ## 2. Real-run agreement, causality, and oracle separation -/

/-- **The model run with the real answers is the real run** (generalized over position and log). -/
theorem mrun_eq_run_gen [Inhabited Q] (H : Q → D) :
    ∀ (t : DTOC Q D α) (log : List Q) (v : ℕ → D),
      (∀ i, i < log.length + (t.rlog H).length → v i = H ((log ++ t.rlog H).getD i default)) →
      Honest H t log → mrun H v t log.length log = (t.run H, log ++ t.rlog H)
  | ret a, log, v, _, _ => by simp [mrun, run, rlog]
  | dep q k, log, v, hv, hh => by
      simp only [mrun, run, rlog] at hv ⊢
      exact mrun_eq_run_gen H (k (H q)) log v hv hh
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
        rw [this, List.getD_eq_getElem?_getD, List.getElem?_append_left hp, ← List.getD_eq_getElem?_getD, hq]
      simp only [mrun, run, rlog]
      rw [hvp]
      exact mrun_eq_run_gen H (k (H q)) log v hv hh'

/-- **The model run with the real answers is the real run** (at the start). -/
theorem mrun_eq_run [Inhabited Q] (H : Q → D) (t : DTOC Q D α) (v : ℕ → D)
    (hv : ∀ i, i < (t.rlog H).length → v i = H ((t.rlog H).getD i default)) (hh : Honest H t []) :
    mrun H v t 0 [] = (t.run H, t.rlog H) := by
  have := mrun_eq_run_gen H t [] v (by simpa using hv) hh
  simpa using this

/-- **Causality**: the first `m + 1` fresh queries of `mrun H v` depend only on `v` below `m`. -/
theorem mrun_log_take (H : Q → D) :
    ∀ (t : DTOC Q D α) (n : ℕ) (log : List Q) (v v' : ℕ → D) (m : ℕ),
      log.length = n → WF t n → (∀ j, j < m → v j = v' j) →
      (mrun H v t n log).2.take (m + 1) = (mrun H v' t n log).2.take (m + 1)
  | ret _, _, _, _, _, _, _, _, _ => rfl
  | dep q k, n, log, v, v', m, hl, hwf, hv =>
      mrun_log_take H (k (H q)) n log v v' m hl (hwf (H q)) hv
  | fresh q k, n, log, v, v', m, hl, hwf, hv => by
      by_cases hnm : n < m
      · simp only [mrun, hv n hnm]
        exact mrun_log_take H (k (v' n)) (n + 1) (log ++ [q]) v v' m (by simp [hl]) (hwf (v' n)) hv
      · have hpre : ∀ (u : DTOC Q D α) (n' : ℕ) (l : List Q) (w : ℕ → D), l <+: (mrun H w u n' l).2 := by
          intro u
          induction u with
          | ret _ => intro _ _ _; exact List.prefix_refl _
          | dep q' k' ih => intro n' l w; exact ih (H q') n' l w
          | fresh q' k' ih => intro n' l w; exact (List.prefix_append l [q']).trans (ih (w n') (n' + 1) (l ++ [q']) w)
          | again p' _ k' ih => intro n' l w; exact ih (w p') n' l w
        have hlen : m + 1 ≤ (log ++ [q]).length := by simp [hl]; omega
        have h1 := List.prefix_iff_eq_take.mp (hpre (k (v n)) (n + 1) (log ++ [q]) v)
        have h2 := List.prefix_iff_eq_take.mp (hpre (k (v' n)) (n + 1) (log ++ [q]) v')
        simp only [mrun]
        have he1 : (mrun H v (k (v n)) (n + 1) (log ++ [q])).2.take (m + 1) = (log ++ [q]).take (m + 1) := by
          calc (mrun H v (k (v n)) (n + 1) (log ++ [q])).2.take (m + 1)
              = ((mrun H v (k (v n)) (n + 1) (log ++ [q])).2.take (log ++ [q]).length).take (m + 1) := by
                rw [List.take_take, Nat.min_eq_left hlen]
            _ = (log ++ [q]).take (m + 1) := by rw [← h1]
        have he2 : (mrun H v' (k (v' n)) (n + 1) (log ++ [q])).2.take (m + 1) = (log ++ [q]).take (m + 1) := by
          calc (mrun H v' (k (v' n)) (n + 1) (log ++ [q])).2.take (m + 1)
              = ((mrun H v' (k (v' n)) (n + 1) (log ++ [q])).2.take (log ++ [q]).length).take (m + 1) := by
                rw [List.take_take, Nat.min_eq_left hlen]
            _ = (log ++ [q]).take (m + 1) := by rw [← h2]
        rw [he1, he2]
  | again p _ k, n, log, v, v', m, hl, ⟨hpn, hwf⟩, hv => by
      by_cases hnm : n ≤ m
      · have hpm : p < m := lt_of_lt_of_le hpn hnm
        simp only [mrun, hv p hpm]
        exact mrun_log_take H (k (v' p)) n log v v' m hl (hwf (v' p)) hv
      · have hpre : ∀ (u : DTOC Q D α) (n' : ℕ) (l : List Q) (w : ℕ → D), l <+: (mrun H w u n' l).2 := by
          intro u
          induction u with
          | ret _ => intro _ _ _; exact List.prefix_refl _
          | dep q' k' ih => intro n' l w; exact ih (H q') n' l w
          | fresh q' k' ih => intro n' l w; exact (List.prefix_append l [q']).trans (ih (w n') (n' + 1) (l ++ [q']) w)
          | again p' _ k' ih => intro n' l w; exact ih (w p') n' l w
        have hlen : m + 1 ≤ log.length := by omega
        have h1 := List.prefix_iff_eq_take.mp (hpre (k (v p)) n log v)
        have h2 := List.prefix_iff_eq_take.mp (hpre (k (v' p)) n log v')
        simp only [mrun]
        have he1 : (mrun H v (k (v p)) n log).2.take (m + 1) = log.take (m + 1) := by
          calc (mrun H v (k (v p)) n log).2.take (m + 1)
              = ((mrun H v (k (v p)) n log).2.take log.length).take (m + 1) := by
                rw [List.take_take, Nat.min_eq_left hlen]
            _ = log.take (m + 1) := by rw [← h1]
        have he2 : (mrun H v' (k (v' p)) n log).2.take (m + 1) = log.take (m + 1) := by
          calc (mrun H v' (k (v' p)) n log).2.take (m + 1)
              = ((mrun H v' (k (v' p)) n log).2.take log.length).take (m + 1) := by
                rw [List.take_take, Nat.min_eq_left hlen]
            _ = log.take (m + 1) := by rw [← h2]
        rw [he1, he2]

/-- **Oracle separation**: if `H` and `H'` agree on every `dep` query in `mdlog H v t n`, then both `mrun` and
`mdlog` agree on `H` and `H'`. -/
theorem mrun_congr_H (H H' : Q → D) (v : ℕ → D) :
    ∀ (t : DTOC Q D α) (n : ℕ) (log : List Q),
      (∀ z ∈ mdlog H v t n, H z = H' z) →
      mrun H' v t n log = mrun H v t n log ∧ mdlog H' v t n = mdlog H v t n
  | ret _, _, _, _ => ⟨rfl, rfl⟩
  | dep q k, n, log, hag => by
      have hq : H q = H' q := hag q (by simp [mdlog])
      have hrest : ∀ z ∈ mdlog H v (k (H q)) n, H z = H' z := fun z hz => hag z (by simp [mdlog, hz])
      have ih := mrun_congr_H H H' v (k (H q)) n log hrest
      simp only [mrun, mdlog, ← hq]
      exact ⟨ih.1, congrArg (q :: ·) ih.2⟩
  | fresh q k, n, log, hag => mrun_congr_H H H' v (k (v n)) (n + 1) (log ++ [q]) hag
  | again p _ k, n, log, hag => mrun_congr_H H H' v (k (v p)) n log hag

/-! ## 2b. Stripping fixed-predicate `dep` queries from an existing `TOC` -/

/-- Convert a `TOC` into a `DTOC` by routing every query with `isDepQ q = true` to `dep`, while remapping
every non-`dep` `again i` through the index map `m` (`none` for stripped queries, `some j` for kept fresh queries).
If a non-`dep` `again i` has `m[i]?.join = none` (unreachable along any honest real run), fall back to `fresh` so
`WF`, `toOC`, and `∀ z ∈ mdlog, isDepQ z = true` hold unconditionally for every oracle and every `v`. -/
def stripDep (isDepQ : Q → Bool) : TOC Q D α → List (Option ℕ) → ℕ → DTOC Q D α
  | .ret a, _, _ => ret a
  | .fresh q k, m, n =>
      if isDepQ q then
        dep q fun d => stripDep isDepQ (k d) (m ++ [none]) n
      else
        fresh q fun d => stripDep isDepQ (k d) (m ++ [some n]) (n + 1)
  | .again i q k, m, n =>
      if isDepQ q then
        dep q fun d => stripDep isDepQ (k d) m n
      else
        match m[i]?.join with
        | some j => again j q fun d => stripDep isDepQ (k d) m n
        | none => fresh q fun d => stripDep isDepQ (k d) m (n + 1)

theorem toOC_stripDep (isDepQ : Q → Bool) :
    ∀ (T : TOC Q D α) (m : List (Option ℕ)) (n : ℕ), (stripDep isDepQ T m n).toOC = TOC.toOC T
  | .ret _, _, _ => rfl
  | .fresh q k, m, n => by
      unfold stripDep
      split_ifs
      · show OC.ask q (fun d => (stripDep isDepQ (k d) (m ++ [none]) n).toOC) = OC.ask q (fun d => TOC.toOC (k d))
        congr 1; funext d; exact toOC_stripDep isDepQ (k d) (m ++ [none]) n
      · show OC.ask q (fun d => (stripDep isDepQ (k d) (m ++ [some n]) (n + 1)).toOC) = OC.ask q (fun d => TOC.toOC (k d))
        congr 1; funext d; exact toOC_stripDep isDepQ (k d) (m ++ [some n]) (n + 1)
  | .again i q k, m, n => by
      unfold stripDep
      split_ifs
      · show OC.ask q (fun d => (stripDep isDepQ (k d) m n).toOC) = OC.ask q (fun d => TOC.toOC (k d))
        congr 1; funext d; exact toOC_stripDep isDepQ (k d) m n
      · cases hm : m[i]?.join with
        | some j =>
            show OC.ask q (fun d => (stripDep isDepQ (k d) m n).toOC) = OC.ask q (fun d => TOC.toOC (k d))
            congr 1; funext d; exact toOC_stripDep isDepQ (k d) m n
        | none =>
            show OC.ask q (fun d => (stripDep isDepQ (k d) m (n + 1)).toOC) = OC.ask q (fun d => TOC.toOC (k d))
            congr 1; funext d; exact toOC_stripDep isDepQ (k d) m (n + 1)

theorem wf_stripDep_gen (isDepQ : Q → Bool) :
    ∀ (T : TOC Q D α) (m : List (Option ℕ)) (n : ℕ),
      (∀ x ∈ m, ∀ j, x = some j → j < n) → WF (stripDep isDepQ T m n) n
  | .ret _, _, _, _ => trivial
  | .fresh q k, m, n, hm => by
      unfold stripDep
      split_ifs
      · intro d
        refine wf_stripDep_gen isDepQ (k d) (m ++ [none]) n fun x hx j hxj => ?_
        simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact hm x hx j hxj
        · cases hxj
      · intro d
        refine wf_stripDep_gen isDepQ (k d) (m ++ [some n]) (n + 1) fun x hx j hxj => ?_
        simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact Nat.lt_succ_of_lt (hm x hx j hxj)
        · cases hxj; exact Nat.lt_succ_self n
  | .again i q k, m, n, hm => by
      unfold stripDep
      split_ifs
      · intro d
        exact wf_stripDep_gen isDepQ (k d) m n hm
      · cases hmi : m[i]?.join with
        | some j =>
            have hmem : some j ∈ m := by
              cases hget : m[i]? with
              | none => rw [hget] at hmi; cases hmi
              | some o =>
                  rw [hget] at hmi
                  cases o with
                  | none => cases hmi
                  | some j' =>
                      cases hmi
                      exact List.mem_of_getElem? hget
            exact ⟨hm (some j) hmem j rfl, fun d => wf_stripDep_gen isDepQ (k d) m n hm⟩
        | none =>
            intro d
            exact wf_stripDep_gen isDepQ (k d) m (n + 1) fun x hx j hxj => Nat.lt_succ_of_lt (hm x hx j hxj)

theorem wf_stripDep (isDepQ : Q → Bool) (T : TOC Q D α) : WF (stripDep isDepQ T [] 0) 0 :=
  wf_stripDep_gen isDepQ T [] 0 (fun _ hx => by cases hx)

theorem mdlog_stripDep_mem (isDepQ : Q → Bool) (H : Q → D) (v : ℕ → D) :
    ∀ (T : TOC Q D α) (m : List (Option ℕ)) (n k : ℕ) (z : Q),
      z ∈ mdlog H v (stripDep isDepQ T m n) k → isDepQ z = true
  | .ret _, _, _, _, _, hz => by simp [stripDep, mdlog] at hz
  | .fresh q fn, m, n, k, z, hz => by
      unfold stripDep at hz
      split_ifs at hz with hq
      · simp only [mdlog, List.mem_cons] at hz
        rcases hz with rfl | hz
        · exact hq
        · exact mdlog_stripDep_mem isDepQ H v (fn (H q)) (m ++ [none]) n k z hz
      · simp only [mdlog] at hz
        exact mdlog_stripDep_mem isDepQ H v (fn (v k)) (m ++ [some n]) (n + 1) (k + 1) z hz
  | .again i q fn, m, n, k, z, hz => by
      unfold stripDep at hz
      split_ifs at hz with hq
      · simp only [mdlog, List.mem_cons] at hz
        rcases hz with rfl | hz
        · exact hq
        · exact mdlog_stripDep_mem isDepQ H v (fn (H q)) m n k z hz
      · cases hmi : m[i]?.join with
        | some j =>
            rw [hmi] at hz
            simp only [mdlog] at hz
            exact mdlog_stripDep_mem isDepQ H v (fn (v j)) m n k z hz
        | none =>
            rw [hmi] at hz
            simp only [mdlog] at hz
            exact mdlog_stripDep_mem isDepQ H v (fn (v k)) m (n + 1) (k + 1) z hz

/-- Invariant linking `TOC` logs and `stripDep` logs for honesty preservation. -/
def StripInv [Inhabited Q] (isDepQ : Q → Bool) (oldLog newLog : List Q) (m : List (Option ℕ)) (n : ℕ) : Prop :=
  m.length = oldLog.length ∧
  newLog.length = n ∧
  ∀ i (_hi : i < oldLog.length),
    isDepQ (oldLog.getD i default) = false →
    ∃ j, m[i]?.join = some j ∧ j < newLog.length ∧ newLog.getD j default = oldLog.getD i default

theorem honest_stripDep_gen [Inhabited Q] (isDepQ : Q → Bool) (H : Q → D) :
    ∀ (T : TOC Q D α) (oldLog newLog : List Q) (m : List (Option ℕ)) (n : ℕ),
      TOC.Honest H T oldLog → StripInv isDepQ oldLog newLog m n →
      Honest H (stripDep isDepQ T m n) newLog
  | .ret _, _, _, _, _, _, _ => trivial
  | .fresh q fn, oldLog, newLog, m, n, hT, ⟨hml, hnl, hinv⟩ => by
      unfold stripDep
      split_ifs with hq
      · refine honest_stripDep_gen isDepQ H (fn (H q)) (oldLog ++ [q]) newLog (m ++ [none]) n hT
          ⟨by simp [hml], hnl, fun i hi hdep => ?_⟩
        by_cases hlt : i < oldLog.length
        · have hgd : (oldLog ++ [q]).getD i default = oldLog.getD i default := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt, ← List.getD_eq_getElem?_getD]
          rw [hgd] at hdep ⊢
          obtain ⟨j, hmj, hjl, hjq⟩ := hinv i hlt hdep
          refine ⟨j, ?_, hjl, hjq⟩
          rw [List.getElem?_append_left (by omega)]
          exact hmj
        · have heq : i = oldLog.length := by simp at hi; omega
          subst heq
          have hgd : (oldLog ++ [q]).getD oldLog.length default = q := by
            simp [List.getD_eq_getElem?_getD]
          rw [hgd, hq] at hdep
          cases hdep
      · refine honest_stripDep_gen isDepQ H (fn (H q)) (oldLog ++ [q]) (newLog ++ [q]) (m ++ [some n]) (n + 1) hT
          ⟨by simp [hml], by simp [hnl], fun i hi hdep => ?_⟩
        by_cases hlt : i < oldLog.length
        · have hgd : (oldLog ++ [q]).getD i default = oldLog.getD i default := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt, ← List.getD_eq_getElem?_getD]
          rw [hgd] at hdep ⊢
          obtain ⟨j, hmj, hjl, hjq⟩ := hinv i hlt hdep
          refine ⟨j, ?_, by simp; omega, ?_⟩
          · rw [List.getElem?_append_left (by omega)]
            exact hmj
          · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hjl, ← List.getD_eq_getElem?_getD, hjq]
        · have heq : i = oldLog.length := by simp at hi; omega
          subst heq
          have hgd : (oldLog ++ [q]).getD oldLog.length default = q := by
            simp [List.getD_eq_getElem?_getD]
          refine ⟨n, ?_, by simp [hnl], ?_⟩
          · rw [← hml, List.getElem?_append_right (le_refl _)]
            simp
          · rw [hgd, ← hnl]
            simp [List.getD_eq_getElem?_getD]
  | .again i q fn, oldLog, newLog, m, n, ⟨hi, hq_eq, hT⟩, ⟨hml, hnl, hinv⟩ => by
      unfold stripDep
      split_ifs with hq
      · exact honest_stripDep_gen isDepQ H (fn (H q)) oldLog newLog m n hT ⟨hml, hnl, hinv⟩
      · have hdep : isDepQ (oldLog.getD i default) = false := by
          rw [hq_eq]
          exact Bool.eq_false_iff.mpr hq
        obtain ⟨j, hmj, hjl, hjq⟩ := hinv i hi hdep
        rw [hmj]
        exact ⟨hjl, hjq.trans hq_eq, honest_stripDep_gen isDepQ H (fn (H q)) oldLog newLog m n hT ⟨hml, hnl, hinv⟩⟩

theorem honest_stripDep [Inhabited Q] (isDepQ : Q → Bool) (H : Q → D) (T : TOC Q D α) (hT : TOC.Honest H T []) :
    Honest H (stripDep isDepQ T [] 0) [] :=
  honest_stripDep_gen isDepQ H T [] [] [] 0 hT ⟨rfl, rfl, fun _ hi => by cases hi⟩

theorem rlog_stripDep_length_le [Inhabited Q] (isDepQ : Q → Bool) (H : Q → D) :
    ∀ (T : TOC Q D α) (oldLog newLog : List Q) (m : List (Option ℕ)) (n : ℕ),
      TOC.Honest H T oldLog → StripInv isDepQ oldLog newLog m n →
      ((stripDep isDepQ T m n).rlog H).length ≤ (TOC.rlog H T).length
  | .ret _, _, _, _, _, _, _ => le_refl 0
  | .fresh q fn, oldLog, newLog, m, n, hT, hinv => by
      unfold stripDep
      split_ifs with hq
      · have hstep : StripInv isDepQ (oldLog ++ [q]) newLog (m ++ [none]) n := by
          obtain ⟨hml, hnl, hi⟩ := hinv
          refine ⟨by simp [hml], hnl, fun i hii hdep => ?_⟩
          by_cases hlt : i < oldLog.length
          · have hgd : (oldLog ++ [q]).getD i default = oldLog.getD i default := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt, ← List.getD_eq_getElem?_getD]
            rw [hgd] at hdep ⊢
            obtain ⟨j, hmj, hjl, hjq⟩ := hi i hlt hdep
            exact ⟨j, by rw [List.getElem?_append_left (by omega)]; exact hmj, hjl, hjq⟩
          · have heq : i = oldLog.length := by simp at hii; omega
            subst heq
            have hgd : (oldLog ++ [q]).getD oldLog.length default = q := by simp [List.getD_eq_getElem?_getD]
            rw [hgd, hq] at hdep
            cases hdep
        have ih := rlog_stripDep_length_le isDepQ H (fn (H q)) (oldLog ++ [q]) newLog (m ++ [none]) n hT hstep
        simp only [rlog, TOC.rlog, List.length_cons]
        omega
      · have hstep : StripInv isDepQ (oldLog ++ [q]) (newLog ++ [q]) (m ++ [some n]) (n + 1) := by
          obtain ⟨hml, hnl, hi⟩ := hinv
          refine ⟨by simp [hml], by simp [hnl], fun i hii hdep => ?_⟩
          by_cases hlt : i < oldLog.length
          · have hgd : (oldLog ++ [q]).getD i default = oldLog.getD i default := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt, ← List.getD_eq_getElem?_getD]
            rw [hgd] at hdep ⊢
            obtain ⟨j, hmj, hjl, hjq⟩ := hi i hlt hdep
            exact ⟨j, by rw [List.getElem?_append_left (by omega)]; exact hmj, by simp; omega, by
              rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hjl, ← List.getD_eq_getElem?_getD, hjq]⟩
          · have heq : i = oldLog.length := by simp at hii; omega
            subst heq
            have hgd : (oldLog ++ [q]).getD oldLog.length default = q := by simp [List.getD_eq_getElem?_getD]
            exact ⟨n, by rw [← hml, List.getElem?_append_right (le_refl _)]; simp, by simp [hnl], by
              rw [hgd, ← hnl]; simp [List.getD_eq_getElem?_getD]⟩
        have ih := rlog_stripDep_length_le isDepQ H (fn (H q)) (oldLog ++ [q]) (newLog ++ [q]) (m ++ [some n]) (n + 1) hT hstep
        simp only [rlog, TOC.rlog, List.length_cons]
        omega
  | .again i q fn, oldLog, newLog, m, n, ⟨hi, hq_eq, hT⟩, hinv => by
      unfold stripDep
      split_ifs with hq
      · exact rlog_stripDep_length_le isDepQ H (fn (H q)) oldLog newLog m n hT hinv
      · have hdep : isDepQ (oldLog.getD i default) = false := by
          rw [hq_eq]
          exact Bool.eq_false_iff.mpr hq
        obtain ⟨j, hmj, _, _⟩ := hinv.2.2 i hi hdep
        rw [hmj]
        exact rlog_stripDep_length_le isDepQ H (fn (H q)) oldLog newLog m n hT hinv

end DTOC

/-! ## 3. Non-vacuity: length-2 `dep` prefix + `fresh` + `again` fixture and failure control -/

section NonVac

open DTOC

/-- Fixture program: length-2 adaptive `dep` prefix (`(false, false)` then `(false, d0)`), then a `fresh` query
`(true, xor d1 c)`, then an `again 0` re-query of that fresh query. -/
def fxProg (c : Bool) : DTOC (Bool × Bool) Bool Bool :=
  dep (false, false) fun d0 =>
    dep (false, d0) fun d1 =>
      fresh (true, xor d1 c) fun v0 =>
        again 0 (true, xor d1 c) fun v1 =>
          ret (v0 == v1)

/-- Failure control: mis-indexed `again 1` (out of range for a 1-fresh-query program). -/
def fxBadProg (c : Bool) : DTOC (Bool × Bool) Bool Bool :=
  dep (false, false) fun d0 =>
    dep (false, d0) fun d1 =>
      fresh (true, xor d1 c) fun _ =>
        again 1 (true, xor d1 c) fun v1 =>
          ret v1

theorem fxProg_honest (H : (Bool × Bool) → Bool) (c : Bool) : Honest H (fxProg c) [] := by
  refine ⟨by simp, rfl, trivial⟩

theorem fxBadProg_not_honest (H : (Bool × Bool) → Bool) (c : Bool) : ¬ Honest H (fxBadProg c) [] := by
  intro h
  exact absurd h.1 (by simp)

theorem fxProg_mdlog (H : (Bool × Bool) → Bool) (v : ℕ → Bool) (c : Bool) :
    mdlog H v (fxProg c) 0 = [(false, false), (false, H (false, false))] := rfl

/-- Plain `TOC` version of `fxProg`: `stripDep (fun q => !q.1)` recovers the exact `dep`/`fresh`/`again` split. -/
def fxTOC (c : Bool) : TOC (Bool × Bool) Bool Bool :=
  TOC.fresh (false, false) fun d0 =>
    TOC.fresh (false, d0) fun d1 =>
      TOC.fresh (true, xor d1 c) fun v0 =>
        TOC.again 2 (true, xor d1 c) fun v1 =>
          TOC.ret (v0 == v1)

theorem fxTOC_honest (H : (Bool × Bool) → Bool) (c : Bool) : TOC.Honest H (fxTOC c) [] := by
  refine ⟨by simp, rfl, trivial⟩

def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := ((Bool × Bool) → Bool) × Bool
  premises p := p.1 (false, false) = true
  honestAccepts p :=
    Honest p.1 (fxProg p.2) [] ∧
    Honest p.1 (stripDep (fun q => !q.1) (fxTOC p.2) [] 0) [] ∧
    (mdlog p.1 (fun _ => false) (fxProg p.2) 0).length = 2 ∧
    (fxProg p.2).rlog p.1 = [(true, xor (p.1 (false, true)) p.2)] ∧
    mrun p.1 (fun i => p.1 (((fxProg p.2).rlog p.1).getD i default)) (fxProg p.2) 0 [] =
      ((fxProg p.2).run p.1, (fxProg p.2).rlog p.1) ∧
    ¬ Honest p.1 (fxBadProg p.2) []

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  let H₁ : (Bool × Bool) → Bool := fun q => q.2 = false
  refine ⟨(H₁, true), rfl, fxProg_honest H₁ true,
    honest_stripDep (fun q => !q.1) H₁ (fxTOC true) (fxTOC_honest H₁ true),
    rfl, by simp [fxProg, rlog, H₁], ?_, fxBadProg_not_honest H₁ true⟩
  exact mrun_eq_run H₁ (fxProg true) _ (fun _ _ => rfl) (fxProg_honest H₁ true)

end NonVac

end ZK60.Lib.SegmentRun.JPrivacy.B1DTOC
