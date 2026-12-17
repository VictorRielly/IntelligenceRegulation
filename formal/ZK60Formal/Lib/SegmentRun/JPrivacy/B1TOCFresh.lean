/-
Route (b1), D110: tagging the prover's own commitments (every query a fresh point) and the verifier re-run's re-queries
(`again` at a named position), with positions in maps of hash queries.

The query-log model of the honest prover (`QLBase` and the later parts) commits each tree ONCE and reads every later
opening from the stored levels (`QLTree.readPath_treeLevels`), so the prover's own commitments ask each query once: in
the tagged twin they are fresh points, by the forgetful map's right inverse `ofOC`. The re-queries are the prover's
re-run of its own verifier (`QLAuth.replayOC`, `verifyBaseOC`, the joint and block verifiers): each such query is an
`again p` at the position `p` of the commit's query, `reask p q`.

* **`ofOC`** (every query fresh): `toOC_ofOC` (forgetting the tags gives the computation back), `run_ofOC`,
  `rlog_ofOC` (the fresh log is the computation's log `OC.queries`), `honest_ofOC`, `wf_ofOC`, **`ofOC_bind`** (a bind
  of computations is the count-threading bind of their twins, at every count).
* **`reask p q`**: `run_reask` (the oracle's answer), `rlog_reask` (no new point), `mrun_reask` (the model answers the
  `p`-th point's value), **`honest_reask`** (honest iff the `p`-th fresh query is `q`).
* Positions in a map: `ocMap_queries` (the log of `QLBase.ocMap` is the concatenation of the parts' logs), `qbOf` and
  `hq_queries_qbOf` (one hash input's log: its bounded query, if it fits), **`ocMap_hq_getElem`**: in a map of single
  hash queries that all fit, the `i`-th query of the log is the `i`-th element's (the node `i` of a tree level, the
  leaf `i` of a column loop sits at position `i` of its part).

Fixture: a two-element map of hash queries committed as fresh points, then a re-query of its second point by position:
honest, two points, the model run with the real answers is the real run. Failure fixture: the re-query named at the
first position is not honest.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.B1TOC

set_option autoImplicit false

namespace ZK60.Lib.SegmentRun.JPrivacy.B1Tagged.TOC

open ZK60 ZK60.Exec
open ZK60.Lib.SegmentRun.JPrivacy.QLBase (ocMap hq hq_queries)

variable {Q D α β : Type}

/-! ## 1. Every query fresh -/

/-- **The tagged twin with every query a fresh point** (a right inverse of `toOC`). -/
def ofOC : OC Q D α → TOC Q D α
  | .ret a => ret a
  | .ask q k => fresh q fun d => ofOC (k d)

theorem toOC_ofOC : ∀ A : OC Q D α, toOC (ofOC A) = A
  | .ret _ => rfl
  | .ask q k => by
    show OC.ask q (fun d => toOC (ofOC (k d))) = OC.ask q k
    congr 1
    funext d
    exact toOC_ofOC (k d)

theorem run_ofOC (H : Q → D) (A : OC Q D α) : (ofOC A).run H = A.run H := by
  rw [← toOC_run, toOC_ofOC]

theorem rlog_ofOC (H : Q → D) : ∀ A : OC Q D α, rlog H (ofOC A) = OC.queries H A
  | .ret _ => rfl
  | .ask q k => by
    show q :: rlog H (ofOC (k (H q))) = _
    rw [OC.queries_ask, rlog_ofOC H (k (H q))]

theorem honest_ofOC [Inhabited Q] (H : Q → D) : ∀ (A : OC Q D α) (log : List Q), Honest H (ofOC A) log
  | .ret _, _ => trivial
  | .ask q k, log => honest_ofOC H (k (H q)) (log ++ [q])

theorem wf_ofOC : ∀ (A : OC Q D α) (n : ℕ), WF (ofOC A) n
  | .ret _, _ => trivial
  | .ask _ k, n => fun d => wf_ofOC (k d) (n + 1)

theorem wfc_ofOC (P : α → ℕ → Prop) (hP : ∀ a m, P a m) : ∀ (A : OC Q D α) (n : ℕ), WFC P (ofOC A) n
  | .ret a, n => hP a n
  | .ask _ k, n => fun d => wfc_ofOC P hP (k d) (n + 1)

/-- **A bind of computations is the count-threading bind of their twins**, at every count. -/
theorem ofOC_bind : ∀ (A : OC Q D α) (k : α → OC Q D β) (c : ℕ),
    ofOC (A.bind k) = bindC (ofOC A) c fun a _ => ofOC (k a)
  | .ret _, _, _ => rfl
  | .ask q k', k, c => by
    show fresh q (fun d => ofOC ((k' d).bind k)) = fresh q fun d => bindC (ofOC (k' d)) (c + 1) fun a _ => ofOC (k a)
    congr 1
    funext d
    exact ofOC_bind (k' d) k (c + 1)

/-! ## 2. A re-query by position -/

/-- **The re-query of the `p`-th fresh point** with the query `q`. -/
def reask (p : ℕ) (q : Q) : TOC Q D D := again p q ret

theorem run_reask (H : Q → D) (p : ℕ) (q : Q) : (reask p q).run H = H q := rfl

theorem rlog_reask (H : Q → D) (p : ℕ) (q : Q) : rlog H (reask p q) = [] := rfl

theorem alog_reask (H : Q → D) (p : ℕ) (q : Q) : alog H (reask p q) = [q] := rfl

theorem mrun_reask (v : ℕ → D) (p : ℕ) (q : Q) (n : ℕ) (log : List Q) :
    mrun v (reask p q) n log = (v p, log) := rfl

/-- **A re-query is honest iff the named fresh point asked the same query.** -/
theorem honest_reask [Inhabited Q] (H : Q → D) (p : ℕ) (q : Q) (log : List Q) :
    Honest H (reask p q) log ↔ p < log.length ∧ log.getD p default = q := by
  simp [reask, Honest]

/-! ## 3. Positions in a map of hash queries -/

/-- **The log of a map** is the concatenation of the parts' logs. -/
theorem ocMap_queries (H : Q → D) (f : α → OC Q D β) :
    ∀ l : List α, OC.queries H (ocMap f l) = (l.map fun a => OC.queries H (f a)).flatten
  | [] => rfl
  | a :: l => by
    show OC.queries H ((f a).bind fun b => (ocMap f l).bind fun bs => OC.ret (b :: bs)) = _
    rw [OC.queries_bind, OC.queries_bind, ocMap_queries H f l]
    simp [OC.queries, OC.runLog]

/-- One hash input's bounded query, if it fits in `L` bytes. -/
def qbOf {L : ℕ} (q : HIn) : Option (QB L) := if h : q.msg.length ≤ L then some (q.key, ⟨q.msg, h⟩) else none

theorem hq_queries_qbOf {L : ℕ} (G : QB L → Dig) (q : HIn) : OC.queries G (hq q) = (qbOf q).toList := by
  rw [hq_queries]
  unfold qbOf
  split_ifs <;> rfl

/-- **Positions in a map of single hash queries**: if every input fits, the `i`-th query of the map's log is the
`i`-th element's query. -/
theorem ocMap_hq_getElem {L : ℕ} (G : QB L → Dig) (g : α → HIn) (l : List α)
    (hfit : ∀ a ∈ l, (g a).msg.length ≤ L) (i : ℕ) :
    (OC.queries G (ocMap (fun a => hq (g a)) l))[i]? = l[i]?.bind fun a => qbOf (g a) := by
  rw [ocMap_queries]
  induction l generalizing i with
  | nil => simp
  | cons a l ih =>
    have ha : qbOf (L := L) (g a) = some ((g a).key, ⟨(g a).msg, hfit a (by simp)⟩) := by
      unfold qbOf
      rw [dif_pos (hfit a (by simp))]
    rw [List.map_cons, List.flatten_cons, hq_queries_qbOf, ha]
    cases i with
    | zero => simp [ha]
    | succ i =>
      simp only [Option.toList_some, List.singleton_append, List.getElem?_cons_succ]
      exact ih (fun b hb => hfit b (by simp [hb])) i

/-- The map's log has one query per element when every input fits. -/
theorem ocMap_hq_length {L : ℕ} (G : QB L → Dig) (g : α → HIn) (l : List α)
    (hfit : ∀ a ∈ l, (g a).msg.length ≤ L) :
    (OC.queries G (ocMap (fun a => hq (g a)) l)).length = l.length := by
  rw [ocMap_queries]
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, List.flatten_cons, List.length_append, hq_queries_qbOf,
      ih (fun b hb => hfit b (by simp [hb]))]
    unfold qbOf
    rw [dif_pos (hfit a (by simp))]
    simp [Nat.add_comm]

end ZK60.Lib.SegmentRun.JPrivacy.B1Tagged.TOC

/-! ## 4. Fixture and failure fixture -/

namespace ZK60.Lib.SegmentRun.JPrivacy.B1TOCFresh

open ZK60.Lib (NonVacuitySpec NonVacuityWitness)
open ZK60.Lib.SegmentRun.JPrivacy.B1Tagged
open ZK60.Lib.SegmentRun.JPrivacy.B1Tagged.TOC

/-- A two-point commit (`ofOC` of two asks), then the verifier's re-query of point `p` with the second query. -/
def toyCommitT : TOC TQ Bool (Bool × Bool) :=
  ofOC (.ask (0, true, true) fun a => .ask (1, a, true) fun b => .ret (a, b))

def toyReq (p : ℕ) : TOC TQ Bool Bool :=
  bindC toyCommitT 0 fun ab _ => bindC (reask p (1, ab.1, true)) 2 fun b' _ => ret (b' == ab.2)

theorem toyReq_honest (H : TQ → Bool) : Honest H (toyReq 1) [] := by
  simp [toyReq, toyCommitT, ofOC, bindC, reask, Honest]

theorem toyReq_wf : WF (toyReq 1) 0 := by
  simp [toyReq, toyCommitT, ofOC, bindC, reask, WF]

theorem toyReq_count (H : TQ → Bool) : (rlog H (toyReq 1)).length = 2 := by
  simp [toyReq, toyCommitT, ofOC, bindC, reask, rlog]

theorem toyReq_model_eq (H : TQ → Bool) :
    mrun (fun i => H ((rlog H (toyReq 1)).getD i default)) (toyReq 1) 0 [] = (run H (toyReq 1), rlog H (toyReq 1)) :=
  mrun_eq_run H (toyReq 1) _ (fun _ _ => rfl) (toyReq_honest H)

/-- The re-query names the first point (the wrong one): not honest at any oracle. -/
theorem toyReq_wrong_not_honest (H : TQ → Bool) : ¬ Honest H (toyReq 0) [] := by
  simp [toyReq, toyCommitT, ofOC, bindC, reask, Honest]

/-- **Non-vacuity**: a committed pair of fresh points and the verifier's re-query of the second by position is well
formed, honest at every oracle, has two points, and its model run is its real run; the failure control: the re-query
named at the first point is not honest. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := WF (toyReq 1) 0 ∧ ∀ H, Honest H (toyReq 1) []
  honestAccepts _ := ∀ H : TQ → Bool, (rlog H (toyReq 1)).length = 2 ∧
    mrun (fun i => H ((rlog H (toyReq 1)).getD i default)) (toyReq 1) 0 [] = (run H (toyReq 1), rlog H (toyReq 1)) ∧
    ¬ Honest H (toyReq 0) []

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨(), ⟨toyReq_wf, toyReq_honest⟩, fun H => ⟨toyReq_count H, toyReq_model_eq H, toyReq_wrong_not_honest H⟩⟩

end ZK60.Lib.SegmentRun.JPrivacy.B1TOCFresh
