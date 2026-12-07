/-
The shared query-log model of the honest prover, part 1: generic oracle-computation combinators and the log interface.

The query-log model writes each honest prover function `f H args` (with `H := liftH G`) as an oracle computation
`fOC args : OC (QB L) Dig α` that asks every hash input `f` evaluates, with `(fOC args).run G = f (liftH G) args` on
every oracle (a `_run` lemma) and a query budget (a `_bounded` lemma). The computations are free to SHARE work the
definitional function repeats (a tree committed once and read for every opening): `run` is compared by value only.

This file:
* `hq`: one hash input by one query (`RetainedFrontierOC.liftHashOC`; past `L` bytes the zero digest, no query, as
  `liftH`); `hq_run`, `hq_bounded`, `hq_queries`.
* binds that stop on a refusal: `obind` (`Option`), `ebind` (`Except`), with `_run`, `_bounded`, `_queries`;
* list maps `ocMap` (`List.map`), `ocMapO` (`List.mapM` in `Option`), and the left fold `ocFoldl`, with `_run` and
  `_bounded` (uniform and summed budgets);
* **the log interface** used by every route and by J8's squeeze freshness: the log of a computation at `G` is
  `OC.queries G A`; in a sequential composition the second part's queries follow the first part's
  (`SoundRO.queries_bind`), so the position of a sub-computation's first query is the length of the prefix's log
  (`qlPos_bind`), and a query is in the composition's log iff it is in one of the two parts' (`mem_queries_bind`).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at `L = 64` the map of `hq` over two empty-message queries runs to the
two `liftH` values, is bounded by `2`, and is NOT bounded by `1` (`ncMap_not_bounded1`: both queries are asked).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.SoundRO
import ZK60Formal.Lib.SegmentRun.JHonest.RetainedFrontierOC
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JPrivacy.QLBase

open ZK60 ZK60.Exec
open ZK60.Lib.SegmentRun.JHonest.RetainedFrontierOC (liftHashOC liftHashOC_run liftHashOC_bounded)

/-! ## 1. Generic combinators -/

section Gen

variable {I O α β ε : Type}

theorem ret_bounded (a : α) (n : ℕ) : (OC.ret a : OC I O α).Bounded n := trivial

theorem queries_ret (G : I → O) (a : α) : OC.queries G (OC.ret a : OC I O α) = [] := rfl

/-- A query is in a composition's log iff it is in the first part's or in the second part's (at the first part's
value). -/
theorem mem_queries_bind (G : I → O) (A : OC I O α) (k : α → OC I O β) (q : I) :
    q ∈ OC.queries G (A.bind k) ↔ q ∈ OC.queries G A ∨ q ∈ OC.queries G (k (A.run G)) := by
  rw [OC.queries_bind, List.mem_append]

/-- **Position of the second part.** The first query of `k`'s part sits at position `|queries G A|` of the
composition's log. -/
theorem qlPos_bind (G : I → O) (A : OC I O α) (k : α → OC I O β) (i : ℕ) :
    (OC.queries G (A.bind k))[(OC.queries G A).length + i]? = (OC.queries G (k (A.run G)))[i]? := by
  rw [OC.queries_bind, List.getElem?_append_right (by omega)]
  congr 1
  omega

/-- The composition's log starts with the first part's log. -/
theorem queries_bind_prefix (G : I → O) (A : OC I O α) (k : α → OC I O β) :
    OC.queries G A <+: OC.queries G (A.bind k) := by
  rw [OC.queries_bind]
  exact List.prefix_append _ _

/-! ### Values a computation can return -/

/-- Every value the computation can return, on any answers, satisfies `P` (used for budgets that depend on the shape
of an earlier value, e.g. a level's size). -/
def AllRet (P : α → Prop) : OC I O α → Prop
  | .ret a => P a
  | .ask _ k => ∀ o, AllRet P (k o)

theorem allRet_ret {P : α → Prop} {a : α} (h : P a) : AllRet P (OC.ret a : OC I O α) := h

theorem allRet_true (A : OC I O α) : AllRet (fun _ => True) A := by
  induction A with
  | ret a => trivial
  | ask i c ih => exact fun o => ih o

theorem allRet_bind {P : α → Prop} {Q : β → Prop} {A : OC I O α} {k : α → OC I O β}
    (hA : AllRet P A) (hk : ∀ x, P x → AllRet Q (k x)) : AllRet Q (A.bind k) := by
  induction A with
  | ret a => exact hk a hA
  | ask i c ih => exact fun o => ih o (hA o)

theorem allRet_mono {P Q : α → Prop} {A : OC I O α} (h : ∀ x, P x → Q x) (hA : AllRet P A) : AllRet Q A := by
  induction A with
  | ret a => exact h a hA
  | ask i c ih => exact fun o => ih o (hA o)

/-- **A dependent bind budget**: the continuation need only be bounded on the values the first part can return. -/
theorem bounded_bind_dep {P : α → Prop} {A : OC I O α} {k : α → OC I O β} {a b : ℕ}
    (hA : A.Bounded a) (hP : AllRet P A) (hk : ∀ x, P x → (k x).Bounded b) : (A.bind k).Bounded (a + b) := by
  induction A generalizing a with
  | ret x => exact (hk x hP).mono (by omega)
  | ask i c ih =>
    cases a with
    | zero => simp [OC.Bounded] at hA
    | succ a =>
      rw [show a + 1 + b = (a + b) + 1 by omega]
      simp only [OC.bind, OC.Bounded]
      exact fun o => ih o (hA o) (hP o)

/-! ### Option and Except binds -/

/-- Run `A`; on `some a` continue with `k a`, on `none` stop with `none` (no further query). -/
def obind (A : OC I O (Option α)) (k : α → OC I O (Option β)) : OC I O (Option β) :=
  A.bind fun o => match o with
    | none => .ret none
    | some a => k a

theorem obind_run (G : I → O) (A : OC I O (Option α)) (k : α → OC I O (Option β)) :
    (obind A k).run G = (A.run G).bind (fun a => (k a).run G) := by
  unfold obind
  rw [OC.run_bind]
  cases A.run G <;> rfl

theorem obind_bounded {A : OC I O (Option α)} {k : α → OC I O (Option β)} {a b : ℕ}
    (hA : A.Bounded a) (hk : ∀ x, (k x).Bounded b) : (obind A k).Bounded (a + b) :=
  OC.Bounded.bind hA fun o => by
    rcases o with _ | x
    · trivial
    · exact hk x

theorem obind_queries (G : I → O) (A : OC I O (Option α)) (k : α → OC I O (Option β)) :
    OC.queries G (obind A k) =
      OC.queries G A ++ (match A.run G with | none => [] | some a => OC.queries G (k a)) := by
  unfold obind
  rw [OC.queries_bind]
  cases A.run G <;> rfl

/-- Run `A`; on `.ok a` continue with `k a`, on `.error e` stop with `.error e` (no further query). -/
def ebind (A : OC I O (Except ε α)) (k : α → OC I O (Except ε β)) : OC I O (Except ε β) :=
  A.bind fun e => match e with
    | .error x => .ret (.error x)
    | .ok a => k a

theorem ebind_run (G : I → O) (A : OC I O (Except ε α)) (k : α → OC I O (Except ε β)) :
    (ebind A k).run G = (A.run G).bind (fun a => (k a).run G) := by
  unfold ebind
  rw [OC.run_bind]
  cases A.run G <;> rfl

theorem ebind_bounded {A : OC I O (Except ε α)} {k : α → OC I O (Except ε β)} {a b : ℕ}
    (hA : A.Bounded a) (hk : ∀ x, (k x).Bounded b) : (ebind A k).Bounded (a + b) :=
  OC.Bounded.bind hA fun e => by
    rcases e with x | x
    · trivial
    · exact hk x

theorem ebind_queries (G : I → O) (A : OC I O (Except ε α)) (k : α → OC I O (Except ε β)) :
    OC.queries G (ebind A k) =
      OC.queries G A ++ (match A.run G with | .error _ => [] | .ok a => OC.queries G (k a)) := by
  unfold ebind
  rw [OC.queries_bind]
  cases A.run G <;> rfl

/-! ### Maps and folds -/

/-- `List.map` by oracle computations, in order. -/
def ocMap (f : α → OC I O β) : List α → OC I O (List β)
  | [] => .ret []
  | a :: l => (f a).bind fun b => (ocMap f l).bind fun bs => .ret (b :: bs)

theorem ocMap_run (G : I → O) (f : α → OC I O β) : ∀ l : List α,
    (ocMap f l).run G = l.map (fun a => (f a).run G)
  | [] => rfl
  | a :: l => by
    simp only [ocMap, OC.run_bind, ocMap_run G f l, OC.run, List.map_cons]

/-- Summed budget: element `a` costs `bf a`. -/
theorem ocMap_bounded_sum (f : α → OC I O β) (bf : α → ℕ) : ∀ l : List α,
    (∀ a ∈ l, (f a).Bounded (bf a)) → (ocMap f l).Bounded (l.map bf).sum
  | [], _ => trivial
  | a :: l, h => by
    show ((f a).bind fun b => (ocMap f l).bind fun bs => OC.ret (b :: bs)).Bounded _
    refine OC.Bounded.mono (OC.Bounded.bind (h a (List.mem_cons_self ..)) fun b =>
      OC.Bounded.bind (ocMap_bounded_sum f bf l fun x hx => h x (List.mem_cons_of_mem _ hx)) fun bs =>
        ret_bounded (I := I) (O := O) (b :: bs) 0) ?_
    simp only [List.map_cons, List.sum_cons]
    omega

/-- Uniform budget: every element costs at most `b`. -/
theorem ocMap_bounded (f : α → OC I O β) (b : ℕ) (l : List α) (h : ∀ a ∈ l, (f a).Bounded b) :
    (ocMap f l).Bounded (l.length * b) := by
  have h1 := ocMap_bounded_sum f (fun _ => b) l h
  simpa [List.map_const', List.sum_replicate, smul_eq_mul] using h1

/-- A map returns a list of the input's length, on any answers. -/
theorem ocMap_allRet_length (f : α → OC I O β) : ∀ l : List α,
    AllRet (fun ys : List β => ys.length = l.length) (ocMap f l)
  | [] => rfl
  | a :: l => allRet_bind (allRet_true (f a)) fun b _ =>
      allRet_bind (ocMap_allRet_length f l) fun bs hbs => by
        show (b :: bs).length = (a :: l).length
        simp [hbs]

/-- `List.mapM` in `Option` by oracle computations: stops at the first `none`. -/
def ocMapO (f : α → OC I O (Option β)) : List α → OC I O (Option (List β))
  | [] => .ret (some [])
  | a :: l => obind (f a) fun b => obind (ocMapO f l) fun bs => .ret (some (b :: bs))

theorem ocMapO_run (G : I → O) (f : α → OC I O (Option β)) : ∀ l : List α,
    (ocMapO f l).run G = l.mapM (fun a => (f a).run G)
  | [] => rfl
  | a :: l => by
    rw [ocMapO, obind_run, List.mapM_cons]
    cases (f a).run G with
    | none => rfl
    | some b =>
      simp only [Option.bind_some, obind_run, ocMapO_run G f l]
      cases l.mapM (fun a => (f a).run G) <;> rfl

theorem ocMapO_bounded (f : α → OC I O (Option β)) (b : ℕ) : ∀ l : List α,
    (∀ a ∈ l, (f a).Bounded b) → (ocMapO f l).Bounded (l.length * b)
  | [], _ => trivial
  | a :: l, h => by
    show (obind (f a) fun c => obind (ocMapO f l) fun cs => OC.ret (some (c :: cs))).Bounded _
    refine OC.Bounded.mono (obind_bounded (h a (List.mem_cons_self ..)) fun c =>
      obind_bounded (ocMapO_bounded f b l fun x hx => h x (List.mem_cons_of_mem _ hx)) fun cs =>
        ret_bounded (I := I) (O := O) (some (c :: cs)) 0) ?_
    rw [List.length_cons, Nat.succ_mul]
    omega

/-- `List.foldl` by oracle computations. -/
def ocFoldl (f : β → α → OC I O β) : β → List α → OC I O β
  | b, [] => .ret b
  | b, a :: l => (f b a).bind fun b' => ocFoldl f b' l

theorem ocFoldl_run (G : I → O) (f : β → α → OC I O β) : ∀ (b : β) (l : List α),
    (ocFoldl f b l).run G = l.foldl (fun b a => (f b a).run G) b
  | b, [] => rfl
  | b, a :: l => by
    simp only [ocFoldl, OC.run_bind, ocFoldl_run G f _ l, List.foldl_cons]

theorem ocFoldl_bounded (f : β → α → OC I O β) (c : ℕ) (hf : ∀ b a, (f b a).Bounded c) :
    ∀ (b : β) (l : List α), (ocFoldl f b l).Bounded (l.length * c)
  | b, [] => trivial
  | b, a :: l => by
    show ((f b a).bind fun b' => ocFoldl f b' l).Bounded _
    refine OC.Bounded.mono (OC.Bounded.bind (hf b a) fun b' => ocFoldl_bounded f c hf b' l) ?_
    rw [List.length_cons, Nat.succ_mul]
    omega

end Gen

/-! ## 2. One hash input -/

section Hash

variable {L : ℕ}

/-- **One hash input by one query** (`liftH`: past `L` bytes the zero digest and no query). -/
abbrev hq (q : HIn) : OC (QB L) Dig Dig := liftHashOC (L := L) q

theorem hq_run (G : QB L → Dig) (q : HIn) : (hq q).run G = liftH G q := liftHashOC_run G q

theorem hq_bounded (q : HIn) : (hq (L := L) q).Bounded 1 := liftHashOC_bounded q

/-- The log of one hash input: its bounded query, or nothing past `L` bytes. -/
theorem hq_queries (G : QB L → Dig) (q : HIn) :
    OC.queries G (hq q) = if h : q.msg.length ≤ L then [(q.key, ⟨q.msg, h⟩)] else [] := by
  unfold hq liftHashOC
  by_cases h : q.msg.length ≤ L
  · simp only [h, ↓reduceDIte, OC.queries_ask]
    rfl
  · simp only [h, ↓reduceDIte]
    rfl

/-- `hq` followed by a pure step. -/
theorem hq_bind_bounded (q : HIn) {β : Type} (k : Dig → OC (QB L) Dig β) (b : ℕ) (hk : ∀ d, (k d).Bounded b) :
    ((hq (L := L) q).bind k).Bounded (1 + b) :=
  OC.Bounded.bind (hq_bounded q) hk

end Hash

/-! ## 3. Non-vacuity -/

section NonVac

/-- The empty message under no key (fits every bound). -/
def qlNcQ : HIn := ⟨none, []⟩

/-- **Failure fixture**: mapping `hq` over two inputs is NOT one query (both are asked). -/
theorem ncMap_not_bounded1 : ¬ (ocMap (hq (L := 64)) [qlNcQ, qlNcQ]).Bounded 1 := by
  intro h
  have h1 : ((ocMap (hq (L := 64)) [qlNcQ, qlNcQ])).Bounded 1 := h
  simp only [ocMap, hq, liftHashOC, qlNcQ, List.length_nil, Nat.zero_le, ↓reduceDIte, OC.bind, OC.Bounded] at h1
  exact h1 zeroDig

noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := True
  honestAccepts _ := (∀ G : QB 64 → Dig, (ocMap (hq (L := 64)) [qlNcQ, qlNcQ]).run G = [liftH G qlNcQ, liftH G qlNcQ])
    ∧ (ocMap (hq (L := 64)) [qlNcQ, qlNcQ]).Bounded 2 ∧ ¬ (ocMap (hq (L := 64)) [qlNcQ, qlNcQ]).Bounded 1

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), trivial, fun G => by rw [ocMap_run]; simp only [List.map_cons, List.map_nil, hq_run],
    ocMap_bounded _ 1 _ (fun _ _ => hq_bounded _), ncMap_not_bounded1⟩

end NonVac

end ZK60.Lib.SegmentRun.JPrivacy.QLBase
