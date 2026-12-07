/-
Route (b1), D110: the generic layer of the producer twins (item 2c): a count-threading stopping bind, and stages that
return position information next to their result.

The prover's stages commit trees and transcripts that a LATER stage re-asks (a later rung's replay re-asks the data
tree committed by the previous rung; the tower verifier's chain re-asks the rungs' replays). The re-asking stage names
those points by position, so a stage twin returns, next to its result, where it logged them (a value read off the
counts, which `bindC` hands to each continuation). Forgetting the tags then forgets that information too:

* **`obindC t c k`** (the stopping bind that threads the count: on `none` stop, on `some a` continue with `k a m`, `m`
  the count there), `run_obindC`, `rlog_obindC`, **`honest_obindC`** (honesty on the path taken);
* **`toOC_bindC_eq`**, **`toOC_obindC_eq`**: when every continuation forgets to the same computation whatever the
  count, the bind forgets to the untagged bind (`OC.bind`, `QLBase.obind`);
* **`fgt f t`** (forget the tags, then map the result by `f`), **`fgt_bindC_eq`**, **`fgt_obindC_eq`**: the same with
  the result mapped (`f = Option.map Prod.fst` drops a stage's position information; it maps `none` to `none`),
  `fgt_ret`. A stage twin `t` with `fgt (Option.map Prod.fst) t = S` FORGETS TO the stage `S`; a stage of the
  prover's query-log model (`pOC`'s parts) is matched this way, with no premise.

Fixture: a stage that commits one leaf (a fresh point) and returns the leaf's position, followed by a stage that
re-asks the leaf at that position: it forgets to the untagged stages, it is honest at every oracle and has one fresh
point. Failure fixture: re-asking at the position one past the returned one is not honest.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.B1TOCChain

set_option autoImplicit false

namespace ZK60.Lib.SegmentRun.JPrivacy.B1Tagged.TOC

open ZK60
open ZK60.Lib.SegmentRun.JPrivacy.QLBase (obind)

variable {Q D α β γ : Type}

/-! ## 1. The count-threading stopping bind -/

/-- The count-threading stopping continuation. -/
def oKC (k : α → ℕ → TOC Q D (Option β)) : Option α → ℕ → TOC Q D (Option β)
  | none, _ => ret none
  | some a, m => k a m

/-- **The stopping bind that threads the count.** -/
def obindC (t : TOC Q D (Option α)) (c : ℕ) (k : α → ℕ → TOC Q D (Option β)) : TOC Q D (Option β) :=
  bindC t c (oKC k)

theorem run_obindC (H : Q → D) (t : TOC Q D (Option α)) (c : ℕ) (k : α → ℕ → TOC Q D (Option β)) :
    (obindC t c k).run H = (t.run H).bind fun a => (k a (c + (rlog H t).length)).run H := by
  unfold obindC
  rw [run_bindC]
  cases t.run H <;> rfl

theorem rlog_obindC (H : Q → D) (t : TOC Q D (Option α)) (c : ℕ) (k : α → ℕ → TOC Q D (Option β)) :
    rlog H (obindC t c k) = rlog H t ++ ((t.run H).map fun a => rlog H (k a (c + (rlog H t).length))).getD [] := by
  unfold obindC
  rw [rlog_bindC]
  cases t.run H <;> rfl

/-- **Honesty of the count-threading stopping bind** on the path taken. -/
theorem honest_obindC [Inhabited Q] (H : Q → D) (t : TOC Q D (Option α)) (c : ℕ) (k : α → ℕ → TOC Q D (Option β))
    (log : List Q) :
    Honest H (obindC t c k) log ↔
      Honest H t log ∧ ∀ a, t.run H = some a → Honest H (k a (c + (rlog H t).length)) (log ++ rlog H t) := by
  unfold obindC
  rw [honest_bindC]
  cases t.run H with
  | none => simp [oKC, Honest]
  | some a => simp [oKC]

/-! ## 2. Forgetting the tags of a bind -/

/-- **A bind whose continuations forget to `G` at every count forgets to `OC.bind`.** -/
theorem toOC_bindC_eq {G : α → OC Q D β} : ∀ (t : TOC Q D α) (c : ℕ) (k : α → ℕ → TOC Q D β),
    (∀ a m, toOC (k a m) = G a) → toOC (bindC t c k) = (toOC t).bind G
  | ret a, c, _, h => h a c
  | fresh q k', c, k, h => by
    show OC.ask q (fun d => toOC (bindC (k' d) (c + 1) k)) = OC.ask q fun d => (toOC (k' d)).bind G
    congr 1
    funext d
    exact toOC_bindC_eq (k' d) (c + 1) k h
  | again _ q k', c, k, h => by
    show OC.ask q (fun d => toOC (bindC (k' d) c k)) = OC.ask q fun d => (toOC (k' d)).bind G
    congr 1
    funext d
    exact toOC_bindC_eq (k' d) c k h

/-- **The count-threading stopping bind forgets to `QLBase.obind`.** -/
theorem toOC_obindC_eq {A : OC Q D (Option α)} {K : α → OC Q D (Option β)} (t : TOC Q D (Option α)) (c : ℕ)
    (k : α → ℕ → TOC Q D (Option β)) (ht : toOC t = A) (hk : ∀ a m, toOC (k a m) = K a) :
    toOC (obindC t c k) = obind A K := by
  unfold obindC obind
  rw [toOC_bindC_eq (G := fun o => match o with | none => .ret none | some a => K a) t c (oKC k) (fun o m => by
    cases o with
    | none => rfl
    | some a => exact hk a m), ht]
  congr 1

/-- **Forget the tags, then map the result.** -/
def fgt (f : α → β) (t : TOC Q D α) : OC Q D β := (toOC t).bind fun a => .ret (f a)

theorem fgt_ret (f : α → β) (a : α) : fgt (Q := Q) (D := D) f (ret a) = .ret (f a) := rfl

theorem fgt_bindC_eq {f : β → γ} {G : α → OC Q D γ} : ∀ (t : TOC Q D α) (c : ℕ) (k : α → ℕ → TOC Q D β),
    (∀ a m, fgt f (k a m) = G a) → fgt f (bindC t c k) = (toOC t).bind G
  | ret a, c, _, h => h a c
  | fresh q k', c, k, h => by
    show OC.ask q (fun d => fgt f (bindC (k' d) (c + 1) k)) = OC.ask q fun d => (toOC (k' d)).bind G
    congr 1
    funext d
    exact fgt_bindC_eq (k' d) (c + 1) k h
  | again _ q k', c, k, h => by
    show OC.ask q (fun d => fgt f (bindC (k' d) c k)) = OC.ask q fun d => (toOC (k' d)).bind G
    congr 1
    funext d
    exact fgt_bindC_eq (k' d) c k h

/-- **A stopping bind whose continuations forget (mapped) to `K`** forgets to `QLBase.obind`, when the map keeps
`none`. -/
theorem fgt_obindC_eq {f : Option β → Option γ} (hf : f none = none) {A : OC Q D (Option α)}
    {K : α → OC Q D (Option γ)} (t : TOC Q D (Option α)) (c : ℕ) (k : α → ℕ → TOC Q D (Option β)) (ht : toOC t = A)
    (hk : ∀ a m, fgt f (k a m) = K a) : fgt f (obindC t c k) = obind A K := by
  unfold obindC obind
  rw [fgt_bindC_eq (G := fun o => match o with | none => .ret none | some a => K a) t c (oKC k) (fun o m => by
    cases o with
    | none =>
      show OC.ret (f none) = OC.ret none
      rw [hf]
    | some a => exact hk a m), ht]
  congr 1

/-- The plain bind of a mapped forget. -/
theorem fgt_bindC_ofOC {f : β → γ} {G : α → OC Q D γ} (A : OC Q D α) (c : ℕ) (k : α → ℕ → TOC Q D β)
    (hk : ∀ a m, fgt f (k a m) = G a) : fgt f (bindC (ofOC A) c k) = A.bind G := by
  rw [fgt_bindC_eq (ofOC A) c k hk, toOC_ofOC]

theorem b1_oc_bind_assoc (A : OC Q D α) (f : α → OC Q D β) (g : β → OC Q D γ) :
    (A.bind f).bind g = A.bind fun a => (f a).bind g := by
  induction A with
  | ret a => rfl
  | ask i k ih => simp only [OC.bind, ih]

/-- A stopping continuation reading only the result's first part sees the mapped forget. -/
theorem obind_fgt_fst {δ : Type} (T : TOC Q D (Option (α × δ))) (K : α → OC Q D (Option β)) :
    obind (toOC T) (fun x => K x.1) = obind (fgt (Option.map Prod.fst) T) K := by
  unfold fgt obind
  rw [b1_oc_bind_assoc]
  congr 1
  funext o
  cases o <;> rfl

/-- **Composition with a stage that returns position information**: if the stage twin forgets to `S` and every
continuation forgets to `K` of the result's first part, the bind forgets to `QLBase.obind S K`. -/
theorem toOC_obindC_fst {δ : Type} {S : OC Q D (Option α)} {K : α → OC Q D (Option β)} (T : TOC Q D (Option (α × δ)))
    (c : ℕ) (k : α × δ → ℕ → TOC Q D (Option β)) (hT : fgt (Option.map Prod.fst) T = S)
    (hk : ∀ x m, toOC (k x m) = K x.1) : toOC (obindC T c k) = obind S K := by
  rw [toOC_obindC_eq (K := fun x => K x.1) T c k rfl hk, obind_fgt_fst, hT]

/-- The same with the result mapped. -/
theorem fgt_obindC_fst {δ : Type} {f : Option β → Option γ} (hf : f none = none) {S : OC Q D (Option α)}
    {K : α → OC Q D (Option γ)} (T : TOC Q D (Option (α × δ))) (c : ℕ) (k : α × δ → ℕ → TOC Q D (Option β))
    (hT : fgt (Option.map Prod.fst) T = S) (hk : ∀ x m, fgt f (k x m) = K x.1) : fgt f (obindC T c k) = obind S K := by
  rw [fgt_obindC_eq hf (K := fun x => K x.1) T c k rfl hk, obind_fgt_fst, hT]

end ZK60.Lib.SegmentRun.JPrivacy.B1Tagged.TOC

/-! ## 3. Fixture and failure fixture -/

namespace ZK60.Lib.SegmentRun.JPrivacy.B1TOCProd

open ZK60
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)
open ZK60.Lib.SegmentRun.JPrivacy.QLBase (obind)
open ZK60.Lib.SegmentRun.JPrivacy.B1Tagged
open ZK60.Lib.SegmentRun.JPrivacy.B1Tagged.TOC

/-- The untagged commit stage: one leaf; refuse on a `false` answer. -/
def pcCommit : OC TQ Bool (Option Bool) := .ask (0, true, true) fun a => .ret (if a then some a else none)

/-- Its twin returns the leaf's position (the count at its start). -/
def pcCommitT (c : ℕ) : TOC TQ Bool (Option (Bool × ℕ)) :=
  obindC (ofOC pcCommit) c fun a _ => ret (some (a, c))

/-- The untagged pair of stages: commit, then re-ask the leaf. -/
def pcPair : OC TQ Bool (Option Bool) := obind pcCommit fun _ => .ask (0, true, true) fun d => .ret (some d)

/-- The twin pair: the second stage re-asks the leaf at the position the first returned, shifted by `s`. -/
def pcPairT (s : ℕ) : TOC TQ Bool (Option Bool) :=
  obindC (pcCommitT 0) 0 fun x _ => .again (x.2 + s) (0, true, true) fun d => ret (some d)

theorem pcCommit_obind : obind pcCommit (fun a => .ret (some a)) = pcCommit := by
  unfold pcCommit obind
  simp only [OC.bind]
  congr 1
  funext a
  cases a <;> rfl

theorem pcCommitT_fgt (c : ℕ) : fgt (Option.map Prod.fst) (pcCommitT c) = pcCommit := by
  unfold pcCommitT
  exact (fgt_obindC_eq rfl (K := fun a => .ret (some a)) _ c _ (toOC_ofOC _) fun _ _ => rfl).trans pcCommit_obind

theorem pcPairT_toOC (s : ℕ) : toOC (pcPairT s) = pcPair :=
  toOC_obindC_fst _ 0 _ (pcCommitT_fgt 0) fun _ _ => rfl

theorem pcPairT_honest (H : TQ → Bool) : Honest H (pcPairT 0) [] := by
  cases h : H (0, true, true) <;>
    simp [pcPairT, pcCommitT, obindC, oKC, bindC, ofOC, pcCommit, Honest, h]

theorem pcPairT_fresh (H : TQ → Bool) : (rlog H (pcPairT 0)).length = 1 := by
  cases h : H (0, true, true) <;>
    simp [pcPairT, pcCommitT, obindC, oKC, bindC, ofOC, pcCommit, rlog, h]

/-- **Failure fixture**: re-asking one past the returned position is not honest. -/
theorem pcPairT_shift_not_honest : ¬ Honest (fun _ => true) (pcPairT 1) [] := by
  simp [pcPairT, pcCommitT, obindC, oKC, bindC, ofOC, pcCommit, Honest]

/-- **Non-vacuity**: a stage returning its leaf's position, followed by a re-ask at that position, forgets to the
untagged stages, is honest at every oracle and has one fresh point; the failure control: a re-ask one past the returned
position is not honest. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := ℕ
  premises s := s = 0
  honestAccepts s := (fgt (Option.map Prod.fst) (pcCommitT 0) = pcCommit ∧ toOC (pcPairT s) = pcPair) ∧
    (∀ H : TQ → Bool, Honest H (pcPairT s) [] ∧ (rlog H (pcPairT s)).length = 1) ∧
    ¬ Honest (fun _ => true) (pcPairT (s + 1)) []

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨(0 : ℕ), rfl, ⟨pcCommitT_fgt 0, pcPairT_toOC 0⟩, fun H => ⟨pcPairT_honest H, pcPairT_fresh H⟩,
    pcPairT_shift_not_honest⟩

end ZK60.Lib.SegmentRun.JPrivacy.B1TOCProd
