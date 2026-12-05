/-
D102 step 7, lane J7 tower soundness, bridge B4 fourth piece (D63, profile J `w16b6j-dev-v1`): **the adaptive chain
prover**, so that `first_fs_nest`'s chain (`cChain … (heads (Aq.run H))`, heads a function of the prover's OUTPUT) can
carry the items J's verifier absorbs although some of them depend on earlier challenges.

**Why.** `first_fs_nest` (`FirstNest.lean`) bounds the chain `cChain C toT S H (heads (Aq.run H))` for ANY `q`-query
prover `Aq` and heads `heads : α → List It`. J's verifier absorbs data the prover does not send: the bind's batched
target `tgt` (from the bind's draws, `claimBatch`), the fold's final target and the old columns' targets (`blockT3`:
from the fold's point and the drawn positions), and every hand-off's `prev` (a new transcript's state before it
absorbs its parent: `anchorPrev`, `contextPrev`, `firstPrev`, all oracle values). So the heads cannot be a function of
the original prover's output alone. The standard remedy: the prover `Aq` runs the original prover `A`, then itself
hashes the chain, choosing each next head from `A`'s output AND the chain so far (`nxt`), and outputs the heads. Its
query count grows by the chain's length plus one.

* `chainOCFrom_run`: the verifier's hashing computes `chainFrom`;
* `adaptHeads` (the heads `nxt` chooses on the chain it builds, the oracle fixed), `adaptFrom`, **`adaptOC`** (`A`, the
  start query, then `n` adaptive heads, as an oracle computation);
* **`adaptFrom_run`**, **`adaptOC_run`**: `adaptOC`'s output is `(A.run H, adaptHeads …)`;
* **`adaptFrom_bounded`**, **`adaptOC_bounded`**: `adaptOC` makes at most `q + 1 + n·w` queries when `A` makes at most
  `q` and every step has at most `w` items;
* **`adaptHeads_next`**: every head of `adaptHeads` is `nxt`'s choice on the chain of the heads before it (the property
  the verifier's faithfulness is proved from); `adaptHeads_length`.

Generic in the chain encoding, the steps and `nxt`. No probability bound here (the bound is `first_fs_nest`'s, applied to
`adaptOC` with `q + 1 + n·w` queries).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JTowerSound.NestOps

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JTower

open ZK60.Sound

section Adapt

variable {It Q D α : Type} (C : ChainEnc It Q D) (S : Steps It)

/-- **The verifier's hashing computes the chain.** -/
theorem chainOCFrom_run (H : Q → D) : ∀ (τ : List (It × D)) (its : List It),
    (C.chainOCFrom (H C.start) τ its).run H = C.chainFrom H τ its
  | _, [] => rfl
  | τ, it :: its => chainOCFrom_run H (τ ++ [(it, H (C.link (C.lastD H τ) it))]) its

/-- **The adaptive heads**, the oracle fixed: at each of `n` turns, `nxt` chooses the next head from the prover's
output `o` and the chain so far, and the chain is extended by that head's step (`none`: stop). -/
def adaptHeads (H : Q → D) (nxt : α → List (It × D) → Option It) (o : α) : ℕ → List (It × D) → List It
  | 0, _ => []
  | n + 1, τ =>
    match nxt o τ with
    | none => []
    | some it => it :: adaptHeads H nxt o n (C.chainFrom H τ (S.items it))

/-- The adaptive extension as an oracle computation (`d0` the start digest), the heads so far `hs`. -/
def adaptFrom (nxt : α → List (It × D) → Option It) (o : α) (d0 : D) :
    ℕ → List It → List (It × D) → OC Q D (List It)
  | 0, hs, _ => .ret hs
  | n + 1, hs, τ =>
    match nxt o τ with
    | none => .ret hs
    | some it => OC.bind (C.chainOCFrom d0 τ (S.items it)) (fun τ' => adaptFrom nxt o d0 n (hs ++ [it]) τ')

/-- **The adaptive prover**: `A`, the start query, then `n` adaptive heads; its output is `A`'s and the heads. -/
def adaptOC (A : OC Q D α) (nxt : α → List (It × D) → Option It) (n : ℕ) : OC Q D (α × List It) :=
  OC.bind A (fun o => .ask C.start (fun d0 => OC.bind (adaptFrom C S nxt o d0 n [] []) (fun hs => .ret (o, hs))))

theorem adaptFrom_run (H : Q → D) (nxt : α → List (It × D) → Option It) (o : α) : ∀ (n : ℕ) (hs : List It)
    (τ : List (It × D)), (adaptFrom C S nxt o (H C.start) n hs τ).run H = hs ++ adaptHeads C S H nxt o n τ
  | 0, hs, τ => by simp [adaptFrom, adaptHeads, OC.run]
  | n + 1, hs, τ => by
    unfold adaptFrom adaptHeads
    rcases nxt o τ with _ | it
    · simp [OC.run]
    · simp only
      rw [OC.run_bind, chainOCFrom_run C H τ (S.items it), adaptFrom_run H nxt o n (hs ++ [it])]
      simp

/-- **The adaptive prover's output**: `A`'s output and the adaptive heads from the empty chain. -/
theorem adaptOC_run (H : Q → D) (A : OC Q D α) (nxt : α → List (It × D) → Option It) (n : ℕ) :
    (adaptOC C S A nxt n).run H = (A.run H, adaptHeads C S H nxt (A.run H) n []) := by
  unfold adaptOC
  rw [OC.run_bind]
  show (OC.bind (adaptFrom C S nxt (A.run H) (H C.start) n [] []) (fun hs => OC.ret (A.run H, hs))).run H = _
  rw [OC.run_bind, adaptFrom_run C S H nxt (A.run H) n [] []]
  rfl

theorem adaptFrom_bounded (nxt : α → List (It × D) → Option It) (o : α) (d0 : D) (w : ℕ)
    (hw : ∀ it, S.wd it ≤ w) : ∀ (n : ℕ) (hs : List It) (τ : List (It × D)),
    (adaptFrom C S nxt o d0 n hs τ).Bounded (n * w)
  | 0, hs, τ => by simp [adaptFrom, OC.Bounded]
  | n + 1, hs, τ => by
    unfold adaptFrom
    rcases nxt o τ with _ | it
    · simp [OC.Bounded]
    · simp only
      have h1 : (C.chainOCFrom d0 τ (S.items it)).Bounded w := by
        refine (C.chainOCFrom_bounded d0 τ (S.items it)).mono ?_
        rw [S.items_length]
        exact hw it
      have h2 := OC.Bounded.bind h1 (fun τ' => adaptFrom_bounded nxt o d0 w hw n (hs ++ [it]) τ')
      exact h2.mono (by rw [Nat.succ_mul]; omega)

/-- **The adaptive prover's query count**: `q + 1 + n·w`. -/
theorem adaptOC_bounded (A : OC Q D α) (q : ℕ) (hA : A.Bounded q) (nxt : α → List (It × D) → Option It) (n w : ℕ)
    (hw : ∀ it, S.wd it ≤ w) : (adaptOC C S A nxt n).Bounded (q + (1 + n * w)) := by
  unfold adaptOC
  refine OC.Bounded.bind hA (fun o => ?_)
  rw [show 1 + n * w = n * w + 1 by omega]
  intro d0
  have h := OC.Bounded.bind (k := fun hs => (OC.ret (o, hs) : OC Q D (α × List It))) (q := 0)
    (adaptFrom_bounded C S nxt o d0 w hw n [] []) (fun _ => trivial)
  simpa using h

/-- **Every adaptive head is `nxt`'s choice on the chain of the heads before it.** -/
theorem adaptHeads_next (H : Q → D) (nxt : α → List (It × D) → Option It) (o : α) : ∀ (n : ℕ) (τ : List (It × D))
    (pre : List It) (it : It) (post : List It), adaptHeads C S H nxt o n τ = pre ++ it :: post →
    nxt o (C.chainFrom H τ (pre.flatMap S.items)) = some it
  | 0, τ, pre, it, post, h => by simp [adaptHeads] at h
  | n + 1, τ, pre, it, post, h => by
    unfold adaptHeads at h
    rcases hn : nxt o τ with _ | it₀
    · rw [hn] at h
      simp at h
    · rw [hn] at h
      rcases pre with _ | ⟨p, pre⟩
      · simp only [List.nil_append, List.cons.injEq] at h
        obtain ⟨rfl, -⟩ := h
        simpa [ChainEnc.chainFrom] using hn
      · simp only [List.cons_append, List.cons.injEq] at h
        obtain ⟨rfl, h⟩ := h
        have := adaptHeads_next H nxt o n _ pre it post h
        rwa [List.flatMap_cons, C.chainFrom_append]

/-- At most `n` adaptive heads. -/
theorem adaptHeads_length (H : Q → D) (nxt : α → List (It × D) → Option It) (o : α) : ∀ (n : ℕ)
    (τ : List (It × D)), (adaptHeads C S H nxt o n τ).length ≤ n
  | 0, τ => by simp [adaptHeads]
  | n + 1, τ => by
    unfold adaptHeads
    rcases nxt o τ with _ | it
    · simp
    · simp only [List.length_cons]
      have := adaptHeads_length H nxt o n (C.chainFrom H τ (S.items it))
      omega

end Adapt

end ZK60.Lib.SegmentRun.JTower

namespace ZK60.Lib.SegmentRun.JTowerSound.Adapt

open ZK60.Sound ZK60.Lib.SegmentRun.JTower

/-- The fixture's chain: digests and items `Bool`, a query is the pair it links (the start: `none`). -/
def nvC : ChainEnc Bool (Option (Bool × Bool)) Bool where
  start := none
  link d it := some (d, it)
  ldec y := y
  ldec_link _ _ := rfl
  ldec_start := rfl

/-- The fixture's steps: one item each. -/
def nvS : Steps Bool where
  wd _ := 1
  wd_pos _ := Nat.one_pos
  cont it _ := it
  distinct _ i j hi hj _ := by omega

/-- The fixture's choice: the head `true` while the chain has fewer than two entries, then stop. -/
def nvNxt (_ : Unit) (τ : List (Bool × Bool)) : Option Bool := if τ.length < 2 then some true else none

/-- The component's non-vacuity (gate convention): the query bound `adaptOC_bounded` HOLDS for a concrete adaptive
prover (no queries of its own, three turns, steps of one item: `0 + (1 + 3·1)` queries), and on the constant oracle
`false` it outputs two heads (the choice stops itself after two entries, before the third turn). -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := (adaptOC nvC nvS (OC.ret ()) nvNxt 3).Bounded (0 + (1 + 3 * 1))
  honestAccepts _ := (adaptOC nvC nvS (OC.ret ()) nvNxt 3).run (fun _ => false) = ((), [true, true])

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨(), adaptOC_bounded nvC nvS (OC.ret ()) 0 trivial nvNxt 3 1 (fun _ => le_rfl), rfl⟩

end ZK60.Lib.SegmentRun.JTowerSound.Adapt
