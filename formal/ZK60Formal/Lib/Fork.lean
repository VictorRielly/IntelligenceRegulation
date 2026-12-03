/-
D102 step 1 (`ZK60_D102_LEAN_COMPONENTS.md` §3.2, "Trees"): **components on a tree of chains** (`fork`), the D55
fork-join and J's nested transcripts, on `FSTreeRbr.lean`'s `fs_tree_sound`.

A tree (`Tree`: forks, then a join whose head the verifier computes from the forks' chains) carries one component per
branch. Each branch component's rounds and widths are the tree's; its state is the branch state; its acceptance is
the branch's acceptance.

* `IOPComponent.toRbrWide`: a component whose every round error is within `ε` is `RbrWide` with `ε` (the form the tree
  theorem takes; the tree count is the coarse `(q + ℓT)·ε`, as `fs_tree_sound`'s; a path-wise tree theorem is not in
  the tree yet).
* **`fork_sound`**: for a tree whose branches are components (`hn`, `hw`), hashed through a codec on any chain (the
  code's `chainEncB`; D103: the earlier form took a `ChainEnc (TItem ..)` with `[Fintype Q]`, which cannot exist), a
  false statement dooming some fork at its start (`hstart`), and a doomed accepted fork dooming the join's start
  (`hhand`): a `q`-query prover gets the tree verifier to accept a false statement with probability at most `(q + ℓT)·ε + collBound (q + ℓT) + collBound (q + ℓT + 1)`;
  the join's `hfinal` premise is DISCHARGED from the join component's `final`.
* `fork_budget`: the tree's error as a budget term, a function of the parameters `(q, ε)` (D103).
* **Non-vacuity**: `IOPComponent.toRbrWide` at `trivialIOP` (`trivial_toRbrWide`), and `forkErr_mono` (the tree's
  error grows with the query count: the term is not a constant).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.IOPComponent
import ZK60Formal.FSTreeRbr
import ZK60Formal.FSTreeCodec
import ZK60Formal.FSComposeBlock
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false

namespace ZK60.Lib

open scoped ENNReal
open ZK60.Sound

namespace IOPComponent

variable {Stmt Msg D : Type} [Fintype D] [Nonempty D]

/-- **A component whose round errors are all within `ε` is round-by-round sound with `ε`.** -/
theorem toRbrWide (c : IOPComponent Stmt Msg D) (ε : ℝ≥0∞) (h : ∀ i, i < c.rounds → c.err i ≤ ε) :
    RbrWide c.rounds c.width c.state ε where
  round x τ m hτ hns := (c.rbr.round x τ m hτ hns).trans (h τ.length hτ)

end IOPComponent

/-- **The tree's error term**, a function of the query count and the per-round rate, for the tree's query budget
`ℓT` and digest type `D`. -/
noncomputable def forkErr (D : Type) [Fintype D] (ℓT : ℕ) (q : ℕ) (ε : ℝ≥0∞) : ℝ≥0∞ :=
  ((q + ℓT : ℕ) : ℝ≥0∞) * ε + collBound (q + ℓT) D + collBound (q + ℓT + 1) D

/-- **The tree's error as a budget term** over the parameters `(q, ε)`. -/
noncomputable def fork_budget (D : Type) [Fintype D] (ℓT : ℕ) : Budget (ℕ × ℝ≥0∞) :=
  [⟨"tree (fork/join)", fun θ => forkErr D ℓT θ.1 θ.2⟩]

section ForkSound

variable {X J M D B Q : Type} [Fintype Q] [DecidableEq Q] [Fintype D] [Nonempty D] [DecidableEq D]

/-- **Fiat–Shamir soundness of components on a tree of code chains** (`FSTreeCodec.lean`'s `fs_tree_codec_sound` with
each branch a component). The tree's items are hashed through a codec faithful below every branch's last squeeze counter
on any chain `C`, e.g. the code's `ZK60.Exec.chainEncB` (`nonVacuity` instantiates it). D103 fix: the earlier form took
a `ChainEnc (TItem ..)` on a finite oracle domain, which cannot exist. -/
theorem fork_sound (T : Tree X J M D B) {It : Type} {K : ℕ} (cd : PCodec (X ⊕ J) M It K)
    (hK : ∀ b, ctr (T.w b) (T.n b) ≤ K) (C : ChainEnc It Q D) {Mf : Type} {Lg : X → Prop}
    (comp : B → IOPComponent (X × J) M D) (hn : ∀ b, T.n b = (comp b).rounds) (hw : ∀ b, T.w b = (comp b).width)
    (ε : ℝ≥0∞) (hε : ∀ b i, i < (comp b).rounds → (comp b).err i ≤ ε)
    (accF : ℕ → X × J → List (M × List D) → Mf → Prop)
    (hstart : ∀ x, ¬ Lg x → ∃ k < T.nf, ¬ (comp (T.fk k)).state (x, T.fkHead k) [])
    (hhand : ∀ x (τs : List (List (TItem X J M × D))) k τ ptr mf, k < T.nf → τs[k]? = some τ →
      T.decode (T.fk k) τ = some (ptr, none, []) → ptr.length = T.n (T.fk k) →
      ¬ (comp (T.fk k)).state (x, T.fkHead k) ptr → accF k (x, T.fkHead k) ptr mf →
        ¬ (comp T.jn).state (x, T.joinOf x τs) [])
    (q : ℕ) (A : OC Q D (X × (ℕ → List M) × List M × Mf)) (hA : A.Bounded q) :
    prH (fun H => ¬ Lg (A.run H).1
        ∧ T.AcceptsC cd C accF (fun xj ptr (_ : Mf) => (comp T.jn).accepts xj ptr) H (A.run H).1 (A.run H).2.1
          (A.run H).2.2.1 (A.run H).2.2.2)
      ≤ forkErr D T.ℓT q ε := by
  refine T.fs_tree_codec_sound cd C hK accF _ (fun b => (comp b).state) ε (fun b => ?_) hstart hhand
    (fun x j ptr mf hl hns ha => hns ((comp T.jn).final (x, j) ptr (by rw [← hn]; exact hl) ha)) q A hA
  rw [hn b, hw b]
  exact (comp b).toRbrWide ε (hε b)

end ForkSound

/-! ## Non-vacuity -/

/-- **A zero-round component is round-by-round sound with any `ε`.** -/
theorem trivial_toRbrWide {Stmt Msg D : Type} [Fintype D] [Nonempty D] (lang : Stmt → Prop) (ε : ℝ≥0∞) :
    RbrWide 0 (fun _ => 1) (fun x (_ : List (Msg × List D)) => lang x) ε :=
  (trivialIOP (Msg := Msg) (D := D) lang).toRbrWide ε (fun i hi => absurd hi (Nat.not_lt_zero i))

/-- **The tree's error term grows with the query count**: the term is not a constant. -/
theorem forkErr_mono (D : Type) [Fintype D] (ℓT : ℕ) {q q' : ℕ} (h : q ≤ q') (ε : ℝ≥0∞) :
    forkErr D ℓT q ε ≤ forkErr D ℓT q' ε := by
  unfold forkErr
  refine add_le_add (add_le_add (mul_le_mul' ?_ le_rfl) (collBound_mono (by omega))) (collBound_mono (by omega))
  exact_mod_cast (by omega : q + ℓT ≤ q' + ℓT)


/-! ## The code-chain instance -/

/-- **A one-fork tree** on bits: fork `0` is branch `false` with head `false`, the join is branch `true` with head
`true`; zero-round branches. -/
def bitTree : Tree Bool Bool Unit ZK60.Exec.Dig Bool where
  nf := 1
  fk _ := false
  jn := true
  fkHead _ := false
  joinOf _ _ := true
  brOf := id
  br_fk _ := rfl
  br_jn _ _ := rfl
  n _ := 0
  w _ _ := 1
  w_pos _ _ := Nat.one_pos
  hasMsg _ _ := false
  m₀ := ()

/-- The tree's items as the code's: the trunk bit (label `"x"`), a head bit (label `"j"`), the message (label `"m"`),
a squeeze counter. -/
def treeCodecItem : PItem (Bool ⊕ Bool) Unit → ZK60.Exec.TItem
  | .stmt (.inl b) => .absorb [120] [if b then 1 else 0]
  | .stmt (.inr j) => .absorb [106] [if j then 1 else 0]
  | .msg _ => .absorb [109] []
  | .sq c => .squeeze (UInt64.ofNat c)

theorem treeCodecItem_ok : ∀ p, (treeCodecItem p).Ok ∧ (treeCodecItem p).len ≤ 64
  | .stmt (.inl b) => by cases b <;> simp [treeCodecItem, ZK60.Exec.TItem.Ok, ZK60.Exec.TItem.len]
  | .stmt (.inr j) => by cases j <;> simp [treeCodecItem, ZK60.Exec.TItem.Ok, ZK60.Exec.TItem.len]
  | .msg _ => by simp [treeCodecItem, ZK60.Exec.TItem.Ok, ZK60.Exec.TItem.len]
  | .sq _ => by simp [treeCodecItem, ZK60.Exec.TItem.Ok, ZK60.Exec.TItem.len]

/-- **The codec of the tree's items into the code's items of at most 64 bytes**, faithful below `2^64`. -/
def treeCodec : PCodec (Bool ⊕ Bool) Unit (ZK60.Exec.ItB 64) (2 ^ 64) where
  enc p := ⟨treeCodecItem p, treeCodecItem_ok p⟩
  view it := match it.1 with
    | .squeeze c => .sq c.toNat
    | .absorb l x => if l = [109] then .msg () else if l = [106] then .stmt (.inr (decide (x = [1])))
        else .stmt (.inl (decide (x = [1])))
  view_stmt xj := by rcases xj with (b | b) <;> cases b <;> rfl
  view_msg _ := rfl
  view_sq c hc := by
    show PItem.sq (UInt64.ofNat c).toNat = PItem.sq c
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hc]

/-- The branch components: zero rounds, the claim "the trunk bit is set". -/
def bitTreeComp (_ : Bool) : IOPComponent (Bool × Bool) Unit ZK60.Exec.Dig :=
  trivialIOP (fun xj : Bool × Bool => xj.1 = true)

/-! ## The standard non-vacuity witness (D103 gate convention, `Lib/NonVacuity.lean`) -/

namespace Fork

/-- **Premises and honest acceptance of `fork_sound` on the code's chains.** The fixture is an oracle `G` on `QB 64`.
The premises are `fork_sound`'s for `bitTree` with the components `bitTreeComp` (`hn`, `hw`), `treeCodec` faithful below
every branch's last squeeze counter (`hK`), and every round error within `ε = 0` (`hε`). Honest acceptance: the tree
verifier on `bitChain` (`chainEncB` on `QB 64`) under `G` accepts the honest run (trunk bit `true`, no messages): the
fork and the join, their heads computed by the verifier, read back as whole transcripts their verifiers accept. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := ZK60.Exec.QB 64 → ZK60.Exec.Dig
  premises _ := (∀ b, bitTree.n b = (bitTreeComp b).rounds ∧ bitTree.w b = (bitTreeComp b).width)
    ∧ (∀ b, ctr (bitTree.w b) (bitTree.n b) ≤ 2 ^ 64)
    ∧ ∀ b i, i < (bitTreeComp b).rounds → (bitTreeComp b).err i ≤ 0
  honestAccepts G := bitTree.AcceptsC treeCodec bitChain (fun _ xj (_ : List (Unit × List ZK60.Exec.Dig)) (_ : Unit) => xj.1 = true)
    (fun xj ptr (_ : Unit) => (bitTreeComp bitTree.jn).accepts xj ptr) G true (fun _ => []) [] ()

/-- The honest run is accepted (here under the constant oracle; the proof reads no digest). -/
theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  refine ⟨fun _ => List.Vector.replicate 32 0, ⟨fun _ => ⟨rfl, rfl⟩, fun _ => Nat.zero_le _,
    fun _ i hi => absurd hi (Nat.not_lt_zero i)⟩, fun k hk => ?_, rfl, _, rfl, rfl⟩
  obtain rfl : k = 0 := by
    have : k < 1 := hk
    omega
  exact ⟨rfl, _, rfl, rfl⟩

/-- The zero-query prover of the fixture: the false trunk bit `false`, no messages. -/
def bitTreeProver : OC (ZK60.Exec.QB 64) ZK60.Exec.Dig (Bool × (ℕ → List Unit) × List Unit × Unit) :=
  .ret (false, fun _ => [], [], ())

/-- **`fork_sound` applied on the fixture** (review item, Sol 13:44:21Z): `bitTree` with the components `bitTreeComp`,
`treeCodec` on `bitChain`, the language "the trunk bit is set", the zero-query prover `bitTreeProver` (`A.Bounded 0`);
`hstart` (a false trunk dooms fork `0` at its start) and `hhand` (a doomed fork dooms the join: both states read the
trunk bit) discharged. -/
theorem fork_sound_fixture :
    prH (fun H => ¬ ((bitTreeProver.run H).1 = true)
        ∧ bitTree.AcceptsC treeCodec bitChain
          (fun _ xj (_ : List (Unit × List ZK60.Exec.Dig)) (_ : Unit) => xj.1 = true)
          (fun xj ptr (_ : Unit) => (bitTreeComp bitTree.jn).accepts xj ptr) H (bitTreeProver.run H).1
          (bitTreeProver.run H).2.1 (bitTreeProver.run H).2.2.1 (bitTreeProver.run H).2.2.2)
      ≤ forkErr ZK60.Exec.Dig bitTree.ℓT 0 0 :=
  fork_sound (Lg := fun x : Bool => x = true) bitTree treeCodec (fun _ => Nat.zero_le _) bitChain bitTreeComp
    (fun _ => rfl) (fun _ => rfl) 0 (fun _ i hi => absurd hi (Nat.not_lt_zero i))
    (fun _ xj (_ : List (Unit × List ZK60.Exec.Dig)) (_ : Unit) => xj.1 = true)
    (fun _ hx => ⟨0, by decide, hx⟩) (fun _ _ _ _ _ _ _ _ _ _ hns _ => hns) 0 bitTreeProver trivial

end Fork

end ZK60.Lib
