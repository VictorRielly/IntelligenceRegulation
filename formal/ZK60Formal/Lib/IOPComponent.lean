/-
D102 step 1 (`ZK60_D102_LEAN_COMPONENTS.md` §3.1, §3.2): **the public-coin component and its sequential composition**,
the soundness core.

An `IOPComponent` bundles a public-coin protocol's round schedule (`rounds`, vector-challenge `width`s, `hasMsg`), the
claim it certifies (`lang`), its round-by-round state (`state`), its per-round errors (`err`, a function of the round
index, so a profile's budget is computed from it, D103), the round-by-round soundness proof (`rbr`, `RbrWideT`), the
start condition (a false claim starts doomed) and its verifier predicate (`accepts`, which implies the final state).
It generalizes `SubProt`/`SubProtP` (`FSCompose.lean`, `FSPathSched.lean`) and `RungRd`/`rungSt` (`B6bFirstFS.lean`).

* **`IOPComponent.fs_sound`**: Fiat–Shamir on one code chain with the path-wise count (`FSCodec.lean`'s
  `fs_codec_sound_of_rbrWideT`): a false claim is accepted with probability at most `q·εmax + Σ_{i < rounds} err i +
  coll`. The items are hashed through a codec (`PCodec`) on any `ChainEnc It Q D`, e.g. `ZK60.Exec.chainEncB`. (D103:
  the earlier form took a `ChainEnc (PItem ..)` with `[Fintype Q]`, which cannot exist.)
* `IOPComponent.budget`: the component's errors as a `Budget` (`Lib/Budget.lean`); `budget_total`: its total is the
  query-free term.
* **`IOPComponent.seq`**: two components on one transcript, the second's statement the first's statement and
  transcript, with a hand-off (`hand`: the second starting alive means the first ended alive). `seq_rbr`: the
  composition is round-by-round sound with each round at its own error; `seq_budget`: its budget is the two budgets
  appended. `B6bFirstPath.lean`'s bind-then-child is the instance with a one-round first component.
* **Non-vacuity**: `trivialIOP` (zero rounds, `lang` any decidable claim: its `accepts` is exactly `lang`), and
  `trivialIOP_accepts_iff`, `trivialIOP_not_accepts` (the predicate has content: a false claim is not accepted).
  `nonVacuity` instantiates `fs_sound`'s premises on the code's chain: `oneRoundIOP` (one message, one squeeze),
  `bitCodec` into `ItB 64`, `bitChain` (`chainEncB` on `QB 64`), and the honest run accepted under every oracle.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.FSPathRbr
import ZK60Formal.FSPath
import ZK60Formal.FSCodec
import ZK60Formal.ExecSumcheckFS
import ZK60Formal.FSCodecBytes
import ZK60Formal.Lib.Budget
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false

namespace ZK60.Lib

open scoped ENNReal
open Finset ZK60.Sound

/-- **A public-coin component** (the soundness core of D102's `IOPComponent`). -/
structure IOPComponent (Stmt Msg D : Type) [Fintype D] [Nonempty D] where
  rounds : ℕ
  width : ℕ → ℕ
  width_pos : ∀ i, 0 < width i
  hasMsg : ℕ → Bool
  lang : Stmt → Prop
  state : Stmt → List (Msg × List D) → Prop
  err : ℕ → ℝ≥0∞
  rbr : RbrWideT rounds width state (fun _ τ _ => err τ.length)
  start : ∀ x, ¬ lang x → ¬ state x []
  accepts : Stmt → List (Msg × List D) → Prop
  final : ∀ x τ, τ.length = rounds → accepts x τ → state x τ

namespace IOPComponent

variable {Stmt Msg D : Type} [Fintype D] [Nonempty D]

/-- **The component's errors as a budget** (round `i`'s term `err i`). -/
noncomputable def budget (c : IOPComponent Stmt Msg D) : Budget Unit :=
  (List.range c.rounds).map (fun i => ⟨"round " ++ toString i, fun _ => c.err i⟩)

/-- A list sum over `List.range` is the `Finset.range` sum. -/
theorem lsum_map_range (f : ℕ → ℝ≥0∞) : ∀ n, ((List.range n).map f).sum = ∑ i ∈ range n, f i
  | 0 => by simp
  | n + 1 => by rw [List.range_succ, List.map_append, List.sum_append, lsum_map_range f n, Finset.sum_range_succ]; simp

theorem budget_total (c : IOPComponent Stmt Msg D) : c.budget.total () = ∑ i ∈ range c.rounds, c.err i := by
  unfold budget Budget.total
  rw [List.map_map]
  exact lsum_map_range (fun i => c.err i) c.rounds

/-- The errors summed along any transcript of at most `rounds` rounds. -/
theorem trSum_le (c : IOPComponent Stmt Msg D) (x : Stmt) (τ : List (Msg × List D)) (hτ : τ.length ≤ c.rounds) :
    trSumFrom (fun (_ : Stmt) (τ : List (Msg × List D)) (_ : Msg) => c.err τ.length) x [] τ
      ≤ ∑ i ∈ range c.rounds, c.err i := by
  refine (trSum_le_along _ x c.err [] τ (fun j hj => ?_)).trans ?_
  · exact le_of_eq (by simp [min_eq_left hj.le])
  · simp only [List.length_nil, zero_add]
    exact Finset.sum_le_sum_of_subset (range_subset_range.mpr hτ)

variable {Q : Type} [Fintype Q] [DecidableEq Q] [DecidableEq D]

/-- **Fiat–Shamir soundness of a component on one code chain, path-wise.** The component's items are hashed through a
codec faithful below its last squeeze counter (`ctr width rounds ≤ K`) on any chain `C`, for instance the code's
`ZK60.Exec.chainEncB` on `ItB L` / `QB L` (`nonVacuity` instantiates it): a false claim is accepted with probability at
most `q·εmax + Σ_{i < rounds} err i + coll` (`fs_codec_sound_of_rbrWideT`). D103 fix: the earlier form took a
`ChainEnc (PItem ..)` on a finite oracle domain, which cannot exist. -/
theorem fs_sound (c : IOPComponent Stmt Msg D) {It : Type} {K : ℕ} (cd : PCodec Stmt Msg It K)
    (hK : ctr c.width c.rounds ≤ K) (C : ChainEnc It Q D) {Mf : Type} (m₀ : Msg)
    (εmax : ℝ≥0∞) (hε : ∀ i, i < c.rounds → c.err i ≤ εmax) (q : ℕ) (A : OC Q D (Stmt × List Msg × Mf))
    (hA : A.Bounded q) :
    prH (fun H => ¬ c.lang (A.run H).1
        ∧ cd.acceptsW c.rounds c.width c.width_pos c.hasMsg m₀ (fun x τ (_ : Mf) => c.accepts x τ) C H
          (A.run H).1 (A.run H).2.1 (A.run H).2.2)
      ≤ (q : ℝ≥0∞) * εmax + ∑ i ∈ range c.rounds, c.err i
        + collBound (q + ℓW c.rounds c.width + 1) D + collBound (q + ℓW c.rounds c.width + 1 + 1) D :=
  fs_codec_sound_of_rbrWideT (hasMsg := c.hasMsg) (m₀ := m₀) c.width_pos cd hK C c.rbr εmax
    (fun _ τ _ hτ => hε τ.length hτ) _ (fun x τ hτ => c.trSum_le x τ hτ) c.start
    (fun x τ _ hl hns ha => hns (c.final x τ hl ha)) q A hA

end IOPComponent

/-! ## Sequential composition with a hand-off -/

section Seq

variable {Stmt Msg D : Type} [Fintype D] [Nonempty D]

/-- The composed widths, errors, message flags: the first component's rounds, then the second's. -/
def seqW (n₁ : ℕ) (w₁ w₂ : ℕ → ℕ) : ℕ → ℕ := fun i => if i < n₁ then w₁ i else w₂ (i - n₁)

noncomputable def seqE (n₁ : ℕ) (e₁ e₂ : ℕ → ℝ≥0∞) : ℕ → ℝ≥0∞ := fun i => if i < n₁ then e₁ i else e₂ (i - n₁)

def seqM (n₁ : ℕ) (m₁ m₂ : ℕ → Bool) : ℕ → Bool := fun i => if i < n₁ then m₁ i else m₂ (i - n₁)

/-- **The composed state**: the first component's on its own rounds; after them, the second's on the statement and
the first's transcript, read on the rounds after. -/
def seqSt (n₁ : ℕ) (S₁ : Stmt → List (Msg × List D) → Prop)
    (S₂ : Stmt × List (Msg × List D) → List (Msg × List D) → Prop) (x : Stmt) (τ : List (Msg × List D)) : Prop :=
  if τ.length ≤ n₁ then S₁ x τ else S₂ (x, τ.take n₁) (τ.drop n₁)

/-- **The sequential composition is round by round, each round at its own error.** -/
theorem seq_rbr (c₁ : IOPComponent Stmt Msg D) (c₂ : IOPComponent (Stmt × List (Msg × List D)) Msg D)
    (hand : ∀ x τ₁, τ₁.length = c₁.rounds → c₂.state (x, τ₁) [] → c₁.state x τ₁) :
    RbrWideT (c₁.rounds + c₂.rounds) (seqW c₁.rounds c₁.width c₂.width) (seqSt c₁.rounds c₁.state c₂.state)
      (fun _ τ _ => seqE c₁.rounds c₁.err c₂.err τ.length) where
  round x τ m hτ hns := by
    by_cases hlt : τ.length < c₁.rounds
    · -- a round of the first component
      have hns' : ¬ c₁.state x τ := by
        simpa [seqSt, show τ.length ≤ c₁.rounds by omega] using hns
      have hw : seqW c₁.rounds c₁.width c₂.width τ.length = c₁.width τ.length := by simp [seqW, hlt]
      have he : seqE c₁.rounds c₁.err c₂.err τ.length = c₁.err τ.length := by simp [seqE, hlt]
      rw [he]
      refine (le_of_eq (prob_ofFn_congr (D := D) hw
        (fun ds => seqSt c₁.rounds c₁.state c₂.state x (τ ++ [(m, ds)])))).trans ?_
      refine le_trans (MeasureTheory.measure_mono fun b hb => ?_) (c₁.rbr.round x τ m hlt hns')
      have hl : (τ ++ [(m, List.ofFn b)]).length ≤ c₁.rounds := by simp; omega
      have hb' : seqSt c₁.rounds c₁.state c₂.state x (τ ++ [(m, List.ofFn b)]) := hb
      rw [seqSt, if_pos hl] at hb'
      exact hb'
    · -- a round of the second component
      have hge : c₁.rounds ≤ τ.length := by omega
      have hk : (τ.drop c₁.rounds).length < c₂.rounds := by simp; omega
      have hns' : ¬ c₂.state (x, τ.take c₁.rounds) (τ.drop c₁.rounds) := by
        rcases Nat.lt_or_eq_of_le hge with hgt | heq
        · simpa [seqSt, show ¬ τ.length ≤ c₁.rounds by omega] using hns
        · have h1 : ¬ c₁.state x τ := by simpa [seqSt, heq.symm.le] using hns
          rw [List.drop_eq_nil_of_le heq.symm.le, List.take_of_length_le heq.symm.le]
          exact fun h => h1 (hand x τ heq.symm h)
      have hw : seqW c₁.rounds c₁.width c₂.width τ.length = c₂.width (τ.drop c₁.rounds).length := by
        simp [seqW, hlt]
      have he : seqE c₁.rounds c₁.err c₂.err τ.length = c₂.err (τ.drop c₁.rounds).length := by
        simp [seqE, hlt]
      rw [he]
      refine (le_of_eq (prob_ofFn_congr (D := D) hw
        (fun ds => seqSt c₁.rounds c₁.state c₂.state x (τ ++ [(m, ds)])))).trans ?_
      refine le_trans (MeasureTheory.measure_mono fun b hb => ?_)
        (c₂.rbr.round (x, τ.take c₁.rounds) (τ.drop c₁.rounds) m hk hns')
      have hl : ¬ (τ ++ [(m, List.ofFn b)]).length ≤ c₁.rounds := by simp; omega
      have ht : (τ ++ [(m, List.ofFn b)]).take c₁.rounds = τ.take c₁.rounds :=
        List.take_append_of_le_length hge
      have hd : (τ ++ [(m, List.ofFn b)]).drop c₁.rounds = τ.drop c₁.rounds ++ [(m, List.ofFn b)] :=
        List.drop_append_of_le_length hge
      have hb' : seqSt c₁.rounds c₁.state c₂.state x (τ ++ [(m, List.ofFn b)]) := hb
      rw [seqSt, if_neg hl, ht, hd] at hb'
      exact hb'

/-- **The sequential composition** of two components with a hand-off, as a component: its claim the first's, its
acceptance the second's on the first's transcript (the transcript at full length). -/
noncomputable def IOPComponent.seq (c₁ : IOPComponent Stmt Msg D)
    (c₂ : IOPComponent (Stmt × List (Msg × List D)) Msg D)
    (hand : ∀ x τ₁, τ₁.length = c₁.rounds → c₂.state (x, τ₁) [] → c₁.state x τ₁) : IOPComponent Stmt Msg D where
  rounds := c₁.rounds + c₂.rounds
  width := seqW c₁.rounds c₁.width c₂.width
  width_pos i := by
    unfold seqW
    split
    · exact c₁.width_pos i
    · exact c₂.width_pos _
  hasMsg := seqM c₁.rounds c₁.hasMsg c₂.hasMsg
  lang := c₁.lang
  state := seqSt c₁.rounds c₁.state c₂.state
  err := seqE c₁.rounds c₁.err c₂.err
  rbr := seq_rbr c₁ c₂ hand
  start x hx := by
    have h0 : ([] : List (Msg × List D)).length ≤ c₁.rounds := by simp
    simp only [seqSt, h0, ↓reduceIte]
    exact c₁.start x hx
  accepts x τ := c₂.accepts (x, τ.take c₁.rounds) (τ.drop c₁.rounds)
  final x τ hl ha := by
    by_cases hz : c₂.rounds = 0
    · -- the second component has no round: its acceptance gives its start, the hand-off the first's end
      have hd : τ.drop c₁.rounds = [] := List.drop_eq_nil_of_le (by omega)
      have hs₂ := c₂.final _ _ (by rw [hd]; simp [hz]) ha
      rw [hd] at hs₂
      have hle : τ.length ≤ c₁.rounds := by omega
      have := hand x (τ.take c₁.rounds) (by simp; omega) hs₂
      simpa [seqSt, hle, List.take_of_length_le hle] using this
    · have hs₂ := c₂.final _ _ (by simp; omega) ha
      have hle : ¬ τ.length ≤ c₁.rounds := by omega
      simpa [seqSt, hle] using hs₂

/-- **The budget of a sequence is the two budgets appended** (round errors in order). -/
theorem seq_err_sum (c₁ : IOPComponent Stmt Msg D) (c₂ : IOPComponent (Stmt × List (Msg × List D)) Msg D)
    (hand : ∀ x τ₁, τ₁.length = c₁.rounds → c₂.state (x, τ₁) [] → c₁.state x τ₁) :
    ∑ i ∈ range (c₁.seq c₂ hand).rounds, (c₁.seq c₂ hand).err i
      = ∑ i ∈ range c₁.rounds, c₁.err i + ∑ i ∈ range c₂.rounds, c₂.err i := by
  show ∑ i ∈ range (c₁.rounds + c₂.rounds), seqE c₁.rounds c₁.err c₂.err i = _
  rw [Finset.sum_range_add]
  congr 1
  · exact Finset.sum_congr rfl (fun i hi => by simp [seqE, Finset.mem_range.mp hi])
  · exact Finset.sum_congr rfl (fun i _ => by simp [seqE])

end Seq

/-! ## Non-vacuity -/

section Witness

variable {Stmt Msg D : Type} [Fintype D] [Nonempty D]

/-- **A zero-round component**: it certifies `lang` by checking it. -/
def trivialIOP (lang : Stmt → Prop) : IOPComponent Stmt Msg D where
  rounds := 0
  width _ := 1
  width_pos _ := Nat.one_pos
  hasMsg _ := false
  lang := lang
  state x _ := lang x
  err _ := 0
  rbr := ⟨fun _ τ _ hτ _ => absurd hτ (Nat.not_lt_zero _)⟩
  start _ hx := hx
  accepts x _ := lang x
  final _ _ _ h := h

/-- Its acceptance is exactly the claim. -/
theorem trivialIOP_accepts_iff (lang : Stmt → Prop) (x : Stmt) (τ : List (Msg × List D)) :
    (trivialIOP (Msg := Msg) (D := D) lang).accepts x τ ↔ lang x := Iff.rfl

/-- **The acceptance predicate has content**: a false claim is not accepted. -/
theorem trivialIOP_not_accepts : ¬ (trivialIOP (Stmt := ℕ) (Msg := Unit) (D := Bool) (fun n => n = 0)).accepts 1 [] := by
  show ¬ (1 = 0)
  decide

end Witness


/-! ## The code-chain instance -/

section CodeWitness

variable {Stmt Msg D : Type} [Fintype D] [Nonempty D]

/-- **A one-round component** for the claim `lang`: one message, one one-wide squeeze; its state is the claim, so its
round error is `0`; its verifier asks the claim and one round. -/
def oneRoundIOP (lang : Stmt → Prop) : IOPComponent Stmt Msg D where
  rounds := 1
  width _ := 1
  width_pos _ := Nat.one_pos
  hasMsg _ := true
  lang := lang
  state x _ := lang x
  err _ := 0
  rbr := ⟨fun _ _ _ _ hns => le_of_eq
    (MeasureTheory.measure_mono_null (fun _ hb => (hns hb).elim) MeasureTheory.measure_empty)⟩
  start _ hx := hx
  accepts x τ := lang x ∧ τ.length = 1
  final _ _ _ h := h.1

end CodeWitness

/-- A statement bit and the message as the code's absorbs (labels `"s"`, `"m"`), a squeeze counter as the code's
squeeze. -/
def bitCodecItem : PItem Bool Unit → ZK60.Exec.TItem
  | .stmt b => .absorb [115] [if b then 1 else 0]
  | .msg _ => .absorb [109] []
  | .sq c => .squeeze (UInt64.ofNat c)

theorem bitCodecItem_ok : ∀ p, (bitCodecItem p).Ok ∧ (bitCodecItem p).len ≤ 64
  | .stmt b => by cases b <;> simp [bitCodecItem, ZK60.Exec.TItem.Ok, ZK60.Exec.TItem.len]
  | .msg _ => by simp [bitCodecItem, ZK60.Exec.TItem.Ok, ZK60.Exec.TItem.len]
  | .sq _ => by simp [bitCodecItem, ZK60.Exec.TItem.Ok, ZK60.Exec.TItem.len]

/-- **The codec of `PItem Bool Unit` into the code's items of at most 64 bytes**, faithful below `2^64`. -/
def bitCodec : PCodec Bool Unit (ZK60.Exec.ItB 64) (2 ^ 64) where
  enc p := ⟨bitCodecItem p, bitCodecItem_ok p⟩
  view it := match it.1 with
    | .squeeze c => .sq c.toNat
    | .absorb l x => if l = [109] then .msg () else .stmt (decide (x = [1]))
  view_stmt b := by cases b <;> rfl
  view_msg _ := rfl
  view_sq c hc := by
    show PItem.sq (UInt64.ofNat c).toNat = PItem.sq c
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hc]

theorem bitChain_start : ZK60.Exec.decodeLink (ZK60.Exec.startMsg []) = none := rfl

theorem bitChain_len : (ZK60.Exec.startMsg []).length ≤ 64 := by decide

/-- **The code's chain on `QB 64`** (unkeyed, empty domain string). -/
def bitChain : ChainEnc (ZK60.Exec.ItB 64) (ZK60.Exec.QB 64) ZK60.Exec.Dig :=
  ZK60.Exec.chainEncB none [] bitChain_start 64 bitChain_len

/-- The witness component: `oneRoundIOP` for the claim `b = true`, on the code's digests. -/
def bitIOP : IOPComponent Bool Unit ZK60.Exec.Dig := oneRoundIOP (fun b : Bool => b = true)

/-- The honest run's items: the statement, the message, the round's one squeeze. -/
theorem bitIOP_items :
    (pHeadsW bitIOP.rounds bitIOP.width bitIOP.hasMsg true [()]).flatMap
      (pSteps bitIOP.rounds bitIOP.width bitIOP.width_pos).items = [.stmt true, .msg (), .sq 0] := by
  show ([PItem.stmt true, PItem.msg (), PItem.sq (ctr bitIOP.width 0)] : List (PItem Bool Unit)).flatMap
    (pSteps bitIOP.rounds bitIOP.width bitIOP.width_pos).items = _
  rw [List.flatMap_cons, List.flatMap_cons, List.flatMap_cons, List.flatMap_nil, pSteps_items_stmt, pSteps_items_msg,
    pSteps_items_sq, sqWidth_ctr bitIOP.width_pos (show 0 < bitIOP.rounds from Nat.one_pos)]
  rfl

/-! ## The standard non-vacuity witness (D103 gate convention, `Lib/NonVacuity.lean`) -/

namespace IOPComponent

/-- **Premises and honest acceptance of `fs_sound` on the code's chain.** The fixture is an oracle `G` on `QB 64`. The
premises are `fs_sound`'s for `bitIOP` with `bitCodec` on `bitChain`: the codec is faithful below the last squeeze
counter (`ctr width rounds ≤ 2^64`) and every round error is at most `εmax = 0`. Honest acceptance: the verifier
`bitCodec.acceptsW`, hashing on `bitChain` under `G`, accepts the honest run (statement `true`, one message `()`). -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := ZK60.Exec.QB 64 → ZK60.Exec.Dig
  premises _ := ctr bitIOP.width bitIOP.rounds ≤ 2 ^ 64 ∧ ∀ i, i < bitIOP.rounds → bitIOP.err i ≤ 0
  honestAccepts G := bitCodec.acceptsW bitIOP.rounds bitIOP.width bitIOP.width_pos bitIOP.hasMsg ()
    (fun x τ (_ : Unit) => bitIOP.accepts x τ) bitChain G true [()] ()

/-- The honest run is accepted (here under the constant oracle; the proof reads no digest): its chain reads back as
the statement, the message and one squeeze, one whole round. -/
theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  refine ⟨fun _ => List.Vector.replicate 32 0, ⟨by decide, fun _ _ => le_rfl⟩, rfl, ?_⟩
  have hK : ctr bitIOP.width bitIOP.rounds ≤ 2 ^ 64 := by decide
  have hv := bitCodec.chain_view bitChain (fun _ => List.Vector.replicate 32 0) _
    (bitCodec.faithful_pHeadsW bitIOP.rounds bitIOP.width bitIOP.width_pos hK (hasMsg := bitIOP.hasMsg) true [()])
  rw [hv, bitIOP_items]
  exact ⟨_, rfl, rfl, rfl⟩

/-- The zero-query prover of the fixture: it outputs the false statement `false` and one message. -/
def bitProver : OC (ZK60.Exec.QB 64) ZK60.Exec.Dig (Bool × List Unit × Unit) := .ret (false, [()], ())

/-- **`fs_sound` applied on the fixture** (review item, Sol 13:44:21Z): `bitIOP` with `bitCodec` on `bitChain`, the
zero-query prover `bitProver` (`A.Bounded 0` holds), `εmax = 0`; every premise discharged. -/
theorem fs_sound_fixture :
    prH (fun H => ¬ bitIOP.lang (bitProver.run H).1
        ∧ bitCodec.acceptsW bitIOP.rounds bitIOP.width bitIOP.width_pos bitIOP.hasMsg ()
          (fun x τ (_ : Unit) => bitIOP.accepts x τ) bitChain H (bitProver.run H).1 (bitProver.run H).2.1
          (bitProver.run H).2.2)
      ≤ ((0 : ℕ) : ℝ≥0∞) * 0 + ∑ i ∈ range bitIOP.rounds, bitIOP.err i
        + collBound (0 + ℓW bitIOP.rounds bitIOP.width + 1) ZK60.Exec.Dig
        + collBound (0 + ℓW bitIOP.rounds bitIOP.width + 1 + 1) ZK60.Exec.Dig :=
  bitIOP.fs_sound bitCodec (by decide) bitChain () 0 (fun _ _ => le_rfl) 0 bitProver trivial

/-- The one-round component at the code's statement and message types (byte strings of at most `2^20 - 49` bytes),
for the claim "the statement is empty". -/
def bytesIOP : IOPComponent (ByteStr (jL - 49)) (ByteStr (jL - 49)) ZK60.Exec.Dig :=
  oneRoundIOP (fun x : ByteStr (jL - 49) => x.1 = [])

/-- The zero-query prover at the code's types: a 32-byte statement (false: it is not empty) and a 1024-byte message. -/
def bytesProver : OC (ZK60.Exec.QB jL) ZK60.Exec.Dig (ByteStr (jL - 49) × List (ByteStr (jL - 49)) × Unit) :=
  .ret (⟨List.replicate 32 7, by rw [List.length_replicate]; decide⟩, [⟨List.replicate 1024 1, by rw [List.length_replicate]; decide⟩], ())

/-- **`fs_sound` applied at the code's statement and message types** (review item, coordinator): `bytesIOP` with
`jBytesCodec` on `jBytesChain` (`chainEncB` on `QB (2^20)`), the zero-query prover `bytesProver`; every premise
discharged. -/
theorem fs_sound_bytes_fixture :
    prH (fun H => ¬ bytesIOP.lang (bytesProver.run H).1
        ∧ jBytesCodec.acceptsW bytesIOP.rounds bytesIOP.width bytesIOP.width_pos bytesIOP.hasMsg
          ⟨[], Nat.zero_le _⟩ (fun x τ (_ : Unit) => bytesIOP.accepts x τ) jBytesChain H (bytesProver.run H).1
          (bytesProver.run H).2.1 (bytesProver.run H).2.2)
      ≤ ((0 : ℕ) : ℝ≥0∞) * 0 + ∑ i ∈ range bytesIOP.rounds, bytesIOP.err i
        + collBound (0 + ℓW bytesIOP.rounds bytesIOP.width + 1) ZK60.Exec.Dig
        + collBound (0 + ℓW bytesIOP.rounds bytesIOP.width + 1 + 1) ZK60.Exec.Dig :=
  bytesIOP.fs_sound jBytesCodec (by decide) jBytesChain ⟨[], Nat.zero_le _⟩ 0 (fun _ _ => le_rfl) 0 bytesProver trivial

end IOPComponent

end ZK60.Lib
