/-
**Deprecated, D103 vacuity finding (2026-12-03).** The theorems here that take a `ChainEnc (PItem ..)` or
`ChainEnc (TItem ..)` hypothesis cannot be applied: `ChainEnc` asks for a link `D → It → Q` with a left inverse, so
the link is injective, while `PItem X M` is infinite (its squeeze counter is a natural number) and `Q` is finite
(`[Fintype Q]`, which `prH` needs). No such encoder exists. No production top uses these theorems (kernel trace,
2026-12-03). Replacement: the code's bounded chain, `ZK60.Exec.chainEncB` on `ItB`/`QB`, with
`fs_code_chain_sound_sched_log_pos_step` (`CountW16ChainStep.lean`); the first rung's code-chain forms
(`CodeHandoffStep.lean`'s `fs_code_handoff_log_pos_step`) and `FSCodec.lean`'s `fs_codec_sound_of_zpath`. The proofs
are unchanged.

D63 for profile J (`w16b6j-dev-v1`), ruling D98, the first rung MILESTONE 3, part 2: **the nested transcripts**: an
outer protocol on the parent's clone, then an inner protocol on a CHILD transcript whose head is computed from the
outer chain, under Fiat–Shamir with one random oracle, proved once (`fs_nest_sound`) and instantiated for the first
rung (`first_nest_sound`, `first_nest_sound_w2`).

The code's shape (paths relative to `ops/zkp-mvp/gpu-metal/`, read 2026-12-02 at `b0d374345`):
* the block: `wide/row_fold/native/source.rs:251-314`: the bind absorbs and draws on a CLONE of the classifier
  transcript; the child `Transcript::new_tagged(…)` absorbs the clone's state and counter (`native.rs:388-397`,
  `:576-584`), then the rung's rounds run on the child;
* J: `wide/row_fold/native/tower/joint.rs:90-131` (`bind`: the clone's draws, then the child
  `new_tagged(JOINT_OPENING, K_joint)` absorbing the outer key, the clone's state, its draw counter, J's root and the
  shapes); `B6bTowerExec.lean`'s `bindJoint`/`bindBlock` model it;
* the later rungs: each transition runs on a clone of the BAT draws' state (`tower.rs:91`, `:168`; `bat.rs:35-37`).

**The model** is `FSTreeRbr.lean`'s tree with ONE fork and the join: the fork is the outer protocol (its chain is the
trunk, the head `none`, its rounds); the join is the inner protocol, its head `some ptr` where `ptr` is the outer
transcript read off the fork's chain (`nestRead`): the child's anchor is a function of the clone's chain, so the
child's statement may name the outer draws. `nestSt` is the outer state on the fork and the inner state, at
`(x, ptr)`, on the join.

**What is proved.**
* **`fs_nest_sound`**: let the outer protocol be `RbrWide` with error `ε` and the inner one too (on statement and
  outer transcript). If a false statement dooms the outer protocol at its start (`hstart`), a whole outer transcript
  that is doomed dooms the inner protocol at its start (`hhand`), and the inner verifier rejects a doomed whole
  transcript (`hfinal`), then a prover making at most `q` hash queries makes the nest accept a false statement with
  probability at most `(q + ℓT)·ε + collBound (q + ℓT) D + collBound (q + ℓT + 1) D`.
* **`first_nest_sound`**: the first rung, the bind as the outer protocol (`bind_rbrWide`) and its child as the inner
  (`rung_rbrWide` at `firstRung … θ`, `θ` the bind's draws read off the outer transcript, every hypothesis of
  `LaterRung.Ok` from the code's facts, `firstRung_ok`): `hstart`, `hhand` are DISCHARGED here (the bind's final state
  IS the child's start); the error is `max(bind, child)`.
* **`first_nest_sound_w2`**: the same with the inner verifier's acceptance taken as "the W2 claim the first rung
  hands down is true at the draws" (`rungSt` at full length, `nextVal = nextTgt`): the probability that the source
  claims are false (`¬ FirstSrcGood`: the committed table far, or some claim false of its decoding) while both chains
  read as whole transcripts and the W2 claim holds is at most `(q + ℓT)·max(bindErr, rungErr) + collBound + collBound`.
  This is `hFirst`'s event on the digest model.

**What remains for `hFirst`.** (a) The block's executable transcript (`JAccW`) read as this nest (the first rung's
rounds at fixed offsets of the classifier chain; the code absorbs several items per round); (b) the executable
`W2Good` (the Rust's W2 weights) identified with `nextVal = nextTgt` (M2: open, as for the later rungs); (c) the
extracted table `V` and `u` tied to the Merkle extraction at the A/H roots and `csX` (`B6bFirstExtract.lean`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.B6bFirstFS
import ZK60Formal.FSTreeRbr

set_option autoImplicit false

namespace ZK60.B6b

open scoped ENNReal
open Finset Prob Code Polynomial ZK60.Sound

/-! ## A two-level nest of transcripts -/

section Nest

variable {X M D : Type}

/-- The heads of a nest: `none` for the outer chain, `some ptr` for the inner (child) chain, `ptr` the outer
transcript. -/
abbrev NestJ (M D : Type) : Type := Option (List (M × List D))

/-- **The outer transcript read off the fork's chain** (empty when the chain is not a whole transcript). -/
def nestRead (n₁ : ℕ) (w₁ : ℕ → ℕ) (hasMsg₁ : ℕ → Bool) (m₀ : M)
    (τs : List (List (TItem X (NestJ M D) M × D))) : List (M × List D) :=
  match τs[0]? with
  | some τ =>
    match rDecodeW n₁ w₁ hasMsg₁ m₀ (τ.drop 2) with
    | some (ptr, _, _) => ptr
    | none => []
  | none => []

/-- **A nest as a tree**: one fork (the outer protocol, branch `false`) and the join (the inner protocol on the child
transcript, branch `true`), the join's head the outer transcript. -/
def nestTree (n₁ : ℕ) (w₁ : ℕ → ℕ) (hw₁ : ∀ i, 0 < w₁ i) (hasMsg₁ : ℕ → Bool) (n₂ : ℕ) (w₂ : ℕ → ℕ)
    (hw₂ : ∀ i, 0 < w₂ i) (hasMsg₂ : ℕ → Bool) (m₀ : M) : Tree X (NestJ M D) M D Bool where
  nf := 1
  fk := fun _ => false
  jn := true
  fkHead := fun _ => none
  joinOf := fun _ τs => some (nestRead n₁ w₁ hasMsg₁ m₀ τs)
  brOf := fun j => j.isSome
  br_fk := fun _ => rfl
  br_jn := fun _ _ => rfl
  n := fun b => match b with
    | true => n₂
    | false => n₁
  w := fun b => match b with
    | true => w₂
    | false => w₁
  w_pos := fun b i => match b with
    | true => hw₂ i
    | false => hw₁ i
  hasMsg := fun b => match b with
    | true => hasMsg₂
    | false => hasMsg₁
  m₀ := m₀

/-- The nest's states: the outer state on the fork, the inner state at `(x, ptr)` on the join. -/
def nestSt (St₁ : X → List (M × List D) → Prop) (St₂ : X × List (M × List D) → List (M × List D) → Prop) :
    Bool → X × NestJ M D → List (M × List D) → Prop
  | true, xj, τ => St₂ (xj.1, xj.2.getD []) τ
  | false, xj, τ => St₁ xj.1 τ

/-- **Fiat–Shamir soundness of a nest of two transcripts** (the outer clone, then a child anchored on it), from
`fs_tree_sound` with one fork. -/
theorem fs_nest_sound {Q : Type} [Fintype Q] [DecidableEq Q] [Fintype D] [Nonempty D] [DecidableEq D] {Mf : Type}
    (n₁ : ℕ) (w₁ : ℕ → ℕ) (hw₁ : ∀ i, 0 < w₁ i) (hasMsg₁ : ℕ → Bool) (n₂ : ℕ) (w₂ : ℕ → ℕ)
    (hw₂ : ∀ i, 0 < w₂ i) (hasMsg₂ : ℕ → Bool) (m₀ : M) (C : ChainEnc (TItem X (NestJ M D) M) Q D)
    {Lg : X → Prop} (accF : ℕ → X × NestJ M D → List (M × List D) → Mf → Prop)
    (accJ : X × NestJ M D → List (M × List D) → Mf → Prop)
    (St₁ : X → List (M × List D) → Prop) (St₂ : X × List (M × List D) → List (M × List D) → Prop) (ε : ℝ≥0∞)
    (h₁ : RbrWide n₁ w₁ St₁ ε) (h₂ : RbrWide n₂ w₂ St₂ ε)
    (hstart : ∀ x, ¬ Lg x → ¬ St₁ x [])
    (hhand : ∀ x ptr, ptr.length = n₁ → ¬ St₁ x ptr → ¬ St₂ (x, ptr) [])
    (hfinal : ∀ x j ptr mf, ptr.length = n₂ → ¬ St₂ (x, Option.getD j []) ptr → ¬ accJ (x, j) ptr mf)
    (q : ℕ) (A : OC Q D (X × (ℕ → List M) × List M × Mf)) (hA : A.Bounded q) :
    prH (fun H => ¬ Lg (A.run H).1
        ∧ (nestTree n₁ w₁ hw₁ hasMsg₁ n₂ w₂ hw₂ hasMsg₂ m₀).Accepts C accF accJ H (A.run H).1 (A.run H).2.1
          (A.run H).2.2.1 (A.run H).2.2.2)
      ≤ ((q + (nestTree (X := X) (D := D) n₁ w₁ hw₁ hasMsg₁ n₂ w₂ hw₂ hasMsg₂ m₀).ℓT : ℕ) : ℝ≥0∞) * ε
        + collBound (q + (nestTree (X := X) (D := D) n₁ w₁ hw₁ hasMsg₁ n₂ w₂ hw₂ hasMsg₂ m₀).ℓT) D
        + collBound (q + (nestTree (X := X) (D := D) n₁ w₁ hw₁ hasMsg₁ n₂ w₂ hw₂ hasMsg₂ m₀).ℓT + 1) D := by
  set T := nestTree (X := X) (D := D) n₁ w₁ hw₁ hasMsg₁ n₂ w₂ hw₂ hasMsg₂ m₀ with hT
  refine T.fs_tree_sound C (Lg := Lg) accF accJ (nestSt St₁ St₂) ε (fun b => ?_) (fun x hx => ?_)
    (fun x τs k τ ptr mf hk hτ hdec hlen hns _ => ?_) (fun x j ptr mf h1 h2 => hfinal x j ptr mf h1 h2) q A hA
  · cases b
    · exact ⟨fun xj τ m h1 h2 => h₁.round xj.1 τ m h1 h2⟩
    · exact ⟨fun xj τ m h1 h2 => h₂.round (xj.1, xj.2.getD []) τ m h1 h2⟩
  · exact ⟨0, Nat.zero_lt_one, hstart x hx⟩
  · have hk1 : k < 1 := hk
    obtain rfl : k = 0 := by omega
    have hd : rDecodeW n₁ w₁ hasMsg₁ m₀ (τ.drop 2) = some (ptr, none, []) := hdec
    have hread : nestRead n₁ w₁ hasMsg₁ m₀ τs = ptr := by
      unfold nestRead
      rw [hτ]
      show (match rDecodeW n₁ w₁ hasMsg₁ m₀ (τ.drop 2) with
        | some (ptr, _, _) => ptr
        | none => []) = ptr
      rw [hd]
    show ¬ St₂ (x, nestRead n₁ w₁ hasMsg₁ m₀ τs) []
    rw [hread]
    exact hhand x ptr hlen hns

end Nest

/-! ## The first rung as a nest: the bind on the clone, its child on the child transcript -/

section FirstNest

variable {E ι μ ν Q M D X : Type} [Field E] [Fintype E] [DecidableEq E] [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [Fintype μ] [Fintype Q] [DecidableEq Q] {k : ℕ}

/-- The bind's draws read off the outer transcript (round 0's digests). -/
def firstTheta (wT : ℕ) (chT : (Fin wT → D) → Q → E) (d₀ : D) (ptr : List (M × List D)) : Q → E :=
  chT (vecOf d₀ wT (((ptr.head?).map Prod.snd).getD []))

/-- **The child's rung**: the first rung at the bind's draws. -/
noncomputable def firstChildG (enc : (μ → E) →ₗ[E] (ι → E)) (e : ℕ) (uw : (μ → E) → ℕ → E)
    (src upart : (ν → E) → μ → E) (dat : X → BindData E ι μ Q k) (wT : ℕ) (chT : (Fin wT → D) → Q → E) (d₀ : D)
    (xp : X × List (M × List D)) : LaterRung E ι μ ν (Fin k → Bool) (E × E) :=
  firstRung enc e k (dat xp.1).C (firstTheta wT chT d₀ xp.2) uw src upart

/-- **The child's data**: the committed table, U's committed row, the batched target at the bind's draws. -/
def firstChildDat (dat : X → BindData E ι μ Q k) (u : X → ι → E) (wT : ℕ) (chT : (Fin wT → D) → Q → E) (d₀ : D)
    (xp : X × List (M × List D)) : RungData E ι (Fin k → Bool) :=
  ⟨(dat xp.1).V, u xp.1, firstTarget (dat xp.1).v (firstTheta wT chT d₀ xp.2)⟩

/-- The first rung's nest: the bind (one round of `wT` squeezes), then the child's `k + 3` rounds. -/
def firstNestTree (Rd : RungRd E ι ν (E × E) M D) (wT : ℕ) (hwT : 0 < wT)
    (hRd : 0 < Rd.wE ∧ 0 < Rd.wR ∧ 0 < Rd.wJ ∧ 0 < Rd.wB) (hasMsg₁ hasMsg₂ : ℕ → Bool) (m₀ : M) :
    Tree X (NestJ M D) M D Bool :=
  nestTree 1 (fun _ => wT) (fun _ => hwT) hasMsg₁ (Rd.k + 3) Rd.w (Rd.w_pos_all hRd) hasMsg₂ m₀

/-- **The first rung's nest error**: the larger of the bind's and the child's per-round errors. -/
noncomputable def firstNestErr (E ι : Type) [Fintype E] [Fintype ι] (N e t : ℕ) (βT βE βR βJ βB : ℝ≥0∞) : ℝ≥0∞ :=
  max ((1 : ℝ≥0∞) / Fintype.card E * βT) (rungErr E ι N 2 e t βE βR βJ βB)

/-- **The first rung under Fiat–Shamir, its two transcripts nested** (`fs_nest_sound`, with `hstart` and `hhand`
discharged): for any committed data, any derivations with bias factors, and the code facts of `firstRung_ok` (an
injective encoder, distance `d > 2e`, BCIKS20's bound with `N` bad values), a `q`-query prover makes the nest accept
with the source claims false (`¬ FirstSrcGood`) with probability at most `(q + ℓT)·max(bindErr, rungErr) + coll`.
`hfinal` is the inner verifier's: it rejects a whole child transcript whose final state fails. -/
theorem first_nest_sound {Qh : Type} [Fintype Qh] [DecidableEq Qh] [Fintype D] [Nonempty D] [DecidableEq D]
    {Mf : Type} (enc : (μ → E) →ₗ[E] (ι → E)) (e : ℕ) (uw : (μ → E) → ℕ → E) (src upart : (ν → E) → μ → E)
    (dat : X → BindData E ι μ Q k) (u : X → ι → E) (wT : ℕ) (hwT : 0 < wT) (chT : (Fin wT → D) → Q → E) (d₀ : D)
    (Rd : RungRd E ι ν (E × E) M D) (hRk : Rd.k = k) (hRd : 0 < Rd.wE ∧ 0 < Rd.wR ∧ 0 < Rd.wJ ∧ 0 < Rd.wB)
    {d N : ℕ} (henc : Function.Injective enc) (hd : MinDist (LinearMap.range enc) d) (h2 : 2 * e < d)
    (hmca : MCA (LinearMap.range enc) e N)
    (βT βE βR βJ βB : ℝ≥0∞)
    (hT : ∀ Ev : (Q → E) → Prop, (PMF.uniformOfFintype (Fin wT → D)).toOuterMeasure {b | Ev (chT b)}
      ≤ (PMF.uniformOfFintype (Q → E)).toOuterMeasure {y | Ev y} * βT)
    (hE : ∀ Ev : E → Prop, (PMF.uniformOfFintype (Fin Rd.wE → D)).toOuterMeasure {b | Ev (Rd.chE b)}
      ≤ (PMF.uniformOfFintype E).toOuterMeasure {y | Ev y} * βE)
    (hR : ∀ Ev : E → Prop, (PMF.uniformOfFintype (Fin Rd.wR → D)).toOuterMeasure {b | Ev (Rd.chR b)}
      ≤ (PMF.uniformOfFintype E).toOuterMeasure {y | Ev y} * βR)
    (hJ : ∀ Ev : (Fin Rd.t → ι) → Prop, (PMF.uniformOfFintype (Fin Rd.wJ → D)).toOuterMeasure {b | Ev (Rd.chJ b)}
      ≤ (PMF.uniformOfFintype (Fin Rd.t → ι)).toOuterMeasure {y | Ev y} * βJ)
    (hB : ∀ Ev : (Option (Fin Rd.t × Bool) → E) → Prop,
      (PMF.uniformOfFintype (Fin Rd.wB → D)).toOuterMeasure {b | Ev (Rd.chB b)}
        ≤ (PMF.uniformOfFintype (Option (Fin Rd.t × Bool) → E)).toOuterMeasure {y | Ev y} * βB)
    (hasMsg₁ hasMsg₂ : ℕ → Bool) (m₀ : M) (C : ChainEnc (TItem X (NestJ M D) M) Qh D)
    (accF : ℕ → X × NestJ M D → List (M × List D) → Mf → Prop)
    (accJ : X × NestJ M D → List (M × List D) → Mf → Prop)
    (hfinal : ∀ x j ptr mf, ptr.length = Rd.k + 3
      → ¬ rungSt Rd (firstChildG enc e uw src upart dat wT chT d₀) (firstChildDat dat u wT chT d₀)
          (x, Option.getD j []) ptr
      → ¬ accJ (x, j) ptr mf)
    (q : ℕ) (A : OC Qh D (X × (ℕ → List M) × List M × Mf)) (hA : A.Bounded q) :
    prH (fun H => ¬ FirstSrcGood enc e (dat (A.run H).1).C (dat (A.run H).1).v (dat (A.run H).1).V
        ∧ (firstNestTree Rd wT hwT hRd hasMsg₁ hasMsg₂ m₀).Accepts C accF accJ H (A.run H).1 (A.run H).2.1
          (A.run H).2.2.1 (A.run H).2.2.2)
      ≤ ((q + (firstNestTree (X := X) Rd wT hwT hRd hasMsg₁ hasMsg₂ m₀).ℓT : ℕ) : ℝ≥0∞)
          * firstNestErr E ι N e Rd.t βT βE βR βJ βB
        + collBound (q + (firstNestTree (X := X) Rd wT hwT hRd hasMsg₁ hasMsg₂ m₀).ℓT) D
        + collBound (q + (firstNestTree (X := X) Rd wT hwT hRd hasMsg₁ hasMsg₂ m₀).ℓT + 1) D := by
  have h₁ : RbrWide 1 (fun _ => wT) (bindSt (M := M) enc e uw src upart dat wT chT d₀)
      (firstNestErr E ι N e Rd.t βT βE βR βJ βB) :=
    (bind_rbrWide enc e uw src upart dat wT chT d₀ βT hT).mono (le_max_left _ _)
  have hOk : ∀ xp, (firstChildG (M := M) enc e uw src upart dat wT chT d₀ xp).Ok d N :=
    fun xp => firstRung_ok enc e _ _ uw src upart henc hd h2 hmca
  have h₂ : RbrWide (Rd.k + 3) Rd.w (rungSt Rd (firstChildG enc e uw src upart dat wT chT d₀)
      (firstChildDat dat u wT chT d₀)) (firstNestErr E ι N e Rd.t βT βE βR βJ βB) :=
    (rung_rbrWide Rd (firstChildG enc e uw src upart dat wT chT d₀) (firstChildDat dat u wT chT d₀)
      (d := d) (B := N) (dg := 2) (e := e) hOk
      (fun _ => hRk.symm) (fun _ => le_rfl) (fun _ => rfl) βE βR βJ βB hE hR hJ hB).mono (le_max_right _ _)
  refine fs_nest_sound 1 (fun _ => wT) (fun _ => hwT) hasMsg₁ (Rd.k + 3) Rd.w (Rd.w_pos_all hRd) hasMsg₂ m₀ C
    (Lg := fun x => FirstSrcGood enc e (dat x).C (dat x).v (dat x).V) accF accJ _ _ _ h₁ h₂ (fun x hx => hx)
    (fun x ptr hl hn => ?_) hfinal q A hA
  rcases ptr with _ | ⟨p, _ | ⟨p', ptr⟩⟩
  · simp at hl
  · rw [rungSt_nil]
    exact hn
  · simp at hl

/-- **`hFirst`'s event on the digest model**: the source claims are false, both chains read as whole transcripts,
and the W2 claim the first rung hands down holds at the chain's draws (`rungSt` at full length: `nextVal = nextTgt`,
`rungSt_fin`). Its probability is at most `(q + ℓT)·max(bindErr, rungErr) + coll`. -/
theorem first_nest_sound_w2 {Qh : Type} [Fintype Qh] [DecidableEq Qh] [Fintype D] [Nonempty D] [DecidableEq D]
    {Mf : Type} (enc : (μ → E) →ₗ[E] (ι → E)) (e : ℕ) (uw : (μ → E) → ℕ → E) (src upart : (ν → E) → μ → E)
    (dat : X → BindData E ι μ Q k) (u : X → ι → E) (wT : ℕ) (hwT : 0 < wT) (chT : (Fin wT → D) → Q → E) (d₀ : D)
    (Rd : RungRd E ι ν (E × E) M D) (hRk : Rd.k = k) (hRd : 0 < Rd.wE ∧ 0 < Rd.wR ∧ 0 < Rd.wJ ∧ 0 < Rd.wB)
    {d N : ℕ} (henc : Function.Injective enc) (hd : MinDist (LinearMap.range enc) d) (h2 : 2 * e < d)
    (hmca : MCA (LinearMap.range enc) e N)
    (βT βE βR βJ βB : ℝ≥0∞)
    (hT : ∀ Ev : (Q → E) → Prop, (PMF.uniformOfFintype (Fin wT → D)).toOuterMeasure {b | Ev (chT b)}
      ≤ (PMF.uniformOfFintype (Q → E)).toOuterMeasure {y | Ev y} * βT)
    (hE : ∀ Ev : E → Prop, (PMF.uniformOfFintype (Fin Rd.wE → D)).toOuterMeasure {b | Ev (Rd.chE b)}
      ≤ (PMF.uniformOfFintype E).toOuterMeasure {y | Ev y} * βE)
    (hR : ∀ Ev : E → Prop, (PMF.uniformOfFintype (Fin Rd.wR → D)).toOuterMeasure {b | Ev (Rd.chR b)}
      ≤ (PMF.uniformOfFintype E).toOuterMeasure {y | Ev y} * βR)
    (hJ : ∀ Ev : (Fin Rd.t → ι) → Prop, (PMF.uniformOfFintype (Fin Rd.wJ → D)).toOuterMeasure {b | Ev (Rd.chJ b)}
      ≤ (PMF.uniformOfFintype (Fin Rd.t → ι)).toOuterMeasure {y | Ev y} * βJ)
    (hB : ∀ Ev : (Option (Fin Rd.t × Bool) → E) → Prop,
      (PMF.uniformOfFintype (Fin Rd.wB → D)).toOuterMeasure {b | Ev (Rd.chB b)}
        ≤ (PMF.uniformOfFintype (Option (Fin Rd.t × Bool) → E)).toOuterMeasure {y | Ev y} * βB)
    (hasMsg₁ hasMsg₂ : ℕ → Bool) (m₀ : M) (C : ChainEnc (TItem X (NestJ M D) M) Qh D)
    (accF : ℕ → X × NestJ M D → List (M × List D) → Mf → Prop)
    (q : ℕ) (A : OC Qh D (X × (ℕ → List M) × List M × Mf)) (hA : A.Bounded q) :
    prH (fun H => ¬ FirstSrcGood enc e (dat (A.run H).1).C (dat (A.run H).1).v (dat (A.run H).1).V
        ∧ (firstNestTree Rd wT hwT hRd hasMsg₁ hasMsg₂ m₀).Accepts C accF
          (fun xj ptr _ => rungSt Rd (firstChildG enc e uw src upart dat wT chT d₀) (firstChildDat dat u wT chT d₀)
            (xj.1, Option.getD xj.2 []) ptr) H (A.run H).1 (A.run H).2.1 (A.run H).2.2.1 (A.run H).2.2.2)
      ≤ ((q + (firstNestTree (X := X) Rd wT hwT hRd hasMsg₁ hasMsg₂ m₀).ℓT : ℕ) : ℝ≥0∞)
          * firstNestErr E ι N e Rd.t βT βE βR βJ βB
        + collBound (q + (firstNestTree (X := X) Rd wT hwT hRd hasMsg₁ hasMsg₂ m₀).ℓT) D
        + collBound (q + (firstNestTree (X := X) Rd wT hwT hRd hasMsg₁ hasMsg₂ m₀).ℓT + 1) D :=
  first_nest_sound enc e uw src upart dat u wT hwT chT d₀ Rd hRk hRd henc hd h2 hmca βT βE βR βJ βB hT hE hR hJ hB
    hasMsg₁ hasMsg₂ m₀ C accF _ (fun _ _ _ _ _ h => h) q A hA

end FirstNest

end ZK60.B6b
