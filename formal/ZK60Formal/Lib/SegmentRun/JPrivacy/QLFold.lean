/-
The shared query-log model of the honest prover, part 7: the masked row fold (`ProverFold.proveMaskedFold`).

Every tower rung (the joint source, a block's first rung, the later rungs W2 → W3 → W4) folds its rows with
`ProverFold.proveMaskedFold H s coeff data pads u start`, where `start` is the rung's oracle-dependent prefix bind. Here:

* `makeRoundOC` (`makeRound`: the round's sum check, no query; then `advance`, two queries), `makeRoundsOC`
  (`makeRounds`, `2·n`), `replayFoldOC` (`replayFold`, the prover's re-read of its own rounds by the installed fold
  reader, `2·|words|`; the same transcript inputs as the rounds, asked again);
* **`proveMaskedFoldOC`** with the rung's prefix as an oracle computation `startOC`: if `startOC` runs to `start` at
  `G` (`hstart`), the computation runs to `proveMaskedFold (liftH G)` (`proveMaskedFoldOC_run`); its budget is the
  prefix's plus `4·rowVars` (`proveMaskedFoldOC_bounded`, using that `makeRounds` returns exactly `n` words on every
  answer, `makeRoundsOC_allRet`).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): a shape with one row is refused with no query (`ncFold_refused`), and
the budget formula at one row variable and a one-query prefix is `5`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.QLAuth

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000

namespace ZK60.Lib.SegmentRun.JPrivacy.QLFold

open ZK60 ZK60.Exec
open ZK60.B6b.TowerExec
open ZK60.Lib.SegmentRun.JHonest.ProverFold
open ZK60.Lib.SegmentRun.JPrivacy.QLBase hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermPrim
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermRung (jcOG_pos jcOG_neg)
open private stepCoefficients transmitted from ZK60Formal.Lib.SegmentRun.JHonest.ProverFold

/-! ## 0. A dependent budget for `obind` -/

section Dep

variable {I O α β : Type}

/-- The continuation of an `obind` need only be bounded on the values the first part can return. -/
theorem obind_bounded_dep {P : α → Prop} {A : OC I O (Option α)} {k : α → OC I O (Option β)} {a b : ℕ}
    (hA : A.Bounded a) (hP : AllRet (fun o => ∀ x, o = some x → P x) A) (hk : ∀ x, P x → (k x).Bounded b) :
    (obind A k).Bounded (a + b) :=
  bounded_bind_dep hA hP fun o ho => by
    rcases o with _ | x
    · trivial
    · exact hk x (ho x rfl)

theorem allRet_obind {P : α → Prop} {Q : β → Prop} {A : OC I O (Option α)} {k : α → OC I O (Option β)}
    (hA : AllRet (fun o => ∀ x, o = some x → P x) A) (hk : ∀ x, P x → AllRet (fun o => ∀ y, o = some y → Q y) (k x)) :
    AllRet (fun o => ∀ y, o = some y → Q y) (obind A k) :=
  allRet_bind hA fun o ho => by
    rcases o with _ | x
    · exact fun y hy => by cases hy
    · exact hk x (ho x rfl)

/-- **Option-bind congruence**: an `Option.bind` (the run of an `obind`) equals a `do`-bind (the twin's text) on the
same first part if the continuations agree on every value. -/
theorem bind_congrO {β' : Type} (A : Option α) {f g : α → Option β'} (h : ∀ a, f a = g a) : A.bind f = (A >>= g) := by
  cases A with
  | none => rfl
  | some a => exact h a

end Dep

/-! ## 1. The rounds -/

section Rounds

variable {L : ℕ}

/-- **One round** (`makeRound`): the sum check (no query), then `advance` (two queries). -/
@[irreducible] def makeRoundOC (k : ℕ) (u : List Fp2) (eps : Fp2) (s : RoundState) :
    OC (QB L) Dig (Option ((Fp2 × Fp2) × RoundState)) :=
  if cubeSumQuadratic (stepCoefficients k u eps s) ≠ s.sum then .ret none else
    (jcAdvanceOC (transmitted (stepCoefficients k u eps s)) s.sum s.tr).bind fun r =>
      .ret (match r with
        | none => none
        | some (x, target, tr) => some (transmitted (stepCoefficients k u eps s),
            ⟨s.point ++ [x], target, tr, shrink s.coeff x, shrink s.data x, shrink s.pads x⟩))

theorem makeRoundOC_run (G : QB L → Dig) (k : ℕ) (u : List Fp2) (eps : Fp2) (s : RoundState) :
    (makeRoundOC k u eps s).run G = makeRound (liftH G) k u eps s := by
  unfold makeRoundOC makeRound
  dsimp only
  by_cases h : cubeSumQuadratic (stepCoefficients k u eps s) ≠ s.sum
  · rw [if_pos h, if_pos h]
    rfl
  · rw [if_neg h, if_neg h, OC.run_bind, jcAdvanceOC_run]
    cases advance (liftH G) (transmitted (stepCoefficients k u eps s)) s.sum s.tr with
    | none => rfl
    | some r =>
      obtain ⟨x, target, tr⟩ := r
      rfl

theorem makeRoundOC_bounded (k : ℕ) (u : List Fp2) (eps : Fp2) (s : RoundState) :
    (makeRoundOC (L := L) k u eps s).Bounded 2 := by
  by_cases h : cubeSumQuadratic (stepCoefficients k u eps s) ≠ s.sum
  · unfold makeRoundOC
    rw [if_pos h]
    trivial
  · unfold makeRoundOC
    rw [if_neg h]
    generalize transmitted (stepCoefficients k u eps s) = w
    exact (OC.Bounded.bind (jcAdvanceOC_bounded (L := L) w s.sum s.tr) fun r =>
      ret_bounded (I := QB L) (O := Dig) _ 0).mono (by omega)

/-- **`makeRounds`**: `n` rounds. -/
def makeRoundsOC (k : ℕ) (u : List Fp2) (eps : Fp2) :
    ℕ → RoundState → OC (QB L) Dig (Option (List (Fp2 × Fp2) × RoundState))
  | 0, s => .ret (some ([], s))
  | n + 1, s => obind (makeRoundOC k u eps s) fun r =>
      obind (makeRoundsOC k u eps n r.2) fun r' => .ret (some (r.1 :: r'.1, r'.2))

theorem makeRoundsOC_run (G : QB L → Dig) (k : ℕ) (u : List Fp2) (eps : Fp2) (n : ℕ) :
    ∀ (s : RoundState), (makeRoundsOC k u eps n s).run G = makeRounds (liftH G) k u eps n s := by
  induction n with
  | zero => intro s; rfl
  | succ n ih =>
    intro s
    rw [makeRoundsOC, makeRounds, obind_run, makeRoundOC_run]
    refine bind_congrO _ fun r => ?_
    obtain ⟨word, next⟩ := r
    dsimp only
    rw [obind_run, ih next]
    exact bind_congrO _ fun r' => rfl

theorem makeRoundsOC_bounded (k : ℕ) (u : List Fp2) (eps : Fp2) (n : ℕ) :
    ∀ (s : RoundState), (makeRoundsOC (L := L) k u eps n s).Bounded (2 * n) := by
  induction n with
  | zero => intro s; trivial
  | succ n ih =>
    intro s
    rw [makeRoundsOC]
    refine OC.Bounded.mono (q := 2 + (2 * n + 0)) ?_ (by omega)
    exact obind_bounded (makeRoundOC_bounded k u eps s) fun r =>
      obind_bounded (ih r.2) fun r' => ret_bounded (I := QB L) (O := Dig) _ 0

/-- On every answer, `makeRounds` returns exactly `n` words. -/
theorem makeRoundsOC_allRet (k : ℕ) (u : List Fp2) (eps : Fp2) (n : ℕ) :
    ∀ (s : RoundState), AllRet (fun o => ∀ x, o = some x → x.1.length = n) (makeRoundsOC (L := L) k u eps n s) := by
  induction n with
  | zero =>
    intro s x hx
    cases hx
    rfl
  | succ n ih =>
    intro s
    rw [makeRoundsOC]
    exact allRet_obind (P := fun _ => True) (allRet_mono (fun _ _ _ _ => trivial) (allRet_true _))
      fun r _ => allRet_obind (ih r.2) fun r' hr' => fun y hy => by
        cases hy
        simp [hr']

/-- **`replayFold`**: the prover re-reads its rounds with the installed fold reader (two queries per word). -/
@[irreducible] def replayFoldOC (initial after : RoundState) (words : List (Fp2 × Fp2)) : OC (QB L) Dig (Option RoundState) :=
  obind (jcFoldRoundsOC words initial.point initial.sum initial.tr initial.coeff) fun r =>
    .ret (some { after with point := r.1, sum := r.2.1, tr := r.2.2.1, coeff := r.2.2.2 })

theorem replayFoldOC_run (G : QB L → Dig) (initial after : RoundState) (words : List (Fp2 × Fp2)) :
    (replayFoldOC initial after words).run G = replayFold (liftH G) initial after words := by
  rw [replayFoldOC, obind_run, jcFoldRoundsOC_run, replayFold]
  cases foldRounds (liftH G) words initial.point initial.sum initial.tr initial.coeff with
  | none => rfl
  | some r =>
    obtain ⟨pt, target, tr, coeff⟩ := r
    rfl

theorem replayFoldOC_bounded (initial after : RoundState) (words : List (Fp2 × Fp2)) :
    (replayFoldOC (L := L) initial after words).Bounded (2 * words.length) := by
  unfold replayFoldOC
  exact (obind_bounded (jcFoldRoundsOC_bounded (L := L) _ _ _ _ _) fun r => ret_bounded (I := QB L) (O := Dig) _ 0).mono
    (by omega)

end Rounds

/-! ## 2. The masked fold -/

section Fold

variable {L : ℕ}

/-- The fold's starting state (`proveMaskedFold`'s `initial`). -/
def foldInit (s : Shp) (coeff data pads : List Fp2) (target : Fp2) (tr : Tr) : RoundState :=
  ⟨[], target, tr, padded s coeff, padded s data, pads ++ List.replicate ((2 ^ s.rowVars - s.rows) * s.pads) Fp2.zero⟩

/-- **`proveMaskedFold` by queries**, the rung's prefix bind given as `startOC`. -/
@[irreducible] def proveMaskedFoldOC (s : Shp) (coeff data pads u : List Fp2)
    (startOC : Fp2 → OC (QB L) Dig (Option (Fp2 × Fp2 × Tr))) : OC (QB L) Dig (Option (FoldP × RoundState)) :=
  if (s.rows > 1 ∧ s.width > 0 ∧ s.pads > 0 ∧ coeff.length = s.rows * s.width ∧
      data.length = s.rows * s.width ∧ pads.length = s.rows * s.pads ∧ u.length = s.maskWords) then
    if (coeff ++ data ++ pads ++ u).all canon = true then
      obind (startOC (maskCubeSum s.rowVars u)) fun r0 =>
        obind (makeRoundsOC s.rowVars u r0.1 s.rowVars (foldInit s coeff data pads r0.2.1 r0.2.2)) fun r1 =>
          obind (replayFoldOC (foldInit s coeff data pads r0.2.1 r0.2.2) r1.2 r1.1) fun next =>
            .ret (if next.data.length = s.width ∧ next.pads.length = s.pads then
              some (⟨maskCubeSum s.rowVars u, r1.1⟩, next) else none)
    else .ret none
  else .ret none

theorem proveMaskedFoldOC_run (G : QB L → Dig) (s : Shp) (coeff data pads u : List Fp2)
    (startOC : Fp2 → OC (QB L) Dig (Option (Fp2 × Fp2 × Tr))) (start : Fp2 → Option (Fp2 × Fp2 × Tr))
    (hstart : ∀ x, (startOC x).run G = start x) :
    (proveMaskedFoldOC s coeff data pads u startOC).run G = proveMaskedFold (liftH G) s coeff data pads u start := by
  unfold proveMaskedFoldOC proveMaskedFold foldInit
  dsimp only
  by_cases g1 : (s.rows > 1 ∧ s.width > 0 ∧ s.pads > 0 ∧ coeff.length = s.rows * s.width ∧
      data.length = s.rows * s.width ∧ pads.length = s.rows * s.pads ∧ u.length = s.maskWords)
  swap
  · rw [if_neg g1, jcOG_neg _ g1]
    rfl
  rw [if_pos g1, jcOG_pos _ g1]
  by_cases g2 : (coeff ++ data ++ pads ++ u).all canon = true
  swap
  · rw [if_neg g2, jcOG_neg _ g2]
    rfl
  rw [if_pos g2, jcOG_pos _ g2, obind_run, hstart]
  refine bind_congrO _ fun r0 => ?_
  obtain ⟨eps, target, tr⟩ := r0
  dsimp only
  rw [obind_run, makeRoundsOC_run]
  refine bind_congrO _ fun r1 => ?_
  obtain ⟨words, written⟩ := r1
  dsimp only
  rw [obind_run, replayFoldOC_run]
  refine bind_congrO _ fun next => ?_
  rw [OC.run]
  by_cases g3 : next.data.length = s.width ∧ next.pads.length = s.pads
  · rw [if_pos g3, jcOG_pos _ g3]
  · rw [if_neg g3, jcOG_neg _ g3]

theorem proveMaskedFoldOC_bounded (s : Shp) (coeff data pads u : List Fp2)
    (startOC : Fp2 → OC (QB L) Dig (Option (Fp2 × Fp2 × Tr))) (b0 : ℕ) (hb0 : ∀ x, (startOC x).Bounded b0) :
    (proveMaskedFoldOC s coeff data pads u startOC).Bounded (b0 + 4 * s.rowVars) := by
  unfold proveMaskedFoldOC
  split_ifs
  · refine OC.Bounded.mono (q := b0 + (2 * s.rowVars + (2 * s.rowVars + 0))) ?_ (by omega)
    refine obind_bounded (hb0 _) fun r0 => ?_
    refine obind_bounded_dep (P := fun r1 => r1.1.length = s.rowVars) (makeRoundsOC_bounded _ _ _ _ _)
      (makeRoundsOC_allRet _ _ _ _ _) fun r1 hr1 => ?_
    refine obind_bounded ?_ fun next => ret_bounded (I := QB L) (O := Dig) _ 0
    have h := replayFoldOC_bounded (L := L) (foldInit s coeff data pads r0.2.1 r0.2.2) r1.2 r1.1
    rwa [hr1] at h
  · trivial
  · trivial

end Fold

/-! ## 3. Non-vacuity -/

section NonVac

/-- A one-row shape: the fold refuses it. -/
def ncFoldShp : Shp := ⟨.w2, 1, 1, 1, 1, 1⟩

/-- **Refusal fixture**: a shape with at most one row is refused with no query, whatever the prefix. -/
theorem ncFold_refused (s : Shp) (hs : s.rows ≤ 1) (coeff data pads u : List Fp2)
    (startOC : Fp2 → OC (QB 64) Dig (Option (Fp2 × Fp2 × Tr))) :
    proveMaskedFoldOC s coeff data pads u startOC = .ret none := by
  unfold proveMaskedFoldOC
  rw [if_neg (fun h => absurd h.1 (by omega))]

/-- The fold budget at one row variable and a one-query prefix. -/
theorem ncFoldBd : 1 + 4 * ncFoldShp.rows = 5 := rfl

noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Shp
  premises s := s.rows ≤ 1
  honestAccepts s := 1 + 4 * ncFoldShp.rows = 5 ∧ ∀ (coeff data pads u : List Fp2)
    (startOC : Fp2 → OC (QB 64) Dig (Option (Fp2 × Fp2 × Tr))),
      proveMaskedFoldOC s coeff data pads u startOC = .ret none

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨ncFoldShp, show ncFoldShp.rows ≤ 1 by decide, ncFoldBd, ncFold_refused ncFoldShp (by decide)⟩

end NonVac

end ZK60.Lib.SegmentRun.JPrivacy.QLFold
