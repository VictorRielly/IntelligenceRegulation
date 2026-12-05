/-
D102 step 7, lane J7 tower soundness, bridge B4 tenth piece (D63, profile J `w16b6j-dev-v1`): **the first rung's
round widths against J's width function** (record item 3 (b')), and **a gap in the reader for the BAT round**.

(1) Widths. The child's rounds (`JFirst.R₂`, `rungCSub`) are `rungRdCode`'s: `ε` (width `1`), `kr` fold rounds (`1`),
the positions (`m2`), the BAT draws (`1 + 2t`). The reader `cRd` checks at each round's FIRST squeeze, counter `c`
read through `toTK` as `c + oJ` on `K_open`, that `W (c + oJ)` is the round's width. On the first rung's transcript
(`new_tagged`, counter `0` at `ε`) round `i`'s first squeeze is at counter `rcJ kr m2 i` (`i` up to the fold rounds,
`kr + 1` for the positions, `kr + 1 + m2` for the BAT). `r2w_round`: `rungRdCode`'s width of round `i ≤ kr + 2` IS
`wJ … (1 + 2t)` at `oJ + rcJ kr m2 i` (`Widths.lean`'s `wJ` with `wB = 1 + 2t`).

(2) Gap (finding for the coordinator). `cRdStep` (`ExecComposeFS.lean`) accepts at most ONE absorb per round (the
round's message, under its label); a second absorb before the round's squeezes leaves the schedule (`none`). The
executable first rung (`firstBlockReplay`) absorbs, between the positions and the BAT draws, `blockT3`'s scalar
target, two items per opened column, and `draws`' BAT label: at least two absorbs in the BAT round (round `kr + 2` of
`kr + 3`). `rdAlive_two_absorbs`: when a sub-protocol's window, read up to some point with fewer than `n` rounds
complete, continues with two absorbs, `rdAlive` is FALSE. So on J's real chain the child reader `cRd J.R₂` is `none`
and `first_fs`'s event does not contain J's accepting runs: the inclusion of record item 3 (d) needs a reader that
passes over the BAT round's interstitial absorbs (a change to `ExecComposeFS`'s `Rounds`/`cRdStep`, outside this lane).

* `rcJ`, `r2w_eps`, `r2w_fold`, `r2w_pos`, `r2w_bat`, **`r2w_round`**;
* `cRdStep_absorb_pending`, **`cRd_two_absorbs_none`**, **`rdAlive_two_absorbs`**.

No probability bound. Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JTowerSound.Widths

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JTower

open ZK60.Sound
open ZK60.Exec

section ChildW

variable {SrcC FP : Type} {J : ZK60.J.Blk.JParams SrcC FP} (pr : ZK60.J.Blk.JMProf J)
variable {F : Type} [Field F] {ν Msg M : Type} (p : ℕ) (eF : ZMod p × ZMod p ≃ F) (hc : ℕ) (wT g kr t m2 : ℕ)
  (hnQ : t ≤ m2 * 4) (gM : M → F) (gR : M → Msg) (gY : M → ν → F)

/-- **The counter of round `i`'s first squeeze** on the first rung's transcript: `ε` at `0`, fold round `j` at `j`,
the positions at `kr + 1`, the BAT at `kr + 1 + m2`. -/
def rcJ (kr m2 i : ℕ) : ℕ := if i ≤ kr then i else if i = kr + 1 then kr + 1 else kr + 1 + m2

variable (hp : 0 < wT ∧ 0 < g ∧ 0 < m2 ∧ 0 < 1 + 2 * t) (h64 : oJ pr wT g + kr + 1 + m2 + (1 + 2 * t) < 2 ^ 64)
include hp h64

theorem r2w_eps : (ZK60.B6b.rungRdCode p eF hc kr t m2 hnQ gM gR gY).w 0
    = wJ pr wT g kr m2 (1 + 2 * t) (UInt64.ofNat (oJ pr wT g + 0)) := by
  rw [ZK60.B6b.RungRd.w_zero, wJ_open pr wT g kr m2 (1 + 2 * t) hp h64 0 (Nat.zero_le _)]
  rfl

theorem r2w_fold (j : ℕ) (h1 : 1 ≤ j) (h2 : j ≤ kr) : (ZK60.B6b.rungRdCode p eF hc kr t m2 hnQ gM gR gY).w j
    = wJ pr wT g kr m2 (1 + 2 * t) (UInt64.ofNat (oJ pr wT g + j)) := by
  rw [ZK60.B6b.RungRd.w_fold _ h1 h2, wJ_open pr wT g kr m2 (1 + 2 * t) hp h64 j h2]
  rfl

theorem r2w_pos : (ZK60.B6b.rungRdCode p eF hc kr t m2 hnQ gM gR gY).w (kr + 1)
    = wJ pr wT g kr m2 (1 + 2 * t) (UInt64.ofNat (oJ pr wT g + (kr + 1))) := by
  rw [wJ_pos2 pr wT g kr m2 (1 + 2 * t) hp h64]
  exact ZK60.B6b.RungRd.w_cols _

theorem r2w_bat : (ZK60.B6b.rungRdCode p eF hc kr t m2 hnQ gM gR gY).w (kr + 2)
    = wJ pr wT g kr m2 (1 + 2 * t) (UInt64.ofNat (oJ pr wT g + (kr + 1) + m2)) := by
  rw [wJ_bat pr wT g kr m2 (1 + 2 * t) hp h64]
  exact ZK60.B6b.RungRd.w_bat _

/-- **Every round's width is `wJ`'s at its first squeeze's counter** (offset `oJ`, `wB = 1 + 2t`). -/
theorem r2w_round (i : ℕ) (hi : i ≤ kr + 2) : (ZK60.B6b.rungRdCode p eF hc kr t m2 hnQ gM gR gY).w i
    = wJ pr wT g kr m2 (1 + 2 * t) (UInt64.ofNat (oJ pr wT g + rcJ kr m2 i)) := by
  unfold rcJ
  by_cases h0 : i = 0
  · subst h0
    rw [if_pos (Nat.zero_le _)]
    exact r2w_eps pr p eF hc wT g kr t m2 hnQ gM gR gY hp h64
  by_cases hk : i ≤ kr
  · rw [if_pos hk]
    exact r2w_fold pr p eF hc wT g kr t m2 hnQ gM gR gY hp h64 i (by omega) hk
  rw [if_neg hk]
  by_cases hk1 : i = kr + 1
  · subst hk1
    rw [if_pos rfl]
    exact r2w_pos pr p eF hc wT g kr t m2 hnQ gM gR gY hp h64
  rw [if_neg hk1, show i = kr + 2 by omega, ← Nat.add_assoc]
  exact r2w_bat pr p eF hc wT g kr t m2 hnQ gM gR gY hp h64

end ChildW

section Gap

variable {D : Type}

/-- An absorb while a message is pending and fewer than `n` rounds are read leaves the schedule. -/
theorem cRdStep_absorb_pending (R : Rounds) (W : UInt64 → ℕ) (τ : List (List UInt8 × List D)) (x : List UInt8)
    (ds : List D) (hτ : τ.length < R.n) (l y : List UInt8) (d : D) :
    cRdStep R W (some (τ, some x, ds)) (.absorb l y, d) = none := by
  simp only [cRdStep, if_neg (Nat.not_le.mpr hτ)]

/-- **Two absorbs in a row inside the schedule leave it**: from a reading with fewer than `n` rounds complete, an
absorb followed by an absorb makes the reader `none`, whatever follows. -/
theorem cRd_two_absorbs_none (R : Rounds) (W : UInt64 → ℕ) (es rest : List (TItem × D)) (l₁ x₁ l₂ x₂ : List UInt8)
    (d₁ d₂ : D) (hlive : ∀ τ pm ds, cRd R W es = some (τ, pm, ds) → τ.length < R.n) :
    cRd R W (es ++ (TItem.absorb l₁ x₁, d₁) :: (TItem.absorb l₂ x₂, d₂) :: rest) = none := by
  unfold cRd
  rw [List.foldl_append]
  rcases hc : List.foldl (cRdStep R W) (some ([], none, [])) es with _ | ⟨τ, pm, ds⟩
  · exact foldl_cRdStep_none R W _
  · have hτ := hlive τ pm ds hc
    have h1 : cRdStep R W (some (τ, pm, ds)) (.absorb l₁ x₁, d₁) = none
        ∨ cRdStep R W (some (τ, pm, ds)) (.absorb l₁ x₁, d₁) = some (τ, some x₁, []) := by
      simp only [cRdStep, if_neg (Nat.not_le.mpr hτ)]
      rcases pm with _ | m <;> rcases ds with _ | ⟨d, ds⟩ <;> simp only [reduceCtorEq, or_false]
      split_ifs <;> simp
    rw [List.foldl_cons, List.foldl_cons]
    rcases h1 with h1 | h1
    · rw [h1, cRdStep]
      exact foldl_cRdStep_none R W _
    · rw [h1, cRdStep_absorb_pending R W τ x₁ [] hτ]
      exact foldl_cRdStep_none R W _

/-- **A sub-protocol is not alive on a chain whose window continues with two absorbs** before its `n` rounds are read
(`es`: the window's entries up to that point). -/
theorem rdAlive_two_absorbs (W : UInt64 → ℕ) (c : CSub D) (τ es rest : List (TItem × D)) (l₁ x₁ l₂ x₂ : List UInt8)
    (d₁ d₂ : D) (hτ : τ.drop c.a = es ++ (TItem.absorb l₁ x₁, d₁) :: (TItem.absorb l₂ x₂, d₂) :: rest)
    (hlive : ∀ ρ pm ds, cRd c.R W es = some (ρ, pm, ds) → ρ.length < c.R.n) : ¬ rdAlive W c τ := by
  intro h
  have h2 := h.2
  rw [hτ, cRd_two_absorbs_none c.R W es rest l₁ x₁ l₂ x₂ d₁ d₂ hlive] at h2
  exact h2

end Gap

end ZK60.Lib.SegmentRun.JTower

namespace ZK60.Lib.SegmentRun.JTowerSound.ChildW

open ZK60.Sound ZK60.Exec ZK60.Lib.SegmentRun.JTower

/-- The fixture's schedule: two rounds, each with a message under the label `[1]`, widths `1`. -/
def nvR : Rounds := ⟨2, fun _ => 1, fun _ => true, fun _ => [1]⟩

/-- The component's non-vacuity (gate convention): on the fixture's two-round schedule the reading "message, squeeze"
is alive (one round read), and the same reading followed by two absorbs (the BAT round's shape: an interstitial absorb,
then the round's message) leaves the schedule; the premise of `cRd_two_absorbs_none` holds at that point. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := ∀ τ pm ds, cRd nvR (fun _ => 1) [(TItem.absorb [1] [5], (0 : ℕ)), (TItem.squeeze 0, 0)]
    = some (τ, pm, ds) → τ.length < nvR.n
  honestAccepts _ := cRd nvR (fun _ => 1) [(TItem.absorb [1] [5], (0 : ℕ)), (TItem.squeeze 0, 0)]
      = some ([([5], [0])], none, [])
    ∧ cRd nvR (fun _ => 1) ([(TItem.absorb [1] [5], (0 : ℕ)), (TItem.squeeze 0, 0)]
      ++ (TItem.absorb [2] [6], 0) :: (TItem.absorb [1] [7], 0) :: []) = none

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  have hr : cRd nvR (fun _ => 1) [(TItem.absorb [1] [5], (0 : ℕ)), (TItem.squeeze 0, 0)]
      = some ([([5], [0])], none, []) := by decide
  have hl : ∀ τ pm ds, cRd nvR (fun _ => 1) [(TItem.absorb [1] [5], (0 : ℕ)), (TItem.squeeze 0, 0)]
      = some (τ, pm, ds) → τ.length < nvR.n := by
    intro τ pm ds h
    rw [hr] at h
    cases h
    decide
  exact ⟨(), hl, hr, cRd_two_absorbs_none nvR _ _ [] [2] [6] [1] [7] 0 0 hl⟩

end ZK60.Lib.SegmentRun.JTowerSound.ChildW
