/-
D102 step 7, lane J7 later rungs (bridge B7; D63, profile J `w16b6j-dev-v1`), piece L2: **a later rung's window
cores on the code's chain, and the hand-offs from one rung to the next rung and to BASE**.

A later rung (`replay`, `B6bTowerExec.lean`) absorbs `laterT0`'s five items (the last, the U sum, is round 0's
message), draws `ε`, runs `k` fold rounds (`advance`: one absorb, one squeeze), absorbs the next root (round `k + 1`'s
message) and draws the positions, then absorbs `laterT3`'s scalar target and two items per opened column, then the BAT
label (`draws`) and draws `1 + 2t` weights. As for the first rung (`First3.lean`, Neon ruling option (E)) the rung is
read as two sub-protocols: its head (rounds `0 … k + 1`, window at the U-sum absorb) and its BAT tail (one round,
window at the BAT label absorb); `laterT3`'s absorbs fall where the head is frozen and the tail has not started.

**What is proved.**
* `LRungP` (one later rung's reading on the chain: the code's derivations, the binary rung's read-outs, the chain's
  widths and the two windows), `LRungP.lsub` (`rungCSub` at `binLaterRung`), `head`, `bat`, `err`; **`sub_rbr`**,
  **`head_rbr`**, **`bat_rbr`** (`binLaterRung_ok`, `rung_rbrWide_code`, `First3.headSub_rbr`/`tailSub_rbr`): the
  window cores, each round within `err` (`rungErr` at the code's biases); `lhead_sk`, `lbat_sk` (skeletons independent
  of the log).
* **The next statement read off the chain**: `rdDone`, `readAll` (the head's `k + 2` rounds and the BAT round, read at
  the two windows, both at step ends), `nextX` (the rung's statement and that reading; `none` when the reading is not
  complete). **`bat_alive_of_fin`**: when a header holds the complete reading and the rung's state of it (the final
  state: the next claim TRUE at the BAT draws, `nextVal = nextTgt`) holds, the BAT tail is alive on the whole chain.
* **`rung_hand`** (rung → next rung): the next rung's statement is `nextX`; its weights `Wt'` and its target
  `nextTgt` (the model's, from the extracted table at the positions) come from the reading, its table from the log at
  the root the reading names. If the next rung's start claim (`Good`) is TRUE, the BAT tail is alive. Premises: the
  W-message reader `gY` decodes that same table (`hgY`, definitional at the instance), and the weights identity
  `hW`: the next rung's claim on a table is the rung's `nextVal` on its flattening. `hW` is J5's open item (outgoing
  `generatorWeights` + folded coefficients + `maskTargetAdd` against `LaterRung.nextVal`); it is algebra on the
  reading, not a conclusion of this lemma, and is discharged per instance.
* **`base_hand`** (rung → BASE): the same with BASE's statement (`lbaseCSub`, `LaterBase.lean`) as the receiver
  (claim functional `claimB`, data row from the log at the named root, mask row from an extra header reading).
* The two no-reading guards: `next_none_false`, `base_none_false`.

Fixtures (`nonVacuity`): `rdDone` reads a one-round reading and refuses a two-round one; the zero-weight binary rung
(the receivers' `none` case) has a FALSE start claim at target `1` (`lrung_fix_doomed`: the bad event has a member);
the rung's per-round error at J's installed source-rung numbers (`jointSource_rungErr_le`, `2^20` points, `275`
positions) is below `2^-106`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JTowerSound.LaterBase

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JTower

open ZK60.Sound
open ZK60.Exec
open ZK60.B6b
open Code Prob
open scoped ENNReal

/-! ## 1. A complete reading -/

section Done

variable {D : Type}

/-- **A reading of exactly `n` rounds** (the rounds read; `none` when the reader left the schedule or read another
number of rounds). -/
def rdDone (n : ℕ) : CRS D → Option (List (List UInt8 × List D))
  | some (ptr, _, _) => if ptr.length = n then some ptr else none
  | none => none

theorem rdDone_eq_some (n : ℕ) (c : CRS D) (ptr : List (List UInt8 × List D)) :
    rdDone n c = some ptr ↔ ∃ pm ds, c = some (ptr, pm, ds) ∧ ptr.length = n := by
  constructor
  · intro h
    rcases c with _ | ⟨ptr', pm, ds⟩
    · cases h
    · simp only [rdDone] at h
      split_ifs at h with hl
      cases h
      exact ⟨pm, ds, rfl, hl⟩
  · rintro ⟨pm, ds, rfl, hl⟩
    simp [rdDone, hl]

end Done

/-! ## 2. One later rung on the code's chain -/

/-- **One later rung's reading on the code's chain**: the code's derivations (`p`, `eF`, `h`, `t` positions from `m2`
squeezes), the binary rung (`k` fold rounds, encoder `enc`, radius `e`, fold gap `B`, the switch's read-outs `uw`,
`src`, `upart`), the message decoders, the chain's widths `W`, the head's window `a` (the U-sum absorb) and the BAT
tail's window `a₃` (the BAT label absorb, label `labB`), the rounds' labels and messages, the statement reader. -/
structure LRungP (F μ ν M Sx : Type) [Field F] where
  p : ℕ
  eF : ZMod p × ZMod p ≃ F
  h : ℕ
  k : ℕ
  t : ℕ
  m2 : ℕ
  hnQ : t ≤ m2 * 4
  gM : M → F
  gR : M → F × F
  enc : (μ → F) →ₗ[F] (Fin (2 ^ h) → F)
  e : ℕ
  uw : (μ → F) → ℕ → F
  src : (ν → F) → μ → F
  upart : (ν → F) → μ → F
  B : ℕ
  W : UInt64 → ℕ
  a : ℕ
  a₃ : ℕ
  hasMsg : ℕ → Bool
  lab : ℕ → List UInt8
  labB : List UInt8
  dec : List UInt8 → M
  xOf : List (TItem × Dig) → Sx

namespace LRungP

variable {F μ ν M Sx : Type} [Field F] [Fintype F] [DecidableEq F] [Fintype μ] (L : LRungP F μ ν M Sx)

/-- The code's reading of the rung's digest transcript, with the next-message reader `gY` (it may read the log). -/
def rd (gY : M → ν → F) : RungRd F (Fin (2 ^ L.h)) ν (F × F) M Dg :=
  rungRdCode L.p L.eF L.h L.k L.t L.m2 L.hnQ L.gM L.gR gY

/-- The binary rung at the claim weights `Wt x`. -/
noncomputable def lG (Wt : Sx → (Fin L.k → Bool) → μ → F) (x : Sx) : LaterRung F (Fin (2 ^ L.h)) μ ν (Fin L.k → Bool) (F × F) :=
  binLaterRung L.enc L.e L.k (Wt x) L.uw L.src L.upart

/-- **The rung on the code's chain**: `rungCSub` at `binLaterRung`, window `a`, never released. -/
noncomputable def lsub (gY : M → ν → F) (Wt : Sx → (Fin L.k → Bool) → μ → F)
    (dat : Sx → RungData F (Fin (2 ^ L.h)) (Fin L.k → Bool)) : CSub Dig :=
  rungCSub L.p L.eF L.h L.k L.t L.m2 L.hnQ L.gM L.gR gY (L.lG Wt) dat L.B 2 L.e L.a L.hasMsg L.lab L.xOf L.dec
    (fun _ => False)

/-- **The rung's head**: rounds `0 … k + 1` (`ε`, the fold rounds, the positions). -/
noncomputable def head (gY : M → ν → F) (Wt : Sx → (Fin L.k → Bool) → μ → F)
    (dat : Sx → RungData F (Fin (2 ^ L.h)) (Fin L.k → Bool)) : CSub Dig :=
  headSub (L.lsub gY Wt dat) (L.k + 2)

/-- **The rung's BAT tail**: one round, its window at the BAT label absorb (its message). -/
noncomputable def bat (gY : M → ν → F) (Wt : Sx → (Fin L.k → Bool) → μ → F)
    (dat : Sx → RungData F (Fin (2 ^ L.h)) (Fin L.k → Bool)) : CSub Dig :=
  tailSub L.W (L.lsub gY Wt dat) (L.k + 2) L.a₃ (fun _ => true) (fun _ => L.labB)

/-- The rung's per-round error, `rungErr` at the code's biases. -/
noncomputable def err : ℝ≥0∞ :=
  rungErr F (Fin (2 ^ L.h)) L.B 2 L.e L.t (fp2Bias L.p ^ 2) (fp2Bias L.p ^ 2) 1 (fp2Bias L.p ^ (2 * (1 + 2 * L.t)))

/-- The round widths (they do not depend on the readers). -/
def Rw : ℕ → ℕ := (rungRdCode (ν := ν) L.p L.eF L.h L.k L.t L.m2 L.hnQ L.gM L.gR (fun _ _ => 0)).w

/-- The head's rounds. -/
def RH : Rounds := ⟨L.k + 2, L.Rw, L.hasMsg, L.lab⟩

/-- The BAT tail's rounds. -/
def RB : Rounds := tailR ⟨L.k + 3, L.Rw, L.hasMsg, L.lab⟩ (L.k + 2) (fun _ => true) (fun _ => L.labB)

theorem lhead_sk (gY : M → ν → F) (Wt : Sx → (Fin L.k → Bool) → μ → F)
    (dat : Sx → RungData F (Fin (2 ^ L.h)) (Fin L.k → Bool)) : (L.head gY Wt dat).sk = ⟨L.a, L.RH, L.err⟩ := rfl

theorem lbat_sk (gY : M → ν → F) (Wt : Sx → (Fin L.k → Bool) → μ → F)
    (dat : Sx → RungData F (Fin (2 ^ L.h)) (Fin L.k → Bool)) : (L.bat gY Wt dat).sk = ⟨L.a₃, L.RB, L.err⟩ := rfl

/-- **The rung is round-by-round sound on the code's chain** (`k + 3` rounds, error `err`), for every claim weights,
data and W-message reader, given its code's injectivity, distance and BCIKS20 bound (`Rung.rs_hyps` for the RS code). -/
theorem sub_rbr [NeZero L.p] (hh : L.h ≤ 64) {d : ℕ} (henc : Function.Injective L.enc)
    (hd : MinDist (LinearMap.range L.enc) d) (h2 : 2 * L.e < d) (hmca : MCA (LinearMap.range L.enc) L.e L.B)
    (gY : M → ν → F) (Wt : Sx → (Fin L.k → Bool) → μ → F) (dat : Sx → RungData F (Fin (2 ^ L.h)) (Fin L.k → Bool)) :
    RbrWide (L.lsub gY Wt dat).R.n (L.lsub gY Wt dat).R.w (L.lsub gY Wt dat).St (L.lsub gY Wt dat).ε :=
  rungCSub_rbr L.p L.eF hh L.k L.t L.m2 L.hnQ L.gM L.gR gY (L.lG Wt) dat
    (fun x => binLaterRung_ok L.enc L.e L.k (Wt x) L.uw L.src L.upart henc hd h2 hmca) (fun _ => rfl)
    (fun _ => le_rfl) (fun _ => rfl) L.a L.hasMsg L.lab L.xOf L.dec (fun _ => False)

/-- **The head is round-by-round sound** (`k + 2` rounds, error `err`). -/
theorem head_rbr [NeZero L.p] (hh : L.h ≤ 64) {d : ℕ} (henc : Function.Injective L.enc)
    (hd : MinDist (LinearMap.range L.enc) d) (h2 : 2 * L.e < d) (hmca : MCA (LinearMap.range L.enc) L.e L.B)
    (gY : M → ν → F) (Wt : Sx → (Fin L.k → Bool) → μ → F) (dat : Sx → RungData F (Fin (2 ^ L.h)) (Fin L.k → Bool)) :
    RbrWide (L.head gY Wt dat).R.n (L.head gY Wt dat).R.w (L.head gY Wt dat).St (L.head gY Wt dat).ε :=
  headSub_rbr (L.lsub gY Wt dat) (L.sub_rbr hh henc hd h2 hmca gY Wt dat) (L.k + 2)
    (by show L.k + 2 ≤ L.k + 3; omega)

/-- **The BAT tail is round-by-round sound** (one round, error `err`). -/
theorem bat_rbr [NeZero L.p] (hh : L.h ≤ 64) {d : ℕ} (henc : Function.Injective L.enc)
    (hd : MinDist (LinearMap.range L.enc) d) (h2 : 2 * L.e < d) (hmca : MCA (LinearMap.range L.enc) L.e L.B)
    (gY : M → ν → F) (Wt : Sx → (Fin L.k → Bool) → μ → F) (dat : Sx → RungData F (Fin (2 ^ L.h)) (Fin L.k → Bool)) :
    RbrWide (L.bat gY Wt dat).R.n (L.bat gY Wt dat).R.w (L.bat gY Wt dat).St (L.bat gY Wt dat).ε :=
  tailSub_rbr L.W (L.lsub gY Wt dat) (L.sub_rbr hh henc hd h2 hmca gY Wt dat) (L.k + 2) L.a₃ (fun _ => true)
    (fun _ => L.labB)

/-! ### The next statement read off the chain -/

/-- **The rung's complete reading of a header**: both windows at step ends, the head's `k + 2` rounds from `a`
(before `a₃`) and the BAT round from `a₃`. -/
def readAll (hdr : List (TItem × Dig)) : Option (List (List UInt8 × List Dig)) :=
  if tRem L.W (hdr.take L.a) = some 0 ∧ tRem L.W (hdr.take L.a₃) = some 0 then
    (rdDone (L.k + 2) (cRd L.RH L.W ((hdr.take L.a₃).drop L.a))).bind
      (fun ptr => (rdDone 1 (cRd L.RB L.W (hdr.drop L.a₃))).map (fun ρ => ptr ++ ρ))
  else none

/-- **The next statement**: the rung's statement and its complete reading (`none` without one). -/
def nextX (hdr : List (TItem × Dig)) : Option (Sx × List (List UInt8 × List Dig)) :=
  (L.readAll hdr).map (fun r => (L.xOf (hdr.take L.a), r))

/-- The reading decoded (messages by `dec`, digests as halves). -/
def ldr (r : List (List UInt8 × List Dig)) : List (M × List Dg) := r.map (fun q => (L.dec q.1, q.2.map halves))

/-- The next rung's message named by a reading (round `k + 1`'s). -/
def msgY (r : List (List UInt8 × List Dig)) : M := L.dec (r.getD (L.k + 1) ([], [])).1

/-- **The next target**: the model's `nextTgt` at the reading (the extracted table and U row at the drawn
positions). -/
noncomputable def nextT (gY : M → ν → F) (Wt : Sx → (Fin L.k → Bool) → μ → F)
    (dat : Sx → RungData F (Fin (2 ^ L.h)) (Fin L.k → Bool)) (x : Sx) (r : List (List UInt8 × List Dig)) : F :=
  (L.lG Wt x).nextTgt (dat x).V (dat x).u ((L.rd gY).rho (L.ldr r)) ((L.rd gY).tgt (L.lG Wt x).rp (dat x).T (L.ldr r))
    ((L.rd gY).pos (L.ldr r)) ((L.rd gY).beta (L.ldr r))

theorem readAll_some {hdr : List (TItem × Dig)} {r : List (List UInt8 × List Dig)} (h : L.readAll hdr = some r) :
    tRem L.W (hdr.take L.a) = some 0 ∧ tRem L.W (hdr.take L.a₃) = some 0
      ∧ ∃ ptr ρ, r = ptr ++ ρ ∧ rdDone (L.k + 2) (cRd L.RH L.W ((hdr.take L.a₃).drop L.a)) = some ptr
        ∧ rdDone 1 (cRd L.RB L.W (hdr.drop L.a₃)) = some ρ := by
  unfold readAll at h
  split_ifs at h with ht
  obtain ⟨ptr, hp, hr⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨ρ, hρ, rfl⟩ := Option.map_eq_some_iff.mp hr
  exact ⟨ht.1, ht.2, ptr, ρ, rfl, hp, hρ⟩

/-- **The BAT tail is alive when a header holds the complete reading and the rung's final state of it holds.** -/
theorem bat_alive_of_fin (gY : M → ν → F) (Wt : Sx → (Fin L.k → Bool) → μ → F)
    (dat : Sx → RungData F (Fin (2 ^ L.h)) (Fin L.k → Bool)) (ha : L.a ≤ L.a₃) (a' : ℕ) (ha' : L.a₃ ≤ a')
    (τ : List (TItem × Dig)) (hlen : a' ≤ τ.length) (r : List (List UInt8 × List Dig))
    (hr : L.readAll (τ.take a') = some r)
    (hfin : rungSt (L.rd gY) (L.lG Wt) dat (L.xOf (τ.take L.a)) (L.ldr r)) :
    rdAlive L.W (L.bat gY Wt dat) τ := by
  obtain ⟨ht₁, ht₃, ptr, ρ, rfl, hp, hρ⟩ := L.readAll_some hr
  obtain ⟨pm, ds, hc, hpl⟩ := (rdDone_eq_some _ _ _).mp hp
  obtain ⟨pm', ds', hc', hρl⟩ := (rdDone_eq_some _ _ _).mp hρ
  have hta : (τ.take a').take L.a = τ.take L.a := by rw [List.take_take, Nat.min_eq_left (by omega)]
  have hta₃ : (τ.take a').take L.a₃ = τ.take L.a₃ := by rw [List.take_take, Nat.min_eq_left ha']
  have ht3a : (τ.take L.a₃).take L.a = τ.take L.a := by rw [List.take_take, Nat.min_eq_left ha]
  rw [hta] at ht₁
  rw [hta₃] at ht₃ hc
  have hdrop : τ.drop L.a₃ = (τ.take a').drop L.a₃ ++ τ.drop a' := by
    conv_lhs => rw [← List.take_append_drop a' τ]
    exact List.drop_append_of_le_length (by rw [List.length_take]; omega)
  refine ⟨ht₃, ?_⟩
  show liftC (tailSt L.W (L.lsub gY Wt dat) (L.k + 2) (τ.take L.a₃)) (cRd L.RB L.W (τ.drop L.a₃))
  have hcB : cRd L.RB L.W (τ.drop L.a₃) = some (ρ, pm', ds') := by
    rw [hdrop]
    unfold cRd
    rw [List.foldl_append]
    unfold cRd at hc'
    rw [hc']
    exact foldl_cRdStep_frozen L.RB L.W (by show L.k + 3 - (L.k + 2) ≤ ρ.length; omega) _
  rw [hcB]
  refine ⟨by show tRem L.W ((τ.take L.a₃).take L.a) = some 0; rw [ht3a]; exact ht₁, ptr, pm, ds, hc, hpl, ?_⟩
  show rungSt (L.rd gY) (L.lG Wt) dat (L.xOf ((τ.take L.a₃).take L.a))
    ((ptr ++ ρ).map (fun q => (L.dec q.1, q.2.map halves)))
  rw [ht3a]
  show rungSt (L.rd gY) (L.lG Wt) dat (L.xOf (τ.take L.a)) ((ptr ++ ρ).map (fun q => (L.dec q.1, q.2.map halves)))
  exact hfin

/-- The decoded reading's length. -/
theorem dr_length (r : List (List UInt8 × List Dig)) : (L.ldr r).length = r.length := List.length_map _

/-- **The next message read by `gY` is the message `msgY` names**, on a reading of at least `k + 2` rounds. -/
theorem y_dr (gY : M → ν → F) (r : List (List UInt8 × List Dig)) (hr : L.k + 2 ≤ r.length) :
    (L.rd gY).y (L.ldr r) = gY (L.msgY r) := by
  have hlt : L.k + 1 < r.length := by omega
  show (((L.ldr r)[L.k + 1]?).map (fun e => gY e.1)).getD 0 = gY (L.dec (r.getD (L.k + 1) ([], [])).1)
  simp [ldr, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]

/-! ### The receivers -/

variable {μ' ν' M' : Type} [Fintype μ']

/-- **The next rung's claim weights**: `Wt'` of the statement, zero without one. -/
def nextWt {k' : ℕ} (Wt' : Sx × List (List UInt8 × List Dig) → (Fin k' → Bool) → μ' → F) :
    Option (Sx × List (List UInt8 × List Dig)) → (Fin k' → Bool) → μ' → F
  | some xr => Wt' xr
  | none => fun _ _ => 0

/-- **The next rung's data**: the table and U row the reading's next root names, read by `Vn`, `un` (from the log), and
the model's `nextTgt` at the reading; without a statement, zero tables and target `1` (a FALSE statement). -/
noncomputable def nextDat (gY : M → ν → F) (Wt : Sx → (Fin L.k → Bool) → μ → F)
    (dat : Sx → RungData F (Fin (2 ^ L.h)) (Fin L.k → Bool)) {h' k' : ℕ}
    (Vn : M → (Fin k' → Bool) → Fin (2 ^ h') → F) (un : M → Fin (2 ^ h') → F) :
    Option (Sx × List (List UInt8 × List Dig)) → RungData F (Fin (2 ^ h')) (Fin k' → Bool)
  | some (x, r) => ⟨Vn (L.msgY r), un (L.msgY r), L.nextT gY Wt dat x r⟩
  | none => ⟨fun _ _ => 0, fun _ => 0, 1⟩

/-- **The guard**: without a statement the next rung's start claim is false. -/
theorem next_none_false (L' : LRungP F μ' ν' M' (Option (Sx × List (List UInt8 × List Dig))))
    (gY : M → ν → F) (Wt : Sx → (Fin L.k → Bool) → μ → F) (dat : Sx → RungData F (Fin (2 ^ L.h)) (Fin L.k → Bool))
    (Wt' : Sx × List (List UInt8 × List Dig) → (Fin L'.k → Bool) → μ' → F)
    (Vn : M → (Fin L'.k → Bool) → Fin (2 ^ L'.h) → F) (un : M → Fin (2 ^ L'.h) → F) :
    ¬ (L'.lG (nextWt Wt') none).Good (L.nextDat gY Wt dat Vn un none).V (L.nextDat gY Wt dat Vn un none).T := by
  rintro ⟨-, h⟩
  have h0 : (L'.lG (nextWt Wt') none).claim ((L'.lG (nextWt Wt') none).dec (fun _ _ => 0)) = 0 := by
    show ∑ b, ∑ c, (0 : F) * _ = 0
    simp
  exact zero_ne_one (h0.symm.trans h)

/-- **The hand-off from a later rung to the next later rung.** The next rung (`L'`) reads its statement by `nextX`
(`hxOf`), its claim weights `nextWt Wt'`, its data `nextDat`. If its start claim is TRUE at its window `L'.a ≥ a₃`,
the rung's BAT tail is alive on the whole chain. Premises: the rung's W-message reader `gY` decodes the table `Vn`
names, flattened by `fl` (`hgY`); the weights identity `hW` (the next claim on a table is the rung's `nextVal` on its
flattening). -/
theorem rung_hand (L' : LRungP F μ' ν' M' (Option (Sx × List (List UInt8 × List Dig))))
    (gY : M → ν → F) (Wt : Sx → (Fin L.k → Bool) → μ → F) (dat : Sx → RungData F (Fin (2 ^ L.h)) (Fin L.k → Bool))
    (gY' : M' → ν' → F) (Wt' : Sx × List (List UInt8 × List Dig) → (Fin L'.k → Bool) → μ' → F)
    (Vn : M → (Fin L'.k → Bool) → Fin (2 ^ L'.h) → F) (un : M → Fin (2 ^ L'.h) → F)
    (fl : ((Fin L'.k → Bool) → μ' → F) → ν → F) (hxOf : L'.xOf = L.nextX)
    (hgY : ∀ m, gY m = fl (decodeRows L'.enc L'.e (Vn m)))
    (hW : ∀ x r (X : (Fin L'.k → Bool) → μ' → F), (∑ b, ∑ c, Wt' (x, r) b c * X b c)
      = (L.lG Wt x).nextVal ((L.rd gY).eps (L.ldr r)) ((L.rd gY).rho (L.ldr r)) (fl X) ((L.rd gY).pos (L.ldr r))
        ((L.rd gY).beta (L.ldr r)))
    (ha : L.a ≤ L.a₃) (ha' : L.a₃ ≤ L'.a) (τ : List (TItem × Dig)) (hlen : L'.a ≤ τ.length)
    (hst : (L'.lsub gY' (nextWt Wt') (L.nextDat gY Wt dat Vn un)).St (τ.take L'.a) []) :
    rdAlive L.W (L.bat gY Wt dat) τ := by
  have hst' : rungSt (L'.rd gY') (L'.lG (nextWt Wt')) (L.nextDat gY Wt dat Vn un) (L'.xOf (τ.take L'.a)) [] := hst
  rw [rungSt_nil, hxOf] at hst'
  rcases hx : L.nextX (τ.take L'.a) with _ | ⟨x, r⟩
  · rw [hx] at hst'
    exact absurd hst' (L.next_none_false L' gY Wt dat Wt' Vn un)
  · rw [hx] at hst'
    obtain ⟨r', hr, hxr⟩ := Option.map_eq_some_iff.mp hx
    simp only [Prod.mk.injEq] at hxr
    obtain ⟨hxx, rfl⟩ := hxr
    have hta : (τ.take L'.a).take L.a = τ.take L.a := by rw [List.take_take, Nat.min_eq_left (by omega)]
    rw [hta] at hxx
    subst hxx
    obtain ⟨-, -, ptr, ρ, rfl, hp, hρ⟩ := L.readAll_some hr
    obtain ⟨-, -, -, hpl⟩ := (rdDone_eq_some _ _ _).mp hp
    obtain ⟨-, -, -, hρl⟩ := (rdDone_eq_some _ _ _).mp hρ
    have hdl : (L.ldr (ptr ++ ρ)).length = L.k + 3 := by rw [L.dr_length, List.length_append, hpl, hρl]
    refine L.bat_alive_of_fin gY Wt dat ha L'.a ha' τ hlen _ hr ?_
    rw [rungSt_fin _ _ _ _ (by show L.k + 3 ≤ _; omega)]
    obtain ⟨-, hg⟩ := hst'
    have hg' : (∑ b, ∑ c, Wt' (L.xOf (τ.take L.a), ptr ++ ρ) b c
        * decodeRows L'.enc L'.e (Vn (L.msgY (ptr ++ ρ))) b c) = L.nextT gY Wt dat (L.xOf (τ.take L.a)) (ptr ++ ρ) :=
      hg
    rw [hW, ← hgY, ← L.y_dr gY (ptr ++ ρ) (by rw [List.length_append, hpl, hρl]; omega)] at hg'
    exact hg'

/-- **BASE's statement from the rung's reading**: BASE's claim `claimB` of the statement and reading (zero without
one), BASE's data row from the log at the reading's next root (`Dn`), its mask row from an extra header reading `z`
(`Mn`), its target the model's `nextTgt` (`1` without a statement: a FALSE statement). -/
noncomputable def baseH {ιB μB Z : Type} (encB : (μB → F) →ₗ[F] (ιB → F)) (eB : ℕ)
    (claimB : Sx × List (List UInt8 × List Dig) → (μB → F) →ₗ[F] F) :
    Option (Sx × List (List UInt8 × List Dig)) × Z → BaseRung F ιB μB
  | (some xr, _) => ⟨encB, eB, claimB xr⟩
  | (none, _) => ⟨encB, eB, 0⟩

/-- BASE's data from the rung's reading. -/
noncomputable def baseDat (gY : M → ν → F) (Wt : Sx → (Fin L.k → Bool) → μ → F)
    (dat : Sx → RungData F (Fin (2 ^ L.h)) (Fin L.k → Bool)) {ιB Z : Type} (Dn : M → ιB → F) (Mn : Z → ιB → F) :
    Option (Sx × List (List UInt8 × List Dig)) × Z → LBaseData F ιB
  | (some (x, r), z) => ⟨Dn (L.msgY r), Mn z, L.nextT gY Wt dat x r⟩
  | (none, _) => ⟨0, 0, 1⟩

/-- **The guard for BASE**: without a statement BASE's start claim is false. -/
theorem base_none_false {ιB μB Z : Type} [Fintype ιB] (gY : M → ν → F) (Wt : Sx → (Fin L.k → Bool) → μ → F)
    (dat : Sx → RungData F (Fin (2 ^ L.h)) (Fin L.k → Bool)) (encB : (μB → F) →ₗ[F] (ιB → F)) (eB : ℕ)
    (claimB : Sx × List (List UInt8 × List Dig) → (μB → F) →ₗ[F] F) (Dn : M → ιB → F) (Mn : Z → ιB → F) (z : Z) :
    ¬ (baseH encB eB claimB (none, z)).Good (L.baseDat gY Wt dat Dn Mn (none, z)).d₀
      (L.baseDat gY Wt dat Dn Mn (none, z)).T := by
  rintro ⟨-, h⟩
  have h0 : (baseH encB eB claimB (none, z)).claim ((baseH encB eB claimB (none, z)).decU 0) = 0 := rfl
  exact zero_ne_one (h0.symm.trans h)

/-- **The hand-off from the last later rung to BASE.** BASE (`lbaseCSub`, window `aB ≥ a₃`) reads its statement as
the rung's `nextX` together with an extra header reading `zOf` (`hxOf`); if its start claim is TRUE, the rung's BAT
tail is alive on the whole chain. Premises: `gY` decodes BASE's data row (`hgY`), and BASE's claim on a message is the
rung's `nextVal` on its flattening (`hW`). -/
theorem base_hand {μB Z MB : Type} (gY : M → ν → F) (Wt : Sx → (Fin L.k → Bool) → μ → F)
    (dat : Sx → RungData F (Fin (2 ^ L.h)) (Fin L.k → Bool)) (pB : ℕ) (eFB : ZMod pB × ZMod pB ≃ F) (hB tB m2B : ℕ)
    (hnQB : tB ≤ m2B * 4) (gMt : MB → F) (gRB : MB → μB → F) (encB : (μB → F) →ₗ[F] (Fin (2 ^ hB) → F)) (eB : ℕ)
    (claimB : Sx × List (List UInt8 × List Dig) → (μB → F) →ₗ[F] F) (Dn : M → Fin (2 ^ hB) → F)
    (Mn : Z → Fin (2 ^ hB) → F) (A eA aB : ℕ) (hasMsgB : ℕ → Bool) (labB : ℕ → List UInt8)
    (xOfB : List (TItem × Dig) → Option (Sx × List (List UInt8 × List Dig)) × Z) (zOf : List (TItem × Dig) → Z)
    (decB : List UInt8 → MB) (relB : List (TItem × Dig) → Prop) (fl : (μB → F) → ν → F)
    (hxOf : ∀ hdr, xOfB hdr = (L.nextX hdr, zOf hdr))
    (hgY : ∀ m, gY m = fl (decodeRows encB eB (fun _ : Unit => Dn m) ()))
    (hW : ∀ x r (v : μB → F), claimB (x, r) v
      = (L.lG Wt x).nextVal ((L.rd gY).eps (L.ldr r)) ((L.rd gY).rho (L.ldr r)) (fl v) ((L.rd gY).pos (L.ldr r))
        ((L.rd gY).beta (L.ldr r)))
    (ha : L.a ≤ L.a₃) (ha' : L.a₃ ≤ aB) (τ : List (TItem × Dig)) (hlen : aB ≤ τ.length)
    (hst : (lbaseCSub pB eFB hB tB m2B hnQB gMt gRB (baseH encB eB claimB) (L.baseDat gY Wt dat Dn Mn) A eA aB
      hasMsgB labB xOfB decB relB).St (τ.take aB) []) :
    rdAlive L.W (L.bat gY Wt dat) τ := by
  have hst' : lbaseSt (lbaseRdCode pB eFB hB tB m2B hnQB gMt gRB) (baseH encB eB claimB)
      (L.baseDat gY Wt dat Dn Mn) (xOfB (τ.take aB)) [] := hst
  rw [lbaseSt_nil, hxOf] at hst'
  rcases hx : L.nextX (τ.take aB) with _ | ⟨x, r⟩
  · rw [hx] at hst'
    exact absurd hst' (L.base_none_false gY Wt dat encB eB claimB Dn Mn _)
  · rw [hx] at hst'
    obtain ⟨r', hr, hxr⟩ := Option.map_eq_some_iff.mp hx
    simp only [Prod.mk.injEq] at hxr
    obtain ⟨hxx, rfl⟩ := hxr
    have hta : (τ.take aB).take L.a = τ.take L.a := by rw [List.take_take, Nat.min_eq_left (by omega)]
    rw [hta] at hxx
    subst hxx
    obtain ⟨-, -, ptr, ρ, rfl, hp, hρ⟩ := L.readAll_some hr
    obtain ⟨-, -, -, hpl⟩ := (rdDone_eq_some _ _ _).mp hp
    obtain ⟨-, -, -, hρl⟩ := (rdDone_eq_some _ _ _).mp hρ
    have hdl : (L.ldr (ptr ++ ρ)).length = L.k + 3 := by rw [L.dr_length, List.length_append, hpl, hρl]
    refine L.bat_alive_of_fin gY Wt dat ha aB ha' τ hlen _ hr ?_
    rw [rungSt_fin _ _ _ _ (by show L.k + 3 ≤ _; omega)]
    obtain ⟨-, hg⟩ := hst'
    have hg' : claimB (L.xOf (τ.take L.a), ptr ++ ρ)
        (decodeRows encB eB (fun _ : Unit => Dn (L.msgY (ptr ++ ρ))) ())
        = L.nextT gY Wt dat (L.xOf (τ.take L.a)) (ptr ++ ρ) := hg
    rw [hW, ← hgY, ← L.y_dr gY (ptr ++ ρ) (by rw [List.length_append, hpl, hρl]; omega)] at hg'
    exact hg'

end LRungP

end ZK60.Lib.SegmentRun.JTower

namespace ZK60.Lib.SegmentRun.JTowerSound.LaterRung

open ZK60.Sound ZK60.Exec ZK60.B6b ZK60.Lib.SegmentRun.JTower
open scoped ENNReal

/-- **The failure fixture**: the binary rung with zero weights (the receivers' `none` case) has a FALSE start claim
at target `1`, over the field of four elements: the rounds' bad event (`¬ Good`) has a member. -/
theorem lrung_fix_doomed :
    ¬ (binLaterRung (E := LBF) (ν := Fin 1) (LinearMap.id : (Fin (2 ^ 0) → LBF) →ₗ[LBF] (Fin (2 ^ 0) → LBF)) 0 0
      (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0)).Good (fun _ _ => 0) 1 := by
  rintro ⟨-, h⟩
  simp [binLaterRung] at h

/-- The component's non-vacuity (gate convention): (1) `rdDone 1` reads a one-round reading and refuses the same
reading as a two-round one (the complete-reading guard of `readAll`/`nextX` is a real check); (2) the binary rung with
zero weights has a FALSE start claim at target `1` (`lrung_fix_doomed`: the window cores' bad event has a member, and
the receivers' `none` case is a false statement); (3) the per-round error `err` of a later rung at J's installed
source-rung numbers (`2^20` points, `275` positions, BCIKS20 gap `2^20`) is within `2^-106` for any field of `p²`
elements (`jointSource_rungErr_le`): below `1`. -/
noncomputable def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := rdDone 1 (some ([(([] : List UInt8), ([] : List ℕ))], none, [])) = some [([], [])]
  honestAccepts _ := rdDone 2 (some ([(([] : List UInt8), ([] : List ℕ))], none, [])) = none
    ∧ ¬ (binLaterRung (E := LBF) (ν := Fin 1) (LinearMap.id : (Fin (2 ^ 0) → LBF) →ₗ[LBF] (Fin (2 ^ 0) → LBF)) 0 0
      (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0)).Good (fun _ _ => 0) 1
    ∧ ∀ (F : Type) [Fintype F], Fintype.card F = ZK60.Circuit.gP ^ 2 →
      rungErr F (Fin (2 ^ 20)) (2 ^ 20) 2 ZK60.J.sourceRung.radius 275 (fp2Bias ZK60.Circuit.gP ^ 2)
        (fp2Bias ZK60.Circuit.gP ^ 2) 1 (fp2Bias ZK60.Circuit.gP ^ (2 * (1 + 2 * 275))) ≤ (2⁻¹ : ℝ≥0∞) ^ 106

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨(), rfl, rfl, lrung_fix_doomed, fun _ _ hF => jointSource_rungErr_le hF⟩

end ZK60.Lib.SegmentRun.JTowerSound.LaterRung
