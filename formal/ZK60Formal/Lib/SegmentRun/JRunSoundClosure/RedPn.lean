/-
Profile J v2 (D109), the reduction lane, block D data (the coordinator's item 3b), part 2: **S's role data `RD` at the
PIN `kr = 7`, W2's decoding radius `e2` and the W2 fit `hL2`**.

The dry run takes the block D data `RD`, `Rm`, `msX`, `hL2`, `e2` as parameters of S's block instances
`SBLs.b4SSw`. At S:

* **`rdS`**: J7's role data `BatRS.jcRJS` at S's tags, the first rung's code logs `21` / `21`, H's `42` lanes, the
  identity positions, `kr = 7` (the PIN; S's first geometry has `G.k = 7`, `BatHgS.gk7`), `rows = 76` (A's `36` and H's
  `40` rows, `jSegS_rows`), the installed first-rung radius `e = 524150` (`ZK60.B6b.firstRungV2.radius`,
  `rdS_e`) and the legacy row's `Q = 256` extra columns (the shield block's claim layout `claimSem U r 14 256`,
  `BlockInstShield`);
* `rdS_he`: the radius premise of `BatRS.jcRJS_atG_src` (`2e < 2^21 − (2^20 + 274)`) at `rdS`;
* **`e2S`**: W2's accounting radius `ZK60.B6b.w2V2.radius` (`e2S_eq : e2S = 114619`), inside unique decoding
  (`e2S_ud`);
* **`hL2S`**: `32 + 8·lanes ≤ Lq` for W2 from `2^20 ≤ Lq` (`SWSdP.hLwS`);
* `Rm`, `msX` at S are J7b's `SBPo3.RmS` and `SBFm.msXS` (the salted extraction `SWExt.cxS` at `cfg.P₀.stageTag`,
  `23` slots), with `hlin := SBPo3.hlinS`: no new definition here.

No premise. No probability bound; the constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the radius `e2S = 114619` is inside W2's unique-decoding bound;
failure control: `114620` is not.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatRS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatHgS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWSdP
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.RedPn

open ZK60 ZK60.Sound ZK60.Exec ZK60.J.Blk
open ZK60.B6b.TowerExec (Role)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.D4R (JcRD)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatSI (jSegS)

/-! ## 1. The role data at the PIN -/

/-- **S's first geometry has `76` rows** (A's `36`, H's `40`), at every key and count. -/
theorem jSegS_rows (key : Option Dig) (kO : Dig) (n cnt m2 wB : ℕ) :
    (jSegS key kO n cnt m2 wB).G.a.rows + (jSegS key kO n cnt m2 wB).G.h.rows = 76 := by
  show shpAV2.rows + shpHV2.rows = 76
  decide

/-- **S's `kr` is `7`** (J7's `BatHgS.gk7`). -/
theorem jSegS_k (key : Option Dig) (kO : Dig) (n cnt m2 wB : ℕ) : (jSegS key kO n cnt m2 wB).G.k = 7 :=
  BatHgS.gk7 key kO n cnt m2 wB

/-- **S's role data at the PIN `kr = 7`**: `BatRS.jcRJS` at code logs `21` / `21`, H's `42` lanes, the identity
positions, `76` rows, the installed first-rung radius `524150` and `Q = 256`. -/
noncomputable def rdS (tags : Role → MTag) (Lq : ℕ) (h64 : 64 ≤ Lq) :
    JcRD Lq 7 (Fin (2 ^ 20 + 275)) (Fin (2 ^ 21)) :=
  BatRS.jcRJS tags Lq h64 21 21 42 (fun j => (j : ℕ)) 7 76 524150 256

/-- `rdS`'s radius is the installed first-rung radius. -/
theorem rdS_e (tags : Role → MTag) (Lq : ℕ) (h64 : 64 ≤ Lq) : (rdS tags Lq h64).e = ZK60.B6b.firstRungV2.radius := by
  have hr : ZK60.B6b.firstRungV2.radius = 524150 := by decide
  rw [hr]
  rfl

/-- **`he` at `rdS`** (the radius premise of `BatRS.jcRJS_atG_src`). -/
theorem rdS_he (tags : Role → MTag) (Lq : ℕ) (h64 : 64 ≤ Lq) : 2 * (rdS tags Lq h64).e < 2 ^ 21 - (2 ^ 20 + 274) := by
  show 2 * 524150 < 2 ^ 21 - (2 ^ 20 + 274)
  norm_num

/-! ## 2. W2's radius and fit -/

/-- **W2's decoding radius at S**: the accounting radius of the installed W2 rung. -/
def e2S : ℕ := ZK60.B6b.w2V2.radius

theorem e2S_eq : e2S = 114619 := by decide

/-- `e2S` is inside W2's unique-decoding bound (`2e < 2^18 − (2^15 + 138 − 1)`). -/
theorem e2S_ud : 2 * e2S < 2 ^ 18 - (2 ^ 15 + 138 - 1) := by
  rw [e2S_eq]
  norm_num

/-- **`hL2` at S** from `2^20 ≤ Lq`. -/
theorem hL2S {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) : 32 + 8 * laterV2.w2.lanes ≤ Lq :=
  (SWSdP.hLwS (Lq := Lq) hL20).1

/-! ## Non-vacuity -/

/-- Premise: a W2 radius inside unique decoding; honest: S's `e2S`. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises e := 2 * e < 2 ^ 18 - (2 ^ 15 + 138 - 1)
  honestAccepts e := e = e2S

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨e2S, e2S_ud, rfl⟩

theorem nonVacuity_fail : ¬ (2 * 114620 < 2 ^ 18 - (2 ^ 15 + 138 - 1)) := by norm_num

end ZK60.Lib.SegmentRun.JRunSoundClosure.RedPn
