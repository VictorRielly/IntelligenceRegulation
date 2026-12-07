/-
Profile J (`w16b6j-dev-v1`), lane J7 instance (D108): **the LogUp size at J derived from J's installed block shape**,
against `ConstJ.capB .lk = 37774697`.

J's block is W16R2's Shieldstral T128 `export_u1` block (`BlockInstW16Shield.shShieldW16U1`: domain logs
`L 14, D 19, Q 19, Kv 17, S 19, F 21`). LogUp's bound reads the split of the lookups into singles `ι` and pairs `π`
only through `N = |ι| + 2|π|`, the number of looked-up tuples (`CircuitHelpers.helper_split_count`); the tuples are
the range lookups of every padded cube position plus ONE functional query per position of `Dom::S` (the exp tuple) and
of `Dom::F` (the ACT tuple) (`CircuitHelpers`' header; shape.rs `helpers`).

* `perW16ShieldJ`: the range lookups per position, the shape corpus's `LOOKUPS L:2,D:19,F:7,Q:6,Kv:6,S:7` record of
  profile `private-block-shieldstral-3b-t128-lh24-w16r2/2` (`results/zk60_lean_l17_20261107/shape_corpus.txt:13`);
* `lkCountJ_eq`: `BlockAlgShapes.lkCount shShieldW16U1 perW16ShieldJ = 32276480`;
* `nLkJ`, **`nLkJ_eq`**: `N = 32276480 + 2^19 + 2^21 = 34897920`;
* `tdJ = 127668`: the distinct table tuples `M` (the W16R2 recount's `T_d`; J's tables are not modelled in Lean, so `M`
  stays an input: `Entry.tablesOk` is a bare `Bool`);
* **`lkSizeJ`**: `N + 2M = 35153256`, the bound every W16R2 block statement takes (`BlockDefineW16Final`'s `he`);
* **`lkSizeJ_cap`**: `N + 2M + 1 ≤ capB .lk`, with slack `2621440` (`capLk_slack`): ConstJ's literal `37774696 + 1` is
  the reading `N = 32276480 + 2·(2^19 + 2^21)` (`lkSizeJ_double`), which counts each functional query twice. The cap
  is therefore valid (conservative); the exact cap is `35153257`;
* `lk_he_J`: any split with `N = nLkJ` and at most `tdJ` distinct table tuples meets `N + 2M + 1 ≤ capB .lk`.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at `N = nLkJ` the cap holds and `N` exceeds the range lookups alone
(the functional queries are counted); failure fixture `lkSizeJ_fail`: `N` one tuple beyond the slack exceeds the
cap. No probability bound here.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.BlockAlgShapes
import ZK60Formal.BlockInstW16Shield
import ZK60Formal.CircuitHelpers
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.ConstJ
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.LkSizeJ

open ZK60.Exec.Slot.W16R2 (Dom shShieldW16U1)
open ZK60.Exec.Block (lkCount)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJ (capB)

/-- **J's range lookups per cube position**, by domain (the shape corpus's `LOOKUPS` record of the W16R2 Shieldstral
T128 profile). -/
def perW16ShieldJ : Dom → ℕ
  | .L => 2 | .D => 19 | .Q => 6 | .Kv => 6 | .S => 7 | .F => 7 | _ => 0

/-- J's block looks up `32,276,480` range tuples over its padded cubes. -/
theorem lkCountJ_eq : lkCount shShieldW16U1 perW16ShieldJ = 32276480 := by decide

/-- **The looked-up tuples of J's block**: the range lookups plus one exp tuple per `Dom::S` position and one ACT
tuple per `Dom::F` position. -/
def nLkJ : ℕ := lkCount shShieldW16U1 perW16ShieldJ + 2 ^ shShieldW16U1.logs .S + 2 ^ shShieldW16U1.logs .F

theorem nLkJ_eq : nLkJ = 34897920 := by decide

/-- The distinct table tuples `M` at J (the W16R2 recount's `T_d`; an input, see the header). -/
def tdJ : ℕ := 127668

/-- **`N + 2M` at J**. -/
theorem lkSizeJ : nLkJ + 2 * tdJ = 35153256 := by decide

/-- **ConstJ's LogUp cap is valid at J**: `N + 2M + 1 ≤ capB .lk`. -/
theorem lkSizeJ_cap : nLkJ + 2 * tdJ + 1 ≤ capB .lk := by decide

/-- The cap's slack: `capB .lk = N + 2M + 1 + 2621440`. -/
theorem capLk_slack : capB .lk = nLkJ + 2 * tdJ + 1 + 2621440 := by decide

/-- **ConstJ's literal is the double-counting reading**: `32276480 + 2·(2^19 + 2^21) + 2M = 37774696`. -/
theorem lkSizeJ_double :
    lkCount shShieldW16U1 perW16ShieldJ + 2 * (2 ^ shShieldW16U1.logs .S + 2 ^ shShieldW16U1.logs .F) + 2 * tdJ
      + 1 = capB .lk := by decide

/-- **The cap for any split at J's counts**: `|ι| + 2|π| = N` and at most `M` distinct table tuples. -/
theorem lk_he_J {ι π κ T' : Type} [Fintype ι] [Fintype π] [DecidableEq T'] (T : κ → T') [Fintype κ]
    (hN : Fintype.card ι + 2 * Fintype.card π = nLkJ) (hM : (Finset.univ.image T).card ≤ tdJ) :
    Fintype.card ι + 2 * Fintype.card π + 2 * (Finset.univ.image T).card + 1 ≤ capB .lk := by
  have h := lkSizeJ_cap
  omega

/-- Failure fixture: one tuple beyond the slack exceeds the cap, so the comparison is exact. -/
theorem lkSizeJ_fail : ¬ (nLkJ + 2621441 + 2 * tdJ + 1 ≤ capB .lk) := by decide

/-! ## Non-vacuity -/

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises n := n = nLkJ
  honestAccepts n := n + 2 * tdJ + 1 ≤ capB .lk ∧ lkCount shShieldW16U1 perW16ShieldJ < n

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨nLkJ, rfl, lkSizeJ_cap, by decide⟩

end ZK60.Lib.SegmentRun.JRunSoundClosure.LkSizeJ
