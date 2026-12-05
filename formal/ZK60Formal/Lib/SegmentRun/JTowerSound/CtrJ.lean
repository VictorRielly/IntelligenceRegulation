/-
D102 step 7, lane J7 tower soundness: **W2's starting counter at the first rung's end** (the later-rungs lane's
premise `hc2` of `LaterCtr.ljHok`).

The first rung hands the later rungs the W2 batch `b2` (`firstBatchW`, `B6bFirstExec.lean`), whose transcript `b2.tr`
is the one after the BAT's draws. On `K_open` the positions' transcript `t4` is at counter `kr + 1 + m2`
(`SegBat.seg2Tr_counter`; `BatChainJ`'s `hc4`), the column absorbs `blockT3` do not squeeze, and the BAT label absorb
and its `wB = 1 + 2·|gens|` draws squeeze `wB` times (`SegBat.exec_seg3`):

* `stpsSq_t3` (the column absorbs' steps have no squeeze), `stpsSq_batS` (the BAT's steps squeeze `wB` times);
* **`hc2_bat`**: an accepting `firstBatchW` after `blockT3` from a transcript at counter `kr + 1 + m2` returns a batch
  whose transcript is at counter `kr + 1 + m2 + wB`, exactly `LaterCtr.ljHok`'s `hc2`.

Premises (none carries the conclusion): the positions' transcript counter `hc4` (an executable fact on the accepting
first rung: `SegBat.seg2Tr_counter` on `exec_seg2`'s transcript) and `hwB : wB = 1 + 2·|gens|` (the profile's BAT
width on acceptance, `BatChainJ`'s `hwB'`).

No probability bound. Witness `nonVacuity`: the BAT's steps at `wB = 5` squeeze `5` times; failure fixture: the
column absorbs alone (`t3Stps` at two pairs) squeeze `0` times, so a counter read off them would not advance.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JTowerSound.HrecvJ

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JTowerSound.CtrJ

open ZK60.Sound
open ZK60.Exec
open ZK60.B6b.TowerExec (Shp WTerm Batch blockT3 firstBatchW)
open ZK60.Lib.SegmentRun.JTower

/-- The column absorbs' steps (`blockT3`) have no squeeze. -/
theorem stpsSq_t3 (pt : Fp2) (gens : List (ℕ × Fp2 × Fp2)) : Link.stpsSq (t3Stps pt gens) = 0 := by
  have hg : ∀ gs : List (ℕ × Fp2 × Fp2), Link.stpsSq (gs.flatMap (fun g =>
      [Link.Stp.ab (ascii "b6b-w2-old-index") (le64 (UInt64.ofNat g.1)),
        Link.Stp.ab (ascii "b6b-w2-old-targets") (fpB [g.2.1, g.2.2])])) = 0 := by
    intro gs
    induction gs with
    | nil => rfl
    | cons g gs ih =>
      rw [List.flatMap_cons, Link.stpsSq_append, ih]
      rfl
  unfold t3Stps
  rw [Link.stpsSq_cons, hg]
  rfl

/-- The BAT's steps squeeze `wB` times. -/
theorem stpsSq_batS (wB : ℕ) : Link.stpsSq (batStps wB) = wB := by
  unfold batStps
  rw [Link.stpsSq_cons, Link.stpsSq_cons]
  show 0 + (wB + 0) = wB
  omega

/-- **W2's starting counter at the first rung's end** (module header): `LaterCtr.ljHok`'s `hc2`. -/
theorem hc2_bat (H : HIn → Dig) (t4 : Tr) (kr m2 wB : ℕ) (hc4 : t4.counter = UInt64.ofNat (kr + 1 + m2))
    (nttLog : ℕ) (src : Shp) (mw : ℕ) (nxt : Shp) (eps ptarget : Fp2) (point : List Fp2) (ts : List WTerm)
    (gens : List (ℕ × Fp2 × Fp2)) (z : Bool) (b2 : Batch) (hwB : wB = 1 + 2 * gens.length)
    (hb : firstBatchW H nttLog src mw nxt (blockT3 H t4 ptarget gens) (ascii "b6b-w2-bat-weights") eps ptarget point
      ts gens z = some b2) :
    b2.tr.counter = UInt64.ofNat (kr + 1 + m2 + wB) := by
  obtain ⟨sc, tg, ps, t5, w, hd, -, rfl⟩ := firstBatchW_eq H nttLog src mw nxt _ _ eps ptarget point ts gens z b2 hb
  show t5.counter = _
  rw [exec_seg3 H t4 ptarget gens z sc tg ps t5 wB hwB hd, runOps_counter, Link.opsCtr_stpsOps, hc4,
    Link.stpsSq_append, stpsSq_t3, stpsSq_batS, Nat.zero_add, Link.u64_ofNat_add]

/-- The component's non-vacuity (gate convention, module header). -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := (5 : ℕ) = 1 + 2 * 2
  honestAccepts _ := Link.stpsSq (batStps 5) = 5
    ∧ Link.stpsSq (t3Stps Fp2.zero [(0, Fp2.zero, Fp2.zero), (1, Fp2.zero, Fp2.zero)]) ≠ 5

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨(), rfl, stpsSq_batS 5, by rw [stpsSq_t3]; decide⟩

end ZK60.Lib.SegmentRun.JTowerSound.CtrJ
