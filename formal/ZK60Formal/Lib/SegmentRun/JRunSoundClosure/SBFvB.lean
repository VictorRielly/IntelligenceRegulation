/-
Profile J v2 (D109), lane J7b, the block side of the later windows at the SUV seal, item 1 (part b): **the first-rung
values `LaterFirstVals` from an accepted BLOCK first rung** (`SBFv.lfv_fjR`'s block twin, generic in the leaf rule),
and the W2 hand-off's first-rung replay.

* **`oldColsR_fstB`**: the accepted old columns' generators sit at the drawn positions;
* **`lfv_fbR`** (generic in the leaf rule `lr`, the first geometry `Gf`, the reader `J`): an accepting
  `firstBlockReplayR lr` gives a `LaterFirstVals J nttLog Gf.a Gf.uWords tsOf Gf.w2 L b2 G` with the transcript before
  `ε` (`firstStartT` at the block's opening transcript), the fold rounds, the W2 root absorb under the block label,
  the old columns, `t5 = blockT3 ..`, the block BAT label, the zero policy and the three read messages named;
* **`w2HandOf_rep`**: the W2 hand-off's batch IS its first rung's replay at the bind's parent and draws, on the tower
  the hand-off decodes (`SBRqB.w2HandOf_dec` with the bind and the replay kept).

Premises: the reader shape equalities `J.kr = Gf.k`, `J.t = Gf.a.checks`, `2 ^ J.h = Gf.a.domain`, the fit `hm` of the
batch's rows (public shape facts), and the reader fact `hR` (the reader returns the run's own claim terms; it is the
reader instance's obligation, discharged where the reader is fixed, as for the census). None carries a conclusion.
No probability bound; the constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `SBFv`'s.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBFv
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatRA
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SBFvB

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.B6b ZK60.B6b.TowerExec
open ZK60.Circuit (GF gP)
open ZK60.Lib.SegmentRun.JTower
open ZK60.Lib.SegmentRun.JTowerSound.LaterEvW (LaterFirstVals)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule oldColsR firstBlockReplayR)

/-! ## 1. The old columns' positions -/

section Small

variable (H : HIn → Dig)

/-- **The accepted old columns' generators sit at the drawn positions.** -/
theorem oldColsR_fstB (lr : LeafRule) (tags : Role → MTag) (Gf : FirstGeo) (aRoot hRoot : Dig) (point : List Fp2)
    (pos : List ℕ) (cols : List OldCol) (gens : List (ℕ × Fp2 × Fp2)) (hl : pos.length = cols.length)
    (h : oldColsR lr H tags Gf aRoot hRoot point pos cols = some gens) : gens.map Prod.fst = pos := by
  unfold oldColsR at h
  have h1 := SBFv.mapM_fstK _ (fun x y hy => by
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hy
    obtain ⟨_, -, _, -, _, -, _, -, rfl⟩ := hy
    rfl) _ gens h
  rw [h1, List.map_fst_zip (Nat.le_of_eq hl)]

end Small

/-! ## 2. The block first-rung values -/

section Gen

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]
variable {μ ν Qc M₁ M₂ SxF Q : Type} [Fintype μ] [Fintype Qc]

/-- **THE BLOCK FIRST-RUNG VALUES** (module header): an accepting `firstBlockReplayR lr` gives a `LaterFirstVals`
record at every reader `J` with the first geometry's fold count, check count and domain, every claim-terms reader
`tsOf` and statement `xθ` at which the reader returns the run's claim terms (`hR`), and any three read messages. -/
theorem lfv_fbR (J : JFirst K μ ν Qc M₁ M₂ SxF Q) (Gf : FirstGeo) (hkr : J.kr = Gf.k) (ht : J.t = Gf.a.checks)
    (hh : 2 ^ J.h = Gf.a.domain) (hm : Gf.a.width + Gf.a.pads + (1 + 2 * Gf.k) ≤ Gf.w2.rows * Gf.w2.width)
    {L : ℕ} (G : QB L → Dig) (lr : LeafRule) (tags : Role → MTag) (kOpen : Dig) (nttLog : ℕ) (allowZero : Bool)
    (src : BlockSrc) (parent : Dig) (ws : List Fp2) (aRoot hRoot : Dig) (p : FirstRungP) (b2 : Batch)
    (h : firstBlockReplayR lr (liftH G) tags Gf kOpen nttLog allowZero src parent ws aRoot hRoot p = some b2)
    (tsOf : SxF × (Qc → K) → List WTerm) (xθ : SxF × (Qc → K))
    (hR : ∀ tgt ts, claimBatch Gf.k Gf.a.width allowZero [(0, src.a), (Gf.a.rows, src.h)] ws = some (tgt, ts)
      → tsOf xθ = ts)
    (m0 w2 mb : List UInt8) :
    ∃ (tgt : Fp2) (fv : LaterFirstVals J nttLog Gf.a Gf.uWords tsOf Gf.w2 L b2 G),
      claimBatch Gf.k Gf.a.width allowZero [(0, src.a), (Gf.a.rows, src.h)] ws = some (tgt, fv.ts)
      ∧ fv.T = firstStartT (liftH G) Gf (firstT0 (liftH G) kOpen Gf parent) aRoot hRoot tgt p.fold.maskSum
      ∧ fv.rounds = p.fold.rounds
      ∧ fv.x0 = p.fold.maskSum.add (fv.eps.mul tgt)
      ∧ fv.tw = fv.t2.absorb (liftH G) (ascii "b6b-bind-w2-before-old-positions") p.w2Root.toList
      ∧ fv.pos.length = p.cols.length
      ∧ oldColsR lr (liftH G) tags Gf aRoot hRoot fv.point fv.pos p.cols = some fv.gens
      ∧ fv.t5 = blockT3 (liftH G) fv.t3 fv.ptarget fv.gens
      ∧ fv.label = ascii "b6b-w2-bat-weights"
      ∧ fv.z = allowZero
      ∧ fv.xθ = xθ
      ∧ fv.m0 = m0
      ∧ fv.w2 = w2
      ∧ fv.mb = mb := by
  obtain ⟨-, tgt, ts, hcb, hrd, -, -, eps, t1, hdf, -, point, ptarget, t2, c', hfl, pos, t3', hch, hpl, gens, hoc,
    hbat⟩ := (JRunSoundClosure.BatRA.firstBlockReplayR_eq_some_iff lr (liftH G) tags Gf kOpen nttLog allowZero src
      parent ws aRoot hRoot p b2).mp h
  have hpos : ((t2.absorb (liftH G) (ascii "b6b-bind-w2-before-old-positions") p.w2Root.toList).challengeIndices
      (liftH G) J.t (2 ^ J.h)) = some (pos, t3') := by
    rw [ht, hh]
    exact hch
  have hgf : gens.map Prod.fst = pos := oldColsR_fstB (liftH G) lr tags Gf aRoot hRoot point pos p.cols gens hpl hoc
  have hm' : Gf.a.width + Gf.a.pads + (1 + 2 * point.length) ≤ Gf.w2.rows * Gf.w2.width := by
    have hl := SBFv.foldRounds_pt_len (liftH G) p.fold.rounds [] _ t1 [] (point, ptarget, t2, c') hfl
    simp only [List.length_nil, Nat.zero_add] at hl
    rw [hl, hrd]
    exact hm
  obtain ⟨fv, e1, e2, e3, -, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20⟩ :=
    SBFv.lfv_of_bat J nttLog Gf.a Gf.uWords tsOf Gf.w2 b2 G _ p.fold.rounds (hrd.trans hkr.symm) eps t1 hdf _ point
      ptarget t2 c' hfl _ pos t3' hpos _ (ascii "b6b-w2-bat-weights") gens hgf allowZero ts hbat hm' xθ
      (hR tgt ts hcb) m0 w2 mb
  refine ⟨tgt, fv, by rw [e16]; exact hcb, e1, e2, by rw [e5, e3], by rw [e9, e8], by rw [e10]; exact hpl,
    by rw [e6, e10, e14]; exact hoc, by rw [e12, e11, e7, e14], e13, e15, e17, e18, e19, e20⟩

end Gen

/-! ## 3. The W2 hand-off's replay -/

section Hand

/-- **THE W2 HAND-OFF'S BATCH IS ITS FIRST RUNG'S REPLAY** at the bind's parent and draws, on the tower the hand-off
decodes (module header). -/
theorem w2HandOf_rep {SrcC FP : Type} (H : HIn → Dig) (J : JParams SrcC FP) (aRoot hRoot : Dig)
    (ac hc : List Block.ZClaim) (bytes : List UInt8) (t : Tr) (b2 : Batch) (w2Root : Dig) (tail : LaterTail)
    (h : w2HandOf H J aRoot hRoot ac hc bytes t = some (b2, w2Root, tail)) :
    ∃ sc fp tb parent ws, decodeTower J.cfg.later ((J.first sc).decode aRoot hRoot) bytes = some (fp, tail)
      ∧ bindBlock H J.cfg.kOpen t aRoot hRoot (ac.map Block.ZClaim.value)
          ((splitLast hc).elim [] (fun x => x.1.map Block.ZClaim.value) ++ [Fp2.zero]) J.cfg.allowZero
        = some (tb, parent, ws)
      ∧ (J.first sc).replay (context H J.cfg.kOpen J.cfg.later parent) ws aRoot hRoot fp = some b2
      ∧ w2Root = (J.first sc).w2Root fp := by
  unfold w2HandOf at h
  obtain ⟨⟨hs, bal⟩, hsl, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨sc, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨fp, tl⟩, hd, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨tb, parent, ws⟩, hbd, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨b2', hrp, h⟩ := Option.bind_eq_some_iff.mp h
  have h' : some (b2', (J.first sc).w2Root fp, tl) = some (b2, w2Root, tail) := h
  simp only [Option.some.injEq, Prod.mk.injEq] at h'
  obtain ⟨hb, hw, ht⟩ := h'
  refine ⟨sc, fp, tb, parent, ws, ?_, ?_, ?_, hw.symm⟩
  · rw [hd, ht]
  · rw [hsl]
    exact hbd
  · rw [hrp, hb]

end Hand

/-! ## Non-vacuity -/

/-- The component's non-vacuity: `SBFv`'s. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := SBFv.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := SBFv.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.SBFvB
