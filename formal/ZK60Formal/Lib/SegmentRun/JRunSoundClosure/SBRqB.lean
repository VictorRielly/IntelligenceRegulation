/-
Profile J v2 (D109), lane J7b, the block side of the later windows at the SUV seal, item 3 (the provider `hF`), part
(a): **`LaterRootQueriesS` at a block** (twin of the census `SBRq.rootsC` at the block readers `SBVl.rWB` … `rMfB` and
the block side verifier `SBVl.VB`).

* **`decodeTower_shape`**: a tail `decodeTower` accepts has exactly `checks` columns per rung, every path at the rung's
  depth (`SBRq.rdTail_shape`; twin of `SBRq.decodeJoint_shape`);
* **`rootsB`**: at ANY block prover `Adv` whose output carries tower bytes `b` that `decodeTower Gl fdec` accepts (with
  a first decoder whose W2 root is the one `SBVl.rawFirstW2` reads, `hf`; at S `SBVl.firstDecodeR_w2`), the block
  readers return the decoded roots and every later column's salted opening queries are asked by `Adv.bind (VB ..)`
  (`SBVl.rawTower_of_decode`, `VL_q2`, `VL_q3`, `VL_qd`, `VL_qm`);
* **`w2HandOf_dec`**: a W2 hand-off the verifier computes (`JTower.w2HandOf`) decodes the tower bytes to its tail, and
  its W2 root is the first rung's root of the decoded opening;
* **`rootsP`**: so from the acceptance pin `SBLwP.PinB` (the block's later facts' input at the run's own objects) the
  roots field holds, for any block parameters whose first rungs decode as `rawFirstW2` reads (`hfirst`), report
  `FirstRungP.w2Root` (`hw2`) and whose later geometry is `Gl` (`hlat`); at S all three hold by `rfl` /
  `SBVl.firstDecodeR_w2` (`fHS` is `firstBlockR` at `firstDecodeR lrV2`, geometry `laterV2`).

Named inputs, none a conclusion: the decoded tower (a fact of the accepted run: `SBLwP.PinB`'s `w2HandOf` decodes the
block's bytes so) and `hf`. No probability bound; the constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `SBVl`'s.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBRq
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBLwP
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SBRqB

open ZK60 ZK60.Sound ZK60.Exec
open ZK60.B6b.TowerExec
open ZK60.J.Blk
open ZK60.Lib.SegmentRun.JRunSoundClosure.CenLatJSJ (LaterRootQueriesS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBRq (TailShape rdTail_shape)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBVl (VB VL_q2 VL_q3 VL_qd VL_qm rawFirstW2 rawTower_of_decode rawB tlB rWB
  r3fB rBfB rMfB)

/-! ## 1. The decoded tower's tail shape -/

/-- **A TAIL `decodeTower` ACCEPTS HAS EXACTLY `checks` COLUMNS PER RUNG, EVERY PATH AT THE RUNG'S DEPTH.** -/
theorem decodeTower_shape {FP : Type} (Gl : LaterGeo) (fdec : List UInt8 → Option FP) (b : List UInt8) (fp : FP)
    (t : LaterTail) (h : decodeTower Gl fdec b = some (fp, t)) : TailShape Gl t := by
  unfold decodeTower at h
  split at h
  · split_ifs at h with hm
    split at h
    · split at h
      · split at h
        · split at h
          · rename_i t' ht
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨-, rfl⟩ := h
            exact rdTail_shape _ _ _ _ ht
          · cases h
        · cases h
      · cases h
    · cases h
  · cases h

/-! ## 2. `LaterRootQueriesS` at a block -/

section Roots

variable {L : ℕ} (tags : Role → MTag) (h64 : 64 ≤ L)

/-- **`LaterRootQueriesS` AT A BLOCK PROVER** (module header). -/
theorem rootsB (Gl : LaterGeo) (hL2 : 32 + 8 * Gl.w2.lanes ≤ L) (hL3 : 32 + 8 * Gl.w3.lanes ≤ L)
    (hLB : 32 + 8 * Gl.w4.lanes ≤ L) (hLm : 32 + 8 * (Gl.w4.withRole .baseMask).lanes ≤ L)
    (Adv : OC (QB L) Dig JOut) (G : QB L → Dig) (b : List UInt8) (hb : (Adv.run G).1.2 = some b)
    (fdec : List UInt8 → Option FirstRungP)
    (hf : ∀ first fp, fdec first = some fp → rawFirstW2 first = some fp.w2Root)
    (fp : FirstRungP) (t : LaterTail) (h : decodeTower Gl fdec b = some (fp, t)) :
    LaterRootQueriesS Gl.w2 Gl.w3 Gl.w4 L tags h64 hL2 hL3 hLB hLm Adv
      (VB Gl tags L h64 Gl.w2 Gl.w3 Gl.w4 hL2 hL3 hLB hLm) (rWB Gl) (r3fB Gl) (rBfB Gl) (rMfB Gl) fp.w2Root t G := by
  have hr := rawTower_of_decode Gl fdec FirstRungP.w2Root hf b fp t h
  have hB : rawB Gl (Adv.run G) = some (fp.w2Root, t) := by
    unfold rawB
    rw [hb]
    exact hr
  have htl : tlB Gl (Adv.run G) = t := by
    unfold tlB
    rw [hB]
    rfl
  have hsh : TailShape Gl (tlB Gl (Adv.run G)) := by
    rw [htl]
    exact decodeTower_shape Gl fdec b fp t h
  obtain ⟨⟨hn2, hp2⟩, ⟨hn3, hp3⟩, ⟨hnB, hpB⟩⟩ := hsh
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold rWB
    rw [hB]
    rfl
  · unfold r3fB
    rw [htl]
  · unfold rBfB
    rw [htl]
  · unfold rMfB
    rw [htl]
  · rw [← htl]
    exact VL_q2 tags L h64 Gl.w2 Gl.w3 Gl.w4 hL2 hL3 hLB hLm G Adv (tlB Gl) (le_of_eq hn2) hp2
  · rw [← htl]
    exact VL_q3 tags L h64 Gl.w2 Gl.w3 Gl.w4 hL2 hL3 hLB hLm G Adv (tlB Gl) (le_of_eq hn3) hp3
  · rw [← htl]
    exact VL_qd tags L h64 Gl.w2 Gl.w3 Gl.w4 hL2 hL3 hLB hLm G Adv (tlB Gl) (le_of_eq hnB) (fun c hc => (hpB c hc).1)
  · rw [← htl]
    exact VL_qm tags L h64 Gl.w2 Gl.w3 Gl.w4 hL2 hL3 hLB hLm G Adv (tlB Gl) (le_of_eq hnB) (fun c hc => (hpB c hc).2)

/-- **The W2 hand-off decodes the tower** (module header). -/
theorem w2HandOf_dec {SrcC FP : Type} (H : HIn → Dig) (J : JParams SrcC FP) (aRoot hRoot : Dig)
    (ac hc : List Block.ZClaim) (bytes : List UInt8) (t : Tr) (b2 : Batch) (w2Root : Dig) (tail : LaterTail)
    (h : ZK60.Lib.SegmentRun.JTower.w2HandOf H J aRoot hRoot ac hc bytes t = some (b2, w2Root, tail)) :
    ∃ sc fp, decodeTower J.cfg.later ((J.first sc).decode aRoot hRoot) bytes = some (fp, tail)
      ∧ w2Root = (J.first sc).w2Root fp := by
  unfold ZK60.Lib.SegmentRun.JTower.w2HandOf at h
  obtain ⟨⟨hs, bal⟩, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨sc, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨fp, tl⟩, hd, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨_, parent, ws⟩, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨b2', -, h⟩ := Option.bind_eq_some_iff.mp h
  have h' : some (b2', (J.first sc).w2Root fp, tl) = some (b2, w2Root, tail) := h
  simp only [Option.some.injEq, Prod.mk.injEq] at h'
  obtain ⟨-, hw, ht⟩ := h'
  refine ⟨sc, fp, ?_, hw.symm⟩
  rw [hd, ht]

/-- **`LaterRootQueriesS` FROM THE ACCEPTANCE PIN** (module header). -/
theorem rootsP {SrcC : Type} (Gl : LaterGeo) (hL2 : 32 + 8 * Gl.w2.lanes ≤ L) (hL3 : 32 + 8 * Gl.w3.lanes ≤ L)
    (hLB : 32 + 8 * Gl.w4.lanes ≤ L) (hLm : 32 + 8 * (Gl.w4.withRole .baseMask).lanes ≤ L)
    (key : Option Dig) (domain : List UInt8) (J : JParams SrcC FirstRungP) (A : OC (QB L) Dig JOut)
    (G : QB L → Dig) (b2 : Batch) (w2Root : Dig) (tail : LaterTail)
    (hfirst : ∀ sc aR hR first fp, (J.first sc).decode aR hR first = some fp → rawFirstW2 first = some fp.w2Root)
    (hw2 : ∀ sc fp, (J.first sc).w2Root fp = fp.w2Root) (hlat : J.cfg.later = Gl)
    (hP : SBLwP.PinB key domain J A G b2 w2Root tail) :
    LaterRootQueriesS Gl.w2 Gl.w3 Gl.w4 L tags h64 hL2 hL3 hLB hLm A
      (VB Gl tags L h64 Gl.w2 Gl.w3 Gl.w4 hL2 hL3 hLB hLm) (rWB Gl) (r3fB Gl) (rBfB Gl) (rMfB Gl) w2Root tail G := by
  obtain ⟨_, _, _, _, bytes, -, -, hb, hw⟩ := hP
  obtain ⟨sc, fp, hd, hr⟩ := w2HandOf_dec _ _ _ _ _ _ _ _ _ _ _ hw
  rw [hlat] at hd
  rw [hr, hw2]
  exact rootsB tags h64 Gl hL2 hL3 hLB hLm A G bytes hb _ (hfirst sc _ _) fp tail hd

end Roots

/-! ## Non-vacuity -/

/-- `SBVl`'s (module header). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := SBVl.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := SBVl.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.SBRqB
