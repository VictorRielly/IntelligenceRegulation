/-
Block `k`'s IO-slot edges at the sampler's sample (items 2-3 of the J8 lane record, session 16): the open input
`BlkWireJ.IoEdges` of `BlkWireJ.blk_cursor_arith_J`, discharged from `BlkIoJ.io21_maskArith` / `io22_maskArith`. Block
`k` reads plane `k` (site `2k + 1`) and writes plane `k + 1` (site `2(k + 1)`), which `ShieldSample.prepare` fills with
the trajectory states the block witness runs between.

* `blk_plane_prepare`, `blk_planeIsOut_prepare`: the prepared IO planes of block `k`.
* **`blk_ioEdges`**: `IoEdges` at the sample, from the sampled pair limbs' canonicity.
* **`blk_cursor_arith_fromAdmissible`**: block `k`'s `LoopArithmetic` and `mTrue` conjuncts of `hBlkDet` at the
  sample; premises: the sampled pair limbs below the modulus, `β`, `α` canonical, the block `α` guard.

Non-vacuity: block `0` reads site `1` and writes site `2`; failure control: site `1` is not site `2`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.BlkWireJ
import ZK60Formal.Lib.SegmentRun.JHonest.BlkIoJ
import ZK60Formal.Lib.SegmentRun.JHonest.StageSampleJ

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JHonest.BlkIoWireJ

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.Circuit ZK60.Sound ZK60.J ZK60.J.Run
open ZK60.HonestClassify ZK60.HonestOpen ZK60.HonestShield ZK60.ProtocolClassify
open ZK60.RunShape ZK60.RunShape.Shield ZK60.RunShape.ShieldU1
open ZK60.HonestShieldU1 (shdU1_layer shdU1_blkPub shdU1_blkWitnessAt shdU1_blkState shdU1_blkState_i16
  shdU1_blk_slot_bounds)
open ZK60.Lib.SegmentRun
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28Base (cfgAlgs)
open ZK60.Lib.SegmentRun.JHonest.MaskTrueJ
open ZK60.Lib.SegmentRun.JHonest.OwnedSchedule
open ZK60.Lib.SegmentRun.JHonest.SlotArithJ (five_lt_gP)
open ZK60.Lib.SegmentRun.JHonest.OutcSlot0J (PlaneIsOut take_drop_flatten)
open ZK60.Lib.SegmentRun.JHonest.IncSelJ (PairsCanon take_pair_canon)
open ZK60.Lib.SegmentRun.JHonest.BlkAlphaSiteJ (blkAlphaBadJ)
open ZK60.Lib.SegmentRun.JHonest.BlkWireJ (smpA IoEdges blkP_eq blk_cursor_arith_J)
open ZK60.Lib.SegmentRun.JHonest.BlkIoJ (io21_maskArith io22_maskArith)

/-! ## 1. The prepared IO planes -/

/-- The plane a site reads at a prepared source is the trajectory state of its row. -/
theorem site_plane_prepare (traj : Fin planes → shieldS0.Pos → ℤ) (pr : Fin sites → Fp2) (site : ℕ)
    (hr : siteRow site < planes) :
    OwnedSlot.sourcePlane (ShieldSample.prepare traj pr) site =
      List.ofFn (ShieldSample.planeWord (traj ⟨siteRow site, hr⟩)) := by
  have hmsg : (ShieldSample.prepare traj pr).message =
      (List.ofFn fun k : Fin planes => List.ofFn (ShieldSample.planeWord (traj k))).flatten := by
    simp only [ShieldSample.prepare]
  unfold OwnedSlot.sourcePlane
  rw [hmsg, take_drop_flatten width _ (siteRow site) (fun l hl => by
      obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hl
      exact List.length_ofFn) (by rw [List.length_ofFn]; exact hr)]
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp only [hr, dite_true, Option.getD_some]

/-- **`PlaneIsOut` at a site whose row holds `y`.** -/
theorem planeIsOut_site (y : shieldS0.Pos → ℤ) (traj : Fin planes → shieldS0.Pos → ℤ) (pr : Fin sites → Fp2)
    (site : ℕ) (hr : siteRow site < planes) (hy : ∀ p, traj ⟨siteRow site, hr⟩ p = y p) :
    PlaneIsOut y (OwnedSlot.sourcePlane (ShieldSample.prepare traj pr) site) ∧
      2 ^ 19 ≤ (OwnedSlot.sourcePlane (ShieldSample.prepare traj pr) site).length := by
  rw [site_plane_prepare traj pr site hr]
  refine ⟨fun i hi => ?_, by rw [List.length_ofFn]; exact le_rfl⟩
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  have hiw : i < width := hi
  simp only [hiw, dite_true, Option.getD_some]
  unfold ShieldSample.planeWord
  dsimp only
  split_ifs with hc
  · rw [hy]
  · rfl

theorem blk_site_in (k : Fin blocks) : (Stage.block k.val).site .input = some (2 * k.val + 1) := by
  simp [Stage.site, k.isLt]

theorem blk_site_out (k : Fin blocks) : (Stage.block k.val).site .output = some (2 * (k.val + 1)) := by
  simp [Stage.site, k.isLt]

theorem blk_sel21 (k : Fin blocks) : Blk.selected k.val 21 = some .input := by
  simp [Blk.selected, Blk.scIoIn, Stage.site, k.isLt]

theorem blk_sel22 (k : Fin blocks) : Blk.selected k.val 22 = some .output := by
  simp [Blk.selected, Blk.scIoIn, Blk.scIoOut, Stage.site, k.isLt]

/-! ## 2. The IO edges at the sample -/

section J

variable (P : NativeWiring.ShieldInstance) (hR : ShieldU1Run P.statement)
  (hWeights : ∀ b ∈ P.statement.blks, b.pub.Valid) (hIn : P.statement.inp.Valid) (hOut : P.statement.out.Valid)
  (tok : shieldS0.Tok → ℕ) (hv : classifySpecP P.statement tok = some P.verdict) (d : ShieldSample.Draws)
  (k : Fin blocks)

/-- **Block `k`'s IO edges at the sample**, from the sampled pair limbs' canonicity. -/
theorem blk_ioEdges (hPair : ∀ i : Fin sites, (d.pairs i).c0.v < P64 ∧ (d.pairs i).c1.v < P64)
    (bga : Fp2 × Fp2 × Fp2) : IoEdges P hR hWeights hIn hOut tok hv d k bga := by
  have hx : (classifyModelP P.statement).admissible tok := ⟨P.verdict, hv⟩
  have hPC := StageSampleJ.fromAdmissible_pairsCanon P hR hWeights hIn hOut tok hv d hPair
  have hi16 := shdU1_blkState_i16 P.statement hR hWeights hIn tok hx
  unfold IoEdges
  intro s hs cur hag
  rw [blkP_eq P hR k]
  obtain ⟨hN0, hN64, hd1, hd5, hW⟩ := shdU1_blk_slot_bounds P.stageTag P.ioIn P.ioOut P.checkOpening
    (shdU1_layer k.val k.isLt) (shdU1_blkPub P.statement hR k.val k.isLt) s (by omega)
  refine ⟨⟨by omega, hN0, hN64, hW, hd1, lt_of_le_of_lt hd5 five_lt_gP⟩, ?_⟩
  rcases hs with rfl | rfl
  · show match Blk.selected k.val 21 with
      | none => _
      | some lane => _
    rw [blk_sel21 k]
    intro pair next ht df hdf
    have hpl := planeIsOut_site (shdU1_blkState P.statement hR hWeights hIn tok hx ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩)
      (shdU1_blkState P.statement hR hWeights hIn tok hx) d.pairs (2 * k.val + 1) (by
        show (2 * k.val + 1) / 2 < planes; have := k.isLt; unfold planes; omega)
      (fun p => congrArg (fun i => shdU1_blkState P.statement hR hWeights hIn tok hx i p)
        (Fin.ext (by show (2 * k.val + 1) / 2 = k.val; omega)))
    have hplane : ConcreteSlots.scheduledPlane (smpA P hR hWeights hIn hOut tok hv d).prepared (.block k.val) .input =
        OwnedSlot.sourcePlane (smpA P hR hWeights hIn hOut tok hv d).prepared (2 * k.val + 1) := by
      unfold ConcreteSlots.scheduledPlane
      rw [blk_site_in k]
    exact io21_maskArith P.stageTag P.ioIn P.ioOut P.checkOpening
      (shdU1_blkWitnessAt P.statement hR hWeights hIn (fun b hb => (hWeights b hb).act0) tok hx k.val k.isLt)
      (d.block k) (d.compact k) (Blk.selected k.val) _ _ _ _ _ _ (hi16 _) (blk_sel21 k) _
      (by rw [hplane]; exact hpl.2) (by rw [hplane]; exact hpl.1) pair
      (take_pair_canon _ hPC cur.pairs next _ _ pair hag ht) _ _ _ df hdf _
  · show match Blk.selected k.val 22 with
      | none => _
      | some lane => _
    rw [blk_sel22 k]
    intro pair next ht df hdf
    have hpl := planeIsOut_site (shdU1_blkState P.statement hR hWeights hIn tok hx ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩)
      (shdU1_blkState P.statement hR hWeights hIn tok hx) d.pairs (2 * (k.val + 1)) (by
        show (2 * (k.val + 1)) / 2 < planes; have := k.isLt; unfold planes; omega)
      (fun p => congrArg (fun i => shdU1_blkState P.statement hR hWeights hIn tok hx i p)
        (Fin.ext (by show (2 * (k.val + 1)) / 2 = k.val + 1; omega)))
    have hplane : ConcreteSlots.scheduledPlane (smpA P hR hWeights hIn hOut tok hv d).prepared (.block k.val) .output =
        OwnedSlot.sourcePlane (smpA P hR hWeights hIn hOut tok hv d).prepared (2 * (k.val + 1)) := by
      unfold ConcreteSlots.scheduledPlane
      rw [blk_site_out k]
    exact io22_maskArith P.stageTag P.ioIn P.ioOut P.checkOpening
      (shdU1_blkWitnessAt P.statement hR hWeights hIn (fun b hb => (hWeights b hb).act0) tok hx k.val k.isLt)
      (d.block k) (d.compact k) (Blk.selected k.val) _ _ _ _ _ _ (hi16 _) (blk_sel22 k) _
      (by rw [hplane]; exact hpl.2) (by rw [hplane]; exact hpl.1) pair
      (take_pair_canon _ hPC cur.pairs next _ _ pair hag ht) _ _ _ df hdf _

/-- **Block `k`'s `LoopArithmetic` and `mTrue` conjuncts of `hBlkDet` at the sampler's sample**, under the block `α`
guard, with no open input beyond the sampled pair limbs' canonicity and canonical `β`, `α`. -/
theorem blk_cursor_arith_fromAdmissible (hPair : ∀ i : Fin sites, (d.pairs i).c0.v < P64 ∧ (d.pairs i).c1.v < P64)
    (bga : Fp2 × Fp2 × Fp2) (hβ : bga.1.Canon) (hα : bga.2.2.Canon)
    (hgood : bga.2.2.toK shdP_U ∉ blkAlphaBadJ P k bga.1 bga.2.1)
    (cur0 : SlotCursor) (hp : cur0.pairs.agrees (smpA P hR hWeights hIn hOut tok hv d).prepared)
    (hc : cur0.pairs.next = cur0.census.length) (hrecs : cur0.recs = []) (hacc : cur0.acc = {}) :
    LoopArithmetic P.H ((cfgAlgs P).middle k).P (fun _ => ((cfgAlgs P).middle k).P.endpointLogN) (Blk.selected k.val)
      ((cfgAlgs P).blockSlot (smpA P hR hWeights hIn hOut tok hv d) k) (smpA P hR hWeights hIn hOut tok hv d).prepared
      (.block k.val) bga.1 bga.2.1 bga.2.2 shdP_U 23 0 cur0 ∧
    (∀ slots cur1, proveLoop P.H ((cfgAlgs P).middle k).P (fun _ => ((cfgAlgs P).middle k).P.endpointLogN)
        (Blk.selected k.val) ((cfgAlgs P).blockSlot (smpA P hR hWeights hIn hOut tok hv d) k)
        (smpA P hR hWeights hIn hOut tok hv d).prepared (.block k.val) bga.1 bga.2.1 bga.2.2 23 0 cur0 =
          .ok (slots, cur1) →
      ∀ j : Fin ((cur1.acc.fs ++ cur1.acc.hostFs).map toMF).length,
        (((cur1.acc.fs ++ cur1.acc.hostFs).map toMF).get j).value.toK shdP_U =
          mTrue (algebraMap GF shdP_K (rootFp 9).toGF) (wtOf shdP_U ((cur1.acc.fs ++ cur1.acc.hostFs).map toMF) 23)
            (mA shdP_U ((smpA P hR hWeights hIn hOut tok hv d).middle k).mask 23) j) :=
  blk_cursor_arith_J P hR hWeights hIn hOut tok hv d k bga hβ hα hgood
    (blk_ioEdges P hR hWeights hIn hOut tok hv d k hPair bga) cur0 hp hc hrecs hacc

end J

/-! ## Non-vacuity -/

/-- Witness: block `0` reads site `1` and writes site `2`; failure control: those sites differ. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := ℕ
  premises k := k = 0
  honestAccepts k := (Stage.block k).site .input = some 1 ∧ (Stage.block k).site .output = some 2 ∧ (1 : ℕ) ≠ 2

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  refine ⟨(0 : ℕ), rfl, ?_⟩
  show (Stage.block 0).site .input = some 1 ∧ (Stage.block 0).site .output = some 2 ∧ (1 : ℕ) ≠ 2
  decide

end ZK60.Lib.SegmentRun.JHonest.BlkIoWireJ
