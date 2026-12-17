/-
J-level wiring of a block's slot loop (item 3 of the J8 lane record, session 16): at the sampler's sample
`ShieldSample.fromAdmissible`, block `k`'s installed parameters, reader and guard ARE the legacy instance's at the
witness's layer and public data, so `BlkHostJ.blk_loopMaskArith` gives the block's `LoopArithmetic` and `mTrue`
conjuncts of `hBlkDet`, with the IO slots' edges (`21`, `22`) the one open input.

* **`blkP_eq`**: block `k`'s installed parameters are `jNoLeg (shdU1_blkParams ..)` at `shdU1_layer k` and
  `shdU1_blkPub` (`shdU1_Pk0_eq_blkParams`).
* **`blkAlphaBad_false`**: the block `α` guard (`α ∉ blkAlphaBadJ`, the set `BlkAlphaSiteJ` counts at `≤ 2^17`) gives
  `blkU1AlphaBad = false` at canonical `α`.
* `blk_selected_none`: the block schedule selects only slots `21`, `22`.
* **`blk_loopMaskArith_J`**, **`blk_cursor_arith_J`**: the block's `LoopMaskArith`, and its `LoopArithmetic` and
  `mTrue` conjuncts, on J's reader at the sample.

Non-vacuity: slot `0` is unselected and slot `21` is selected at block `0`; failure control: slot `21` is not
unselected.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.BlkHostJ
import ZK60Formal.Lib.SegmentRun.JHonest.BlkAlphaSiteJ
import ZK60Formal.Lib.SegmentRun.JHonest.MaskTrueStagesJ
import ZK60Formal.Lib.SegmentRun.JHonest.LoopArithJ
import ZK60Formal.Lib.SegmentRun.JHonest.ShieldSample

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JHonest.BlkWireJ

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.Circuit ZK60.Sound ZK60.J ZK60.J.Run
open ZK60.HonestClassify ZK60.HonestOpen ZK60.HonestShield ZK60.ProtocolClassify
open ZK60.RunShape ZK60.RunShape.Shield ZK60.RunShape.ShieldU1
open ZK60.HonestShieldU1 (blkU1AlphaBad blkU1AlphaBad_eq_true_imp blkU1AlphaBadSet_mem_TU1 shdU1_layer shdU1_blkPub
  shdU1_layer_mem shdU1_blkWitnessAt)
open ZK60.Lib.SegmentRun
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28Base (cfgAlgs)
open ZK60.Lib.SegmentRun.JHonest.MaskTrueJ
open ZK60.Lib.SegmentRun.JHonest.OwnedSchedule
open ZK60.Lib.SegmentRun.JHonest.LoopArithJ (loopArith_of_mask)
open ZK60.Lib.SegmentRun.JHonest.MaskTrueStagesJ (jBlkAssign blockSlot_eq_loopD blk_mTrue)
open ZK60.Lib.SegmentRun.JHonest.BlkAlphaSiteJ (blkAlphaBadJ)

/-! ## 1. Parameters, guard, schedule -/

/-- **Block `k`'s installed parameters** are the legacy block parameters at the layer and public data of block `k`. -/
theorem blkP_eq (P : NativeWiring.ShieldInstance) (hR : ShieldU1Run P.statement) (k : Fin blocks) :
    ((cfgAlgs P).middle k).P = jNoLeg (shdU1_blkParams P.stageTag P.ioIn P.ioOut P.checkOpening
      (shdU1_layer k.val k.isLt) (shdU1_blkPub P.statement hR k.val k.isLt)) := by
  show jPk P.stageTag P.ioIn P.ioOut P.checkOpening P.statement k.val = _
  unfold jPk
  rw [shdU1_Pk0_eq_blkParams P.stageTag P.ioIn P.ioOut P.checkOpening P.statement hR k.val k.isLt]
  rfl

/-- **The block `α` guard gives the legacy guard** at canonical `α`. -/
theorem blkAlphaBad_false (P : NativeWiring.ShieldInstance) (hR : ShieldU1Run P.statement) (k : Fin blocks)
    (b g a : Fp2) (ha : a.Canon) (hgood : a.toK shdP_U ∉ blkAlphaBadJ P k b g) :
    blkU1AlphaBad (shdU1_layer k.val k.isLt) (shdU1_blkPub P.statement hR k.val k.isLt) (b, g, a) = false := by
  cases h : blkU1AlphaBad (shdU1_layer k.val k.isLt) (shdU1_blkPub P.statement hR k.val k.isLt) (b, g, a) with
  | false => rfl
  | true =>
    exfalso
    have hnG := (shieldExportU1_uniform _ (shdU1_layer_mem k.val k.isLt)).2.2.2.2.2.2.2
    obtain ⟨j, -, hj⟩ := blkU1AlphaBad_eq_true_imp _ _ hnG (b, g, a) ha h
    apply hgood
    unfold blkAlphaBadJ
    split
    · rw [show a.toK shdP_U = _ from hj]
      exact blkU1AlphaBadSet_mem_TU1 _ _ [b, g] j
    · exact absurd hR ‹_›

/-- The block schedule selects no slot but `21`, `22`. -/
theorem blk_selected_none (k : ℕ) (s : ℕ) (h21 : s ≠ 21) (h22 : s ≠ 22) : Blk.selected k s = none := by
  simp [Blk.selected, Blk.scIoIn, Blk.scIoOut, h21, h22]

/-! ## 2. The block loop at the sample -/

section J

variable (P : NativeWiring.ShieldInstance) (hR : ShieldU1Run P.statement)
  (hWeights : ∀ b ∈ P.statement.blks, b.pub.Valid) (hIn : P.statement.inp.Valid) (hOut : P.statement.out.Valid)
  (tok : shieldS0.Tok → ℕ) (hv : classifySpecP P.statement tok = some P.verdict) (d : ShieldSample.Draws)
  (k : Fin blocks)

/-- The sampler's sample. -/
noncomputable abbrev smpA : NativeWiring.NativeSample := ShieldSample.fromAdmissible P hR hWeights hIn hOut tok hv d

/-- The edges of block `k`'s IO slots at the sample (the open input). -/
def IoEdges (bga : Fp2 × Fp2 × Fp2) : Prop :=
  ∀ s, (s = 21 ∨ s = 22) → ∀ cur : SlotCursor, cur.pairs.agrees (smpA P hR hWeights hIn hOut tok hv d).prepared →
    EdgeMaskArith P.H ((cfgAlgs P).middle k).P (fun _ => ((cfgAlgs P).middle k).P.endpointLogN) (Blk.selected k.val)
      (jBlkAssign (smpA P hR hWeights hIn hOut tok hv d) k) (smpA P hR hWeights hIn hOut tok hv d).prepared
      (.block k.val) bga.1 bga.2.1 bga.2.2 23 (d.block k).mA (d.block k).mBRe (d.block k).mBIm (d.block k).mURe
      (d.block k).mUIm (d.block k).mSalts s cur

/-- **Block `k`'s `LoopMaskArith` on J's reader at the sample**, under the block `α` guard, from the IO slots' edges. -/
theorem blk_loopMaskArith_J (bga : Fp2 × Fp2 × Fp2) (hβ : bga.1.Canon) (hα : bga.2.2.Canon)
    (hgood : bga.2.2.toK shdP_U ∉ blkAlphaBadJ P k bga.1 bga.2.1)
    (hio : IoEdges P hR hWeights hIn hOut tok hv d k bga)
    (cur0 : SlotCursor) (hp : cur0.pairs.agrees (smpA P hR hWeights hIn hOut tok hv d).prepared)
    (hc : cur0.pairs.next = cur0.census.length) (hrecs : cur0.recs = []) (hacc : cur0.acc = {}) :
    LoopMaskArith P.H ((cfgAlgs P).middle k).P (fun _ => ((cfgAlgs P).middle k).P.endpointLogN) (Blk.selected k.val)
      (jBlkAssign (smpA P hR hWeights hIn hOut tok hv d) k) (smpA P hR hWeights hIn hOut tok hv d).prepared
      (.block k.val) bga.1 bga.2.1 bga.2.2 23 (d.block k).mA (d.block k).mBRe (d.block k).mBIm (d.block k).mURe
      (d.block k).mUIm (d.block k).mSalts 23 0 cur0 := by
  have hx : (classifyModelP P.statement).admissible tok := ⟨P.verdict, hv⟩
  unfold IoEdges at hio
  rw [blkP_eq P hR k] at hio ⊢
  exact BlkHostJ.blk_loopMaskArith P.stageTag P.ioIn P.ioOut P.checkOpening
    (shdU1_blkWitnessAt P.statement hR hWeights hIn (fun b hb => (hWeights b hb).act0) tok hx k.val k.isLt)
    (d.block k) (d.compact k) (d.block k).mA (d.block k).mBRe (d.block k).mBIm (d.block k).mURe (d.block k).mUIm
    (d.block k).mSalts P.H (Blk.selected k.val) (smpA P hR hWeights hIn hOut tok hv d).prepared (.block k.val) bga hβ hα
    (blkAlphaBad_false P hR k bga.1 bga.2.1 bga.2.2 hα hgood) (blk_selected_none k.val) hio cur0 hp hc hrecs hacc

/-- **Block `k`'s `LoopArithmetic` and `mTrue` conjuncts of `hBlkDet`** at the sample, under the block `α` guard,
from the IO slots' edges. -/
theorem blk_cursor_arith_J (bga : Fp2 × Fp2 × Fp2) (hβ : bga.1.Canon) (hα : bga.2.2.Canon)
    (hgood : bga.2.2.toK shdP_U ∉ blkAlphaBadJ P k bga.1 bga.2.1)
    (hio : IoEdges P hR hWeights hIn hOut tok hv d k bga)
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
            (mA shdP_U ((smpA P hR hWeights hIn hOut tok hv d).middle k).mask 23) j) := by
  have hm : ((smpA P hR hWeights hIn hOut tok hv d).middle k).mask = mkMTable 23 (d.block k).mA (d.block k).mBRe
      (d.block k).mBIm (d.block k).mURe (d.block k).mUIm (d.block k).mSalts :=
    (MaskTrueStagesJ.fromAdmissible_masks P hR hWeights hIn hOut tok hv d).2.2 k
  have hL := blk_loopMaskArith_J P hR hWeights hIn hOut tok hv d k bga hβ hα hgood hio cur0 hp hc hrecs hacc
  refine ⟨?_, fun slots cur1 h => blk_mTrue P (smpA P hR hWeights hIn hOut tok hv d) k _ _ _ _ _ _ hm cur0 _ _ _ hp hc
    hacc hL slots cur1 h⟩
  rw [blockSlot_eq_loopD P (smpA P hR hWeights hIn hOut tok hv d) k _ _ _ _ _ _ hm]
  exact loopArith_of_mask P.H _ _ (Blk.selected k.val) (jBlkAssign (smpA P hR hWeights hIn hOut tok hv d) k)
    (smpA P hR hWeights hIn hOut tok hv d).prepared (.block k.val) _ _ _ 23 _ _ _ _ _ _ 23 0 _ hL

end J

/-! ## Non-vacuity -/

/-- Witness: at block `0` slot `0` is unselected and slot `21` selects the input lane; failure control: slot `21` is
not unselected. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := ℕ
  premises s := s = 0
  honestAccepts s := Blk.selected 0 s = none ∧ Blk.selected 0 21 = some .input ∧ Blk.selected 0 21 ≠ none

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  refine ⟨(0 : ℕ), rfl, ?_⟩
  show Blk.selected 0 0 = none ∧ Blk.selected 0 21 = some .input ∧ Blk.selected 0 21 ≠ none
  decide

end ZK60.Lib.SegmentRun.JHonest.BlkWireJ
