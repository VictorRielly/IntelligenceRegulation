/-
Route (b1), D110, piece [D], `D2`: the block segments' (`1`-`26`) unselected slot facts at J's OWN block parameters
(rule `lrV2`), for the block input halves.

J's block `k` slot parameters are `(shieldConfigR lrV2 P).middle k = jPkR lrV2 .. k` (one-sided `rfl`), which
`ZkSD2BlkV.jPkR_withV` and `shdU1_Pk0_eq_blkParams` put in the normal form
`withV (jNoLeg (shdU1_blkParams .. (shdU1_layer k) (shdU1_blkPub R hR k))) (maskFieldR ..) (pcsFieldR ..)` (no
definitional check across a legacy and a rule-`lr` record). Its endpoint log is `14`, the log at which the legacy
block lemmas (`BlkSlotsJ.pJ`) are stated.

* `pJV`, `define_pJV`, `slotD_pJV`, `slotN_pJV`: the normal form and its slot data (`rfl`);
* **`blk_unsel_facts`** (generic over the layer, public data, witness, randomness and compact coins): at every
  unselected slot `s < 23`, J's installed slot polynomial on J's block reader has the slot's individual degree, and at
  the standalone slots `3`, `19`, `20` a vanishing cube sum under the block `α` guard;
* `jMid_eq`, **`jMid_withV`**, **`jMid_endpointLogN`** (the plan's check: J's block loop log is `14`);
* **`jBlk_unsel_facts`**: the same facts at J's own block parameters and log, under the code's block guard
  `jBlkTabBad = false` (through `BlkTabBridgeJ.blkU1AlphaBad_false_of_tab`).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): slot `3` is unselected and standalone in every block; failure control
(`nonVacuity_discriminates`): slot `2` is not standalone.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.ZkSD2IncF
import ZK60Formal.Lib.SegmentRun.JPrivacy.ZkSD2BlkV
import ZK60Formal.Lib.SegmentRun.JHonest.BlkSlotsJ
import ZK60Formal.Lib.SegmentRun.JHonest.BlkTabBridgeJ

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

namespace ZK60.Lib.SegmentRun.JPrivacy.ZkSD2BlkF

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.Circuit ZK60.Sound ZK60.J ZK60.J.Run
open ZK60.HonestClassify ZK60.HonestOpen ZK60.HonestShield ZK60.ProtocolClassify
open ZK60.HonestShieldU1 (BlkU1Witness BlkU1Rand blkU1AlphaBad blkU1_slot_indDeg blkU1_slot3_cubeSum
  blkU1_slot19_cubeSum blkU1_slot20_cubeSum shdU1_layer shdU1_blkPub)
open ZK60.RunShape ZK60.RunShape.Shield ZK60.RunShape.ShieldU1
open ZK60.Block (BlockPublic)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.NativeWiring (ShieldInstance CompactBlockCoins)
open ZK60.Lib.SegmentRun.JHonest.BlkSlotsJ (blkRdJ blk_poly_eq)
open ZK60.Lib.SegmentRun.JHonest.BlkGhostJ (ghostBlkRnd tbE)
open ZK60.Lib.SegmentRun.JHonest.BlkTabBridgeJ (blkU1AlphaBad_false_of_tab)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2 jPkR maskFieldR pcsFieldR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRun (shieldConfigR)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2InC (withV slotPolynomial_withV)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2BlkV (jPkR_withV)

/-! ## 1. The normal form and its unselected slot facts (generic) -/

section Generic

variable (tag : MTag) (ioIn ioOut : ℕ)
  (co : (HIn → Dig) → Cm → List Block.ZClaim → Tr → Except String Unit)
  {Ly : ShieldLayer} {Pb : BlockPublic (shieldShape Ly)} {xIn xOut : shieldS0.Pos → ℤ}
  (w : BlkU1Witness Ly Pb xIn xOut) (rnd : BlkU1Rand) (c : CompactBlockCoins)
  (mv : (HIn → Dig) → Dig → List Block.MaskFunctional → Block.MaskOpening → Tr → Except String Tr)
  (pv : (HIn → Dig) → Cm → Dig → List Block.ZClaim → Block.OpeningZk → Tr → Except String Tr)

/-- J's block slot parameters in normal form: the legacy block parameters, no legacy columns, the opening-check
fields replaced. -/
abbrev pJV : BlockParams := withV (jNoLeg (shdU1_blkParams tag ioIn ioOut co Ly Pb)) mv pv

theorem define_pJV (e : ℕ) :
    (atLog (pJV tag ioIn ioOut co (Ly := Ly) (Pb := Pb) mv pv) e).define =
      (shdU1_blkParams tag ioIn ioOut co Ly Pb).define := rfl

theorem slotD_pJV (s : ℕ) :
    slotD (pJV tag ioIn ioOut co (Ly := Ly) (Pb := Pb) mv pv) s = slotD (shdU1_blkParams tag ioIn ioOut co Ly Pb) s :=
  rfl

theorem slotN_pJV (s : ℕ) :
    slotN (pJV tag ioIn ioOut co (Ly := Ly) (Pb := Pb) mv pv) s = slotN (shdU1_blkParams tag ioIn ioOut co Ly Pb) s :=
  rfl

/-- **An unselected block slot's arithmetic at the normal form**: individual degree at every slot `s < 23`, and a
vanishing cube sum at the standalone slots `3`, `19`, `20` under the block `α` guard. -/
theorem blk_unsel_facts (s : ℕ) (hs : s < 23) (hist : Hist) (dr : List Fp2) (df : SlotDef)
    (hdf : (atLog (pJV tag ioIn ioOut co (Ly := Ly) (Pb := Pb) mv pv) 14).define s hist dr = .ok df)
    (plane : Lane → List Fp) (pair : Fp2) :
    IndDegLE (slotD (pJV tag ioIn ioOut co (Ly := Ly) (Pb := Pb) mv pv) s)
        (ConcreteSlots.slotPolynomial shdP_U shdP_hbij (atLog (pJV tag ioIn ioOut co (Ly := Ly) (Pb := Pb) mv pv) 14)
          (blkRdJ w rnd c hist) none plane pair s df) ∧
      ((s = 3 ∨ s = 19 ∨ s = 20) → hist.alpha.Canon →
        blkU1AlphaBad Ly Pb (hist.beta, hist.gamma, hist.alpha) = false →
        cubeSum (ConcreteSlots.slotPolynomial shdP_U shdP_hbij
          (atLog (pJV tag ioIn ioOut co (Ly := Ly) (Pb := Pb) mv pv) 14) (blkRdJ w rnd c hist) none plane pair s df) =
          0) := by
  have hdf' : (shdU1_blkParams tag ioIn ioOut co Ly Pb).define s hist dr = .ok df := hdf
  rw [slotPolynomial_withV, blk_poly_eq tag ioIn ioOut co w rnd c plane pair s hist dr df hdf', slotD_pJV]
  refine ⟨blkU1_slot_indDeg tag ioIn ioOut co w tbE tbE (ghostBlkRnd rnd c) (hist.beta, hist.gamma, hist.alpha) s hs
    hist dr df hdf', fun hs3 hα hbad => ?_⟩
  rcases hs3 with rfl | rfl | rfl
  · exact blkU1_slot3_cubeSum tag ioIn ioOut co w tbE tbE (ghostBlkRnd rnd c) _ hα hbad hist rfl dr df hdf'
  · exact blkU1_slot19_cubeSum tag ioIn ioOut co w tbE tbE (ghostBlkRnd rnd c) _ hα hbad hist rfl dr df hdf'
  · exact blkU1_slot20_cubeSum tag ioIn ioOut co w tbE tbE (ghostBlkRnd rnd c) (hist.beta, hist.gamma, hist.alpha)
      hist dr df hdf'

end Generic

/-! ## 2. J's block parameters -/

section J

theorem blk_lt (k : Fin blocks) : k.val < 26 := by
  have := k.isLt
  change k.val < 26 at this
  exact this

theorem jMid_eq (P : ShieldInstance) (k : Fin blocks) :
    (shieldConfigR lrV2 P).middle k = jPkR lrV2 P.stageTag P.ioIn P.ioOut P.checkOpening P.statement k.val := rfl

/-- **J's block `k` parameters in normal form** (one-sided: `jPkR_withV`, then the legacy `shdU1_Pk0` at the
run's statement). -/
theorem jMid_withV (P : ShieldInstance) {R : ClassifyRunPublicP shieldS0} (hS : P.statement = R)
    (hR : ShieldU1Run R) (k : Fin blocks) :
    (shieldConfigR lrV2 P).middle k =
      pJV P.stageTag P.ioIn P.ioOut P.checkOpening (Ly := shdU1_layer k.val (blk_lt k))
        (Pb := shdU1_blkPub R hR k.val (blk_lt k)) (maskFieldR lrV2 P.stageTag 23)
        (pcsFieldR lrV2 P.stageTag ZK60.Exec.Block.Join.W16U1.Cover.covRowsW16) := by
  rw [jMid_eq, jPkR_withV lrV2 P.stageTag P.ioIn P.ioOut P.checkOpening P.statement k.val, hS,
    shdU1_Pk0_eq_blkParams P.stageTag P.ioIn P.ioOut P.checkOpening R hR k.val (blk_lt k)]
  rfl

/-- **J's block loop log is `14`.** -/
theorem jMid_endpointLogN (P : ShieldInstance) (k : Fin blocks) :
    ((shieldConfigR lrV2 P).middle k).endpointLogN = 14 := by
  rw [jMid_eq, jPkR_withV lrV2 P.stageTag P.ioIn P.ioOut P.checkOpening P.statement k.val]
  exact shdU1_Pk0_endpointLogN P.stageTag P.ioIn P.ioOut P.checkOpening P.statement k.val

/-- **An unselected block slot's arithmetic at J's own block parameters and log**, under the code's block guard. -/
theorem jBlk_unsel_facts (P : ShieldInstance) {R : ClassifyRunPublicP shieldS0} (hS : P.statement = R)
    (hR : ShieldU1Run R) (k : Fin blocks) {xIn xOut : shieldS0.Pos → ℤ}
    (w : BlkU1Witness (shdU1_layer k.val (blk_lt k)) (shdU1_blkPub R hR k.val (blk_lt k)) xIn xOut)
    (rnd : BlkU1Rand) (c : CompactBlockCoins) (s : ℕ) (hs : s < 23) (hist : Hist) (dr : List Fp2) (df : SlotDef)
    (hdf : (atLog ((shieldConfigR lrV2 P).middle k) ((shieldConfigR lrV2 P).middle k).endpointLogN).define s hist dr =
      .ok df)
    (plane : Lane → List Fp) (pair : Fp2) :
    IndDegLE (slotD ((shieldConfigR lrV2 P).middle k) s)
        (ConcreteSlots.slotPolynomial shdP_U shdP_hbij
          (atLog ((shieldConfigR lrV2 P).middle k) ((shieldConfigR lrV2 P).middle k).endpointLogN)
          (blkRdJ w rnd c hist) none plane pair s df) ∧
      ((s = 3 ∨ s = 19 ∨ s = 20) → hist.alpha.Canon →
        ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRunC.jBlkTabBad R k.val (hist.beta, hist.gamma, hist.alpha) = false →
        cubeSum (ConcreteSlots.slotPolynomial shdP_U shdP_hbij
          (atLog ((shieldConfigR lrV2 P).middle k) ((shieldConfigR lrV2 P).middle k).endpointLogN)
          (blkRdJ w rnd c hist) none plane pair s df) = 0) := by
  rw [jMid_endpointLogN P k] at hdf ⊢
  rw [jMid_withV P hS hR k] at hdf ⊢
  obtain ⟨h1, h2⟩ := blk_unsel_facts _ _ _ _ w rnd c _ _ s hs hist dr df hdf plane pair
  exact ⟨h1, fun hs3 hα hbad => h2 hs3 hα (blkU1AlphaBad_false_of_tab R hR k.val (blk_lt k) _ hα hbad)⟩

end J

/-! ## 3. Non-vacuity -/

/-- Premise: the slot is `3`. Honest: it is unselected in every block and standalone. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ULift ℕ
  premises s := s.down = 3
  honestAccepts s := (∀ k, ZK60.J.Blk.selected k s.down = none) ∧ ZK60.Exec.Slot.W16R2.kindOf s.down = .standalone

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := by
  refine ⟨⟨3⟩, rfl, fun k => ?_, rfl⟩
  unfold ZK60.J.Blk.selected
  simp [ZK60.J.Blk.scIoIn, ZK60.J.Blk.scIoOut]

/-- **Failure control**: slot `2` (a host slot) is not standalone. -/
theorem nonVacuity_discriminates : ZK60.Exec.Slot.W16R2.kindOf 2 ≠ .standalone := by
  decide

end ZK60.Lib.SegmentRun.JPrivacy.ZkSD2BlkF
