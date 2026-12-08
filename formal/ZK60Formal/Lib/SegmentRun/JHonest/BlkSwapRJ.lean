/-
Order b3 of the J8 lane record (FINDING 13 at the blocks): **the rule-`lr` block parameter record against v1's,
through single-sided normal forms and the symbolic swap of `SlotSwapRJ`.**

* `blkPR_nf`, `blkPV_nf` (single-sided): the corrected producer's and v1's block `k` parameters are `jPkR lr` /
  `jPk` at the instance's public data.
* **`jPkR_swap`** (symbolic in the tag, sizes, check and public data): `jPkR lr` is `jPk` with the three opening-check
  fields swapped (`SBPar.jPkR_cov2` at `lr` and `lrV1`, then `LeafRuleV1Eq.jPkR_eqV1`); **`blkBpR_swap`**.
* `blkSlotGen`: the block slot data family of the producer's algorithms as a function of the record;
  `blkSlotR_eq` / `blkSlotV_eq` (single-sided), `blkSlotGen_swap`.
* `BlkBodyQ`: the block clause body (the block clause of `HonestDetOkGC.HonestSampleDetOkG3` after its `let`s) at a
  record `Q`, challenges `bga` and start cursor `cur0`; **`blkBodyQ_swap`** (symbolic): it does not read the
  opening-check fields; **`blkBodyQ_R_iff`**: at the rule-`lr` record it is v1's at the same `bga` and cursor.
* Field lemmas `blkQR_define`, `blkQR_draws`, `blkQR_slotShape`, `blkQR_endpointLogN`.

No defeq check ever meets the two concrete records: each side is moved to a normal form on its own and the swap is
symbolic (in the layer and public data of the covered set).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at every rule, instance and block, the rule-`lr` block record's slot
shapes are v1's; failure control: the swap is not the identity (an accepting and a refusing mask check give records
whose `maskVerify` differ).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.InSwapRJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBPar
import ZK60Formal.Lib.SegmentRun.JPrivacy.LeafRuleV1Eq

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000

namespace ZK60.Lib.SegmentRun.JHonest.BlkSwapRJ

open scoped ENNReal BigOperators
open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.Circuit ZK60.Sound
open ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.RunShape ZK60.RunShape.Shield ZK60.RunShape.ShieldU1
open ZK60.ProtocolClassify ZK60.HonestClassify ZK60.HonestOpen
open JRunInterface
open ZK60.Lib.SegmentRun
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28Base
open ZK60.Lib.SegmentRun.JHonest.OwnedSchedule (SlotCursor LoopArithmetic proveLoop)
open ZK60.Lib.SegmentRun.JHonest.SlotSwapRJ
open ZK60.Lib.SegmentRun.JHonest.InSwapRJ (swapV_define swapV_draws jStSlotProve_own_swap jStRoute_atLog_swap
  checkSelected_atLog_swap)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule lrV1 jPkR)
open ZK60.Lib.SegmentRun.JHonest.TraceStateRJ (cfgAlgsRC)
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)
open private readBlock from ZK60Formal.Lib.SegmentRun.JHonest.NativeWiring

variable (lr : LeafRule)

/-! ## 1. The records -/

/-- **`jPkR lr` is `jPk` with the opening-check fields swapped** (symbolic in the covered set). -/
theorem jPkR_swap (tag : MTag) (ioIn ioOut : ℕ)
    (co : (HIn → Dig) → Cm → List Block.ZClaim → Tr → Except String Unit)
    (Rp : ClassifyRunPublicP shieldS0) (k : ℕ) :
    jPkR lr tag ioIn ioOut co Rp k =
      swapV (jPk tag ioIn ioOut co Rp k) (jPkR lr tag ioIn ioOut co Rp k).maskVerify
        (jPkR lr tag ioIn ioOut co Rp k).checkOpening (jPkR lr tag ioIn ioOut co Rp k).pcsVerify := by
  obtain ⟨Ly, Pb, e1, e2⟩ := ZK60.Lib.SegmentRun.JRunSoundClosure.SBPar.jPkR_cov2 lr tag ioIn ioOut co Rp lrV1 k
  rw [← ZK60.Lib.SegmentRun.JPrivacy.LeafRuleV1Eq.jPkR_eqV1, e1, e2]
  rfl

theorem blkPR_nf (P : NativeWiring.ShieldInstance) (k : Fin blocks) :
    ((cfgAlgsRC lr P).middle k).P = jPkR lr P.stageTag P.ioIn P.ioOut P.checkOpening P.statement k.val := rfl

theorem blkPV_nf (P : NativeWiring.ShieldInstance) (k : Fin blocks) :
    ((cfgAlgs P).middle k).P = jPk P.stageTag P.ioIn P.ioOut P.checkOpening P.statement k.val := rfl

/-- **The rule-`lr` block record is v1's with the swap.** -/
theorem blkBpR_swap (P : NativeWiring.ShieldInstance) (k : Fin blocks) :
    ((cfgAlgsRC lr P).middle k).P =
      swapV ((cfgAlgs P).middle k).P ((cfgAlgsRC lr P).middle k).P.maskVerify
        ((cfgAlgsRC lr P).middle k).P.checkOpening ((cfgAlgsRC lr P).middle k).P.pcsVerify := by
  rw [blkPR_nf, blkPV_nf]
  exact jPkR_swap lr _ _ _ _ _ _

section Fields

variable {Q : BlockParams}
  (m : (HIn → Dig) → Dig → List Block.MaskFunctional → Block.MaskOpening → Tr → Except String Tr)
  (c : (HIn → Dig) → Block.Cm → List Block.ZClaim → Tr → Except String Unit)
  (p : (HIn → Dig) → Block.Cm → Dig → List Block.ZClaim → Block.OpeningZk → Tr → Except String Tr)

theorem swapV_endpointLogN : (swapV Q m c p).endpointLogN = Q.endpointLogN := rfl

theorem swapV_logupSumClaim : (swapV Q m c p).logupSumClaim = Q.logupSumClaim := rfl

theorem swapV_nFunctionals : (swapV Q m c p).nFunctionals = Q.nFunctionals := rfl

end Fields

theorem blkQR_endpointLogN (P : NativeWiring.ShieldInstance) (k : Fin blocks) :
    ((cfgAlgsRC lr P).middle k).P.endpointLogN = ((cfgAlgs P).middle k).P.endpointLogN := by
  rw [blkBpR_swap, swapV_endpointLogN]

theorem blkQR_define (P : NativeWiring.ShieldInstance) (k : Fin blocks) (e : ℕ) :
    (atLog ((cfgAlgsRC lr P).middle k).P e).define = (atLog ((cfgAlgs P).middle k).P e).define := by
  rw [blkBpR_swap, atLog_swap_define]

theorem blkQR_draws (P : NativeWiring.ShieldInstance) (k : Fin blocks) (e : ℕ) :
    (atLog ((cfgAlgsRC lr P).middle k).P e).draws = (atLog ((cfgAlgs P).middle k).P e).draws := by
  rw [blkBpR_swap, atLog_swap_draws]

theorem blkQR_slotShape (P : NativeWiring.ShieldInstance) (k : Fin blocks) (e i : ℕ) :
    slotShape (atLog ((cfgAlgsRC lr P).middle k).P e) i = slotShape (atLog ((cfgAlgs P).middle k).P e) i := by
  rw [blkBpR_swap, atLog_swap_slotShape]

/-! ## 2. The block slot data family -/

/-- The block slot data family at the record `Q` (the producer's, `NativeWiring.algorithms` /
`LeafRuleRun.algorithmsR`). -/
noncomputable def blkSlotGen (s : NativeWiring.NativeSample) (k : Fin blocks) (Q : BlockParams) :
    (ix : ℕ) → Fp2 → SlotData (atLog Q Q.endpointLogN) :=
  fun _ => ConcreteSlots.slotData shdP_U shdP_hbij (atLog Q Q.endpointLogN) (readBlock shdP_U (s.middle k))
    (ZK60.J.Blk.selected k.val) (ConcreteSlots.scheduledPlane s.prepared (.block k.val)) (s.middle k).mask

theorem blkSlotR_eq (P : NativeWiring.ShieldInstance) (s : NativeWiring.NativeSample) (k : Fin blocks) :
    (cfgAlgsRC lr P).blockSlot s k = blkSlotGen s k ((cfgAlgsRC lr P).middle k).P := rfl

theorem blkSlotV_eq (P : NativeWiring.ShieldInstance) (s : NativeWiring.NativeSample) (k : Fin blocks) :
    (cfgAlgs P).blockSlot s k = blkSlotGen s k ((cfgAlgs P).middle k).P := rfl

section Sw

variable {Q : BlockParams}
  (m : (HIn → Dig) → Dig → List Block.MaskFunctional → Block.MaskOpening → Tr → Except String Tr)
  (c : (HIn → Dig) → Block.Cm → List Block.ZClaim → Tr → Except String Unit)
  (p : (HIn → Dig) → Block.Cm → Dig → List Block.ZClaim → Block.OpeningZk → Tr → Except String Tr)

theorem blkSlotGen_swap (s : NativeWiring.NativeSample) (k : Fin blocks) :
    blkSlotGen s k (swapV Q m c p) = swapFam m c p (fun _ => Q.endpointLogN) (blkSlotGen s k Q) := by
  funext ix z
  exact slotData_swap m c p (Q := atLog Q Q.endpointLogN) shdP_U shdP_hbij _ _ _ _ z

theorem jStSlotProve_blk_swap (H : HIn → Dig) (D : (s : ℕ) → Fp2 → SlotData (atLog Q Q.endpointLogN)) (i : ℕ)
    (lane : Lane) (plane : List Fp) (pair : Fp2) (sel : Option Lane) (hist : Hist) (acc : Acc) (t : Tr) :
    jStSlotProve H (atLog (swapV Q m c p) Q.endpointLogN)
        (OwnedSlot.ownSlotData (atLog (swapV Q m c p) Q.endpointLogN)
          (swapFam m c p (fun _ => Q.endpointLogN) D i) lane plane pair) sel i hist acc t =
      jStSlotProve H (atLog Q Q.endpointLogN) (OwnedSlot.ownSlotData (atLog Q Q.endpointLogN) (D i) lane plane pair)
        sel i hist acc t :=
  jStSlotProve_own_swap m c p H (fun _ => Q.endpointLogN) D i lane plane pair sel hist acc t

end Sw

/-! ## 3. The block clause body -/

/-- **The block clause body** (the block clause of `HonestDetOkGC.HonestSampleDetOkG3` after its `let`s and its
`α` guard) at the record `Q`, the sample `s`, block `k`, challenges `bga` and start cursor `cur0`. The slot data is
`blkSlotGen s k Q` (the producer's). -/
def BlkBodyQ (H : HIn → Dig) (s : NativeWiring.NativeSample) (k : Fin blocks) (bga : Fp2 × Fp2 × Fp2)
    (cur0 : SlotCursor) (Q : BlockParams) : Prop :=
  (∀ i < 23, 1 ≤ slotD (StageV.atLog Q Q.endpointLogN) i ∧ slotD (StageV.atLog Q Q.endpointLogN) i < gP) ∧
    LoopArithmetic H Q (fun _ => Q.endpointLogN) (Blk.selected k.val) (blkSlotGen s k Q)
      s.prepared (.block k.val) bga.1 bga.2.1 bga.2.2 shdP_U 23 0 cur0 ∧
    (∀ i < 23, ∀ cur, proveSlotCursor H Q (fun _ => Q.endpointLogN) (Blk.selected k.val) (blkSlotGen s k Q)
        s.prepared (.block k.val) bga.1 bga.2.1 bga.2.2 i 0 cur0 = some cur →
      jStRoute H (StageV.atLog Q Q.endpointLogN) (Blk.selected k.val i) i
        (histOf bga.1 bga.2.1 bga.2.2 cur.recs) cur.tr = .ok () ∧
      (∀ (lane : Lane), Blk.selected k.val i = some lane →
        (∃ tk, cur.pairs.take (.block k.val) lane = some tk) ∧
        (∀ r, let ab := s.prepared.pairs.getD cur.pairs.next (Fp.zero, Fp.zero)
         jStSlotProve H (StageV.atLog Q Q.endpointLogN)
           (OwnedSlot.ownSlotData _ (blkSlotGen s k Q i) lane
             (OwnedSlot.sourcePlane s.prepared cur.pairs.next) { c0 := ab.1, c1 := ab.2 })
           (some lane) i (histOf bga.1 bga.2.1 bga.2.2 cur.recs) cur.acc cur.tr = .ok r →
         (∃ sel, OwnedSlot.checkSelected (StageV.atLog Q Q.endpointLogN)
           (OwnedSlot.sourcePlane s.prepared cur.pairs.next) { c0 := ab.1, c1 := ab.2 }
           lane i (histOf bga.1 bga.2.1 bga.2.2 cur.recs) r = .ok sel) ∧
         (∃ cen', pushAll cur.census (.block k.val) r.2.2.2.1 = some cen')))) ∧
    (∀ slots cur1,
      proveLoop H Q (fun _ => Q.endpointLogN) (Blk.selected k.val) (blkSlotGen s k Q)
        s.prepared (.block k.val) bga.1 bga.2.1 bga.2.2 23 0 cur0 = .ok (slots, cur1) →
      (let fs := cur1.acc.fs ++ cur1.acc.hostFs
       let csA := cur1.acc.claims.a
       let csH := cur1.acc.claims.h ++ [Q.logupSumClaim]
       fs.length = Q.nFunctionals ∧
       (∀ j : Fin (fs.map toMF).length,
         ((fs.map toMF).get j).value.toK shdP_U =
           mTrue (algebraMap GF shdP_K (rootFp 9).toGF) (wtOf shdP_U (fs.map toMF) 23)
             (mA shdP_U (s.middle k).mask 23) j) ∧
       cur1.acc.claims.inp = [] ∧ cur1.acc.claims.out = [] ∧
       (∃ src va vh, OwnedBlock.openingInput BlockSources.mapShieldClaims csA csH = .ok (src, va, vh))))

/-- **The block clause body does not read the opening-check fields** (symbolic `Q`). -/
theorem blkBodyQ_swap {Q : BlockParams}
    (m : (HIn → Dig) → Dig → List Block.MaskFunctional → Block.MaskOpening → Tr → Except String Tr)
    (c : (HIn → Dig) → Block.Cm → List Block.ZClaim → Tr → Except String Unit)
    (p : (HIn → Dig) → Block.Cm → Dig → List Block.ZClaim → Block.OpeningZk → Tr → Except String Tr)
    (H : HIn → Dig) (s : NativeWiring.NativeSample) (k : Fin blocks) (bga : Fp2 × Fp2 × Fp2) (cur0 : SlotCursor) :
    BlkBodyQ H s k bga cur0 (swapV Q m c p) ↔ BlkBodyQ H s k bga cur0 Q := by
  unfold BlkBodyQ
  rw [blkSlotGen_swap]
  simp only [swapV_endpointLogN, swapV_logupSumClaim, swapV_nFunctionals]
  simp only [atLog_swap_slotD, loopArithmetic_swap, proveSlotCursor_swap, proveLoop_swap,
    jStRoute_atLog_swap, jStSlotProve_blk_swap, checkSelected_atLog_swap]

/-- **At the rule-`lr` block record the block clause body is v1's** at the same challenges and cursor. -/
theorem blkBodyQ_R_iff (P : NativeWiring.ShieldInstance) (s : NativeWiring.NativeSample) (k : Fin blocks)
    (bga : Fp2 × Fp2 × Fp2) (cur0 : SlotCursor) :
    BlkBodyQ P.H s k bga cur0 ((cfgAlgsRC lr P).middle k).P ↔ BlkBodyQ P.H s k bga cur0 ((cfgAlgs P).middle k).P := by
  rw [blkBpR_swap, blkBodyQ_swap]

/-! ## Non-vacuity -/

/-- Non-vacuity. Fixture: a slot index; premise: it is one of the block's 23 slots; conclusion: at every rule,
instance, block and log size the rule-`lr` block record's slot shape at that slot is v1's, and (failure control) the
swap is not the identity: an accepting and a refusing mask check give records whose `maskVerify` differ. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := ℕ
  premises n := n < 23
  honestAccepts n := (∀ (lr : LeafRule) (P : NativeWiring.ShieldInstance) (k : Fin blocks) (e : ℕ),
      slotShape (atLog ((cfgAlgsRC lr P).middle k).P e) n = slotShape (atLog ((cfgAlgs P).middle k).P e) n) ∧
    ∀ (Q : BlockParams) (H : HIn → Dig) (d : Dig) (o : Block.MaskOpening) (t : Tr),
      (swapV Q maskAcc Q.checkOpening Q.pcsVerify).maskVerify H d [] o t ≠
        (swapV Q maskRef Q.checkOpening Q.pcsVerify).maskVerify H d [] o t

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  refine ⟨(22 : ℕ), (show (22 : ℕ) < 23 by decide), fun lr P k e => blkQR_slotShape lr P k e 22, fun Q H d o t => ?_⟩
  change (Except.ok t : Except String Tr) ≠ Except.error "refused"
  intro h; cases h

end ZK60.Lib.SegmentRun.JHonest.BlkSwapRJ
