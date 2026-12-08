/-
Order b4 (b) of the J8 lane record, FINDING 13 (i) at OUT-C: **the rule-`lr` OUT-C record against v1's, through
single-sided normal forms and the symbolic swap of `SlotSwapRJ`** (twin of `InSwapRJ` parts 1-3 for OUT-C).

* `outAssignJ`, `outSlotGen`: the OUT-C slot data family of the producer's algorithms as a function of the public data
  and of the block parameter record; `outSlotR_eq` / `outSlotV_eq` (single-sided): the corrected producer's and v1's
  `outSlot` are `outSlotGen` at their own record; `outSlotGen_swap`.
* `outcBp_swap`: for two OUT-C records with the same public data, geometry and stage `Dim`, one's block parameters are
  the other's with the three opening-check fields swapped (symbolic in both records).
* `outVR_pub`, `outVR_geo`, `outVR_blk`, `outVR_lay` (each side to its normal form, then chained), **`outBpR_swap`**.
* Field lemmas at the rule-`lr` record (`outQR_endpointLogN`, `outQR_define`, `outQR_draws`, `outQR_slotShape`,
  `outQR_slotDefChecks`, `outQR_slotsLen`): its slot-level fields are v1's.

No defeq check ever meets the two concrete records: each side is moved to a normal form on its own and the swap is
symbolic.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at every rule and instance the rule-`lr` OUT-C record's slot shapes are
v1's at every slot, and it has eight slots; failure control: slot `8` is past OUT-C's slots (`jOutcSel 8 = none`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.InSwapRJ
import ZK60Formal.Lib.SegmentRun.JHonest.BlkSwapRJ

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000

namespace ZK60.Lib.SegmentRun.JHonest.OutSwapRJ

open scoped ENNReal BigOperators
open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.Circuit ZK60.Sound
open ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.RunShape ZK60.RunShape.Shield ZK60.RunShape.ShieldU1
open ZK60.ProtocolClassify ZK60.HonestClassify ZK60.HonestOpen
open ZK60.HonestShield ZK60.HonestShieldU1
open JRunInterface
open ZK60.Lib.SegmentRun
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.WriterShape
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28Base
open ZK60.Lib.SegmentRun.JHonest.SlotSwapRJ
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule)
open ZK60.Lib.SegmentRun.JHonest.TraceStateRJ (cfgAlgsRC outInstanceVR)
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)
open private readTable from ZK60Formal.Lib.SegmentRun.JHonest.NativeWiring

/-! ## 1. The OUT-C slot data family -/

/-- The OUT-C table reader of the producer's algorithms (`NativeWiring.algorithms`, `LeafRuleRun.algorithmsR`). -/
noncomputable def outAssignJ (pub : OutcPub) (s : NativeWiring.NativeSample) :
    Hist → Block.Cm → Block.ZClaim → shdP_K :=
  fun hist c z => match c with
    | .a => readTable shdP_U pub.lt s.output.a z
    | .h => readTable shdP_U pub.lt (s.output.h [hist.gamma, hist.alpha]) z
    | _ => 0

/-- The OUT-C slot data family at the record `Q`. -/
noncomputable def outSlotGen (pub : OutcPub) (s : NativeWiring.NativeSample) (Q : BlockParams) :
    (ix : ℕ) → Fp2 → SlotData (atLog Q Q.endpointLogN) :=
  fun _ => ConcreteSlots.slotData shdP_U shdP_hbij (atLog Q Q.endpointLogN) (outAssignJ pub s) jOutcSel
    (ConcreteSlots.scheduledPlane s.prepared .outC) s.output.m

variable (lr : LeafRule)

theorem outSlotR_eq (P : NativeWiring.ShieldInstance) (s : NativeWiring.NativeSample) :
    (cfgAlgsRC lr P).outSlot s = outSlotGen (outInstanceVR lr P).pub s (outInstanceVR lr P).bp := rfl

theorem outSlotV_eq (P : NativeWiring.ShieldInstance) (s : NativeWiring.NativeSample) :
    (cfgAlgs P).outSlot s = outSlotGen (outInstanceV P).pub s (outInstanceV P).bp := rfl

section Sw

variable {Q : BlockParams}
  (m : (HIn → Dig) → Dig → List Block.MaskFunctional → Block.MaskOpening → Tr → Except String Tr)
  (c : (HIn → Dig) → Block.Cm → List Block.ZClaim → Tr → Except String Unit)
  (p : (HIn → Dig) → Block.Cm → Dig → List Block.ZClaim → Block.OpeningZk → Tr → Except String Tr)

theorem outSlotGen_swap (pub : OutcPub) (s : NativeWiring.NativeSample) :
    outSlotGen pub s (swapV Q m c p) = swapFam m c p (fun _ => Q.endpointLogN) (outSlotGen pub s Q) := by
  funext ix z
  exact slotData_swap m c p (Q := atLog Q Q.endpointLogN) shdP_U shdP_hbij _ _ _ _ z

end Sw

/-! ## 2. The records -/

theorem outcBp_swap (V W : OutcV) (hpub : V.pub = W.pub) (hgeo : V.geo = W.geo) (hblk : V.blk = W.blk) :
    V.bp = swapV W.bp V.maskVerify (OutcV.checkOpening V) V.pcsVerify := by
  unfold OutcV.bp; unfold OutcV.geom; unfold OutcV.lay
  rw [hpub, hgeo, hblk]
  rfl

theorem outVR_pub_nf (P : NativeWiring.ShieldInstance) :
    (outInstanceVR lr P).pub = rcVerdict (shdP_outcPub P.statement P.weightsDigest) P.verdict := rfl

theorem outV_pub_nf (P : NativeWiring.ShieldInstance) :
    (outInstanceV P).pub = rcVerdict (shdP_outcPub P.statement P.weightsDigest) P.verdict := rfl

theorem outVR_geo_nf (P : NativeWiring.ShieldInstance) : (outInstanceVR lr P).geo = shdP_outcGeo P.outRow := rfl

theorem outV_geo_nf (P : NativeWiring.ShieldInstance) : (outInstanceV P).geo = shdP_outcGeo P.outRow := rfl

theorem outVR_blk_nf (P : NativeWiring.ShieldInstance) : (outInstanceVR lr P).blk = shdP_stgDim := rfl

theorem outV_blk_nf (P : NativeWiring.ShieldInstance) : (outInstanceV P).blk = shdP_stgDim := rfl

theorem outVR_pub (P : NativeWiring.ShieldInstance) : (outInstanceVR lr P).pub = (outInstanceV P).pub := by
  rw [outVR_pub_nf, outV_pub_nf]

theorem outVR_geo (P : NativeWiring.ShieldInstance) : (outInstanceVR lr P).geo = (outInstanceV P).geo := by
  rw [outVR_geo_nf, outV_geo_nf]

theorem outVR_blk (P : NativeWiring.ShieldInstance) : (outInstanceVR lr P).blk = (outInstanceV P).blk := by
  rw [outVR_blk_nf, outV_blk_nf]

theorem outVR_lay (P : NativeWiring.ShieldInstance) : (outInstanceVR lr P).lay = (outInstanceV P).lay := by
  unfold OutcV.lay; rw [outVR_pub, outVR_geo]

theorem outBpR_swap (P : NativeWiring.ShieldInstance) :
    (outInstanceVR lr P).bp =
      swapV (outInstanceV P).bp (outInstanceVR lr P).maskVerify (OutcV.checkOpening (outInstanceVR lr P))
        (outInstanceVR lr P).pcsVerify :=
  outcBp_swap _ _ (outVR_pub lr P) (outVR_geo lr P) (outVR_blk lr P)

/-! ## 3. Field lemmas at the rule-`lr` record -/

theorem outQR_endpointLogN (P : NativeWiring.ShieldInstance) :
    (outInstanceVR lr P).bp.endpointLogN = (outInstanceV P).bp.endpointLogN := by
  rw [outBpR_swap]; rfl

theorem outQR_define (P : NativeWiring.ShieldInstance) (e : ℕ) :
    (atLog (outInstanceVR lr P).bp e).define = (atLog (outInstanceV P).bp e).define := by
  rw [outBpR_swap, atLog_swap_define]

theorem outQR_draws (P : NativeWiring.ShieldInstance) (e : ℕ) :
    (atLog (outInstanceVR lr P).bp e).draws = (atLog (outInstanceV P).bp e).draws := by
  rw [outBpR_swap, atLog_swap_draws]

theorem outQR_slotShape (P : NativeWiring.ShieldInstance) (e i : ℕ) :
    slotShape (atLog (outInstanceVR lr P).bp e) i = slotShape (atLog (outInstanceV P).bp e) i := by
  rw [outBpR_swap, atLog_swap_slotShape]

theorem outQR_slotDefChecks (P : NativeWiring.ShieldInstance) (e i : ℕ) (acc : Acc) (df : SlotDef) :
    slotDefChecks (atLog (outInstanceVR lr P).bp e) i acc df =
      slotDefChecks (atLog (outInstanceV P).bp e) i acc df := by
  rw [outBpR_swap, atLog_swap, slotDefChecks_swap]

theorem outV_slotsLen_nf (P : NativeWiring.ShieldInstance) : (outInstanceV P).bp.geom.slots.length = 8 := rfl

theorem outQR_slotsLen (P : NativeWiring.ShieldInstance) : (outInstanceVR lr P).bp.geom.slots.length = 8 := by
  rw [outBpR_swap]
  exact outV_slotsLen_nf P

/-! ## Non-vacuity -/

/-- Non-vacuity. Fixture: a slot index; premise: it is one of OUT-C's eight slots; conclusion: at every rule, instance
and row width the rule-`lr` record's slot shape at that slot is v1's and the record has eight slots, and (failure
control) slot `8` is past OUT-C's selection schedule. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := ℕ
  premises n := n < 8
  honestAccepts n := (∀ (lr : LeafRule) (P : NativeWiring.ShieldInstance) (e : ℕ),
      slotShape (atLog (outInstanceVR lr P).bp e) n = slotShape (atLog (outInstanceV P).bp e) n ∧
        (outInstanceVR lr P).bp.geom.slots.length = 8) ∧
    jOutcSel 8 = none

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨(7 : ℕ), (show (7 : ℕ) < 8 by decide), ⟨fun lr P e => ⟨outQR_slotShape lr P e 7, outQR_slotsLen lr P⟩,
    by decide⟩⟩

end ZK60.Lib.SegmentRun.JHonest.OutSwapRJ
