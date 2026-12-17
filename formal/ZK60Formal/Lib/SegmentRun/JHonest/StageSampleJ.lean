/-
Stages IN-C's and OUT-C's `LoopArithmetic` and `mTrue` conjuncts at the deployed sampler's own sample (items 2 and 4
of the J8 lane record, session 14): every premise of `IncSelJ.inc_cursor_arith_J2` and `OutcSlot0J.outc_cursor_arith_J2`
that reads the sample is discharged at `ShieldSample.fromAdmissible`, and the source pairs are canonical at the deployed
draws (`dSample`).

* `outcHead_draws_canon`: the OUT-C head's draws are canonical.
* `pairsCanon_prepare`, `fromAdmissible_pairsCanon`, **`dSample_pairsCanon`**: `IncSelJ.PairsCanon` (the open premise of
  `IncSelJ.inc_cursor_arith_J2` and of the OUT-C theorem) from the coin model (`HonestSampleData.dDraws_coins`).
* `fromAdmissible_outV`: the OUT-C witness's verdict is the instance's.
* `fromAdmissible_outPlane`: the OUT-C `.input` plane is the witness's final state (`shdU1_blkState_last`).
* **`outc_cursor_arith_fromAdmissible`**: the two conjuncts at every OUT-C head off the `α` guard, at the sampler's
  sample, from the sampled pair limbs' canonicity alone.
* **`inc_cursor_arith_fromAdmissible`**: the same for IN-C, from the public pins `embeddingFold = embFoldL` and
  `V = 131072` and the pair limbs' canonicity.

Non-vacuity: `fpCanon_of_lt` at `0`; failure control: the word `2^64 - 1` is not canonical.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.OutcSlot0J
import ZK60Formal.Lib.SegmentRun.JHonest.HonestSampleData

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JHonest.StageSampleJ

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.Circuit ZK60.Sound ZK60.J ZK60.J.Run
open ZK60.HonestClassify ZK60.HonestOpen ZK60.HonestShield ZK60.HonestShieldU1 ZK60.ProtocolClassify
open ZK60.RunShape ZK60.RunShape.Shield ZK60.RunShape.ShieldU1
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.MaskTrueJ
open ZK60.Lib.SegmentRun.JHonest.OwnedSchedule
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28Base (cfgAlgs inInstanceV outInstanceV)
open ZK60.Lib.SegmentRun.JHonest.IncSelJ (PairsCanon)
open ZK60.Lib.SegmentRun.JHonest.OutcSlot0J (PlaneIsOut planeIsOut_prepare outc_cursor_arith_J2)

/-- **The OUT-C head's draws are canonical.** -/
theorem outcHead_draws_canon (P : NativeWiring.ShieldInstance) (r : EndpointSlotRoots) (tr : Tr) :
    ∀ a ∈ (jOutcSlotHead P.H (outInstanceV P) r tr).draws, a.Canon := by
  unfold jOutcSlotHead
  dsimp only
  exact chalVec_canon _ _ _

/-- A word below the modulus is canonical. -/
theorem fpCanon_of_lt (a : Fp) (h : a.v < P64) : a.Canon := by
  unfold Fp.Canon
  rw [UInt64.lt_iff_toNat_lt] at h
  have hp : P64.toNat = gP := by decide
  omega

/-- **A prepared source's pairs are canonical** when the sampled pair limbs are. -/
theorem pairsCanon_prepare (traj : Fin planes → shieldS0.Pos → ℤ) (pr : Fin sites → Fp2)
    (h : ∀ i, (pr i).c0.v < P64 ∧ (pr i).c1.v < P64) : PairsCanon (ShieldSample.prepare traj pr) := by
  intro q hq
  change q ∈ List.ofFn (fun i => ((pr i).c0, (pr i).c1)) at hq
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hq
  exact ⟨fpCanon_of_lt _ (h i).1, fpCanon_of_lt _ (h i).2⟩

section Sample

variable (P : NativeWiring.ShieldInstance) (hR : ShieldU1Run P.statement)
  (hWeights : ∀ b ∈ P.statement.blks, b.pub.Valid) (hIn : P.statement.inp.Valid) (hOut : P.statement.out.Valid)
  (tok : shieldS0.Tok → ℕ) (hv : classifySpecP P.statement tok = some P.verdict) (d : ShieldSample.Draws)

theorem fromAdmissible_pairsCanon (h : ∀ i : Fin sites, (d.pairs i).c0.v < P64 ∧ (d.pairs i).c1.v < P64) :
    PairsCanon (ShieldSample.fromAdmissible P hR hWeights hIn hOut tok hv d).prepared :=
  pairsCanon_prepare _ _ h

/-- The OUT-C witness's verdict is the instance's. -/
theorem fromAdmissible_outV :
    (outcWitness_of_adm P.statement hOut tok ⟨P.verdict, hv⟩).v = P.verdict :=
  Option.some.inj ((outcWitness_of_adm P.statement hOut tok ⟨P.verdict, hv⟩).hv_spec.symm.trans hv)

/-- **The OUT-C `.input` plane is the witness's final state.** -/
theorem fromAdmissible_outPlane :
    PlaneIsOut (outcWitness_of_adm P.statement hOut tok ⟨P.verdict, hv⟩).y25
        (ConcreteSlots.scheduledPlane (ShieldSample.fromAdmissible P hR hWeights hIn hOut tok hv d).prepared .outC
          .input) ∧
      524288 ≤ (ConcreteSlots.scheduledPlane (ShieldSample.fromAdmissible P hR hWeights hIn hOut tok hv d).prepared
        .outC .input).length :=
  planeIsOut_prepare _ _ _ (fun p => congrFun
    (shdU1_blkState_last P.statement hR hWeights hIn hOut tok ⟨P.verdict, hv⟩) p)

/-- **OUT-C's `LoopArithmetic` and `mTrue` conjuncts of `hOutDet` at the sampler's sample**, at every head off the
`α` guard, from the sampled pair limbs' canonicity. -/
theorem outc_cursor_arith_fromAdmissible
    (hPair : ∀ i : Fin sites, (d.pairs i).c0.v < P64 ∧ (d.pairs i).c1.v < P64)
    (head : EndpointSlotHead) (hchCan : ∀ a ∈ head.draws, a.Canon) (hbad : outcAlphaBad head.draws = false)
    (pairs : LivePairs) (census : Census)
    (hp : pairs.agrees (ShieldSample.fromAdmissible P hR hWeights hIn hOut tok hv d).prepared)
    (hc : pairs.next = census.length) :
    let smp := ShieldSample.fromAdmissible P hR hWeights hIn hOut tok hv d
    LoopArithmetic P.H (outInstanceV P).bp (fun _ => (outInstanceV P).bp.endpointLogN) jOutcSel
      ((cfgAlgs P).outSlot smp) smp.prepared .outC (OutcV.bga head.draws).1 (OutcV.bga head.draws).2.1
      (OutcV.bga head.draws).2.2 shdP_U 8 0 (slotStart head pairs census) ∧
    (∀ slots cur1, proveLoop P.H (outInstanceV P).bp (fun _ => (outInstanceV P).bp.endpointLogN) jOutcSel
        ((cfgAlgs P).outSlot smp) smp.prepared .outC (OutcV.bga head.draws).1 (OutcV.bga head.draws).2.1
        (OutcV.bga head.draws).2.2 8 0 (slotStart head pairs census) = .ok (slots, cur1) →
      ∀ j : Fin ((cur1.acc.fs ++ cur1.acc.hostFs).map toMF).length,
        (((cur1.acc.fs ++ cur1.acc.hostFs).map toMF).get j).value.toK shdP_U =
          mTrue (algebraMap GF shdP_K (rootFp 9).toGF) (wtOf shdP_U ((cur1.acc.fs ++ cur1.acc.hostFs).map toMF) 8)
            (mA shdP_U smp.output.m 8) j) := by
  intro smp
  have hpl := fromAdmissible_outPlane P hR hWeights hIn hOut tok hv d
  exact outc_cursor_arith_J2 P hOut smp (outcWitness_of_adm P.statement hOut tok ⟨P.verdict, hv⟩) d.output
    (fromAdmissible_outV P hOut tok hv) rfl (fun _ => rfl) hpl.2 hpl.1
    (fromAdmissible_pairsCanon P hR hWeights hIn hOut tok hv d hPair) d.output.mA d.output.mBRe d.output.mBIm
    d.output.mURe d.output.mUIm d.output.mSalts rfl head hchCan hbad pairs census hp hc

include hR hWeights in
/-- **IN-C's `LoopArithmetic` and `mTrue` conjuncts of `hInDet` at the sampler's sample**, at every head off the `α`
guard, from the public pins and the sampled pair limbs' canonicity. -/
theorem inc_cursor_arith_fromAdmissible (hEmb : P.embeddingFold = embFoldL P.statement.inp)
    (hV : P.statement.inp.V = 131072)
    (hPair : ∀ i : Fin sites, (d.pairs i).c0.v < P64 ∧ (d.pairs i).c1.v < P64)
    (head : EndpointSlotHead) (hchLen : head.draws.length = 15) (hchCan : ∀ a ∈ head.draws, a.Canon)
    (hbad : incAlphaBad (incCtx (inInstanceV P).pub head.draws) = false)
    (pairs : LivePairs) (census : Census)
    (hp : pairs.agrees (ShieldSample.fromAdmissible P hR hWeights hIn hOut tok hv d).prepared)
    (hc : pairs.next = census.length) :
    let smp := ShieldSample.fromAdmissible P hR hWeights hIn hOut tok hv d
    LoopArithmetic P.H ((inInstanceV P).bp (incCtx (inInstanceV P).pub head.draws))
      (incElog (inInstanceV P).pub (inInstanceV P).geo.bLogN) jIncSel ((cfgAlgs P).inSlot smp head.draws)
      smp.prepared .inC Fp2.zero Fp2.zero Fp2.zero shdP_U 4 0 (slotStart head pairs census) ∧
    (∀ slots cur1, proveLoop P.H ((inInstanceV P).bp (incCtx (inInstanceV P).pub head.draws))
        (incElog (inInstanceV P).pub (inInstanceV P).geo.bLogN) jIncSel ((cfgAlgs P).inSlot smp head.draws)
        smp.prepared .inC Fp2.zero Fp2.zero Fp2.zero 4 0 (slotStart head pairs census) = .ok (slots, cur1) →
      ∀ j : Fin ((cur1.acc.fs ++ cur1.acc.hostFs).map toMF).length,
        (((cur1.acc.fs ++ cur1.acc.hostFs).map toMF).get j).value.toK shdP_U =
          mTrue (algebraMap GF shdP_K (rootFp 9).toGF) (wtOf shdP_U ((cur1.acc.fs ++ cur1.acc.hostFs).map toMF) 4)
            (mA shdP_U smp.input.m 4) j) := by
  intro smp
  have hpl := IncSelJ.planeIsEmb_prepare P.statement tok
    (shdU1_blkState P.statement hR hWeights hIn tok ⟨P.verdict, hv⟩) d.pairs
    (fun t c => shdU1_blkState_zero P.statement hR hWeights hIn tok ⟨P.verdict, hv⟩ t c)
  exact IncSelJ.inc_cursor_arith_J2 P hEmb smp tok d.token d.input.toR13 rfl (fun _ => rfl) rfl hIn hV
    ⟨P.verdict, hv⟩ hpl.2 hpl.1 (fromAdmissible_pairsCanon P hR hWeights hIn hOut tok hv d hPair)
    d.input.toR13.mA d.input.toR13.mBRe d.input.toR13.mBIm d.input.toR13.mURe d.input.toR13.mUIm
    d.input.toR13.mSalts rfl head hchLen hchCan hbad pairs census hp hc

end Sample

section Deployed

open ZK60.Lib.SegmentRun.JHonest.HonestSampleData (dDraws_coins)
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28FreshSeal (dSample)
open ZK60.Lib.SegmentRun.JPrivacy
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge
open ZK60.Lib.SegmentRun.JPrivacy.WireVerifyHEndpointBridge (JDeployedConfig)

/-- **The deployed sample's source pairs are canonical** (the open premise `PairsCanon smp.prepared`). -/
theorem dSample_pairsCanon {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfig Hdr PB Θ R) (dBase : ShieldSample.Draws)
    {rJ : Level1View.JJointFirstRung} {tJ : Level1View.JJointTailChain}
    {rB : Fin blocks → Level1View.JBlkFirstRung} {tB : Fin blocks → Level1View.JBlkTailChain}
    (tok : shieldS0.Tok → ℕ) (v : ℕ) (hv : classifySpecP R tok = some v)
    (G : QB Lq → Dig) (cs : JFullSaltedCoins rJ tJ rB tB) :
    PairsCanon (dSample Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs).prepared :=
  pairsCanon_prepare _ _ (dDraws_coins dBase cs).1

end Deployed

/-! ## Non-vacuity -/

/-- Witness: the word `0` is canonical (`fpCanon_of_lt`); failure control: the word `2^64 - 1` is not. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Fp
  premises a := a = Fp.zero
  honestAccepts a := a.Canon ∧ ¬ (⟨18446744073709551615⟩ : Fp).Canon

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨Fp.zero, rfl, fpCanon_of_lt _ (by decide), by decide⟩

end ZK60.Lib.SegmentRun.JHonest.StageSampleJ
