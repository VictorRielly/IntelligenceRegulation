/-
Order b4 of the J8 lane record: **the OUT-C sample clause at any leaf rule, and its satisfiability at S's honest
sample.**

* `OutBodyQ`: the body of the OUT-C clause of `HonestDetOkGC.HonestSampleDetOkG3` (`hOutDet`) at a block parameter
  record `Q`, its endpoint row width `e`, slot data `D`, layout `lay`, head and start cursor; **`outBodyQ_swap`** (the
  body does not read the three opening-check fields; symbolic `Q`) and **`outBodyQ_R_iff`** (at the rule-`lr` OUT-C
  record the body is v1's at the same head; FINDING 13: each record is moved to its normal form on its own through
  `OutSwapRJ.outBpR_swap`, `outSlotR_eq`, `outSlotV_eq`, `outSlotGen_swap`).
* **`HonestOutDetR lr P t0 s`**: the OUT-C clause at the corrected producer's objects (record `outInstanceVR lr P`,
  roots `(cfgAlgsRC lr P).outRoots s`, slot data `(cfgAlgsRC lr P).outSlot s`), off the `α` guard.
* `outBodyV_fromAdmissible`: v1's body at the sampler's sample at ANY head with canonical draws off the guard (v1's
  clause lemmas are head-generic: `StageSampleJ.outc_cursor_arith_fromAdmissible`, `RouteOutJ.outc_route_J`,
  `OutcSelJ.outc_sel_J`, `ClaimTrueStagesJ.outc_claimTrue_conj`, `OutAuditJ.outc_audit_J`, `OutKeysJ.outc_groups_J`,
  `IoClaimsJ.outc_io_nil_J`, `FsLenJ.outc_fs_J`, `SlotArithJ.outc_slotD_bounds`); `honestOutDetR_fromAdmissible`.
* **`honestOutDetR_S`**: SATISFIABLE at S's actual objects (`dInstS`, `dSampleS`, `lrV2`), at every start
  transcript; no premise beyond the run-shape and admissibility parameters.

No opening goes through `checkOpening`. No new probability term.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at every rule, instance, sample and head the body at the rule-`lr` record
is v1's (an equivalence through the swap, not a tautology); failure control: OUT-C's slot `8` is past the clause's
eight slots (`jOutcSel 8 = none`, `8 ≮ 8`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.OutSwapRJ
import ZK60Formal.Lib.SegmentRun.JHonest.CursorAsmJ
import ZK60Formal.Lib.SegmentRun.JHonest.SampleSJ

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000

namespace ZK60.Lib.SegmentRun.JHonest.OutDetSJ

open scoped ENNReal BigOperators
open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.Circuit ZK60.Sound
open ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.RunShape ZK60.RunShape.Shield ZK60.RunShape.ShieldU1
open ZK60.ProtocolClassify ZK60.HonestClassify ZK60.HonestOpen
open ZK60.HonestShield ZK60.HonestShieldU1
open JRunInterface
open ZK60.Lib.SegmentRun
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28Base
open ZK60.Lib.SegmentRun.JHonest.RunReadyInv
open ZK60.Lib.SegmentRun.JHonest.OwnedSchedule (SlotCursor slotStart)
open ZK60.Lib.SegmentRun.JHonest.SlotSwapRJ
open ZK60.Lib.SegmentRun.JHonest.InSwapRJ (swapV_define swapV_draws jStSlotProve_own_swap jStRoute_atLog_swap
  checkSelected_atLog_swap)
open ZK60.Lib.SegmentRun.JHonest.OutSwapRJ
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule lrV2)
open ZK60.Lib.SegmentRun.JHonest.TraceStateRJ (cfgAlgsRC outInstanceVR)
open ZK60.Lib.SegmentRun.JHonest.BlkWireJ (smpA)
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)

/-! ## 1. The clause body at a record -/

/-- **The OUT-C clause body** at the record `Q`, endpoint row width `e`, slot data `D` and layout `lay`, at the head
`hd` and the start cursor `slotStart hd pairs census` (`hOutDet`'s body with `vo` abstracted). -/
def OutBodyQ (H : HIn → Dig) (lay : Lay) (s : NativeWiring.NativeSample) (hd : EndpointSlotHead)
    (pairs : LivePairs) (census : Census) (Q : BlockParams) (e : ℕ)
    (D : (ix : ℕ) → Fp2 → SlotData (atLog Q e)) : Prop :=
  (∀ i < 8, 1 ≤ slotD (StageV.atLog Q e) i ∧ slotD (StageV.atLog Q e) i < gP) ∧
    OwnedSchedule.LoopArithmetic H Q (fun _ => e) jOutcSel D s.prepared .outC (OutcV.bga hd.draws).1
      (OutcV.bga hd.draws).2.1 (OutcV.bga hd.draws).2.2 shdP_U 8 0 (slotStart hd pairs census) ∧
    (∀ i < 8, ∀ cur, proveSlotCursor H Q (fun _ => e) jOutcSel D s.prepared .outC (OutcV.bga hd.draws).1
        (OutcV.bga hd.draws).2.1 (OutcV.bga hd.draws).2.2 i 0 (slotStart hd pairs census) = some cur →
      jStRoute H (StageV.atLog Q e) (jOutcSel i) i
        (histOf (OutcV.bga hd.draws).1 (OutcV.bga hd.draws).2.1 (OutcV.bga hd.draws).2.2 cur.recs) cur.tr = .ok () ∧
      (∀ (lane : Lane), jOutcSel i = some lane →
        (∃ tk, cur.pairs.take .outC lane = some tk) ∧
        (∀ r, let ab := s.prepared.pairs.getD cur.pairs.next (Fp.zero, Fp.zero)
         jStSlotProve H (StageV.atLog Q e)
           (OwnedSlot.ownSlotData _ (D i) lane (OwnedSlot.sourcePlane s.prepared cur.pairs.next)
             { c0 := ab.1, c1 := ab.2 })
           (some lane) i (histOf (OutcV.bga hd.draws).1 (OutcV.bga hd.draws).2.1 (OutcV.bga hd.draws).2.2 cur.recs)
           cur.acc cur.tr = .ok r →
         (∃ sel, OwnedSlot.checkSelected (StageV.atLog Q e)
           (OwnedSlot.sourcePlane s.prepared cur.pairs.next) { c0 := ab.1, c1 := ab.2 }
           lane i (histOf (OutcV.bga hd.draws).1 (OutcV.bga hd.draws).2.1 (OutcV.bga hd.draws).2.2 cur.recs) r =
             .ok sel) ∧
         (∃ cen', pushAll cur.census .outC r.2.2.2.1 = some cen')))) ∧
    (∀ slots cur1,
      OwnedSchedule.proveLoop H Q (fun _ => e) jOutcSel D s.prepared .outC (OutcV.bga hd.draws).1
        (OutcV.bga hd.draws).2.1 (OutcV.bga hd.draws).2.2 8 0 (slotStart hd pairs census) = .ok (slots, cur1) →
      (let fs := cur1.acc.fs ++ cur1.acc.hostFs
       let hs := cur1.acc.claims.h ++ [lay.logupSumClaim]
       fs.length = lay.nFunctionals ∧
       (∀ j : Fin (fs.map toMF).length,
         ((fs.map toMF).get j).value.toK shdP_U =
           mTrue (algebraMap GF shdP_K (rootFp 9).toGF) (wtOf shdP_U (fs.map toMF) 8)
             (mA shdP_U s.output.m 8) j) ∧
       (∀ c ∈ cur1.acc.claims.a, ClaimTrue shdP_U (2 ^ 12) 12 s.output.a.rows (toZClaim c)) ∧
       (∀ c ∈ hs, ClaimTrue shdP_U (2 ^ 12) 12 (s.output.h hd.draws).rows (toZClaim c)) ∧
       cur1.acc.claims.a.length ≤ 12000 ∧ hs.length ≤ 12000 ∧
       cur1.acc.claims.inp = [] ∧ cur1.acc.claims.out = [] ∧
       (∃ gA : List ((List Fp2 × ℕ × ℕ) × ℕ),
         auditClaims cur1.acc.claims.a (2 ^ 12) lay.aRows lay.aSiteRows none lay.aProx = .ok () ∧
         openingGroupsAt cur1.acc.claims.a lay.logN = .ok gA ∧
         (gA.length = outcAGroups ∨ CollFireJ.KeyColl CollSiteJ.repsOutA cur1.recs) ∧
         (gA.map Prod.snd).sum = cur1.acc.claims.a.length) ∧
       (∃ gH : List ((List Fp2 × ℕ × ℕ) × ℕ),
         auditClaims hs (2 ^ 12) lay.hRows lay.hSiteRows (some lay.hURows) lay.hProx = .ok () ∧
         openingGroupsAt hs lay.logN = .ok gH ∧
         (gH.length = outcHGroups ∨ CollFireJ.KeyColl CollSiteJ.repsOutH cur1.recs) ∧
         (gH.map Prod.snd).sum = hs.length)))

/-- **The OUT-C clause body does not read the opening-check fields** (symbolic `Q`). -/
theorem outBodyQ_swap {Q : BlockParams}
    (m : (HIn → Dig) → Dig → List Block.MaskFunctional → Block.MaskOpening → Tr → Except String Tr)
    (c : (HIn → Dig) → Block.Cm → List Block.ZClaim → Tr → Except String Unit)
    (p : (HIn → Dig) → Block.Cm → Dig → List Block.ZClaim → Block.OpeningZk → Tr → Except String Tr)
    (H : HIn → Dig) (lay : Lay) (s : NativeWiring.NativeSample) (hd : EndpointSlotHead) (pairs : LivePairs)
    (census : Census) (e : ℕ) (D : (ix : ℕ) → Fp2 → SlotData (atLog Q e)) :
    OutBodyQ H lay s hd pairs census (swapV Q m c p) e (swapFam m c p (fun _ => e) D) ↔
      OutBodyQ H lay s hd pairs census Q e D := by
  have hJ : ∀ (i : ℕ) (lane : Lane) (plane : List Fp) (pair : Fp2) (sel : Option Lane) (hist : Hist) (acc : Acc)
      (t : Tr),
      jStSlotProve H (atLog (swapV Q m c p) e)
          (OwnedSlot.ownSlotData (atLog (swapV Q m c p) e) (swapFam m c p (fun _ => e) D i) lane plane pair)
          sel i hist acc t =
        jStSlotProve H (atLog Q e) (OwnedSlot.ownSlotData (atLog Q e) (D i) lane plane pair) sel i hist acc t :=
    fun i lane plane pair sel hist acc t => jStSlotProve_own_swap m c p H (fun _ => e) D i lane plane pair sel hist acc t
  unfold OutBodyQ
  simp only [atLog_swap_slotD, loopArithmetic_swap, proveSlotCursor_swap, proveLoop_swap,
    jStRoute_atLog_swap, hJ, checkSelected_atLog_swap]

variable (lr : LeafRule)

/-- **At the rule-`lr` record the OUT-C clause body is v1's** at the same head (any head). -/
theorem outBodyQ_R_iff (P : NativeWiring.ShieldInstance) (s : NativeWiring.NativeSample) (hd : EndpointSlotHead)
    (pairs : LivePairs) (census : Census) :
    OutBodyQ P.H (outInstanceVR lr P).lay s hd pairs census (outInstanceVR lr P).bp
        (outInstanceVR lr P).bp.endpointLogN ((cfgAlgsRC lr P).outSlot s) ↔
      OutBodyQ P.H (outInstanceV P).lay s hd pairs census (outInstanceV P).bp
        (outInstanceV P).bp.endpointLogN ((cfgAlgs P).outSlot s) := by
  have h := outBodyQ_swap (Q := (outInstanceV P).bp) (outInstanceVR lr P).maskVerify
    (OutcV.checkOpening (outInstanceVR lr P)) (outInstanceVR lr P).pcsVerify P.H (outInstanceV P).lay s hd pairs
    census (outInstanceV P).bp.endpointLogN ((cfgAlgs P).outSlot s)
  rw [outSlotR_eq, outVR_lay, outBpR_swap, outSlotGen_swap, outVR_pub, ← outSlotV_eq]
  exact h

/-! ## 2. The clause at rule `lr` -/

/-- **The OUT-C sample clause at rule `lr`** (twin of `HonestDetOkGC.HonestSampleDetOkG3.hOutDet`). -/
def HonestOutDetR (P : NativeWiring.ShieldInstance) (t0 : Tr) (s : NativeWiring.NativeSample) : Prop :=
  ∀ (trIn : Tr) (pairs : LivePairs) (census : Census),
    trIn.key = t0.key → pairs.agrees s.prepared → pairs.next = expectedPairs .outC →
    pairs.next = census.length → CensusInv census →
    outcAlphaBad (jOutcSlotHead P.H (outInstanceVR lr P) ((cfgAlgsRC lr P).outRoots s) trIn).draws = false →
    OutBodyQ P.H (outInstanceVR lr P).lay s (jOutcSlotHead P.H (outInstanceVR lr P) ((cfgAlgsRC lr P).outRoots s) trIn)
      pairs census (outInstanceVR lr P).bp (outInstanceVR lr P).bp.endpointLogN ((cfgAlgsRC lr P).outSlot s)

/-- The rule-`lr` OUT-C head's draws are canonical. -/
theorem outcHead_draws_canonR (P : NativeWiring.ShieldInstance) (r : EndpointSlotRoots) (tr : Tr) :
    ∀ a ∈ (jOutcSlotHead P.H (outInstanceVR lr P) r tr).draws, a.Canon := by
  unfold jOutcSlotHead
  dsimp only
  exact chalVec_canon _ _ _

section J

variable (P : NativeWiring.ShieldInstance) (hR : ShieldU1Run P.statement)
  (hWeights : ∀ b ∈ P.statement.blks, b.pub.Valid) (hIn : P.statement.inp.Valid) (hOut : P.statement.out.Valid)
  (tok : shieldS0.Tok → ℕ) (hv : classifySpecP P.statement tok = some P.verdict) (d : ShieldSample.Draws)

/-- **v1's OUT-C clause body at the sampler's sample, at ANY head** with canonical draws off the `α` guard. -/
theorem outBodyV_fromAdmissible
    (hPair : ∀ i : Fin sites, (d.pairs i).c0.v < P64 ∧ (d.pairs i).c1.v < P64)
    (hd : EndpointSlotHead) (hchCan : ∀ a ∈ hd.draws, a.Canon) (hg : outcAlphaBad hd.draws = false)
    (pairs : LivePairs) (census : Census)
    (h2 : pairs.agrees (smpA P hR hWeights hIn hOut tok hv d).prepared) (h3 : pairs.next = expectedPairs .outC)
    (h4 : pairs.next = census.length) :
    OutBodyQ P.H (outInstanceV P).lay (smpA P hR hWeights hIn hOut tok hv d) hd pairs census (outInstanceV P).bp
      (outInstanceV P).bp.endpointLogN ((cfgAlgs P).outSlot (smpA P hR hWeights hIn hOut tok hv d)) := by
  have hPC := StageSampleJ.fromAdmissible_pairsCanon P hR hWeights hIn hOut tok hv d hPair
  obtain ⟨LA, MT⟩ := StageSampleJ.outc_cursor_arith_fromAdmissible P hR hWeights hIn hOut tok hv d hPair hd
    hchCan hg pairs census h2 h4
  have hSum : ClaimTrue shdP_U (2 ^ 12) 12 ((smpA P hR hWeights hIn hOut tok hv d).output.h hd.draws).rows
      (toZClaim (outInstanceV P).lay.logupSumClaim) :=
    shdP_outc_logupSumClaim_true P.stageTag P.statement P.weightsDigest P.outRow P.verdict _ d.output hd.draws
  unfold OutBodyQ
  refine ⟨SlotArithJ.outc_slotD_bounds P, LA, fun i _ cur hcur => ⟨RouteOutJ.outc_route_J P i _ cur.tr,
    OutcSelJ.outc_sel_J P _ hPC _ _ _ (slotStart hd pairs census) h2 h3 h4 i cur hcur⟩, fun slots cur1 hl => ?_⟩
  obtain ⟨cA, cH⟩ := ClaimTrueStagesJ.outc_claimTrue_conj P _ hd.draws (slotStart hd pairs census) cur1 slots rfl
    rfl hSum hl
  obtain ⟨auA, auH, lA, lH⟩ := OutAuditJ.outc_audit_J P _ _ _ _ _ (slotStart hd pairs census) cur1 slots rfl rfl hl
  obtain ⟨⟨gA, g1, g2, g3⟩, ⟨gH, k1, k2, k3⟩⟩ := OutKeysJ.outc_groups_J P _ _ _ _ _ (slotStart hd pairs census) cur1
    slots rfl rfl rfl hl
  obtain ⟨hI, hO⟩ := IoClaimsJ.outc_io_nil_J P _ _ _ _ _ (slotStart hd pairs census) cur1 slots rfl rfl hl
  exact ⟨FsLenJ.outc_fs_J P _ _ _ _ _ (slotStart hd pairs census) cur1 slots rfl rfl hl, MT slots cur1 hl, cA, cH,
    by omega, by rw [List.length_append, lH, List.length_singleton]; omega, hI, hO, ⟨gA, auA, g1, g2, g3⟩,
    ⟨gH, auH, k1, k2, k3⟩⟩

/-- **The OUT-C sample clause at rule `lr` holds at the sampler's sample.** -/
theorem honestOutDetR_fromAdmissible (t0 : Tr)
    (hPair : ∀ i : Fin sites, (d.pairs i).c0.v < P64 ∧ (d.pairs i).c1.v < P64) :
    HonestOutDetR lr P t0 (smpA P hR hWeights hIn hOut tok hv d) := by
  intro trIn pairs census _ h2 h3 h4 _ hg
  rw [outBodyQ_R_iff]
  exact outBodyV_fromAdmissible P hR hWeights hIn hOut tok hv d hPair _
    (outcHead_draws_canonR lr P _ trIn) hg pairs census h2 h3 h4

end J

/-! ## 3. At S's objects -/

section S

open ZK60.Lib.SegmentRun.JPrivacy
open ZK60.Lib.SegmentRun.JPrivacy.Level1View
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge (JFullSaltedCoins)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2
open ZK60.Lib.SegmentRun.JHonest.SampleSJ

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
  (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
  (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfigS Hdr PB Θ R) (dBase : ShieldSample.Draws)
  {rJ : JJointFirstRung} {tJ : JJointTailChain} {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}

/-- **The OUT-C sample clause at rule `lrV2` holds at S's honest sample** (`dInstS`, `dSampleS`), at every start
transcript, with no premise beyond the run-shape and admissibility parameters. -/
theorem honestOutDetR_S (tok : shieldS0.Tok → ℕ) (v : ℕ) (hv : classifySpecP R tok = some v) (G : QB Lq → Dig)
    (cs : JFullSaltedCoins rJ tJ rB tB) (t0 : Tr) :
    HonestOutDetR lrV2 (dInstS Lq hL20 R cfg tok v G cs) t0
      (dSampleS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs) := by
  unfold dSampleS
  exact honestOutDetR_fromAdmissible lrV2 _ _ _ _ _ tok _ _ t0 (HonestSampleData.dDraws_coins dBase cs).1

end S

/-! ## Non-vacuity -/

/-- Non-vacuity. Fixture: a slot index; premise: it is one of OUT-C's eight slots; conclusion: at every rule, instance,
sample and head the clause body at the rule-`lr` record is v1's (an equivalence through the swap: the records differ
in their opening-check fields), and (failure control) slot `8` is past the clause's range. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := ℕ
  premises n := n < 8
  honestAccepts n := ¬ (8 < 8) ∧ jOutcSel 8 = none ∧ n < 8 ∧
    ∀ (lr : LeafRule) (P : NativeWiring.ShieldInstance) (s : NativeWiring.NativeSample) (hd : EndpointSlotHead)
      (pairs : LivePairs) (census : Census),
      OutBodyQ P.H (outInstanceVR lr P).lay s hd pairs census (outInstanceVR lr P).bp
          (outInstanceVR lr P).bp.endpointLogN ((cfgAlgsRC lr P).outSlot s) ↔
        OutBodyQ P.H (outInstanceV P).lay s hd pairs census (outInstanceV P).bp
          (outInstanceV P).bp.endpointLogN ((cfgAlgs P).outSlot s)

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨(0 : ℕ), (show (0 : ℕ) < 8 by decide), by decide, by decide, (show (0 : ℕ) < 8 by decide),
    fun lr P s hd pairs census => outBodyQ_R_iff lr P s hd pairs census⟩

end ZK60.Lib.SegmentRun.JHonest.OutDetSJ
