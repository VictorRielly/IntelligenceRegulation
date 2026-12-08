/-
Order b4 (h) of the J8 lane record (FINDING 12 ruling (a)): **the OUT-C attachment at any leaf rule** (twins of
`OutCoverGC.outc_source_of_reachableG`, `outc_ending_keyedG`, `out_outOk_extractG`, `RunInvariants.step_keeps`,
`OutEncodeHonest.attach_iff_produce` and `SampledCoinsJ.dSample_jointTowerCoins`).

1. **`planStepR_keeps`**: a returning rule-`lr` plan step keeps the binding and the sealed source (any plan).
2. **`outc_source_of_reachableR`**: at every state reachable along `shieldPlanRC lr P` the sealed source is the
   rule-`lr` joint commitment `jointCommitR lr` of the sealed filled planes.
3. `attach_iff_produceR`: at the rule-`lr` algorithms the attachment is the producer's own rule-`lr` joint tower
   (`QLAttach.attachVerifiedR_algR`); `outVR_facts`, `outVR_bounds`: the OUT-C public facts at the rule-`lr` record
   (one-sided normal-form field lemmas of `OutSwapRJ`, no cross-record defeq); `outc_ending_keyedR`.
4. **`out_outOk_extractR`**: what the rule-`lr` `outc` returned passes the shape check, is attached (the rule-`lr`
   joint tower, through `TowerOkR.towerOkJK_holdsR`'s joint clause, with `ClaimsRJ.jointClaims_ofR`) and is accepted
   by the writer at `packOutR lr`. Premises at the call site: `StateReady`, `OutOpenRJ.HonestOutDataR lr` (holds at S),
   `JointCoinsOk s` (holds at S), `CensusTrueJ s st.joint.census` at THIS state (holds at every reachable state of S:
   `ClaimsRJ.censusTrue_dSampleS`), the joint tower coins of `s` (hold at S: `dSampleS_jointTowerCoins`), and the
   sealed-source equation at THIS state (`outc_source_of_reachableR`).
5. **`dSampleS_jointTowerCoins`**: the joint tower coins of S's sample `SampleSJ.dSampleS` are shaped, no premise.

No honest opening goes through `checkOpening`. Completeness constant unchanged (perfect completeness of the towers).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at every rule and instance the rule-`lr` OUT-C record carries the
writer's public facts and group bounds; failure control: the zero-denominator OUT-C geometry gate refuses a geometry
with an index other than the OUT-C one.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.OutEncodeRJ
import ZK60Formal.Lib.SegmentRun.JHonest.OutOpenRJ
import ZK60Formal.Lib.SegmentRun.JHonest.ClaimsRJ
import ZK60Formal.Lib.SegmentRun.JHonest.StepReadyRJ
import ZK60Formal.Lib.SegmentRun.JHonest.SampledCoinsJ
import ZK60Formal.Lib.SegmentRun.JHonest.JStagePublicFacts

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000

namespace ZK60.Lib.SegmentRun.JHonest.OutAttachRJ

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.Circuit
open ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.ProtocolClassify
open JRunInterface (Cursor Frame State)
open ZK60.Lib.SegmentRun
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.WriterShape (TableOk DimOf)
open ZK60.Lib.SegmentRun.JHonest.RunReadyInv (StateReady)
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28Base (outInstanceV)
open ZK60.Lib.SegmentRun.JHonest.CommitTotal (JointCoinsOk)
open ZK60.Lib.SegmentRun.JHonest.JointLoopTrueJ (CensusTrueJ)
open ZK60.Lib.SegmentRun.JHonest.HonestTowerInputK (TowerCoinsOk jointCfgJ)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleProver (packOutR produceJointTowerR jointCommitR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRun (planStepR emitJInR emitBlockR emitJOutR attachVerifiedR
  algorithmsR shieldConfigR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRunC (shieldPlanRC)
open ZK60.Lib.SegmentRun.JHonest.RefusalFrameRJ (TraceReachableRC startOfRC)
open ZK60.Lib.SegmentRun.JHonest.TraceStateRJ (cfgAlgsRC outInstanceVR)
open ZK60.Lib.SegmentRun.JHonest.OutOpenRJ (HonestOutDataR)
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)
open private outc_local_props from ZK60Formal.Lib.SegmentRun.JHonest.RunReadyInv
open private outc_ok_inv from ZK60Formal.Lib.SegmentRun.JHonest.InstalledCover28OutC

variable (lr : LeafRule)

/-! ## 1. A rule-`lr` step keeps the sealed source -/

/-- **A returning rule-`lr` plan step keeps the binding and the sealed source** (twin of
`RunInvariants.step_keeps`; any plan). -/
theorem planStepR_keeps {Ω Source Wide : Type} (P : WireRun.Plan Ω Source Wide) (c : Cursor) (ω : Ω)
    (s s' : WireRun.RunState Source) (f : Frame) (h : planStepR lr P c ω s = .ok (s', f)) :
    s'.binding = s.binding ∧ s'.owner.sourceSeal = s.owner.sourceSeal := by
  cases c with
  | inC =>
    have h1 := RunInvariants.mapError_ok _ _ _ h
    unfold emitJInR at h1
    simp only [ZK60.ProtocolClassify.ex_bind_ok_iff] at h1
    obtain ⟨opened, hEnter, ⟨seg, pairs, claims, ending⟩, -, raw, -, heq⟩ := h1
    obtain ⟨-, -, -, hBind, hOwn, -⟩ := Bookends.enterJIn_cuts _ _ s opened hEnter
    simp only [Except.ok.injEq, Prod.mk.injEq] at heq
    obtain ⟨hst', -⟩ := heq
    have hStEq : s' = ⟨Cursor.inC.next, ending, opened.state.binding, opened.state.root,
        ⟨pairs.next, claims⟩, ⟨opened.state.owner.sourceSeal, pairs⟩⟩ := hst'.symm
    rw [hStEq]
    refine ⟨hBind, ?_⟩
    show opened.state.owner.sourceSeal = s.owner.sourceSeal
    rw [hOwn]
  | block k =>
    have h1 := RunInvariants.mapError_ok _ _ _ h
    dsimp only at h1
    unfold emitBlockR at h1
    split at h1
    · cases h1
    · simp only [ZK60.ProtocolClassify.ex_bind_ok_iff] at h1
      obtain ⟨⟨fr, ps, cs, ending⟩, -, raw, -, hEq⟩ := h1
      simp only [Except.ok.injEq, Prod.mk.injEq] at hEq
      obtain ⟨hst', -⟩ := hEq
      rw [← hst']
      exact ⟨rfl, rfl⟩
  | outC =>
    have h1 := RunInvariants.mapError_ok _ _ _ h
    obtain ⟨out, hOut, hEq⟩ := RunInvariants.exMap_ok _ _ _ h1
    simp only [Prod.mk.injEq] at hEq
    obtain ⟨hst', -⟩ := hEq
    obtain ⟨seg, pairs, claims, afterEp, -, hWrite⟩ := StepReadyRJ.emitJOutR_local lr _ _ _ _ _ _ _ s out hOut
    obtain ⟨-, -, -, hSeal, -, -, hBind, -⟩ :=
      StepReadyRJ.writeJOutFrameR_cuts lr _ _ _ _ _ _ s seg pairs claims afterEp out hWrite
    rw [← hst']
    exact ⟨hBind, hSeal⟩
  | done => simp [planStepR, Except.mapError] at h

/-- **The sealed source is the rule-`lr` joint commitment of the sealed filled planes** at every reachable state of
the corrected plan (twin of `OutCoverGC.outc_source_of_reachableG`). -/
theorem outc_source_of_reachableR (P : NativeWiring.ShieldInstance) (s : NativeWiring.NativeSample) (t0 : Tr)
    {c : Cursor} {st : WireRun.RunState ProverTower.Committed} (h : TraceReachableRC lr P s t0 c st) :
    jointCommitR lr P.H P.towerTags P.jointKey 21 s.joint (s.prepared.filled s.unusedJoint) =
      some st.owner.sourceSeal.source := by
  induction h with
  | @start st0 hst0 =>
    unfold startOfRC InstalledProducer.start InstalledProducer.startWithCommit at hst0
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hst0
    obtain ⟨sealed, hseal, heq⟩ := hst0
    simp only [Option.some.injEq] at heq
    subst heq
    obtain ⟨hc, -, -⟩ := Bookends.sealJSource_reads_filled _ s.prepared s.unusedJoint sealed hseal
    obtain ⟨src, hsrc, hpair⟩ := Option.map_eq_some_iff.mp hc
    have hs : src = sealed.source := (Prod.mk.inj hpair).1
    subst hs
    exact hsrc
  | step _ _ _ hstep ih =>
    obtain ⟨-, hO⟩ := planStepR_keeps lr _ _ _ _ _ _ hstep
    rw [hO]
    exact ih

/-! ## 2. The attachment, the public facts and the keyed ending at rule `lr` -/

/-- **At the rule-`lr` algorithms the attachment is the producer's own rule-`lr` joint tower** (twin of
`OutEncodeHonest.attach_iff_produce`). -/
theorem attach_iff_produceR (P : NativeWiring.ShieldInstance) (s : NativeWiring.NativeSample)
    (src : ProverTower.Committed) (w : List ZK60.B6b.TowerExec.SiteJ) (t : Tr) (out : List UInt8 × Tr) :
    attachVerifiedR lr (cfgAlgsRC lr P) P.H P.towerTags P.jointKey 21 s src w t = some out ↔
      produceJointTowerR lr P.H P.towerTags (jointCfgJ P) src w t s.joint.switch = some out := by
  have h := ZK60.Lib.SegmentRun.JPrivacy.QLAttach.attachVerifiedR_algR shdP_U shdP_hbij lr (shieldConfigR lr P) s
    src w t
  exact ⟨fun ha => h.symm.trans ha, fun hp => h.trans hp⟩

/-- **OUT-C public facts at the rule-`lr` record** (twin of `JStagePublicFacts.outV_facts`). -/
theorem outVR_facts (P : NativeWiring.ShieldInstance) :
    DimOf (outInstanceVR lr P).pub.lt (outInstanceVR lr P).blk ∧
      (outInstanceVR lr P).lay.logN = (outInstanceVR lr P).pub.lt := by
  rw [OutSwapRJ.outVR_pub, OutSwapRJ.outVR_blk, OutSwapRJ.outVR_lay]
  exact JStagePublicFacts.outV_facts P

/-- **OUT-C group bounds at the rule-`lr` record** (twin of `JStagePublicFacts.outV_bounds`). -/
theorem outVR_bounds (P : NativeWiring.ShieldInstance) : OutRetainedHonest.OutBoundsOk (outInstanceVR lr P) := by
  unfold OutRetainedHonest.OutBoundsOk
  rw [OutSwapRJ.outVR_pub, OutSwapRJ.outVR_geo, OutSwapRJ.outVR_blk]
  exact JStagePublicFacts.outV_bounds P

/-- **The rule-`lr` OUT-C ending is keyed** (twin of `OutCoverGC.outc_ending_keyedG`). -/
theorem outc_ending_keyedR (P : NativeWiring.ShieldInstance) (t0 : Tr) (s : NativeWiring.NativeSample)
    (st : WireRun.RunState ProverTower.Committed) (hr : StateReady s.prepared s.unusedJoint t0 .outC st)
    (seg : StageSeg) (pairs : LivePairs) (claims : Census) (ending : Tr)
    (hOutOk : OwnedEndpoints.outc P.H (outInstanceVR lr P) ((cfgAlgsRC lr P).outRoots s)
        ((cfgAlgsRC lr P).outOpen s) ((cfgAlgsRC lr P).outSlot s) st = .ok (seg, pairs, claims, ending)) :
    ending.key.isSome = true := by
  have hAg0 : st.owner.pairs.agrees st.owner.sourceSeal.prepared := by
    rw [hr.prepared]; exact hr.pairsAgrees
  have hp := outc_local_props P.H (outInstanceVR lr P) ((cfgAlgsRC lr P).outRoots s) ((cfgAlgsRC lr P).outOpen s)
    ((cfgAlgsRC lr P).outSlot s)
    (fun r fs m t t' h => KeyRJ.maskFieldR_key lr P.H P.stageTag 8 r fs m t t' h)
    (fun cm r cl o t t' h => by
      cases cm <;> exact KeyRJ.pcsAtR_key lr P.H P.stageTag _ _ _ r _ cl o t t' h)
    st seg pairs claims ending hAg0 hr.censusLen hr.censusInv hOutOk
  rw [hp.2.2.2.2]
  exact hr.keySome

/-! ## 3. The OUT-C writer and attachment at the rule-`lr` producer's own values -/

/-- **What the rule-`lr` `outc` returned is shaped, attached and written** (twin of
`OutCoverGC.out_outOk_extractG`). Every premise is pinned to this state and sample. -/
theorem out_outOk_extractR (P : NativeWiring.ShieldInstance) (t0 : Tr)
    (s : NativeWiring.NativeSample) (st : WireRun.RunState ProverTower.Committed)
    (hr : StateReady s.prepared s.unusedJoint t0 .outC st) (hData : HonestOutDataR lr P s)
    (hJC : JointCoinsOk s) (hCT : CensusTrueJ s st.joint.census)
    (hCoins : TowerCoinsOk (jointCfgJ P).geo.src (jointCfgJ P).geo.later s.joint.switch)
    (hSrc : jointCommitR lr P.H P.towerTags P.jointKey 21 s.joint (s.prepared.filled s.unusedJoint) =
      some st.owner.sourceSeal.source)
    (seg : StageSeg) (pairs : LivePairs) (claims : Census) (ending : Tr)
    (hOutOk : OwnedEndpoints.outc P.H (outInstanceVR lr P) ((cfgAlgsRC lr P).outRoots s)
        ((cfgAlgsRC lr P).outOpen s) ((cfgAlgsRC lr P).outSlot s) st = .ok (seg, pairs, claims, ending)) :
    InWire.validateStageWireShape (OutWire.jOutStageGeom (outInstanceVR lr P).pub (outInstanceVR lr P).geo.bLogN
        (outInstanceVR lr P).blk) seg = .ok () ∧
      ∃ proof afterTower bytes,
        attachVerifiedR lr (cfgAlgsRC lr P) P.H P.towerTags P.jointKey 21 s
            st.owner.sourceSeal.source (List.map WideExec.projectSite claims) ending =
          some (proof, afterTower) ∧
        OutWire.encodeInstalledJOut (OutWire.jOutStageGeom (outInstanceVR lr P).pub
            (outInstanceVR lr P).geo.bLogN (outInstanceVR lr P).blk) OutWire.shield3bOutJointGeo
            (packOutR lr P.H P.stageTag
              (OutWire.jOutStageGeom (outInstanceVR lr P).pub (outInstanceVR lr P).geo.bLogN
                (outInstanceVR lr P).blk))
            seg proof st.binding (posTag P.H st.transcript) (posTag P.H afterTower) = .ok bytes := by
  have hSrcEq : st.owner.sourceSeal.prepared = s.prepared := hr.prepared
  obtain ⟨hblk, hlogN⟩ := outVR_facts lr P
  have hVal := OutEncodeRJ.outc_validate_okR lr P.H P.stageTag shdP_U shdP_hbij (outInstanceVR lr P) s.output
    ((cfgAlgsRC lr P).outSlot s) st seg pairs claims ending hData.hOutA hData.hOutH hData.hOutARows
    hData.hOutHRows hblk hlogN hOutOk
  have hKey := outc_ending_keyedR lr P t0 s st hr seg pairs claims ending hOutOk
  set vo := outInstanceVR lr P
  set head := jOutcSlotHead P.H vo ((cfgAlgsRC lr P).outRoots s) st.transcript
  set bga := OutcV.bga head.draws
  set cur0 := OwnedSchedule.slotStart head st.owner.pairs st.joint.census
  obtain ⟨slots, r1, _, r1', opened, hOw, _, _, _, _, hr1c, hSegEq, _, hCl, hEndEq⟩ :=
    outc_ok_inv P.H vo ((cfgAlgsRC lr P).outRoots s) ((cfgAlgsRC lr P).outOpen s) ((cfgAlgsRC lr P).outSlot s) st
      seg pairs claims ending hOutOk
  have hloopOk : OwnedSchedule.proveLoop P.H vo.bp (fun _ => vo.bp.endpointLogN) jOutcSel
      ((cfgAlgsRC lr P).outSlot s) s.prepared .outC bga.1 bga.2.1 bga.2.2 8 0 cur0 = .ok (slots, r1) := by
    unfold OwnedSchedule.ownedOutcSlots at hOw; dsimp only at hOw
    cases hba : outcAlphaBad head.draws
    · rw [hba] at hOw
      rw [ite_eq_right (by simp), hSrcEq, show vo.lay.ns = 8 from rfl] at hOw
      exact hOw
    · rw [hba] at hOw; rw [ite_eq_left (by simp)] at hOw; cases hOw
  have hClEq : claims = r1.census := by rw [hCl, hr1c]
  have hJ := (TowerOkR.towerOkJK_holdsR lr P t0 s).joint st.transcript st.owner.pairs st.joint.census hr.keyed
    hr.pairsAgrees hr.pairsCount hr.censusLen hr.censusInv
  have hF := (ClaimsRJ.jointClaims_ofR lr P t0 s hJC).jointClaims st.transcript st.owner.pairs st.joint.census
    hr.keyed hr.pairsAgrees hr.pairsCount hr.censusLen hr.censusInv hCT
  dsimp only at hJ hF
  obtain ⟨hWF, hTrue⟩ := hF slots r1 hloopOk st.owner.sourceSeal.source hSrc
  obtain ⟨⟨proof, afterTower⟩, hP⟩ :=
    hJ slots r1 hloopOk st.owner.sourceSeal.source hSrc hWF hTrue hCoins ending hKey
  rw [← hClEq] at hP
  have hAtt := (attach_iff_produceR lr P s st.owner.sourceSeal.source _ ending (proof, afterTower)).mpr hP
  obtain ⟨bytes, hEnc⟩ := OutEncodeRJ.outc_encode_ok_attachedR lr P.H P.stageTag shdP_U shdP_hbij vo s.output
    ((cfgAlgsRC lr P).outSlot s) st seg pairs claims ending P.towerTags P.jointKey 21 st.owner.sourceSeal.source
    _ s.joint.switch proof afterTower st.binding (posTag P.H st.transcript) (posTag P.H afterTower)
    hData.hOutA hData.hOutH hData.hOutARows hData.hOutHRows hblk hlogN (outVR_bounds lr P) hP hOutOk
  exact ⟨hVal, proof, afterTower, bytes, hAtt, hEnc⟩

/-! ## 4. The joint tower coins at S's sample -/

section S

open ZK60.RunShape ZK60.RunShape.Shield ZK60.RunShape.ShieldU1
open ZK60.Lib.SegmentRun.JPrivacy
open ZK60.Lib.SegmentRun.JPrivacy.Level1View
open ZK60.Lib.SegmentRun.JPrivacy.IdealL1DrawsBridge
open ZK60.Lib.SegmentRun.JPrivacy.IdealFullTowerDrawsBridge
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge (JFullSaltedCoins)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2
open ZK60.Lib.SegmentRun.JHonest.SampleSJ
open ZK60.Lib.SegmentRun.JHonest.SampledCoinsJ (towerCoinsOk_ideal)
open private fill_joint from ZK60Formal.Lib.SegmentRun.JPrivacy.IdealL1DrawsBridge

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
  (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
  (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfigS Hdr PB Θ R) (dBase : ShieldSample.Draws)
  {rJ : JJointFirstRung} {tJ : JJointTailChain} {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}

/-- **The joint tower coins of S's sample are shaped** (twin of `SampledCoinsJ.dSample_jointTowerCoins`; the v2 draws
install only the source pads, so the switch coins are the v1 installation's). -/
theorem dSampleS_jointTowerCoins (tok : shieldS0.Tok → ℕ) (v : ℕ) (hv : classifySpecP R tok = some v)
    (G : QB Lq → Dig) (cs : JFullSaltedCoins rJ tJ rB tB) :
    TowerCoinsOk (jointCfgJ (dInstS Lq hL20 R cfg tok v G cs)).geo.src
      (jointCfgJ (dInstS Lq hL20 R cfg tok v G cs)).geo.later
      (dSampleS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs).joint.switch := by
  have hsw : (dSampleS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs).joint.switch =
      idealTowerCoins _ (cs.1.1.2.1.2.2.1.2) tJ cs.1.1.2.1.2.2.2 := rfl
  have hg : (jointCfgJ (dInstS Lq hL20 R cfg tok v G cs)).geo = OutWire.shield3bOutJointGeo := rfl
  rw [hsw, hg]
  refine towerCoinsOk_ideal _ _ _ _ _ _ ?_ (by decide) (by decide) ?_ (by decide) (by decide) ?_ (by decide)
    (by decide) (by decide)
  · rw [fill_joint]; decide
  · rw [joint_w2_fl_eq]; decide
  · rw [joint_w3_fl_eq]; decide

end S

/-! ## Non-vacuity -/

/-- Non-vacuity. Fixture: an OUT-C stage geometry; premise: its index is not the OUT-C index; conclusion: at every rule
and instance the rule-`lr` OUT-C record carries the writer's public facts and group bounds (the public premises of
`out_outOk_extractR`), and (failure control) the OUT-C geometry gate refuses the fixture geometry. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := StageGeom
  premises g := g = ⟨ZK60.J.Blk.jMagic, ⟨[(0, 0, 1)], [1], 1, 1, 1, 0, 1, ⟨1, 1, 1, 0⟩, 0, 1, 0, 1, 0⟩,
    false, [], ZK60.J.segments, 0⟩
  honestAccepts g := (∀ (lr : LeafRule) (P : NativeWiring.ShieldInstance),
      OutRetainedHonest.OutBoundsOk (outInstanceVR lr P) ∧
      (outInstanceVR lr P).lay.logN = (outInstanceVR lr P).pub.lt) ∧
    OutWire.jOutWireGeomOk g = false

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨_, rfl, fun lr P => ⟨outVR_bounds lr P, (outVR_facts lr P).2⟩, by decide⟩

end ZK60.Lib.SegmentRun.JHonest.OutAttachRJ
