/-
Order b4 (i) of the J8 lane record (FINDING 12 ruling (a)): **the OUT-C cover at any leaf rule** (twin of
`OutCoverGC.outc_cover_of_detOkG`).

At a reachable OUT-C state of the corrected plan (`RefusalFrameRJ.TraceReachableRC lr`) whose step
`planStepR lr (shieldPlanRC lr P) .outC` refuses, a site of the rule-`lr` OUT-C family `OutCollRJ.outSiteCR` fires.
* `emitJOutR_refuses_of_ready`: the rule-`lr` OUT-C emitter refuses only in the local endpoint, the shape check, the
  attachment or the writer at `packOutR lr` (twin of `OwnedSlotRefusal.emitJOut_refuses_of_ready`);
* `out_ownedOk_coverR`: the slot readback, opening and input-claim refusals after an accepting owned slot loop
  (twin of `OutCoverGC.out_ownedOk_coverG`, through `OutOpenRJ.out_openM_A_H_coverR` and `OutCollRJ.outColl_coverR`);
* **`outc_cover_of_detOkR`**: premises `StateReady`, `TraceReachableRC lr`, the OUT-C sample clause
  `OutDetSJ.HonestOutDetR lr` (holds at S: `honestOutDetR_S`), the OUT-C data fields `OutOpenRJ.HonestOutDataR lr`
  (holds at S: `honestOutDataR_S`), `JointCoinsOk s` (holds at S: `SampleSJ.dSampleS_jointCoins`), the census truth AT
  THIS STATE `CensusTrueJ s st.joint.census` (holds at S: `ClaimsRJ.censusTrue_dSampleS`), and the joint tower coins
  of `s` (hold at S: `OutAttachRJ.dSampleS_jointTowerCoins`). The tower input is discharged
  (`TowerOkR.towerOkJK_holdsR`), the sealed source comes from reachability (`OutAttachRJ.outc_source_of_reachableR`).
No honest opening goes through `checkOpening`. Site family, counts and `kPer` bounds are v1's (`OutCollRJ`); the
completeness constant (`≤ 2^-40`) is unchanged.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at every rule and instance the rule-`lr` OUT-C record has eight slots
and the rule-`lr` record's public writer facts; failure control: the plan has no step after OUT-C (`.done` refuses).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.OutAttachRJ
import ZK60Formal.Lib.SegmentRun.JHonest.OutCollRJ
import ZK60Formal.Lib.SegmentRun.JHonest.OutSlotCoverRJ

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000

namespace ZK60.Lib.SegmentRun.JHonest.OutCoverGCRJ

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
open ZK60.Lib.SegmentRun.JHonest.RunReadyInv
open ZK60.Lib.SegmentRun.JHonest.OwnedSlotRefusal
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28Base
open ZK60.Lib.SegmentRun.JHonest.CommitTotal (JointCoinsOk)
open ZK60.Lib.SegmentRun.JHonest.JointLoopTrueJ (CensusTrueJ)
open ZK60.Lib.SegmentRun.JHonest.HonestTowerInputK (TowerCoinsOk jointCfgJ)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleProver (packOutR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRun (planStepR emitJOutR writeJOutFrameR attachVerifiedR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRunC (shieldPlanRC)
open ZK60.Lib.SegmentRun.JHonest.RefusalFrameRJ (TraceReachableRC)
open ZK60.Lib.SegmentRun.JHonest.TraceStateRJ (traceStateAtRC cfgAlgsRC outInstanceVR
  traceStateAtRC_of_traceReachable)
open ZK60.Lib.SegmentRun.JHonest.OutSitesRJ
open ZK60.Lib.SegmentRun.JHonest.OutCoverHelpRJ
open ZK60.Lib.SegmentRun.JHonest.OutSlotCoverRJ
open ZK60.Lib.SegmentRun.JHonest.OutOpenRJ
open ZK60.Lib.SegmentRun.JHonest.OutCollRJ
open ZK60.Lib.SegmentRun.JHonest.OutDetSJ (HonestOutDetR OutBodyQ)
open ZK60.Lib.SegmentRun.JHonest.OutAttachRJ
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)

variable (lr : LeafRule)

private noncomputable instance instFintypeFp : Fintype Fp :=
  Fintype.ofEquiv UInt64 ⟨Fp.mk, Fp.v, fun ⟨_⟩ => rfl, fun _ => rfl⟩

private noncomputable instance instFintypeFp2 : Fintype Fp2 :=
  Fintype.ofEquiv (Fp × Fp) ⟨fun p => ⟨p.1, p.2⟩, fun a => (a.c0, a.c1), fun ⟨_, _⟩ => rfl, fun ⟨_, _⟩ => rfl⟩

/-! ## 1. The rule-`lr` OUT-C emitter's refusals -/

/-- **Exact refusal decomposition of `LeafRuleRun.emitJOutR lr`** at a ready `.outC` state (twin of
`OwnedSlotRefusal.emitJOut_refuses_of_ready`). -/
theorem emitJOutR_refuses_of_ready {Source : Type} (H : HIn → Dig) (tag : MTag) (g : StageGeom)
    (attach : Source → List ZK60.B6b.TowerExec.SiteJ → Tr → Option (List UInt8 × Tr))
    (prove : Bookends.LocalEndpoint Source)
    (prep : PreparedPairSource) (fill : Fin pairFillerCount → Fp) (t0 : Tr)
    (st : WireRun.RunState Source) (hr : StateReady prep fill t0 .outC st)
    (hLocalInv : ∀ seg pairs claims ending, prove st = .ok (seg, pairs, claims, ending) →
      pairs.next = sites ∧ claims.length = sites ∧ CensusInv claims)
    (e : String)
    (h : emitJOutR lr H tag g OutWire.shield3bOutJointGeo WideExec.projectWide attach prove st = .error e) :
    (∃ e1, prove st = .error e1)
    ∨ ∃ seg pairs claims ending,
        prove st = .ok (seg, pairs, claims, ending) ∧
        ((∃ e2, InWire.validateStageWireShape g seg = .error e2)
          ∨ attach st.owner.sourceSeal.source (claims.map WideExec.projectSite) ending = none
          ∨ ∃ proof afterTower,
              attach st.owner.sourceSeal.source (claims.map WideExec.projectSite) ending = some (proof, afterTower) ∧
              OutWire.encodeInstalledJOut g OutWire.shield3bOutJointGeo (packOutR lr H tag g)
                seg proof st.binding (posTag H st.transcript) (posTag H afterTower) = .error e) := by
  unfold emitJOutR at h
  cases hp : prove st with
  | error e1 => exact Or.inl ⟨e1, rfl⟩
  | ok res =>
    rcases res with ⟨seg, pairs, claims, ending⟩
    rw [hp] at h
    dsimp only [Bind.bind, Except.bind] at h
    refine Or.inr ⟨seg, pairs, claims, ending, rfl, ?_⟩
    obtain ⟨hpn, hcl, hcinv⟩ := hLocalInv seg pairs claims ending hp
    obtain ⟨hfinC, hprojW⟩ := finishCensus_and_projectWide_total pairs claims hpn hcl hcinv
    have hchk : ¬ (st.cursor ≠ .outC ∨ st.root ≠ some st.owner.sourceSeal.root) := by
      push Not
      exact ⟨hr.cursor, by simpa using hr.root⟩
    unfold writeJOutFrameR at h
    rw [ite_eq_right hchk] at h
    cases hv : InWire.validateStageWireShape g seg with
    | error e2 => exact Or.inl ⟨e2, rfl⟩
    | ok u =>
      rw [hv] at h
      dsimp only [Bind.bind, Except.bind] at h
      have hfinEq : Bookends.finishJoint WideExec.projectWide attach st.owner.sourceSeal.source
          pairs claims ending =
          (attach st.owner.sourceSeal.source (claims.map WideExec.projectSite) ending).map
            (fun pr => ⟨ending, claims, claims.map WideExec.projectSite, pr.1, pr.2⟩) := by
        unfold Bookends.finishJoint
        rw [hfinC]
        dsimp only [Bind.bind, Option.bind]
        rw [hprojW]
        dsimp only [Bind.bind, Option.bind]
        cases attach st.owner.sourceSeal.source (claims.map WideExec.projectSite) ending <;> rfl
      rw [hfinEq] at h
      cases hatt : attach st.owner.sourceSeal.source (claims.map WideExec.projectSite) ending with
      | none => exact Or.inr (Or.inl rfl)
      | some pa =>
        rcases pa with ⟨proof, afterTower⟩
        rw [hatt] at h
        dsimp only [Option.map_some, Bind.bind, Except.bind] at h
        cases henc : OutWire.encodeInstalledJOut g OutWire.shield3bOutJointGeo (packOutR lr H tag g)
            seg proof st.binding (posTag H st.transcript) (posTag H afterTower) with
        | error e3 =>
          rw [henc] at h
          have heq : e3 = e := Except.error.inj h
          rw [← heq]
          exact Or.inr (Or.inr ⟨proof, afterTower, rfl, henc⟩)
        | ok frame =>
          rw [henc] at h
          cases h

/-! ## 2. After an accepting owned slot loop -/

theorem out_ownedOk_coverR (P : NativeWiring.ShieldInstance) (t0 : Tr)
    (s : NativeWiring.NativeSample) (st : WireRun.RunState ProverTower.Committed)
    (hr : StateReady s.prepared s.unusedJoint t0 .outC st)
    (htrace : traceStateAtRC lr P s t0 .outC = some st)
    (hData : HonestOutDataR lr P s) (hDetR : HonestOutDetR lr P t0 s)
    (hgood : outcAlphaBad (jOutcSlotHead P.H (outInstanceVR lr P) ((cfgAlgsRC lr P).outRoots s)
      st.transcript).draws = false)
    (slots : List SlotProof) (r1 : OwnedSchedule.SlotCursor)
    (hOwnedOk : OwnedSchedule.ownedOutcSlots P.H (outInstanceVR lr P) ((cfgAlgsRC lr P).outRoots s)
        ((cfgAlgsRC lr P).outSlot s) st.owner.sourceSeal.prepared st.owner.pairs st.joint.census st.transcript =
          .ok (slots, r1))
    (hSlotsErr :
      (∃ e, jOutcSlots P.H (outInstanceVR lr P)
          ((jOutcSlotHead P.H (outInstanceVR lr P) ((cfgAlgsRC lr P).outRoots s) st.transcript).slotCore slots)
          ((outInstanceVR lr P).frame P.H st.transcript) = .error e) ∨
      ∃ native,
        jOutcSlots P.H (outInstanceVR lr P)
          ((jOutcSlotHead P.H (outInstanceVR lr P) ((cfgAlgsRC lr P).outRoots s) st.transcript).slotCore slots)
          ((outInstanceVR lr P).frame P.H st.transcript) = .ok native ∧
        ((∃ e, OwnedEndpoints.readSlots r1 native.2 = .error e) ∨
         ∃ r1', OwnedEndpoints.readSlots r1 native.2 = .ok r1' ∧
           ((OpenMAHRefuses ((cfgAlgsRC lr P).outOpen s) ((outInstanceVR lr P).checkOpening P.H)
              ((outInstanceVR lr P).maskVerify P.H) ((outInstanceVR lr P).pcsVerify P.H)
              (jOutcSlotHead P.H (outInstanceVR lr P) ((cfgAlgsRC lr P).outRoots s) st.transcript)
              (outInstanceVR lr P).lay.nFunctionals true (outInstanceVR lr P).lay.logupSumClaim r1') ∨
            r1'.acc.claims.inp.isEmpty = false))) :
    ∃ kind idx, extractorFires P (outSiteCR lr P t0 kind idx) s := by
  have hkeySt : st.transcript.key = t0.key := hr.keyed
  have hAg : st.owner.pairs.agrees s.prepared := hr.pairsAgrees
  have hExp : st.owner.pairs.next = expectedPairs .outC := hr.pairsCount
  have hLen : st.owner.pairs.next = st.joint.census.length := hr.censusLen
  have hInv : CensusInv st.joint.census := hr.censusInv
  have hSrcEq : st.owner.sourceSeal.prepared = s.prepared := hr.prepared
  set vo := outInstanceVR lr P
  set head := jOutcSlotHead P.H vo ((cfgAlgsRC lr P).outRoots s) st.transcript
  set bga := OutcV.bga head.draws
  set cur0 := OwnedSchedule.slotStart head st.owner.pairs st.joint.census
  have hDet := hDetR st.transcript st.owner.pairs st.joint.census hkeySt hAg hExp hLen hInv hgood
  unfold OutBodyQ at hDet
  rcases hDet with ⟨hdDeg, hLoopArith, hCursorDet, hPostDet⟩
  have hbadFalse : outcAlphaBad head.draws = false := hgood
  have hloopOk : OwnedSchedule.proveLoop P.H vo.bp (fun _ => vo.bp.endpointLogN) jOutcSel ((cfgAlgsRC lr P).outSlot s)
      s.prepared .outC bga.1 bga.2.1 bga.2.2 8 0 cur0 = .ok (slots, r1) := by
    unfold OwnedSchedule.ownedOutcSlots at hOwnedOk; dsimp only at hOwnedOk
    rw [hbadFalse] at hOwnedOk
    simp only [Bool.false_eq_true, ↓reduceIte, hSrcEq] at hOwnedOk
    exact hOwnedOk
  have hcur1 : proveSlotCursor P.H vo.bp (fun _ => vo.bp.endpointLogN) jOutcSel ((cfgAlgsRC lr P).outSlot s)
      s.prepared .outC bga.1 bga.2.1 bga.2.2 8 0 cur0 = some r1 :=
    proveSlotCursor_complete_eq P.H vo.bp (fun _ => vo.bp.endpointLogN) jOutcSel ((cfgAlgsRC lr P).outSlot s)
      s.prepared .outC bga.1 bga.2.1 bga.2.2 8 0 cur0 r1 slots hloopOk
  obtain ⟨hfsLen, hmTrue, hclA, hclH, haLen, hhLen, hInpNil, hOutNil,
      ⟨gA, haudA, hgrpA, hglA, hsumA⟩, ⟨gH, haudH, hgrpH, hglH, hsumH⟩⟩ := hPostDet slots r1 hloopOk
  rcases hglA with hglA | hcollA
  swap
  · exact outColl_coverR lr P t0 s st htrace r1 hcur1 (Or.inl hcollA)
  rcases hglH with hglH | hcollH
  swap
  · exact outColl_coverR lr P t0 s st htrace r1 hcur1 (Or.inr hcollH)
  refine outFiresCR lr P t0 s ?_
  have hjOutOk : jOutcSlots P.H vo (head.slotCore slots) (vo.frame P.H st.transcript) =
      .ok (head.draws, r1.recs, r1.acc, r1.emitted, r1.tr) := by
    have hrb := OwnedSchedule.proveLoop_readback P.H vo.bp (fun _ => vo.bp.endpointLogN) jOutcSel
      ((cfgAlgsRC lr P).outSlot s) s.prepared .outC bga.1 bga.2.1 bga.2.2 shdP_U shdP_hU
      (fun i hi => hdDeg i (by rw [OutSwapRJ.outQR_slotsLen lr P] at hi; exact hi)) 8 0 cur0 slots r1
      (by rw [OutSwapRJ.outQR_slotsLen lr P]) hLoopArith hloopOk
    dsimp only [cur0, OwnedSchedule.slotStart] at hrb
    change (match jStSlotsLoop P.H vo.bp (fun _ => vo.bp.endpointLogN) jOutcSel
        bga.1 bga.2.1 bga.2.2 [] 0 slots {} [] head.beforeSlots with
      | .ok out => Except.ok (head.draws, out)
      | .error e => Except.error e) = .ok (head.draws, r1.recs, r1.acc, r1.emitted, r1.tr)
    rw [hrb]
  have hReadOk : OwnedEndpoints.readSlots r1 (r1.recs, r1.acc, r1.emitted, r1.tr) = .ok r1 := by
    simp [OwnedEndpoints.readSlots]
  rcases hSlotsErr with ⟨e1', hjErr⟩ | ⟨native, hjEq, hNatRest⟩
  · rw [hjOutOk] at hjErr; cases hjErr
  · rw [hjOutOk] at hjEq
    have hnEq := Except.ok.inj hjEq
    rw [← hnEq] at hNatRest
    rcases hNatRest with ⟨e2', hRdErr⟩ | ⟨r1', hRdEq, hrefMAH | hBadInp⟩
    · rw [hReadOk] at hRdErr; cases hRdErr
    · rw [hReadOk] at hRdEq
      have hr1Eq := Except.ok.inj hRdEq
      rw [← hr1Eq] at hrefMAH
      exact out_openM_A_H_coverR lr P t0 s hData st htrace hSrcEq r1 hcur1 hfsLen hmTrue hclA hclH haLen hhLen
        hOutNil gA gH haudA hgrpA hglA hsumA haudH hgrpH hglH hsumH hrefMAH
    · rw [hReadOk] at hRdEq
      have hr1Eq := Except.ok.inj hRdEq
      rw [← hr1Eq] at hBadInp
      rw [hInpNil] at hBadInp; cases hBadInp

/-! ## 3. The OUT-C cover at rule `lr` -/

/-- **The OUT-C cover at any leaf rule**: at a reachable OUT-C state of the corrected plan whose step refuses, a site
of `OutCollRJ.outSiteCR lr` fires. Every sample premise is either a sample fact or pinned to THIS state. -/
theorem outc_cover_of_detOkR (P : NativeWiring.ShieldInstance) (t0 : Tr)
    (s : NativeWiring.NativeSample) (st : WireRun.RunState ProverTower.Committed)
    (hr : StateReady s.prepared s.unusedJoint t0 .outC st) (htr : TraceReachableRC lr P s t0 .outC st)
    (hData : HonestOutDataR lr P s) (hDetR : HonestOutDetR lr P t0 s)
    (hJC : JointCoinsOk s) (hCT : CensusTrueJ s st.joint.census)
    (hCoins : TowerCoinsOk (jointCfgJ P).geo.src (jointCfgJ P).geo.later s.joint.switch)
    (hstep : planStepR lr (shieldPlanRC lr P) .outC s st = .error ()) :
    ∃ kind idx, extractorFires P (outSiteCR lr P t0 kind idx) s := by
  have htrace : traceStateAtRC lr P s t0 .outC = some st := traceStateAtRC_of_traceReachable lr (by simp) htr
  change Except.mapError (fun _ => ()) (Except.map (fun out => (out.state, out.frame))
      (emitJOutR lr P.H P.stageTag (OutWire.jOutStageGeom (outInstanceVR lr P).pub (outInstanceVR lr P).geo.bLogN
          (outInstanceVR lr P).blk)
        OutWire.shield3bOutJointGeo WideExec.projectWide
        (attachVerifiedR lr (cfgAlgsRC lr P) P.H P.towerTags P.jointKey 21 s)
        (OwnedEndpoints.outc P.H (outInstanceVR lr P) ((cfgAlgsRC lr P).outRoots s) ((cfgAlgsRC lr P).outOpen s)
          ((cfgAlgsRC lr P).outSlot s)) st)) = .error () at hstep
  cases hemit : emitJOutR lr P.H P.stageTag
      (OutWire.jOutStageGeom (outInstanceVR lr P).pub (outInstanceVR lr P).geo.bLogN (outInstanceVR lr P).blk)
      OutWire.shield3bOutJointGeo WideExec.projectWide
      (attachVerifiedR lr (cfgAlgsRC lr P) P.H P.towerTags P.jointKey 21 s)
      (OwnedEndpoints.outc P.H (outInstanceVR lr P) ((cfgAlgsRC lr P).outRoots s) ((cfgAlgsRC lr P).outOpen s)
        ((cfgAlgsRC lr P).outSlot s)) st with
  | ok _ => rw [hemit] at hstep; cases hstep
  | error eEmit =>
    have hSrcEq : st.owner.sourceSeal.prepared = s.prepared := hr.prepared
    rcases emitJOutR_refuses_of_ready lr P.H P.stageTag
        (OutWire.jOutStageGeom (outInstanceVR lr P).pub (outInstanceVR lr P).geo.bLogN (outInstanceVR lr P).blk)
        (attachVerifiedR lr (cfgAlgsRC lr P) P.H P.towerTags P.jointKey 21 s) _
        s.prepared s.unusedJoint t0 st hr (out_localInvR lr P t0 s st hr) eEmit hemit with
        ⟨e1, hOutErr⟩ | ⟨seg, pairs, claims, ending, hOutOk, hWireRest⟩
    · rcases InstalledCover28.ownedEndpoints_outc_refuses P.H (outInstanceVR lr P) ((cfgAlgsRC lr P).outRoots s)
          ((cfgAlgsRC lr P).outOpen s) ((cfgAlgsRC lr P).outSlot s) st e1 hOutErr with
          hbad | hloopErr | ⟨slots, r1, hOwnedOk, hSlotsErr⟩
      · exact outFiresCR lr P t0 s (out_alphaBad_coverR lr P t0 s st htrace hbad)
      · have hns : (outInstanceVR lr P).lay.ns = 8 := rfl
        rw [hSrcEq, hns] at hloopErr
        cases hgb : outcAlphaBad
            (jOutcSlotHead P.H (outInstanceVR lr P) ((cfgAlgsRC lr P).outRoots s) st.transcript).draws with
        | true => exact outFiresCR lr P t0 s (out_alphaBad_coverR lr P t0 s st htrace hgb)
        | false => exact outFiresCR lr P t0 s (out_loopErr_coverR lr P t0 s st hr htrace hDetR hgb hloopErr)
      · cases hgb : outcAlphaBad
            (jOutcSlotHead P.H (outInstanceVR lr P) ((cfgAlgsRC lr P).outRoots s) st.transcript).draws with
        | true => exact outFiresCR lr P t0 s (out_alphaBad_coverR lr P t0 s st htrace hgb)
        | false => exact out_ownedOk_coverR lr P t0 s st hr htrace hData hDetR hgb slots r1 hOwnedOk hSlotsErr
    · obtain ⟨hVal, proof, afterTower, bytes, hAttOk, hEncOk⟩ :=
        out_outOk_extractR lr P t0 s st hr hData hJC hCT hCoins (outc_source_of_reachableR lr P s t0 htr)
          seg pairs claims ending hOutOk
      rcases hWireRest with ⟨e2, hValErr⟩ | hAttNone | ⟨proof', afterTower', hAttOk', hEncErr⟩
      · rw [hVal] at hValErr; cases hValErr
      · rw [hAttOk] at hAttNone; cases hAttNone
      · rw [hAttOk] at hAttOk'
        have hpa := Option.some.inj hAttOk'
        have hp' := congrArg Prod.fst hpa
        have ha' := congrArg Prod.snd hpa
        subst hp'; subst ha'
        rw [hEncOk] at hEncErr; cases hEncErr

/-! ## Non-vacuity -/

/-- Non-vacuity. Fixture: a cursor; premise: it is `.done`; conclusion: at every rule and instance the rule-`lr` OUT-C
record has eight slots and carries the writer's group bounds (premises of the writer branch), and (failure control)
the corrected plan refuses a step at the fixture cursor at every sample and state. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Cursor
  premises c := c = .done
  honestAccepts c := (∀ (lr : LeafRule) (P : NativeWiring.ShieldInstance),
      (outInstanceVR lr P).bp.geom.slots.length = 8 ∧ OutRetainedHonest.OutBoundsOk (outInstanceVR lr P)) ∧
    ∀ (lr : LeafRule) (P : NativeWiring.ShieldInstance) (s : NativeWiring.NativeSample)
      (st : WireRun.RunState ProverTower.Committed), planStepR lr (shieldPlanRC lr P) c s st = .error ()

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨.done, rfl, fun lr P => ⟨OutSwapRJ.outQR_slotsLen lr P, outVR_bounds lr P⟩, fun _ _ _ _ => rfl⟩

end ZK60.Lib.SegmentRun.JHonest.OutCoverGCRJ
