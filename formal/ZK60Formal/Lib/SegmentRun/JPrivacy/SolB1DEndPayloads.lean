/-
Complete original endpoint payloads from the existing retained endpoint and segment views.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.SolB1DFramePublic

set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 600000

namespace ZK60.Lib.SegmentRun.JPrivacy.SolB1DEndPayloads

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.HonestShield ZK60.HonestClassify ZK60.ProtocolClassify
open ZK60.J ZK60.J.Run ZK60.RunShape ZK60.RunShape.Shield ZK60.RunShape.ShieldU1
open ZK60.Circuit (GF)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.ShieldProtocolBridge (AdmissibleFor)
open ZK60.Lib.SegmentRun.JPrivacy.Level1View (JJointFirstRung JJointTailChain JBlkFirstRung JBlkTailChain)
open ZK60.Lib.SegmentRun.JPrivacy.NativeSourceAndTrace (JNativeL1Coins JNativeL1View)
open ZK60.Lib.SegmentRun.JPrivacy.CompleteNativeCoinsBridge (jInstalledEpSpec)
open ZK60.Lib.SegmentRun.JPrivacy.AstParams (astJointRung astJointTail astBlkRung astBlkTail astKs astQs astHostCoeffs)
open ZK60.Lib.SegmentRun.JPrivacy.B1RunProg (JAdmInput)
open ZK60.Lib.SegmentRun.JPrivacy.B1ShapeIndep (jAccepts)
open ZK60.Lib.SegmentRun.JHonest.SampleSJ (JConfigPinsS)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSAInst (BPartA)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDTowAt (towSideAt vJ)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2Asm (d2At d2At_pos inpAt inpCast incInp outInp blkInp hdOfAt pubOfV goodAt l2Fix)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2BlkG (blkSeg)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2Rd (segCs segRhos segBlk)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2TIn (epTot epRdOf)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2IncF (incFL1)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2OutF (outFL1)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2BlkH (blkFL1)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DProofValues (viewSlotProof programSlotProof program_proof_segment_view)

variable {Hdr PB Theta : Type} {L : ℕ} {hL : 2 ^ 20 ≤ L}
  {R : ClassifyRunPublicP shieldS0} {hR : ShieldU1Run R} {hW : ∀ b ∈ R.blks, b.pub.Valid}
  {hIn : R.inp.Valid} {hOut : R.out.Valid} {cfg : JDeployedConfigS Hdr PB Theta R} {dBase : ShieldSample.Draws}
  {rJ : JJointFirstRung} {tJ : JJointTailChain} {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
  (B : BPartA (Hdr:=Hdr) (PB:=PB) (Θ:=Theta) L hL R hR hW hIn hOut cfg dBase rJ tJ rB tB)
  (hdom : (startMsg cfg.domain).length ≤ L)
  (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ L) (hx0 : Nonempty (JAdmInput R))
  (hPins : JConfigPinsS R cfg) (W : Unit) (v : Fin (B.FM W).k → Dig)


open ZK60.Lib.SegmentRun.JPrivacy.SolB1DViewProofs (proofNativeCoins proofRetainedL1 proofCoins)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DTotalReaders (readerReference readerReference_views)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DPhaseValues (InputFacts OutputFacts)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DOpenProg (phaseDraws)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DAHData (inputSum outputSum)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DAHOpen (openA openH)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DTokenTotal (nativeEndpointsTotal nativeTokenTotal)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DTokenOpen (openToken tokenIndices)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DFixedDraws (fpVec)
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge (JFullSaltedCoins)
open ZK60.Lib.SegmentRun.JPrivacy.Level1View (JEndpointPcsView JEndpointPcsData)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DStageCuts (inputAMLen outputAMLen)
open ZK60.Lib.SegmentRun.JPrivacy.B1ShapeIndep (jInOpenBase jOutOpenBase)
open ZK60.Lib.SegmentRun.JPrivacy.B1RunProg (jInBase jOutBase)

variable (vd : ℕ) (ha : goodAt B hdom hsh hx0 W v) (hc : Nonempty (AdmissibleFor R vd))

/-- The EXISTING public reference, determined before any evaluated data or coins. -/
noncomputable abbrev payloadRef := readerReference hL R hR hW hIn hOut cfg hdom hsh dBase hx0 (vJ B W v) vd ha hc

include hPins in
/-- The input audit and row facts are DERIVED at the same public reference. -/
theorem payload_input_facts :
    InputFacts (phaseDraws (extend (vJ B W v)) jInOpenBase 4 3 41 3 4 76 4)
      (payloadRef B hdom hsh hx0 W v vd ha hc).inCur.acc.claims.a
      (payloadRef B hdom hsh hx0 W v vd ha hc).inCur.acc.claims.h := by
  obtain ⟨fi,_,_⟩ := readerReference_views hL R hR hW hIn hOut cfg hdom hsh dBase hx0 (vJ B W v) vd ha hc hPins.hV
  exact fi

include hPins in
/-- The output audit and row facts are derived at that SAME reference. -/
theorem payload_output_facts :
    OutputFacts (phaseDraws (extend (vJ B W v)) jOutOpenBase 8 29 76 16 10 38 5)
      (payloadRef B hdom hsh hx0 W v vd ha hc).outCur.acc.claims.a
      (payloadRef B hdom hsh hx0 W v vd ha hc).outCur.acc.claims.h := by
  obtain ⟨_,fo,_⟩ := readerReference_views hL R hR hW hIn hOut cfg hdom hsh dBase hx0 (vJ B W v) vd ha hc hPins.hV
  exact fo

/-- Pure complete original input A opening, at all original repeated samples. -/
noncomputable def inputAOf (ep : JEndpointPcsView jInstalledEpSpec astKs) : Block.OpeningZk :=
  let u := extend (vJ B W v)
  let r := payloadRef B hdom hsh hx0 W v vd ha hc
  openA (dA:=33) (gA:=3) (dH:=66) (gH:=3) (phaseDraws u jInOpenBase 4 3 41 3 4 76 4)
    r.inCur.acc.claims.a (payload_input_facts B hdom hsh hx0 hPins W v vd ha hc).auditA
    (levelsOfV u 14 (jInBase + 4)) ep.2.1

/-- Pure complete original input H opening, including the public sum claim. -/
noncomputable def inputHOf (ep : JEndpointPcsView jInstalledEpSpec astKs) : Block.OpeningZk :=
  let u := extend (vJ B W v)
  let r := payloadRef B hdom hsh hx0 W v vd ha hc
  let f := payload_input_facts B hdom hsh hx0 hPins W v vd ha hc
  openH (dA:=33) (gA:=3) (dH:=66) (gH:=3) (phaseDraws u jInOpenBase 4 3 41 3 4 76 4)
    (r.inCur.acc.claims.h ++ [inputSum]) f.lenH f.auditH (levelsOfV u 14 (jInBase + 4 + inputAMLen)) ep.2.1

/-- Pure complete original output A opening. -/
noncomputable def outputAOf (ep : JEndpointPcsView jInstalledEpSpec astKs) : Block.OpeningZk :=
  let u := extend (vJ B W v)
  let r := payloadRef B hdom hsh hx0 W v vd ha hc
  openA (dA:=16) (gA:=29) (dH:=16) (gH:=9) (phaseDraws u jOutOpenBase 8 29 76 16 10 38 5)
    r.outCur.acc.claims.a (payload_output_facts B hdom hsh hx0 hPins W v vd ha hc).auditA
    (levelsOfV u 14 jOutBase) ep.2.2

/-- Pure complete original output H opening. -/
noncomputable def outputHOf (ep : JEndpointPcsView jInstalledEpSpec astKs) : Block.OpeningZk :=
  let u := extend (vJ B W v)
  let r := payloadRef B hdom hsh hx0 W v vd ha hc
  let f := payload_output_facts B hdom hsh hx0 hPins W v vd ha hc
  openH (dA:=16) (gA:=29) (dH:=16) (gH:=9) (phaseDraws u jOutOpenBase 8 29 76 16 10 38 5)
    (r.outCur.acc.claims.h ++ [outputSum]) f.lenH f.auditH (levelsOfV u 14 (jOutBase + outputAMLen)) ep.2.2

/-- The complete original token opening from the SAME retained TE view. -/
noncomputable def tokenOf (ep : JEndpointPcsView jInstalledEpSpec astKs) : Block.OpeningZk :=
  let u := extend (vJ B W v)
  let N := nativeTokenTotal hL R hR hW hIn hOut cfg hdom hsh dBase rJ tJ rB tB (vJ B W v) vd
  openToken (tokenIndices u (jInOpenBase + 338 + 9)) N.form.tokenZClaim
    (fpVec u (jInOpenBase + 338) 1) (levelsOfV u 11 0) ep.1

/-- Canonical DPartA tower transport leaves the ORIGINAL endpoint coins unchanged. -/
theorem payload_endpoint_coins (cs : JFullSaltedCoins rJ tJ rB tB) :
    (proofCoins B hdom hsh hx0 W v cs).1 = cs.1.1.1 := by
  apply SolB1DEndReaders.l1_endpoint_coins

/-- SAME actual D1 endpoint projection at ORIGINAL coins; only tower TYPE transport occurs. -/
theorem payload_endpoint_view (y : AdmissibleFor R vd) (cs : JFullSaltedCoins rJ tJ rB tB) :
    (((towSideAt B hdom hsh hx0).D1 (epTot B hdom hsh hPins) W v vd).view y (proofCoins B hdom hsh hx0 W v cs)).1 =
      (nativeEndpointsTotal hL R hR hW hIn hOut hPins.hV cfg hdom hsh dBase rJ tJ rB tB (vJ B W v) vd).view y cs.1.1.1 := by
  have hp := congrArg Prod.fst (ZkSDAsm.TowSide.D1_view (towSideAt B hdom hsh hx0) (epTot B hdom hsh hPins)
    W v vd y (proofCoins B hdom hsh hx0 W v cs))
  exact hp.trans (congrArg ((epTot B hdom hsh hPins W v vd).view y) (payload_endpoint_coins B hdom hsh hx0 W v cs))

open ZK60.Lib.SegmentRun.JPrivacy.SolB1DMProof (openMask256)
open ZK60.Lib.SegmentRun.JPrivacy.B1TowerSuffix (treePtLen)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2Rd (pubOfAcc segIdx)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DGlobalParts (Ends EndsOk asAdm)

/-- Pure complete input M opening from the existing D2 view and retained salts. -/
noncomputable def inputMOf (x2 : SegL2View GF shdP_K (shdP_L2Spec ⟨0,by decide⟩) (astQs ⟨0,by decide⟩)) : Block.MaskOpening :=
  let u := extend (vJ B W v)
  openMask256 4 (segIdx u ⟨0,by decide⟩) (levelsOfV u 12 (jInBase + 4 + treePtLen (.inl .inA))) x2.1.2 x2.2

/-- Pure complete output M opening from the existing D2 view and retained salts. -/
noncomputable def outputMOf (x2 : SegL2View GF shdP_K (shdP_L2Spec ⟨27,by decide⟩) (astQs ⟨27,by decide⟩)) : Block.MaskOpening :=
  let u := extend (vJ B W v)
  openMask256 8 (segIdx u ⟨27,by decide⟩) (levelsOfV u 12 (jOutBase + treePtLen (.inl .outA))) x2.1.2 x2.2

include ha in
/-- Normalize ONLY the public M record along the already proved host record equality. -/
theorem payload_mask_public (s : Fin 28) :
    (pubOfV B hdom hsh hx0 W v ha s).P =
      (pubOfAcc L hL R hR hW hIn hOut cfg hdom hsh dBase hx0 (vJ B W v) ha s
        (SolB1DHostCode.answerHosts cfg (extend (vJ B W v)))).P := by
  exact congrArg (fun nu => (pubOfAcc L hL R hR hW hIn hOut cfg hdom hsh dBase hx0 (vJ B W v) ha s nu).P)
    (SolB1DViewProofs.actual_hosts_nf B W v)

include ha in
/-- The ACTUAL D2 M projection at every segment is the original M view,
at its existing public record and ORIGINAL mask coins. -/
theorem payload_mask_view (y : AdmissibleFor R vd) (w : proofNativeCoins B hdom hsh hx0 W v)
    (cs : ShdL2Coins GF shdP_K shdP_L2Spec) (s : Fin 28) :
    ((d2At B hdom hsh hx0 hPins W v vd s).view y w (cs s)).1.2 =
      Hiding.mOpenView (7 : GF)
        (pubOfAcc L hL R hR hW hIn hOut cfg hdom hsh dBase hx0 (vJ B W v) ha s
          (SolB1DHostCode.answerHosts cfg (extend (vJ B W v)))).P
        (by norm_num) (segMaskW s (cs s).1.1) (cs s).1.2 := by
  have hp : (d2At B hdom hsh hx0 hPins W v vd s).P =
      (pubOfAcc L hL R hR hW hIn hOut cfg hdom hsh dBase hx0 (vJ B W v) ha s
        (SolB1DHostCode.answerHosts cfg (extend (vJ B W v)))).P := by
    rw [d2At_pos B hdom hsh hx0 hPins W v vd s ha]
    exact payload_mask_public B hdom hsh hx0 W v ha s
  have hw : (d2At B hdom hsh hx0 hPins W v vd s).w = segMaskW s := by
    rw [d2At_pos B hdom hsh hx0 hPins W v vd s ha]
    rfl
  unfold ShdSegL2Data.view
  dsimp only
  rw [hp,hw]
  rfl

/-- Original D2 salts are retained literally, with raw repeated samples unchanged. -/
theorem payload_mask_salts (y : AdmissibleFor R vd) (w : proofNativeCoins B hdom hsh hx0 W v)
    (cs : ShdL2Coins GF shdP_K shdP_L2Spec) (s : Fin 28) :
    ((d2At B hdom hsh hx0 hPins W v vd s).view y w (cs s)).2 = (cs s).2 := rfl

include ha in
/-- The SAME original accepted IN mask payload is its PURE actual D2 getter. -/
theorem input_mask_payload (y : AdmissibleFor R vd) (cs : JFullSaltedCoins rJ tJ rB tB) (e : Ends)
    (he : EndsOk hL R hR hW hIn hOut cfg hdom hsh dBase (asAdm y) cs
      (fun _ => zeroDig) (extend (vJ B W v)) e) :
    e.inOpen.maskProof = inputMOf B W v
      ((d2At B hdom hsh hx0 hPins W v vd ⟨0,by decide⟩).view y (proofCoins B hdom hsh hx0 W v cs) (cs.1.2 ⟨0,by decide⟩)) := by
  unfold inputMOf
  dsimp only
  rw [payload_mask_view B hdom hsh hx0 hPins W v vd ha y (proofCoins B hdom hsh hx0 W v cs) cs.1.2 ⟨0,by decide⟩,
    payload_mask_salts B hdom hsh hx0 hPins W v vd y (proofCoins B hdom hsh hx0 W v cs) cs.1.2 ⟨0,by decide⟩]
  exact SolB1DMaskCode.actual_input_mask_opening cfg vd hL hR hW hIn hOut hdom hsh dBase hx0 (vJ B W v) ha y cs e he _

include ha in
/-- The SAME original accepted OUT mask payload is its PURE actual D2 getter. -/
theorem output_mask_payload (y : AdmissibleFor R vd) (cs : JFullSaltedCoins rJ tJ rB tB) (e : Ends)
    (he : EndsOk hL R hR hW hIn hOut cfg hdom hsh dBase (asAdm y) cs
      (fun _ => zeroDig) (extend (vJ B W v)) e) :
    e.outOpen.maskProof = outputMOf B W v
      ((d2At B hdom hsh hx0 hPins W v vd ⟨27,by decide⟩).view y (proofCoins B hdom hsh hx0 W v cs) (cs.1.2 ⟨27,by decide⟩)) := by
  unfold outputMOf
  dsimp only
  rw [payload_mask_view B hdom hsh hx0 hPins W v vd ha y (proofCoins B hdom hsh hx0 W v cs) cs.1.2 ⟨27,by decide⟩,
    payload_mask_salts B hdom hsh hx0 hPins W v vd y (proofCoins B hdom hsh hx0 W v cs) cs.1.2 ⟨27,by decide⟩]
  exact SolB1DHostCode.actual_output_mask_opening cfg vd hL hR hW hIn hOut hdom hsh dBase hx0 (vJ B W v) ha y cs e he

/-- One SAME original accepted packet realizes the token and ALL FOUR
pure PCS payload getters of the ACTUAL retained D1 view. Public facts
and endpoint-coin transport are internally supplied. -/
theorem endpoint_payload_packet (y : AdmissibleFor R vd) (cs : JFullSaltedCoins rJ tJ rB tB) :
    let ep := (((towSideAt B hdom hsh hx0).D1 (epTot B hdom hsh hPins) W v vd).view y
      (proofCoins B hdom hsh hx0 W v cs)).1
    ∃ e : Ends, EndsOk hL R hR hW hIn hOut cfg hdom hsh dBase (asAdm y) cs
      (fun _ => zeroDig) (extend (vJ B W v)) e ∧
      e.token = tokenOf B hdom hsh W v vd ep ∧
      e.inOpen.aProof = inputAOf B hdom hsh hx0 hPins W v vd ha hc ep ∧
      e.inOpen.hProof = inputHOf B hdom hsh hx0 hPins W v vd ha hc ep ∧
      e.outOpen.aProof = outputAOf B hdom hsh hx0 hPins W v vd ha hc ep ∧
      e.outOpen.hProof = outputHOf B hdom hsh hx0 hPins W v vd ha hc ep := by
  intro ep
  obtain ⟨e,he,fi,fo,ht,hia,hih,hoa,hoh⟩ := SolB1DTokenTotal.endpoints_total_openings hL R hR hW hIn hOut hPins.hV cfg
    hdom hsh dBase hx0 (vJ B W v) vd ha y cs
  have hv := payload_endpoint_view B hdom hsh hx0 hPins W v vd y cs
  change ep = _ at hv
  refine ⟨e,he,?_,?_,?_,?_,?_⟩
  · unfold tokenOf
    rw [hv]
    exact ht
  · unfold inputAOf
    rw [hv]
    exact hia
  · unfold inputHOf
    rw [hv]
    exact hih
  · unfold outputAOf
    rw [hv]
    exact hoa
  · unfold outputHOf
    rw [hv]
    exact hoh

open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2IncF (incCfg)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DFramePublic
  (coreWithRoots encodePublicInput encodePublicOutput)
open ZK60.Lib.SegmentRun.JHonest

/-- Only the three wire payloads are used by the ORIGINAL endpoint codec.
The transcript fields are placeholders and never equated to a stage transcript. -/
noncomputable def inputOpeningsOf (ep : JEndpointPcsView jInstalledEpSpec astKs)
    (x2 : SegL2View GF shdP_K (shdP_L2Spec ⟨0,by decide⟩) (astQs ⟨0,by decide⟩)) : OwnedEndpoints.Opened :=
  ⟨inputMOf B W v x2,inputAOf B hdom hsh hx0 hPins W v vd ha hc ep,inputHOf B hdom hsh hx0 hPins W v vd ha hc ep,
    ⟨zeroDig,0,none⟩,⟨zeroDig,0,none⟩,⟨zeroDig,0,none⟩⟩

/-- Pure OUT wire payloads from the SAME retained endpoint and segment views. -/
noncomputable def outputOpeningsOf (ep : JEndpointPcsView jInstalledEpSpec astKs)
    (x2 : SegL2View GF shdP_K (shdP_L2Spec ⟨27,by decide⟩) (astQs ⟨27,by decide⟩)) : OwnedEndpoints.Opened :=
  ⟨outputMOf B W v x2,outputAOf B hdom hsh hx0 hPins W v vd ha hc ep,outputHOf B hdom hsh hx0 hPins W v vd ha hc ep,
    ⟨zeroDig,0,none⟩,⟨zeroDig,0,none⟩,⟨zeroDig,0,none⟩⟩

/-- The original wire core depends exactly on its three payload fields. -/
theorem core_payloads_eq (roots : Dig × Dig × Dig) (a b : OwnedEndpoints.Opened) (sps : List SlotProof)
    (hm : a.maskProof = b.maskProof) (ha : a.aProof = b.aProof) (hh : a.hProof = b.hProof) :
    coreWithRoots roots a sps = coreWithRoots roots b sps := by
  unfold coreWithRoots
  rw [hm,ha,hh]

/-- Rewrite complete input wire payloads at an ABSTRACT native configuration. -/
theorem input_encoded_payloads (C : NativeWiring.NativeConfig) (u : ℕ → Dig)
    (a b : OwnedEndpoints.Opened) (ta tb : Block.OpeningZk) (sps : List SlotProof)
    (hm : a.maskProof = b.maskProof) (ha : a.aProof = b.aProof) (hh : a.hProof = b.hProof) (ht : ta = tb) :
    encodePublicInput C u a ta sps = encodePublicInput C u b tb sps := by
  unfold encodePublicInput
  rw [core_payloads_eq _ a b sps hm ha hh,ht]

/-- Rewrite output payloads while preserving the SAME supplied tower bytes. -/
theorem output_encoded_payloads (C : NativeWiring.NativeConfig) (u : ℕ → Dig)
    (a b : OwnedEndpoints.Opened) (tow : List UInt8) (sps : List SlotProof)
    (hm : a.maskProof = b.maskProof) (ha : a.aProof = b.aProof) (hh : a.hProof = b.hProof) :
    encodePublicOutput C u a tow sps = encodePublicOutput C u b tow sps := by
  unfold encodePublicOutput
  rw [core_payloads_eq _ a b sps hm ha hh]

/-- A COMPLETE pure original input frame from ONLY existing retained views
and public answers. No original run packet or input/coin value is an argument. -/
@[irreducible] noncomputable def inputFrameFromViews (x1 : proofRetainedL1 B hdom hsh hx0 W v)
    (x2 : SegL2View GF shdP_K (shdP_L2Spec ⟨0,by decide⟩) (astQs ⟨0,by decide⟩)) :=
  encodePublicInput (incCfg cfg vd) (extend (vJ B W v))
    (inputOpeningsOf B hdom hsh hx0 hPins W v vd ha hc x1.1 x2) (tokenOf B hdom hsh W v vd x1.1)
    (List.ofFn (SolB1DViewProofs.inputViewProof B hdom hsh hx0 hPins W v vd x1 x2))

/-- The output frame has every endpoint payload and proof from retained views;
its joint-tower byte argument remains explicit for the tower reconstruction. -/
@[irreducible] noncomputable def outputFrameWithTower (x1 : proofRetainedL1 B hdom hsh hx0 W v)
    (x2 : SegL2View GF shdP_K (shdP_L2Spec ⟨27,by decide⟩) (astQs ⟨27,by decide⟩)) (tow : List UInt8) :=
  encodePublicOutput (incCfg cfg vd) (extend (vJ B W v))
    (outputOpeningsOf B hdom hsh hx0 hPins W v vd ha hc x1.1 x2) tow
    (List.ofFn (SolB1DViewProofs.outputViewProof B hdom hsh hx0 hPins W v vd x1 x2))

/-- One SAME accepted original packet: COMPLETE input bytes are PURE retained
getters, and output bytes have every endpoint field replaced while keeping the
SAME original joint tower. All masks/PCS/token/proof/canonical-coin laws APPLY. -/
theorem endpoint_frames_from_views (y : AdmissibleFor R vd) (cs : JFullSaltedCoins rJ tJ rB tB) :
    let u := extend (vJ B W v)
    let x1 := ((towSideAt B hdom hsh hx0).D1 (epTot B hdom hsh hPins) W v vd).view y (proofCoins B hdom hsh hx0 W v cs)
    let xi := (d2At B hdom hsh hx0 hPins W v vd ⟨0,by decide⟩).view y (proofCoins B hdom hsh hx0 W v cs) (cs.1.2 ⟨0,by decide⟩)
    let xo := (d2At B hdom hsh hx0 hPins W v vd ⟨27,by decide⟩).view y (proofCoins B hdom hsh hx0 W v cs) (cs.1.2 ⟨27,by decide⟩)
    let s := B1RunProg.dSampleStatic R hR hW hIn hOut cfg dBase (asAdm y) cs
    ∃ e : Ends, EndsOk hL R hR hW hIn hOut cfg hdom hsh dBase (asAdm y) cs (fun _ => zeroDig) u e ∧
      inputFrameFromViews B hdom hsh hx0 hPins W v vd ha hc x1 xi = .ok e.stages.input.2.1 ∧
      let eo := SolB1DStageCuts.outEndAt hL cs (incCfg cfg vd) s e.stages.block.1 e.output.am.1 e.output.slots.1
        e.output.am.2.1 e.output.am.2.2.1 e.output.slots.2.1 e.output.slots.2.2.1 e.output.slots.2.2.2 (fun _ => zeroDig) u jOutOpenBase
      outputFrameWithTower B hdom hsh hx0 hPins W v vd ha hc x1 xo eo.tower.1 = .ok e.stages.output.2.1 := by
  intro u x1 xi xo s
  obtain ⟨e,he,ht,hia,hih,hoa,hoh⟩ := endpoint_payload_packet B hdom hsh hx0 hPins W v vd ha hc y cs
  obtain ⟨si,hsi,hi⟩ := SolB1DFramePublic.input_frame_public B hdom hsh hx0 hPins W v vd ha y cs e he
  obtain ⟨so,hso,ho⟩ := SolB1DFramePublic.output_frame_public B hdom hsh hx0 hPins W v vd ha y cs e he
  have hmi := input_mask_payload B hdom hsh hx0 hPins W v vd ha y cs e he
  have hmo := output_mask_payload B hdom hsh hx0 hPins W v vd ha y cs e he
  rw [hsi] at hi
  rw [hso] at ho
  refine ⟨e,he,?_,?_⟩
  · unfold inputFrameFromViews
    exact (input_encoded_payloads (incCfg cfg vd) u e.inOpen
      (inputOpeningsOf B hdom hsh hx0 hPins W v vd ha hc x1.1 xi) e.token (tokenOf B hdom hsh W v vd x1.1)
      (List.ofFn (SolB1DViewProofs.inputViewProof B hdom hsh hx0 hPins W v vd x1 xi)) hmi hia hih ht).symm.trans hi
  · intro eo
    unfold outputFrameWithTower
    exact (output_encoded_payloads (incCfg cfg vd) u e.outOpen
      (outputOpeningsOf B hdom hsh hx0 hPins W v vd ha hc x1.1 xo) eo.tower.1
      (List.ofFn (SolB1DViewProofs.outputViewProof B hdom hsh hx0 hPins W v vd x1 xo)) hmo hoa hoh).symm.trans ho

/-- All original endpoint frame laws at this public branch, universally
in admissible input and ORIGINAL installed coins. -/
noncomputable def PayloadFramesAt : Prop :=
  ∀ (y : AdmissibleFor R vd) (cs : JFullSaltedCoins rJ tJ rB tB),
    let u := extend (vJ B W v)
    let x1 := ((towSideAt B hdom hsh hx0).D1 (epTot B hdom hsh hPins) W v vd).view y (proofCoins B hdom hsh hx0 W v cs)
    let xi := (d2At B hdom hsh hx0 hPins W v vd ⟨0,by decide⟩).view y (proofCoins B hdom hsh hx0 W v cs) (cs.1.2 ⟨0,by decide⟩)
    let xo := (d2At B hdom hsh hx0 hPins W v vd ⟨27,by decide⟩).view y (proofCoins B hdom hsh hx0 W v cs) (cs.1.2 ⟨27,by decide⟩)
    let s := B1RunProg.dSampleStatic R hR hW hIn hOut cfg dBase (asAdm y) cs
    ∃ e : Ends, EndsOk hL R hR hW hIn hOut cfg hdom hsh dBase (asAdm y) cs (fun _ => zeroDig) u e ∧
      inputFrameFromViews B hdom hsh hx0 hPins W v vd ha hc x1 xi = .ok e.stages.input.2.1 ∧
      let eo := SolB1DStageCuts.outEndAt hL cs (incCfg cfg vd) s e.stages.block.1 e.output.am.1 e.output.slots.1
        e.output.am.2.1 e.output.am.2.2.1 e.output.slots.2.1 e.output.slots.2.2.1 e.output.slots.2.2.2 (fun _ => zeroDig) u jOutOpenBase
      outputFrameWithTower B hdom hsh hx0 hPins W v vd ha hc x1 xo eo.tower.1 = .ok e.stages.output.2.1

/-- The complete retained endpoint frame laws have no remaining payload premise. -/
theorem payload_frames_all : PayloadFramesAt B hdom hsh hx0 hPins W v vd ha hc := by
  intro y cs
  exact endpoint_frames_from_views B hdom hsh hx0 hPins W v vd ha hc y cs

open ZK60.Lib.SegmentRun.JHonest.AdmTokSJ
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2Inst (jDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSNVAcc (admX admDom admSh)

/-- At the ACTUAL admitted deployed run, the delivered accepted vector
realizes complete pure input bytes and all retained output endpoint fields
for every admissible input, original installed coin and inhabited verdict. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := JAdmInput admRunS
  premises x := x.1 = admTokS
  honestAccepts x := ∀ (dBase : ShieldSample.Draws) (rJ : JJointFirstRung) (tJ : JJointTailChain)
    (rB : Fin blocks → JBlkFirstRung) (tB : Fin blocks → JBlkTailChain)
    (B : BPartA (Hdr:=Unit) (PB:=Dig) (Θ:=Unit) (2^20) le_rfl admRunS admRunS_shieldU1
      admRunS_weightsValid admRunS_inValid admRunS_outValid (jDeployedConfigS admRunS) dBase rJ tJ rB tB)
    (W : Unit), ∃ (v : Fin (B.FM W).k → Dig) (ha : goodAt B admDom admSh ⟨x⟩ W v),
      ∀ (vd : ℕ) (hc : Nonempty (AdmissibleFor admRunS vd)),
        PayloadFramesAt B admDom admSh ⟨x⟩ CompleteSVJ.jConfigPinsS_adm W v vd ha hc

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := by
  refine ⟨admX,rfl,?_⟩
  intro dBase rJ tJ rB tB B W
  obtain ⟨v,ha,_⟩ := ZkSNVGood.exists_goodBranches_adm dBase rJ tJ rB tB B ⟨admX⟩ W
  exact ⟨v,ha,fun vd hc => payload_frames_all B admDom admSh ⟨admX⟩ CompleteSVJ.jConfigPinsS_adm W v vd ha hc⟩

/-- A small original wire payload with one changed A group-vector word. -/
def payloadWireFixture (changed : Bool) : OwnedEndpoints.Opened :=
  ⟨⟨[],[],[]⟩,⟨if changed then [[Fp2.one]] else [],[],[]⟩,⟨[],[],[]⟩,
    ⟨zeroDig,0,none⟩,⟨zeroDig,0,none⟩,⟨zeroDig,0,none⟩⟩

/-- Changing that retained word changes the ORIGINAL complete wire core. -/
theorem nonVacuity_discriminates :
    coreWithRoots (zeroDig,zeroDig,zeroDig) (payloadWireFixture false) [] ≠
      coreWithRoots (zeroDig,zeroDig,zeroDig) (payloadWireFixture true) [] := by
  intro h
  have ha := congrArg (fun c : Core => c.aOpen.groupVecs) h
  change ([] : List (List Fp2)) = [[Fp2.one]] at ha
  cases ha

end ZK60.Lib.SegmentRun.JPrivacy.SolB1DEndPayloads
