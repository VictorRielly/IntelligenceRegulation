/-
Native endpoint claim readers and exact original coin projections.
The reader laws follow from retained individual claim vectors.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.SolB1DMaskTerms
import ZK60Formal.Lib.SegmentRun.JPrivacy.SolB1DAHRead
import ZK60Formal.Lib.SegmentRun.JPrivacy.ZkSD2RdO
import ZK60Formal.Lib.SegmentRun.JPrivacy.ZkSD2Fun
import ZK60Formal.HonestShieldZKProgHelpers
import ZK60Formal.HonestShieldZKProgInst

set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 600000

namespace ZK60.Lib.SegmentRun.JPrivacy.SolB1DEndReaders

open scoped BigOperators

open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Exec.StageV ZK60.HonestShield ZK60.ZKHonest ZK60.ZKW16
open ZK60.HonestShieldU1 ZK60.ProtocolClassify ZK60.RunShape ZK60.RunShape.Shield
open ZK60.HonestOpen
open ZK60.Circuit (GF)
open ZK60.Lib.SegmentRun.JPrivacy.ShieldProtocolBridge (AdmissibleFor)
open ZK60.Lib.SegmentRun.JPrivacy.CompleteNativeCoinsBridge
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DAHData hiding nonVacuity nonVacuitySpec
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DAHRows hiding nonVacuity nonVacuitySpec
open ZK60.Lib.SegmentRun.JPrivacy.Level1View (JJointFirstRung JJointTailChain JBlkFirstRung JBlkTailChain JEndpointPcsSpec)
open ZK60.Lib.SegmentRun.JPrivacy.NativeSourceAndTrace (JNativeL1Coins)
open ZK60.Lib.SegmentRun.JPrivacy.JDeployedSaltDagWitness (jL1CoinsEquiv)
open ZK60.B6b (ChainAt)

/-- Transport between tower coin types leaves ALL endpoint coins unchanged. -/
theorem l1_endpoint_coins {E : JEndpointPcsSpec}
    {rJ rJ' : JJointFirstRung} {tJ tJ' : JJointTailChain}
    {rB rB' : Fin ZK60.J.blocks → JBlkFirstRung} {tB tB' : Fin ZK60.J.blocks → JBlkTailChain}
    (hJ : (ChainAt.cons rJ tJ).Coins = (ChainAt.cons rJ' tJ').Coins)
    (hB : ∀ k, (ChainAt.cons (rB k) (tB k)).Coins = (ChainAt.cons (rB' k) (tB' k)).Coins)
    (cs : JNativeL1Coins E rJ tJ rB tB) : (jL1CoinsEquiv hJ hB cs).1 = cs.1 := rfl

/-- The native mask public data is exactly the fixed256 D2 public data,
including repeated sampled points, without a nodup-count conversion. -/
theorem mask_public_eq (s : Fin 28) (fs : List Block.MaskFunctional) (v : ℕ → Dig) (base : ℕ) :
    SolB1DMProof.maskPub256 s fs v base = ZkSD2Pub.mPub256 s fs (challengeFp2Of (v base))
      (SolB1DFixedDraws.fpVec v (base + 1 + 1) (2 * shdSegNS s + 2))
      (SolB1DMProof.maskIndices v base (shdSegNS s)) := by
  let P0 := segMOpenPub s fs (challengeFp2Of (v base))
    (SolB1DFixedDraws.fpVec v (base + 1 + 1) (2 * shdSegNS s + 2)) [] (by simp)
  let mk (x : Fin 256 → GF) : Hiding.MOpenPub GF 512 (shdSegNS s) 256 256 :=
    ⟨P0.y,P0.π,P0.Wre,P0.Wim,P0.ρa,P0.ρb,x⟩
  change mk _ = mk _
  apply congrArg mk
  funext j
  exact cosetPt_rootFp_toGF 12 _ (by have hj := (SolB1DMProof.maskIndices v base (shdSegNS s) j).isLt; omega)

theorem endpoint_rowAt_inl {n Q : ℕ} (r : Hiding.Row shdP_K n Q) (i : Fin n) :
    rowAt r i.val = r (Sum.inl i) := by
  unfold rowAt
  rw [dite_eq_left i.isLt]

theorem cast_claimA {Dt : Type} {dA gA dH gH kA kH mA mH : ℕ}
    (hA : kA = mA) (hH : kH = mH)
    (B : PcsAHData GF shdP_K Dt ⟨mkStdSpec 12 2 dA gA,mkStdSpec 12 2 dH gH⟩ kA kH)
    (y : Dt) (c : PcsAHCoins GF ⟨mkStdSpec 12 2 dA gA,mkStdSpec 12 2 dH gH⟩) :
    ((pcsAHDataCast rfl hA hH B).view y c).1.1.1 = (B.view y c).1.1.1 := by
  subst hA hH
  rfl

theorem cast_claimH {Dt : Type} {dA gA dH gH kA kH mA mH : ℕ}
    (hA : kA = mA) (hH : kH = mH)
    (B : PcsAHData GF shdP_K Dt ⟨mkStdSpec 12 2 dA gA,mkStdSpec 12 2 dH gH⟩ kA kH)
    (cl : List Block.ZClaim) (hlen : cl.length = gH + 1) (perm : Fin gH ≃ Fin gH)
    (y : Dt) (c : PcsAHCoins GF ⟨mkStdSpec 12 2 dA gA,mkStdSpec 12 2 dH gH⟩) (i : Fin cl.length) :
    hClaimVecOfView cl hlen perm ((pcsAHDataCast rfl hA hH B).view y c).1.2 i =
      hClaimVecOfView cl hlen perm (B.view y c).1.2 i := by
  subst hA hH
  rfl

/-- A pure reader at an audited standard claim list, with input-independent
metadata and only the native auxiliary view as its varying argument. -/
noncomputable def endpointALookup {dA gA dH gH : ℕ} (cl : List Block.ZClaim)
    (haud : auditClaims cl 4096 (dA + 2 * gA + 2) (List.range' dA (2 * gA)) none (dA + 2 * gA) = .ok ())
    (vw : PcsAHView GF shdP_K ⟨mkStdSpec 12 2 dA gA,mkStdSpec 12 2 dH gH⟩ 256 256)
    (ps : List Block.ZPart) : shdP_K :=
  lookupClaimVal (dA + 2 * gA + 2) 12 cl (fun i => vw.1.1.1 ((stdAuditPerm 12 dA gA cl haud).symm i)) ps

noncomputable def endpointHLookup {dA gA dH gH : ℕ} (cl : List Block.ZClaim) (hlen : cl.length = gH + 1)
    (haud : auditClaims cl 4096 (dH + 2 + 2 * gH + 2) (List.range' (dH + 2) (2 * gH))
      (some (dH,dH + 1)) (dH + 2 + 2 * gH) = .ok ())
    (vw : PcsAHView GF shdP_K ⟨mkStdSpec 12 2 dA gA,mkStdSpec 12 2 dH gH⟩ 256 256)
    (ps : List Block.ZPart) : shdP_K :=
  lookupClaimVal (dH + 2 + 2 * gH + 2) 12 cl
    (hClaimVecOfView cl hlen (hAuditPerm 12 dH gH cl hlen haud) vw.1.2) ps

/-- Individual standard claim rows do not read the sampling matrix. -/
noncomputable def claimRowsOnly {n Q : ℕ} {Dat Γ : Type} [Fintype Dat] [Fintype Γ]
    (w : Hiding.Weights shdP_K Dat Γ) (d : Dat → Fin n → GF) (c : Hiding.Coins GF n Q Dat Γ) :
    Γ → Hiding.Row shdP_K n Q := fun g x =>
  ∑ i, w.wD g i * algebraMap GF shdP_K (Sum.elim (d i) (c.1 i) x) +
    w.a g * algebraMap GF shdP_K (c.2.1 (g,true) x) + w.b g * algebraMap GF shdP_K (c.2.1 (g,false) x)

theorem std_rows_projection {Dt : Type} {T : PcsTableSpec} {k : ℕ}
    (D : PcsStdData GF shdP_K Dt T k) (y : Dt) (c : PcsStdCoins GF T) :
    (D.view y c).1.1 = claimRowsOnly D.ω (D.d y) c.1 := rfl

open private pcsAHData_of_audit_view_A' pcsAHData_of_audit_view_H' from ZK60Formal.HonestShieldZKProgInst

attribute [local irreducible] PcsAHData.view PcsStdData.view

/-- Native input A claim vectors agree with the actual original table rows. -/
theorem input_a_claim_vector (tag : MTag) (R : ClassifyRunPublicP shieldS0) (emb : Dig) (row : ℕ)
    (ch : List Fp2) (hV : R.inp.V = 131072) (vd : ℕ) (D : AHDraws) (clA accH : List Block.ZClaim)
    (hlen : (accH ++ [inputSum]).length = 4)
    (haudA : auditClaims clA 4096 41 (List.range' 33 6) none 39 = .ok ())
    (haudH : auditClaims (accH ++ [inputSum]) 4096 76 (List.range' 68 6) (some (66,67)) 74 = .ok ())
    (hopA : openingAuditOk D.lamsA D.proxA 41 39 = true)
    (hopH : openingAuditOk D.lamsH D.proxH 76 74 = true)
    (y : AdmissibleFor R vd) (base : IncRandU1)
    (c : PcsAHCoins GF ⟨shdP_incASpec,shdP_incHSpec⟩)
    (l2 : SegL2Coins GF shdP_K (shdP_L2Spec ⟨0,by decide⟩)) (i : Fin clA.length) (col : Fin 4096) :
    (combAt (claimWeights (toZClaim clA[i.val]) 41 12).1
      (shdP_incTA y.val (jIncCoinsToRand base c l2).toR13).rows col.val).toK shdP_U =
    ((inputData tag R emb row ch hV vd D clA accH hlen haudA haudH hopA hopH).view y c).1.1.1
      ((stdAuditPerm 12 33 3 clA haudA).symm i) (Sum.inl col) := by
  let a := SolB1DIndices.complete14 D.idxA
  let h := SolB1DIndices.complete14 D.idxH
  let B := pcsAHData_of_audit (Dt := AdmissibleFor R vd) 12 2 33 3 66 3 (by decide)
    (expanded a) (expanded_length a) (expanded_lt a) clA haudA D.proxA (determinant_of_audit D.lamsA D.proxA 41 39 hopA)
    (fun y => incADat y.val)
    (expanded h) (expanded_length h) (expanded_lt h) (accH ++ [inputSum]) hlen haudH D.proxH
    (determinant_of_audit D.lamsH D.proxH 76 74 hopH) (fun y => incHDat R emb ch y.val)
    (input_hsum tag R emb row ch hV vd accH hlen haudH)
  have hv := stdClaim_combAt_eq_of_audit 12 2 33 3 (by decide)
    (expanded a) (expanded_length a) (expanded_lt a) clA haudA D.proxA
    (determinant_of_audit D.lamsA D.proxA 41 39 hopA) (fun y : AdmissibleFor R vd => incADat y.val)
    y (c.1.1,c.2.1) (shdP_incTA y.val (jIncCoinsToRand base c l2).toR13).rows
    (shdP_incTA_rows_len _ _) (input_a_rows y.val base c l2) i col.val (by omega)
  dsimp only at hv
  let DA := stdPcsData_of_audit (Dt := AdmissibleFor R vd) 12 2 33 3 (by decide)
    (expanded a) (expanded_length a) (expanded_lt a) clA haudA D.proxA
    (determinant_of_audit D.lamsA D.proxA 41 39 hopA) (fun y => incADat y.val)
  have hb : ((B.view y c).1.1,(B.view y c).2.1) = DA.view y (c.1.1,c.2.1) := pcsAHData_of_audit_view_A'
  have hB := congrArg (fun q => q.1.1 ((stdAuditPerm 12 33 3 clA haudA).symm i) (Sum.inl col)) hb
  have hc := congrArg (fun f => f ((stdAuditPerm 12 33 3 clA haudA).symm i) (Sum.inl col))
    (cast_claimA (expanded_count a) (expanded_count h) B y c)
  exact hv.trans ((endpoint_rowAt_inl _ col).trans (hB.symm.trans hc.symm))

theorem input_h_claim_vector (tag : MTag) (R : ClassifyRunPublicP shieldS0) (emb : Dig) (row : ℕ)
    (ch : List Fp2) (hV : R.inp.V = 131072) (vd : ℕ) (D : AHDraws) (clA accH : List Block.ZClaim)
    (hlen : (accH ++ [inputSum]).length = 4)
    (haudA : auditClaims clA 4096 41 (List.range' 33 6) none 39 = .ok ())
    (haudH : auditClaims (accH ++ [inputSum]) 4096 76 (List.range' 68 6) (some (66,67)) 74 = .ok ())
    (hopA : openingAuditOk D.lamsA D.proxA 41 39 = true)
    (hopH : openingAuditOk D.lamsH D.proxH 76 74 = true)
    (y : AdmissibleFor R vd) (base : IncRandU1)
    (c : PcsAHCoins GF ⟨shdP_incASpec,shdP_incHSpec⟩)
    (l2 : SegL2Coins GF shdP_K (shdP_L2Spec ⟨0,by decide⟩)) (i : Fin (accH ++ [inputSum]).length) (col : Fin 4096) :
    (combAt (claimWeights (toZClaim (accH ++ [inputSum])[i.val]) 76 12).1
      (shdP_incTH R emb y.val (jIncCoinsToRand base c l2).toR13 ch).rows col.val).toK shdP_U =
    hClaimVecOfView (n := 4096) (dH := 66) (gH := 3) (kOpen := 256) (accH ++ [inputSum]) hlen (hAuditPerm 12 66 3 (accH ++ [inputSum]) hlen haudH)
      ((inputData tag R emb row ch hV vd D clA accH hlen haudA haudH hopA hopH).view y c).1.2 i (Sum.inl col) := by
  let a := SolB1DIndices.complete14 D.idxA
  let h := SolB1DIndices.complete14 D.idxH
  let B := pcsAHData_of_audit (Dt := AdmissibleFor R vd) 12 2 33 3 66 3 (by decide)
    (expanded a) (expanded_length a) (expanded_lt a) clA haudA D.proxA (determinant_of_audit D.lamsA D.proxA 41 39 hopA)
    (fun y => incADat y.val)
    (expanded h) (expanded_length h) (expanded_lt h) (accH ++ [inputSum]) hlen haudH D.proxH
    (determinant_of_audit D.lamsH D.proxH 76 74 hopH) (fun y => incHDat R emb ch y.val)
    (input_hsum tag R emb row ch hV vd accH hlen haudH)
  have hv := hClaim_combAt_eq_of_audit (lr := 2)
    (E := pcsEvalMat 12 2 (by decide) (dedupIdx (expanded h) (expanded_lt h)))
    (accH ++ [inputSum]) hlen haudH D.proxH (incHDat R emb ch y.val) c.1.2
    (shdP_incTH R emb y.val (jIncCoinsToRand base c l2).toR13 ch).rows
    (shdP_incTH_rows_len _ _ _ _ _) (input_h_rows R emb ch y.val base c l2) i col.val (by omega)
  dsimp only at hv
  have hb : (B.view y c).1.2 = Hiding.openingViewH B.EH shdP_zsGen B.ωH (B.dH y) c.1.2 :=
    pcsAHData_of_audit_view_H'
  have hB := congrArg (fun q => hClaimVecOfView (accH ++ [inputSum]) hlen
    (hAuditPerm 12 66 3 (accH ++ [inputSum]) hlen haudH) q i (Sum.inl col)) hb
  have hc := congrArg (fun f => f (Sum.inl col))
    (cast_claimH (expanded_count a) (expanded_count h) B (accH ++ [inputSum]) hlen
      (hAuditPerm 12 66 3 (accH ++ [inputSum]) hlen haudH) y c i)
  exact hv.trans ((endpoint_rowAt_inl _ col).trans (hB.symm.trans hc.symm))

theorem output_a_claim_vector (tag : MTag) (R : ClassifyRunPublicP shieldS0) (hout : R.out.Valid)
    (wd : Dig) (row v : ℕ) (gamma alpha : Fp2) (D : AHDraws)
    (clA accH : List Block.ZClaim)
    (hlen : (accH ++ [outputSum]).length = 10)
    (haudA : auditClaims clA (2 ^ 12) 76 (List.range' 16 58) none 74 = .ok ())
    (haudH : auditClaims (accH ++ [outputSum]) (2 ^ 12) 38 (List.range' 18 18) (some (16, 17)) 36 = .ok ())
    (hopA : openingAuditOk D.lamsA D.proxA 76 74 = true)
    (hopH : openingAuditOk D.lamsH D.proxH 38 36 = true)
    (y : AdmissibleFor R v)
    (c : PcsAHCoins GF ⟨shdP_outcASpec, shdP_outcHSpec⟩)
    (l2 : SegL2Coins GF shdP_K (shdP_L2Spec ⟨27, by decide⟩)) (i : Fin clA.length) (col : Fin 4096) :
    (combAt (claimWeights (toZClaim clA[i.val]) 76 12).1 (shdP_outcTA R (outcWitness_of_adm R hout (admissibleInput y).val (admissibleInput y).property) (jOutcCoinsToRand c l2)).rows col.val).toK shdP_U =
    ((outputData tag R hout wd row v gamma alpha D clA accH hlen haudA haudH hopA hopH).view y c).1.1.1 ((stdAuditPerm 12 16 29 clA haudA).symm i) (Sum.inl col) := by
  let a := SolB1DIndices.complete14 D.idxA
  let h := SolB1DIndices.complete14 D.idxH
  let B := pcsAHData_of_audit (Dt := AdmissibleFor R v) 12 2 16 29 16 9 (by decide)
    (expanded a) (expanded_length a) (expanded_lt a) clA haudA D.proxA (determinant_of_audit D.lamsA D.proxA 76 74 hopA)
    (fun y => outcADat R hout (admissibleInput y))
    (expanded h) (expanded_length h) (expanded_lt h) (accH ++ [outputSum]) hlen haudH D.proxH
    (determinant_of_audit D.lamsH D.proxH 38 36 hopH) (fun y => outcHDat R hout gamma alpha (admissibleInput y))
    (output_hsum tag R hout wd row v gamma alpha accH hlen haudH)
  have hv := stdClaim_combAt_eq_of_audit 12 2 16 29 (by decide)
    (expanded a) (expanded_length a) (expanded_lt a) clA haudA D.proxA
    (determinant_of_audit D.lamsA D.proxA 76 74 hopA) (fun y : AdmissibleFor R v => outcADat R hout (admissibleInput y))
    y (c.1.1,c.2.1) (shdP_outcTA R (outcWitness_of_adm R hout (admissibleInput y).val (admissibleInput y).property) (jOutcCoinsToRand c l2)).rows (shdP_outcTA_rows_len _ _ _)
    (output_a_rows R hout (admissibleInput y) c l2) i col.val (by omega)
  dsimp only at hv
  let DA := stdPcsData_of_audit (Dt := AdmissibleFor R v) 12 2 16 29 (by decide)
    (expanded a) (expanded_length a) (expanded_lt a) clA haudA D.proxA
    (determinant_of_audit D.lamsA D.proxA 76 74 hopA) (fun y => outcADat R hout (admissibleInput y))
  have hb : ((B.view y c).1.1,(B.view y c).2.1) = DA.view y (c.1.1,c.2.1) := pcsAHData_of_audit_view_A'
  have hB := congrArg (fun q => q.1.1 ((stdAuditPerm 12 16 29 clA haudA).symm i) (Sum.inl col)) hb
  have hc := congrArg (fun f => f ((stdAuditPerm 12 16 29 clA haudA).symm i) (Sum.inl col))
    (cast_claimA (expanded_count a) (expanded_count h) B y c)
  exact hv.trans ((endpoint_rowAt_inl _ col).trans (hB.symm.trans hc.symm))

theorem output_h_claim_vector (tag : MTag) (R : ClassifyRunPublicP shieldS0) (hout : R.out.Valid)
    (wd : Dig) (row v : ℕ) (gamma alpha : Fp2) (D : AHDraws)
    (clA accH : List Block.ZClaim)
    (hlen : (accH ++ [outputSum]).length = 10)
    (haudA : auditClaims clA (2 ^ 12) 76 (List.range' 16 58) none 74 = .ok ())
    (haudH : auditClaims (accH ++ [outputSum]) (2 ^ 12) 38 (List.range' 18 18) (some (16, 17)) 36 = .ok ())
    (hopA : openingAuditOk D.lamsA D.proxA 76 74 = true)
    (hopH : openingAuditOk D.lamsH D.proxH 38 36 = true)
    (y : AdmissibleFor R v)
    (c : PcsAHCoins GF ⟨shdP_outcASpec, shdP_outcHSpec⟩)
    (l2 : SegL2Coins GF shdP_K (shdP_L2Spec ⟨27, by decide⟩)) (i : Fin (accH ++ [outputSum]).length) (col : Fin 4096) :
    (combAt (claimWeights (toZClaim (accH ++ [outputSum])[i.val]) 38 12).1 (shdP_outcTH R (outcWitness_of_adm R hout (admissibleInput y).val (admissibleInput y).property) (jOutcCoinsToRand c l2) gamma alpha).rows col.val).toK shdP_U =
    hClaimVecOfView (n := 4096) (dH := 16) (gH := 9) (kOpen := 256) (accH ++ [outputSum]) hlen (hAuditPerm 12 16 9 (accH ++ [outputSum]) hlen haudH)
      ((outputData tag R hout wd row v gamma alpha D clA accH hlen haudA haudH hopA hopH).view y c).1.2 i (Sum.inl col) := by
  let a := SolB1DIndices.complete14 D.idxA
  let h := SolB1DIndices.complete14 D.idxH
  let B := pcsAHData_of_audit (Dt := AdmissibleFor R v) 12 2 16 29 16 9 (by decide)
    (expanded a) (expanded_length a) (expanded_lt a) clA haudA D.proxA (determinant_of_audit D.lamsA D.proxA 76 74 hopA)
    (fun y => outcADat R hout (admissibleInput y))
    (expanded h) (expanded_length h) (expanded_lt h) (accH ++ [outputSum]) hlen haudH D.proxH
    (determinant_of_audit D.lamsH D.proxH 38 36 hopH) (fun y => outcHDat R hout gamma alpha (admissibleInput y))
    (output_hsum tag R hout wd row v gamma alpha accH hlen haudH)
  have hv := hClaim_combAt_eq_of_audit (lr := 2)
    (E := pcsEvalMat 12 2 (by decide) (dedupIdx (expanded h) (expanded_lt h)))
    (accH ++ [outputSum]) hlen haudH D.proxH (outcHDat R hout gamma alpha (admissibleInput y)) c.1.2
    (shdP_outcTH R (outcWitness_of_adm R hout (admissibleInput y).val (admissibleInput y).property) (jOutcCoinsToRand c l2) gamma alpha).rows (shdP_outcTH_rows_len _ _ _ _ _)
    (output_h_rows R hout gamma alpha (admissibleInput y) c l2) i col.val (by omega)
  dsimp only at hv
  have hb : (B.view y c).1.2 = Hiding.openingViewH B.EH shdP_zsGen B.ωH (B.dH y) c.1.2 :=
    pcsAHData_of_audit_view_H'
  have hB := congrArg (fun q => hClaimVecOfView (accH ++ [outputSum]) hlen
    (hAuditPerm 12 16 9 (accH ++ [outputSum]) hlen haudH) q i (Sum.inl col)) hb
  have hc := congrArg (fun f => f (Sum.inl col))
    (cast_claimH (expanded_count a) (expanded_count h) B (accH ++ [outputSum]) hlen
      (hAuditPerm 12 16 9 (accH ++ [outputSum]) hlen haudH) y c i)
  exact hv.trans ((endpoint_rowAt_inl _ col).trans (hB.symm.trans hc.symm))

theorem input_a_lookup (tag : MTag) (R : ClassifyRunPublicP shieldS0) (emb : Dig) (row : ℕ)
    (ch : List Fp2) (hV : R.inp.V = 131072) (vd : ℕ) (D : AHDraws) (clA accH : List Block.ZClaim)
    (hlen : (accH ++ [inputSum]).length = 4)
    (haudA : auditClaims clA 4096 41 (List.range' 33 6) none 39 = .ok ())
    (haudH : auditClaims (accH ++ [inputSum]) 4096 76 (List.range' 68 6) (some (66,67)) 74 = .ok ())
    (hopA : openingAuditOk D.lamsA D.proxA 41 39 = true)
    (hopH : openingAuditOk D.lamsH D.proxH 76 74 = true)
    (y : AdmissibleFor R vd) (base : IncRandU1)
    (c : PcsAHCoins GF ⟨shdP_incASpec,shdP_incHSpec⟩)
    (l2 : SegL2Coins GF shdP_K (shdP_L2Spec ⟨0,by decide⟩)) (z : Block.ZClaim)
    (hmem : ∃ q ∈ clA, q.parts = z.parts) :
    Link.claimSem shdP_U 41 12 0 (tabMat 41 12 (shdP_incTA y.val (jIncCoinsToRand base c l2).toR13).rows) z =
      endpointALookup (dA := 33) (gA := 3) (dH := 66) (gH := 3) clA haudA ((inputData tag R emb row ch hV vd D clA accH hlen haudA haudH hopA hopH).view y c) z.parts := by
  unfold endpointALookup
  refine lookupClaimVal_eq_claimSem 41 12 (shdP_incTA y.val (jIncCoinsToRand base c l2).toR13).rows (shdP_incTA_rows_len _ _)
    clA clA rfl _ ?_ z hmem
  intro i col
  exact input_a_claim_vector tag R emb row ch hV vd D clA accH hlen haudA haudH hopA hopH y base c l2 i col

theorem input_h_lookup (tag : MTag) (R : ClassifyRunPublicP shieldS0) (emb : Dig) (row : ℕ)
    (ch : List Fp2) (hV : R.inp.V = 131072) (vd : ℕ) (D : AHDraws) (clA accH : List Block.ZClaim)
    (hlen : (accH ++ [inputSum]).length = 4)
    (haudA : auditClaims clA 4096 41 (List.range' 33 6) none 39 = .ok ())
    (haudH : auditClaims (accH ++ [inputSum]) 4096 76 (List.range' 68 6) (some (66,67)) 74 = .ok ())
    (hopA : openingAuditOk D.lamsA D.proxA 41 39 = true)
    (hopH : openingAuditOk D.lamsH D.proxH 76 74 = true)
    (y : AdmissibleFor R vd) (base : IncRandU1)
    (c : PcsAHCoins GF ⟨shdP_incASpec,shdP_incHSpec⟩)
    (l2 : SegL2Coins GF shdP_K (shdP_L2Spec ⟨0,by decide⟩)) (z : Block.ZClaim)
    (hmem : ∃ q ∈ (accH ++ [inputSum]), q.parts = z.parts) :
    Link.claimSem shdP_U 76 12 0 (tabMat 76 12 (shdP_incTH R emb y.val (jIncCoinsToRand base c l2).toR13 ch).rows) z =
      endpointHLookup (dA := 33) (gA := 3) (dH := 66) (gH := 3) (accH ++ [inputSum]) hlen haudH ((inputData tag R emb row ch hV vd D clA accH hlen haudA haudH hopA hopH).view y c) z.parts := by
  unfold endpointHLookup
  refine lookupClaimVal_eq_claimSem 76 12 (shdP_incTH R emb y.val (jIncCoinsToRand base c l2).toR13 ch).rows (shdP_incTH_rows_len _ _ _ _ _)
    (accH ++ [inputSum]) (accH ++ [inputSum]) rfl _ ?_ z hmem
  intro i col
  exact input_h_claim_vector tag R emb row ch hV vd D clA accH hlen haudA haudH hopA hopH y base c l2 i col

theorem output_a_lookup (tag : MTag) (R : ClassifyRunPublicP shieldS0) (hout : R.out.Valid)
    (wd : Dig) (row v : ℕ) (gamma alpha : Fp2) (D : AHDraws)
    (clA accH : List Block.ZClaim)
    (hlen : (accH ++ [outputSum]).length = 10)
    (haudA : auditClaims clA (2 ^ 12) 76 (List.range' 16 58) none 74 = .ok ())
    (haudH : auditClaims (accH ++ [outputSum]) (2 ^ 12) 38 (List.range' 18 18) (some (16, 17)) 36 = .ok ())
    (hopA : openingAuditOk D.lamsA D.proxA 76 74 = true)
    (hopH : openingAuditOk D.lamsH D.proxH 38 36 = true)
    (y : AdmissibleFor R v)
    (c : PcsAHCoins GF ⟨shdP_outcASpec, shdP_outcHSpec⟩)
    (l2 : SegL2Coins GF shdP_K (shdP_L2Spec ⟨27, by decide⟩)) (z : Block.ZClaim)
    (hmem : ∃ q ∈ clA, q.parts = z.parts) :
    Link.claimSem shdP_U 76 12 0 (tabMat 76 12 (shdP_outcTA R (outcWitness_of_adm R hout (admissibleInput y).val (admissibleInput y).property) (jOutcCoinsToRand c l2)).rows) z =
      endpointALookup (dA := 16) (gA := 29) (dH := 16) (gH := 9) clA haudA ((outputData tag R hout wd row v gamma alpha D clA accH hlen haudA haudH hopA hopH).view y c) z.parts := by
  unfold endpointALookup
  refine lookupClaimVal_eq_claimSem 76 12 (shdP_outcTA R (outcWitness_of_adm R hout (admissibleInput y).val (admissibleInput y).property) (jOutcCoinsToRand c l2)).rows (shdP_outcTA_rows_len _ _ _)
    clA clA rfl _ ?_ z hmem
  intro i col
  exact output_a_claim_vector tag R hout wd row v gamma alpha D clA accH hlen haudA haudH hopA hopH y c l2 i col

theorem output_h_lookup (tag : MTag) (R : ClassifyRunPublicP shieldS0) (hout : R.out.Valid)
    (wd : Dig) (row v : ℕ) (gamma alpha : Fp2) (D : AHDraws)
    (clA accH : List Block.ZClaim)
    (hlen : (accH ++ [outputSum]).length = 10)
    (haudA : auditClaims clA (2 ^ 12) 76 (List.range' 16 58) none 74 = .ok ())
    (haudH : auditClaims (accH ++ [outputSum]) (2 ^ 12) 38 (List.range' 18 18) (some (16, 17)) 36 = .ok ())
    (hopA : openingAuditOk D.lamsA D.proxA 76 74 = true)
    (hopH : openingAuditOk D.lamsH D.proxH 38 36 = true)
    (y : AdmissibleFor R v)
    (c : PcsAHCoins GF ⟨shdP_outcASpec, shdP_outcHSpec⟩)
    (l2 : SegL2Coins GF shdP_K (shdP_L2Spec ⟨27, by decide⟩)) (z : Block.ZClaim)
    (hmem : ∃ q ∈ (accH ++ [outputSum]), q.parts = z.parts) :
    Link.claimSem shdP_U 38 12 0 (tabMat 38 12 (shdP_outcTH R (outcWitness_of_adm R hout (admissibleInput y).val (admissibleInput y).property) (jOutcCoinsToRand c l2) gamma alpha).rows) z =
      endpointHLookup (dA := 16) (gA := 29) (dH := 16) (gH := 9) (accH ++ [outputSum]) hlen haudH ((outputData tag R hout wd row v gamma alpha D clA accH hlen haudA haudH hopA hopH).view y c) z.parts := by
  unfold endpointHLookup
  refine lookupClaimVal_eq_claimSem 38 12 (shdP_outcTH R (outcWitness_of_adm R hout (admissibleInput y).val (admissibleInput y).property) (jOutcCoinsToRand c l2) gamma alpha).rows (shdP_outcTH_rows_len _ _ _ _ _)
    (accH ++ [outputSum]) (accH ++ [outputSum]) rfl _ ?_ z hmem
  intro i col
  exact output_h_claim_vector tag R hout wd row v gamma alpha D clA accH hlen haudA haudH hopA hopH y c l2 i col


open ZK60.Lib.SegmentRun.JPrivacy.Level1View (JEndpointPcsOpenK JEndpointPcsData)
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge (JFullSaltedCoins)

/-- The complete endpoint auxiliary view commutes with the actual Level-1
coin equivalence, for every data family and every native coin tuple. -/
theorem l1_endpoint_view {Dt : Type} {E : JEndpointPcsSpec} {ks : JEndpointPcsOpenK}
    {rJ rJ' : JJointFirstRung} {tJ tJ' : JJointTailChain}
    {rB rB' : Fin ZK60.J.blocks → JBlkFirstRung} {tB tB' : Fin ZK60.J.blocks → JBlkTailChain}
    (hJ : (ChainAt.cons rJ tJ).Coins = (ChainAt.cons rJ' tJ').Coins)
    (hB : ∀ k, (ChainAt.cons (rB k) (tB k)).Coins = (ChainAt.cons (rB' k) (tB' k)).Coins)
    (D : JEndpointPcsData Dt E ks) (y : Dt) (cs : JNativeL1Coins E rJ tJ rB tB) :
    D.view y (jL1CoinsEquiv hJ hB cs).1 = D.view y cs.1 :=
  congrArg (D.view y) (l1_endpoint_coins hJ hB cs)

/-- All three endpoint coin projections in hdecomp_some are the original
TE, input A/H and output A/H coins, without casts of their native values. -/
theorem full_endpoint_projections
    {rJ rJ' : JJointFirstRung} {tJ tJ' : JJointTailChain}
    {rB rB' : Fin ZK60.J.blocks → JBlkFirstRung} {tB tB' : Fin ZK60.J.blocks → JBlkTailChain}
    (hJ : (ChainAt.cons rJ tJ).Coins = (ChainAt.cons rJ' tJ').Coins)
    (hB : ∀ k, (ChainAt.cons (rB k) (tB k)).Coins = (ChainAt.cons (rB' k) (tB' k)).Coins)
    (cs : JFullSaltedCoins rJ tJ rB tB) :
    (jL1CoinsEquiv hJ hB cs.1.1).1.1 = cs.1.1.1.1 ∧
    (jL1CoinsEquiv hJ hB cs.1.1).1.2.1 = cs.1.1.1.2.1 ∧
    (jL1CoinsEquiv hJ hB cs.1.1).1.2.2 = cs.1.1.1.2.2 := by
  have h := l1_endpoint_coins hJ hB cs.1.1
  exact ⟨congrArg Prod.fst h,congrArg (fun p => p.2.1) h,congrArg (fun p => p.2.2) h⟩


open SolB1DEncoder (tokenSource tokenRow tokenRow_message tokenRow_pad)
open SolB1DTokenWeights (tokenClaim auditedTokenData token_pair_independent token_proximity_independent)

theorem token_row_te (Dt : Type) (tokOf : Dt → shieldS0.Tok → ℕ) (y : Dt)
    (c : PcsStdCoins GF shdP_teSpec) (r : Fin 6) :
    tokenRow tokOf y c r = teRowOf (tokenSource tokOf y) c.1 r := by
  fin_cases r <;> rfl

/-- Token row fidelity at the ORIGINAL installed token coins. -/
theorem token_native_rows {Dt Hdr : Type} (tag : MTag) (tokOf : Dt → shieldS0.Tok → ℕ) (y : Dt)
    (c : PcsStdCoins GF shdP_teSpec) (r : Fin 6) (k : ℕ) (hk : k < 512) :
    (((shdP_epTable (Hdr := Hdr) tag (tokOf y) (jTeCoinsToEpx c)).rows.getD r.val []).getD k Fp.zero).toGF =
      rowAt (teRowOf (tokenSource tokOf y) c.1 r) k := by
  have hr : (shdP_epTable (Hdr := Hdr) tag (tokOf y) (jTeCoinsToEpx c)).rows =
      mkRows 6 256 256 (fun i t => Fp.ofGF (epxMsg 6 1 shdP_epPlace shdP_epPos (tokOf y) (jTeCoinsToEpx c) i t))
        (fun i l => Fp.ofGF ((jTeCoinsToEpx c).pads i l)) := rfl
  rw [hr,mkRows_getD_eq 6 256 256 _ _ r.val k r.isLt hk,← token_row_te Dt tokOf y c r]
  by_cases h : k < 256
  · rw [dite_eq_left h,Fp.toGF_ofGF,rowAt,dite_eq_left h]
    exact (tokenRow_message tokOf y c r ⟨k,h⟩).symm
  · have hl : k - 256 < 256 := by omega
    rw [dite_eq_right h,Fp.toGF_ofGF,rowAt,dite_eq_right h,dite_eq_left hl]
    exact (tokenRow_pad tokOf y c r ⟨k - 256,hl⟩).symm

noncomputable def endpointTokenLookup (cd cm : Fp2) (pt : List Fp2)
    (vw : PcsStdView GF shdP_K shdP_teSpec 256) (ps : List Block.ZPart) : shdP_K :=
  lookupClaimVal 6 8 [tokenClaim cd cm pt Fp2.zero] (fun _ => vw.1.1 (0 : Fin 1)) ps

/-- The token's complete auxiliary claim row equals the actual table
combination. Different encoder sampling matrices are erased explicitly. -/
theorem token_claim_vector {Dt Hdr : Type} (tag : MTag) (tokOf : Dt → shieldS0.Tok → ℕ)
    (idx : Fin 256 → Fin (2 ^ 11)) (cd cm : Fp2) (pt lams prox : List Fp2)
    (hh : tokenEpHdrOk [tokenClaim cd cm pt Fp2.zero] 1 256 = true)
    (ha : openingAuditOk lams prox 6 3 = true) (y : Dt) (c : PcsStdCoins GF shdP_teSpec) (col : Fin 256) :
    (combAt (claimWeights (toZClaim (tokenClaim cd cm pt Fp2.zero)) 6 8).1
      (shdP_epTable (Hdr := Hdr) tag (tokOf y) (jTeCoinsToEpx c)).rows col.val).toK shdP_U =
      ((auditedTokenData tokOf idx cd cm pt lams prox hh ha).view y c).1.1 (0 : Fin 1) (Sum.inl col) := by
  let xs := List.ofFn (fun j : Fin 256 => (idx j).val)
  have hx : xs.length = 256 := List.length_ofFn
  have hlt : ∀ j ∈ xs, j < 2 ^ 11 := by
    intro j hj
    obtain ⟨i,hi⟩ := List.mem_ofFn.mp hj
    exact hi ▸ (idx i).isLt
  let D0 := tePcsData_of_audit xs hx hlt (tokenClaim cd cm pt Fp2.zero)
    (token_pair_independent cd cm pt Fp2.zero hh) prox
    (determinant_of_audit lams prox 6 3 ha) (tokenSource tokOf)
  have hv := teClaim_combAt_eq_of_hdr xs hx hlt (tokenClaim cd cm pt Fp2.zero) hh
    (token_pair_independent cd cm pt Fp2.zero hh) prox (determinant_of_audit lams prox 6 3 ha)
    (tokenSource tokOf) y c (shdP_epTable (Hdr := Hdr) tag (tokOf y) (jTeCoinsToEpx c)).rows
    (shdP_epTable_rows_length _ _ _) (token_native_rows (Hdr := Hdr) tag tokOf y c) col.val (by omega)
  have h0 := std_rows_projection D0 y c
  have h1 := std_rows_projection (auditedTokenData tokOf idx cd cm pt lams prox hh ha) y c
  have he : claimRowsOnly D0.ω (D0.d y) c.1 =
      claimRowsOnly (auditedTokenData tokOf idx cd cm pt lams prox hh ha).ω
        ((auditedTokenData tokOf idx cd cm pt lams prox hh ha).d y) c.1 := rfl
  have hc := congrArg (fun f => f (0 : Fin 1) (Sum.inl col)) (h0.trans (he.trans h1.symm))
  exact hv.trans ((endpoint_rowAt_inl _ col).trans hc)

/-- Pure parts lookup of every generated token claim, at the actual native
encoder/view and original endpoint coins. -/
theorem token_lookup {Dt Hdr : Type} (tag : MTag) (tokOf : Dt → shieldS0.Tok → ℕ)
    (idx : Fin 256 → Fin (2 ^ 11)) (cd cm : Fp2) (pt lams prox : List Fp2)
    (hh : tokenEpHdrOk [tokenClaim cd cm pt Fp2.zero] 1 256 = true)
    (ha : openingAuditOk lams prox 6 3 = true) (y : Dt) (c : PcsStdCoins GF shdP_teSpec)
    (z : Block.ZClaim) (hz : z.parts = (tokenClaim cd cm pt Fp2.zero).parts) :
    Link.claimSem shdP_U 6 8 0 (tabMat 6 8 (shdP_epTable (Hdr := Hdr) tag (tokOf y) (jTeCoinsToEpx c)).rows) z =
      endpointTokenLookup cd cm pt ((auditedTokenData tokOf idx cd cm pt lams prox hh ha).view y c) z.parts := by
  unfold endpointTokenLookup
  refine lookupClaimVal_eq_claimSem 6 8 _ (shdP_epTable_rows_length _ _ _)
    [tokenClaim cd cm pt Fp2.zero] [tokenClaim cd cm pt Fp2.zero] rfl _ ?_ z
      ⟨tokenClaim cd cm pt Fp2.zero,List.mem_cons_self,hz.symm⟩
  intro i col
  have hi : i = (0 : Fin 1) := Fin.ext (Nat.lt_one_iff.mp i.isLt)
  subst i
  exact token_claim_vector (Hdr := Hdr) tag tokOf idx cd cm pt lams prox hh ha y c col


open ZK60.Lib.SegmentRun.JHonest.AdmTokSJ

/-- Concrete admitted endpoint data, tested at every original input coin. -/
noncomputable def inputReaderNV : Prop := ∀ (base : IncRandU1)
    (c : PcsAHCoins GF ⟨shdP_incASpec,shdP_incHSpec⟩)
    (l2 : SegL2Coins GF shdP_K (shdP_L2Spec ⟨0,by decide⟩)),
  Link.claimSem shdP_U 41 12 0 (tabMat 41 12
    (shdP_incTA admTokS (jIncCoinsToRand base c l2).toR13).rows) (fixtureClaim 33) =
  endpointALookup (dA := 33) (gA := 3) (dH := 66) (gH := 3) (fixtureClaims 33 3) fixture_input_auditA
    (fixtureInputData.view fixtureInput c) (fixtureClaim 33).parts

theorem input_reader_nv : inputReaderNV := by
  intro base c l2
  exact input_a_lookup SolB1DEncoder.fixtureTag admRunS zeroDig 128
    ([Block.fp2U,Fp2.one,Fp2.one] ++ List.replicate 12 Fp2.zero) admRunS_V 0 fixtureInputDraws
    (fixtureClaims 33 3) (fixtureClaims 68 3) fixture_input_len fixture_input_auditA fixture_input_auditH
    fixture_input_openA fixture_input_openH fixtureInput base c l2 (fixtureClaim 33)
    ⟨fixtureClaim 33,List.mem_map.mpr ⟨0,List.mem_range.mpr (by decide),rfl⟩,rfl⟩

noncomputable def outputReaderNV : Prop := ∀
    (c : PcsAHCoins GF ⟨shdP_outcASpec,shdP_outcHSpec⟩)
    (l2 : SegL2Coins GF shdP_K (shdP_L2Spec ⟨27,by decide⟩)),
  Link.claimSem shdP_U 38 12 0 (tabMat 38 12
    (shdP_outcTH admRunS (outcWitness_of_adm admRunS admRunS_outValid
      (admissibleInput fixtureInput).val (admissibleInput fixtureInput).property) (jOutcCoinsToRand c l2) Fp2.one Block.fp2U).rows) outputSum =
  endpointHLookup (dA := 16) (gA := 29) (dH := 16) (gH := 9)
    (fixtureClaims 18 9 ++ [outputSum]) fixture_output_len fixture_output_auditH
    (fixtureOutputData.view fixtureInput c) outputSum.parts

theorem output_reader_nv : outputReaderNV := by
  intro c l2
  exact output_h_lookup SolB1DEncoder.fixtureTag admRunS admRunS_outValid zeroDig 128 0 Fp2.one Block.fp2U
    fixtureOutputDraws (fixtureClaims 16 29) (fixtureClaims 18 9) fixture_output_len fixture_output_auditA fixture_output_auditH
    fixture_output_openA fixture_output_openH fixtureInput c l2 outputSum
    ⟨outputSum,List.mem_append_right _ List.mem_cons_self,rfl⟩

noncomputable def tokenReaderNV : Prop := ∀ c : PcsStdCoins GF shdP_teSpec,
  Link.claimSem shdP_U 6 8 0 (tabMat 6 8
    (shdP_epTable (Hdr := Unit) SolB1DEncoder.fixtureTag admTokS (jTeCoinsToEpx c)).rows) SolB1DTokenOpen.fixtureTokenClaim =
  endpointTokenLookup SolB1DTokenWeights.fixtureCd SolB1DTokenWeights.fixtureCm SolB1DTokenWeights.fixturePoint
    (SolB1DTokenOpen.fixtureTokenData.view () c) SolB1DTokenOpen.fixtureTokenClaim.parts

theorem token_reader_nv : tokenReaderNV := by
  intro c
  exact token_lookup (Hdr := Unit) SolB1DEncoder.fixtureTag (fun _ : Unit => admTokS) (fun _ => 0)
    SolB1DTokenWeights.fixtureCd SolB1DTokenWeights.fixtureCm SolB1DTokenWeights.fixturePoint [Fp2.one]
    SolB1DTokenWeights.fixtureProx SolB1DTokenWeights.fixture_header SolB1DTokenWeights.fixture_audit
    () c SolB1DTokenOpen.fixtureTokenClaim rfl

/-- Native admitted data and actual audits supply all reader witnesses;
the unchanged audit rejects duplicated reserved pairs. Component only. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := classifySpecP admRunS admTokS = some 0 ∧
    auditClaims (fixtureClaims 33 3) 4096 41 (List.range' 33 6) none 39 = .ok () ∧
    tokenEpHdrOk [SolB1DTokenOpen.fixtureTokenClaim] 1 256 = true
  honestAccepts _ := inputReaderNV ∧ outputReaderNV ∧ tokenReaderNV ∧
    auditClaims [fixtureClaim 33,fixtureClaim 33,fixtureClaim 37] 4096 41 (List.range' 33 6) none 39 ≠ .ok ()

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(),⟨admTokS_admissible,fixture_input_auditA,SolB1DTokenWeights.fixture_header⟩,
    input_reader_nv,output_reader_nv,token_reader_nv,fixture_duplicate_refuses⟩

end ZK60.Lib.SegmentRun.JPrivacy.SolB1DEndReaders
