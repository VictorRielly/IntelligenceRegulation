/-
Recover actual sampled endpoint columns from the fixed-size auxiliary views.
Column selection preserves repeated samples and uses the installed table coins.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.SolB1DAHRows

set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 400000

namespace ZK60.Lib.SegmentRun.JPrivacy.SolB1DAHRead

open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Exec.StageV ZK60.HonestShield
open ZK60.HonestShieldU1 ZK60.ProtocolClassify ZK60.RunShape ZK60.RunShape.Shield
open ZK60.Circuit (GF)
open ZK60.Lib.SegmentRun.JPrivacy.ShieldProtocolBridge (AdmissibleFor)
open ZK60.Lib.SegmentRun.JPrivacy.CompleteNativeCoinsBridge
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DAHData
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DAHRows

/-- Read an A column at an original sampled index from the auxiliary view. -/
noncomputable def readA {dA gA dH gH : ℕ}
    (idxA _idxH : Fin 256 → Fin (2 ^ 14)) (j : Fin 256)
    (v : PcsAHView GF shdP_K ⟨mkStdSpec 12 2 dA gA, mkStdSpec 12 2 dH gH⟩ 256 256) : List Fp :=
  let cA := SolB1DIndices.complete14 idxA
  stdColFromView v.1.1 (Fin.cast (expanded_count cA)
    (dedupFind (expanded cA) (idxA j).val (expanded_covers cA j)))

/-- Read an H column at an original sampled index from the auxiliary view. -/
noncomputable def readH {dA gA dH gH : ℕ}
    (_idxA idxH : Fin 256 → Fin (2 ^ 14)) (j : Fin 256)
    (v : PcsAHView GF shdP_K ⟨mkStdSpec 12 2 dA gA, mkStdSpec 12 2 dH gH⟩ 256 256) : List Fp :=
  let cH := SolB1DIndices.complete14 idxH
  hColFromView v.1.2 (Fin.cast (expanded_count cH)
    (dedupFind (expanded cH) (idxH j).val (expanded_covers cH j)))

theorem castA_read {Dt : Type} {dA gA dH gH kA kH mA mH : ℕ}
    (hA : kA = mA) (hH : kH = mH)
    (B : PcsAHData GF shdP_K Dt ⟨mkStdSpec 12 2 dA gA, mkStdSpec 12 2 dH gH⟩ kA kH)
    (y : Dt) (c : PcsAHCoins GF ⟨mkStdSpec 12 2 dA gA, mkStdSpec 12 2 dH gH⟩)
    (q : Fin kA) :
    stdColFromView ((pcsAHDataCast rfl hA hH B).view y c).1.1 (Fin.cast hA q)
      = stdColFromView (B.view y c).1.1 q := by
  subst hA hH
  rfl

theorem castH_read {Dt : Type} {dA gA dH gH kA kH mA mH : ℕ}
    (hA : kA = mA) (hH : kH = mH)
    (B : PcsAHData GF shdP_K Dt ⟨mkStdSpec 12 2 dA gA, mkStdSpec 12 2 dH gH⟩ kA kH)
    (y : Dt) (c : PcsAHCoins GF ⟨mkStdSpec 12 2 dA gA, mkStdSpec 12 2 dH gH⟩)
    (q : Fin kH) :
    hColFromView ((pcsAHDataCast rfl hA hH B).view y c).1.2 (Fin.cast hH q)
      = hColFromView (B.view y c).1.2 q := by
  subst hA hH
  rfl

theorem readA_cast_view {Dt : Type} {dA gA dH gH : ℕ}
    (idxA idxH : Fin 256 → Fin (2 ^ 14)) (j : Fin 256)
    (B : PcsAHData GF shdP_K Dt ⟨mkStdSpec 12 2 dA gA, mkStdSpec 12 2 dH gH⟩
      (nodupCols (expanded (SolB1DIndices.complete14 idxA))).length
      (nodupCols (expanded (SolB1DIndices.complete14 idxH))).length)
    (y : Dt) (c : PcsAHCoins GF ⟨mkStdSpec 12 2 dA gA, mkStdSpec 12 2 dH gH⟩) :
    readA idxA idxH j ((pcsAHDataCast rfl
      (expanded_count (SolB1DIndices.complete14 idxA)) (expanded_count (SolB1DIndices.complete14 idxH)) B).view y c)
      = stdColFromView (B.view y c).1.1
          (dedupFind (expanded (SolB1DIndices.complete14 idxA)) (idxA j).val
            (expanded_covers (SolB1DIndices.complete14 idxA) j)) := by
  unfold readA
  dsimp only
  exact castA_read (expanded_count (SolB1DIndices.complete14 idxA))
    (expanded_count (SolB1DIndices.complete14 idxH)) B y c _

theorem readH_cast_view {Dt : Type} {dA gA dH gH : ℕ}
    (idxA idxH : Fin 256 → Fin (2 ^ 14)) (j : Fin 256)
    (B : PcsAHData GF shdP_K Dt ⟨mkStdSpec 12 2 dA gA, mkStdSpec 12 2 dH gH⟩
      (nodupCols (expanded (SolB1DIndices.complete14 idxA))).length
      (nodupCols (expanded (SolB1DIndices.complete14 idxH))).length)
    (y : Dt) (c : PcsAHCoins GF ⟨mkStdSpec 12 2 dA gA, mkStdSpec 12 2 dH gH⟩) :
    readH idxA idxH j ((pcsAHDataCast rfl
      (expanded_count (SolB1DIndices.complete14 idxA)) (expanded_count (SolB1DIndices.complete14 idxH)) B).view y c)
      = hColFromView (B.view y c).1.2
          (dedupFind (expanded (SolB1DIndices.complete14 idxH)) (idxH j).val
            (expanded_covers (SolB1DIndices.complete14 idxH) j)) := by
  unfold readH
  dsimp only
  exact castH_read (expanded_count (SolB1DIndices.complete14 idxA))
    (expanded_count (SolB1DIndices.complete14 idxH)) B y c _

theorem input_a_column (tag : MTag) (R : ClassifyRunPublicP shieldS0) (emb : Dig) (row : ℕ)
    (ch : List Fp2) (hV : R.inp.V = 131072) (v : ℕ) (D : AHDraws)
    (clA accH : List Block.ZClaim)
    (hlen : (accH ++ [inputSum]).length = 4)
    (haudA : auditClaims clA (2 ^ 12) 41 (List.range' 33 6) none 39 = .ok ())
    (haudH : auditClaims (accH ++ [inputSum]) (2 ^ 12) 76 (List.range' 68 6) (some (66, 67)) 74 = .ok ())
    (hopA : openingAuditOk D.lamsA D.proxA 41 39 = true)
    (hopH : openingAuditOk D.lamsH D.proxH 76 74 = true)
    (y : AdmissibleFor R v) (base : IncRandU1)
    (c : PcsAHCoins GF ⟨shdP_incASpec, shdP_incHSpec⟩)
    (l2 : SegL2Coins GF shdP_K (shdP_L2Spec ⟨0, by decide⟩)) (j : Fin 256) :
    (shdP_incTA y.val (jIncCoinsToRand base c l2).toR13).cols (D.idxA j).val =
      readA D.idxA D.idxH j ((inputData tag R emb row ch hV v D clA accH hlen haudA haudH hopA hopH).view y c) := by
  let cA := SolB1DIndices.complete14 D.idxA
  let cH := SolB1DIndices.complete14 D.idxH
  let B := pcsAHData_of_audit (Dt := AdmissibleFor R v) 12 2 33 3 66 3 (by decide)
      (expanded cA) (expanded_length cA) (expanded_lt cA) clA haudA D.proxA
      (determinant_of_audit D.lamsA D.proxA 41 39 hopA)
      (fun y => incADat y.val)
      (expanded cH) (expanded_length cH) (expanded_lt cH) (accH ++ [inputSum]) hlen haudH D.proxH
      (determinant_of_audit D.lamsH D.proxH 76 74 hopH)
      (fun y => incHDat R emb ch y.val)
      (input_hsum tag R emb row ch hV v accH hlen haudH)
  let q := dedupFind (expanded cA) (D.idxA j).val (expanded_covers cA j)
  have hj := dedupIdx_dedupFind (expanded cA) (expanded_lt cA) (D.idxA j).val (expanded_covers cA j)
  have hread := readA_cast_view D.idxA D.idxH j B y c
  apply Eq.trans ?_ hread.symm
  calc
    _ = (shdP_incTA y.val (jIncCoinsToRand base c l2).toR13).cols
        (dedupIdx (expanded cA) (expanded_lt cA) q).val := congrArg _ hj.symm
    _ = _ := stdCol_eq_view (logN := 12) (lr := 2) (d := 33) (g := 3)
      (by decide) (dedupIdx (expanded cA) (expanded_lt cA)) B.ωA
      (incADat y.val) c.1.1 (shdP_incTA y.val (jIncCoinsToRand base c l2).toR13)
      (shdP_incTA_rows_len y.val (jIncCoinsToRand base c l2).toR13) (input_a_rows y.val base c l2)
      (shdP_incTA_colsHonest y.val (jIncCoinsToRand base c l2).toR13)
      (shdP_incTA_cols_canon y.val (jIncCoinsToRand base c l2).toR13) q


theorem input_h_column (tag : MTag) (R : ClassifyRunPublicP shieldS0) (emb : Dig) (row : ℕ)
    (ch : List Fp2) (hV : R.inp.V = 131072) (v : ℕ) (D : AHDraws)
    (clA accH : List Block.ZClaim)
    (hlen : (accH ++ [inputSum]).length = 4)
    (haudA : auditClaims clA (2 ^ 12) 41 (List.range' 33 6) none 39 = .ok ())
    (haudH : auditClaims (accH ++ [inputSum]) (2 ^ 12) 76 (List.range' 68 6) (some (66, 67)) 74 = .ok ())
    (hopA : openingAuditOk D.lamsA D.proxA 41 39 = true)
    (hopH : openingAuditOk D.lamsH D.proxH 76 74 = true)
    (y : AdmissibleFor R v) (base : IncRandU1)
    (c : PcsAHCoins GF ⟨shdP_incASpec, shdP_incHSpec⟩)
    (l2 : SegL2Coins GF shdP_K (shdP_L2Spec ⟨0, by decide⟩)) (j : Fin 256) :
    (shdP_incTH R emb y.val (jIncCoinsToRand base c l2).toR13 ch).cols (D.idxH j).val =
      readH D.idxA D.idxH j ((inputData tag R emb row ch hV v D clA accH hlen haudA haudH hopA hopH).view y c) := by
  let cA := SolB1DIndices.complete14 D.idxA
  let cH := SolB1DIndices.complete14 D.idxH
  let B := pcsAHData_of_audit (Dt := AdmissibleFor R v) 12 2 33 3 66 3 (by decide)
      (expanded cA) (expanded_length cA) (expanded_lt cA) clA haudA D.proxA
      (determinant_of_audit D.lamsA D.proxA 41 39 hopA)
      (fun y => incADat y.val)
      (expanded cH) (expanded_length cH) (expanded_lt cH) (accH ++ [inputSum]) hlen haudH D.proxH
      (determinant_of_audit D.lamsH D.proxH 76 74 hopH)
      (fun y => incHDat R emb ch y.val)
      (input_hsum tag R emb row ch hV v accH hlen haudH)
  let q := dedupFind (expanded cH) (D.idxH j).val (expanded_covers cH j)
  have hj := dedupIdx_dedupFind (expanded cH) (expanded_lt cH) (D.idxH j).val (expanded_covers cH j)
  have hread := readH_cast_view D.idxA D.idxH j B y c
  apply Eq.trans ?_ hread.symm
  calc
    _ = (shdP_incTH R emb y.val (jIncCoinsToRand base c l2).toR13 ch).cols (dedupIdx (expanded cH) (expanded_lt cH) q).val := congrArg _ hj.symm
    _ = _ := hCol_eq_view (logN := 12) (lr := 2) (d := 66) (g := 3)
      (by decide) (dedupIdx (expanded cH) (expanded_lt cH)) B.ωH
      (incHDat R emb ch y.val) c.1.2 (shdP_incTH R emb y.val (jIncCoinsToRand base c l2).toR13 ch) (shdP_incTH_rows_len (Rp := R) (embDigest := emb) y.val (jIncCoinsToRand base c l2).toR13 ch) (input_h_rows R emb ch y.val base c l2)
      (shdP_incTH_colsHonest (Rp := R) (embDigest := emb) y.val (jIncCoinsToRand base c l2).toR13 ch) (shdP_incTH_cols_canon R emb y.val (jIncCoinsToRand base c l2).toR13 ch) q

theorem output_a_column (tag : MTag) (R : ClassifyRunPublicP shieldS0) (hout : R.out.Valid)
    (wd : Dig) (row v : ℕ) (gamma alpha : Fp2) (D : AHDraws)
    (clA accH : List Block.ZClaim)
    (hlen : (accH ++ [outputSum]).length = 10)
    (haudA : auditClaims clA (2 ^ 12) 76 (List.range' 16 58) none 74 = .ok ())
    (haudH : auditClaims (accH ++ [outputSum]) (2 ^ 12) 38 (List.range' 18 18) (some (16, 17)) 36 = .ok ())
    (hopA : openingAuditOk D.lamsA D.proxA 76 74 = true)
    (hopH : openingAuditOk D.lamsH D.proxH 38 36 = true)
    (y : AdmissibleFor R v)
    (c : PcsAHCoins GF ⟨shdP_outcASpec, shdP_outcHSpec⟩)
    (l2 : SegL2Coins GF shdP_K (shdP_L2Spec ⟨27, by decide⟩)) (j : Fin 256) :
    (shdP_outcTA R (outcWitness_of_adm R hout (admissibleInput y).val (admissibleInput y).property) (jOutcCoinsToRand c l2)).cols (D.idxA j).val =
      readA D.idxA D.idxH j ((outputData tag R hout wd row v gamma alpha D clA accH hlen haudA haudH hopA hopH).view y c) := by
  let cA := SolB1DIndices.complete14 D.idxA
  let cH := SolB1DIndices.complete14 D.idxH
  let B := pcsAHData_of_audit (Dt := AdmissibleFor R v) 12 2 16 29 16 9 (by decide)
      (expanded cA) (expanded_length cA) (expanded_lt cA) clA haudA D.proxA
      (determinant_of_audit D.lamsA D.proxA 76 74 hopA)
      (fun y => outcADat R hout (admissibleInput y))
      (expanded cH) (expanded_length cH) (expanded_lt cH) (accH ++ [outputSum]) hlen haudH D.proxH
      (determinant_of_audit D.lamsH D.proxH 38 36 hopH)
      (fun y => outcHDat R hout gamma alpha (admissibleInput y))
      (output_hsum tag R hout wd row v gamma alpha accH hlen haudH)
  let q := dedupFind (expanded cA) (D.idxA j).val (expanded_covers cA j)
  have hj := dedupIdx_dedupFind (expanded cA) (expanded_lt cA) (D.idxA j).val (expanded_covers cA j)
  have hread := readA_cast_view D.idxA D.idxH j B y c
  apply Eq.trans ?_ hread.symm
  calc
    _ = (shdP_outcTA R (outcWitness_of_adm R hout (admissibleInput y).val (admissibleInput y).property) (jOutcCoinsToRand c l2)).cols (dedupIdx (expanded cA) (expanded_lt cA) q).val := congrArg _ hj.symm
    _ = _ := stdCol_eq_view (logN := 12) (lr := 2) (d := 16) (g := 29)
      (by decide) (dedupIdx (expanded cA) (expanded_lt cA)) B.ωA
      (outcADat R hout (admissibleInput y)) c.1.1 (shdP_outcTA R (outcWitness_of_adm R hout (admissibleInput y).val (admissibleInput y).property) (jOutcCoinsToRand c l2)) (shdP_outcTA_rows_len (Rp := R) (outcWitness_of_adm R hout (admissibleInput y).val (admissibleInput y).property) (jOutcCoinsToRand c l2)) (output_a_rows R hout (admissibleInput y) c l2)
      (shdP_outcTA_colsHonest (Rp := R) (outcWitness_of_adm R hout (admissibleInput y).val (admissibleInput y).property) (jOutcCoinsToRand c l2)) (shdP_outcTA_cols_canon R (outcWitness_of_adm R hout (admissibleInput y).val (admissibleInput y).property) (jOutcCoinsToRand c l2)) q

theorem output_h_column (tag : MTag) (R : ClassifyRunPublicP shieldS0) (hout : R.out.Valid)
    (wd : Dig) (row v : ℕ) (gamma alpha : Fp2) (D : AHDraws)
    (clA accH : List Block.ZClaim)
    (hlen : (accH ++ [outputSum]).length = 10)
    (haudA : auditClaims clA (2 ^ 12) 76 (List.range' 16 58) none 74 = .ok ())
    (haudH : auditClaims (accH ++ [outputSum]) (2 ^ 12) 38 (List.range' 18 18) (some (16, 17)) 36 = .ok ())
    (hopA : openingAuditOk D.lamsA D.proxA 76 74 = true)
    (hopH : openingAuditOk D.lamsH D.proxH 38 36 = true)
    (y : AdmissibleFor R v)
    (c : PcsAHCoins GF ⟨shdP_outcASpec, shdP_outcHSpec⟩)
    (l2 : SegL2Coins GF shdP_K (shdP_L2Spec ⟨27, by decide⟩)) (j : Fin 256) :
    (shdP_outcTH R (outcWitness_of_adm R hout (admissibleInput y).val (admissibleInput y).property) (jOutcCoinsToRand c l2) gamma alpha).cols (D.idxH j).val =
      readH D.idxA D.idxH j ((outputData tag R hout wd row v gamma alpha D clA accH hlen haudA haudH hopA hopH).view y c) := by
  let cA := SolB1DIndices.complete14 D.idxA
  let cH := SolB1DIndices.complete14 D.idxH
  let B := pcsAHData_of_audit (Dt := AdmissibleFor R v) 12 2 16 29 16 9 (by decide)
      (expanded cA) (expanded_length cA) (expanded_lt cA) clA haudA D.proxA
      (determinant_of_audit D.lamsA D.proxA 76 74 hopA)
      (fun y => outcADat R hout (admissibleInput y))
      (expanded cH) (expanded_length cH) (expanded_lt cH) (accH ++ [outputSum]) hlen haudH D.proxH
      (determinant_of_audit D.lamsH D.proxH 38 36 hopH)
      (fun y => outcHDat R hout gamma alpha (admissibleInput y))
      (output_hsum tag R hout wd row v gamma alpha accH hlen haudH)
  let q := dedupFind (expanded cH) (D.idxH j).val (expanded_covers cH j)
  have hj := dedupIdx_dedupFind (expanded cH) (expanded_lt cH) (D.idxH j).val (expanded_covers cH j)
  have hread := readH_cast_view D.idxA D.idxH j B y c
  apply Eq.trans ?_ hread.symm
  calc
    _ = (shdP_outcTH R (outcWitness_of_adm R hout (admissibleInput y).val (admissibleInput y).property) (jOutcCoinsToRand c l2) gamma alpha).cols (dedupIdx (expanded cH) (expanded_lt cH) q).val := congrArg _ hj.symm
    _ = _ := hCol_eq_view (logN := 12) (lr := 2) (d := 16) (g := 9)
      (by decide) (dedupIdx (expanded cH) (expanded_lt cH)) B.ωH
      (outcHDat R hout gamma alpha (admissibleInput y)) c.1.2 (shdP_outcTH R (outcWitness_of_adm R hout (admissibleInput y).val (admissibleInput y).property) (jOutcCoinsToRand c l2) gamma alpha) (shdP_outcTH_rows_len (Rp := R) (outcWitness_of_adm R hout (admissibleInput y).val (admissibleInput y).property) (jOutcCoinsToRand c l2) gamma alpha) (output_h_rows R hout gamma alpha (admissibleInput y) c l2)
      (shdP_outcTH_colsHonest (Rp := R) (outcWitness_of_adm R hout (admissibleInput y).val (admissibleInput y).property) (jOutcCoinsToRand c l2) gamma alpha) (shdP_outcTH_cols_canon R (outcWitness_of_adm R hout (admissibleInput y).val (admissibleInput y).property) (jOutcCoinsToRand c l2) gamma alpha) q


/-- Exact salted-leaf payloads on the original sampled columns. -/
theorem input_a_leaf_bytes (tag : MTag) (R : ClassifyRunPublicP shieldS0) (emb : Dig) (row : ℕ)
    (ch : List Fp2) (hV : R.inp.V = 131072) (v : ℕ) (D : AHDraws)
    (clA accH : List Block.ZClaim)
    (hlen : (accH ++ [inputSum]).length = 4)
    (haudA : auditClaims clA (2 ^ 12) 41 (List.range' 33 6) none 39 = .ok ())
    (haudH : auditClaims (accH ++ [inputSum]) (2 ^ 12) 76 (List.range' 68 6) (some (66, 67)) 74 = .ok ())
    (hopA : openingAuditOk D.lamsA D.proxA 41 39 = true)
    (hopH : openingAuditOk D.lamsH D.proxH 76 74 = true)
    (y : AdmissibleFor R v) (base : IncRandU1)
    (c : PcsAHCoins GF ⟨shdP_incASpec, shdP_incHSpec⟩)
    (l2 : SegL2Coins GF shdP_K (shdP_L2Spec ⟨0, by decide⟩)) (j : Fin 256) :
    ((shdP_incTA y.val (jIncCoinsToRand base c l2).toR13).salts (D.idxA j).val).toList ++ colBytes ((shdP_incTA y.val (jIncCoinsToRand base c l2).toR13).cols (D.idxA j).val) =
      (((inputData tag R emb row ch hV v D clA accH hlen haudA haudH hopA hopH).view y c).2.1 (D.idxA j)).toList ++ colBytes (readA D.idxA D.idxH j ((inputData tag R emb row ch hV v D clA accH hlen haudA haudH hopA hopH).view y c)) := by
  rw [input_a_salt y.val base c l2 (D.idxA j).val (D.idxA j).isLt]
  exact congrArg (fun xs : List Fp => (c.2.1 (D.idxA j)).toList ++ colBytes xs)
    (input_a_column tag R emb row ch hV v D clA accH hlen haudA haudH hopA hopH y base c l2 j)

theorem input_h_leaf_bytes (tag : MTag) (R : ClassifyRunPublicP shieldS0) (emb : Dig) (row : ℕ)
    (ch : List Fp2) (hV : R.inp.V = 131072) (v : ℕ) (D : AHDraws)
    (clA accH : List Block.ZClaim)
    (hlen : (accH ++ [inputSum]).length = 4)
    (haudA : auditClaims clA (2 ^ 12) 41 (List.range' 33 6) none 39 = .ok ())
    (haudH : auditClaims (accH ++ [inputSum]) (2 ^ 12) 76 (List.range' 68 6) (some (66, 67)) 74 = .ok ())
    (hopA : openingAuditOk D.lamsA D.proxA 41 39 = true)
    (hopH : openingAuditOk D.lamsH D.proxH 76 74 = true)
    (y : AdmissibleFor R v) (base : IncRandU1)
    (c : PcsAHCoins GF ⟨shdP_incASpec, shdP_incHSpec⟩)
    (l2 : SegL2Coins GF shdP_K (shdP_L2Spec ⟨0, by decide⟩)) (j : Fin 256) :
    ((shdP_incTH R emb y.val (jIncCoinsToRand base c l2).toR13 ch).salts (D.idxH j).val).toList ++ colBytes ((shdP_incTH R emb y.val (jIncCoinsToRand base c l2).toR13 ch).cols (D.idxH j).val) =
      (((inputData tag R emb row ch hV v D clA accH hlen haudA haudH hopA hopH).view y c).2.2 (D.idxH j)).toList ++ colBytes (readH D.idxA D.idxH j ((inputData tag R emb row ch hV v D clA accH hlen haudA haudH hopA hopH).view y c)) := by
  rw [input_h_salt R emb ch y.val base c l2 (D.idxH j).val (D.idxH j).isLt]
  exact congrArg (fun xs : List Fp => (c.2.2 (D.idxH j)).toList ++ colBytes xs)
    (input_h_column tag R emb row ch hV v D clA accH hlen haudA haudH hopA hopH y base c l2 j)

theorem output_a_leaf_bytes (tag : MTag) (R : ClassifyRunPublicP shieldS0) (hout : R.out.Valid)
    (wd : Dig) (row v : ℕ) (gamma alpha : Fp2) (D : AHDraws)
    (clA accH : List Block.ZClaim)
    (hlen : (accH ++ [outputSum]).length = 10)
    (haudA : auditClaims clA (2 ^ 12) 76 (List.range' 16 58) none 74 = .ok ())
    (haudH : auditClaims (accH ++ [outputSum]) (2 ^ 12) 38 (List.range' 18 18) (some (16, 17)) 36 = .ok ())
    (hopA : openingAuditOk D.lamsA D.proxA 76 74 = true)
    (hopH : openingAuditOk D.lamsH D.proxH 38 36 = true)
    (y : AdmissibleFor R v)
    (c : PcsAHCoins GF ⟨shdP_outcASpec, shdP_outcHSpec⟩)
    (l2 : SegL2Coins GF shdP_K (shdP_L2Spec ⟨27, by decide⟩)) (j : Fin 256) :
    ((shdP_outcTA R (outcWitness_of_adm R hout (admissibleInput y).val (admissibleInput y).property) (jOutcCoinsToRand c l2)).salts (D.idxA j).val).toList ++ colBytes ((shdP_outcTA R (outcWitness_of_adm R hout (admissibleInput y).val (admissibleInput y).property) (jOutcCoinsToRand c l2)).cols (D.idxA j).val) =
      (((outputData tag R hout wd row v gamma alpha D clA accH hlen haudA haudH hopA hopH).view y c).2.1 (D.idxA j)).toList ++ colBytes (readA D.idxA D.idxH j ((outputData tag R hout wd row v gamma alpha D clA accH hlen haudA haudH hopA hopH).view y c)) := by
  rw [output_a_salt R hout (admissibleInput y) c l2 (D.idxA j).val (D.idxA j).isLt]
  exact congrArg (fun xs : List Fp => (c.2.1 (D.idxA j)).toList ++ colBytes xs)
    (output_a_column tag R hout wd row v gamma alpha D clA accH hlen haudA haudH hopA hopH y c l2 j)

theorem output_h_leaf_bytes (tag : MTag) (R : ClassifyRunPublicP shieldS0) (hout : R.out.Valid)
    (wd : Dig) (row v : ℕ) (gamma alpha : Fp2) (D : AHDraws)
    (clA accH : List Block.ZClaim)
    (hlen : (accH ++ [outputSum]).length = 10)
    (haudA : auditClaims clA (2 ^ 12) 76 (List.range' 16 58) none 74 = .ok ())
    (haudH : auditClaims (accH ++ [outputSum]) (2 ^ 12) 38 (List.range' 18 18) (some (16, 17)) 36 = .ok ())
    (hopA : openingAuditOk D.lamsA D.proxA 76 74 = true)
    (hopH : openingAuditOk D.lamsH D.proxH 38 36 = true)
    (y : AdmissibleFor R v)
    (c : PcsAHCoins GF ⟨shdP_outcASpec, shdP_outcHSpec⟩)
    (l2 : SegL2Coins GF shdP_K (shdP_L2Spec ⟨27, by decide⟩)) (j : Fin 256) :
    ((shdP_outcTH R (outcWitness_of_adm R hout (admissibleInput y).val (admissibleInput y).property) (jOutcCoinsToRand c l2) gamma alpha).salts (D.idxH j).val).toList ++ colBytes ((shdP_outcTH R (outcWitness_of_adm R hout (admissibleInput y).val (admissibleInput y).property) (jOutcCoinsToRand c l2) gamma alpha).cols (D.idxH j).val) =
      (((outputData tag R hout wd row v gamma alpha D clA accH hlen haudA haudH hopA hopH).view y c).2.2 (D.idxH j)).toList ++ colBytes (readH D.idxA D.idxH j ((outputData tag R hout wd row v gamma alpha D clA accH hlen haudA haudH hopA hopH).view y c)) := by
  rw [output_h_salt R hout gamma alpha (admissibleInput y) c l2 (D.idxH j).val (D.idxH j).isLt]
  exact congrArg (fun xs : List Fp => (c.2.2 (D.idxH j)).toList ++ colBytes xs)
    (output_h_column tag R hout wd row v gamma alpha D clA accH hlen haudA haudH hopA hopH y c l2 j)


open ZK60.Lib.SegmentRun.JHonest.AdmTokSJ

noncomputable def fixtureOutputCoins : PcsAHCoins GF ⟨shdP_outcASpec, shdP_outcHSpec⟩ :=
  ((default, default), (fun _ => zeroDig, fun _ => zeroDig))

noncomputable def fixtureOutputL2 : SegL2Coins GF shdP_K (shdP_L2Spec ⟨27, by decide⟩) :=
  (default, fun _ => zeroDig)

theorem fixture_input_a (j : Fin 256) :
    (shdP_incTA fixtureInput.val (jIncCoinsToRand fixtureBase fixtureCoins fixtureL2).toR13).cols (fixtureInputDraws.idxA j).val =
      readA fixtureInputDraws.idxA fixtureInputDraws.idxH j ((fixtureInputData).view fixtureInput fixtureCoins) :=
  input_a_column SolB1DEncoder.fixtureTag admRunS zeroDig 128 ([Block.fp2U, Fp2.one, Fp2.one] ++ List.replicate 12 Fp2.zero) admRunS_V 0 fixtureInputDraws (fixtureClaims 33 3) (fixtureClaims 68 3) fixture_input_len fixture_input_auditA fixture_input_auditH fixture_input_openA fixture_input_openH fixtureInput fixtureBase fixtureCoins fixtureL2 j

theorem fixture_input_h (j : Fin 256) :
    (shdP_incTH admRunS zeroDig fixtureInput.val (jIncCoinsToRand fixtureBase fixtureCoins fixtureL2).toR13 ([Block.fp2U, Fp2.one, Fp2.one] ++ List.replicate 12 Fp2.zero)).cols (fixtureInputDraws.idxH j).val =
      readH fixtureInputDraws.idxA fixtureInputDraws.idxH j ((fixtureInputData).view fixtureInput fixtureCoins) :=
  input_h_column SolB1DEncoder.fixtureTag admRunS zeroDig 128 ([Block.fp2U, Fp2.one, Fp2.one] ++ List.replicate 12 Fp2.zero) admRunS_V 0 fixtureInputDraws (fixtureClaims 33 3) (fixtureClaims 68 3) fixture_input_len fixture_input_auditA fixture_input_auditH fixture_input_openA fixture_input_openH fixtureInput fixtureBase fixtureCoins fixtureL2 j

theorem fixture_output_a (j : Fin 256) :
    (shdP_outcTA admRunS (outcWitness_of_adm admRunS admRunS_outValid (admissibleInput fixtureInput).val (admissibleInput fixtureInput).property) (jOutcCoinsToRand fixtureOutputCoins fixtureOutputL2)).cols (fixtureOutputDraws.idxA j).val =
      readA fixtureOutputDraws.idxA fixtureOutputDraws.idxH j ((fixtureOutputData).view fixtureInput fixtureOutputCoins) :=
  output_a_column SolB1DEncoder.fixtureTag admRunS admRunS_outValid zeroDig 128 0 Fp2.one Block.fp2U fixtureOutputDraws (fixtureClaims 16 29) (fixtureClaims 18 9) fixture_output_len fixture_output_auditA fixture_output_auditH fixture_output_openA fixture_output_openH fixtureInput fixtureOutputCoins fixtureOutputL2 j

theorem fixture_output_h (j : Fin 256) :
    (shdP_outcTH admRunS (outcWitness_of_adm admRunS admRunS_outValid (admissibleInput fixtureInput).val (admissibleInput fixtureInput).property) (jOutcCoinsToRand fixtureOutputCoins fixtureOutputL2) Fp2.one Block.fp2U).cols (fixtureOutputDraws.idxH j).val =
      readH fixtureOutputDraws.idxA fixtureOutputDraws.idxH j ((fixtureOutputData).view fixtureInput fixtureOutputCoins) :=
  output_h_column SolB1DEncoder.fixtureTag admRunS admRunS_outValid zeroDig 128 0 Fp2.one Block.fp2U fixtureOutputDraws (fixtureClaims 16 29) (fixtureClaims 18 9) fixture_output_len fixture_output_auditA fixture_output_auditH fixture_output_openA fixture_output_openH fixtureInput fixtureOutputCoins fixtureOutputL2 j

noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := classifySpecP admRunS admTokS = some 0 ∧
    auditClaims (fixtureClaims 33 3) (2 ^ 12) 41 (List.range' 33 6) none 39 = .ok () ∧
    auditClaims (fixtureClaims 18 9 ++ [outputSum]) (2 ^ 12) 38 (List.range' 18 18) (some (16, 17)) 36 = .ok ()
  honestAccepts _ :=
    (∀ j : Fin 256, (shdP_incTA fixtureInput.val (jIncCoinsToRand fixtureBase fixtureCoins fixtureL2).toR13).cols (fixtureInputDraws.idxA j).val =
      readA fixtureInputDraws.idxA fixtureInputDraws.idxH j ((fixtureInputData).view fixtureInput fixtureCoins)) ∧
    (∀ j : Fin 256, (shdP_incTH admRunS zeroDig fixtureInput.val (jIncCoinsToRand fixtureBase fixtureCoins fixtureL2).toR13 ([Block.fp2U, Fp2.one, Fp2.one] ++ List.replicate 12 Fp2.zero)).cols (fixtureInputDraws.idxH j).val =
      readH fixtureInputDraws.idxA fixtureInputDraws.idxH j ((fixtureInputData).view fixtureInput fixtureCoins)) ∧
    (∀ j : Fin 256, (shdP_outcTA admRunS (outcWitness_of_adm admRunS admRunS_outValid (admissibleInput fixtureInput).val (admissibleInput fixtureInput).property) (jOutcCoinsToRand fixtureOutputCoins fixtureOutputL2)).cols (fixtureOutputDraws.idxA j).val =
      readA fixtureOutputDraws.idxA fixtureOutputDraws.idxH j ((fixtureOutputData).view fixtureInput fixtureOutputCoins)) ∧
    (∀ j : Fin 256, (shdP_outcTH admRunS (outcWitness_of_adm admRunS admRunS_outValid (admissibleInput fixtureInput).val (admissibleInput fixtureInput).property) (jOutcCoinsToRand fixtureOutputCoins fixtureOutputL2) Fp2.one Block.fp2U).cols (fixtureOutputDraws.idxH j).val =
      readH fixtureOutputDraws.idxA fixtureOutputDraws.idxH j ((fixtureOutputData).view fixtureInput fixtureOutputCoins)) ∧
    ((((shdP_incTA admTokS (jIncCoinsToRand fixtureBase fixtureCoins fixtureL2).toR13).rows.getD 0 []).getD 4096 Fp.zero).toGF) ≠ 0

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), ⟨admTokS_admissible, fixture_input_auditA, fixture_output_auditH⟩,
    fixture_input_a, fixture_input_h, fixture_output_a, fixture_output_h, fixture_wrong_pad⟩

end ZK60.Lib.SegmentRun.JPrivacy.SolB1DAHRead
