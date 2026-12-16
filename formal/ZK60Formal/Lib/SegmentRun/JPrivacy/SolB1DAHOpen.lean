/-
Complete retained endpoint openings from native auxiliary views.
Grouped and proximity vectors reuse the audited reconstruction theorem;
columns are restored in the original sampled order, including repetitions.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.SolB1DAHRead

set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 400000

namespace ZK60.Lib.SegmentRun.JPrivacy.SolB1DAHOpen

open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Exec.StageV ZK60.HonestShield
open ZK60.HonestShieldU1 ZK60.ProtocolClassify ZK60.RunShape ZK60.RunShape.Shield
open ZK60.Circuit (GF)
open ZK60.HonestOpen ZK60.HonestClassify
open ZK60.Lib.SegmentRun.JPrivacy.ShieldProtocolBridge (AdmissibleFor)
open ZK60.Lib.SegmentRun.JPrivacy.CompleteNativeCoinsBridge
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DAHData
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DAHRows
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DAHRead

/-- The audited auxiliary opening, before restoring the original sample list. -/
noncomputable def auxA {dA gA dH gH : ℕ}
    (D : AHDraws) (cl : List Block.ZClaim)
    (haud : auditClaims cl (2 ^ 12) (dA + 2 * gA + 2) (List.range' dA (2 * gA)) none (dA + 2 * gA) = .ok ())
    (tree : MerkleLevels 14)
    (v : PcsAHView GF shdP_K ⟨mkStdSpec 12 2 dA gA, mkStdSpec 12 2 dH gH⟩ 256 256) : Block.OpeningZk :=
  let cA := SolB1DIndices.complete14 D.idxA
  let cH := SolB1DIndices.complete14 D.idxH
  let w := pcsAHViewCast rfl (expanded_count cA).symm (expanded_count cH).symm v
  stdOpenRecon 12 2 dA gA (expanded cA) (expanded_lt cA) cl haud D.lamsA tree (w.1.1, w.2.1)

noncomputable def auxH {dA gA dH gH : ℕ}
    (D : AHDraws) (cl : List Block.ZClaim) (hlen : cl.length = gH + 1)
    (haud : auditClaims cl (2 ^ 12) (dH + 2 + 2 * gH + 2) (List.range' (dH + 2) (2 * gH))
      (some (dH, dH + 1)) (dH + 2 + 2 * gH) = .ok ())
    (tree : MerkleLevels 14)
    (v : PcsAHView GF shdP_K ⟨mkStdSpec 12 2 dA gA, mkStdSpec 12 2 dH gH⟩ 256 256) : Block.OpeningZk :=
  let cA := SolB1DIndices.complete14 D.idxA
  let cH := SolB1DIndices.complete14 D.idxH
  let w := pcsAHViewCast rfl (expanded_count cA).symm (expanded_count cH).symm v
  hOpenRecon 12 2 dH gH (expanded cH) (expanded_lt cH) cl hlen haud D.lamsH tree w.1.2 w.2.2

/-- Pure A reconstruction at the original ordered, possibly repeated sample. -/
noncomputable def openA {dA gA dH gH : ℕ}
    (D : AHDraws) (cl : List Block.ZClaim)
    (haud : auditClaims cl (2 ^ 12) (dA + 2 * gA + 2) (List.range' dA (2 * gA)) none (dA + 2 * gA) = .ok ())
    (tree : MerkleLevels 14)
    (v : PcsAHView GF shdP_K ⟨mkStdSpec 12 2 dA gA, mkStdSpec 12 2 dH gH⟩ 256 256) : Block.OpeningZk :=
  let a := auxA D cl haud tree v
  { a with columns := List.ofFn fun j : Fin 256 =>
      ofOCol ((D.idxA j).val, readA D.idxA D.idxH j v, v.2.1 (D.idxA j), tree.pathD (D.idxA j).val) }

/-- Pure H reconstruction at the original ordered, possibly repeated sample. -/
noncomputable def openH {dA gA dH gH : ℕ}
    (D : AHDraws) (cl : List Block.ZClaim) (hlen : cl.length = gH + 1)
    (haud : auditClaims cl (2 ^ 12) (dH + 2 + 2 * gH + 2) (List.range' (dH + 2) (2 * gH))
      (some (dH, dH + 1)) (dH + 2 + 2 * gH) = .ok ())
    (tree : MerkleLevels 14)
    (v : PcsAHView GF shdP_K ⟨mkStdSpec 12 2 dA gA, mkStdSpec 12 2 dH gH⟩ 256 256) : Block.OpeningZk :=
  let a := auxH D cl hlen haud tree v
  { a with columns := List.ofFn fun j : Fin 256 =>
      ofOCol ((D.idxH j).val, readH D.idxA D.idxH j v, v.2.2 (D.idxH j), tree.pathD (D.idxH j).val) }

/-- The exact table-based opening fields, in the actual sampled order. -/
noncomputable def tableOpen (rows : ℕ) (T : Table) (cl : List Block.ZClaim)
    (lams prox : List Fp2) (idx : Fin 256 → Fin (2 ^ 14)) (tree : MerkleLevels 14) : Block.OpeningZk :=
  ⟨(groupRhosAux rows (pGroups shdP_stgPrm T (cl.map toZClaim)) lams).map
      (fun rho => combVec (4096 + 256) rho T.rows),
    combVec (4096 + 256) prox T.rows,
    List.ofFn fun j : Fin 256 => ofOCol ((idx j).val, T.cols (idx j).val, T.salts (idx j).val, tree.pathD (idx j).val)⟩

theorem opening_eq (a b : Block.OpeningZk)
    (hv : a.groupVecs = b.groupVecs) (hp : a.proxVec = b.proxVec) (hc : a.columns = b.columns) : a = b := by
  cases a; cases b
  cases hv; cases hp; cases hc
  rfl

theorem auxA_cast_view {Dt : Type} {dA gA dH gH : ℕ}
    (D : AHDraws) (cl : List Block.ZClaim)
    (haud : auditClaims cl (2 ^ 12) (dA + 2 * gA + 2) (List.range' dA (2 * gA)) none (dA + 2 * gA) = .ok ()) (tree : MerkleLevels 14)
    (B : PcsAHData GF shdP_K Dt ⟨mkStdSpec 12 2 dA gA, mkStdSpec 12 2 dH gH⟩
      (nodupCols (expanded (SolB1DIndices.complete14 D.idxA))).length
      (nodupCols (expanded (SolB1DIndices.complete14 D.idxH))).length)
    (y : Dt) (c : PcsAHCoins GF ⟨mkStdSpec 12 2 dA gA, mkStdSpec 12 2 dH gH⟩) :
    auxA D cl haud tree ((pcsAHDataCast rfl
      (expanded_count (SolB1DIndices.complete14 D.idxA)) (expanded_count (SolB1DIndices.complete14 D.idxH)) B).view y c)
      = stdOpenRecon 12 2 dA gA (expanded (SolB1DIndices.complete14 D.idxA)) (expanded_lt (SolB1DIndices.complete14 D.idxA)) cl haud D.lamsA tree ((B.view y c).1.1, (B.view y c).2.1) := by
  unfold auxA
  dsimp only
  have hcast := pcsAHDataCast_view (S₁ := ⟨mkStdSpec 12 2 dA gA, mkStdSpec 12 2 dH gH⟩)
    (S₂ := ⟨mkStdSpec 12 2 dA gA, mkStdSpec 12 2 dH gH⟩) rfl rfl (expanded_count (SolB1DIndices.complete14 D.idxA)) (expanded_count (SolB1DIndices.complete14 D.idxA)).symm
      (expanded_count (SolB1DIndices.complete14 D.idxH)) (expanded_count (SolB1DIndices.complete14 D.idxH)).symm B y c
  rw [hcast]

theorem auxH_cast_view {Dt : Type} {dA gA dH gH : ℕ}
    (D : AHDraws) (cl : List Block.ZClaim) (hlen : cl.length = gH + 1)
    (haud : auditClaims cl (2 ^ 12) (dH + 2 + 2 * gH + 2) (List.range' (dH + 2) (2 * gH)) (some (dH, dH + 1)) (dH + 2 + 2 * gH) = .ok ()) (tree : MerkleLevels 14)
    (B : PcsAHData GF shdP_K Dt ⟨mkStdSpec 12 2 dA gA, mkStdSpec 12 2 dH gH⟩
      (nodupCols (expanded (SolB1DIndices.complete14 D.idxA))).length
      (nodupCols (expanded (SolB1DIndices.complete14 D.idxH))).length)
    (y : Dt) (c : PcsAHCoins GF ⟨mkStdSpec 12 2 dA gA, mkStdSpec 12 2 dH gH⟩) :
    auxH D cl hlen haud tree ((pcsAHDataCast rfl
      (expanded_count (SolB1DIndices.complete14 D.idxA)) (expanded_count (SolB1DIndices.complete14 D.idxH)) B).view y c)
      = hOpenRecon 12 2 dH gH (expanded (SolB1DIndices.complete14 D.idxH)) (expanded_lt (SolB1DIndices.complete14 D.idxH)) cl hlen haud D.lamsH tree (B.view y c).1.2 (B.view y c).2.2 := by
  unfold auxH
  dsimp only
  have hcast := pcsAHDataCast_view (S₁ := ⟨mkStdSpec 12 2 dA gA, mkStdSpec 12 2 dH gH⟩)
    (S₂ := ⟨mkStdSpec 12 2 dA gA, mkStdSpec 12 2 dH gH⟩) rfl rfl (expanded_count (SolB1DIndices.complete14 D.idxA)) (expanded_count (SolB1DIndices.complete14 D.idxA)).symm
      (expanded_count (SolB1DIndices.complete14 D.idxH)) (expanded_count (SolB1DIndices.complete14 D.idxH)).symm B y c
  rw [hcast]

theorem input_a_opening (tag : MTag) (R : ClassifyRunPublicP shieldS0) (emb : Dig) (row : ℕ)
    (ch : List Fp2) (hV : R.inp.V = 131072) (v : ℕ) (D : AHDraws)
    (clA accH : List Block.ZClaim)
    (hlen : (accH ++ [inputSum]).length = 4)
    (haudA : auditClaims clA (2 ^ 12) 41 (List.range' 33 6) none 39 = .ok ())
    (haudH : auditClaims (accH ++ [inputSum]) (2 ^ 12) 76 (List.range' 68 6) (some (66, 67)) 74 = .ok ())
    (hopA : openingAuditOk D.lamsA D.proxA 41 39 = true)
    (hopH : openingAuditOk D.lamsH D.proxH 76 74 = true)
    (y : AdmissibleFor R v) (base : IncRandU1)
    (c : PcsAHCoins GF ⟨shdP_incASpec, shdP_incHSpec⟩)
    (l2 : SegL2Coins GF shdP_K (shdP_L2Spec ⟨0, by decide⟩))
    (cl : List Block.ZClaim) (hparts : cl.map Block.ZClaim.parts = clA.map Block.ZClaim.parts)
    (hLams : clA.length = D.lamsA.length) (hProx : D.proxA.length = 41)
    (tree : MerkleLevels 14) :
    tableOpen 41 (shdP_incTA y.val (jIncCoinsToRand base c l2).toR13) cl D.lamsA D.proxA D.idxA tree =
      openA D clA haudA tree ((inputData tag R emb row ch hV v D clA accH hlen haudA haudH hopA hopH).view y c) := by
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
  have hread := auxA_cast_view D clA haudA tree B y c
  let DA := stdPcsData_of_audit (Dt := AdmissibleFor R v) 12 2 33 3 (by decide)
    (expanded cA) (expanded_length cA) (expanded_lt cA) clA haudA D.proxA
    (determinant_of_audit D.lamsA D.proxA 41 39 hopA) (fun y => incADat y.val)
  have hview : ((B.view y c).1.1, (B.view y c).2.1) = DA.view y (c.1.1, c.2.1) := rfl
  rw [hview] at hread
  have hold := stdOpen_of_view (Dt := AdmissibleFor R v) 12 2 33 3 (by decide) shdP_stgPrm rfl rfl rfl
    (expanded cA) (expanded_length cA) (expanded_lt cA) cl clA hparts haudA
    D.lamsA D.proxA (by rw [groupZclaims_count, List.length_map]; exact hLams) hProx
    (determinant_of_audit D.lamsA D.proxA 41 39 hopA)
    (fun y : AdmissibleFor R v => incADat y.val) y (c.1.1, c.2.1) (shdP_incTA y.val (jIncCoinsToRand base c l2).toR13)
    (shdP_incTA_rows_len y.val (jIncCoinsToRand base c l2).toR13) (input_a_rows y.val base c l2) (shdP_incTA_colsHonest y.val (jIncCoinsToRand base c l2).toR13) (shdP_incTA_cols_canon y.val (jIncCoinsToRand base c l2).toR13)
    (fun j hj => input_a_salt y.val base c l2 j hj) tree
  have haux : _ = auxA D clA haudA tree
      ((inputData tag R emb row ch hV v D clA accH hlen haudA haudH hopA hopH).view y c) :=
    hold.trans hread.symm
  have hvec := congrArg Block.OpeningZk.groupVecs haux
  have hprox := congrArg Block.OpeningZk.proxVec haux
  dsimp only at hprox
  rw [show shdP_stgPrm.n + shdP_stgPrm.qPad = 4096 + 256 from rfl] at hprox
  unfold tableOpen openA
  dsimp only
  refine opening_eq _ _ ?_ ?_ ?_
  · dsimp only
    exact hvec
  · dsimp only
    exact hprox
  · dsimp only
    apply congrArg List.ofFn
    funext j
    rw [input_a_column tag R emb row ch hV v D clA accH hlen haudA haudH hopA hopH y base c l2 j, input_a_salt y.val base c l2 (D.idxA j).val (D.idxA j).isLt]
    rfl

theorem input_h_opening (tag : MTag) (R : ClassifyRunPublicP shieldS0) (emb : Dig) (row : ℕ)
    (ch : List Fp2) (hV : R.inp.V = 131072) (v : ℕ) (D : AHDraws)
    (clA accH : List Block.ZClaim)
    (hlen : (accH ++ [inputSum]).length = 4)
    (haudA : auditClaims clA (2 ^ 12) 41 (List.range' 33 6) none 39 = .ok ())
    (haudH : auditClaims (accH ++ [inputSum]) (2 ^ 12) 76 (List.range' 68 6) (some (66, 67)) 74 = .ok ())
    (hopA : openingAuditOk D.lamsA D.proxA 41 39 = true)
    (hopH : openingAuditOk D.lamsH D.proxH 76 74 = true)
    (y : AdmissibleFor R v) (base : IncRandU1)
    (c : PcsAHCoins GF ⟨shdP_incASpec, shdP_incHSpec⟩)
    (l2 : SegL2Coins GF shdP_K (shdP_L2Spec ⟨0, by decide⟩))
    (cl : List Block.ZClaim) (hparts : cl.map Block.ZClaim.parts = (accH ++ [inputSum]).map Block.ZClaim.parts)
    (hLams : (accH ++ [inputSum]).length = D.lamsH.length) (hProx : D.proxH.length = 76)
    (tree : MerkleLevels 14) :
    tableOpen 76 (shdP_incTH R emb y.val (jIncCoinsToRand base c l2).toR13 ch) cl D.lamsH D.proxH D.idxH tree =
      openH D (accH ++ [inputSum]) hlen haudH tree ((inputData tag R emb row ch hV v D clA accH hlen haudA haudH hopA hopH).view y c) := by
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
  have hread := auxH_cast_view D (accH ++ [inputSum]) hlen haudH tree B y c
  have hold := hOpen_of_view 12 2 66 3 (by decide) shdP_stgPrm rfl rfl rfl
    (expanded cH) (expanded_lt cH) cl (accH ++ [inputSum]) hparts hlen haudH
    D.lamsH D.proxH (by rw [groupZclaims_count, List.length_map]; exact hLams) hProx
    (incHDat R emb ch y.val) c.1.2 c.2.2 (shdP_incTH R emb y.val (jIncCoinsToRand base c l2).toR13 ch)
    (shdP_incTH_rows_len (Rp := R) (embDigest := emb) y.val (jIncCoinsToRand base c l2).toR13 ch) (input_h_rows R emb ch y.val base c l2) (shdP_incTH_colsHonest (Rp := R) (embDigest := emb) y.val (jIncCoinsToRand base c l2).toR13 ch) (shdP_incTH_cols_canon R emb y.val (jIncCoinsToRand base c l2).toR13 ch)
    (fun j hj => input_h_salt R emb ch y.val base c l2 j hj) tree
  have haux : _ = auxH D (accH ++ [inputSum]) hlen haudH tree
      ((inputData tag R emb row ch hV v D clA accH hlen haudA haudH hopA hopH).view y c) := hold.trans hread.symm
  have hvec := congrArg Block.OpeningZk.groupVecs haux
  have hprox := congrArg Block.OpeningZk.proxVec haux
  dsimp only at hprox
  rw [show shdP_stgPrm.n + shdP_stgPrm.qPad = 4096 + 256 from rfl] at hprox
  unfold tableOpen openH
  dsimp only
  refine opening_eq _ _ ?_ ?_ ?_
  · dsimp only
    exact hvec
  · dsimp only
    exact hprox
  · dsimp only
    apply congrArg List.ofFn
    funext j
    rw [input_h_column tag R emb row ch hV v D clA accH hlen haudA haudH hopA hopH y base c l2 j, input_h_salt R emb ch y.val base c l2 (D.idxH j).val (D.idxH j).isLt]
    rfl

theorem output_a_opening (tag : MTag) (R : ClassifyRunPublicP shieldS0) (hout : R.out.Valid)
    (wd : Dig) (row v : ℕ) (gamma alpha : Fp2) (D : AHDraws)
    (clA accH : List Block.ZClaim)
    (hlen : (accH ++ [outputSum]).length = 10)
    (haudA : auditClaims clA (2 ^ 12) 76 (List.range' 16 58) none 74 = .ok ())
    (haudH : auditClaims (accH ++ [outputSum]) (2 ^ 12) 38 (List.range' 18 18) (some (16, 17)) 36 = .ok ())
    (hopA : openingAuditOk D.lamsA D.proxA 76 74 = true)
    (hopH : openingAuditOk D.lamsH D.proxH 38 36 = true)
    (y : AdmissibleFor R v)
    (c : PcsAHCoins GF ⟨shdP_outcASpec, shdP_outcHSpec⟩)
    (l2 : SegL2Coins GF shdP_K (shdP_L2Spec ⟨27, by decide⟩))
    (cl : List Block.ZClaim) (hparts : cl.map Block.ZClaim.parts = clA.map Block.ZClaim.parts)
    (hLams : clA.length = D.lamsA.length) (hProx : D.proxA.length = 76)
    (tree : MerkleLevels 14) :
    tableOpen 76 (shdP_outcTA R (outcWitness_of_adm R hout (admissibleInput y).val (admissibleInput y).property) (jOutcCoinsToRand c l2)) cl D.lamsA D.proxA D.idxA tree =
      openA D clA haudA tree ((outputData tag R hout wd row v gamma alpha D clA accH hlen haudA haudH hopA hopH).view y c) := by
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
  have hread := auxA_cast_view D clA haudA tree B y c
  have hold := stdOpen_of_view (Dt := AdmissibleFor R v) 12 2 16 29 (by decide) shdP_stgPrm rfl rfl rfl
    (expanded cA) (expanded_length cA) (expanded_lt cA) cl clA hparts haudA
    D.lamsA D.proxA (by rw [groupZclaims_count, List.length_map]; exact hLams) hProx
    (determinant_of_audit D.lamsA D.proxA 76 74 hopA)
    (fun y : AdmissibleFor R v => outcADat R hout (admissibleInput y)) y (c.1.1, c.2.1) (shdP_outcTA R (outcWitness_of_adm R hout (admissibleInput y).val (admissibleInput y).property) (jOutcCoinsToRand c l2))
    (shdP_outcTA_rows_len (Rp := R) (outcWitness_of_adm R hout (admissibleInput y).val (admissibleInput y).property) (jOutcCoinsToRand c l2)) (output_a_rows R hout (admissibleInput y) c l2) (shdP_outcTA_colsHonest (Rp := R) (outcWitness_of_adm R hout (admissibleInput y).val (admissibleInput y).property) (jOutcCoinsToRand c l2)) (shdP_outcTA_cols_canon R (outcWitness_of_adm R hout (admissibleInput y).val (admissibleInput y).property) (jOutcCoinsToRand c l2))
    (fun j hj => output_a_salt R hout (admissibleInput y) c l2 j hj) tree
  have haux : _ = auxA D clA haudA tree
      ((outputData tag R hout wd row v gamma alpha D clA accH hlen haudA haudH hopA hopH).view y c) := hold.trans hread.symm
  have hvec := congrArg Block.OpeningZk.groupVecs haux
  have hprox := congrArg Block.OpeningZk.proxVec haux
  dsimp only at hprox
  rw [show shdP_stgPrm.n + shdP_stgPrm.qPad = 4096 + 256 from rfl] at hprox
  unfold tableOpen openA
  dsimp only
  refine opening_eq _ _ ?_ ?_ ?_
  · dsimp only
    exact hvec
  · dsimp only
    exact hprox
  · dsimp only
    apply congrArg List.ofFn
    funext j
    rw [output_a_column tag R hout wd row v gamma alpha D clA accH hlen haudA haudH hopA hopH y c l2 j, output_a_salt R hout (admissibleInput y) c l2 (D.idxA j).val (D.idxA j).isLt]
    rfl

theorem output_h_opening (tag : MTag) (R : ClassifyRunPublicP shieldS0) (hout : R.out.Valid)
    (wd : Dig) (row v : ℕ) (gamma alpha : Fp2) (D : AHDraws)
    (clA accH : List Block.ZClaim)
    (hlen : (accH ++ [outputSum]).length = 10)
    (haudA : auditClaims clA (2 ^ 12) 76 (List.range' 16 58) none 74 = .ok ())
    (haudH : auditClaims (accH ++ [outputSum]) (2 ^ 12) 38 (List.range' 18 18) (some (16, 17)) 36 = .ok ())
    (hopA : openingAuditOk D.lamsA D.proxA 76 74 = true)
    (hopH : openingAuditOk D.lamsH D.proxH 38 36 = true)
    (y : AdmissibleFor R v)
    (c : PcsAHCoins GF ⟨shdP_outcASpec, shdP_outcHSpec⟩)
    (l2 : SegL2Coins GF shdP_K (shdP_L2Spec ⟨27, by decide⟩))
    (cl : List Block.ZClaim) (hparts : cl.map Block.ZClaim.parts = (accH ++ [outputSum]).map Block.ZClaim.parts)
    (hLams : (accH ++ [outputSum]).length = D.lamsH.length) (hProx : D.proxH.length = 38)
    (tree : MerkleLevels 14) :
    tableOpen 38 (shdP_outcTH R (outcWitness_of_adm R hout (admissibleInput y).val (admissibleInput y).property) (jOutcCoinsToRand c l2) gamma alpha) cl D.lamsH D.proxH D.idxH tree =
      openH D (accH ++ [outputSum]) hlen haudH tree ((outputData tag R hout wd row v gamma alpha D clA accH hlen haudA haudH hopA hopH).view y c) := by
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
  have hread := auxH_cast_view D (accH ++ [outputSum]) hlen haudH tree B y c
  have hold := hOpen_of_view 12 2 16 9 (by decide) shdP_stgPrm rfl rfl rfl
    (expanded cH) (expanded_lt cH) cl (accH ++ [outputSum]) hparts hlen haudH
    D.lamsH D.proxH (by rw [groupZclaims_count, List.length_map]; exact hLams) hProx
    (outcHDat R hout gamma alpha (admissibleInput y)) c.1.2 c.2.2 (shdP_outcTH R (outcWitness_of_adm R hout (admissibleInput y).val (admissibleInput y).property) (jOutcCoinsToRand c l2) gamma alpha)
    (shdP_outcTH_rows_len (Rp := R) (outcWitness_of_adm R hout (admissibleInput y).val (admissibleInput y).property) (jOutcCoinsToRand c l2) gamma alpha) (output_h_rows R hout gamma alpha (admissibleInput y) c l2) (shdP_outcTH_colsHonest (Rp := R) (outcWitness_of_adm R hout (admissibleInput y).val (admissibleInput y).property) (jOutcCoinsToRand c l2) gamma alpha) (shdP_outcTH_cols_canon R (outcWitness_of_adm R hout (admissibleInput y).val (admissibleInput y).property) (jOutcCoinsToRand c l2) gamma alpha)
    (fun j hj => output_h_salt R hout gamma alpha (admissibleInput y) c l2 j hj) tree
  have haux : _ = auxH D (accH ++ [outputSum]) hlen haudH tree
      ((outputData tag R hout wd row v gamma alpha D clA accH hlen haudA haudH hopA hopH).view y c) := hold.trans hread.symm
  have hvec := congrArg Block.OpeningZk.groupVecs haux
  have hprox := congrArg Block.OpeningZk.proxVec haux
  dsimp only at hprox
  rw [show shdP_stgPrm.n + shdP_stgPrm.qPad = 4096 + 256 from rfl] at hprox
  unfold tableOpen openH
  dsimp only
  refine opening_eq _ _ ?_ ?_ ?_
  · dsimp only
    exact hvec
  · dsimp only
    exact hprox
  · dsimp only
    apply congrArg List.ofFn
    funext j
    rw [output_h_column tag R hout wd row v gamma alpha D clA accH hlen haudA haudH hopA hopH y c l2 j, output_h_salt R hout gamma alpha (admissibleInput y) c l2 (D.idxH j).val (D.idxH j).isLt]
    rfl

theorem openA_indices {dA gA dH gH : ℕ}
    (D : AHDraws) (cl : List Block.ZClaim)
    (haud : auditClaims cl (2 ^ 12) (dA + 2 * gA + 2) (List.range' dA (2 * gA)) none (dA + 2 * gA) = .ok ())
    (tree : MerkleLevels 14)
    (v : PcsAHView GF shdP_K ⟨mkStdSpec 12 2 dA gA, mkStdSpec 12 2 dH gH⟩ 256 256) :
    (openA D cl haud tree v).columns.map Block.Column.j = List.ofFn (fun j : Fin 256 => (D.idxA j).val) := by
  simp only [openA, List.map_ofFn, ofOCol]
  apply congrArg List.ofFn
  funext j
  rfl

theorem auxA_indices {dA gA dH gH : ℕ}
    (D : AHDraws) (cl : List Block.ZClaim)
    (haud : auditClaims cl (2 ^ 12) (dA + 2 * gA + 2) (List.range' dA (2 * gA)) none (dA + 2 * gA) = .ok ())
    (tree : MerkleLevels 14)
    (v : PcsAHView GF shdP_K ⟨mkStdSpec 12 2 dA gA, mkStdSpec 12 2 dH gH⟩ 256 256) :
    (auxA D cl haud tree v).columns.map Block.Column.j = expanded (SolB1DIndices.complete14 D.idxA) := by
  dsimp only [auxA, stdOpenRecon]
  simp only [List.map_map, ofOCol]
  change (expanded (SolB1DIndices.complete14 D.idxA)).attach.map (fun x => x.val) = _
  simpa only [id_eq, List.map_id] using (List.attach_map_val (l := expanded (SolB1DIndices.complete14 D.idxA)) (f := id))

open ZK60.Lib.SegmentRun.JHonest.AdmTokSJ

/-- A concrete cached tree; paths are carried unchanged by both reconstructions. -/
def fixtureTree : (d : ℕ) → MerkleLevels d
  | 0 => .root zeroDig
  | d + 1 => .layer (fun _ => zeroDig) (fixtureTree d)

theorem fixture_input_a_lams : (fixtureClaims 33 3).length = fixtureInputDraws.lamsA.length := by decide +kernel
theorem fixture_input_a_prox : fixtureInputDraws.proxA.length = 41 := by decide +kernel

theorem fixture_input_h_lams : (fixtureClaims 68 3 ++ [inputSum]).length = fixtureInputDraws.lamsH.length := by decide +kernel
theorem fixture_input_h_prox : fixtureInputDraws.proxH.length = 76 := by decide +kernel

theorem fixture_output_a_lams : (fixtureClaims 16 29).length = fixtureOutputDraws.lamsA.length := by decide +kernel
theorem fixture_output_a_prox : fixtureOutputDraws.proxA.length = 76 := by decide +kernel

theorem fixture_output_h_lams : (fixtureClaims 18 9 ++ [outputSum]).length = fixtureOutputDraws.lamsH.length := by decide +kernel
theorem fixture_output_h_prox : fixtureOutputDraws.proxH.length = 38 := by decide +kernel

theorem fixture_input_a_opening (tree : MerkleLevels 14) :
    tableOpen 41 (shdP_incTA fixtureInput.val (jIncCoinsToRand fixtureBase fixtureCoins fixtureL2).toR13) (fixtureClaims 33 3) fixtureInputDraws.lamsA fixtureInputDraws.proxA fixtureInputDraws.idxA tree =
      openA fixtureInputDraws (fixtureClaims 33 3) fixture_input_auditA tree ((fixtureInputData).view fixtureInput fixtureCoins) :=
  input_a_opening SolB1DEncoder.fixtureTag admRunS zeroDig 128 ([Block.fp2U, Fp2.one, Fp2.one] ++ List.replicate 12 Fp2.zero) admRunS_V 0 fixtureInputDraws (fixtureClaims 33 3) (fixtureClaims 68 3) fixture_input_len fixture_input_auditA fixture_input_auditH fixture_input_openA fixture_input_openH fixtureInput fixtureBase fixtureCoins fixtureL2 (fixtureClaims 33 3) rfl fixture_input_a_lams fixture_input_a_prox tree

theorem fixture_input_h_opening (tree : MerkleLevels 14) :
    tableOpen 76 (shdP_incTH admRunS zeroDig fixtureInput.val (jIncCoinsToRand fixtureBase fixtureCoins fixtureL2).toR13 ([Block.fp2U, Fp2.one, Fp2.one] ++ List.replicate 12 Fp2.zero)) (fixtureClaims 68 3 ++ [inputSum]) fixtureInputDraws.lamsH fixtureInputDraws.proxH fixtureInputDraws.idxH tree =
      openH fixtureInputDraws ((fixtureClaims 68 3) ++ [inputSum]) fixture_input_len fixture_input_auditH tree ((fixtureInputData).view fixtureInput fixtureCoins) :=
  input_h_opening SolB1DEncoder.fixtureTag admRunS zeroDig 128 ([Block.fp2U, Fp2.one, Fp2.one] ++ List.replicate 12 Fp2.zero) admRunS_V 0 fixtureInputDraws (fixtureClaims 33 3) (fixtureClaims 68 3) fixture_input_len fixture_input_auditA fixture_input_auditH fixture_input_openA fixture_input_openH fixtureInput fixtureBase fixtureCoins fixtureL2 (fixtureClaims 68 3 ++ [inputSum]) rfl fixture_input_h_lams fixture_input_h_prox tree

theorem fixture_output_a_opening (tree : MerkleLevels 14) :
    tableOpen 76 (shdP_outcTA admRunS (outcWitness_of_adm admRunS admRunS_outValid (admissibleInput fixtureInput).val (admissibleInput fixtureInput).property) (jOutcCoinsToRand fixtureOutputCoins fixtureOutputL2)) (fixtureClaims 16 29) fixtureOutputDraws.lamsA fixtureOutputDraws.proxA fixtureOutputDraws.idxA tree =
      openA fixtureOutputDraws (fixtureClaims 16 29) fixture_output_auditA tree ((fixtureOutputData).view fixtureInput fixtureOutputCoins) :=
  output_a_opening SolB1DEncoder.fixtureTag admRunS admRunS_outValid zeroDig 128 0 Fp2.one Block.fp2U fixtureOutputDraws (fixtureClaims 16 29) (fixtureClaims 18 9) fixture_output_len fixture_output_auditA fixture_output_auditH fixture_output_openA fixture_output_openH fixtureInput fixtureOutputCoins fixtureOutputL2 (fixtureClaims 16 29) rfl fixture_output_a_lams fixture_output_a_prox tree

theorem fixture_output_h_opening (tree : MerkleLevels 14) :
    tableOpen 38 (shdP_outcTH admRunS (outcWitness_of_adm admRunS admRunS_outValid (admissibleInput fixtureInput).val (admissibleInput fixtureInput).property) (jOutcCoinsToRand fixtureOutputCoins fixtureOutputL2) Fp2.one Block.fp2U) (fixtureClaims 18 9 ++ [outputSum]) fixtureOutputDraws.lamsH fixtureOutputDraws.proxH fixtureOutputDraws.idxH tree =
      openH fixtureOutputDraws ((fixtureClaims 18 9) ++ [outputSum]) fixture_output_len fixture_output_auditH tree ((fixtureOutputData).view fixtureInput fixtureOutputCoins) :=
  output_h_opening SolB1DEncoder.fixtureTag admRunS admRunS_outValid zeroDig 128 0 Fp2.one Block.fp2U fixtureOutputDraws (fixtureClaims 16 29) (fixtureClaims 18 9) fixture_output_len fixture_output_auditA fixture_output_auditH fixture_output_openA fixture_output_openH fixtureInput fixtureOutputCoins fixtureOutputL2 (fixtureClaims 18 9 ++ [outputSum]) rfl fixture_output_h_lams fixture_output_h_prox tree

/-- Repeated original samples must not be replaced by the distinct auxiliary list. -/
theorem fixture_original_repeats (tree : MerkleLevels 14) :
    ¬ ((openA fixtureInputDraws (fixtureClaims 33 3) fixture_input_auditA tree
      (fixtureInputData.view fixtureInput fixtureCoins)).columns.map Block.Column.j).Nodup := by
  have he := openA_indices (dA := 33) (gA := 3) (dH := 66) (gH := 3)
    fixtureInputDraws (fixtureClaims 33 3) fixture_input_auditA tree
    (fixtureInputData.view fixtureInput fixtureCoins)
  intro hn
  have h0 : (List.ofFn (fun _ : Fin 256 => (0 : ℕ))).Nodup :=
    Eq.mp (congrArg List.Nodup he) hn
  have hi := List.nodup_ofFn.mp h0
  exact (by decide : (0 : Fin 256) ≠ 1) (hi (a₁ := 0) (a₂ := 1) rfl)


theorem fixture_auxiliary_wrong (tree : MerkleLevels 14) :
    openA fixtureInputDraws (fixtureClaims 33 3) fixture_input_auditA tree
        (fixtureInputData.view fixtureInput fixtureCoins) ≠
      auxA fixtureInputDraws (fixtureClaims 33 3) fixture_input_auditA tree
        (fixtureInputData.view fixtureInput fixtureCoins) := by
  have he := auxA_indices (dA := 33) (gA := 3) (dH := 66) (gH := 3)
    fixtureInputDraws (fixtureClaims 33 3) fixture_input_auditA tree
    (fixtureInputData.view fixtureInput fixtureCoins)
  have hn := Eq.mpr (congrArg List.Nodup he) (expanded_nodup (SolB1DIndices.complete14 fixtureInputDraws.idxA))
  intro h
  apply fixture_original_repeats tree
  exact Eq.mpr (congrArg (fun o : Block.OpeningZk => (o.columns.map Block.Column.j).Nodup) h) hn


noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := classifySpecP admRunS admTokS = some 0 ∧
    auditClaims (fixtureClaims 33 3) (2 ^ 12) 41 (List.range' 33 6) none 39 = .ok () ∧
    auditClaims (fixtureClaims 18 9 ++ [outputSum]) (2 ^ 12) 38 (List.range' 18 18) (some (16, 17)) 36 = .ok ()
  honestAccepts _ :=
    (tableOpen 41 (shdP_incTA fixtureInput.val (jIncCoinsToRand fixtureBase fixtureCoins fixtureL2).toR13) (fixtureClaims 33 3) fixtureInputDraws.lamsA fixtureInputDraws.proxA fixtureInputDraws.idxA (fixtureTree 14) =
      openA fixtureInputDraws (fixtureClaims 33 3) fixture_input_auditA (fixtureTree 14) ((fixtureInputData).view fixtureInput fixtureCoins)) ∧
    (tableOpen 76 (shdP_incTH admRunS zeroDig fixtureInput.val (jIncCoinsToRand fixtureBase fixtureCoins fixtureL2).toR13 ([Block.fp2U, Fp2.one, Fp2.one] ++ List.replicate 12 Fp2.zero)) (fixtureClaims 68 3 ++ [inputSum]) fixtureInputDraws.lamsH fixtureInputDraws.proxH fixtureInputDraws.idxH (fixtureTree 14) =
      openH fixtureInputDraws ((fixtureClaims 68 3) ++ [inputSum]) fixture_input_len fixture_input_auditH (fixtureTree 14) ((fixtureInputData).view fixtureInput fixtureCoins)) ∧
    (tableOpen 76 (shdP_outcTA admRunS (outcWitness_of_adm admRunS admRunS_outValid (admissibleInput fixtureInput).val (admissibleInput fixtureInput).property) (jOutcCoinsToRand fixtureOutputCoins fixtureOutputL2)) (fixtureClaims 16 29) fixtureOutputDraws.lamsA fixtureOutputDraws.proxA fixtureOutputDraws.idxA (fixtureTree 14) =
      openA fixtureOutputDraws (fixtureClaims 16 29) fixture_output_auditA (fixtureTree 14) ((fixtureOutputData).view fixtureInput fixtureOutputCoins)) ∧
    (tableOpen 38 (shdP_outcTH admRunS (outcWitness_of_adm admRunS admRunS_outValid (admissibleInput fixtureInput).val (admissibleInput fixtureInput).property) (jOutcCoinsToRand fixtureOutputCoins fixtureOutputL2) Fp2.one Block.fp2U) (fixtureClaims 18 9 ++ [outputSum]) fixtureOutputDraws.lamsH fixtureOutputDraws.proxH fixtureOutputDraws.idxH (fixtureTree 14) =
      openH fixtureOutputDraws ((fixtureClaims 18 9) ++ [outputSum]) fixture_output_len fixture_output_auditH (fixtureTree 14) ((fixtureOutputData).view fixtureInput fixtureOutputCoins)) ∧
    openA fixtureInputDraws (fixtureClaims 33 3) fixture_input_auditA (fixtureTree 14)
        (fixtureInputData.view fixtureInput fixtureCoins) ≠
      auxA fixtureInputDraws (fixtureClaims 33 3) fixture_input_auditA (fixtureTree 14)
        (fixtureInputData.view fixtureInput fixtureCoins)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), ⟨admTokS_admissible, fixture_input_auditA, fixture_output_auditH⟩,
    fixture_input_a_opening (fixtureTree 14), fixture_input_h_opening (fixtureTree 14), fixture_output_a_opening (fixtureTree 14), fixture_output_h_opening (fixtureTree 14), fixture_auxiliary_wrong (fixtureTree 14)⟩

end ZK60.Lib.SegmentRun.JPrivacy.SolB1DAHOpen
