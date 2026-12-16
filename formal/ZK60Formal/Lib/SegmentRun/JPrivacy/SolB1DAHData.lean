/-
Native endpoint A/H data with 256 distinct auxiliary columns and actual
admissible data rows. The H-sum identities are discharged from the classifier
inputs and the code's LogUp sum claim, rather than added as caller premises.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.SolB1DTokenWeights
import ZK60Formal.HonestShieldU1ZKProgView
import ZK60Formal.Lib.SegmentRun.JHonest.AdmTokSJ

set_option autoImplicit false

namespace ZK60.Lib.SegmentRun.JPrivacy.SolB1DAHData

open scoped BigOperators
open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Exec.StageV ZK60.HonestShield
open ZK60.HonestShieldU1 ZK60.ProtocolClassify ZK60.RunShape ZK60.RunShape.Shield
open ZK60.Circuit (GF)
open ZK60.Lib.SegmentRun.JPrivacy.ShieldProtocolBridge (AdmissibleFor)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DIndices (Cover)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule)
open ZK60.Lib.SegmentRun.JHonest.TraceStateRJ (inInstanceVR outInstanceVR)

/-- Auxiliary columns as a list for the existing audited PCS constructors. -/
def expanded {k N : ℕ} {idx : Fin k → Fin N} (C : Cover idx) : List ℕ :=
  List.ofFn fun j => (C.points j).val

theorem expanded_length {k N : ℕ} {idx : Fin k → Fin N} (C : Cover idx) :
    (expanded C).length = k := List.length_ofFn

theorem expanded_lt {k N : ℕ} {idx : Fin k → Fin N} (C : Cover idx) :
    ∀ j ∈ expanded C, j < N := by
  intro j hj
  obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hj
  exact (C.points a).isLt

theorem expanded_nodup {k N : ℕ} {idx : Fin k → Fin N} (C : Cover idx) :
    (expanded C).Nodup :=
  List.nodup_ofFn.mpr (Fin.val_injective.comp C.injective)

theorem nodupCols_eq_of_nodup (l : List ℕ) (hl : l.Nodup) : nodupCols l = l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨ha, ht⟩ := List.nodup_cons.mp hl
    rw [nodupCols, ih ht, ite_eq_right ha]

theorem expanded_count {k N : ℕ} {idx : Fin k → Fin N} (C : Cover idx) :
    (nodupCols (expanded C)).length = k := by
  rw [nodupCols_eq_of_nodup _ (expanded_nodup C), expanded_length]

theorem expanded_covers {k N : ℕ} {idx : Fin k → Fin N} (C : Cover idx) (j : Fin k) :
    (idx j).val ∈ expanded C := by
  exact List.mem_ofFn.mpr ⟨C.select j, congrArg Fin.val (C.covers j)⟩

/-- The sum claim depends only on its width, H-plane logs and signs. -/
def sumAt (logs : List ℕ) (signs : List ℤ) : Block.ZClaim :=
  ({ logN := 12, aLog := [], hLog := logs, hSign := signs, hU := 0,
     sched := ⟨"", [], [], []⟩ } : Lay).logupSumClaim

def inputSum : Block.ZClaim := sumAt [12, 17, 12] [1, -1, 1]
def outputSum : Block.ZClaim := sumAt (List.replicate 9 12) [1, 1, 1, 1, 1, 1, 1, -1, 1]

theorem sum_of_fields (L : Lay) (logs : List ℕ) (signs : List ℤ)
    (hn : L.logN = 12) (hh : L.hLog = logs) (hs : L.hSign = signs) :
    L.logupSumClaim = sumAt logs signs := by
  rcases L with ⟨n, a, h, s, u, sched⟩
  dsimp only at hn hh hs
  subst n h s
  rfl

theorem input_public_sum (R : ClassifyRunPublicP shieldS0) (emb : Dig)
    (embF : List Fp2 → List Fp2) (bLog : ℕ) :
    (incLay (shdP_incPub R emb embF) bLog).logupSumClaim = inputSum := by
  apply sum_of_fields _ [12, 17, 12] [1, -1, 1] rfl _ rfl
  change [(shdP_incPub R emb embF).tiLog, (shdP_incPub R emb embF).vocLog, 12] = _
  rw [(shdP_incPub_logs R emb embF).1, (shdP_incPub_logs R emb embF).2.1]

theorem output_public_sum (R : ClassifyRunPublicP shieldS0) (wd : Dig) (verdict bLog : ℕ) :
    (outcLay (rcVerdict (shdP_outcPub R wd) verdict) bLog).logupSumClaim = outputSum := by
  apply sum_of_fields _ (List.replicate 9 12) [1, 1, 1, 1, 1, 1, 1, -1, 1] rfl _ rfl
  have h := shdP_outcPub_logs R wd
  have h1 : (rcVerdict (shdP_outcPub R wd) verdict).llo = 12 := h.1
  have h2 : (rcVerdict (shdP_outcPub R wd) verdict).ldo = 12 := h.2.1
  have h3 : (rcVerdict (shdP_outcPub R wd) verdict).ltab = 12 := h.2.2.1
  change [(rcVerdict (shdP_outcPub R wd) verdict).llo] ++
    List.replicate 6 (rcVerdict (shdP_outcPub R wd) verdict).ldo ++
    [(rcVerdict (shdP_outcPub R wd) verdict).ltab, 12] = _
  rw [h1, h2, h3]
  rfl

theorem input_sum_actual (lr : LeafRule) (P : JHonest.NativeWiring.ShieldInstance) :
    (inInstanceVR lr P).lay.logupSumClaim = inputSum :=
  input_public_sum P.statement P.embeddingDigest P.embeddingFold 14

theorem output_sum_actual (lr : LeafRule) (P : JHonest.NativeWiring.ShieldInstance) :
    (outInstanceVR lr P).lay.logupSumClaim = outputSum :=
  output_public_sum P.statement P.weightsDigest P.verdict 14

theorem input_sum_legacy (tag : MTag) (R : ClassifyRunPublicP shieldS0) (emb : Dig) (row : ℕ) :
    (shdVi tag R emb row).lay.logupSumClaim = inputSum :=
  input_public_sum R emb (embFoldL R.inp) 14

theorem output_sum_legacy (tag : MTag) (R : ClassifyRunPublicP shieldS0) (wd : Dig) (row v : ℕ) :
    (shdU1Vo tag R wd row v).lay.logupSumClaim = outputSum :=
  output_public_sum R wd v 14

/-- The exact admissible-input type required by the native row constructors. -/
def admissibleInput {R : ClassifyRunPublicP shieldS0} {v : ℕ} (y : AdmissibleFor R v) :
    {x // (classifyModelP R).admissible x} :=
  ⟨y.val, ⟨v, y.property⟩⟩

theorem input_hsum (tag : MTag) (R : ClassifyRunPublicP shieldS0) (emb : Dig) (row : ℕ)
    (ch : List Fp2) (hV : R.inp.V = 131072) (v : ℕ) (acc : List Block.ZClaim)
    (hlen : (acc ++ [inputSum]).length = 4)
    (haud : auditClaims (acc ++ [inputSum]) (2 ^ 12) 76 (List.range' 68 6) (some (66, 67)) 74 = .ok ())
    (y : AdmissibleFor R v) :
    ∑ col : Fin (2 ^ 12), ∑ i : Fin 66,
      (claimWeight 12 (acc ++ [inputSum])[3] i.val).toK shdP_U *
        algebraMap GF shdP_K (incHDat R emb ch y.val i col) = 0 := by
  have he := input_sum_legacy tag R emb row
  have hlen' : (acc ++ [(shdVi tag R emb row).lay.logupSumClaim]).length = 4 := by rw [he]; exact hlen
  have haud' : auditClaims (acc ++ [(shdVi tag R emb row).lay.logupSumClaim])
      (2 ^ 12) 76 (List.range' 68 6) (some (66, 67)) 74 = .ok () := by rw [he]; exact haud
  have hp := incU1_hdH_of_audit tag R emb row ch y.val
    (adm_tok_lt (admissibleInput y).property) hV acc hlen' haud'
  simpa only [he] using hp

theorem output_hsum (tag : MTag) (R : ClassifyRunPublicP shieldS0) (hout : R.out.Valid)
    (wd : Dig) (row v : ℕ) (gamma alpha : Fp2) (acc : List Block.ZClaim)
    (hlen : (acc ++ [outputSum]).length = 10)
    (haud : auditClaims (acc ++ [outputSum]) (2 ^ 12) 38 (List.range' 18 18) (some (16, 17)) 36 = .ok ())
    (y : AdmissibleFor R v) :
    ∑ col : Fin (2 ^ 12), ∑ i : Fin 16,
      (claimWeight 12 (acc ++ [outputSum])[9] i.val).toK shdP_U *
        algebraMap GF shdP_K (outcHDat R hout gamma alpha (admissibleInput y) i col) = 0 := by
  have he := output_sum_legacy tag R wd row v
  have hlen' : (acc ++ [(shdU1Vo tag R wd row v).lay.logupSumClaim]).length = 10 := by rw [he]; exact hlen
  have haud' : auditClaims (acc ++ [(shdU1Vo tag R wd row v).lay.logupSumClaim])
      (2 ^ 12) 38 (List.range' 18 18) (some (16, 17)) 36 = .ok () := by rw [he]; exact haud
  have hp := outcU1_hdH_of_audit tag R hout wd row v gamma alpha (admissibleInput y) acc hlen' haud'
  simpa only [he] using hp

structure AHDraws where
  idxA : Fin 256 → Fin (2 ^ 14)
  idxH : Fin 256 → Fin (2 ^ 14)
  lamsA : List Fp2
  lamsH : List Fp2
  proxA : List Fp2
  proxH : List Fp2

theorem determinant_of_audit (lams prox : List Fp2) (rows p : ℕ)
    (h : openingAuditOk lams prox rows p = true) :
    (Block.det (prox.getD p Fp2.zero) (prox.getD (p + 1) Fp2.zero)).v ≠ 0 := by
  simp only [openingAuditOk, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
  exact fun hz => h.2 (Or.inr hz)

/-- Native IN-C data, with the H-sum proved for every actual admissible input. -/
noncomputable def inputData (tag : MTag) (R : ClassifyRunPublicP shieldS0) (emb : Dig) (row : ℕ)
    (ch : List Fp2) (hV : R.inp.V = 131072) (v : ℕ) (D : AHDraws)
    (clA accH : List Block.ZClaim)
    (hlen : (accH ++ [inputSum]).length = 4)
    (haudA : auditClaims clA (2 ^ 12) 41 (List.range' 33 6) none 39 = .ok ())
    (haudH : auditClaims (accH ++ [inputSum]) (2 ^ 12) 76 (List.range' 68 6) (some (66, 67)) 74 = .ok ())
    (hopA : openingAuditOk D.lamsA D.proxA 41 39 = true)
    (hopH : openingAuditOk D.lamsH D.proxH 76 74 = true) :
    PcsAHData GF shdP_K (AdmissibleFor R v) ⟨shdP_incASpec, shdP_incHSpec⟩ 256 256 :=
  let cA := SolB1DIndices.complete14 D.idxA
  let cH := SolB1DIndices.complete14 D.idxH
  pcsAHDataCast rfl (expanded_count cA) (expanded_count cH)
    (pcsAHData_of_audit 12 2 33 3 66 3 (by decide)
      (expanded cA) (expanded_length cA) (expanded_lt cA) clA haudA D.proxA
      (determinant_of_audit D.lamsA D.proxA 41 39 hopA)
      (fun y => incADat y.val)
      (expanded cH) (expanded_length cH) (expanded_lt cH) (accH ++ [inputSum]) hlen haudH D.proxH
      (determinant_of_audit D.lamsH D.proxH 76 74 hopH)
      (fun y => incHDat R emb ch y.val)
      (input_hsum tag R emb row ch hV v accH hlen haudH))

/-- Native OUT-C data, with the H-sum proved for every actual admissible input. -/
noncomputable def outputData (tag : MTag) (R : ClassifyRunPublicP shieldS0) (hout : R.out.Valid)
    (wd : Dig) (row v : ℕ) (gamma alpha : Fp2) (D : AHDraws)
    (clA accH : List Block.ZClaim)
    (hlen : (accH ++ [outputSum]).length = 10)
    (haudA : auditClaims clA (2 ^ 12) 76 (List.range' 16 58) none 74 = .ok ())
    (haudH : auditClaims (accH ++ [outputSum]) (2 ^ 12) 38 (List.range' 18 18) (some (16, 17)) 36 = .ok ())
    (hopA : openingAuditOk D.lamsA D.proxA 76 74 = true)
    (hopH : openingAuditOk D.lamsH D.proxH 38 36 = true) :
    PcsAHData GF shdP_K (AdmissibleFor R v) ⟨shdP_outcASpec, shdP_outcHSpec⟩ 256 256 :=
  let cA := SolB1DIndices.complete14 D.idxA
  let cH := SolB1DIndices.complete14 D.idxH
  pcsAHDataCast rfl (expanded_count cA) (expanded_count cH)
    (pcsAHData_of_audit 12 2 16 29 16 9 (by decide)
      (expanded cA) (expanded_length cA) (expanded_lt cA) clA haudA D.proxA
      (determinant_of_audit D.lamsA D.proxA 76 74 hopA)
      (fun y => outcADat R hout (admissibleInput y))
      (expanded cH) (expanded_length cH) (expanded_lt cH) (accH ++ [outputSum]) hlen haudH D.proxH
      (determinant_of_audit D.lamsH D.proxH 38 36 hopH)
      (fun y => outcHDat R hout gamma alpha (admissibleInput y))
      (output_hsum tag R hout wd row v gamma alpha accH hlen haudH))

/-! Component fixtures at the admitted run, with generated coefficients. -/

open ZK60.Lib.SegmentRun.JHonest.AdmTokSJ

def fixtureClaim (site : ℕ) : Block.ZClaim :=
  ⟨[⟨0, 12, Fp2.one.mul SolB1DTokenWeights.fixtureCd, List.replicate 12 Fp2.zero⟩,
    ⟨site * 4096, 12, SolB1DTokenWeights.fixtureCm.mul Fp2.one, List.replicate 12 Fp2.zero⟩,
    ⟨(site + 1) * 4096, 12, SolB1DTokenWeights.fixtureCm.mul Block.fp2U, List.replicate 12 Fp2.zero⟩], Fp2.zero⟩

def fixtureClaims (start count : ℕ) : List Block.ZClaim :=
  (List.range count).map fun i => fixtureClaim (start + 2 * i)

def fixtureProx (rows p : ℕ) : List Fp2 :=
  (List.range rows).map fun i => if i = p then Fp2.one else if i = p + 1 then Block.fp2U else Fp2.zero

def fixtureInputDraws : AHDraws where
  idxA := fun _ => 0
  idxH := fun _ => 0
  lamsA := List.replicate 3 Fp2.one
  lamsH := List.replicate 4 Fp2.one
  proxA := fixtureProx 41 39
  proxH := fixtureProx 76 74

def fixtureOutputDraws : AHDraws where
  idxA := fun _ => 0
  idxH := fun _ => 0
  lamsA := List.replicate 29 Fp2.one
  lamsH := List.replicate 10 Fp2.one
  proxA := fixtureProx 76 74
  proxH := fixtureProx 38 36

theorem fixture_input_len : (fixtureClaims 68 3 ++ [inputSum]).length = 4 := by decide +kernel
theorem fixture_output_len : (fixtureClaims 18 9 ++ [outputSum]).length = 10 := by decide +kernel

set_option maxRecDepth 12000 in
theorem fixture_input_auditA :
    auditClaims (fixtureClaims 33 3) (2 ^ 12) 41 (List.range' 33 6) none 39 = .ok () := by decide +kernel

set_option maxRecDepth 12000 in
theorem fixture_input_auditH :
    auditClaims (fixtureClaims 68 3 ++ [inputSum]) (2 ^ 12) 76 (List.range' 68 6) (some (66, 67)) 74 = .ok () := by
  decide +kernel

set_option maxRecDepth 12000 in
theorem fixture_output_auditA :
    auditClaims (fixtureClaims 16 29) (2 ^ 12) 76 (List.range' 16 58) none 74 = .ok () := by decide +kernel

set_option maxRecDepth 12000 in
theorem fixture_output_auditH :
    auditClaims (fixtureClaims 18 9 ++ [outputSum]) (2 ^ 12) 38 (List.range' 18 18) (some (16, 17)) 36 = .ok () := by
  decide +kernel

theorem fixture_input_openA : openingAuditOk fixtureInputDraws.lamsA fixtureInputDraws.proxA 41 39 = true := by
  decide +kernel
theorem fixture_input_openH : openingAuditOk fixtureInputDraws.lamsH fixtureInputDraws.proxH 76 74 = true := by
  decide +kernel
theorem fixture_output_openA : openingAuditOk fixtureOutputDraws.lamsA fixtureOutputDraws.proxA 76 74 = true := by
  decide +kernel
theorem fixture_output_openH : openingAuditOk fixtureOutputDraws.lamsH fixtureOutputDraws.proxH 38 36 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
theorem fixture_duplicate_refuses :
    auditClaims [fixtureClaim 33, fixtureClaim 33, fixtureClaim 37] (2 ^ 12) 41 (List.range' 33 6) none 39 ≠ .ok () := by
  decide +kernel

noncomputable def fixtureInputData :
    PcsAHData GF shdP_K (AdmissibleFor admRunS 0) ⟨shdP_incASpec, shdP_incHSpec⟩ 256 256 :=
  inputData SolB1DEncoder.fixtureTag admRunS zeroDig 128
    ([Block.fp2U, Fp2.one, Fp2.one] ++ List.replicate 12 Fp2.zero) admRunS_V 0 fixtureInputDraws
    (fixtureClaims 33 3) (fixtureClaims 68 3) fixture_input_len fixture_input_auditA fixture_input_auditH
    fixture_input_openA fixture_input_openH

noncomputable def fixtureOutputData :
    PcsAHData GF shdP_K (AdmissibleFor admRunS 0) ⟨shdP_outcASpec, shdP_outcHSpec⟩ 256 256 :=
  outputData SolB1DEncoder.fixtureTag admRunS admRunS_outValid zeroDig 128 0 Fp2.one Block.fp2U fixtureOutputDraws
    (fixtureClaims 16 29) (fixtureClaims 18 9) fixture_output_len fixture_output_auditA fixture_output_auditH
    fixture_output_openA fixture_output_openH

def fixtureInput : AdmissibleFor admRunS 0 := ⟨admTokS, admTokS_admissible⟩

/-- Both constructors have a concrete, nonempty admitted domain and actual H
identities; reusing a reserved site pair is the refusal control. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := classifySpecP admRunS admTokS = some 0 ∧ admRunS.inp.V = 131072 ∧ admRunS.out.Valid ∧
    auditClaims (fixtureClaims 33 3) (2 ^ 12) 41 (List.range' 33 6) none 39 = .ok () ∧
    auditClaims (fixtureClaims 68 3 ++ [inputSum]) (2 ^ 12) 76 (List.range' 68 6) (some (66, 67)) 74 = .ok () ∧
    auditClaims (fixtureClaims 16 29) (2 ^ 12) 76 (List.range' 16 58) none 74 = .ok () ∧
    auditClaims (fixtureClaims 18 9 ++ [outputSum]) (2 ^ 12) 38 (List.range' 18 18) (some (16, 17)) 36 = .ok ()
  honestAccepts _ :=
    (∑ col, ∑ i, fixtureInputData.ωH.sD i * algebraMap GF shdP_K (fixtureInputData.dH fixtureInput i col) = 0) ∧
    (∑ col, ∑ i, fixtureOutputData.ωH.sD i * algebraMap GF shdP_K (fixtureOutputData.dH fixtureInput i col) = 0) ∧
    auditClaims [fixtureClaim 33, fixtureClaim 33, fixtureClaim 37] (2 ^ 12) 41 (List.range' 33 6) none 39 ≠ .ok ()

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), ⟨admTokS_admissible, admRunS_V, admRunS_outValid, fixture_input_auditA, fixture_input_auditH,
    fixture_output_auditA, fixture_output_auditH⟩,
    fixtureInputData.hdH fixtureInput, fixtureOutputData.hdH fixtureInput, fixture_duplicate_refuses⟩

end ZK60.Lib.SegmentRun.JPrivacy.SolB1DAHData
