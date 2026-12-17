/-
Actual endpoint schedule checks read claim parts and ignore claimed values.
Equal parts preserve the whole oracle computation, including refusals,
fixed-answer results and exact query logs.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.SolB1DCheckDraws

set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 600000

namespace ZK60.Lib.SegmentRun.JPrivacy.SolB1DClaimChecks

open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.HonestShield
open ZK60.Circuit (GF)
open ZK60.ProtocolClassify (shdP_K)
open ZK60.HonestShieldU1
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.Lib.SegmentRun.JPrivacy.ShieldProtocolBridge (AdmissibleFor)
open ZK60.Lib.SegmentRun.JPrivacy.QLEpV (checkOpeningOC)
open ZK60.Lib.SegmentRun.JPrivacy.QLInC (checkTokenEpOC)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DCheckDraws
  (openingPrecheck checkOpeningOC_precheck checkTokenEpOC_header)
open ZK60.Lib.SegmentRun.JPrivacy.B1Tagged.TOC (mrun ofOC)

/-- The exact input to every pure endpoint schedule audit. -/
def claimParts (cl : List Block.ZClaim) : List (List Block.ZPart) := cl.map Block.ZClaim.parts

theorem claimParts_length {cl ref : List Block.ZClaim} (h : claimParts cl = claimParts ref) :
    cl.length = ref.length := by
  simpa only [claimParts, List.length_map] using congrArg List.length h

theorem claimTouched_parts (n prox : ℕ) (siteRows : List ℕ) (c ref : Block.ZClaim)
    (h : c.parts = ref.parts) : claimTouched n prox siteRows c = claimTouched n prox siteRows ref := by
  unfold claimTouched
  rw [h]

theorem claimWeight_parts (logN : ℕ) (c ref : Block.ZClaim) (h : c.parts = ref.parts) :
    claimWeight logN c = claimWeight logN ref := by
  unfold claimWeight
  rw [h]

theorem auditOne_parts (n rows prox : ℕ) (siteRows : List ℕ) (sumRows : Option (ℕ × ℕ))
    (nClaims ci : ℕ) (c ref : Block.ZClaim) (uses : List ℕ) (h : c.parts = ref.parts) :
    auditOne n rows prox siteRows sumRows nClaims ci c uses =
      auditOne n rows prox siteRows sumRows nClaims ci ref uses := by
  unfold auditOne claimTouched claimWeight
  rw [h]

theorem auditLoop_parts (n rows prox : ℕ) (siteRows : List ℕ) (sumRows : Option (ℕ × ℕ))
    (nClaims : ℕ) (cl ref : List Block.ZClaim) (h : claimParts cl = claimParts ref)
    (ci : ℕ) (uses : List ℕ) :
    auditLoop n rows prox siteRows sumRows nClaims ci cl uses =
      auditLoop n rows prox siteRows sumRows nClaims ci ref uses := by
  induction cl generalizing ref ci uses with
  | nil =>
    cases ref with
    | nil => rfl
    | cons c cs => cases h
  | cons c cs ih =>
    cases ref with
    | nil => cases h
    | cons d ds =>
      change c.parts :: claimParts cs = d.parts :: claimParts ds at h
      obtain ⟨hd, hs⟩ := List.cons.inj h
      rw [auditLoop, auditLoop, auditOne_parts n rows prox siteRows sumRows nClaims ci c d uses hd]
      congr 1
      funext u
      exact ih ds hs (ci + 1) u

theorem auditClaims_parts (cl ref : List Block.ZClaim) (h : claimParts cl = claimParts ref)
    (n rows : ℕ) (siteRows : List ℕ) (sumRows : Option (ℕ × ℕ)) (prox : ℕ) :
    auditClaims cl n rows siteRows sumRows prox = auditClaims ref n rows siteRows sumRows prox := by
  have hl := claimParts_length h
  unfold auditClaims
  rw [hl, auditLoop_parts n rows prox siteRows sumRows ref.length cl ref h]

theorem openingGroupsAt_parts (cl ref : List Block.ZClaim) (h : claimParts cl = claimParts ref) (logN : ℕ) :
    openingGroupsAt cl logN = openingGroupsAt ref logN := by
  let f : List ((List Fp2 × ℕ × ℕ) × ℕ) → List Block.ZPart →
      Except String (List ((List Fp2 × ℕ × ℕ) × ℕ)) := fun gs ps =>
    let key := partKeyAt (ps.headD ⟨0, 0, Fp2.zero, []⟩) logN
    if ps.any (fun p => partKeyAt p logN ≠ key) then
      throw "private block: claim parts with different column weights"
    else pure (bumpKey key gs)
  have hn (xs : List Block.ZClaim) : openingGroupsAt xs logN = (claimParts xs).foldlM f [] := by
    unfold openingGroupsAt claimParts
    rw [List.foldlM_map]
  rw [hn cl, hn ref, h]

theorem openingPrecheck_parts (g : OpenGeom) (logN : ℕ) (cl ref : List Block.ZClaim)
    (h : claimParts cl = claimParts ref) : openingPrecheck g logN cl = openingPrecheck g logN ref := by
  unfold openingPrecheck
  rw [auditClaims_parts cl ref h, openingGroupsAt_parts cl ref h]

/-- Whole actual computation equality, including all refusals and queries. -/
theorem checkOpeningOC_parts {L : ℕ} (g : OpenGeom) (logN : ℕ) (cl ref : List Block.ZClaim)
    (h : claimParts cl = claimParts ref) (t : Tr) :
    checkOpeningOC (L := L) g logN cl t = checkOpeningOC g logN ref t := by
  rw [checkOpeningOC_precheck, checkOpeningOC_precheck, openingPrecheck_parts g logN cl ref h]

/-- Canonical value-erasure leaves the claim parts unchanged. -/
def eraseClaimValue (c : Block.ZClaim) : Block.ZClaim := ⟨c.parts, Fp2.zero⟩

theorem eraseClaimValues_eq (cl ref : List Block.ZClaim) (h : claimParts cl = claimParts ref) :
    cl.map eraseClaimValue = ref.map eraseClaimValue := by
  have he := congrArg (List.map (fun ps => (⟨ps, Fp2.zero⟩ : Block.ZClaim))) h
  change cl.map (fun c => (⟨c.parts, Fp2.zero⟩ : Block.ZClaim)) = ref.map (fun c => (⟨c.parts, Fp2.zero⟩ : Block.ZClaim))
  simpa only [claimParts, List.map_map, Function.comp_def] using he

theorem tokenEpHdrOk_erase (cl : List Block.ZClaim) (data n : ℕ) :
    tokenEpHdrOk (cl.map eraseClaimValue) data n = tokenEpHdrOk cl data n := by
  cases cl with
  | nil => rfl
  | cons c cs =>
    cases cs with
    | nil => rfl
    | cons d ds => rfl

theorem tokenEpHdrOk_parts (cl ref : List Block.ZClaim) (h : claimParts cl = claimParts ref) (data n : ℕ) :
    tokenEpHdrOk cl data n = tokenEpHdrOk ref data n := by
  rw [← tokenEpHdrOk_erase cl data n, ← tokenEpHdrOk_erase ref data n, eraseClaimValues_eq cl ref h]

theorem checkTokenEpOC_parts {L : ℕ} (cl ref : List Block.ZClaim) (h : claimParts cl = claimParts ref)
    (data n : ℕ) (t : Tr) : checkTokenEpOC (L := L) cl data n t = checkTokenEpOC ref data n t := by
  rw [checkTokenEpOC_header, checkTokenEpOC_header, tokenEpHdrOk_parts cl ref h]

/-- Both results and complete fixed-answer query logs agree at every cut. -/
theorem opening_model_parts {L : ℕ} (v : ℕ → Dig) (g : OpenGeom) (logN : ℕ)
    (cl ref : List Block.ZClaim) (h : claimParts cl = claimParts ref) (t : Tr) (base : ℕ) (log : List (QB L)) :
    mrun v (ofOC (checkOpeningOC g logN cl t)) base log =
      mrun v (ofOC (checkOpeningOC g logN ref t)) base log := by
  rw [checkOpeningOC_parts g logN cl ref h]

theorem token_model_parts {L : ℕ} (v : ℕ → Dig) (cl ref : List Block.ZClaim)
    (h : claimParts cl = claimParts ref) (data n : ℕ) (t : Tr) (base : ℕ) (log : List (QB L)) :
    mrun v (ofOC (checkTokenEpOC cl data n t)) base log =
      mrun v (ofOC (checkTokenEpOC ref data n t)) base log := by
  rw [checkTokenEpOC_parts cl ref h]

theorem opening_model_accept {L : ℕ} (v : ℕ → Dig) (g : OpenGeom) (logN : ℕ)
    (cl ref : List Block.ZClaim) (h : claimParts cl = claimParts ref) (t : Tr) (base : ℕ) (log : List (QB L))
    (hok : (mrun v (ofOC (checkOpeningOC g logN cl t)) base log).1 = .ok ()) :
    (mrun v (ofOC (checkOpeningOC g logN ref t)) base log).1 = .ok () := by
  rw [← opening_model_parts v g logN cl ref h]
  exact hok

theorem token_model_accept {L : ℕ} (v : ℕ → Dig) (cl ref : List Block.ZClaim)
    (h : claimParts cl = claimParts ref) (data n : ℕ) (t : Tr) (base : ℕ) (log : List (QB L))
    (hok : (mrun v (ofOC (checkTokenEpOC cl data n t)) base log).1 = .ok ()) :
    (mrun v (ofOC (checkTokenEpOC ref data n t)) base log).1 = .ok () := by
  rw [← token_model_parts v cl ref h]
  exact hok

/-- Native input data from acceptance of the run's actual claims. The
reference-list acceptance proofs are derived by the parts transfer. -/
noncomputable def inputDataFromActual {L : ℕ} (h47 : 47 ≤ L) (tag : MTag)
    (R : ClassifyRunPublicP shieldS0) (wd : Dig) (row : ℕ) (ch : List Fp2)
    (hV : R.inp.V = 131072) (verdict : ℕ) (v : ℕ → Dig)
    (aBase hBase aFresh hFresh : ℕ) (rawA rawH refA refH : List Block.ZClaim)
    (hlen : (refH ++ [SolB1DAHData.inputSum]).length = 4) (gA gH : ℕ) (tA tH : Tr)
    (logA logH : List (QB L))
    (hpA : claimParts rawA = claimParts refA)
    (hpH : claimParts rawH = claimParts (refH ++ [SolB1DAHData.inputSum]))
    (hA : (mrun v (ofOC (checkOpeningOC (SolB1DCheckDraws.inputAGeom gA) 12 rawA tA)) aBase logA).1 = .ok ())
    (hH : (mrun v (ofOC (checkOpeningOC (SolB1DCheckDraws.inputHGeom gH) 12 rawH tH)) hBase logH).1 = .ok ()) :
    PcsAHData GF shdP_K (AdmissibleFor R verdict) ⟨shdP_incASpec, shdP_incHSpec⟩ 256 256 :=
  SolB1DCheckDraws.inputDataChecked h47 tag R wd row ch hV verdict v aBase hBase aFresh hFresh refA refH hlen
    gA gH tA tH logA logH
    (opening_model_accept v _ 12 rawA refA hpA tA aBase logA hA)
    (opening_model_accept v _ 12 rawH (refH ++ [SolB1DAHData.inputSum]) hpH tH hBase logH hH)

/-- Native output data consumes only actual model-check acceptance. -/
noncomputable def outputDataFromActual {L : ℕ} (h47 : 47 ≤ L) (tag : MTag)
    (R : ClassifyRunPublicP shieldS0) (hout : R.out.Valid) (wd : Dig) (row verdict : ℕ)
    (gamma alpha : Fp2) (v : ℕ → Dig) (aBase hBase aFresh hFresh : ℕ)
    (rawA rawH refA refH : List Block.ZClaim)
    (hlen : (refH ++ [SolB1DAHData.outputSum]).length = 10) (gA gH : ℕ) (tA tH : Tr)
    (logA logH : List (QB L))
    (hpA : claimParts rawA = claimParts refA)
    (hpH : claimParts rawH = claimParts (refH ++ [SolB1DAHData.outputSum]))
    (hA : (mrun v (ofOC (checkOpeningOC (SolB1DCheckDraws.outputAGeom gA) 12 rawA tA)) aBase logA).1 = .ok ())
    (hH : (mrun v (ofOC (checkOpeningOC (SolB1DCheckDraws.outputHGeom gH) 12 rawH tH)) hBase logH).1 = .ok ()) :
    PcsAHData GF shdP_K (AdmissibleFor R verdict) ⟨shdP_outcASpec, shdP_outcHSpec⟩ 256 256 :=
  SolB1DCheckDraws.outputDataChecked h47 tag R hout wd row verdict gamma alpha v aBase hBase aFresh hFresh
    refA refH hlen gA gH tA tH logA logH
    (opening_model_accept v _ 12 rawA refA hpA tA aBase logA hA)
    (opening_model_accept v _ 12 rawH (refH ++ [SolB1DAHData.outputSum]) hpH tH hBase logH hH)

/-- Token data needs the actual accepted check, not acceptance at value zero. -/
noncomputable def tokenDataFromActual {Dt : Type} {L : ℕ} (h47 : 47 ≤ L)
    (tokOf : Dt → (shieldS0.Tok → ℕ)) (idx : Fin 256 → Fin (2 ^ 11))
    (raw : List Block.ZClaim) (cd cm : Fp2) (pt : List Fp2)
    (hparts : claimParts raw = claimParts [SolB1DTokenWeights.tokenClaim cd cm pt Fp2.zero])
    (v : ℕ → Dig) (t : Tr) (base : ℕ) (log : List (QB L))
    (hok : (mrun v (ofOC (checkTokenEpOC raw 1 256 t)) base log).1 = .ok ()) :
    PcsStdData GF shdP_K Dt shdP_teSpec 256 :=
  SolB1DCheckDraws.tokenDataChecked h47 tokOf idx cd cm pt v t base log
    (token_model_accept v raw [SolB1DTokenWeights.tokenClaim cd cm pt Fp2.zero] hparts 1 256 t base log hok)

/-- Replace only the claimed values, leaving every part byte-for-byte intact. -/
def valueClaims (cl : List Block.ZClaim) (value : Fp2) : List Block.ZClaim :=
  cl.map fun c => ⟨c.parts, value⟩

theorem valueClaims_parts (cl : List Block.ZClaim) (value : Fp2) :
    claimParts (valueClaims cl value) = claimParts cl := by
  simp only [claimParts, valueClaims, List.map_map, Function.comp_def]

open ZK60.Lib.SegmentRun.JPrivacy.SolB1DAHData (fixtureClaims)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DFixedDraws (fixtureAnswers fixtureTr)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DTokenWeights (tokenClaim fixtureCd fixtureCm fixturePoint)

/-- Changed values share the actual accepted check and its complete log. -/
theorem fixture_values_preserve :
    (mrun fixtureAnswers (ofOC (checkOpeningOC (L := 64) (SolB1DCheckDraws.inputAGeom 1) 12
      (valueClaims (fixtureClaims 33 3) Fp2.one) fixtureTr)) 0 []).1 = .ok () ∧
    (mrun fixtureAnswers (ofOC (checkOpeningOC (L := 64) (SolB1DCheckDraws.inputAGeom 1) 12
      (valueClaims (fixtureClaims 33 3) Fp2.one) fixtureTr)) 0 []).2.length = 44 := by
  rw [opening_model_parts fixtureAnswers _ 12 _ _ (valueClaims_parts _ _) fixtureTr 0 []]
  exact ⟨SolB1DCheckDraws.fixture_input_a_accept, SolB1DCheckDraws.fixture_input_a_count⟩

/-- The original actual token check also ignores its claim's value. -/
theorem fixture_token_values_preserve :
    (mrun fixtureAnswers (ofOC (checkTokenEpOC (L := 64)
      (valueClaims [tokenClaim fixtureCd fixtureCm fixturePoint Fp2.zero] Fp2.one) 1 256 fixtureTr)) 38 []).1 = .ok () := by
  rw [token_model_parts fixtureAnswers _ _ (valueClaims_parts _ _) 1 256 fixtureTr 38 []]
  exact SolB1DCheckDraws.fixture_token_accept

/-- Changing parts is observable even with the same number of claims. -/
def fixtureBadParts : List Block.ZClaim :=
  ⟨[], Fp2.one⟩ :: (fixtureClaims 33 3).tail

theorem fixture_parts_refuse :
    (mrun fixtureAnswers (ofOC (checkOpeningOC (L := 64) (SolB1DCheckDraws.inputAGeom 1) 12
      fixtureBadParts fixtureTr)) 0 []).1 ≠ .ok () ∧
    (mrun fixtureAnswers (ofOC (checkOpeningOC (L := 64) (SolB1DCheckDraws.inputAGeom 1) 12
      fixtureBadParts fixtureTr)) 0 []).2.length = 0 := by decide +kernel

/-- A native constructor is instantiated from the nonzero-valued actual claim. -/
theorem fixture_actual_token_data : Nonempty (PcsStdData GF shdP_K Unit shdP_teSpec 256) :=
  ⟨tokenDataFromActual (L := 64) (by decide) (fun _ => fun _ => 0) (fun _ => 0)
    (valueClaims [tokenClaim fixtureCd fixtureCm fixturePoint Fp2.zero] Fp2.one)
    fixtureCd fixtureCm fixturePoint (valueClaims_parts _ _) fixtureAnswers fixtureTr 38 []
    fixture_token_values_preserve⟩

noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := (fixtureClaims 33 3).length = 3 ∧ fixtureBadParts.length = 3
  honestAccepts _ :=
    (mrun fixtureAnswers (ofOC (checkOpeningOC (L := 64) (SolB1DCheckDraws.inputAGeom 1) 12
      (valueClaims (fixtureClaims 33 3) Fp2.one) fixtureTr)) 0 []).1 = .ok () ∧
    (mrun fixtureAnswers (ofOC (checkOpeningOC (L := 64) (SolB1DCheckDraws.inputAGeom 1) 12
      (valueClaims (fixtureClaims 33 3) Fp2.one) fixtureTr)) 0 []).2.length = 44 ∧
    (mrun fixtureAnswers (ofOC (checkTokenEpOC (L := 64)
      (valueClaims [tokenClaim fixtureCd fixtureCm fixturePoint Fp2.zero] Fp2.one) 1 256 fixtureTr)) 38 []).1 = .ok () ∧
    ((mrun fixtureAnswers (ofOC (checkOpeningOC (L := 64) (SolB1DCheckDraws.inputAGeom 1) 12
      fixtureBadParts fixtureTr)) 0 []).1 ≠ .ok () ∧
    (mrun fixtureAnswers (ofOC (checkOpeningOC (L := 64) (SolB1DCheckDraws.inputAGeom 1) 12
      fixtureBadParts fixtureTr)) 0 []).2.length = 0) ∧
    Nonempty (PcsStdData GF shdP_K Unit shdP_teSpec 256)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), ⟨rfl, rfl⟩, fixture_values_preserve.1, fixture_values_preserve.2,
    fixture_token_values_preserve, fixture_parts_refuse, fixture_actual_token_data⟩

end ZK60.Lib.SegmentRun.JPrivacy.SolB1DClaimChecks
