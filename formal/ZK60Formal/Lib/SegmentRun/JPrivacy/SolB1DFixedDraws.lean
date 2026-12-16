/-
Fixed-answer endpoint draws and exact replay of scalar challenge vectors.
Replayed challenge positions and fresh index-squeeze positions are independent
parameters until the enclosing tagged program supplies their actual cursors.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.SolB1DAHOpen
import ZK60Formal.Lib.SegmentRun.JPrivacy.B1OpenMAH

set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 400000

namespace ZK60.Lib.SegmentRun.JPrivacy.SolB1DFixedDraws

open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.HonestShield
open ZK60.HonestShieldU1 ZK60.ProtocolClassify ZK60.RunShape ZK60.RunShape.Shield
open ZK60.Circuit (GF)
open ZK60.Lib.SegmentRun.JPrivacy.ShieldProtocolBridge (AdmissibleFor)
open ZK60.Lib.SegmentRun.JPrivacy.CompleteNativeCoinsBridge
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DAHOpen
open ZK60.HonestClassify
open ZK60.Lib.SegmentRun.JPrivacy.B1Tagged (TOC)
open ZK60.Lib.SegmentRun.JPrivacy.B1Tagged.TOC (mrun reaskL)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SlotRep (jcSqOC jcChVecOC)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DAHData

/-- Consume only named replay positions. Failure means an unlisted query was
reached; no fresh-query behavior is substituted for the actual program. -/
def consume {Q D α : Type} (v : ℕ → D) : List ℕ → OC Q D α → Option (α × List ℕ)
  | ps, .ret a => some (a, ps)
  | [], .ask _ _ => none
  | p :: ps, .ask _ k => consume v ps (k (v p))

theorem consume_bind {Q D α β : Type} (v : ℕ → D) (A : OC Q D α)
    (f : α → OC Q D β) (ps : List ℕ) :
    consume v ps (A.bind f) = (consume v ps A).bind (fun r => consume v r.2 (f r.1)) := by
  induction A generalizing ps with
  | ret a => simp only [OC.bind, consume, Option.bind_some]
  | ask q k ih =>
    cases ps with
    | nil => rfl
    | cons p ps => exact ih (v p) ps

/-- A successful named replay is exactly the actual tagged model run, at any
fresh cursor and existing log, without an oracle-realizability assumption. -/
theorem consume_mrun {Q D α : Type} (v : ℕ → D) (A : OC Q D α) (ps : List ℕ)
    (a : α) (rest : List ℕ) (h : consume v ps A = some (a, rest))
    (n : ℕ) (log : List Q) : mrun v (reaskL ps A) n log = (a, log) := by
  induction A generalizing ps with
  | ret a0 =>
    rw [consume] at h
    have he := Option.some.inj h
    cases he
    rw [reaskL, mrun]
  | ask q k ih =>
    cases ps with
    | nil => cases h
    | cons p ps => exact ih (v p) ps h

/-- Pure transcript update for one already supplied squeeze answer. -/
def advance (t : Tr) (d : Dig) : Tr := { t with state := d, counter := t.counter + 1 }

def replayFp (v : ℕ → Dig) : List ℕ → Tr → List Fp2 × Tr
  | [], t => ([], t)
  | p :: ps, t =>
    let r := replayFp v ps (advance t (v p))
    (challengeFp2Of (v p) :: r.1, r.2)

theorem replayFp_values (v : ℕ → Dig) (ps : List ℕ) (t : Tr) :
    (replayFp v ps t).1 = ps.map (fun p => challengeFp2Of (v p)) := by
  induction ps generalizing t with
  | nil => rfl
  | cons p ps ih => simp only [replayFp, ih, List.map_cons]

theorem consume_sq {L : ℕ} (hL : 47 ≤ L) (v : ℕ → Dig) (p : ℕ) (ps : List ℕ) (t : Tr) :
    consume v (p :: ps) (jcSqOC (L := L) t) = some ((v p, advance t (v p)), ps) := by
  unfold jcSqOC
  rw [dite_eq_left (by rw [squeezeMsg_length]; exact hL)]
  simp only [consume, advance]

/-- Exact scalar-vector replay, retaining any unused suffix of the position list. -/
theorem consume_chVec {L : ℕ} (hL : 47 ≤ L) (v : ℕ → Dig) (ps tail : List ℕ) (t : Tr) :
    consume v (ps ++ tail) (jcChVecOC (L := L) t ps.length) = some (replayFp v ps t, tail) := by
  induction ps generalizing t with
  | nil => rw [List.nil_append, List.length_nil, jcChVecOC, consume, replayFp]
  | cons p ps ih =>
    rw [List.length_cons, jcChVecOC, consume_bind, List.cons_append, consume_sq hL]
    dsimp only [Option.bind_some]
    rw [consume_bind, ih]
    simp only [Option.bind_some, consume, replayFp]

theorem mrun_replay_chVec {L : ℕ} (hL : 47 ≤ L) (v : ℕ → Dig) (ps : List ℕ)
    (t : Tr) (n : ℕ) (log : List (QB L)) :
    mrun v (reaskL ps (jcChVecOC t ps.length)) n log = (replayFp v ps t, log) :=
  consume_mrun v _ ps _ [] (by simpa only [List.append_nil] using consume_chVec hL v ps [] t) n log

/-- The exact vector encoded at a contiguous block of answer positions. -/
def fpVec (v : ℕ → Dig) (base n : ℕ) : List Fp2 :=
  (List.range n).map (fun j => challengeFp2Of (v (base + j)))

theorem fpVec_length (v : ℕ → Dig) (base n : ℕ) : (fpVec v base n).length = n := by
  simp only [fpVec, List.length_map, List.length_range]

theorem replayFp_range (v : ℕ → Dig) (base n : ℕ) (t : Tr) :
    (replayFp v ((List.range n).map (base + ·)) t).1 = fpVec v base n := by
  rw [replayFp_values]
  simp only [List.map_map, Function.comp_def, fpVec]

/-- A bounded function representing a list without removing duplicate samples. -/
def sample {k N : ℕ} (l : List ℕ) (hlen : l.length = k) (hlt : ∀ j ∈ l, j < N) : Fin k → Fin N :=
  fun i => ⟨l[i.val]'(by omega), hlt _ (List.getElem_mem (by omega))⟩

theorem sample_values {k N : ℕ} (l : List ℕ) (hlen : l.length = k) (hlt : ∀ j ∈ l, j < N) :
    List.ofFn (fun i => (sample l hlen hlt i).val) = l := by
  refine List.ext_getElem (by rw [List.length_ofFn, hlen]) fun i hi hj => ?_
  simp only [List.getElem_ofFn, sample]

def indexDigests (v : ℕ → Dig) (base : ℕ) : List Dig :=
  (List.range 64).map (fun j => v (base + j))

def indexList (v : ℕ → Dig) (base : ℕ) : List ℕ := idxOf (2 ^ 14) 256 (indexDigests v base)

theorem indexList_length (v : ℕ → Dig) (base : ℕ) : (indexList v base).length = 256 := by
  rw [indexList, idxOf_length]
  simp only [indexDigests, List.length_map, List.length_range]
  rfl

theorem indexList_lt (v : ℕ → Dig) (base : ℕ) : ∀ j ∈ indexList v base, j < 2 ^ 14 :=
  idxOf_lt (2 ^ 14) 256 (by decide) (indexDigests v base)

def indices (v : ℕ → Dig) (base : ℕ) : Fin 256 → Fin (2 ^ 14) :=
  sample (indexList v base) (indexList_length v base) (indexList_lt v base)

theorem indices_values (v : ℕ → Dig) (base : ℕ) :
    List.ofFn (fun j => (indices v base j).val) = indexList v base :=
  sample_values _ _ _

/-- Scalar challenges replay the earlier check block; index squeezes use the
fresh opener cursor after its grouped-vector absorbs and proximity absorb. -/
def makeDraws (v : ℕ → Dig) (nA nH rowsA rowsH aBase hBase aFresh hFresh groupsA groupsH : ℕ) : AHDraws where
  idxA := indices v (aFresh + groupsA + 1)
  idxH := indices v (hFresh + groupsH + 1)
  lamsA := fpVec v aBase nA
  lamsH := fpVec v hBase nH
  proxA := fpVec v (aBase + nA) rowsA
  proxH := fpVec v (hBase + nH) rowsH

def inputDraws (v : ℕ → Dig) (clA accH : List Block.ZClaim) (aBase hBase aFresh hFresh : ℕ) : AHDraws :=
  makeDraws v clA.length (accH ++ [inputSum]).length 41 76 aBase hBase aFresh hFresh
    (groupZclaims (clA.map toZClaim) 41 12).length
    (groupZclaims ((accH ++ [inputSum]).map toZClaim) 76 12).length

def outputDraws (v : ℕ → Dig) (clA accH : List Block.ZClaim) (aBase hBase aFresh hFresh : ℕ) : AHDraws :=
  makeDraws v clA.length (accH ++ [outputSum]).length 76 38 aBase hBase aFresh hFresh
    (groupZclaims (clA.map toZClaim) 76 12).length
    (groupZclaims ((accH ++ [outputSum]).map toZClaim) 38 12).length

theorem input_a_metadata (v : ℕ → Dig) (clA accH : List Block.ZClaim)
    (aBase hBase aFresh hFresh : ℕ) :
    clA.length = (inputDraws v clA accH aBase hBase aFresh hFresh).lamsA.length ∧
    (inputDraws v clA accH aBase hBase aFresh hFresh).proxA.length = 41 := by
  simp only [inputDraws, makeDraws, fpVec_length, and_self]

theorem input_h_metadata (v : ℕ → Dig) (clA accH : List Block.ZClaim)
    (aBase hBase aFresh hFresh : ℕ) :
    (accH ++ [inputSum]).length = (inputDraws v clA accH aBase hBase aFresh hFresh).lamsH.length ∧
    (inputDraws v clA accH aBase hBase aFresh hFresh).proxH.length = 76 := by
  simp only [inputDraws, makeDraws, fpVec_length, and_self]

theorem output_a_metadata (v : ℕ → Dig) (clA accH : List Block.ZClaim)
    (aBase hBase aFresh hFresh : ℕ) :
    clA.length = (outputDraws v clA accH aBase hBase aFresh hFresh).lamsA.length ∧
    (outputDraws v clA accH aBase hBase aFresh hFresh).proxA.length = 76 := by
  simp only [outputDraws, makeDraws, fpVec_length, and_self]

theorem output_h_metadata (v : ℕ → Dig) (clA accH : List Block.ZClaim)
    (aBase hBase aFresh hFresh : ℕ) :
    (accH ++ [outputSum]).length = (outputDraws v clA accH aBase hBase aFresh hFresh).lamsH.length ∧
    (outputDraws v clA accH aBase hBase aFresh hFresh).proxH.length = 38 := by
  simp only [outputDraws, makeDraws, fpVec_length, and_self]

theorem input_a_answers (tag : MTag) (R : ClassifyRunPublicP shieldS0) (emb : Dig) (row : ℕ)
    (ch : List Fp2) (hV : R.inp.V = 131072) (v : ℕ) (answers : ℕ → Dig) (aBase hBase aFresh hFresh : ℕ)
    (clA accH : List Block.ZClaim)
    (hlen : (accH ++ [inputSum]).length = 4)
    (haudA : auditClaims clA (2 ^ 12) 41 (List.range' 33 6) none 39 = .ok ())
    (haudH : auditClaims (accH ++ [inputSum]) (2 ^ 12) 76 (List.range' 68 6) (some (66, 67)) 74 = .ok ())
    (hopA : openingAuditOk (inputDraws answers clA accH aBase hBase aFresh hFresh).lamsA (inputDraws answers clA accH aBase hBase aFresh hFresh).proxA 41 39 = true)
    (hopH : openingAuditOk (inputDraws answers clA accH aBase hBase aFresh hFresh).lamsH (inputDraws answers clA accH aBase hBase aFresh hFresh).proxH 76 74 = true)
    (y : AdmissibleFor R v) (base : IncRandU1)
    (c : PcsAHCoins GF ⟨shdP_incASpec, shdP_incHSpec⟩)
    (l2 : SegL2Coins GF shdP_K (shdP_L2Spec ⟨0, by decide⟩))
    (cl : List Block.ZClaim) (hparts : cl.map Block.ZClaim.parts = clA.map Block.ZClaim.parts)
    (tree : MerkleLevels 14) :
    tableOpen 41 (shdP_incTA y.val (jIncCoinsToRand base c l2).toR13) cl (inputDraws answers clA accH aBase hBase aFresh hFresh).lamsA (inputDraws answers clA accH aBase hBase aFresh hFresh).proxA (inputDraws answers clA accH aBase hBase aFresh hFresh).idxA tree =
      openA (inputDraws answers clA accH aBase hBase aFresh hFresh) clA haudA tree ((inputData tag R emb row ch hV v (inputDraws answers clA accH aBase hBase aFresh hFresh) clA accH hlen haudA haudH hopA hopH).view y c) :=
  input_a_opening tag R emb row ch hV v (inputDraws answers clA accH aBase hBase aFresh hFresh) clA accH hlen haudA haudH hopA hopH y base c l2 cl hparts
    (input_a_metadata answers clA accH aBase hBase aFresh hFresh).1 (input_a_metadata answers clA accH aBase hBase aFresh hFresh).2 tree

theorem input_h_answers (tag : MTag) (R : ClassifyRunPublicP shieldS0) (emb : Dig) (row : ℕ)
    (ch : List Fp2) (hV : R.inp.V = 131072) (v : ℕ) (answers : ℕ → Dig) (aBase hBase aFresh hFresh : ℕ)
    (clA accH : List Block.ZClaim)
    (hlen : (accH ++ [inputSum]).length = 4)
    (haudA : auditClaims clA (2 ^ 12) 41 (List.range' 33 6) none 39 = .ok ())
    (haudH : auditClaims (accH ++ [inputSum]) (2 ^ 12) 76 (List.range' 68 6) (some (66, 67)) 74 = .ok ())
    (hopA : openingAuditOk (inputDraws answers clA accH aBase hBase aFresh hFresh).lamsA (inputDraws answers clA accH aBase hBase aFresh hFresh).proxA 41 39 = true)
    (hopH : openingAuditOk (inputDraws answers clA accH aBase hBase aFresh hFresh).lamsH (inputDraws answers clA accH aBase hBase aFresh hFresh).proxH 76 74 = true)
    (y : AdmissibleFor R v) (base : IncRandU1)
    (c : PcsAHCoins GF ⟨shdP_incASpec, shdP_incHSpec⟩)
    (l2 : SegL2Coins GF shdP_K (shdP_L2Spec ⟨0, by decide⟩))
    (cl : List Block.ZClaim) (hparts : cl.map Block.ZClaim.parts = (accH ++ [inputSum]).map Block.ZClaim.parts)
    (tree : MerkleLevels 14) :
    tableOpen 76 (shdP_incTH R emb y.val (jIncCoinsToRand base c l2).toR13 ch) cl (inputDraws answers clA accH aBase hBase aFresh hFresh).lamsH (inputDraws answers clA accH aBase hBase aFresh hFresh).proxH (inputDraws answers clA accH aBase hBase aFresh hFresh).idxH tree =
      openH (inputDraws answers clA accH aBase hBase aFresh hFresh) (accH ++ [inputSum]) hlen haudH tree ((inputData tag R emb row ch hV v (inputDraws answers clA accH aBase hBase aFresh hFresh) clA accH hlen haudA haudH hopA hopH).view y c) :=
  input_h_opening tag R emb row ch hV v (inputDraws answers clA accH aBase hBase aFresh hFresh) clA accH hlen haudA haudH hopA hopH y base c l2 cl hparts
    (input_h_metadata answers clA accH aBase hBase aFresh hFresh).1 (input_h_metadata answers clA accH aBase hBase aFresh hFresh).2 tree

theorem output_a_answers (tag : MTag) (R : ClassifyRunPublicP shieldS0) (hout : R.out.Valid)
    (wd : Dig) (row v : ℕ) (gamma alpha : Fp2) (answers : ℕ → Dig) (aBase hBase aFresh hFresh : ℕ)
    (clA accH : List Block.ZClaim)
    (hlen : (accH ++ [outputSum]).length = 10)
    (haudA : auditClaims clA (2 ^ 12) 76 (List.range' 16 58) none 74 = .ok ())
    (haudH : auditClaims (accH ++ [outputSum]) (2 ^ 12) 38 (List.range' 18 18) (some (16, 17)) 36 = .ok ())
    (hopA : openingAuditOk (outputDraws answers clA accH aBase hBase aFresh hFresh).lamsA (outputDraws answers clA accH aBase hBase aFresh hFresh).proxA 76 74 = true)
    (hopH : openingAuditOk (outputDraws answers clA accH aBase hBase aFresh hFresh).lamsH (outputDraws answers clA accH aBase hBase aFresh hFresh).proxH 38 36 = true)
    (y : AdmissibleFor R v)
    (c : PcsAHCoins GF ⟨shdP_outcASpec, shdP_outcHSpec⟩)
    (l2 : SegL2Coins GF shdP_K (shdP_L2Spec ⟨27, by decide⟩))
    (cl : List Block.ZClaim) (hparts : cl.map Block.ZClaim.parts = clA.map Block.ZClaim.parts)
    (tree : MerkleLevels 14) :
    tableOpen 76 (shdP_outcTA R (outcWitness_of_adm R hout (admissibleInput y).val (admissibleInput y).property) (jOutcCoinsToRand c l2)) cl (outputDraws answers clA accH aBase hBase aFresh hFresh).lamsA (outputDraws answers clA accH aBase hBase aFresh hFresh).proxA (outputDraws answers clA accH aBase hBase aFresh hFresh).idxA tree =
      openA (outputDraws answers clA accH aBase hBase aFresh hFresh) clA haudA tree ((outputData tag R hout wd row v gamma alpha (outputDraws answers clA accH aBase hBase aFresh hFresh) clA accH hlen haudA haudH hopA hopH).view y c) :=
  output_a_opening tag R hout wd row v gamma alpha (outputDraws answers clA accH aBase hBase aFresh hFresh) clA accH hlen haudA haudH hopA hopH y c l2 cl hparts
    (output_a_metadata answers clA accH aBase hBase aFresh hFresh).1 (output_a_metadata answers clA accH aBase hBase aFresh hFresh).2 tree

theorem output_h_answers (tag : MTag) (R : ClassifyRunPublicP shieldS0) (hout : R.out.Valid)
    (wd : Dig) (row v : ℕ) (gamma alpha : Fp2) (answers : ℕ → Dig) (aBase hBase aFresh hFresh : ℕ)
    (clA accH : List Block.ZClaim)
    (hlen : (accH ++ [outputSum]).length = 10)
    (haudA : auditClaims clA (2 ^ 12) 76 (List.range' 16 58) none 74 = .ok ())
    (haudH : auditClaims (accH ++ [outputSum]) (2 ^ 12) 38 (List.range' 18 18) (some (16, 17)) 36 = .ok ())
    (hopA : openingAuditOk (outputDraws answers clA accH aBase hBase aFresh hFresh).lamsA (outputDraws answers clA accH aBase hBase aFresh hFresh).proxA 76 74 = true)
    (hopH : openingAuditOk (outputDraws answers clA accH aBase hBase aFresh hFresh).lamsH (outputDraws answers clA accH aBase hBase aFresh hFresh).proxH 38 36 = true)
    (y : AdmissibleFor R v)
    (c : PcsAHCoins GF ⟨shdP_outcASpec, shdP_outcHSpec⟩)
    (l2 : SegL2Coins GF shdP_K (shdP_L2Spec ⟨27, by decide⟩))
    (cl : List Block.ZClaim) (hparts : cl.map Block.ZClaim.parts = (accH ++ [outputSum]).map Block.ZClaim.parts)
    (tree : MerkleLevels 14) :
    tableOpen 38 (shdP_outcTH R (outcWitness_of_adm R hout (admissibleInput y).val (admissibleInput y).property) (jOutcCoinsToRand c l2) gamma alpha) cl (outputDraws answers clA accH aBase hBase aFresh hFresh).lamsH (outputDraws answers clA accH aBase hBase aFresh hFresh).proxH (outputDraws answers clA accH aBase hBase aFresh hFresh).idxH tree =
      openH (outputDraws answers clA accH aBase hBase aFresh hFresh) (accH ++ [outputSum]) hlen haudH tree ((outputData tag R hout wd row v gamma alpha (outputDraws answers clA accH aBase hBase aFresh hFresh) clA accH hlen haudA haudH hopA hopH).view y c) :=
  output_h_opening tag R hout wd row v gamma alpha (outputDraws answers clA accH aBase hBase aFresh hFresh) clA accH hlen haudA haudH hopA hopH y c l2 cl hparts
    (output_h_metadata answers clA accH aBase hBase aFresh hFresh).1 (output_h_metadata answers clA accH aBase hBase aFresh hFresh).2 tree

open ZK60.Lib.SegmentRun.JHonest.AdmTokSJ
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DAHRows
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DAHRead

def fixtureOne : Dig := ⟨1 :: List.replicate 31 0, by decide⟩
def fixtureU : Dig := ⟨List.replicate 16 0 ++ (1 :: List.replicate 15 0), by decide⟩

theorem fixture_one_decode : challengeFp2Of fixtureOne = Fp2.one := by decide +kernel
theorem fixture_u_decode : challengeFp2Of fixtureU = Block.fp2U := by decide +kernel

/-- Four independent proximity pairs at their actual replay coordinates. -/
def fixtureAnswers (i : ℕ) : Dig :=
  if i = 43 ∨ i = 179 ∨ i = 404 ∨ i = 547 then fixtureU else fixtureOne

def fixtureIn : AHDraws :=
  inputDraws fixtureAnswers (fixtureClaims 33 3) (fixtureClaims 68 3) 0 100 1000 2000

def fixtureOut : AHDraws :=
  outputDraws fixtureAnswers (fixtureClaims 16 29) (fixtureClaims 18 9) 300 500 1000 2000

theorem fixture_in_guard : openingAuditOk fixtureIn.lamsA fixtureIn.proxA 41 39 = true := by decide +kernel
theorem fixture_inh_guard : openingAuditOk fixtureIn.lamsH fixtureIn.proxH 76 74 = true := by decide +kernel
theorem fixture_out_guard : openingAuditOk fixtureOut.lamsA fixtureOut.proxA 76 74 = true := by decide +kernel
theorem fixture_outh_guard : openingAuditOk fixtureOut.lamsH fixtureOut.proxH 38 36 = true := by decide +kernel


theorem mrun_contiguous_values {L : ℕ} (hL : 47 ≤ L) (v : ℕ → Dig)
    (base count : ℕ) (t : Tr) (n : ℕ) (log : List (QB L)) :
    ((mrun v (reaskL ((List.range count).map (base + ·)) (jcChVecOC t count)) n log).1).1
      = fpVec v base count := by
  have h := mrun_replay_chVec hL v ((List.range count).map (base + ·)) t n log
  rw [List.length_map, List.length_range] at h
  rw [h]
  exact replayFp_range v base count t

/-- The bounded sample function restores the original list's ordered map. -/
theorem indices_map {β : Type} (v : ℕ → Dig) (base : ℕ) (f : ℕ → β) :
    List.ofFn (fun j => f (indices v base j).val) = (indexList v base).map f := by
  rw [← indices_values v base, List.map_ofFn]
  rfl

def fixtureTr : Tr := ⟨zeroDig, 0, none⟩

theorem fixture_replay_values :
    ((mrun fixtureAnswers (reaskL [43, 0] (jcChVecOC (L := 64) fixtureTr 2)) 1000 []).1).1
      = [Block.fp2U, Fp2.one] := by
  have h := mrun_replay_chVec (L := 64) (by decide) fixtureAnswers [43, 0] fixtureTr 1000 []
  simp only [List.length_cons, List.length_nil] at h
  rw [h, replayFp_values]
  decide +kernel

theorem fixture_fresh_cursor_wrong :
    ((mrun fixtureAnswers (reaskL [43, 0] (jcChVecOC (L := 64) fixtureTr 2)) 1000 []).1).1
      ≠ fpVec fixtureAnswers 1000 2 := by
  rw [fixture_replay_values]
  decide +kernel

theorem fixture_input_a_answers (tree : MerkleLevels 14) :
    tableOpen 41 (shdP_incTA fixtureInput.val (jIncCoinsToRand fixtureBase fixtureCoins fixtureL2).toR13) (fixtureClaims 33 3) (fixtureIn).lamsA (fixtureIn).proxA (fixtureIn).idxA tree =
      openA (fixtureIn) (fixtureClaims 33 3) fixture_input_auditA tree ((inputData SolB1DEncoder.fixtureTag admRunS zeroDig 128 ([Block.fp2U, Fp2.one, Fp2.one] ++ List.replicate 12 Fp2.zero) admRunS_V 0 (fixtureIn) (fixtureClaims 33 3) (fixtureClaims 68 3) fixture_input_len fixture_input_auditA fixture_input_auditH fixture_in_guard fixture_inh_guard).view fixtureInput fixtureCoins) :=
  input_a_answers SolB1DEncoder.fixtureTag admRunS zeroDig 128 ([Block.fp2U, Fp2.one, Fp2.one] ++ List.replicate 12 Fp2.zero) admRunS_V 0 fixtureAnswers 0 100 1000 2000 (fixtureClaims 33 3) (fixtureClaims 68 3) fixture_input_len fixture_input_auditA fixture_input_auditH fixture_in_guard fixture_inh_guard fixtureInput fixtureBase fixtureCoins fixtureL2 (fixtureClaims 33 3) rfl tree

theorem fixture_input_h_answers (tree : MerkleLevels 14) :
    tableOpen 76 (shdP_incTH admRunS zeroDig fixtureInput.val (jIncCoinsToRand fixtureBase fixtureCoins fixtureL2).toR13 ([Block.fp2U, Fp2.one, Fp2.one] ++ List.replicate 12 Fp2.zero)) (fixtureClaims 68 3 ++ [inputSum]) (fixtureIn).lamsH (fixtureIn).proxH (fixtureIn).idxH tree =
      openH (fixtureIn) ((fixtureClaims 68 3) ++ [inputSum]) fixture_input_len fixture_input_auditH tree ((inputData SolB1DEncoder.fixtureTag admRunS zeroDig 128 ([Block.fp2U, Fp2.one, Fp2.one] ++ List.replicate 12 Fp2.zero) admRunS_V 0 (fixtureIn) (fixtureClaims 33 3) (fixtureClaims 68 3) fixture_input_len fixture_input_auditA fixture_input_auditH fixture_in_guard fixture_inh_guard).view fixtureInput fixtureCoins) :=
  input_h_answers SolB1DEncoder.fixtureTag admRunS zeroDig 128 ([Block.fp2U, Fp2.one, Fp2.one] ++ List.replicate 12 Fp2.zero) admRunS_V 0 fixtureAnswers 0 100 1000 2000 (fixtureClaims 33 3) (fixtureClaims 68 3) fixture_input_len fixture_input_auditA fixture_input_auditH fixture_in_guard fixture_inh_guard fixtureInput fixtureBase fixtureCoins fixtureL2 (fixtureClaims 68 3 ++ [inputSum]) rfl tree

theorem fixture_output_a_answers (tree : MerkleLevels 14) :
    tableOpen 76 (shdP_outcTA admRunS (outcWitness_of_adm admRunS admRunS_outValid (admissibleInput fixtureInput).val (admissibleInput fixtureInput).property) (jOutcCoinsToRand fixtureOutputCoins fixtureOutputL2)) (fixtureClaims 16 29) (fixtureOut).lamsA (fixtureOut).proxA (fixtureOut).idxA tree =
      openA (fixtureOut) (fixtureClaims 16 29) fixture_output_auditA tree ((outputData SolB1DEncoder.fixtureTag admRunS admRunS_outValid zeroDig 128 0 Fp2.one Block.fp2U (fixtureOut) (fixtureClaims 16 29) (fixtureClaims 18 9) fixture_output_len fixture_output_auditA fixture_output_auditH fixture_out_guard fixture_outh_guard).view fixtureInput fixtureOutputCoins) :=
  output_a_answers SolB1DEncoder.fixtureTag admRunS admRunS_outValid zeroDig 128 0 Fp2.one Block.fp2U fixtureAnswers 300 500 1000 2000 (fixtureClaims 16 29) (fixtureClaims 18 9) fixture_output_len fixture_output_auditA fixture_output_auditH fixture_out_guard fixture_outh_guard fixtureInput fixtureOutputCoins fixtureOutputL2 (fixtureClaims 16 29) rfl tree

theorem fixture_output_h_answers (tree : MerkleLevels 14) :
    tableOpen 38 (shdP_outcTH admRunS (outcWitness_of_adm admRunS admRunS_outValid (admissibleInput fixtureInput).val (admissibleInput fixtureInput).property) (jOutcCoinsToRand fixtureOutputCoins fixtureOutputL2) Fp2.one Block.fp2U) (fixtureClaims 18 9 ++ [outputSum]) (fixtureOut).lamsH (fixtureOut).proxH (fixtureOut).idxH tree =
      openH (fixtureOut) ((fixtureClaims 18 9) ++ [outputSum]) fixture_output_len fixture_output_auditH tree ((outputData SolB1DEncoder.fixtureTag admRunS admRunS_outValid zeroDig 128 0 Fp2.one Block.fp2U (fixtureOut) (fixtureClaims 16 29) (fixtureClaims 18 9) fixture_output_len fixture_output_auditA fixture_output_auditH fixture_out_guard fixture_outh_guard).view fixtureInput fixtureOutputCoins) :=
  output_h_answers SolB1DEncoder.fixtureTag admRunS admRunS_outValid zeroDig 128 0 Fp2.one Block.fp2U fixtureAnswers 300 500 1000 2000 (fixtureClaims 16 29) (fixtureClaims 18 9) fixture_output_len fixture_output_auditA fixture_output_auditH fixture_out_guard fixture_outh_guard fixtureInput fixtureOutputCoins fixtureOutputL2 (fixtureClaims 18 9 ++ [outputSum]) rfl tree

noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := classifySpecP admRunS admTokS = some 0 ∧
    openingAuditOk fixtureIn.lamsA fixtureIn.proxA 41 39 = true ∧
    openingAuditOk fixtureIn.lamsH fixtureIn.proxH 76 74 = true ∧
    openingAuditOk fixtureOut.lamsA fixtureOut.proxA 76 74 = true ∧
    openingAuditOk fixtureOut.lamsH fixtureOut.proxH 38 36 = true
  honestAccepts _ :=
    (tableOpen 41 (shdP_incTA fixtureInput.val (jIncCoinsToRand fixtureBase fixtureCoins fixtureL2).toR13) (fixtureClaims 33 3) (fixtureIn).lamsA (fixtureIn).proxA (fixtureIn).idxA (SolB1DAHOpen.fixtureTree 14) =
      openA (fixtureIn) (fixtureClaims 33 3) fixture_input_auditA (SolB1DAHOpen.fixtureTree 14) ((inputData SolB1DEncoder.fixtureTag admRunS zeroDig 128 ([Block.fp2U, Fp2.one, Fp2.one] ++ List.replicate 12 Fp2.zero) admRunS_V 0 (fixtureIn) (fixtureClaims 33 3) (fixtureClaims 68 3) fixture_input_len fixture_input_auditA fixture_input_auditH fixture_in_guard fixture_inh_guard).view fixtureInput fixtureCoins)) ∧
    (tableOpen 76 (shdP_incTH admRunS zeroDig fixtureInput.val (jIncCoinsToRand fixtureBase fixtureCoins fixtureL2).toR13 ([Block.fp2U, Fp2.one, Fp2.one] ++ List.replicate 12 Fp2.zero)) (fixtureClaims 68 3 ++ [inputSum]) (fixtureIn).lamsH (fixtureIn).proxH (fixtureIn).idxH (SolB1DAHOpen.fixtureTree 14) =
      openH (fixtureIn) ((fixtureClaims 68 3) ++ [inputSum]) fixture_input_len fixture_input_auditH (SolB1DAHOpen.fixtureTree 14) ((inputData SolB1DEncoder.fixtureTag admRunS zeroDig 128 ([Block.fp2U, Fp2.one, Fp2.one] ++ List.replicate 12 Fp2.zero) admRunS_V 0 (fixtureIn) (fixtureClaims 33 3) (fixtureClaims 68 3) fixture_input_len fixture_input_auditA fixture_input_auditH fixture_in_guard fixture_inh_guard).view fixtureInput fixtureCoins)) ∧
    (tableOpen 76 (shdP_outcTA admRunS (outcWitness_of_adm admRunS admRunS_outValid (admissibleInput fixtureInput).val (admissibleInput fixtureInput).property) (jOutcCoinsToRand fixtureOutputCoins fixtureOutputL2)) (fixtureClaims 16 29) (fixtureOut).lamsA (fixtureOut).proxA (fixtureOut).idxA (SolB1DAHOpen.fixtureTree 14) =
      openA (fixtureOut) (fixtureClaims 16 29) fixture_output_auditA (SolB1DAHOpen.fixtureTree 14) ((outputData SolB1DEncoder.fixtureTag admRunS admRunS_outValid zeroDig 128 0 Fp2.one Block.fp2U (fixtureOut) (fixtureClaims 16 29) (fixtureClaims 18 9) fixture_output_len fixture_output_auditA fixture_output_auditH fixture_out_guard fixture_outh_guard).view fixtureInput fixtureOutputCoins)) ∧
    (tableOpen 38 (shdP_outcTH admRunS (outcWitness_of_adm admRunS admRunS_outValid (admissibleInput fixtureInput).val (admissibleInput fixtureInput).property) (jOutcCoinsToRand fixtureOutputCoins fixtureOutputL2) Fp2.one Block.fp2U) (fixtureClaims 18 9 ++ [outputSum]) (fixtureOut).lamsH (fixtureOut).proxH (fixtureOut).idxH (SolB1DAHOpen.fixtureTree 14) =
      openH (fixtureOut) ((fixtureClaims 18 9) ++ [outputSum]) fixture_output_len fixture_output_auditH (SolB1DAHOpen.fixtureTree 14) ((outputData SolB1DEncoder.fixtureTag admRunS admRunS_outValid zeroDig 128 0 Fp2.one Block.fp2U (fixtureOut) (fixtureClaims 16 29) (fixtureClaims 18 9) fixture_output_len fixture_output_auditA fixture_output_auditH fixture_out_guard fixture_outh_guard).view fixtureInput fixtureOutputCoins)) ∧
    (((mrun fixtureAnswers (reaskL [43, 0] (jcChVecOC (L := 64) fixtureTr 2)) 1000 []).1).1
      = [Block.fp2U, Fp2.one]) ∧
    (((mrun fixtureAnswers (reaskL [43, 0] (jcChVecOC (L := 64) fixtureTr 2)) 1000 []).1).1
      ≠ fpVec fixtureAnswers 1000 2)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), ⟨admTokS_admissible, fixture_in_guard, fixture_inh_guard, fixture_out_guard, fixture_outh_guard⟩,
    fixture_input_a_answers (SolB1DAHOpen.fixtureTree 14), fixture_input_h_answers (SolB1DAHOpen.fixtureTree 14), fixture_output_a_answers (SolB1DAHOpen.fixtureTree 14), fixture_output_h_answers (SolB1DAHOpen.fixtureTree 14), fixture_replay_values, fixture_fresh_cursor_wrong⟩

end ZK60.Lib.SegmentRun.JPrivacy.SolB1DFixedDraws
