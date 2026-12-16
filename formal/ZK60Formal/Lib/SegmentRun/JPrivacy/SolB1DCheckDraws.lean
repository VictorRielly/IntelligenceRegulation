/-
Accepted fixed-answer opening checks supply their audit metadata and exact
fresh-query counts, including the code's early zero-coefficient refusal.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.SolB1DTreeValues
import ZK60Formal.Lib.SegmentRun.JPrivacy.QLInC

set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 600000

namespace ZK60.Lib.SegmentRun.JPrivacy.SolB1DCheckDraws

open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.HonestShield
open ZK60.Circuit (GF)
open ZK60.HonestClassify
open ZK60.ProtocolClassify
open ZK60.RunShape ZK60.RunShape.Shield
open ZK60.Lib.SegmentRun.JPrivacy.ShieldProtocolBridge (AdmissibleFor)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DAHData
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DTokenWeights (tokenClaim auditedTokenData)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DFixedDraws
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DRhosReplay
  (positions positions_succ positions_append fresh_mrun_of_consume replayFp_append_trace consume_fp_block)
open ZK60.Lib.SegmentRun.JPrivacy.B1Tagged.TOC (mrun ofOC ofOC_bind mrun_bindC)
open ZK60.Lib.SegmentRun.JPrivacy.QLBase (ebind)
open ZK60.Lib.SegmentRun.JPrivacy.QLEpV (groupDrawsOC gdFoldOC openingChallengesOC checkOpeningOC)
open ZK60.Lib.SegmentRun.JPrivacy.QLInC (checkTokenEpOC)
open ZK60.Exec.StageV (partRows epMaskRows)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SlotRep (jcSqOC jcChVecOC)

/-- Fresh interpretation of an actual OC bind, preserving its actual log. -/
theorem mrun_ofOC_bind {Q D α β : Type} (v : ℕ → D) (A : OC Q D α)
    (f : α → OC Q D β) (n : ℕ) (log : List Q) :
    mrun v (ofOC (A.bind f)) n log =
      mrun v (ofOC (f (mrun v (ofOC A) n log).1))
        (n + ((mrun v (ofOC A) n log).2.length - log.length)) (mrun v (ofOC A) n log).2 := by
  rw [ofOC_bind A f n, mrun_bindC]

theorem fpVec_succ (v : ℕ → Dig) (base n : ℕ) :
    fpVec v base (n + 1) = challengeFp2Of (v base) :: fpVec v (base + 1) n := by
  have hp (b k : ℕ) : fpVec v b k = (positions b k).map (fun i => challengeFp2Of (v i)) := by
    simp only [fpVec, positions, List.map_map, Function.comp_def]
  rw [hp, positions_succ, List.map_cons, ← hp]

theorem fpVec_append (v : ℕ → Dig) (base m n : ℕ) :
    fpVec v base (m + n) = fpVec v base m ++ fpVec v (base + m) n := by
  have hp (b k : ℕ) : fpVec v b k = (positions b k).map (fun i => challengeFp2Of (v i)) := by
    simp only [fpVec, positions, List.map_map, Function.comp_def]
  rw [hp, positions_append, List.map_append, ← hp, ← hp]

theorem mrun_sq {L : ℕ} (h47 : 47 ≤ L) (v : ℕ → Dig) (t : Tr) (base : ℕ) (log : List (QB L)) :
    (mrun v (ofOC (jcSqOC t)) base log).1 = (v base, advance t (v base)) ∧
    (mrun v (ofOC (jcSqOC t)) base log).2.length = log.length + 1 := by
  apply fresh_mrun_of_consume v (jcSqOC (L := L) t) base 1 (v base, advance t (v base))
  have hp : positions base 1 = [base] := by rw [positions_succ]; rfl
  rw [hp]
  exact consume_sq h47 v base [] t

/-- Successful member draws have no zero lambda and consumed every requested
member, even though a refused run may stop early. -/
theorem groupDraws_mrun_ok {L : ℕ} (h47 : 47 ≤ L) (v : ℕ → Dig) :
    ∀ (n : ℕ) (t t' : Tr) (base : ℕ) (log : List (QB L)),
    (mrun v (ofOC (groupDrawsOC n t)) base log).1 = .ok t' →
    (fpVec v base n).any Fp2.isZero = false ∧
    t' = (replayFp v (positions base n) t).2 ∧
    (mrun v (ofOC (groupDrawsOC n t)) base log).2.length = log.length + n
  | 0, t, t', base, log, hok => by
    have ht : t = t' := Except.ok.inj hok
    subst t'
    simp only [groupDrawsOC, ofOC, mrun, fpVec, List.range_zero, List.map_nil,
      List.any_nil, positions, replayFp, Nat.add_zero, and_self]
  | n + 1, t, t', base, log, hok => by
    have hs := mrun_sq h47 v t base log
    have hd : (mrun v (ofOC (jcSqOC t)) base log).2.length - log.length = 1 := by omega
    rw [groupDrawsOC, mrun_ofOC_bind, hs.1, hd] at hok ⊢
    dsimp only at hok ⊢
    cases hz : (challengeFp2Of (v base)).isZero with
    | true =>
      rw [hz] at hok
      cases hok
    | false =>
      rw [hz] at hok
      simp only [Bool.false_eq_true, ite_false] at hok ⊢
      have hi := groupDraws_mrun_ok h47 v n (advance t (v base)) t' (base + 1)
        (mrun v (ofOC (jcSqOC t)) base log).2 hok
      refine ⟨?_, ?_, ?_⟩
      · rw [fpVec_succ, List.any_cons, hz, Bool.false_or, hi.1]
      · rw [positions_succ, replayFp]
        exact hi.2.1
      · rw [hi.2.2, hs.2]
        omega

/-- Accepted grouped draws consume exactly the sum of member counts. -/
theorem gdFold_mrun_ok {L : ℕ} (h47 : 47 ≤ L) (v : ℕ → Dig) :
    ∀ (counts : List ℕ) (t t' : Tr) (base : ℕ) (log : List (QB L)),
    (mrun v (ofOC (gdFoldOC counts t)) base log).1 = .ok t' →
    (fpVec v base counts.sum).any Fp2.isZero = false ∧
    t' = (replayFp v (positions base counts.sum) t).2 ∧
    (mrun v (ofOC (gdFoldOC counts t)) base log).2.length = log.length + counts.sum
  | [], t, t', base, log, hok => by
    have ht : t = t' := Except.ok.inj hok
    subst t'
    simp only [gdFoldOC, ofOC, mrun, fpVec, List.sum_nil, List.range_zero, List.map_nil,
      List.any_nil, positions, replayFp, Nat.add_zero, and_self]
  | c :: cs, t, t', base, log, hok => by
    rw [gdFoldOC, ebind, mrun_ofOC_bind] at hok ⊢
    cases hg : (mrun v (ofOC (groupDrawsOC c t)) base log).1 with
    | error e => rw [hg] at hok; cases hok
    | ok t1 =>
      have ha := groupDraws_mrun_ok h47 v c t t1 base log hg
      have hd : (mrun v (ofOC (groupDrawsOC c t)) base log).2.length - log.length = c := by omega
      rw [hg, hd] at hok
      rw [hd]
      have hi := gdFold_mrun_ok h47 v cs t1 t' (base + c)
        (mrun v (ofOC (groupDrawsOC c t)) base log).2 hok
      refine ⟨?_, ?_, ?_⟩
      · rw [List.sum_cons, fpVec_append, List.any_append, ha.1, hi.1]
        rfl
      · rw [List.sum_cons, positions_append, replayFp_append_trace, ← ha.2.1]
        exact hi.2.1
      · rw [hi.2.2, ha.2.2, List.sum_cons]
        omega

theorem mrun_fp_block {L : ℕ} (h47 : 47 ≤ L) (v : ℕ → Dig) (t : Tr)
    (base count : ℕ) (log : List (QB L)) :
    (mrun v (ofOC (jcChVecOC t count)) base log).1 =
      (fpVec v base count, (replayFp v (positions base count) t).2) ∧
    (mrun v (ofOC (jcChVecOC t count)) base log).2.length = log.length + count := by
  have hc := consume_fp_block (L := L) h47 v base count [] t
  simp only [List.append_nil] at hc
  have h := fresh_mrun_of_consume v (jcChVecOC (L := L) t count) base count _ hc log
  refine ⟨h.1.trans ?_, h.2⟩
  exact Prod.ext (replayFp_range v base count t) rfl

/-- Acceptance supplies the exact pure audit guard and exact fresh count. -/
theorem openingChallenges_mrun_ok {L : ℕ} (h47 : 47 ≤ L) (v : ℕ → Dig)
    (counts : List ℕ) (rows prox : ℕ) (t : Tr) (base : ℕ) (log : List (QB L))
    (hok : (mrun v (ofOC (openingChallengesOC counts rows prox t)) base log).1 = .ok ()) :
    openingAuditOk (fpVec v base counts.sum) (fpVec v (base + counts.sum) rows) rows prox = true ∧
    (mrun v (ofOC (openingChallengesOC counts rows prox t)) base log).2.length =
      log.length + (counts.sum + rows) := by
  rw [openingChallengesOC, ebind, mrun_ofOC_bind] at hok ⊢
  cases hg : (mrun v (ofOC (gdFoldOC counts t)) base log).1 with
  | error e => rw [hg] at hok; cases hok
  | ok t1 =>
    have ha := gdFold_mrun_ok h47 v counts t t1 base log hg
    have hd : (mrun v (ofOC (gdFoldOC counts t)) base log).2.length - log.length = counts.sum := by omega
    rw [hg, hd] at hok
    rw [hd]
    rw [mrun_ofOC_bind] at hok ⊢
    have hp := mrun_fp_block h47 v t1 (base + counts.sum) rows
      (mrun v (ofOC (gdFoldOC counts t)) base log).2
    rw [hp.1] at hok ⊢
    have hn : ¬ (prox + 1 ≥ rows ∨
        (Block.det ((fpVec v (base + counts.sum) rows).getD prox Fp2.zero)
          ((fpVec v (base + counts.sum) rows).getD (prox + 1) Fp2.zero)).v = 0) := by
      intro hb
      rw [ite_eq_left hb] at hok
      cases hok
    rw [ite_eq_right hn]
    refine ⟨?_, ?_⟩
    · simp only [openingAuditOk, ha.1, Bool.not_false, Bool.true_and]
      simp only [hn, decide_false, Bool.not_false]
    · change (mrun v (ofOC (jcChVecOC t1 rows)) (base + counts.sum)
        (mrun v (ofOC (gdFoldOC counts t)) base log).2).2.length = log.length + (counts.sum + rows)
      rw [hp.2, ha.2.2, Nat.add_assoc]

/-- Pure schedule checks made before the opening draws. -/
def openingPrecheck (g : OpenGeom) (logN : ℕ) (claims : List Block.ZClaim) :
    Except String (List ((List Fp2 × ℕ × ℕ) × ℕ)) :=
  match auditClaims claims (2 ^ logN) g.rows g.siteRows g.sumRows g.prox with
  | .error e => .error e
  | .ok _ =>
    match openingGroupsAt claims logN with
    | .error e => .error e
    | .ok groups =>
      if groups.length ≠ g.groups then
        .error s!"private block: {groups.length} opening groups, the schedule declares {g.groups}"
      else .ok groups

/-- One-sided normalization of the actual schedule check, including refusals. -/
theorem checkOpeningOC_precheck {L : ℕ} (g : OpenGeom) (logN : ℕ)
    (claims : List Block.ZClaim) (t : Tr) :
    checkOpeningOC (L := L) g logN claims t =
      match openingPrecheck g logN claims with
      | .error e => .ret (.error e)
      | .ok groups => openingChallengesOC (groups.map Prod.snd) g.rows g.prox t := by
  unfold checkOpeningOC openingPrecheck ebind
  rw [OC.bind]
  cases auditClaims claims (2 ^ logN) g.rows g.siteRows g.sumRows g.prox with
  | error e => rfl
  | ok u =>
    rw [OC.bind]
    cases openingGroupsAt claims logN with
    | error e => rfl
    | ok groups => dsimp only; split_ifs <;> rfl

/-- The pure precheck's successful return proves its own metadata. -/
theorem openingPrecheck_ok (g : OpenGeom) (logN : ℕ) (claims : List Block.ZClaim)
    (groups : List ((List Fp2 × ℕ × ℕ) × ℕ)) (hok : openingPrecheck g logN claims = .ok groups) :
    auditClaims claims (2 ^ logN) g.rows g.siteRows g.sumRows g.prox = .ok () ∧
    openingGroupsAt claims logN = .ok groups ∧ groups.length = g.groups := by
  unfold openingPrecheck at hok
  cases ha : auditClaims claims (2 ^ logN) g.rows g.siteRows g.sumRows g.prox with
  | error e => rw [ha] at hok; cases hok
  | ok u =>
    cases u
    rw [ha] at hok
    cases hg : openingGroupsAt claims logN with
    | error e => rw [hg] at hok; cases hok
    | ok gs =>
      rw [hg] at hok
      dsimp only at hok
      by_cases hb : gs.length ≠ g.groups
      · rw [ite_eq_left hb] at hok
        cases hok
      · rw [ite_eq_right hb] at hok
        have he := Except.ok.inj hok
        cases he
        exact ⟨rfl, rfl, by omega⟩

/-- The actual accepted model check discharges the native audit hypotheses
and fixes the following cursor to claim count plus physical row count. -/
theorem checkOpening_mrun_ok {L : ℕ} (h47 : 47 ≤ L) (v : ℕ → Dig)
    (g : OpenGeom) (logN : ℕ) (claims : List Block.ZClaim) (t : Tr)
    (base : ℕ) (log : List (QB L))
    (hok : (mrun v (ofOC (checkOpeningOC g logN claims t)) base log).1 = .ok ()) :
    auditClaims claims (2 ^ logN) g.rows g.siteRows g.sumRows g.prox = .ok () ∧
    (∃ groups, openingGroupsAt claims logN = .ok groups ∧ groups.length = g.groups) ∧
    openingAuditOk (fpVec v base claims.length) (fpVec v (base + claims.length) g.rows) g.rows g.prox = true ∧
    (mrun v (ofOC (checkOpeningOC g logN claims t)) base log).2.length = log.length + (claims.length + g.rows) := by
  rw [checkOpeningOC_precheck] at hok ⊢
  cases hp : openingPrecheck g logN claims with
  | error e => rw [hp] at hok; cases hok
  | ok groups =>
    rw [hp] at hok
    have hm := openingPrecheck_ok g logN claims groups hp
    have hs := ZK60.Lib.SegmentRun.JPrivacy.B1EpReask.openingGroupsAt_sum_eq_length claims logN groups hm.2.1
    have hh := openingChallenges_mrun_ok h47 v (groups.map Prod.snd) g.rows g.prox t base log hok
    rw [hs] at hh
    exact ⟨hm.1, ⟨groups, hm.2.1, hm.2.2⟩, hh.1, hh.2⟩

/-- One-sided normalization of the actual token schedule check. -/
theorem checkTokenEpOC_header {L : ℕ} (cl : List Block.ZClaim) (data n : ℕ) (t : Tr) :
    checkTokenEpOC (L := L) cl data n t =
      if tokenEpHdrOk cl data n then openingChallengesOC [1] (data + epMaskRows) (data + 2) t
      else .ret (.error "token I/O: a token endpoint claim differs from the declared schedule (one claim, its own terminal pair)") := by
  unfold checkTokenEpOC tokenEpHdrOk
  match cl with
  | [] => rfl
  | _ :: _ :: _ => rfl
  | [c] =>
    cases c with
    | mk ps value =>
      dsimp only
      cases ps with
      | nil => rfl
      | cons p0 ps =>
        cases ps with
        | nil => rfl
        | cons p1 ps =>
          cases ps with
          | nil => rfl
          | cons p2 ps =>
            cases ps with
            | nil => simp only [decide_eq_true_eq]
            | cons p3 ps => rfl


/-- An accepted token model check supplies both native token guards and its
exact scalar-plus-proximity cursor increment. -/
theorem checkToken_mrun_ok {L : ℕ} (h47 : 47 ≤ L) (v : ℕ → Dig)
    (cl : List Block.ZClaim) (data n : ℕ) (t : Tr) (base : ℕ) (log : List (QB L))
    (hok : (mrun v (ofOC (checkTokenEpOC cl data n t)) base log).1 = .ok ()) :
    tokenEpHdrOk cl data n = true ∧
    openingAuditOk (fpVec v base 1) (fpVec v (base + 1) (data + epMaskRows)) (data + epMaskRows) (data + 2) = true ∧
    (mrun v (ofOC (checkTokenEpOC cl data n t)) base log).2.length = log.length + (1 + (data + epMaskRows)) := by
  rw [checkTokenEpOC_header] at hok ⊢
  cases hh : tokenEpHdrOk cl data n with
  | false => rw [hh] at hok; cases hok
  | true =>
    rw [hh] at hok
    have h := openingChallenges_mrun_ok h47 v [1] (data + epMaskRows) (data + 2) t base log hok
    simp only [List.sum_cons, List.sum_nil, Nat.add_zero] at h
    exact ⟨rfl, h.1, h.2⟩

/-- A failed pure opening precheck refuses before making any query. -/
theorem checkOpening_precheck_refuses {L : ℕ} (v : ℕ → Dig) (g : OpenGeom) (logN : ℕ)
    (cl : List Block.ZClaim) (t : Tr) (base : ℕ) (log : List (QB L)) (e : String)
    (he : openingPrecheck g logN cl = .error e) :
    mrun v (ofOC (checkOpeningOC g logN cl t)) base log = (.error e, log) := by
  rw [checkOpeningOC_precheck, he]
  rfl

def inputAGeom (groups : ℕ) : OpenGeom := ⟨41, List.range' 33 6, none, 39, groups⟩
def inputHGeom (groups : ℕ) : OpenGeom := ⟨76, List.range' 68 6, some (66, 67), 74, groups⟩
def outputAGeom (groups : ℕ) : OpenGeom := ⟨76, List.range' 16 58, none, 74, groups⟩
def outputHGeom (groups : ℕ) : OpenGeom := ⟨38, List.range' 18 18, some (16, 17), 36, groups⟩

/-- Native input data from the actual accepted model checks. All audit and
opening-guard proof inputs are derived, rather than separately requested. -/
noncomputable def inputDataChecked {L : ℕ} (h47 : 47 ≤ L) (tag : MTag)
    (R : ClassifyRunPublicP shieldS0) (wd : Dig) (row : ℕ) (ch : List Fp2)
    (hV : R.inp.V = 131072) (verdict : ℕ) (v : ℕ → Dig)
    (aBase hBase aFresh hFresh : ℕ) (clA accH : List Block.ZClaim)
    (hlen : (accH ++ [inputSum]).length = 4) (gA gH : ℕ) (tA tH : Tr)
    (logA logH : List (QB L))
    (hA : (mrun v (ofOC (checkOpeningOC (inputAGeom gA) 12 clA tA)) aBase logA).1 = .ok ())
    (hH : (mrun v (ofOC (checkOpeningOC (inputHGeom gH) 12 (accH ++ [inputSum]) tH)) hBase logH).1 = .ok ()) :
    PcsAHData GF shdP_K (AdmissibleFor R verdict) ⟨shdP_incASpec, shdP_incHSpec⟩ 256 256 := by
  have ha := checkOpening_mrun_ok h47 v (inputAGeom gA) 12 clA tA aBase logA hA
  have hh := checkOpening_mrun_ok h47 v (inputHGeom gH) 12 (accH ++ [inputSum]) tH hBase logH hH
  exact inputData tag R wd row ch hV verdict (inputDraws v clA accH aBase hBase aFresh hFresh)
    clA accH hlen ha.1 hh.1 ha.2.2.1 hh.2.2.1

/-- Native output data from the actual accepted model checks. -/
noncomputable def outputDataChecked {L : ℕ} (h47 : 47 ≤ L) (tag : MTag)
    (R : ClassifyRunPublicP shieldS0) (hout : R.out.Valid) (wd : Dig) (row verdict : ℕ)
    (gamma alpha : Fp2) (v : ℕ → Dig) (aBase hBase aFresh hFresh : ℕ) (clA accH : List Block.ZClaim)
    (hlen : (accH ++ [outputSum]).length = 10) (gA gH : ℕ) (tA tH : Tr) (logA logH : List (QB L))
    (hA : (mrun v (ofOC (checkOpeningOC (outputAGeom gA) 12 clA tA)) aBase logA).1 = .ok ())
    (hH : (mrun v (ofOC (checkOpeningOC (outputHGeom gH) 12 (accH ++ [outputSum]) tH)) hBase logH).1 = .ok ()) :
    PcsAHData GF shdP_K (AdmissibleFor R verdict) ⟨shdP_outcASpec, shdP_outcHSpec⟩ 256 256 := by
  have ha := checkOpening_mrun_ok h47 v (outputAGeom gA) 12 clA tA aBase logA hA
  have hh := checkOpening_mrun_ok h47 v (outputHGeom gH) 12 (accH ++ [outputSum]) tH hBase logH hH
  exact outputData tag R hout wd row verdict gamma alpha (outputDraws v clA accH aBase hBase aFresh hFresh)
    clA accH hlen ha.1 hh.1 ha.2.2.1 hh.2.2.1

/-- Native token data from its accepted fixed-answer schedule check. -/
noncomputable def tokenDataChecked {Dt : Type} {L : ℕ} (h47 : 47 ≤ L)
    (tokOf : Dt → (shieldS0.Tok → ℕ)) (idx : Fin 256 → Fin (2 ^ 11))
    (cd cm : Fp2) (pt : List Fp2) (v : ℕ → Dig) (t : Tr) (base : ℕ) (log : List (QB L))
    (hok : (mrun v (ofOC (checkTokenEpOC [tokenClaim cd cm pt Fp2.zero] 1 256 t)) base log).1 = .ok ()) :
    PcsStdData GF shdP_K Dt shdP_teSpec 256 := by
  have h := checkToken_mrun_ok h47 v [tokenClaim cd cm pt Fp2.zero] 1 256 t base log hok
  exact auditedTokenData tokOf idx cd cm pt (fpVec v base 1) (fpVec v (base + 1) 6) h.1 h.2.1

open ZK60.Lib.SegmentRun.JHonest.AdmTokSJ

def fixtureGroupCount (cl : List Block.ZClaim) : ℕ := ((openingGroupsAt cl 12).toOption.getD []).length

theorem fixture_input_a_accept :
    (mrun fixtureAnswers (ofOC (checkOpeningOC (L := 64) (inputAGeom (fixtureGroupCount (fixtureClaims 33 3))) 12
      (fixtureClaims 33 3) fixtureTr)) 0 []).1 = .ok () := by decide +kernel

theorem fixture_input_h_accept :
    (mrun fixtureAnswers (ofOC (checkOpeningOC (L := 64) (inputHGeom (fixtureGroupCount (fixtureClaims 68 3 ++ [inputSum]))) 12
      (fixtureClaims 68 3 ++ [inputSum]) fixtureTr)) 100 []).1 = .ok () := by decide +kernel

theorem fixture_output_a_accept :
    (mrun fixtureAnswers (ofOC (checkOpeningOC (L := 64) (outputAGeom (fixtureGroupCount (fixtureClaims 16 29))) 12
      (fixtureClaims 16 29) fixtureTr)) 300 []).1 = .ok () := by decide +kernel

theorem fixture_output_h_accept :
    (mrun fixtureAnswers (ofOC (checkOpeningOC (L := 64) (outputHGeom (fixtureGroupCount (fixtureClaims 18 9 ++ [outputSum]))) 12
      (fixtureClaims 18 9 ++ [outputSum]) fixtureTr)) 500 []).1 = .ok () := by decide +kernel

theorem fixture_token_accept :
    (mrun fixtureAnswers (ofOC (checkTokenEpOC (L := 64)
      [tokenClaim SolB1DTokenWeights.fixtureCd SolB1DTokenWeights.fixtureCm SolB1DTokenWeights.fixturePoint Fp2.zero]
      1 256 fixtureTr)) 38 []).1 = .ok () := by decide +kernel

theorem fixture_one_group : fixtureGroupCount (fixtureClaims 33 3) = 1 := by decide +kernel

theorem fixture_input_a_count :
    (mrun fixtureAnswers (ofOC (checkOpeningOC (L := 64) (inputAGeom (fixtureGroupCount (fixtureClaims 33 3))) 12
      (fixtureClaims 33 3) fixtureTr)) 0 []).2.length = 44 :=
  (checkOpening_mrun_ok (by decide) fixtureAnswers _ 12 _ fixtureTr 0 [] fixture_input_a_accept).2.2.2

theorem fixture_token_count :
    (mrun fixtureAnswers (ofOC (checkTokenEpOC (L := 64)
      [tokenClaim SolB1DTokenWeights.fixtureCd SolB1DTokenWeights.fixtureCm SolB1DTokenWeights.fixturePoint Fp2.zero]
      1 256 fixtureTr)) 38 []).2.length = 7 :=
  (checkToken_mrun_ok (by decide) fixtureAnswers _ 1 256 fixtureTr 38 [] fixture_token_accept).2.2

/-- Wrong declared grouping is rejected before any scalar is drawn. -/
theorem fixture_bad_group_count :
    (mrun fixtureAnswers (ofOC (checkOpeningOC (L := 64) (inputAGeom 2) 12 (fixtureClaims 33 3) fixtureTr)) 0 []).2.length = 0 ∧
    (mrun fixtureAnswers (ofOC (checkOpeningOC (L := 64) (inputAGeom 2) 12 (fixtureClaims 33 3) fixtureTr)) 0 []).1 ≠ .ok () := by
  decide +kernel

/-- A zero first lambda stops the real check after one query. -/
theorem fixture_zero_lambda :
    (mrun (fun _ => zeroDig) (ofOC (checkOpeningOC (L := 64) (inputAGeom 1) 12 (fixtureClaims 33 3) fixtureTr)) 0 []).2.length = 1 ∧
    (mrun (fun _ => zeroDig) (ofOC (checkOpeningOC (L := 64) (inputAGeom 1) 12 (fixtureClaims 33 3) fixtureTr)) 0 []).1 ≠ .ok () := by
  decide +kernel

/-- Dependent proximity answers reject after the full scalar block. -/
theorem fixture_dependent_proximity :
    (mrun (fun _ => fixtureOne) (ofOC (checkOpeningOC (L := 64) (inputAGeom 1) 12 (fixtureClaims 33 3) fixtureTr)) 0 []).2.length = 44 ∧
    (mrun (fun _ => fixtureOne) (ofOC (checkOpeningOC (L := 64) (inputAGeom 1) 12 (fixtureClaims 33 3) fixtureTr)) 0 []).1 ≠ .ok () := by
  decide +kernel

/- Avoid expanding installed computations while combining the typed fixtures. -/
attribute [local irreducible] mrun

/-- All three native checked-data constructors have concrete instances. -/
theorem fixture_native_data :
    Nonempty (PcsStdData GF shdP_K Unit shdP_teSpec 256) ∧
    Nonempty (PcsAHData GF shdP_K (AdmissibleFor admRunS 0) ⟨shdP_incASpec, shdP_incHSpec⟩ 256 256) ∧
    Nonempty (PcsAHData GF shdP_K (AdmissibleFor admRunS 0) ⟨shdP_outcASpec, shdP_outcHSpec⟩ 256 256) := by
  refine ⟨⟨?_⟩, ⟨?_⟩, ⟨?_⟩⟩
  · exact tokenDataChecked (L := 64) (by decide) (fun _ : Unit => admTokS) (fun _ => 0)
      SolB1DTokenWeights.fixtureCd SolB1DTokenWeights.fixtureCm SolB1DTokenWeights.fixturePoint
      fixtureAnswers fixtureTr 38 [] fixture_token_accept
  · exact inputDataChecked (L := 64) (by decide) SolB1DEncoder.fixtureTag admRunS zeroDig 128
      ([Block.fp2U, Fp2.one, Fp2.one] ++ List.replicate 12 Fp2.zero) admRunS_V 0 fixtureAnswers
      0 100 1000 2000 (fixtureClaims 33 3) (fixtureClaims 68 3) fixture_input_len
      (fixtureGroupCount (fixtureClaims 33 3)) (fixtureGroupCount (fixtureClaims 68 3 ++ [inputSum]))
      fixtureTr fixtureTr [] [] fixture_input_a_accept fixture_input_h_accept
  · exact outputDataChecked (L := 64) (by decide) SolB1DEncoder.fixtureTag admRunS admRunS_outValid zeroDig 128 0
      Fp2.one Block.fp2U fixtureAnswers 300 500 1000 2000 (fixtureClaims 16 29) (fixtureClaims 18 9) fixture_output_len
      (fixtureGroupCount (fixtureClaims 16 29)) (fixtureGroupCount (fixtureClaims 18 9 ++ [outputSum]))
      fixtureTr fixtureTr [] [] fixture_output_a_accept fixture_output_h_accept

noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := classifySpecP admRunS admTokS = some 0 ∧ 47 ≤ (64 : ℕ) ∧ fixtureGroupCount (fixtureClaims 33 3) = 1
  honestAccepts _ :=
    (Nonempty (PcsStdData GF shdP_K Unit shdP_teSpec 256) ∧
      Nonempty (PcsAHData GF shdP_K (AdmissibleFor admRunS 0) ⟨shdP_incASpec, shdP_incHSpec⟩ 256 256) ∧
      Nonempty (PcsAHData GF shdP_K (AdmissibleFor admRunS 0) ⟨shdP_outcASpec, shdP_outcHSpec⟩ 256 256)) ∧
    (mrun fixtureAnswers (ofOC (checkOpeningOC (L := 64) (inputAGeom (fixtureGroupCount (fixtureClaims 33 3))) 12
      (fixtureClaims 33 3) fixtureTr)) 0 []).2.length = 44 ∧
    (mrun fixtureAnswers (ofOC (checkTokenEpOC (L := 64)
      [tokenClaim SolB1DTokenWeights.fixtureCd SolB1DTokenWeights.fixtureCm SolB1DTokenWeights.fixturePoint Fp2.zero]
      1 256 fixtureTr)) 38 []).2.length = 7 ∧
    ((mrun fixtureAnswers (ofOC (checkOpeningOC (L := 64) (inputAGeom 2) 12 (fixtureClaims 33 3) fixtureTr)) 0 []).2.length = 0 ∧
      (mrun fixtureAnswers (ofOC (checkOpeningOC (L := 64) (inputAGeom 2) 12 (fixtureClaims 33 3) fixtureTr)) 0 []).1 ≠ .ok ()) ∧
    ((mrun (fun _ => zeroDig) (ofOC (checkOpeningOC (L := 64) (inputAGeom 1) 12 (fixtureClaims 33 3) fixtureTr)) 0 []).2.length = 1 ∧
      (mrun (fun _ => zeroDig) (ofOC (checkOpeningOC (L := 64) (inputAGeom 1) 12 (fixtureClaims 33 3) fixtureTr)) 0 []).1 ≠ .ok ()) ∧
    ((mrun (fun _ => fixtureOne) (ofOC (checkOpeningOC (L := 64) (inputAGeom 1) 12 (fixtureClaims 33 3) fixtureTr)) 0 []).2.length = 44 ∧
      (mrun (fun _ => fixtureOne) (ofOC (checkOpeningOC (L := 64) (inputAGeom 1) 12 (fixtureClaims 33 3) fixtureTr)) 0 []).1 ≠ .ok ())

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), ⟨admTokS_admissible, by decide, fixture_one_group⟩, fixture_native_data,
    fixture_input_a_count, fixture_token_count, fixture_bad_group_count,
    fixture_zero_lambda, fixture_dependent_proximity⟩

end ZK60.Lib.SegmentRun.JPrivacy.SolB1DCheckDraws
