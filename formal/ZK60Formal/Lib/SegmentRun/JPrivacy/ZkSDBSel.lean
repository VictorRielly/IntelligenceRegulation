/-
Route (b1), piece [D], the block selection reader: each block's census selection (`ZkSDBCen.BlkSel`) read from the
answers alone, its code check `BlkSelOk` from `jAccepts` at every admissible input, and an accepted block's claims equal to
it up to values.

* `PartsZ`, `ClRel`: two claim bundles with equal parts claim by claim on the `A` and `H` lists, the second valued `0`;
* **`jSlotClaims_rel`**: the code's per-slot claims loop (`ZK60.J.Blk.jSlotClaims`) with the prover's terms and with
  NO terms (every value `0`) gives `ClRel` bundles; success transfers (a terminal record's success reads no value);
* `post_claims`, **`step_claims`**: an accepted owned slot step replaced the cursor's claims by `jSlotClaims` at the
  slot's definition, point and extension challenges (fixed answer positions);
* `stepCl` / **`loopCl`**: the claims of a slot loop read from the answers (`define` on the answer history, the
  slot's point and extension challenges, no terms); **`loop_cl`**: an accepted owned slot loop's final claims are
  `ClRel` to `loopCl`;
* `assemble_srcOk` (the block's `srcOk`), `opIn_some`, `oneSite_canon`, `siteClaims_canon`, **`blkOk_of_rel`**: the
  source map accepts the answer-read claims whenever it accepted the run's;
* **`jBlkGen_cl`**: an accepted block passes `BlkSelOk` at its answer-read selection `blkSelAt`, and its slot loop's
  claims are `ClRel` to it;
* **`blkSelC C u k`**, **`blkSelOf cfg hx0 v k`** (the reader at the reference input's configuration, as `jAccepts`),
  `blkSelC_congr`, **`blkSelOf_verdict`** (every verdict's configuration reads the same selection), **`jAccepts_blk`**
  (on `jAccepts`, at every admissible input and coins: `BlkSelOk` of the reader's selection, and only that; the run's
  claims being `ClRel` to the reader is the second half of `jBlkGen_cl`, not restated there) and **`blkSelOf_ok`**.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): one pushed claim with equal parts and a zero reader value is `ClRel`;
failure control: the same pair in the other order fails `PartsZ` (the reader's value is not `0`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.ZkSDSelAt
import ZK60Formal.Lib.SegmentRun.JPrivacy.ZkSDBCen

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 1024

namespace ZK60.Lib.SegmentRun.JPrivacy.ZkSDBSel

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.ZKHonest ZK60.ZKW16 ZK60.HonestShield
open ZK60.HonestClassify (SlotData slotN)
open ZK60.J
open ZK60.J.Blk (jSlotClaims recordOf ioLane)
open ZK60.B6b.TowerExec (canon guard_some_iff)
open ZK60.ProtocolClassify (StgSame shdP_U shdP_hbij abLabShape)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.RunShape.ShieldU1 (ShieldU1Run)
open JRunInterface (Frame)
open ZK60.Lib.SegmentRun.JHonest.ProverTower (Committed)
open ZK60.Lib.SegmentRun.JHonest.NativeWiring (NativeConfig NativeSample)
open ZK60.Lib.SegmentRun.JPrivacy.Level1View (JJointFirstRung JJointTailChain JBlkFirstRung JBlkTailChain)
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge (JFullSaltedCoins JTreeId jTreeDepth)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRun (shieldConfigR algorithmsR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRunC (shieldBad)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.QLTopB (cCfg cBlkP)
open ZK60.Lib.SegmentRun.JPrivacy.B1SliceCore hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1TowerSuffix (treePtLen)
open ZK60.Lib.SegmentRun.JPrivacy.B1StageProg hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1StageRunIn (jBlkAssemble_none jHdrFixedProg_ptLen shieldConfigR_inc_stgSame
  shieldConfigR_blk_stgSame shieldConfigR_outc_stgSame)
open ZK60.Lib.SegmentRun.JPrivacy.B1RunProg hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1ShapeIndep (jAccepts)
open ZK60.Lib.SegmentRun.JPrivacy.B1RunProg (JAdmInput)
open ZK60.Lib.SegmentRun.JPrivacy.Schedule (jZKShape)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2Stg hiding nonVacuitySpec nonVacuity nonVacuity_discriminates
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2Run (tail_some)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2Def (slotDr ownedSlotStep_def)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDSelAcc (selRhoAt selEsAt)
open ZK60.Lib.SegmentRun.JPrivacy.B1StageShape (ZClaimShapeEq openingInput_mapShieldClaims_of_shapeEq
  canon_iff_fp2Canon)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDBCen (BlkSel BlkSelOk)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDBSite (mapM_isSome)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.BlockSources (mapShieldClaims siteClaims shieldA shieldH)
open ZK60.Lib.SegmentRun.JHonest.BlkTowerTrueJ (mapShield_facts)
open ZK60.Lib.SegmentRun.JHonest.BlkBalJ (splitLast_snoc)
open ZK60.Lib.SegmentRun.JHonest.OwnedBlock (openingInput)
open ZK60.Lib.SegmentRun.JHonest.OwnedSchedule (SlotCursor)
open ZK60.Lib.SegmentRun.JPrivacy.QLSlot (jStTail jStRouteX)
open ZK60.Lib.SegmentRun.JPrivacy.B1StageOps (ownedSlotStepProg ownedSlotsFixedProg)
open private ownedSlotPost from ZK60Formal.Lib.SegmentRun.JPrivacy.B1StageOps
open private appendSlot from ZK60Formal.Lib.SegmentRun.JHonest.OwnedSchedule
open private oneSite from ZK60Formal.Lib.SegmentRun.JHonest.BlockSources
open private jBlkFixedProgGen_res_eq jBlkEndProg_res_eq jBlkBodyProg_res_eq commitTableFixedProg_ptLen
  from ZK60Formal.Lib.SegmentRun.JPrivacy.B1ShapeIndep
open private shieldConfigR_verdict_eq from ZK60Formal.Lib.SegmentRun.JPrivacy.B1ShapeIndep

/-! ## 1. Claims equal up to values -/

/-- Equal parts, the second claim valued `0`. -/
def PartsZ (c₁ c₂ : Block.ZClaim) : Prop := c₁.parts = c₂.parts ∧ c₂.value = Fp2.zero

/-- **Two claim bundles equal up to values** on the `A` and `H` lists (the second valued `0`). -/
structure ClRel (cl₁ cl₂ : Claims4) : Prop where
  a : List.Forall₂ PartsZ cl₁.a cl₂.a
  h : List.Forall₂ PartsZ cl₁.h cl₂.h

theorem clRel_empty : ClRel {} {} := ⟨List.Forall₂.nil, List.Forall₂.nil⟩

theorem forall₂_snoc {α β : Type} {R : α → β → Prop} {x : α} {y : β} (hxy : R x y) :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → List.Forall₂ R (l₁ ++ [x]) (l₂ ++ [y])
  | _, _, .nil => .cons hxy .nil
  | _, _, .cons h t => .cons h (forall₂_snoc hxy t)

theorem clRel_push {cl₁ cl₂ : Claims4} (h : ClRel cl₁ cl₂) (cm : Cm) {z₁ z₂ : Block.ZClaim} (hz : PartsZ z₁ z₂) :
    ClRel (cl₁.push cm z₁) (cl₂.push cm z₂) := by
  cases cm
  · exact ⟨forall₂_snoc hz h.a, h.h⟩
  · exact ⟨h.a, forall₂_snoc hz h.h⟩
  · exact ⟨h.a, h.h⟩
  · exact ⟨h.a, h.h⟩

/-- A terminal record's success reads no value. -/
theorem recordOf_isSome (p : Priv) (pt : List Fp2) (cd cm v w : Fp2) :
    (recordOf p pt cd cm v).isSome = (recordOf p pt cd cm w).isSome := by
  unfold recordOf record
  split
  · split <;> rfl
  · rfl

theorem buildClaim_partsZ (P : BlockParams) (p : Priv) (pt : List Fp2) (cd cm v : Fp2) (k : ℕ) :
    PartsZ (buildClaim P p pt cd cm v) (buildClaim P p pt cd cm (([] : List Fp2).getD k Fp2.zero)) :=
  ⟨rfl, rfl⟩

/-- **The slot claims loop with and without the prover's terms**: success transfers, and the bundles are `ClRel`. -/
theorem jSlotClaims_rel (P : BlockParams) (sel : Option Lane) (rho es terms : List Fp2) :
    ∀ (ts : List Tab) (k : ℕ) (cl₁ cl₂ : Claims4) (rs₁ rs₂ : List (Lane × TermClaim))
      (r : Claims4 × List (Lane × TermClaim)), ClRel cl₁ cl₂ →
      jSlotClaims P sel rho es terms ts k cl₁ rs₁ = .ok r →
      ∃ r', jSlotClaims P sel rho es [] ts k cl₂ rs₂ = .ok r' ∧ ClRel r.1 r'.1
  | [], k, cl₁, cl₂, rs₁, rs₂, r, hc, h => by
    unfold jSlotClaims at h
    cases h
    exact ⟨(cl₂, rs₂), by unfold jSlotClaims; rfl, hc⟩
  | .eq pt st :: ts, k, cl₁, cl₂, rs₁, rs₂, r, hc, h => by
    unfold jSlotClaims at h ⊢
    exact jSlotClaims_rel P sel rho es terms ts k cl₁ cl₂ rs₁ rs₂ r hc h
  | .pub v :: ts, k, cl₁, cl₂, rs₁, rs₂, r, hc, h => by
    unfold jSlotClaims at h ⊢
    exact jSlotClaims_rel P sel rho es terms ts k cl₁ cl₂ rs₁ rs₂ r hc h
  | .priv p :: ts, k, cl₁, cl₂, rs₁, rs₂, r, hc, h => by
    have hz := buildClaim_partsZ P p (claimPoint p rho) (oneMinusProd es) (maskCoef es p.extRound)
      (terms.getD k Fp2.zero) k
    cases sel with
    | none =>
      unfold jSlotClaims at h ⊢
      dsimp only at h ⊢
      exact jSlotClaims_rel P none rho es terms ts (k + 1) _ _ rs₁ rs₂ r (clRel_push hc p.cm hz) h
    | some ln =>
      unfold jSlotClaims at h ⊢
      dsimp only at h ⊢
      by_cases hl : ioLane p.cm = some ln
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hl)] at h ⊢
        cases hr : recordOf p (claimPoint p rho) (oneMinusProd es) (maskCoef es p.extRound)
            (terms.getD k Fp2.zero) with
        | none =>
          rw [hr] at h
          cases h
        | some tc =>
          rw [hr] at h
          have hs := recordOf_isSome p (claimPoint p rho) (oneMinusProd es) (maskCoef es p.extRound)
            (terms.getD k Fp2.zero) (([] : List Fp2).getD k Fp2.zero)
          rw [hr] at hs
          obtain ⟨tc', htc'⟩ := Option.isSome_iff_exists.mp hs.symm
          rw [htc']
          exact jSlotClaims_rel P (some ln) rho es terms ts (k + 1) cl₁ cl₂ _ _ r hc h
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hl)] at h ⊢
        exact jSlotClaims_rel P (some ln) rho es terms ts (k + 1) _ _ rs₁ rs₂ r (clRel_push hc p.cm hz) h

/-! ## 2. One accepted owned slot step -/

/-- An accepted post-processing replaced the cursor's claims by the slot's `jSlotClaims`. -/
theorem post_claims {P : BlockParams} {sel : Option Lane} {stage : Stage} {prepared : PreparedPairSource}
    {s : ℕ} {cur : SlotCursor} {beta gamma alpha : Fp2} {res : Option (SlotProof × SlotRec × Acc) × Tr}
    {p : SlotProof × SlotCursor}
    (h : ownedSlotPost P sel stage prepared s cur beta gamma alpha res = some p) :
    ∃ sp rec_ acc' df new, res.1 = some (sp, rec_, acc') ∧
      P.define s (histOf beta gamma alpha cur.recs) rec_.draws = .ok df ∧
      jSlotClaims P sel rec_.rho rec_.es rec_.terms df.tabs 0 cur.acc.claims [] = .ok (p.2.acc.claims, new) := by
  rcases res with ⟨_ | ⟨sp, rec_, acc'⟩, t⟩
  · unfold ownedSlotPost at h
    cases h
  unfold ownedSlotPost at h
  dsimp only at h
  rcases hR : jStRouteX P sel s (histOf beta gamma alpha cur.recs) rec_.draws with _ | _ <;> rw [hR] at h
  · cases h
  dsimp only at h
  rcases hT : jStTail P sel s (histOf beta gamma alpha cur.recs) cur.acc (.ok (sp, rec_, acc', t)) with _ | r <;>
    rw [hT] at h
  · cases h
  unfold jStTail at hT
  dsimp only at hT
  rcases hd : P.define s (histOf beta gamma alpha cur.recs) rec_.draws with _ | df <;> rw [hd] at hT
  · cases hT
  dsimp only at hT
  rcases hc : jSlotClaims P sel rec_.rho rec_.es rec_.terms df.tabs 0 cur.acc.claims [] with _ | ⟨cl, new⟩ <;>
    rw [hc] at hT
  · cases hT
  cases hT
  refine ⟨sp, rec_, acc', df, new, rfl, hd, ?_⟩
  cases sel with
  | none =>
    cases h
    exact hc
  | some lane =>
    dsimp only at h
    repeat' split at h
    all_goals first
      | (cases h; done)
      | (cases h; exact hc)

private theorem bsel_ite_some {α : Type} {c : Bool} {x : Option α} {p : α}
    (h : (if c = true then x else none) = some p) : c = true ∧ x = some p := by
  cases c
  · cases h
  · exact ⟨rfl, h⟩

/-- **An accepted owned slot step** defined its slot on the cursor's history and the step's draws, and its claims
are `jSlotClaims` at that definition, the slot's point and extension challenges, and some terms. -/
theorem step_claims {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) (P : BlockParams) (elog : ℕ → ℕ)
    (sel : ℕ → Option Lane) (D : (s : ℕ) → Fp2 → SlotData (atLog P (elog s))) (prepared : PreparedPairSource)
    (stage : Stage) (beta gamma alpha : Fp2) (s : ℕ) (active : Bool) (cur : SlotCursor)
    (H : QB Lq → Dig) (u : ℕ → Dig) (b : ℕ) {p : SlotProof × SlotCursor}
    (h : ((ownedSlotStepProg Lq hL20 P elog sel D prepared stage beta gamma alpha s active cur).res H u b).1 =
      some p) :
    ∃ df terms new, (atLog P (elog s)).define s ⟨beta, gamma, alpha, cur.recs.map SlotRec.draws⟩
        (slotDr P u b s) = .ok df ∧
      jSlotClaims (atLog P (elog s)) (sel s) (selRhoAt (atLog P (elog s)) u b s) (selEsAt (atLog P (elog s)) u b s)
        terms df.tabs 0 cur.acc.claims [] = .ok (p.2.acc.claims, new) := by
  unfold ownedSlotStepProg at h
  rw [PProg.res_andThen H u _ _ (slotFixedLen (atLog P (elog s)) s) b
    (B1StageShape.slotProveFixedProg_ptLen Lq hL20 _ _ _ _ _ _ _ _)] at h
  dsimp only [PProg.res] at h
  obtain ⟨_, h⟩ := bsel_ite_some h
  obtain ⟨sp, rec_, acc', df, new, hx, hdf, hcl⟩ := post_claims h
  obtain ⟨_, _, _, _, _, _, _, _, hdr, _, _, hrho, hes, _⟩ :=
    slotProveFixedProg_res_some Lq hL20 _ _ _ _ _ _ _ _ H u b sp rec_ acc' hx
  rw [hdr] at hdf
  rw [hrho, hes] at hcl
  exact ⟨df, rec_.terms, new, hdf, hcl⟩

/-! ## 3. The claims of a slot loop, read from the answers -/

/-- Slot `s`'s claims read from the answers on top of `cl` (no terms: every value `0`). -/
def stepCl (P : BlockParams) (elog : ℕ → ℕ) (sel : ℕ → Option Lane) (u : ℕ → Dig) (beta gamma alpha : Fp2)
    (pre : List (List Fp2)) (b s : ℕ) (cl : Claims4) : Claims4 :=
  match (atLog P (elog s)).define s ⟨beta, gamma, alpha, pre⟩ (slotDr P u b s) with
  | .error _ => cl
  | .ok df =>
    match jSlotClaims (atLog P (elog s)) (sel s) (selRhoAt (atLog P (elog s)) u b s)
        (selEsAt (atLog P (elog s)) u b s) [] df.tabs 0 cl [] with
    | .ok r => r.1
    | .error _ => cl

/-- **The claims of `m` slots of a loop starting at `b`**, read from the answers. -/
def loopCl (P : BlockParams) (elog : ℕ → ℕ) (sel : ℕ → Option Lane) (u : ℕ → Dig) (beta gamma alpha : Fp2) :
    List (List Fp2) → ℕ → ℕ → ℕ → Claims4 → Claims4
  | _, _, _, 0, cl => cl
  | pre, b, s, m + 1, cl =>
    loopCl P elog sel u beta gamma alpha (pre ++ [slotDr P u b s]) (b + slotFixedLen P s) (s + 1) m
      (stepCl P elog sel u beta gamma alpha pre b s cl)

theorem stepCl_rel {P : BlockParams} {elog : ℕ → ℕ} {sel : ℕ → Option Lane} {u : ℕ → Dig}
    {beta gamma alpha : Fp2} {pre : List (List Fp2)} {b s : ℕ} {cl₁ cl : Claims4} {df : SlotDef}
    {terms : List Fp2} {r : Claims4 × List (Lane × TermClaim)}
    (hdf : (atLog P (elog s)).define s ⟨beta, gamma, alpha, pre⟩ (slotDr P u b s) = .ok df)
    (hcl : jSlotClaims (atLog P (elog s)) (sel s) (selRhoAt (atLog P (elog s)) u b s)
      (selEsAt (atLog P (elog s)) u b s) terms df.tabs 0 cl₁ [] = .ok r) (hc : ClRel cl₁ cl) :
    ClRel r.1 (stepCl P elog sel u beta gamma alpha pre b s cl) := by
  obtain ⟨r', hr', hrel⟩ := jSlotClaims_rel _ _ _ _ terms df.tabs 0 cl₁ cl [] [] r hc hcl
  unfold stepCl
  rw [hdf]
  dsimp only
  rw [hr']
  exact hrel

/-- **An accepted owned slot loop's final claims are `ClRel` to `loopCl`.** -/
theorem loop_cl {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) (P : BlockParams) (elog : ℕ → ℕ)
    (sel : ℕ → Option Lane) (D : (s : ℕ) → Fp2 → SlotData (atLog P (elog s))) (prepared : PreparedPairSource)
    (stage : Stage) (beta gamma alpha : Fp2) (H : QB Lq → Dig) (u : ℕ → Dig) :
    ∀ (m : ℕ) (active : Bool) (s : ℕ) (cur : SlotCursor) (b : ℕ) (cl : Claims4) {p : List SlotProof × SlotCursor},
      ((ownedSlotsFixedProg Lq hL20 P elog sel D prepared stage beta gamma alpha m active s cur).res H u b).1 =
        some p → ClRel cur.acc.claims cl →
      ClRel p.2.acc.claims (loopCl P elog sel u beta gamma alpha (cur.recs.map SlotRec.draws) b s m cl)
  | 0, active, _, cur, _, cl, p, h, hc => by
    unfold ownedSlotsFixedProg at h
    dsimp only [PProg.res] at h
    cases active
    · cases h
    · cases h
      exact hc
  | m + 1, active, s, cur, b, cl, p, h, hc => by
    unfold ownedSlotsFixedProg at h
    rw [PProg.res_andThen H u _ _ (slotFixedLen P s) b
      (B1StageShape.ownedSlotStepProg_ptLen Lq hL20 P elog sel D prepared stage beta gamma alpha s active cur)] at h
    generalize hr : (ownedSlotStepProg Lq hL20 P elog sel D prepared stage beta gamma alpha s active cur).res H u b
      = r at h
    rcases r with ⟨_ | ⟨sp, cur'⟩, t⟩
    · dsimp only at h
      rw [PProg.res_andThen H u _ _ (slotsFixedLen P (s + 1) m) (b + slotFixedLen P s)
        (B1StageShape.ownedSlotsFixedProg_ptLen Lq hL20 P elog sel D prepared stage beta gamma alpha m false
          (s + 1) _)] at h
      cases h
    · dsimp only at h
      have hstep : ((ownedSlotStepProg Lq hL20 P elog sel D prepared stage beta gamma alpha s active cur).res H u
          b).1 = some (sp, cur') := by rw [hr]
      rw [PProg.res_andThen H u _ _ (slotsFixedLen P (s + 1) m) (b + slotFixedLen P s)
        (B1StageShape.ownedSlotsFixedProg_ptLen Lq hL20 P elog sel D prepared stage beta gamma alpha m true
          (s + 1) cur')] at h
      generalize hrest : (ownedSlotsFixedProg Lq hL20 P elog sel D prepared stage beta gamma alpha m true (s + 1)
        cur').res H u (b + slotFixedLen P s) = rest at h
      rcases rest with ⟨_ | ⟨sps, cur''⟩, t'⟩
      · cases h
      · dsimp only at h
        cases h
        obtain ⟨df, terms, new, hdf, hcl⟩ := step_claims hL20 P elog sel D prepared stage beta gamma alpha s active
          cur H u b hstep
        have hst := stepCl_rel (cl := cl) hdf hcl hc
        have hdr := (ownedSlotStep_def hL20 P elog sel D prepared stage beta gamma alpha s active cur H u b
          hstep).2
        have ih := loop_cl hL20 P elog sel D prepared stage beta gamma alpha H u m true (s + 1) cur'
          (b + slotFixedLen P s) _ (p := (sps, cur'')) (by rw [hrest]) hst
        rw [hdr] at ih
        exact ih

/-! ## 4. The block's source map -/

/-- An accepted block assembly passed its `srcOk` check on the loop's final claims. -/
theorem assemble_srcOk {C : NativeConfig} {k : Fin blocks} {act : Bool} {before : WireRun.RunState Committed}
    {ws endTag aR hR mR : Dig} {sps : List SlotProof} {cur' : SlotCursor} {mo : Block.MaskOpening}
    {tb : List UInt8} {te : Tr} {p : WireRun.RunState Committed × Frame × Dig}
    (h : (jBlkAssemble C k act before ws endTag aR hR mR (some (sps, cur')) mo tb te).1 = some p) :
    (openingInput mapShieldClaims cur'.acc.claims.a (cur'.acc.claims.h ++ [(C.middle k).logupSumClaim])).isOk =
      true := by
  cases hop : openingInput mapShieldClaims cur'.acc.claims.a (cur'.acc.claims.h ++ [(C.middle k).logupSumClaim])
    with
  | ok _ => rfl
  | error _ =>
    exfalso
    unfold jBlkAssemble at h
    dsimp only at h
    rw [hop] at h
    simp at h

/-- The source map accepted the split claims. -/
theorem opIn_some {a h : List Block.ZClaim} {bal : Block.ZClaim}
    (hop : (openingInput mapShieldClaims a (h ++ [bal])).isOk = true) : (mapShieldClaims a h bal).isSome = true := by
  cases hm : mapShieldClaims a h bal with
  | some _ => rfl
  | none =>
    exfalso
    unfold openingInput at hop
    rw [splitLast_snoc] at hop
    cases hb : ZK60.J.Blk.balanceOk bal <;> simp only [bind, Except.bind, hb, hm] at hop <;> cases hop

theorem canonB_zero : canon Fp2.zero = true := (canon_iff_fp2Canon _).mpr Fp2.canon_zero

theorem oneSite_canon {g : BlockSources.SourceLayout} {z : Block.ZClaim} {r : ℕ × List ZK60.B6b.TowerExec.TermJ × Fp2}
    (h : oneSite g z = some r) : canon z.value = true := by
  unfold oneSite at h
  by_contra hc
  simp [hc] at h

theorem siteClaims_canon {g : BlockSources.SourceLayout} {cs : List Block.ZClaim}
    {L : List (List ZK60.B6b.TowerExec.TermJ × Fp2)} (h : siteClaims g cs = some L) :
    ∀ z ∈ cs, canon z.value = true := by
  unfold siteClaims at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, guard_some_iff, Option.some.injEq] at h
  obtain ⟨-, -, mapped, hm, -⟩ := h
  intro z hz
  obtain ⟨y, hy⟩ := mapM_isSome (oneSite g) cs mapped hm z hz
  exact oneSite_canon hy

theorem rel_shape : ∀ {l₁ l₂ : List Block.ZClaim}, List.Forall₂ PartsZ l₁ l₂ → (∀ z ∈ l₁, canon z.value = true) →
    List.Forall₂ ZClaimShapeEq l₁ l₂
  | _, _, .nil, _ => .nil
  | _, _, .cons hxy t, hc =>
    .cons ⟨hxy.1, hc _ (List.mem_cons_self ..), by rw [hxy.2]; exact canonB_zero⟩
      (rel_shape t fun z hz => hc z (List.mem_cons_of_mem _ hz))

/-- **The source map accepts the answer-read claims** whenever it accepted claims equal to them up to values. -/
theorem blkOk_of_rel {cl₁ cl₂ : Claims4} (hr : ClRel cl₁ cl₂) (bal : Block.ZClaim)
    (hop : (openingInput mapShieldClaims cl₁.a (cl₁.h ++ [bal])).isOk = true) :
    BlkSelOk ⟨cl₂.a, cl₂.h, bal⟩ := by
  obtain ⟨src, hsrc⟩ := Option.isSome_iff_exists.mp (opIn_some hop)
  obtain ⟨sa, sh, terms, ha, hh, -, -, -⟩ := mapShield_facts hsrc
  have h2 := openingInput_mapShieldClaims_of_shapeEq (rel_shape hr.a (siteClaims_canon ha))
    (rel_shape hr.h (siteClaims_canon hh)) bal
  rw [hop] at h2
  exact opIn_some h2.symm

/-! ## 5. An accepted block -/

/-- **Block `k`'s claims read from the answers** (the 23 slots of its loop, starting at `b`, on draws `bga`). -/
def blkClAt (P : BlockParams) (k : Fin blocks) (u : ℕ → Dig) (bga : Fp2 × Fp2 × Fp2) (b : ℕ) : Claims4 :=
  loopCl P (fun _ => P.endpointLogN) (ZK60.J.Blk.selected k.val) u bga.1 bga.2.1 bga.2.2 [] b 0 23 {}

/-- **Block `k`'s selection read from the answers**: the answer-read `A` / `H` claims and the block's balance. -/
def blkSelAt (P : BlockParams) (k : Fin blocks) (u : ℕ → Dig) (bga : Fp2 × Fp2 × Fp2) (b : ℕ) : BlkSel :=
  ⟨(blkClAt P k u bga b).a, (blkClAt P k u bga b).h, P.logupSumClaim⟩

variable {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}

/-- **An accepted block** passes `BlkSelOk` at its answer-read selection, and its slot loop's final claims equal the
answer-read claims up to values. -/
theorem jBlkGen_cl {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tidA tidM tidH : JTreeId) (hdM : jTreeDepth tidM = 12) (C : NativeConfig)
    (bad : Fin blocks → Fp2 × Fp2 × Fp2 → Bool) (hStg : ∀ j : Fin blocks, StgSame (C.middle j) cBlkP)
    (s : NativeSample) (k : Fin blocks) (active : Bool) (before : WireRun.RunState Committed) (ws : Dig)
    (H : QB Lq → Dig) (u : ℕ → Dig) (base : ℕ) {p : WireRun.RunState Committed × Frame × Dig}
    (h : ((jBlkFixedProgGen Lq hL20 cs tidA tidM tidH hdM C bad s k active before ws).res H u base).1 = some p) :
    BlkSelOk (blkSelAt (C.middle k) k u (blkBga tidA tidM u base) (blkSlotBase tidA tidM tidH base)) ∧
      ∃ (act : Bool) (tr : Tr) (sps : List SlotProof) (cur' : SlotCursor),
        ((ownedSlotsFixedProg Lq hL20 (C.middle k) (fun _ => (C.middle k).endpointLogN) (ZK60.J.Blk.selected k.val)
          ((algorithmsR lrV2 C shdP_U shdP_hbij).blockSlot s k) before.owner.sourceSeal.prepared (.block k.val)
          (blkBga tidA tidM u base).1 (blkBga tidA tidM u base).2.1 (blkBga tidA tidM u base).2.2 23 act 0
          ⟨[], {}, [], tr, before.owner.pairs, before.joint.census⟩).res H u (blkSlotBase tidA tidM tidH base)).1 =
            some (sps, cur') ∧
        ClRel cur'.acc.claims (blkClAt (C.middle k) k u (blkBga tidA tidM u base) (blkSlotBase tidA tidM tidH base)) := by
  rw [jBlkFixedProgGen_res_eq hL20 cs tidA tidM tidH hdM C bad hStg s k active before ws H u base
    _ rfl _ rfl _ rfl _ rfl] at h
  rw [jBlkEndProg_res_eq hL20 cs C s k _ before ws _ _ _ _ _ _ H u _ _ rfl _ rfl _ rfl] at h
  generalize hrAM : (jBlkCommitAMProg Lq hL20 cs tidA tidM C s k before).res H u base = rAM at h
  generalize hrH : (jBlkDrawHProg Lq hL20 cs tidH s k rAM.2.1.root rAM.2.2.getRoot rAM.1).res H u
    (base + jBlkCommitAMLen tidA tidM) = rH at h
  have hbga : rH.1 = blkBga tidA tidM u base := by
    rw [← hrH]; exact jBlkDrawHProg_res_bga hL20 cs _ _ _ s k _ _ _ H u base
  rw [jBlkBodyProg_res_eq hL20 C hStg s k before _ _ _ _ H u _ _ rfl _ rfl _ rfl] at h
  generalize hoSl : (ownedSlotsFixedProg Lq hL20 (C.middle k) (fun _ => (C.middle k).endpointLogN)
    (ZK60.J.Blk.selected k.val) ((algorithmsR lrV2 C shdP_U shdP_hbij).blockSlot s k)
    before.owner.sourceSeal.prepared (.block k.val) rH.1.1 rH.1.2.1 rH.1.2.2 23
    (active && decide (before.cursor = .block k ∧ before.root = some before.owner.sourceSeal.root) &&
      (BlockSources.packSource BlockSources.shieldA (s.middle k).a).isSome &&
      (BlockSources.packSource BlockSources.shieldH ((s.middle k).h rH.1)).isSome && !bad k rH.1) 0
    ⟨[], {}, [], rH.2.2, before.owner.pairs, before.joint.census⟩).res H u
      (base + jBlkCommitAMLen tidA tidM + jBlkDrawHLen tidH) = oSl at h
  rcases hq : oSl.1 with _ | ⟨sps, cur'⟩
  · rw [hq] at h
    rw [jBlkAssemble_none] at h
    cases h
  · rw [hq] at h
    have hop := assemble_srcOk h
    rw [← hoSl] at hq
    have hd := loop_cl hL20 _ _ _ _ _ _ _ _ _ H u 23 _ 0 _ _ {} hq clRel_empty
    rw [hbga] at hd hq
    exact ⟨blkOk_of_rel hd _ hop, _, _, sps, cur', hq, hd⟩

/-! ## 6. The reader at the deployed run -/

/-- **Block `k`'s selection read from the answers at configuration `C`** (block `k`'s trees, draws and loop start in
the whole run). -/
def blkSelC (C : NativeConfig) (u : ℕ → Dig) (k : Fin blocks) : BlkSel :=
  let tidA : JTreeId := .inr (.blkA k)
  let tidM : JTreeId := .inl (.segM ⟨k.val + 1, by have := k.isLt; change k.val < 26 at this; omega⟩)
  let base := jBlkBase + jBlkLen * k.val
  blkSelAt (C.middle k) k u (blkBga tidA tidM u base) (blkSlotBase tidA tidM (.inr (.blkH k)) base)

theorem blkSelC_congr {C₁ C₂ : NativeConfig} (h : C₁.middle = C₂.middle) (u : ℕ → Dig) (k : Fin blocks) :
    blkSelC C₁ u k = blkSelC C₂ u k := by
  unfold blkSelC
  rw [h]

/-- **`jAccepts` at the deployed run, block side**: at every admissible input `x` and coins `cs`, block `k`'s
answer-read selection passes `BlkSelOk`. (That the run's slot loop accepted with claims equal to it up to values is
`jBlkGen_cl`'s second conclusion; it is not part of this statement.) -/
theorem jAccepts_blk {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfigS Hdr PB Θ R)
    (hdom : (startMsg cfg.domain).length ≤ Lq)
    (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ Lq)
    (dBase : ShieldSample.Draws) (hx0 : Nonempty (JAdmInput R)) (v : Fin jZKShape.pts → Dig)
    (hacc : jAccepts Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase hx0 rJ tJ rB tB v)
    (x : JAdmInput R) (cs : JFullSaltedCoins rJ tJ rB tB) (k : Fin blocks) :
    BlkSelOk (blkSelC (shieldConfigR lrV2 (dInstStatic cfg (verdictOf x))) (extend v) k) := by
  have hok := (B1ShapeIndep.jAccepts_iff Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase hx0 x cs
    (fun _ => zeroDig) v).mp hacc
  let P0 := dInstStatic cfg (verdictOf x)
  let C := shieldConfigR lrV2 P0
  let s := dSampleStatic R hR hWeights hIn hOut cfg dBase x cs
  unfold jRunFixedProg at hok
  rw [PProg.res_andThen _ _ _ _ (treePtLen (.inl .te)) 0 (commitTableFixedProg_ptLen Lq hL20 cs (.inl .te) _)] at hok
  rw [PProg.res_andThen _ _ _ _ 7 _ (jHdrFixedProg_ptLen hL20 _ _ hdom hsh _ _)] at hok
  rw [PProg.res_andThen _ _ _ _ (treePtLen (.inr .jointSrc)) _
    (B1TowerShape.commitTowerTreeFixedProg_ptLen Lq hL20 cs (.inr .jointSrc) _ _ _ _)] at hok
  have hb : 0 + treePtLen (.inl .te) + 7 + treePtLen (.inr .jointSrc) = jInBase := rfl
  rw [hb] at hok
  obtain ⟨-, hBlkS, -⟩ := tail_some hL20 cs C (shieldConfigR_inc_stgSame P0) (shieldConfigR_blk_stgSame P0)
    (shieldConfigR_outc_stgSame P0) (shieldBad P0) s cfg.hdr (verdictOf x) _ _ (fun _ => zeroDig) (extend v) hok
  obtain ⟨act, bf, ws, q, hq⟩ := hBlkS k
  exact (jBlkGen_cl hL20 cs _ _ _ rfl C (shieldBad P0) (shieldConfigR_blk_stgSame P0) s k act bf ws _ (extend v) _
    hq).1

/-- **The block selections read from the answers** (`blkSelC` at the reference input's configuration, the reference
input of `jAccepts`). -/
noncomputable def blkSelOf {Hdr PB Θ : Type} {R : ClassifyRunPublicP shieldS0} (cfg : JDeployedConfigS Hdr PB Θ R)
    (hx0 : Nonempty (JAdmInput R)) (v : Fin jZKShape.pts → Dig) (k : Fin blocks) : BlkSel :=
  blkSelC (shieldConfigR lrV2 (dInstStatic cfg (verdictOf (Classical.choice hx0)))) (extend v) k

/-- **At every verdict, the deployed configuration reads the same block selection.** -/
theorem blkSelOf_verdict {Hdr PB Θ : Type} {R : ClassifyRunPublicP shieldS0} (cfg : JDeployedConfigS Hdr PB Θ R)
    (hx0 : Nonempty (JAdmInput R)) (verdict : ℕ) (v : Fin jZKShape.pts → Dig) (k : Fin blocks) :
    blkSelC (shieldConfigR lrV2 (dInstStatic cfg verdict)) (extend v) k = blkSelOf cfg hx0 v k := by
  have hC := shieldConfigR_verdict_eq (dInstStatic cfg (verdictOf (Classical.choice hx0))) (dInstStatic cfg verdict)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  exact blkSelC_congr hC.2.2.2 (extend v) k

/-- **`BlkSelOk` of every block selection read from the answers**, on `jAccepts .. v`. -/
theorem blkSelOf_ok {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfigS Hdr PB Θ R)
    (hdom : (startMsg cfg.domain).length ≤ Lq)
    (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ Lq)
    (dBase : ShieldSample.Draws) (hx0 : Nonempty (JAdmInput R)) (v : Fin jZKShape.pts → Dig)
    (hacc : jAccepts Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase hx0 rJ tJ rB tB v) (k : Fin blocks) :
    BlkSelOk (blkSelOf cfg hx0 v k) :=
  jAccepts_blk Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase hx0 v hacc (Classical.choice hx0)
    (Classical.choice (inferInstance : Nonempty (JFullSaltedCoins rJ tJ rB tB))) k

/-! ## 7. Non-vacuity -/

/-- A run claim (value `1`) and its reader twin (value `0`), no parts. -/
def nvZ1 : Block.ZClaim := ⟨[], Fp2.one⟩
def nvZ0 : Block.ZClaim := ⟨[], Fp2.zero⟩

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := PartsZ nvZ1 nvZ0
  honestAccepts _ := ClRel (({} : Claims4).push .a nvZ1) (({} : Claims4).push .a nvZ0)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), ⟨rfl, rfl⟩, clRel_push clRel_empty .a ⟨rfl, rfl⟩⟩

/-- **Failure control**: the pair in the other order fails (the reader's value is not `0`). -/
theorem nonVacuity_discriminates : ¬ PartsZ nvZ0 nvZ1 := fun h => by
  have : Fp2.one = Fp2.zero := h.2
  exact absurd this (by decide)

end ZK60.Lib.SegmentRun.JPrivacy.ZkSDBSel
