/-
Route (b1), piece [D], `D2`'s `T` / `hterm`, the block claims: **block `k`'s private `A` / `H` claim value at the
run's tables is the view's compact terminal at the claim's ordinal site** (the law `BlkClaimReads` the `D2`
decomposition takes), at the tower side `ZkSDTowAt.towSideAt` on `jAccepts`.

* `ordP g ps` (the ordinal a site claim's parts name: `oneSite`'s `(re.offset - messageWords) / legacyWidth / 2`),
  `oneSite_ordP`; `blkCsA t ps`, `blkCsH t ps` (the compact terminal `t` at site `ordP shieldA ps`, resp.
  `111 + ordP shieldH ps`; `0` off range): the claim reader of the decomposition, on parts only;
* `readLogical_parts` (the legacy reader reads parts only); **`readA_site`**, **`readH_site`**: on the census words
  (`wordsA` / `wordsH`) of an accepted selection, a claim with site `i`'s parts reads the compact terminal at `i`
  (`BlkDotJ.site_termSum` beside `ZkSDBCen.site_val`);
* `stepCl_prefix`, `loopCl_prefix`, `stepCl_mem`, `loopDf_succ`, **`loop_mem`**: in an accepted owned slot loop, every
  pushed `A` / `H` table's built claim (value `0`) has a parts-twin in the answer-read claims `loopCl`;
* **`blk_mem`**: on `jAccepts`, block `k`'s answer-read selection `blkSelOf` holds a parts-twin of each such claim of
  each of its 23 slots; `siteA_of_mem` / `siteH_of_mem` (a held claim sits at site `ordP` of its parts, from
  `ZkSDBOrd.blkSelOf_ords`); `recB_data`, `mem_pushed`, `mid_eq` (block parameters at every verdict), `blkSlot_rho` (the
  answer-read challenges are `segRhos`'s), `view_blk` (`rfl`), `coins_of` (every Level-1 coin is a transported one);
* **`blkClaimReadsA`**, **`blkClaimReadsH`**: the law in the decomposition's exact form: for a private table `q` of
  block `k`'s slot `t` (`blkDfU`) with `q.cm = .a` (resp. `.h`), its claim `buildClaim P q (claimPoint q ρ)
  (oneMinusProd e) (maskCoef e q.extRound) 0` at `ρ`, `e` = `segRhos`'s take / drop reads, under the input half's
  block reader `blkRdJ (blkW ..) (drL1 ..).block k (drL1 ..).compact k (blkHistU ..)`, the value
  `blkCsA ((view.2.2 k).2.1) z.parts` (resp. `blkCsH`).

Premises: `jAccepts .. (vJ B W v)` (the tower side's branch condition) and the table's membership. The value is
claimed at EVERY Level-1 coin `ω` (through the coin transport `jL1CoinsEquiv`, an equivalence, and
`ZkSD2RdB.jBlkAssign_run`).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `ordP` reads ordinal `1` from parts whose mask part sits at legacy row
`2`; failure control (`nonVacuity_discriminates`): row `3` (an odd, imaginary row) reads the same ordinal, so the row
parity is not read (the guard is `oneSite`'s).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.ZkSDSelT
import ZK60Formal.Lib.SegmentRun.JHonest.AuditJ

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 1024

namespace ZK60.Lib.SegmentRun.JPrivacy.ZkSDBClm

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.ZKHonest ZK60.ZKW16 ZK60.HonestShield
open ZK60.HonestClassify (SlotData slotN)
open ZK60.J
open ZK60.J.Blk (jSlotClaims recordOf ioLane)
open ZK60.Circuit (GF)
open ZK60.ProtocolClassify (StgSame shdP_K shdP_U shdP_hU shdP_hbij abLabShape)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.RunShape.ShieldU1 (ShieldU1Run)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.BlockSources (SourceLayout SourceWords readLogical shieldA shieldH)
open ZK60.Lib.SegmentRun.JHonest.OwnedSchedule (SlotCursor)
open ZK60.Lib.SegmentRun.JHonest.AuditJ (pushedPrivs Built jSlotClaims_built)
open ZK60.Lib.SegmentRun.JHonest.ClaimKeyJ (recB)
open ZK60.Lib.SegmentRun.JPrivacy.TowerView (compactTerminals blkTowerSites)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDRead (gB)
open ZK60.Lib.SegmentRun.JPrivacy.Level1View (JJointFirstRung JJointTailChain JBlkFirstRung JBlkTailChain)
open ZK60.Lib.SegmentRun.JPrivacy.NativeSourceAndTrace (OneBlkSourceFill)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2Def (slotDr loopDf loopHist loopDr ownedSlotStep_def)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDSelAcc (selRhoAt selEsAt)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDSelMap (loopHist_succ loopPos_succ loopDf_of)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDBSite (zpD dataC)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDBCen (BlkSel BlkSelOk siteZ cmOf evalOf wordsA wordsH site_ok site_val packA
  packH hyA hyH flatAt tA tH widA widH)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDBSel (ClRel stepCl loopCl stepCl_rel step_claims jSlotClaims_rel)
open ZK60.Lib.SegmentRun.JPrivacy.B1StageOps (ownedSlotStepProg ownedSlotsFixedProg)
open private oneSite from ZK60Formal.Lib.SegmentRun.JHonest.BlockSources
open ZK60.Lib.SegmentRun.JPrivacy.ShieldProtocolBridge (AdmissibleFor)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge (JFullSaltedCoins)
open ZK60.Lib.SegmentRun.JPrivacy.NativeSourceAndTrace (JNativeL1Coins)
open ZK60.Lib.SegmentRun.JPrivacy.CompleteNativeCoinsBridge (jInstalledEpSpec)
open ZK60.Lib.SegmentRun.JPrivacy.Level1View (JEndpointPcsSpec JEndpointPcsOpenK JEndpointPcsData)
open ZK60.Lib.SegmentRun.JPrivacy.AstParams (astJointRung astJointTail astBlkRung astBlkTail astKs
  astJoint_coins_eq astBlk_coins_eq)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRun (shieldConfigR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRunC (shieldBad)
open ZK60.Lib.SegmentRun.JPrivacy.QLTopB (cBlkP)
open ZK60.Lib.SegmentRun.JPrivacy.B1TowerSuffix (treePtLen)
open ZK60.Lib.SegmentRun.JPrivacy.B1StageRunIn (jHdrFixedProg_ptLen shieldConfigR_inc_stgSame
  shieldConfigR_blk_stgSame shieldConfigR_outc_stgSame)
open ZK60.Lib.SegmentRun.JPrivacy.B1RunProg (JAdmInput dInstStatic dSampleStatic verdictOf jRunFixedProg jInBase)
open ZK60.Lib.SegmentRun.JPrivacy.B1ShapeIndep (jAccepts)
open ZK60.Lib.SegmentRun.JPrivacy.Schedule (jZKShape)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2Run (tail_some)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSAInst (BPartA)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDAsm (TowSide)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDBSel (blkSelOf blkSelOf_ok jBlkGen_cl clRel_empty)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDBDat (dAOf dHOf blkBgaAt)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDTowAt (towSideAt vJ towSideAt_Bk_pos)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2Acc (slotRhoFull)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2Rd (segRhos segSlotPos)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2IncF (incCfg)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2BlkG (blkSeg segOf_ns segP_segOf blkB0 blkBgaU blkDfU blkHistU blkW drL1)
open ZK60.Lib.SegmentRun.JHonest.BlkSlotsJ (blkRdJ)
open ZK60.Lib.SegmentRun.JHonest.MaskTrueStagesJ (jBlkAssign)
open ZK60.Lib.SegmentRun.JPrivacy.JDeployedSaltDagWitness (jL1CoinsEquiv)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDSelT (rhoFull_bridge segSlot0_blk)
open private commitTableFixedProg_ptLen shieldConfigR_verdict_eq from ZK60Formal.Lib.SegmentRun.JPrivacy.B1ShapeIndep

/-! ## 1. Ordinals and claim values on parts -/

/-- **The ordinal a site claim's parts name** (`oneSite`'s `(re.offset - messageWords) / legacyWidth / 2`, `re` the
second-to-last part). -/
def ordP (g : SourceLayout) (ps : List Block.ZPart) : ℕ :=
  ((ps.getD (ps.length - 2) zpD).offset - g.messageWords) / g.legacyWidth / 2

/-- An accepted site claim's ordinal is `ordP` of its parts. -/
theorem oneSite_ordP (g : SourceLayout) {z : Block.ZClaim} {o : ℕ} {ts : List ZK60.B6b.TowerExec.TermJ} {x : Fp2}
    (h : oneSite g z = some (o, ts, x)) : o = ordP g z.parts := by
  obtain ⟨data, re, im, tss, col, hparts, -, -, -, -, -, hre, -, hfit, -⟩ := BlkDotJ.oneSite_facts g h
  have hget : z.parts.getD (z.parts.length - 2) zpD = re := by
    rw [hparts, List.length_append]
    simp
  have hc : col < g.legacyWidth := lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.two_pow_pos _)) hfit
  have hW : 0 < g.legacyWidth := lt_of_le_of_lt (Nat.zero_le _) hc
  unfold ordP
  rw [hget, hre, Nat.add_assoc, Nat.add_sub_cancel_left, Nat.mul_comm (2 * o), Nat.mul_add_div hW,
    Nat.div_eq_of_lt hc, Nat.add_zero, Nat.mul_div_cancel_left _ (by norm_num)]

/-- **The decomposition's `A` claim reader**: the compact terminal at site `ordP shieldA ps` (`0` off range). -/
noncomputable def blkCsA (t : Fin blkTowerSites → shdP_K) (ps : List Block.ZPart) : shdP_K :=
  if h : ordP shieldA ps < 111 then t ⟨ordP shieldA ps, by change _ < 111 + 44; omega⟩ else 0

/-- **The decomposition's `H` claim reader**: the compact terminal at site `111 + ordP shieldH ps` (`0` off range). -/
noncomputable def blkCsH (t : Fin blkTowerSites → shdP_K) (ps : List Block.ZPart) : shdP_K :=
  if h : ordP shieldH ps < 44 then t ⟨111 + ordP shieldH ps, by change _ < 111 + 44; omega⟩ else 0

/-- The legacy reader reads the parts only. -/
theorem readLogical_parts (g : SourceLayout) (v : SourceWords) {z z' : Block.ZClaim} (h : z.parts = z'.parts) :
    readLogical g v z = readLogical g v z' := by
  unfold readLogical
  rw [h]

/-- **An `A` claim with site `i`'s parts reads the compact terminal at `i`** on the census words. -/
theorem readA_site {S : BlkSel} (hS : BlkSelOk S) (lA lH : List Fp) (m : Fin blkTowerSites → GF × GF)
    (fB : OneBlkSourceFill) (i : Fin blkTowerSites) (hi : i.val < 111) {z : Block.ZClaim}
    (hz : z.parts = (siteZ S i.val).parts) :
    ((readLogical shieldA (wordsA S lA m fB.1) z).getD Fp2.zero).toK shdP_U =
      compactTerminals shdP_U (fun _ => 1) (cmOf S) (evalOf S lA lH) m i := by
  obtain ⟨o, x, hA, -⟩ := site_ok hS i
  obtain ⟨hq, -⟩ := hA hi
  obtain ⟨r, hr, -, hsum⟩ := BlkDotJ.site_termSum shdP_U shdP_hU shieldA (wordsA S lA m fB.1) _
    (packA S lA m fB.1) 0 _ (hyA S lA lH m fB) hq
  rw [readLogical_parts shieldA _ hz, hr, Option.getD_some, ← hsum, ← site_val hS lA lH m fB i]
  have hf : flatAt (tA S) (tH S) i.val = (0, (tA S).getD i.val []) := by
    unfold flatAt
    rw [if_pos hi]
  rw [hf]
  rfl

/-- **An `H` claim with site `i`'s parts reads the compact terminal at `i`** on the census words. -/
theorem readH_site {S : BlkSel} (hS : BlkSelOk S) (lA lH : List Fp) (m : Fin blkTowerSites → GF × GF)
    (fB : OneBlkSourceFill) (i : Fin blkTowerSites) (hi : ¬ i.val < 111) {z : Block.ZClaim}
    (hz : z.parts = (siteZ S i.val).parts) :
    ((readLogical shieldH (wordsH S lH m fB.2) z).getD Fp2.zero).toK shdP_U =
      compactTerminals shdP_U (fun _ => 1) (cmOf S) (evalOf S lA lH) m i := by
  obtain ⟨o, x, -, hH⟩ := site_ok hS i
  obtain ⟨hq, -⟩ := hH hi
  obtain ⟨r, hr, -, hsum⟩ := BlkDotJ.site_termSum shdP_U shdP_hU shieldH (wordsH S lH m fB.2) _
    (packH S lH m fB.2) gB.a.rows _ (hyH S lA lH m fB) hq
  rw [readLogical_parts shieldH _ hz, hr, Option.getD_some, ← hsum, ← site_val hS lA lH m fB i]
  have hf : flatAt (tA S) (tH S) i.val = (gB.a.rows, (tH S).getD (i.val - 111) []) := by
    unfold flatAt
    rw [if_neg hi]
  rw [hf]
  rfl

/-! ## 2. The built claims through the answer-read loop -/

theorem stepCl_prefix (P : BlockParams) (elog : ℕ → ℕ) (sel : ℕ → Option Lane) (u : ℕ → Dig)
    (beta gamma alpha : Fp2) (pre : List (List Fp2)) (b s : ℕ) (cl : Claims4) :
    cl.a <+: (stepCl P elog sel u beta gamma alpha pre b s cl).a ∧
      cl.h <+: (stepCl P elog sel u beta gamma alpha pre b s cl).h := by
  unfold stepCl
  rcases hd : (atLog P (elog s)).define s ⟨beta, gamma, alpha, pre⟩ (slotDr P u b s) with e | df
  · exact ⟨List.prefix_refl _, List.prefix_refl _⟩
  · dsimp only
    rcases hc : jSlotClaims (atLog P (elog s)) (sel s) (selRhoAt (atLog P (elog s)) u b s)
        (selEsAt (atLog P (elog s)) u b s) [] df.tabs 0 cl [] with e | ⟨cl', rs'⟩
    · exact ⟨List.prefix_refl _, List.prefix_refl _⟩
    · dsimp only
      obtain ⟨La, Lh, hLa, hLh, -, -⟩ := jSlotClaims_built _ _ _ _ _ df.tabs 0 cl [] cl' rs' hc
      rw [hLa, hLh]
      exact ⟨List.prefix_append _ _, List.prefix_append _ _⟩

theorem loopCl_prefix (P : BlockParams) (elog : ℕ → ℕ) (sel : ℕ → Option Lane) (u : ℕ → Dig)
    (beta gamma alpha : Fp2) :
    ∀ (m : ℕ) (pre : List (List Fp2)) (b s : ℕ) (cl : Claims4),
      cl.a <+: (loopCl P elog sel u beta gamma alpha pre b s m cl).a ∧
        cl.h <+: (loopCl P elog sel u beta gamma alpha pre b s m cl).h
  | 0, _, _, _, _ => ⟨List.prefix_refl _, List.prefix_refl _⟩
  | m + 1, pre, b, s, cl => by
    have h1 := stepCl_prefix P elog sel u beta gamma alpha pre b s cl
    have h2 := loopCl_prefix P elog sel u beta gamma alpha m (pre ++ [slotDr P u b s])
      (b + slotFixedLen P s) (s + 1) (stepCl P elog sel u beta gamma alpha pre b s cl)
    exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩

theorem forall2_mem {α β : Type} {R : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → ∀ a ∈ l₁, ∃ b ∈ l₂, R a b
  | _, _, .nil, _, h => absurd h List.not_mem_nil
  | _, _, .cons hab t, a, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨b, hb, hr⟩ := forall2_mem t a h
      exact ⟨b, List.mem_cons_of_mem _ hb, hr⟩

/-- The built claim of table `q` at point `ρ`, extension challenges `e`, value `0`. -/
abbrev bz (P : BlockParams) (rho es : List Fp2) (q : Priv) : Block.ZClaim :=
  buildClaim P q (claimPoint q rho) (oneMinusProd es) (maskCoef es q.extRound) Fp2.zero

theorem built_parts {P : BlockParams} {rho es : List Fp2} {q : Priv} {z : Block.ZClaim} (h : Built P rho es q z) :
    z.parts = (bz P rho es q).parts := by
  obtain ⟨v, rfl⟩ := h
  rfl

/-- **A successful answer-read slot pushes a parts-twin of each pushed table's built claim.** -/
theorem stepCl_mem {P : BlockParams} {elog : ℕ → ℕ} {sel : ℕ → Option Lane} {u : ℕ → Dig}
    {beta gamma alpha : Fp2} {pre : List (List Fp2)} {b s : ℕ} {cl : Claims4} {df : SlotDef}
    (hd : (atLog P (elog s)).define s ⟨beta, gamma, alpha, pre⟩ (slotDr P u b s) = .ok df)
    {r : Claims4 × List (Lane × TermClaim)}
    (hc : jSlotClaims (atLog P (elog s)) (sel s) (selRhoAt (atLog P (elog s)) u b s)
      (selEsAt (atLog P (elog s)) u b s) [] df.tabs 0 cl [] = .ok r) (q : Priv) :
    (q ∈ pushedPrivs (sel s) .a df.tabs → ∃ z ∈ (stepCl P elog sel u beta gamma alpha pre b s cl).a,
      z.parts = (bz (atLog P (elog s)) (selRhoAt (atLog P (elog s)) u b s) (selEsAt (atLog P (elog s)) u b s) q).parts) ∧
    (q ∈ pushedPrivs (sel s) .h df.tabs → ∃ z ∈ (stepCl P elog sel u beta gamma alpha pre b s cl).h,
      z.parts = (bz (atLog P (elog s)) (selRhoAt (atLog P (elog s)) u b s) (selEsAt (atLog P (elog s)) u b s) q).parts) := by
  obtain ⟨cl', rs'⟩ := r
  obtain ⟨La, Lh, hLa, hLh, hsa, hsh⟩ := jSlotClaims_built _ _ _ _ _ df.tabs 0 cl [] cl' rs' hc
  have he : stepCl P elog sel u beta gamma alpha pre b s cl = cl' := by
    unfold stepCl
    rw [hd]
    dsimp only
    rw [hc]
  rw [he]
  refine ⟨fun hq => ?_, fun hq => ?_⟩
  · obtain ⟨z, hz, hb⟩ := forall2_mem hsa q hq
    exact ⟨z, by rw [hLa]; exact List.mem_append_right _ hz, built_parts hb⟩
  · obtain ⟨z, hz, hb⟩ := forall2_mem hsh q hq
    exact ⟨z, by rw [hLh]; exact List.mem_append_right _ hz, built_parts hb⟩

theorem loopDf_succ (P : BlockParams) (elog : ℕ → ℕ) (u : ℕ → Dig) (beta gamma alpha : Fp2)
    (pre : List (List Fp2)) (b s j : ℕ) :
    loopDf P elog u beta gamma alpha pre b s (j + 1) =
      loopDf P elog u beta gamma alpha (pre ++ [slotDr P u b s]) (b + slotFixedLen P s) (s + 1) j := by
  unfold loopDf
  rw [loopHist_succ, loopPos_succ, show s + (j + 1) = s + 1 + j by omega]

theorem loopHist_zero (P : BlockParams) (u : ℕ → Dig) (beta gamma alpha : Fp2) (pre : List (List Fp2)) (b s : ℕ) :
    loopHist P u beta gamma alpha pre b s 0 = ⟨beta, gamma, alpha, pre⟩ := by
  unfold loopHist
  rw [show loopDr P u b s 0 = [] from rfl, List.append_nil]

/-- **In an accepted owned slot loop**, every pushed `A` / `H` table of every slot `s + j` (its definition read from
the answers, `loopDf`) has a parts-twin of its built claim (value `0`, the slot's answer-read point and extension
challenges) in the answer-read claims `loopCl`. -/
theorem loop_mem {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) (P : BlockParams) (elog : ℕ → ℕ)
    (sel : ℕ → Option Lane) (D : (s : ℕ) → Fp2 → SlotData (atLog P (elog s))) (prepared : PreparedPairSource)
    (stage : Stage) (beta gamma alpha : Fp2) (H : QB Lq → Dig) (u : ℕ → Dig) :
    ∀ (m : ℕ) (active : Bool) (s : ℕ) (cur : SlotCursor) (b : ℕ) (cl : Claims4) {p : List SlotProof × SlotCursor},
      ((ownedSlotsFixedProg Lq hL20 P elog sel D prepared stage beta gamma alpha m active s cur).res H u b).1 =
        some p → ClRel cur.acc.claims cl →
      ∀ j, j < m → ∀ q : Priv,
        (q ∈ pushedPrivs (sel (s + j)) .a
            (loopDf P elog u beta gamma alpha (cur.recs.map SlotRec.draws) b s j).tabs →
          ∃ z ∈ (loopCl P elog sel u beta gamma alpha (cur.recs.map SlotRec.draws) b s m cl).a,
            z.parts = (bz (atLog P (elog (s + j))) (selRhoAt (atLog P (elog (s + j))) u (b + slotsFixedLen P s j) (s + j))
              (selEsAt (atLog P (elog (s + j))) u (b + slotsFixedLen P s j) (s + j)) q).parts) ∧
        (q ∈ pushedPrivs (sel (s + j)) .h
            (loopDf P elog u beta gamma alpha (cur.recs.map SlotRec.draws) b s j).tabs →
          ∃ z ∈ (loopCl P elog sel u beta gamma alpha (cur.recs.map SlotRec.draws) b s m cl).h,
            z.parts = (bz (atLog P (elog (s + j))) (selRhoAt (atLog P (elog (s + j))) u (b + slotsFixedLen P s j) (s + j))
              (selEsAt (atLog P (elog (s + j))) u (b + slotsFixedLen P s j) (s + j)) q).parts)
  | 0, _, _, _, _, _, _, _, _ => fun j hj => absurd hj (Nat.not_lt_zero j)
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
      · obtain ⟨df, terms, new, hdf, hcl⟩ := step_claims hL20 P elog sel D prepared stage beta gamma alpha s active
          cur H u b hstep
        have hst := stepCl_rel (cl := cl) hdf hcl hc
        have hdr := (ownedSlotStep_def hL20 P elog sel D prepared stage beta gamma alpha s active cur H u b
          hstep).2
        have hpre := loopCl_prefix P elog sel u beta gamma alpha m (cur.recs.map SlotRec.draws ++ [slotDr P u b s])
          (b + slotFixedLen P s) (s + 1) (stepCl P elog sel u beta gamma alpha (cur.recs.map SlotRec.draws) b s cl)
        intro j hj q
        rcases j with _ | j
        · obtain ⟨r', hr', -⟩ := jSlotClaims_rel _ _ _ _ terms df.tabs 0 cur.acc.claims cl [] [] _ hc hcl
          have hm := stepCl_mem (pre := cur.recs.map SlotRec.draws) hdf hr' q
          have hl : loopDf P elog u beta gamma alpha (cur.recs.map SlotRec.draws) b s 0 = df := by
            apply loopDf_of
            rw [loopHist_zero]
            exact hdf
          rw [hl]
          refine ⟨fun hq => ?_, fun hq => ?_⟩
          · obtain ⟨z, hz, hp⟩ := hm.1 hq
            exact ⟨z, hpre.1.subset hz, hp⟩
          · obtain ⟨z, hz, hp⟩ := hm.2 hq
            exact ⟨z, hpre.2.subset hz, hp⟩
        · have ih := loop_mem hL20 P elog sel D prepared stage beta gamma alpha H u m true (s + 1) cur'
            (b + slotFixedLen P s) _ (p := (sps, cur'')) (by rw [hrest]) hst j (by omega) q
          rw [hdr] at ih
          rw [loopDf_succ, loopPos_succ, show s + (j + 1) = s + 1 + j by omega]
          exact ih

/-! ## 3. On `jAccepts`: block `k`'s answer-read selection holds every pushed claim -/

/-- The reference configuration of `jAccepts` (`Classical.choice hx0`'s verdict). -/
noncomputable abbrev cRef {Hdr PB Θ : Type} {R : ClassifyRunPublicP shieldS0} (cfg : JDeployedConfigS Hdr PB Θ R)
    (hx0 : Nonempty (JAdmInput R)) : NativeWiring.NativeConfig :=
  shieldConfigR lrV2 (dInstStatic cfg (verdictOf (Classical.choice hx0)))

section Mem

variable {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}

/-- **On `jAccepts`, block `k`'s answer-read selection holds a parts-twin of every pushed `A` / `H` table's built claim**
of each of its 23 slots (the slot's definition, point and extension challenges read from the answers, at the reference
configuration). -/
theorem blk_mem {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfigS Hdr PB Θ R)
    (hdom : (startMsg cfg.domain).length ≤ Lq)
    (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ Lq)
    (dBase : ShieldSample.Draws) (hx0 : Nonempty (JAdmInput R)) (v : Fin jZKShape.pts → Dig)
    (hacc : jAccepts Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase hx0 rJ tJ rB tB v)
    (k : Fin blocks) (j : ℕ) (hj : j < 23) (q : Priv) :
    (q ∈ pushedPrivs (ZK60.J.Blk.selected k.val (0 + j)) .a
        (loopDf ((cRef cfg hx0).middle k) (fun _ => ((cRef cfg hx0).middle k).endpointLogN) (extend v)
          (blkBgaU (extend v) k).1 (blkBgaU (extend v) k).2.1 (blkBgaU (extend v) k).2.2 [] (blkB0 k) 0 j).tabs →
      ∃ z ∈ (blkSelOf cfg hx0 v k).ac,
        z.parts = (bz (atLog ((cRef cfg hx0).middle k) ((cRef cfg hx0).middle k).endpointLogN)
          (selRhoAt (atLog ((cRef cfg hx0).middle k) ((cRef cfg hx0).middle k).endpointLogN) (extend v)
            (blkB0 k + slotsFixedLen ((cRef cfg hx0).middle k) 0 j) (0 + j))
          (selEsAt (atLog ((cRef cfg hx0).middle k) ((cRef cfg hx0).middle k).endpointLogN) (extend v)
            (blkB0 k + slotsFixedLen ((cRef cfg hx0).middle k) 0 j) (0 + j)) q).parts) ∧
    (q ∈ pushedPrivs (ZK60.J.Blk.selected k.val (0 + j)) .h
        (loopDf ((cRef cfg hx0).middle k) (fun _ => ((cRef cfg hx0).middle k).endpointLogN) (extend v)
          (blkBgaU (extend v) k).1 (blkBgaU (extend v) k).2.1 (blkBgaU (extend v) k).2.2 [] (blkB0 k) 0 j).tabs →
      ∃ z ∈ (blkSelOf cfg hx0 v k).hc,
        z.parts = (bz (atLog ((cRef cfg hx0).middle k) ((cRef cfg hx0).middle k).endpointLogN)
          (selRhoAt (atLog ((cRef cfg hx0).middle k) ((cRef cfg hx0).middle k).endpointLogN) (extend v)
            (blkB0 k + slotsFixedLen ((cRef cfg hx0).middle k) 0 j) (0 + j))
          (selEsAt (atLog ((cRef cfg hx0).middle k) ((cRef cfg hx0).middle k).endpointLogN) (extend v)
            (blkB0 k + slotsFixedLen ((cRef cfg hx0).middle k) 0 j) (0 + j)) q).parts) := by
  let x := Classical.choice hx0
  let cs := Classical.choice (inferInstance : Nonempty (JFullSaltedCoins rJ tJ rB tB))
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
  obtain ⟨act, bf, ws, qq, hq⟩ := hBlkS k
  obtain ⟨-, act', tr, sps, cur', hloop, -⟩ := jBlkGen_cl hL20 cs _ _ _ rfl C (shieldBad P0)
    (shieldConfigR_blk_stgSame P0) s k act bf ws _ (extend v) _ hq
  exact loop_mem hL20 _ _ _ _ _ _ _ _ _ _ (extend v) 23 act' 0 _ _ {} hloop clRel_empty j hj q

end Mem

/-! ## 4. The site of a held claim -/

/-- **An `A` claim held by an accepted selection with ordinals `range` sits at site `ordP` of its parts.** -/
theorem siteA_of_mem {S : BlkSel} (hS : BlkSelOk S) (hord : ZkSDBSite.ords shieldA S.ac = List.range 111)
    {z : Block.ZClaim} (hz : z ∈ S.ac) :
    ∃ _ : ordP shieldA z.parts < 111, (siteZ S (ordP shieldA z.parts)).parts = z.parts := by
  obtain ⟨sa, sh, terms, ha, hh, -, -⟩ := ZkSDBCen.sel_facts hS
  obtain ⟨hcA, -, -, hA⟩ := ZkSDBSite.siteClaims_at ha
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hz
  have hi' : i < 111 := by rw [hcA] at hi; exact hi
  obtain ⟨hL, hq⟩ := hA i hi'
  have hgd : S.ac.getD i ZkSDBSite.zcD = S.ac[i] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  rw [hgd] at hq
  have ho := oneSite_ordP shieldA hq
  have hoi : ZkSDBSite.ordOf shieldA S.ac[i] = i := by
    have h1 := congrArg (fun l => l[i]?) hord
    simp only [ZkSDBSite.ords, List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some,
      List.getElem?_range hi', Option.some.injEq] at h1
    exact h1
  rw [← ho, hoi]
  refine ⟨hi', ?_⟩
  unfold siteZ
  rw [if_pos hi', hgd]

/-- **An `H` claim held by an accepted selection with ordinals `range` sits at site `111 + ordP` of its parts.** -/
theorem siteH_of_mem {S : BlkSel} (hS : BlkSelOk S) (hord : ZkSDBSite.ords shieldH S.hc = List.range 44)
    {z : Block.ZClaim} (hz : z ∈ S.hc) :
    ∃ _ : ordP shieldH z.parts < 44, (siteZ S (111 + ordP shieldH z.parts)).parts = z.parts := by
  obtain ⟨sa, sh, terms, ha, hh, -, -⟩ := ZkSDBCen.sel_facts hS
  obtain ⟨hcH, -, -, hH⟩ := ZkSDBSite.siteClaims_at hh
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hz
  have hi' : i < 44 := by rw [hcH] at hi; exact hi
  obtain ⟨hL, hq⟩ := hH i hi'
  have hgd : S.hc.getD i ZkSDBSite.zcD = S.hc[i] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  rw [hgd] at hq
  have ho := oneSite_ordP shieldH hq
  have hoi : ZkSDBSite.ordOf shieldH S.hc[i] = i := by
    have h1 := congrArg (fun l => l[i]?) hord
    simp only [ZkSDBSite.ords, List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some,
      List.getElem?_range hi', Option.some.injEq] at h1
    exact h1
  rw [← ho, hoi]
  refine ⟨hi', ?_⟩
  unfold siteZ
  rw [if_neg (by omega), Nat.add_sub_cancel_left, hgd]

theorem recB_data {sel : Option Lane} {q : Priv} (h : q.cm = .a ∨ q.cm = .h) : recB sel q = false := by
  cases sel with
  | none => rfl
  | some ln =>
    rcases h with h | h <;> simp [recB, h, ioLane]

theorem mem_pushed (sel : Option Lane) (cm : Cm) :
    ∀ (ts : List Tab) (q : Priv), Tab.priv q ∈ ts → recB sel q = false → q.cm = cm → q ∈ pushedPrivs sel cm ts
  | [], _, h, _, _ => absurd h List.not_mem_nil
  | t :: ts, q, h, hr, hc => by
    rcases List.mem_cons.mp h with rfl | h
    · simp [pushedPrivs, hr, hc]
    · have ih := mem_pushed sel cm ts q h hr hc
      cases t with
      | eq a b => exact ih
      | pub w => exact ih
      | priv p => exact List.mem_append_right _ ih

/-- The block parameters are the same at every verdict. -/
theorem mid_eq {Hdr PB Θ : Type} {R : ClassifyRunPublicP shieldS0} (cfg : JDeployedConfigS Hdr PB Θ R)
    (hx0 : Nonempty (JAdmInput R)) (vd : ℕ) : (incCfg cfg vd).middle = (cRef cfg hx0).middle :=
  (shieldConfigR_verdict_eq (dInstStatic cfg (verdictOf (Classical.choice hx0))) (dInstStatic cfg vd)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl).2.2.2

/-- Slot `t`'s answer-read challenges at the reference configuration are `segRhos`'s. -/
theorem blkSlot_rho {Hdr PB Θ : Type} {R : ClassifyRunPublicP shieldS0} (cfg : JDeployedConfigS Hdr PB Θ R)
    (hx0 : Nonempty (JAdmInput R)) (u : ℕ → Dig) (k : Fin blocks) (t : ℕ) (ht : t < 23) :
    selRhoAt (atLog ((cRef cfg hx0).middle k) ((cRef cfg hx0).middle k).endpointLogN) u
        (blkB0 k + slotsFixedLen ((cRef cfg hx0).middle k) 0 t) t =
      (segRhos u (blkSeg k) ⟨t, by rw [segOf_ns]; exact ht⟩).take
        (slotShape (atLog ((cRef cfg hx0).middle k) ((cRef cfg hx0).middle k).endpointLogN) t).1 ∧
    selEsAt (atLog ((cRef cfg hx0).middle k) ((cRef cfg hx0).middle k).endpointLogN) u
        (blkB0 k + slotsFixedLen ((cRef cfg hx0).middle k) 0 t) t =
      (segRhos u (blkSeg k) ⟨t, by rw [segOf_ns]; exact ht⟩).drop
        (slotShape (atLog ((cRef cfg hx0).middle k) ((cRef cfg hx0).middle k).endpointLogN) t).1 := by
  have hr := rhoFull_bridge (shieldConfigR_blk_stgSame (dInstStatic cfg (verdictOf (Classical.choice hx0))) k)
    ((cRef cfg hx0).middle k).endpointLogN u (blkB0 k) t
  have hg : segRhos u (blkSeg k) ⟨t, by rw [segOf_ns]; exact ht⟩ =
      slotRhoFull cBlkP u (blkB0 k + slotsFixedLen cBlkP 0 t) t := by
    unfold segRhos segSlotPos
    rw [segP_segOf, segSlot0_blk]
  unfold selRhoAt selEsAt
  rw [hr, hg]
  exact ⟨rfl, rfl⟩

/-! ## 5. `BlkClaimReads` in the decomposition's exact form -/

section View

variable {Vs : Unit → Type} {Dts : ℕ → Type}

/-- The Level-1 view's block `k` compact terminals are `compactTerminals` of the tower side's block census. -/
theorem view_blk {E : JEndpointPcsSpec} {ks : JEndpointPcsOpenK} (S : TowSide Vs Dts)
    (ep : (W : Unit) → Vs W → (verdict : ℕ) → JEndpointPcsData (Dts verdict) E ks)
    (W : Unit) (v : Vs W) (verdict : ℕ) (d : Dts verdict)
    (ω : JNativeL1Coins E (astJointRung (S.jdOf W v)) (astJointTail (S.jdOf W v))
      (fun k => astBlkRung (S.bdOf W v k)) (fun k => astBlkTail (S.bdOf W v k))) (k : Fin blocks) :
    (((S.D1 ep W v verdict).view d ω).2.2 k).2.1 =
      compactTerminals shdP_U (S.Bk W v verdict k).cd (S.Bk W v verdict k).cm ((S.Bk W v verdict k).eval d)
        (ω.2.2 k).2.1 := by
  rw [TowSide.D1_view]
  rfl

end View

section Law

variable {Hdr PB Θ : Type} {Lq : ℕ} {hL20 : 2 ^ 20 ≤ Lq}
  {R : ClassifyRunPublicP shieldS0} {hR : ShieldU1Run R} {hWeights : ∀ b ∈ R.blks, b.pub.Valid}
  {hIn : R.inp.Valid} {hOut : R.out.Valid} {cfg : JDeployedConfigS Hdr PB Θ R}
  {dBase : ShieldSample.Draws}
  {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
  (B : BPartA (Hdr := Hdr) (PB := PB) (Θ := Θ) Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB)
  (hdom : (startMsg cfg.domain).length ≤ Lq)
  (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ Lq) (hx0 : Nonempty (JAdmInput R))
  (ep : (W : Unit) → (Fin (B.FM W).k → Dig) → (verdict : ℕ) →
    JEndpointPcsData (AdmissibleFor R verdict) jInstalledEpSpec astKs)
  (W : Unit) (v : Fin (B.FM W).k → Dig) (verdict : ℕ) (d : AdmissibleFor R verdict)
  (ω : JNativeL1Coins jInstalledEpSpec (astJointRung ((towSideAt B hdom hsh hx0).jdOf W v))
    (astJointTail ((towSideAt B hdom hsh hx0).jdOf W v))
    (fun k => astBlkRung ((towSideAt B hdom hsh hx0).bdOf W v k))
    (fun k => astBlkTail ((towSideAt B hdom hsh hx0).bdOf W v k)))
  (hacc : jAccepts Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase hx0 rJ tJ rB tB (vJ B W v))
  (l2₀ : ShdL2Coins GF shdP_K shdP_L2Spec)

include hacc

/-- Every Level-1 coin is the transport of some full coin tuple's Level-1 part. -/
theorem coins_of (ω' : JNativeL1Coins jInstalledEpSpec (astJointRung ((towSideAt B hdom hsh hx0).jdOf W v))
    (astJointTail ((towSideAt B hdom hsh hx0).jdOf W v))
    (fun k => astBlkRung ((towSideAt B hdom hsh hx0).bdOf W v k))
    (fun k => astBlkTail ((towSideAt B hdom hsh hx0).bdOf W v k))) :
    ∃ cs : JFullSaltedCoins rJ tJ rB tB,
      jL1CoinsEquiv (astJoint_coins_eq rJ _ tJ _) (fun k => astBlk_coins_eq (rB k) _ (tB k) _) cs.1.1 = ω' :=
  ⟨(((jL1CoinsEquiv (astJoint_coins_eq rJ _ tJ _) (fun k => astBlk_coins_eq (rB k) _ (tB k) _)).symm ω',
      (default : CompleteNativeCoinsBridge.JCompleteIdealCoins rJ tJ rB tB).2),
      (default : JFullSaltedCoins rJ tJ rB tB).2), Equiv.apply_symm_apply _ _⟩

/-- **`BlkClaimReads`, `A` tables**: block `k`'s slot `t` private table `q` with `q.cm = .a`, its claim at the slot's
answer-read point and extension challenges (value `0`), read by the input half's block reader at any Level-1 coin
`ω`, is the view's compact terminal at the claim's ordinal site. -/
theorem blkClaimReadsA (k : Fin blocks) (t : ℕ) (ht : t < 23) (q : Priv)
    (hq : Tab.priv q ∈ (blkDfU cfg verdict (extend (vJ B W v)) k t).tabs) (hcm : q.cm = .a) :
    blkRdJ (blkW hR hWeights hIn verdict d k) ((drL1 dBase l2₀ ω).block k) ((drL1 dBase l2₀ ω).compact k)
        (blkHistU cfg verdict (extend (vJ B W v)) k t) .a
        (bz (atLog ((incCfg cfg verdict).middle k) ((incCfg cfg verdict).middle k).endpointLogN)
          ((segRhos (extend (vJ B W v)) (blkSeg k) ⟨t, by rw [segOf_ns]; exact ht⟩).take
            (slotShape (atLog ((incCfg cfg verdict).middle k) ((incCfg cfg verdict).middle k).endpointLogN) t).1)
          ((segRhos (extend (vJ B W v)) (blkSeg k) ⟨t, by rw [segOf_ns]; exact ht⟩).drop
            (slotShape (atLog ((incCfg cfg verdict).middle k) ((incCfg cfg verdict).middle k).endpointLogN) t).1)
          q) =
      blkCsA ((((towSideAt B hdom hsh hx0).D1 ep W v verdict).view d ω).2.2 k).2.1
        (bz (atLog ((incCfg cfg verdict).middle k) ((incCfg cfg verdict).middle k).endpointLogN)
          ((segRhos (extend (vJ B W v)) (blkSeg k) ⟨t, by rw [segOf_ns]; exact ht⟩).take
            (slotShape (atLog ((incCfg cfg verdict).middle k) ((incCfg cfg verdict).middle k).endpointLogN) t).1)
          ((segRhos (extend (vJ B W v)) (blkSeg k) ⟨t, by rw [segOf_ns]; exact ht⟩).drop
            (slotShape (atLog ((incCfg cfg verdict).middle k) ((incCfg cfg verdict).middle k).endpointLogN) t).1)
          q).parts := by
  have hS := blkSelOf_ok Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase hx0 (vJ B W v) hacc k
  have hords := ZkSDBOrd.blkSelOf_ords hR cfg hx0 (vJ B W v) k hS
  have hmid := mid_eq cfg hx0 verdict
  have hpush := mem_pushed (ZK60.J.Blk.selected k.val (0 + t)) .a _ q hq (recB_data (Or.inl hcm)) hcm
  unfold blkDfU at hpush
  rw [hmid] at hpush
  obtain ⟨z, hz, hzp⟩ := (blk_mem Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase hx0 (vJ B W v) hacc k t ht
    q).1 hpush
  obtain ⟨hr1, hr2⟩ := blkSlot_rho cfg hx0 (extend (vJ B W v)) k t ht
  rw [Nat.zero_add, hr1, hr2] at hzp
  rw [hmid]
  obtain ⟨hi, hsite⟩ := siteA_of_mem hS hords.1 hz
  rw [hzp] at hi hsite
  unfold blkCsA
  rw [dif_pos hi]
  obtain ⟨cs, rfl⟩ := coins_of B hdom hsh hx0 W v hacc ω
  have hrun := ZkSD2RdB.jBlkAssign_run hR hWeights hIn hOut cfg dBase l2₀
    (rJ' := astJointRung ((towSideAt B hdom hsh hx0).jdOf W v))
    (tJ' := astJointTail ((towSideAt B hdom hsh hx0).jdOf W v))
    (rB' := fun k => astBlkRung ((towSideAt B hdom hsh hx0).bdOf W v k))
    (tB' := fun k => astBlkTail ((towSideAt B hdom hsh hx0).bdOf W v k)) (ZkSDBDat.admOf d) cs
    (astJoint_coins_eq rJ _ tJ _) (fun k => astBlk_coins_eq (rB k) _ (tB k) _) k
    (blkHistU cfg verdict (extend (vJ B W v)) k t) .a
  refine Eq.trans (hrun _).symm ?_
  show ((readLogical shieldA ((dSampleStatic R hR hWeights hIn hOut cfg dBase (ZkSDBDat.admOf d) cs).middle k).a
    _).getD Fp2.zero).toK shdP_U = _
  rw [ZkSDWords.blk_wordsA R hR hWeights hIn hOut cfg dBase rJ tJ rB tB hx0 (vJ B W v) k verdict d cs hS,
    view_blk, towSideAt_Bk_pos B hdom hsh hx0 W v verdict k hacc]
  exact readA_site hS _ _ ((cs.1.1.2.2 k).2.1) (cs.1.1.2.2 k).1 _ hi hsite.symm

/-- **`BlkClaimReads`, `H` tables**: the twin of `blkClaimReadsA` for `q.cm = .h` (the `H` source at the slot
history's `(β, γ, α)`, which are block `k`'s answer-read draws), at site `111 + ordP shieldH`. -/
theorem blkClaimReadsH (k : Fin blocks) (t : ℕ) (ht : t < 23) (q : Priv)
    (hq : Tab.priv q ∈ (blkDfU cfg verdict (extend (vJ B W v)) k t).tabs) (hcm : q.cm = .h) :
    blkRdJ (blkW hR hWeights hIn verdict d k) ((drL1 dBase l2₀ ω).block k) ((drL1 dBase l2₀ ω).compact k)
        (blkHistU cfg verdict (extend (vJ B W v)) k t) .h
        (bz (atLog ((incCfg cfg verdict).middle k) ((incCfg cfg verdict).middle k).endpointLogN)
          ((segRhos (extend (vJ B W v)) (blkSeg k) ⟨t, by rw [segOf_ns]; exact ht⟩).take
            (slotShape (atLog ((incCfg cfg verdict).middle k) ((incCfg cfg verdict).middle k).endpointLogN) t).1)
          ((segRhos (extend (vJ B W v)) (blkSeg k) ⟨t, by rw [segOf_ns]; exact ht⟩).drop
            (slotShape (atLog ((incCfg cfg verdict).middle k) ((incCfg cfg verdict).middle k).endpointLogN) t).1)
          q) =
      blkCsH ((((towSideAt B hdom hsh hx0).D1 ep W v verdict).view d ω).2.2 k).2.1
        (bz (atLog ((incCfg cfg verdict).middle k) ((incCfg cfg verdict).middle k).endpointLogN)
          ((segRhos (extend (vJ B W v)) (blkSeg k) ⟨t, by rw [segOf_ns]; exact ht⟩).take
            (slotShape (atLog ((incCfg cfg verdict).middle k) ((incCfg cfg verdict).middle k).endpointLogN) t).1)
          ((segRhos (extend (vJ B W v)) (blkSeg k) ⟨t, by rw [segOf_ns]; exact ht⟩).drop
            (slotShape (atLog ((incCfg cfg verdict).middle k) ((incCfg cfg verdict).middle k).endpointLogN) t).1)
          q).parts := by
  have hS := blkSelOf_ok Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase hx0 (vJ B W v) hacc k
  have hords := ZkSDBOrd.blkSelOf_ords hR cfg hx0 (vJ B W v) k hS
  have hmid := mid_eq cfg hx0 verdict
  have hpush := mem_pushed (ZK60.J.Blk.selected k.val (0 + t)) .h _ q hq (recB_data (Or.inr hcm)) hcm
  unfold blkDfU at hpush
  rw [hmid] at hpush
  obtain ⟨z, hz, hzp⟩ := (blk_mem Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase hx0 (vJ B W v) hacc k t ht
    q).2 hpush
  obtain ⟨hr1, hr2⟩ := blkSlot_rho cfg hx0 (extend (vJ B W v)) k t ht
  rw [Nat.zero_add, hr1, hr2] at hzp
  rw [hmid]
  obtain ⟨hi, hsite⟩ := siteH_of_mem hS hords.2 hz
  rw [hzp] at hi hsite
  unfold blkCsH
  rw [dif_pos hi]
  obtain ⟨cs, rfl⟩ := coins_of B hdom hsh hx0 W v hacc ω
  have hrun := ZkSD2RdB.jBlkAssign_run hR hWeights hIn hOut cfg dBase l2₀
    (rJ' := astJointRung ((towSideAt B hdom hsh hx0).jdOf W v))
    (tJ' := astJointTail ((towSideAt B hdom hsh hx0).jdOf W v))
    (rB' := fun k => astBlkRung ((towSideAt B hdom hsh hx0).bdOf W v k))
    (tB' := fun k => astBlkTail ((towSideAt B hdom hsh hx0).bdOf W v k)) (ZkSDBDat.admOf d) cs
    (astJoint_coins_eq rJ _ tJ _) (fun k => astBlk_coins_eq (rB k) _ (tB k) _) k
    (blkHistU cfg verdict (extend (vJ B W v)) k t) .h
  refine Eq.trans (hrun _).symm ?_
  show ((readLogical shieldH (((dSampleStatic R hR hWeights hIn hOut cfg dBase (ZkSDBDat.admOf d) cs).middle k).h
    (blkBgaAt (extend (vJ B W v)) k)) _).getD Fp2.zero).toK shdP_U = _
  rw [ZkSDWords.blk_wordsH R hR hWeights hIn hOut cfg dBase rJ tJ rB tB hx0 (vJ B W v) k verdict d cs hS,
    view_blk, towSideAt_Bk_pos B hdom hsh hx0 W v verdict k hacc]
  exact readH_site hS _ _ ((cs.1.1.2.2 k).2.1) (cs.1.1.2.2 k).1 _ (by simp) hsite.symm

end Law

/-! ## Non-vacuity -/

/-- Fixture parts: the mask part at legacy row `r` of `shieldA`'s mask area. -/
def nvPartsA (r : ℕ) : List Block.ZPart :=
  [zpD, ⟨shieldA.messageWords + r * shieldA.legacyWidth, 0, Fp2.zero, []⟩, zpD]

theorem nv_ord : ordP shieldA (nvPartsA 2) = 1 := by decide

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := ordP shieldA (nvPartsA 2) = 1
  honestAccepts _ := ∀ t : Fin blkTowerSites → shdP_K, blkCsA t (nvPartsA 2) = t ⟨1, by decide⟩

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := by
  refine ⟨(), nv_ord, fun t => ?_⟩
  unfold blkCsA
  rw [dif_pos (by rw [nv_ord]; decide)]
  congr 1

/-- **Failure control**: parts at legacy row `4` name ordinal `2`, not `1` (the reader moves with the ordinal). -/
theorem nonVacuity_discriminates : ordP shieldA (nvPartsA 4) ≠ 1 := by decide

end ZK60.Lib.SegmentRun.JPrivacy.ZkSDBClm
