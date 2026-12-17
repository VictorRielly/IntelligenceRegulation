/-
Route (b1), D110, item 2c, step 4: the tagged twin of the joint tower prover (`QLTowerB.produceJointTowerOC`).

The joint prover binds (`QLJoint.bindJOC`), folds (prefix `QLTowerB.jointStartOC`, the rounds, its re-read), commits
W2 (`afterSwitchOC`), absorbs the W2 root, draws the positions, reads the source columns from the stored joint source
tree (the joint stage committed it once), re-runs its first joint rung (`QLJoint.firstJointOC`), builds the suffix and
re-runs the joint verifier (`QLJoint.jointVerifyXOC`) on its own bytes. The joint wire's decode is pure. Here:

* `laterOk_of_firstJointR` (an accepted first joint rung is read back), `jointStartOC_queries`, `jointStartOC_some`;
* `jointList`, **`jointReplay_reaskOk`** (the first joint rung re-asks the prover's fold block, its
  absorb-and-positions block and the source tree's columns);
* `JInfo`, `jointTailT`, **`produceJointTowerT`**, **`fgt_produceJointTowerT`** (it forgets to `produceJointTowerOC`,
  no premise), **`honest_produceJointTowerT`** (honest at every oracle, given the joint source tree's facts at its log
  offset, the leaf count over at most `N` rows with the committed shapes' row counts at most `N`, and the joint
  geometry's depths at most 64), **`rlog_produceJointTowerT_le`** (fresh points at most `QLTowerB.jointPB`).

Fixture: the joint replay list with the W2 commitment between its two transcript blocks fits; failure control: one
contiguous block does not.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.B1Block

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2400000

namespace ZK60.Lib.SegmentRun.JPrivacy.B1Joint

open ZK60 ZK60.Exec
open ZK60.J.Run
open ZK60.B6b.TowerExec
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.ProverTower (Committed TowerCoins initialWeights encodeJointTower)
open ZK60.Lib.SegmentRun.JHonest.ProverFold (maskCubeSum)
open ZK60.Lib.SegmentRun.JHonest.TowerWire (LaterOk TailOk challengeIndices_length exists_mem_zip_right
  foldRounds_canon decodeJoint_encode)
open ZK60.Lib.SegmentRun.JPrivacy.QLBase (obind obind_run obind_queries queries_ret)
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (LeafOC)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule firstJointR)
open ZK60.Lib.SegmentRun.JPrivacy.QLCommit (treeOC)
open ZK60.Lib.SegmentRun.JPrivacy.QLAuth (replayOC replayB baseB)
open ZK60.Lib.SegmentRun.JPrivacy.QLFold (makeRoundsOC foldInit)
open ZK60.Lib.SegmentRun.JPrivacy.QLJoint (bindJOC firstJointOC firstJointOC_run firstJB jfHeadOps jointVerifyXOC)
open ZK60.Lib.SegmentRun.JPrivacy.QLTowerP (afterSwitchOC proveSuffixOC)
open ZK60.Lib.SegmentRun.JPrivacy.QLTowerB (jointStartOC produceJointTowerOC produceJointTowerOC_bounded jointPB)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermPrim
open ZK60.Lib.SegmentRun.JRunSoundClosure.SlotRep (jcAbOC)
open ZK60.Lib.SegmentRun.JPrivacy.B1Tagged
open ZK60.Lib.SegmentRun.JPrivacy.B1Tagged.TOC
open ZK60.Lib.SegmentRun.JPrivacy.B1TOCAuth (b1QBInhabited)
open ZK60.Lib.SegmentRun.JPrivacy.B1TOCCommit (leafF)
open ZK60.Lib.SegmentRun.JPrivacy.B1TOCCols (OpenOk colsPs)
open ZK60.Lib.SegmentRun.JPrivacy.B1TOCBase (ListOk listOk_append listOk_range)
open ZK60.Lib.SegmentRun.JPrivacy.B1TOCJoint (fjFold fjAb fjPQ firstJointOC_reaskOk jointVerifyXT toOC_jointVerifyXT
  honest_jointVerifyXT)
open ZK60.Lib.SegmentRun.JPrivacy.B1TOCFold (foldRounds_eq_makeRounds)
open ZK60.Lib.SegmentRun.JPrivacy.B1Later (maskedFoldT toOC_maskedFoldT honest_maskedFoldT maskedFoldT_some
  afterSwitchOC_some openAt_openOk rlog_length_le_fgt b1_getElem?_off b1_getElem?_pre b1_rlog_ret b1_run_ret)
open ZK60.Lib.SegmentRun.JPrivacy.B1Suffix (LeafCnt leafCnt_tree afterSwitchOC_rows proveSuffixT SInfo
  fgt_proveSuffixT honest_proveSuffixT)
open ZK60.Lib.SegmentRun.JPrivacy.B1SuffixChain (chainL chainOk_of)
open ZK60.Lib.SegmentRun.JPrivacy.B1BlockTail (colOk_of_authR suffixT_tail)
open ZK60.Lib.SegmentRun.JPrivacy.B1BlockPre (reaskOk_fresh_block)
open ZK60.Lib.SegmentRun.JPrivacy.B1Block (b1_get_pfx b1_pfx_app fold_noCoeff)
open private openAt from ZK60Formal.Lib.SegmentRun.JHonest.ProverTower

/-! ## 1. Read-back and the prefix -/

section Read

variable (lr : LeafRule) (H : HIn → Dig) (tags : Role → MTag)

/-- **A first joint rung the leaf-generic verifier accepts is read back.** -/
theorem laterOk_of_firstJointR (C : JointCfg) (sites : List SiteJ) (child : Tr) (ws : List Fp2) (root : Dig)
    (fr : LaterP) (b2 : Batch) (h : firstJointR lr H tags C sites child ws root fr = some b2) :
    LaterOk C.geo.src.cols C.geo.src.rowVars fr := by
  unfold firstJointR at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, guard_some_iff, exists_const, Prod.exists,
    Option.pure_def] at h
  obtain ⟨-, tgt, ts, -, h1, h3, eps, t1, -, point, ptarget, t2, c', hfr, pos, t3, hidx, hpl, gens, hsc, -⟩ := h
  have hposl := challengeIndices_length H _ _ _ _ _ hidx
  have hall : ∀ x ∈ List.zip pos fr.cols, x.1 = x.2.pos ∧
      ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec.authenticateR lr H tags C.geo.src root x.1 x.2.col = true := by
    intro x hx
    obtain ⟨y, hy⟩ := (mapM_option_isSome _ _).mp ⟨gens, hsc⟩ x hx
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, guard_some_iff, exists_const] at hy
    exact ⟨hy.1, hy.2.1⟩
  refine ⟨h1, h3, foldRounds_canon H _ _ _ _ _ _ hfr, by rw [← hpl, hposl]; rfl, fun o ho => ?_⟩
  obtain ⟨q, hq⟩ := exists_mem_zip_right pos fr.cols hpl o ho
  obtain ⟨hqo, ha⟩ := hall _ hq
  rw [hqo] at ha
  exact colOk_of_authR lr H tags C.geo.src root o.pos o.col ha

end Read

section Start

variable {L : ℕ}

theorem jointStartOC_queries (G0 : QB L → Dig) (child : Tr) (target sum : Fp2) :
    OC.queries G0 (jointStartOC (L := L) child target sum) =
      OC.queries G0 (jOpsOC (L := L) child (jfHeadOps target sum)) ++
        OC.queries G0 (jcDrawFieldOC (L := L) ((jOpsOC (L := L) child (jfHeadOps target sum)).run G0) true) := by
  unfold jointStartOC
  rw [OC.queries_bind, obind_queries]
  cases (jcDrawFieldOC (L := L) ((jOpsOC (L := L) child (jfHeadOps target sum)).run G0) true).run G0 with
  | none => simp only [List.append_nil]
  | some r => simp only [queries_ret, List.append_nil]

theorem jointStartOC_some (G0 : QB L → Dig) (child : Tr) (target sum : Fp2) (r0 : Fp2 × Fp2 × Tr)
    (h : (jointStartOC (L := L) child target sum).run G0 = some r0) :
    ∃ eps tr, (jcDrawFieldOC (L := L) ((jOpsOC (L := L) child (jfHeadOps target sum)).run G0) true).run G0 =
      some (eps, tr) ∧ r0 = (eps, sum.add (eps.mul target), tr) := by
  unfold jointStartOC at h
  rw [OC.run_bind, obind_run] at h
  cases hd : (jcDrawFieldOC (L := L) ((jOpsOC (L := L) child (jfHeadOps target sum)).run G0) true).run G0 with
  | none =>
    rw [hd] at h
    exact absurd h (by simp)
  | some r =>
    rw [hd, Option.bind_some] at h
    exact ⟨r.1, r.2, rfl, (Option.some.inj h).symm⟩

end Start

/-! ## 2. The first joint rung at the prover's blocks -/

section Replay

variable {lr : LeafRule} {L : ℕ} (lo : LeafOC lr L)

/-- **The joint replay's list**: the fold block `m1, …, m2 - 1`, the absorb-and-positions block `m3, …, m5 - 1`, then
the source columns at the source tree (offset `off`). -/
def jointList (cL : ℕ) (s : Shp) (off : ℕ) (lv : List (Array Dig)) (m1 m2 m3 m5 : ℕ) (pos : List ℕ)
    (cols : List Opened) : List ℕ :=
  ((List.range (m2 - m1)).map (m1 + ·) ++ (List.range (m5 - m3)).map (m3 + ·)) ++
    colsPs cL s off lv (List.zip pos cols)

/-- **The first joint rung's list fits** when the prover's fold block, the W2 commitment and the
absorb-and-positions block follow the log in that order and every source column is an honest opening. -/
theorem jointReplay_reaskOk (Gr : QB L → Dig) (tags : Role → MTag) (C : JointCfg) (sites : List SiteJ)
    (child : Tr) (ws : List Fp2) (root : Dig) (fr : LaterP) (tgt : Fp2) (ts : List WTerm)
    (hcb : claimBatch C.geo.src.rowVars C.geo.src.width true [(0, sites.map fun c => (c.terms, c.value))] ws
      = some (tgt, ts))
    (eps : Fp2) (tr : Tr)
    (hd : (jcDrawFieldOC (L := L) ((jOpsOC (L := L) child (jfHeadOps tgt fr.fold.maskSum)).run Gr) true).run Gr =
      some (eps, tr))
    (r2 : List Fp2 × Fp2 × Tr × List Fp2) (hf : (fjFold (L := L) fr tgt (eps, tr)).run Gr = some r2)
    (pos : List ℕ) (tP : Tr)
    (hcI : (jcChIdxOC (L := L) ((fjAb (L := L) fr r2).run Gr) C.geo.src.checks C.geo.src.domain).run Gr =
      some (pos, tP))
    (cL m1 : ℕ) (log rf rW ra ri : List (QB L)) (hc : log.length = m1)
    (hrf : rf = OC.queries Gr (jOpsOC (L := L) child (jfHeadOps tgt fr.fold.maskSum)) ++
      (OC.queries Gr (jcDrawFieldOC (L := L) ((jOpsOC (L := L) child (jfHeadOps tgt fr.fold.maskSum)).run Gr) true) ++
        OC.queries Gr (fjFold (L := L) fr tgt (eps, tr))))
    (hra : ra ++ ri = OC.queries Gr (fjAb (L := L) fr r2) ++
      OC.queries Gr (jcChIdxOC (L := L) ((fjAb (L := L) fr r2).run Gr) C.geo.src.checks C.geo.src.domain))
    (enc : List (Array Fp)) (salts : ℕ → Dig)
    (hcS : ∀ i < C.geo.src.domain, (OC.queries Gr (leafF lo (tags C.geo.src.role) enc salts i)).length = cL)
    (h64 : 64 ≤ L) (off : ℕ)
    (hlog : ∀ x q, (OC.queries Gr (treeOC lo (tags C.geo.src.role) C.geo.src enc salts))[x]? = some q →
      log[off + x]? = some q)
    (hcols : ∀ x ∈ List.zip pos fr.cols,
      OpenOk enc salts C.geo.src ((treeOC lo (tags C.geo.src.role) C.geo.src enc salts).run Gr) x.1 x.2.col) :
    ReaskOk Gr (jointList cL C.geo.src off ((treeOC lo (tags C.geo.src.role) C.geo.src enc salts).run Gr) m1
        (m1 + rf.length) (m1 + rf.length + rW.length) (m1 + rf.length + rW.length + ra.length + ri.length) pos fr.cols)
      (firstJointOC lo tags C sites child ws root fr) (log ++ rf ++ rW ++ ra ++ ri) := by
  have hpq : fjPQ Gr C.geo.src child tgt fr (eps, tr) r2 = rf ++ (ra ++ ri) := by
    rw [hra, hrf]
    unfold fjPQ
    simp only [List.append_assoc]
  have e1 : m1 + rf.length - m1 = rf.length := by omega
  have e2 : m1 + rf.length + rW.length + ra.length + ri.length - (m1 + rf.length + rW.length) =
      (ra ++ ri).length := by
    rw [List.length_append]
    omega
  unfold jointList
  rw [e1, e2]
  refine firstJointOC_reaskOk lo Gr tags C sites child ws root fr tgt ts hcb (eps, tr) r2 (pos, tP) hd hf hcI _ _ ?_ ?_
    enc salts cL hcS h64 off ?_ hcols
  · rw [hpq]
    simp only [List.length_append, List.length_map, List.length_range]
  · rw [hpq]
    refine listOk_append _ _ _ _ _ (by simp) (listOk_range m1 rf _ fun i hi => ?_)
      (listOk_range _ (ra ++ ri) _ fun i hi => ?_)
    · rw [show log ++ rf ++ rW ++ ra ++ ri = log ++ (rf ++ (rW ++ ra ++ ri)) by simp only [List.append_assoc],
        b1_getElem?_off _ _ _ _ hc, b1_getElem?_pre _ _ _ hi]
    · rw [show log ++ rf ++ rW ++ ra ++ ri = (log ++ rf ++ rW) ++ (ra ++ ri) by simp only [List.append_assoc],
        b1_getElem?_off _ _ _ _ (by simp only [List.length_append, hc])]
  · intro x q hx
    have h1 := hlog x q hx
    rw [show log ++ rf ++ rW ++ ra ++ ri = log ++ (rf ++ rW ++ ra ++ ri) by simp only [List.append_assoc],
      List.getElem?_append_left (List.getElem?_eq_some_iff.mp h1).1]
    exact h1

end Replay

/-! ## 3. The joint tower prover's twin -/

section Joint

variable {lr : LeafRule} {L : ℕ} (lo : LeafOC lr L)

/-- The joint prover's position information: the verifier re-run's bind and first-rung lists, the suffix's infos,
and the count where the re-run's fresh tail (the terminal absorb) starts. -/
abbrev JInfo := (List ℕ × List ℕ) × SInfo × ℕ

/-- **The tail of the joint twin**: the first joint rung re-asked, the suffix twin, then the joint verifier re-run
re-asking the bind, the first rung and the suffix. -/
def jointTailT (tags : Role → MTag) (C : JointCfg) (source : Committed) (claims : List SiteJ) (outer : Tr)
    (coins : TowerCoins) (cL : ℕ) (fr : LaterP) (w2 : Committed) (child : Tr) (ws : List Fp2) (JL : List ℕ)
    (c m1 m2 m5 : ℕ) : TOC (QB L) Dig (Option ((List UInt8 × Tr) × JInfo)) :=
  obindC (reaskL JL (firstJointOC lo tags C claims child ws source.oracle.root fr)) m5 fun b2 m7 =>
  obindC (proveSuffixT lo tags C.nttLog C.geo.later w2 b2 coins m2 cL m7) m7 fun sfx m8 =>
  obindC (jointVerifyXT lo tags C outer source.oracle.root claims (encodeJointTower fr sfx.1.1)
      ((List.range (m1 - c)).map (c + ·)) (fun _ => JL ++ (List.range (firstJB lo.bd C.geo.src)).map (m5 + ·))
      (fun _ => chainL sfx.2.1 (replayB lo.bd ⟨C.geo.later.w2, C.geo.later.w3⟩))
      (fun _ => chainL sfx.2.2.1 (replayB lo.bd ⟨C.geo.later.w3, C.geo.later.w4⟩))
      (fun _ => chainL sfx.2.2.2 (baseB lo.bd C.geo.later.w4))) m8 fun ending _ =>
    ret (some ((encodeJointTower fr sfx.1.1, ending),
      (((List.range (m1 - c)).map (c + ·), JL ++ (List.range (firstJB lo.bd C.geo.src)).map (m5 + ·)), sfx.2, m8)))

/-- **The joint tower prover's twin**: the bind, the fold, the W2 commitment, the absorb and the positions fresh; then
`jointTailT` with the first joint rung's list `jointList`. -/
def produceJointTowerT (tags : Role → MTag) (C : JointCfg) (source : Committed) (claims : List SiteJ) (outer : Tr)
    (coins : TowerCoins) (offS cL c : ℕ) : TOC (QB L) Dig (Option ((List UInt8 × Tr) × JInfo)) :=
  if (source.oracle.shape = C.geo.src ∧ C.geo.src.role = .joint ∧ claims ≠ []) then
  obindC (ofOC (bindJOC C.kJoint C.geo C.evalSites outer source.oracle.root claims)) c fun r m1 =>
  obindC (ret (claimBatch C.geo.src.rowVars C.geo.src.width true [(0, claims.map fun c => (c.terms, c.value))]
    r.2.2)) m1 fun tt _ =>
  obindC (ret (initialWeights C.geo.src tt.2)) m1 fun coeff _ =>
  obindC (maskedFoldT C.geo.src coeff source.source.data source.source.pads
    (source.source.u.take C.geo.src.maskWords) (jointStartOC r.2.1 tt.1) m1) m1 fun fs m2 =>
  obindC (ofOC (afterSwitchOC lo tags source C.geo.later.w2 fs.2 coins.firstSwitch)) m2 fun w2 m3 =>
  bindC (ofOC (jcAbOC fs.2.tr (ascii "joint-classifier-w2-root-before-source-columns") w2.oracle.root.toList)) m3
    fun t m4 =>
  obindC (ofOC (jcChIdxOC t C.geo.src.checks C.geo.src.domain)) m4 fun pr m5 =>
  obindC (ret (openAt source pr.1)) m5 fun columns _ =>
  jointTailT lo tags C source claims outer coins cL ⟨w2.oracle.root, fs.1, columns⟩ w2 r.2.1 r.2.2
    (jointList cL C.geo.src offS source.oracle.tree m1 m2 m3 m5 pr.1 columns) c m1 m2 m5
  else ret none

theorem fgt_jointTailT (tags : Role → MTag) (C : JointCfg) (source : Committed) (claims : List SiteJ) (outer : Tr)
    (coins : TowerCoins) (cL : ℕ) (fr : LaterP) (w2 : Committed) (child : Tr) (ws : List Fp2) (JL : List ℕ)
    (c m1 m2 m5 : ℕ) :
    fgt (Option.map Prod.fst) (jointTailT lo tags C source claims outer coins cL fr w2 child ws JL c m1 m2 m5) =
      obind (firstJointOC lo tags C claims child ws source.oracle.root fr) fun b2 =>
      obind (proveSuffixOC lo tags C.nttLog C.geo.later w2 b2 coins) fun sfx =>
      obind (jointVerifyXOC lo tags C outer source.oracle.root claims (encodeJointTower fr sfx.1)) fun ending =>
      .ret (some (encodeJointTower fr sfx.1, ending)) := by
  unfold jointTailT
  refine fgt_obindC_eq rfl _ m5 _ (toOC_reaskL _ _) fun b2 m7 => ?_
  refine fgt_obindC_fst rfl _ m7 _ (fgt_proveSuffixT lo _ _ _ _ _ _ m2 cL m7) fun sfx m8 => ?_
  exact fgt_obindC_eq rfl _ m8 _ (toOC_jointVerifyXT lo _ _ _ _ _ _ _ _ _ _ _) fun ending _ => rfl

/-- **The twin forgets to the joint tower prover**, with no premise. -/
theorem fgt_produceJointTowerT (tags : Role → MTag) (C : JointCfg) (source : Committed) (claims : List SiteJ)
    (outer : Tr) (coins : TowerCoins) (offS cL c : ℕ) :
    fgt (Option.map Prod.fst) (produceJointTowerT lo tags C source claims outer coins offS cL c) =
      produceJointTowerOC lo tags C source claims outer coins := by
  unfold produceJointTowerT produceJointTowerOC
  split_ifs
  · refine fgt_obindC_eq rfl _ c _ (toOC_ofOC _) fun r m1 => ?_
    refine fgt_obindC_eq rfl _ m1 _ rfl fun tt _ => ?_
    refine fgt_obindC_eq rfl _ m1 _ rfl fun coeff _ => ?_
    refine fgt_obindC_eq rfl _ m1 _ (toOC_maskedFoldT _ _ _ _ _ _ m1) fun fs m2 => ?_
    refine fgt_obindC_eq rfl _ m2 _ (toOC_ofOC _) fun w2 m3 => ?_
    refine fgt_bindC_ofOC _ m3 _ fun t m4 => ?_
    refine fgt_obindC_eq rfl _ m4 _ (toOC_ofOC _) fun pr m5 => ?_
    refine fgt_obindC_eq rfl _ m5 _ rfl fun columns _ => ?_
    exact fgt_jointTailT lo _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  · rfl

/-- **The joint twin's fresh-point count** is within the joint prover's budget on every oracle. -/
theorem rlog_produceJointTowerT_le (Gr : QB L → Dig) (tags : Role → MTag) (C : JointCfg) (source : Committed)
    (claims : List SiteJ) (outer : Tr) (coins : TowerCoins) (offS cL c : ℕ) :
    (rlog Gr (produceJointTowerT lo tags C source claims outer coins offS cL c)).length ≤ jointPB lo.bd C claims :=
  rlog_length_le_fgt Gr _ _ _ (fgt_produceJointTowerT lo tags C source claims outer coins offS cL c)
    (produceJointTowerOC_bounded lo tags C source claims outer coins)

/-- **The joint tail is honest** at a log `L5` (of length `m5`) holding the bind block from `c` and the W2 tree at
`m2`; given the first joint rung's list at `L5` and the wire round trip on the path taken. -/
theorem honest_jointTailT (Gr : QB L → Dig) (tags : Role → MTag) (C : JointCfg) (source : Committed)
    (claims : List SiteJ) (outer : Tr) (coins : TowerCoins) (cL N : ℕ) (fr : LaterP) (w2 : Committed)
    (r : Tr × Tr × List Fp2) (JL : List ℕ) (c m1 m2 m5 : ℕ) (L0 L5 : List (QB L)) (hL0 : L0.length = c)
    (hL5 : L5.length = m5)
    (hr : (bindJOC C.kJoint C.geo C.evalSites outer source.oracle.root claims).run Gr = some r)
    (hm1 : m1 = c + (rlog Gr (ofOC (bindJOC C.kJoint C.geo C.evalSites outer source.oracle.root claims))).length)
    (hpB : L0 ++ rlog Gr (ofOC (bindJOC C.kJoint C.geo C.evalSites outer source.oracle.root claims)) <+: L5)
    (hRep : ReaskOk Gr JL (firstJointOC lo tags C claims r.2.1 r.2.2 source.oracle.root fr) L5)
    (hdt : w2.oracle.tree = (treeOC lo (tags C.geo.later.w2.role) C.geo.later.w2 w2.oracle.rows w2.oracle.salts).run Gr)
    (hcL : ∀ i < C.geo.later.w2.domain,
      (OC.queries Gr (leafF lo (tags C.geo.later.w2.role) w2.oracle.rows w2.oracle.salts i)).length = cL)
    (hLC : LeafCnt lo Gr cL N) (hN3 : C.geo.later.w3.lanes ≤ N) (hN4 : C.geo.later.w4.lanes ≤ N)
    (hNM : (C.geo.later.w4.withRole .baseMask).lanes ≤ N) (h64 : 64 ≤ L)
    (hlogW : ∀ x q, (OC.queries Gr (treeOC lo (tags C.geo.later.w2.role) C.geo.later.w2 w2.oracle.rows
      w2.oracle.salts))[x]? = some q → L5[m2 + x]? = some q)
    (hDec : ∀ b2, (firstJointOC lo tags C claims r.2.1 r.2.2 source.oracle.root fr).run Gr = some b2 →
      ∀ tail, TailOk C.geo.later tail → decodeJoint C.geo (encodeJointTower fr tail) = some (fr, tail))
    (hw2 : fr.nextRoot = w2.oracle.root) :
    Honest Gr (jointTailT lo tags C source claims outer coins cL fr w2 r.2.1 r.2.2 JL c m1 m2 m5) L5 := by
  have hB : ReaskOk Gr ((List.range (m1 - c)).map (c + ·))
      (bindJOC C.kJoint C.geo C.evalSites outer source.oracle.root claims) L5 := by
    have h1 := reaskOk_fresh_block Gr (bindJOC C.kJoint C.geo C.evalSites outer source.oracle.root claims) L0 L5 c hL0
      (by rw [← rlog_ofOC]; exact hpB)
    rwa [hm1, rlog_ofOC, Nat.add_sub_cancel_left]
  unfold jointTailT
  rw [honest_obindC]
  refine ⟨honest_reaskL Gr _ _ _ hRep, fun b2 hb2 => ?_⟩
  rw [run_reaskL] at hb2
  set R := rlog Gr (reaskL JL (firstJointOC lo tags C claims r.2.1 r.2.2 source.oracle.root fr)) with hR
  have hHS := honest_proveSuffixT lo Gr tags C.nttLog C.geo.later w2 b2 coins m2 cL N (m5 + R.length) (L5 ++ R)
    (by rw [List.length_append, hL5]) hdt hcL hLC hN3 hN4 hNM h64 fun x q hx => b1_get_pfx (List.prefix_append _ _)
      (hlogW x q hx)
  have hF : ReaskOk Gr (JL ++ (List.range (firstJB lo.bd C.geo.src)).map (m5 + ·))
      (firstJointOC lo tags C claims r.2.1 r.2.2 source.oracle.root fr) (L5 ++ R) :=
    chainOk_of Gr JL _ L5 R [] (L5 ++ R) m5 m5 _ hL5 (reaskOk_mono Gr _ _ L5 _ hRep (List.prefix_append _ _))
      (by rw [hR, rlog_reaskL]; rfl) (by simp) (List.prefix_refl _)
  rw [honest_obindC]
  refine ⟨hHS, fun sfx hsfx => ?_⟩
  obtain ⟨hT, hc1, hc2, hc3⟩ := suffixT_tail lo Gr tags C.nttLog C.geo.later w2 b2 coins m2 cL (m5 + R.length) sfx
    (L5 ++ R) (by rw [List.length_append, hL5]) hHS hsfx _ (List.prefix_refl _)
  rw [honest_obindC]
  refine ⟨?_, fun _ _ => trivial⟩
  refine honest_jointVerifyXT lo Gr tags C outer _ claims _ _ _ _ _ _ _ fr sfx.1.1 (hDec b2 hb2 sfx.1.1 hT)
    (reaskOk_mono Gr _ _ L5 _ hB (b1_pfx_app _ (b1_pfx_app _ (List.prefix_refl _))))
    (fun r' hr' => ?_) (fun r' b2' hr' hb2' => ?_) (fun r' b2' b3 hr' hb2' hb3 => ?_)
    (fun r' b2' b3 b4 hr' hb2' hb3 hb4 => ?_)
  · obtain rfl : r = r' := Option.some.inj (hr.symm.trans hr')
    exact reaskOk_mono Gr _ _ _ _ hF (List.prefix_append _ _)
  · obtain rfl : r = r' := Option.some.inj (hr.symm.trans hr')
    obtain rfl : b2 = b2' := Option.some.inj (hb2.symm.trans hb2')
    rw [hw2]
    exact hc1
  · obtain rfl : r = r' := Option.some.inj (hr.symm.trans hr')
    obtain rfl : b2 = b2' := Option.some.inj (hb2.symm.trans hb2')
    rw [hw2] at hb3
    exact hc2 b3 hb3
  · obtain rfl : r = r' := Option.some.inj (hr.symm.trans hr')
    obtain rfl : b2 = b2' := Option.some.inj (hb2.symm.trans hb2')
    rw [hw2] at hb3
    exact hc3 b3 b4 hb3 hb4

/-- **The joint twin is honest** at every oracle, given the joint source tree committed earlier at `Gr` (stored
levels, row count, log at `offS`), the leaf count over at most `N` rows with every committed shape's row count at most
`N`, and the joint geometry's depths at most 64. -/
theorem honest_produceJointTowerT (Gr : QB L → Dig) (tags : Role → MTag) (C : JointCfg) (source : Committed)
    (claims : List SiteJ) (outer : Tr) (coins : TowerCoins) (offS cL N c : ℕ) (log : List (QB L))
    (hc : log.length = c)
    (hdS : source.oracle.tree =
      (treeOC lo (tags C.geo.src.role) C.geo.src source.oracle.rows source.oracle.salts).run Gr)
    (hrS : source.oracle.rows.length = C.geo.src.lanes)
    (hlogS : ∀ x q, (OC.queries Gr (treeOC lo (tags C.geo.src.role) C.geo.src source.oracle.rows
      source.oracle.salts))[x]? = some q → log[offS + x]? = some q)
    (hLC : LeafCnt lo Gr cL N) (hNS : C.geo.src.lanes ≤ N) (hN2 : C.geo.later.w2.lanes ≤ N)
    (hN3 : C.geo.later.w3.lanes ≤ N) (hN4 : C.geo.later.w4.lanes ≤ N)
    (hNM : (C.geo.later.w4.withRole .baseMask).lanes ≤ N) (h64 : 64 ≤ L)
    (hd : C.geo.src.codeLog ≤ 64 ∧ C.geo.later.w2.codeLog ≤ 64 ∧ C.geo.later.w3.codeLog ≤ 64 ∧
      C.geo.later.w4.codeLog ≤ 64) :
    Honest Gr (produceJointTowerT lo tags C source claims outer coins offS cL c) log := by
  have hcS := leafCnt_tree lo Gr cL N hLC (tags C.geo.src.role) C.geo.src source.oracle.rows source.oracle.salts
    (hrS ▸ hNS)
  unfold produceJointTowerT
  split_ifs with g1
  swap
  · trivial
  -- the bind (fresh)
  rw [honest_obindC]
  refine ⟨honest_ofOC Gr _ log, fun r hr => ?_⟩
  rw [run_ofOC] at hr
  -- the claim batch and the weights (pure)
  rw [honest_obindC]
  refine ⟨trivial, fun tt htt => ?_⟩
  rw [b1_run_ret] at htt
  rw [b1_rlog_ret, List.append_nil]
  obtain ⟨tgt, ts⟩ := tt
  dsimp only
  rw [honest_obindC]
  refine ⟨trivial, fun coeff _ => ?_⟩
  rw [b1_rlog_ret, List.append_nil]
  -- the fold (fresh, its re-read re-asked)
  rw [honest_obindC]
  refine ⟨honest_maskedFoldT Gr _ _ _ _ _ _ _ _ (by simp only [List.length_append, hc]), fun fs hfs => ?_⟩
  obtain ⟨fp, nx⟩ := fs
  obtain ⟨r0, words, s', h0, h1, hfp, hnx, hrl⟩ := maskedFoldT_some Gr _ _ _ _ _ _ _ fp nx hfs
  obtain ⟨eps, tr, hdr, hr0⟩ := jointStartOC_some Gr _ _ _ r0 h0
  subst hr0 hfp
  -- the W2 commitment (fresh)
  rw [honest_obindC]
  refine ⟨honest_ofOC Gr _ _, fun w2 hw2 => ?_⟩
  rw [run_ofOC] at hw2
  obtain ⟨hwq, hwt⟩ := afterSwitchOC_some lo Gr tags source C.geo.later.w2 nx coins.firstSwitch w2 hw2
  obtain ⟨hws, hwr⟩ := afterSwitchOC_rows lo Gr tags source C.geo.later.w2 nx coins.firstSwitch w2 hw2
  -- the absorb and the positions (fresh)
  rw [honest_bindC]
  refine ⟨honest_ofOC Gr _ _, ?_⟩
  rw [honest_obindC]
  refine ⟨honest_ofOC Gr _ _, fun pr hpr => ?_⟩
  simp only [run_ofOC] at hpr
  obtain ⟨pos, tP⟩ := pr
  -- the source columns (pure)
  rw [honest_obindC]
  refine ⟨trivial, fun columns hcols => ?_⟩
  rw [b1_run_ret] at hcols
  rw [b1_rlog_ret, List.append_nil]
  have hok := openAt_openOk source pos columns hcols
  rw [g1.1, hdS] at hok
  -- the rounds, without the coefficient list
  have hfe := foldRounds_eq_makeRounds Gr _ _ _ _ _ words s' h1
  obtain ⟨r2, hf2, hr2t, hq2⟩ := fold_noCoeff Gr words _ tr _ _ hfe.2
  have hq3 := hfe.1.symm.trans hq2.symm
  have hab : fjAb (L := L) (⟨w2.oracle.root, ⟨maskCubeSum C.geo.src.rowVars
      (source.source.u.take C.geo.src.maskWords), words⟩, columns⟩ : LaterP) r2 =
      jcAbOC nx.tr (ascii "joint-classifier-w2-root-before-source-columns") w2.oracle.root.toList := by
    unfold fjAb
    rw [hr2t, hnx]
  -- the tail
  exact honest_jointTailT lo Gr tags C source claims outer coins cL N
    ⟨w2.oracle.root, ⟨maskCubeSum C.geo.src.rowVars (source.source.u.take C.geo.src.maskWords), words⟩, columns⟩
    w2 r _ c _ _ _ log _ hc (by simp only [List.length_append, hc]) hr rfl
    (b1_pfx_app _ (b1_pfx_app _ (b1_pfx_app _ (b1_pfx_app _ (List.prefix_refl _)))))
    (by
      rw [hdS]
      exact jointReplay_reaskOk lo Gr tags C claims r.2.1 r.2.2 source.oracle.root
        ⟨w2.oracle.root, ⟨maskCubeSum C.geo.src.rowVars (source.source.u.take C.geo.src.maskWords), words⟩, columns⟩
        tgt ts htt eps tr hdr r2 hf2 pos tP (by rw [hab]; exact hpr) cL _ _ _ _ _ _
        (by simp only [List.length_append, hc])
        (by rw [hrl, jointStartOC_queries, hq3]; simp only [List.append_assoc]; try rfl)
        (by rw [hab]; simp only [rlog_ofOC, run_ofOC]) source.oracle.rows source.oracle.salts hcS h64 offS
        (fun x q hx => b1_get_pfx (b1_pfx_app _ (List.prefix_refl _)) (hlogS x q hx)) hok)
    hwt
    (leafCnt_tree lo Gr cL N hLC _ C.geo.later.w2 _ _ (hwr ▸ hN2)) hLC hN3 hN4 hNM h64
    (fun x q hx => by
      rw [← hwq, ← rlog_ofOC] at hx
      exact b1_get_pfx (b1_pfx_app _ (b1_pfx_app _ (List.prefix_refl _)))
        (by rw [b1_getElem?_off _ _ _ _ (by simp only [List.length_append, hc])]; exact hx))
    (fun b2 hb2 tail ht => decodeJoint_encode C.geo hd _ tail
      (laterOk_of_firstJointR lr _ tags C claims _ _ _ _ b2 (by rw [← firstJointOC_run lo]; exact hb2)) ht)
    rfl

end Joint

/-! ## 4. Fixture and failure fixture -/

section NonVac

theorem b1jt_list : jointList 0 QLTowerP.ncShpA 0 [] 0 1 2 4 [] [] = [0] ++ [2, 3] := rfl

/-- **Fixture**: a joint rung whose fold block is position `0`, whose W2 commitment is position `1` and whose
absorb-and-positions block is `2, 3` has a replay list fitting the re-asked part `[7, 9, 10]` of `[7, 8, 9, 10]`. -/
theorem b1jt_fits : ListOk (jointList 0 QLTowerP.ncShpA 0 [] 0 1 2 4 [] []) [7, 9, 10] [7, 8, 9, 10] := by
  rw [b1jt_list, show ([7, 9, 10] : List ℕ) = [7] ++ [9, 10] from rfl]
  exact listOk_append [0] [2, 3] [7] [9, 10] [7, 8, 9, 10] rfl (listOk_range 0 [7] _ (by decide))
    (listOk_range 2 [9, 10] _ (by decide))

/-- **Failure control**: the one block `0, 1, 2` (the W2 commitment inside the re-asked part) does not fit. -/
theorem b1jt_fails : ¬ ListOk [0, 1, 2] [7, 9, 10] [7, 8, 9, 10] := by
  intro h
  have := (h 1 (by decide) (by decide)).2
  revert this
  decide

/-- **Non-vacuity**: the joint replay list, with the W2 commitment between its two transcript blocks, fits the log;
the failure control: one contiguous block does not. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := List ℕ
  premises ps := ps = jointList 0 QLTowerP.ncShpA 0 [] 0 1 2 4 [] []
  honestAccepts ps := ListOk ps [7, 9, 10] [7, 8, 9, 10] ∧ ¬ ListOk [0, 1, 2] [7, 9, 10] [7, 8, 9, 10]

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨_, rfl, b1jt_fits, b1jt_fails⟩

end NonVac

end ZK60.Lib.SegmentRun.JPrivacy.B1Joint
