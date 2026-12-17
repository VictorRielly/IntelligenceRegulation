/-
Profile J v2 (D109), the reduction lane, the first rung, part 2: **the joint opening's first-rung verifier as oracle
computations, generic in the column authenticator** (the twins of `FirstJointJCov`'s `jcSrcColsOC`, `firstJointOC`,
`jfCheckV`, `jfCheckOC` and their run, bound, squeeze-count and chain lemmas, with `jcAuthOC` replaced by any
`au : TwRung.AuOC L` under an authenticator contract `CenAuSJ.AuContract au lr oq`).

* `jcSrcColStepR_eq`, **`jcSrcColsOCA`**, **`jcSrcColsOCA_run`** (its run is the rule's `srcColsR lr` loop, by the
  contract's `run_eq`), `jcSrcColsOCA_bounded` (the contract's `bounded`: `22` per column, v1's count);
* **`firstJointOCA`**, **`firstJointOCA_run`** (`= firstJointR lr`), `firstJointOCA_bounded` (`7500`, v1's);
* `sqCount_jcSrcColsOCA` (`0`, the contract's `noSq`), **`sqCount_firstJointOCA_le`** (`626`, v1's);
* `jfCheckVA`, `jfCheckVA_bounded` (`8700`), **`sqCount_jfCheckVA_le`** (`680`), `jfCheckOCA`, `jfCheckOCA_bounded`;
* **`jcSrcColsOCA_chain`**: an accepted column loop's log answers the oracle and holds every accepted column's Merkle
  queries `oq` (the contract's `openQs_mem`); `srcColsR_canon` (the accepted generators are canonical).

No premise beyond the contract (a structure of public facts, instantiated at S and at v1 in `CenAuSJ`). Every count
is v1's, so the first rung's constant is unchanged.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at S's authenticator the empty column loop accepts with no generator;
failure control: a column at the wrong position is refused.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.CenAuSJ
import ZK60Formal.Lib.SegmentRun.JTowerSound.FirstJointJCov
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.CenFjOCSJ

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Run
open ZK60.Exec.Link (merkleEncV sqDs idxOf)
open ZK60.B6b ZK60.B6b.TowerExec
open Code (MinDist MCA CAOn Close)
open ZK60.Circuit (GF gP)
open ZK60.Lib.SegmentRun
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.WireVerify (Layout PublicInstance)
open ZK60.Lib.SegmentRun.JHonest.OutWire (shield3bOutJointGeo)
open ZK60.Lib.SegmentRun.JHonest.InstalledProducer (attachmentCfg)
open ZK60.Lib.SegmentRun.JHonest.WideExec (projectSite projectWide projectWide_accept)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WireVerifyH (entryAt iEH)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RelInst (iR iB iI iBT iJT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SigAd (gIn adaptJT adaptJT_verify)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunPub (wireJointTowerPub)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (ChainEncF forestOC fLen)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SharpFS (NoCollL)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt (stepsF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF forestJ ldecF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Replay (jcNewOC jcNewOC_run jcNewOC_bounded)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SlotRep (jcSqOC jcAbOC jcSqOC_run jcAbOC_run jcSqOC_bounded jcAbOC_bounded)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermPrim (jcRetB jcRet_run jcOB_some jcHOC jcDrawFieldOC jcDrawFieldsOC
  jcFoldRoundsOC jcChIdxOC jcAuthOC jcHOC_run jcDrawFieldOC_run jcDrawFieldsOC_run
  jcFoldRoundsOC_run jcChIdxOC_run jcAuthOC_run jcHOC_bounded jcDrawFieldOC_bounded
  jcDrawFieldsOC_bounded jcFoldRoundsOC_bounded jcChIdxOC_bounded jcAuthOC_bounded)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermRung (jcOG_pos jcOG_neg jcDrawsOC jcDrawsOC_run jcDrawsOC_bounded)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermReplay (jcOGuard jcOBind jcOGuard_pos jcOGuard_neg jcOBind_run
  jcOBind_bounded jcChIdx_length jcMapM_length)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.First (jcFirstBatchW_eq jcBatTail jcChFp2OC)
open ZK60.Lib.SegmentRun.JTower
open ZK60.Lib.SegmentRun.JTowerSound.LaterWeights (eqP rowBits dotK encCo divK divK_eq prod_rowBits eqW_eqP
  dotK_generatorWeights dotK_maskTargetAdd)
open ZK60.Lib.SegmentRun.JTowerSound.LaterHw (wEps wPts wSc wPairs)
open ZK60.Lib.SegmentRun.JTowerSound.LaterJ (ljCol)
open ZK60.Lib.SegmentRun.JTowerSound.LaterXCol (xLat xLatU wXL wXL_of_auth XEv xEv_bound genTarget_folded_tab)
open ZK60.Lib.SegmentRun.JTowerSound.LaterW2Any (Vw2A)
open ZK60.Lib.SegmentRun.JTowerSound.LaterFamJ (absAny)
open ZK60.Lib.SegmentRun.JTowerSound.LaterRbrJ (neZero_gP)
open ZK60.Lib.SegmentRun.JTowerSound.FirstW (amtF dotK_firstW termAmt_toK)
open ZK60.Lib.SegmentRun.JTowerSound.FirstNext (tWt1 termWt nextVal_first)
open ZK60.Lib.SegmentRun.JTowerSound.TermTab (rawTerms batchCl firstBatch_termWt)
open ZK60.Lib.SegmentRun.JTowerSound.FirstJ (jfUw)
open ZK60.Lib.SegmentRun.JTowerSound.HrecvJ (xW2D)
open ZK60.Lib.SegmentRun.JTowerSound.FirstJointJ (sJ s2J hsJ_role hnJ hcJ hqJ hrowsJ hmwJ hu2J h64J hhJ hfitJ hn2J
  JointFirstBad W2GoodJ firstJoint_w2_recv hFirstJ_of_cover)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages (jcsEv jcsDyRead)
open ZK60.ProtocolClassify (RtInc RtPart ClsHdrW ClsStmt)
open ZK60.Lib.SegmentRun.JTowerSound.FirstJointJCov
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermPrim (jcAuthOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwRung (AuOC auLeaf)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CenAuSJ (OqF AuContract sqCount_au auContract_S)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule lrV2 authenticateR srcColsR firstJointR)
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (lrV2OC)
open scoped ENNReal
open Finset

/-! ## 1. The source columns, `firstJoint` and the check, at an authenticator -/

section OCA

variable {L : ℕ}

theorem jcSrcColStepR_eq (lr : LeafRule) (H : HIn → Dig) (tags : Role → MTag) (root : Dig) (point : List Fp2) (x : ℕ × Opened) :
    (do
      guard (x.1 = x.2.pos)
      guard (authenticateR lr H tags sJ root x.1 x.2.col = true)
      let fu ← srcCol ((List.range sJ.rows).map (eqW point)) sJ.rows x.2.col.words
      pure (x.1, fu.1, fu.2) : Option (ℕ × Fp2 × Fp2))
      = jcSrcColStep point x (authenticateR lr H tags sJ root x.1 x.2.col) := by
  unfold jcSrcColStep
  by_cases h1 : x.1 = x.2.pos
  · rw [jcOG_pos _ h1, ite_eq_left_of_eq_true _ _ (eq_true h1)]
    by_cases h2 : authenticateR lr H tags sJ root x.1 x.2.col = true
    · rw [jcOG_pos _ h2, ite_eq_left_of_eq_true _ _ (eq_true h2)]
      cases srcCol ((List.range sJ.rows).map (eqW point)) sJ.rows x.2.col.words <;> rfl
    · rw [jcOG_neg _ h2, ite_eq_right_of_eq_false _ _ (eq_false h2)]
  · rw [jcOG_neg _ h1, ite_eq_right_of_eq_false _ _ (eq_false h1)]

/-- `srcCols` as an oracle computation with all Merkle path queries asked. -/
def jcSrcColsOCA (au : AuOC L) (tags : Role → MTag) (root : Dig) (point : List Fp2) :
    List (ℕ × Opened) → OC (QB L) Dig (Option (List (ℕ × Fp2 × Fp2)))
  | [] => .ret (some [])
  | x :: xs =>
    (au tags sJ root x.1 x.2.col).bind fun ok =>
      match jcSrcColStep point x ok with
      | none => .ret none
      | some y => (jcSrcColsOCA au tags root point xs).bind fun r => .ret (r.map (y :: ·))

theorem jcSrcColsOCA_run {au : AuOC L} {lr : LeafRule} {oq : OqF L} (ac : AuContract au lr oq) (G : QB L → Dig) (tags : Role → MTag) (root : Dig) (point : List Fp2) :
    ∀ (xs : List (ℕ × Opened)),
      (jcSrcColsOCA au tags root point xs).run G
        = xs.mapM fun x => do
            guard (x.1 = x.2.pos)
            guard (authenticateR lr (liftH G) tags sJ root x.1 x.2.col = true)
            let fu ← srcCol ((List.range sJ.rows).map (eqW point)) sJ.rows x.2.col.words
            pure (x.1, fu.1, fu.2)
  | [] => rfl
  | x :: xs => by
    rw [List.mapM_cons, jcSrcColStepR_eq lr, jcSrcColsOCA, OC.run_bind, ac.run_eq]
    cases jcSrcColStep point x (authenticateR lr (liftH G) tags sJ root x.1 x.2.col) with
    | none => rfl
    | some y =>
      rw [jcOB_some, OC.run_bind, jcSrcColsOCA_run ac G tags root point xs, jcRet_run]
      cases xs.mapM (fun x => do
        guard (x.1 = x.2.pos)
        guard (authenticateR lr (liftH G) tags sJ root x.1 x.2.col = true)
        let fu ← srcCol ((List.range sJ.rows).map (eqW point)) sJ.rows x.2.col.words
        pure (x.1, fu.1, fu.2)) <;> rfl

theorem jcSrcColsOCA_bounded {au : AuOC L} {lr : LeafRule} {oq : OqF L} (ac : AuContract au lr oq) (tags : Role → MTag) (root : Dig) (point : List Fp2) :
    ∀ (xs : List (ℕ × Opened)), (jcSrcColsOCA au tags root point xs).Bounded (22 * xs.length)
  | [] => trivial
  | x :: xs => by
    refine OC.Bounded.mono (q := (2 + sJ.codeLog) + 22 * xs.length) ?_ (by rw [hsJ_codeLog, List.length_cons]; omega)
    refine OC.Bounded.bind (ac.bounded tags sJ root x.1 x.2.col) fun ok => ?_
    cases jcSrcColStep point x ok with
    | none => exact trivial
    | some y => exact OC.Bounded.mono (OC.Bounded.bind (jcSrcColsOCA_bounded ac tags root point xs) fun _ => jcRetB _) (by omega)

/-- **`firstJoint` as an oracle computation** (guarded on `fr.cols.length ≤ sJ.checks` for a uniform query bound
`7500`). -/
def firstJointOCA (au : AuOC L) (tags : Role → MTag) (C : JointCfg) (sites : List SiteJ) (child : Tr) (ws : List Fp2)
    (root : Dig) (fr : LaterP) : OC (QB L) Dig (Option Batch) :=
  jcOGuard (fr.cols.length ≤ sJ.checks) <|
  jcOGuard (sites ≠ []) <|
  match claimBatch sJ.rowVars sJ.width true [(0, sites.map fun c => (c.terms, c.value))] ws with
  | none => .ret none
  | some (tgt, ts) =>
    jcOGuard (fr.fold.rounds.length = sJ.rowVars) <|
    jcOGuard (canon fr.fold.maskSum = true) <|
    (jOpsOC child [.absorb (ascii "joint-classifier-fold-target") ([tgt].flatMap Fp2.toBytes),
      .absorb (ascii "joint-classifier-fold-mask-sum") ([fr.fold.maskSum].flatMap Fp2.toBytes)]).bind fun t0 =>
    jcOBind (jcDrawFieldOC t0 true) fun r1 =>
    jcOBind (jcFoldRoundsOC fr.fold.rounds [] (fr.fold.maskSum.add (r1.1.mul tgt)) r1.2 []) fun r2 =>
    (jcAbOC r2.2.2.1 (ascii "joint-classifier-w2-root-before-source-columns") fr.nextRoot.toList).bind fun t3 =>
    jcOBind (jcChIdxOC t3 sJ.checks sJ.domain) fun r3 =>
    jcOGuard (r3.1.length = fr.cols.length) <|
    jcOBind (jcSrcColsOCA au tags root r2.1 (r3.1.zip fr.cols)) fun gens =>
    jcOGuard (gens.length ≤ sJ.checks) <|
    (jOpsOC r3.2 (jointT3Ops r2.2.1 gens)).bind fun t4 =>
    jcOBind (jcDrawsOC t4 (ascii "joint-classifier-w2-bat-weights") r2.2.1 gens true) fun r5 =>
    .ret (jcBatTail C.nttLog sJ sJ.maskWords s2J r1.1 r2.1 ts true r5)

theorem firstJointOCA_run {au : AuOC L} {lr : LeafRule} {oq : OqF L} (ac : AuContract au lr oq) (G : QB L → Dig) (tags : Role → MTag) (C : JointCfg) (sites : List SiteJ)
    (child : Tr) (ws : List Fp2) (root : Dig) (fr : LaterP)
    (hcol : fr.cols.length ≤ sJ.checks ∧ C.geo = shield3bOutJointGeo) :
    (firstJointOCA au tags C sites child ws root fr).run G
      = firstJointR lr (liftH G) tags C sites child ws root fr := by
  unfold firstJointOCA firstJointR
  rw [jcOGuard_pos _ hcol.1, hcol.2]
  change (jcOGuard (sites ≠ []) _).run G = _
  by_cases hne : sites ≠ []
  swap
  · rw [jcOGuard_neg _ hne, jcOG_neg _ hne]; rfl
  rw [jcOGuard_pos _ hne, jcOG_pos _ hne]
  dsimp only
  cases hcb : claimBatch sJ.rowVars sJ.width true [(0, sites.map fun c => (c.terms, c.value))] ws with
  | none => rfl
  | some p =>
    obtain ⟨tgt, ts⟩ := p
    dsimp only
    rw [jcOB_some]
    dsimp only
    by_cases hrd : fr.fold.rounds.length = sJ.rowVars
    swap
    · rw [jcOGuard_neg _ hrd, jcOG_neg _ hrd]; rfl
    rw [jcOGuard_pos _ hrd, jcOG_pos _ hrd]
    by_cases hms : canon fr.fold.maskSum = true
    swap
    · rw [jcOGuard_neg _ hms, jcOG_neg _ hms]; rfl
    rw [jcOGuard_pos _ hms, jcOG_pos _ hms, OC.run_bind, jOpsOC_run]
    have ht0 : runOps (liftH G) child
        [.absorb (ascii "joint-classifier-fold-target") ([tgt].flatMap Fp2.toBytes),
         .absorb (ascii "joint-classifier-fold-mask-sum") ([fr.fold.maskSum].flatMap Fp2.toBytes)]
        = (child.absorbFp2 (liftH G) (ascii "joint-classifier-fold-target") [tgt]).absorbFp2 (liftH G)
            (ascii "joint-classifier-fold-mask-sum") [fr.fold.maskSum] := by
      simp [runOps, Tr.absorbFp2]
    rw [ht0]
    simp only [jcOBind, OC.run_bind, jcDrawFieldOC_run]
    cases drawField (liftH G) ((child.absorbFp2 (liftH G) (ascii "joint-classifier-fold-target") [tgt]).absorbFp2
        (liftH G) (ascii "joint-classifier-fold-mask-sum") [fr.fold.maskSum]) true with
    | none => rfl
    | some r1 =>
      obtain ⟨eps, t1⟩ := r1
      rw [jcOB_some, OC.run_bind, jcFoldRoundsOC_run]
      cases foldRounds (liftH G) fr.fold.rounds [] (fr.fold.maskSum.add (eps.mul tgt)) t1 [] with
      | none => rfl
      | some r2 =>
        obtain ⟨point, ptarget, t2, c'⟩ := r2
        rw [jcOB_some, OC.run_bind, jcAbOC_run, OC.run_bind, jcChIdxOC_run]
        cases Tr.challengeIndices (liftH G) (t2.absorb (liftH G)
            (ascii "joint-classifier-w2-root-before-source-columns") fr.nextRoot.toList) sJ.checks sJ.domain with
        | none => rfl
        | some r3 =>
          obtain ⟨pos, t3⟩ := r3
          dsimp only
          rw [jcOB_some]
          by_cases hpos : pos.length = fr.cols.length
          swap
          · rw [jcOGuard_neg _ hpos, jcOG_neg _ hpos]; rfl
          rw [jcOGuard_pos _ hpos, jcOG_pos _ hpos, OC.run_bind, jcSrcColsOCA_run ac]
          have hsc : (pos.zip fr.cols).mapM (fun x => do
              guard (x.1 = x.2.pos)
              guard (authenticateR lr (liftH G) tags sJ root x.1 x.2.col = true)
              let fu ← srcCol ((List.range sJ.rows).map (eqW point)) sJ.rows x.2.col.words
              pure (x.1, fu.1, fu.2))
              = srcColsR lr (liftH G) tags sJ root point pos fr.cols := rfl
          rw [hsc]
          cases hg : srcColsR lr (liftH G) tags sJ root point pos fr.cols with
          | none => rfl
          | some gens =>
            dsimp only
            have hgl : gens.length ≤ sJ.checks := by
              unfold srcColsR at hg
              have hlen := List.mapM_some_length hg
              rw [List.length_zip, hpos, Nat.min_self] at hlen
              omega
            rw [jcOB_some, jcOGuard_pos _ hgl, OC.run_bind, jOpsOC_run, ← jointT3_ops, OC.run_bind,
              jcDrawsOC_run, jcFirstBatchW_eq]
            cases draws (liftH G) (jointT3 (liftH G) t3 ptarget gens) (ascii "joint-classifier-w2-bat-weights")
                ptarget gens true with
            | none => rfl
            | some r5 => rfl
    where
      List.mapM_some_length {α β : Type} {f : α → Option β} :
          ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys → ys.length = xs.length
        | [], [], _ => rfl
        | [], _ :: _, h => by simp at h
        | x :: xs, ys, h => by
          rw [List.mapM_cons] at h
          cases hx : f x with
          | none => simp [hx] at h
          | some y =>
            simp only [hx, bind, Option.bind] at h
            cases hxs : xs.mapM f with
            | none => simp [hxs] at h
            | some ys' =>
              simp only [hxs, pure, Option.some.injEq] at h
              subst h
              simp [List.mapM_some_length hxs]

theorem firstJointOCA_bounded {au : AuOC L} {lr : LeafRule} {oq : OqF L} (ac : AuContract au lr oq) (tags : Role → MTag) (C : JointCfg) (sites : List SiteJ) (child : Tr)
    (ws : List Fp2) (root : Dig) (fr : LaterP) :
    (firstJointOCA au tags C sites child ws root fr).Bounded 7500 := by
  unfold firstJointOCA
  by_cases hcol : fr.cols.length ≤ sJ.checks
  · rw [jcOGuard_pos _ hcol]
    by_cases hne : sites ≠ []
    · rw [jcOGuard_pos _ hne]
      cases claimBatch sJ.rowVars sJ.width true [(0, sites.map fun c => (c.terms, c.value))] ws with
      | none => exact trivial
      | some p =>
        obtain ⟨tgt, ts⟩ := p
        dsimp only
        by_cases hrd : fr.fold.rounds.length = sJ.rowVars
        · rw [jcOGuard_pos _ hrd]
          by_cases hms : canon fr.fold.maskSum = true
          · rw [jcOGuard_pos _ hms]
            refine OC.Bounded.mono (q := 2 + (1 + (2 * 5 + (1 + (275 + (22 * 275 + (1 + 2 * 275 + (2 + 2 * 275))))))))
              ?_ (by omega)
            refine OC.Bounded.bind (jOpsOC_bounded _ _ 2 (by simp)) fun t0 => ?_
            refine OC.Bounded.bind (jcDrawFieldOC_bounded t0 true) fun r1 => ?_
            rcases r1 with _ | ⟨eps, t1⟩
            · exact trivial
            · refine OC.Bounded.bind (OC.Bounded.mono (jcFoldRoundsOC_bounded fr.fold.rounds [] _ t1 [])
                (by rw [hrd, hsJ_rowVars])) fun r2 => ?_
              rcases r2 with _ | ⟨point, ptarget, t2, c'⟩
              · exact trivial
              · refine OC.Bounded.bind (jcAbOC_bounded _ _ _) fun t3 => ?_
                refine OC.Bounded.bind (OC.Bounded.mono (jcChIdxOC_bounded t3 sJ.checks sJ.domain)
                    (by rw [hsJ_checks])) fun r3 => ?_
                rcases r3 with _ | ⟨pos, t3'⟩
                · exact trivial
                · dsimp only
                  by_cases hpos : pos.length = fr.cols.length
                  · rw [jcOGuard_pos _ hpos]
                    refine OC.Bounded.bind (OC.Bounded.mono (jcSrcColsOCA_bounded ac tags root point (pos.zip fr.cols))
                        (by rw [List.length_zip, hpos, Nat.min_self]; exact Nat.mul_le_mul_left _ hcol)) fun gens => ?_
                    rcases gens with _ | gens
                    · exact trivial
                    · dsimp only
                      by_cases hgl : gens.length ≤ sJ.checks
                      · rw [jcOGuard_pos _ hgl]
                        exact OC.Bounded.mono
                          (OC.Bounded.bind (jOpsOC_bounded _ _ (1 + 2 * gens.length) (by rw [jointT3Ops_length]))
                            fun t4 => jcOBind_bounded (jcDrawsOC_bounded t4 _ _ gens true) fun _ => jcRetB (L := L) _)
                          (by have h275 : gens.length ≤ 275 := hsJ_checks ▸ hgl; omega)
                      · rw [jcOGuard_neg _ hgl]; exact trivial
                  · rw [jcOGuard_neg _ hpos]; exact trivial
          · rw [jcOGuard_neg _ hms]; exact trivial
        · rw [jcOGuard_neg _ hrd]; exact trivial
    · rw [jcOGuard_neg _ hne]; exact trivial
  · rw [jcOGuard_neg _ hcol]; exact trivial

theorem sqCount_jcSrcColsOCA {L : ℕ} {au : AuOC L} {lr : LeafRule} {oq : OqF L} (ac : AuContract au lr oq) {ι : Type} (C : ChainEncF ι (ItF R_J Ks_J L) (QB L) Dig)
    (G : QB L → Dig) (hC : ∀ q, C.ldec q = ldecF R_J Ks_J L q)
    (tags : Role → MTag) (root : Dig) (point : List Fp2) :
    ∀ xs : List (ℕ × Opened),
      sqCount C ((jcSrcColsOCA au tags root point xs).runLog G).2 = 0
  | [] => rfl
  | x :: xs => by
    rw [jcSrcColsOCA, OC.runLog_bind, sqCount_append, sqCount_au ac C G hC tags sJ root x.1 x.2.col, zero_add]
    cases jcSrcColStep point x ((au tags sJ root x.1 x.2.col).run G) with
    | none => rfl
    | some y =>
      rw [OC.runLog_bind, sqCount_append, sqCount_jcSrcColsOCA ac C G hC tags root point xs]
      simp [OC.runLog, sqCount]

theorem sqCount_firstJointOCA_le {L : ℕ} {au : AuOC L} {lr : LeafRule} {oq : OqF L} (ac : AuContract au lr oq) {ι : Type} (C : ChainEncF ι (ItF R_J Ks_J L) (QB L) Dig)
    (G : QB L → Dig) (hC : ∀ q, C.ldec q = ldecF R_J Ks_J L q)
    (hC_link : ∀ d it, (C.link d it).1 = it.1.1.nkey ∧ (C.link d it).2.1 = NIt.nbytes d it.1.1)
    (hL106 : 106 ≤ L) (tags : Role → MTag) (cfg : JointCfg) (sites : List SiteJ) (child : Tr) (ws : List Fp2)
    (root : Dig) (fr : LaterP) :
    sqCount C ((firstJointOCA au tags cfg sites child ws root fr).runLog G).2 ≤ 626 := by
  have hL48 : 48 ≤ L := by omega
  have hL80 : 80 ≤ L := by omega
  have hL101 : 101 ≤ L := by omega
  have hsJc : sJ.checks = 275 := rfl
  unfold firstJointOCA
  by_cases hcol : fr.cols.length ≤ sJ.checks
  · rw [jcOGuard_pos _ hcol]
    by_cases hne : sites ≠ []
    · rw [jcOGuard_pos _ hne]
      cases claimBatch sJ.rowVars sJ.width true [(0, sites.map fun c => (c.terms, c.value))] ws with
      | none => simp [OC.runLog, sqCount]
      | some p =>
        obtain ⟨tgt, ts⟩ := p
        dsimp only
        by_cases hrd : fr.fold.rounds.length = sJ.rowVars
        · rw [jcOGuard_pos _ hrd]
          by_cases hms : canon fr.fold.maskSum = true
          · rw [jcOGuard_pos _ hms, OC.runLog_bind, sqCount_append]
            have h0 : sqCount C ((jOpsOC (L := L) child
                [.absorb (ascii "joint-classifier-fold-target") ([tgt].flatMap Fp2.toBytes),
                 .absorb (ascii "joint-classifier-fold-mask-sum") ([fr.fold.maskSum].flatMap Fp2.toBytes)]).runLog G).2 = 0 :=
              Nat.le_zero.mp (le_trans (sqCount_jOpsOC_le C G hC _ child) (by simp))
            rw [h0, zero_add]
            unfold jcOBind
            rw [OC.runLog_bind, sqCount_append]
            have h1 := (jcDrawFieldOC_chainSeg C G hC_link hL48 ((jOpsOC child
                [.absorb (ascii "joint-classifier-fold-target") ([tgt].flatMap Fp2.toBytes),
                 .absorb (ascii "joint-classifier-fold-mask-sum") ([fr.fold.maskSum].flatMap Fp2.toBytes)]).run G) true).2
            cases h1r : (jcDrawFieldOC (L := L) _ true).run G with
            | none => simp only [OC.runLog, sqCount_nil, add_zero]; omega
            | some r1 =>
              rw [OC.runLog_bind, sqCount_append]
              have h2 := sqCount_jcFoldRoundsOC C G hC_link hL101 fr.fold.rounds [] (fr.fold.maskSum.add (r1.1.mul tgt)) r1.2 []
              have hfr_len : fr.fold.rounds.length = 5 := hrd.trans (by rfl)
              cases h2r' : (jcFoldRoundsOC (L := L) fr.fold.rounds [] (fr.fold.maskSum.add (r1.1.mul tgt)) r1.2 []).run G with
              | none => simp only [OC.runLog, sqCount_nil, add_zero]; omega
              | some r2 =>
                rw [OC.runLog_bind, sqCount_append]
                have hab_eq : jcAbOC (L := L) r2.2.2.1
                    (ascii "joint-classifier-w2-root-before-source-columns") fr.nextRoot.toList =
                    jOpsOC (L := L) r2.2.2.1
                      [.absorb (ascii "joint-classifier-w2-root-before-source-columns") fr.nextRoot.toList] := by
                  unfold jcAbOC
                  by_cases hll : (absorbMsg r2.2.2.1.state
                      (ascii "joint-classifier-w2-root-before-source-columns") fr.nextRoot.toList).length ≤ L
                  · simp [ZK60.J.Run.jOpsOC, dif_pos hll]
                  · simp [ZK60.J.Run.jOpsOC, dif_neg hll]
                have h3 : sqCount C ((jcAbOC (L := L) r2.2.2.1
                    (ascii "joint-classifier-w2-root-before-source-columns") fr.nextRoot.toList).runLog G).2 = 0 := by
                  rw [hab_eq]
                  refine Nat.le_zero.mp (le_trans (sqCount_jOpsOC_le C G hC [.absorb _ _] _) (by simp))
                rw [h3, zero_add, OC.runLog_bind, sqCount_append]
                have h4 := sqCount_jcChIdxOC_le C G hL48
                  ((jcAbOC (L := L) r2.2.2.1 (ascii "joint-classifier-w2-root-before-source-columns")
                    fr.nextRoot.toList).run G) sJ.checks sJ.domain
                cases h4r : (jcChIdxOC (L := L) ((jcAbOC r2.2.2.1 (ascii "joint-classifier-w2-root-before-source-columns")
                    fr.nextRoot.toList).run G) sJ.checks sJ.domain).run G with
                | none => simp only [OC.runLog, sqCount_nil, add_zero]; omega
                | some r3 =>
                  dsimp only
                  by_cases hpos : r3.1.length = fr.cols.length
                  · rw [jcOGuard_pos _ hpos, OC.runLog_bind, sqCount_append,
                      sqCount_jcSrcColsOCA ac C G hC tags root r2.1 (r3.1.zip fr.cols), zero_add]
                    cases h5r : (jcSrcColsOCA au tags root r2.1 (r3.1.zip fr.cols)).run G with
                    | none => simp only [OC.runLog, sqCount_nil, add_zero]; omega
                    | some gens =>
                      dsimp only
                      by_cases hgl : gens.length ≤ sJ.checks
                      · rw [jcOGuard_pos _ hgl, OC.runLog_bind, sqCount_append]
                        have h6 : sqCount C ((jOpsOC (L := L) r3.2 (jointT3Ops r2.2.1 gens)).runLog G).2 = 0 := by
                          refine Nat.le_zero.mp (le_trans (sqCount_jOpsOC_le C G hC _ r3.2) (le_of_eq ?_))
                          rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
                          intro o ho
                          rcases List.mem_cons.mp ho with rfl | ho'
                          · exact Bool.false_ne_true
                          · rcases List.mem_flatMap.mp ho' with ⟨g, _, hgo⟩
                            rcases List.mem_cons.mp hgo with rfl | hgo'
                            · exact Bool.false_ne_true
                            · rcases List.mem_singleton.mp hgo' with rfl; exact Bool.false_ne_true
                        rw [h6, zero_add, OC.runLog_bind, sqCount_append]
                        have hl_bd : (ascii "joint-classifier-w2-bat-weights").length < 2 ^ 64 ∧
                            48 + (ascii "joint-classifier-w2-bat-weights").length + 27 ≤ L := by
                          have hl31 : (ascii "joint-classifier-w2-bat-weights").length = 31 := by decide +kernel
                          omega
                        have h7 := sqCount_jcDrawsOC C G hC_link hL80
                          ((jOpsOC r3.2 (jointT3Ops r2.2.1 gens)).run G)
                          (ascii "joint-classifier-w2-bat-weights") hl_bd r2.2.1 gens true
                        have h7' : sqCount C ((jcDrawsOC (L := L) ((jOpsOC r3.2 (jointT3Ops r2.2.1 gens)).run G)
                            (ascii "joint-classifier-w2-bat-weights") r2.2.1 gens true).runLog G).2 ≤ 551 := by
                          omega
                        cases (jcDrawsOC (L := L) ((jOpsOC r3.2 (jointT3Ops r2.2.1 gens)).run G)
                            (ascii "joint-classifier-w2-bat-weights") r2.2.1 gens true).run G <;>
                          simp only [OC.runLog, sqCount_nil, add_zero] <;> omega
                      · rw [jcOGuard_neg _ hgl]; simp only [OC.runLog, sqCount_nil, add_zero]; omega
                  · rw [jcOGuard_neg _ hpos]; simp only [OC.runLog, sqCount_nil, add_zero]; omega
          · rw [jcOGuard_neg _ hms]; simp [OC.runLog, sqCount]
        · rw [jcOGuard_neg _ hrd]; simp [OC.runLog, sqCount]
    · rw [jcOGuard_neg _ hne]; simp [OC.runLog, sqCount]
  · rw [jcOGuard_neg _ hcol]; simp [OC.runLog, sqCount]

/-- Concrete verification computation running `bindJointOC` then `firstJointOCA` on the output of `PreOC`. -/
def jfCheckVA {L : ℕ} (au : AuOC L) (tags : Role → MTag) (kJoint : Dig) (nttLog : ℕ) :
    Option (Tr × Dig × List SiteJ × LaterP) → OC (QB L) Dig (Option Batch)
  | none => .ret none
  | some (tr2, root, wc, fr) =>
    (bindJointOC kJoint shield3bOutJointGeo 54 tr2 root wc).bind fun r =>
      match r with
      | none => .ret none
      | some (_, child, ws) =>
        firstJointOCA au tags (attachmentCfg kJoint nttLog) wc child ws root fr

theorem jfCheckVA_bounded {L : ℕ} {au : AuOC L} {lr : LeafRule} {oq : OqF L} (ac : AuContract au lr oq) (tags : Role → MTag) (kJoint : Dig) (nttLog : ℕ)
    (res : Option (Tr × Dig × List SiteJ × LaterP)) :
    (jfCheckVA au tags kJoint nttLog res).Bounded 8700 := by
  cases res with
  | none => exact trivial
  | some p =>
    rcases p with ⟨tr2, root, wc, fr⟩
    refine OC.Bounded.mono (q := 1200 + 7500) ?_ (by omega)
    refine OC.Bounded.bind (bindJointOC_bounded kJoint shield3bOutJointGeo 54 tr2 root wc) fun r => ?_
    cases r with
    | none => exact trivial
    | some r' => exact firstJointOCA_bounded ac tags (attachmentCfg kJoint nttLog) wc r'.2.1 r'.2.2 root fr

theorem sqCount_jfCheckVA_le {L : ℕ} {au : AuOC L} {lr : LeafRule} {oq : OqF L} (ac : AuContract au lr oq) {ι : Type} (C : ChainEncF ι (ItF R_J Ks_J L) (QB L) Dig)
    (G : QB L → Dig) (hC : ∀ q, C.ldec q = ldecF R_J Ks_J L q)
    (hC_link : ∀ d it, (C.link d it).1 = it.1.1.nkey ∧ (C.link d it).2.1 = NIt.nbytes d it.1.1)
    (hL106 : 106 ≤ L) (tags : Role → MTag) (kJoint : Dig) (nttLog : ℕ)
    (res : Option (Tr × Dig × List SiteJ × LaterP)) :
    sqCount C ((jfCheckVA au tags kJoint nttLog res).runLog G).2 ≤ 680 := by
  cases res with
  | none => simp [jfCheckVA, OC.runLog, sqCount]
  | some p =>
    rcases p with ⟨tr2, root, wc, fr⟩
    simp only [jfCheckVA, OC.runLog_bind, sqCount_append]
    have h1 := sqCount_bindJointOC_le C G hC hC_link (by omega) kJoint shield3bOutJointGeo 54 tr2 root wc
    cases hbr : (bindJointOC kJoint shield3bOutJointGeo 54 tr2 root wc).run G with
    | none => simp only [OC.runLog, sqCount_nil, add_zero]; omega
    | some r =>
      rcases r with ⟨fst, child, ws⟩
      have h2 := sqCount_firstJointOCA_le ac C G hC hC_link hL106 tags (attachmentCfg kJoint nttLog) wc child ws root fr
      dsimp only
      omega

/-- Combined oracle computation `Adv >>= PreOC >>= jfCheckVA`. -/
def jfCheckOCA {L : ℕ} (au : AuOC L) (Adv : OC (QB L) Dig (List (List UInt8)))
    (PreOC : List (List UInt8) → OC (QB L) Dig (Option (Tr × Dig × List SiteJ × LaterP)))
    (tags : Role → MTag) (kJoint : Dig) (nttLog : ℕ) : OC (QB L) Dig (Option Batch) :=
  (Adv.bind PreOC).bind (jfCheckVA au tags kJoint nttLog)

theorem jfCheckOCA_bounded {L : ℕ} {au : AuOC L} {lr : LeafRule} {oq : OqF L} (ac : AuContract au lr oq) (Adv : OC (QB L) Dig (List (List UInt8))) (qa : ℕ) (hAdv : Adv.Bounded qa)
    (PreOC : List (List UInt8) → OC (QB L) Dig (Option (Tr × Dig × List SiteJ × LaterP)))
    (qPre : ℕ) (hPre : ∀ segs, (PreOC segs).Bounded qPre)
    (tags : Role → MTag) (kJoint : Dig) (nttLog : ℕ) :
    (jfCheckOCA au Adv PreOC tags kJoint nttLog).Bounded (qa + qPre + 8700) := by
  unfold jfCheckOCA
  exact OC.Bounded.bind (OC.Bounded.bind hAdv hPre) (fun res => jfCheckVA_bounded ac tags kJoint nttLog res)

theorem jcSrcColsOCA_chain {L : ℕ} {au : AuOC L} {lr : LeafRule} {oq : OqF L} (ac : AuContract au lr oq) (G : QB L → Dig)
    (tags : Role → MTag) (root : Dig) (point : List Fp2) :
    ∀ (xs : List (ℕ × Opened)) (gens : List (ℕ × Fp2 × Fp2)),
      (xs.mapM fun x => do
        guard (x.1 = x.2.pos)
        guard (authenticateR lr (liftH G) tags sJ root x.1 x.2.col = true)
        let fu ← srcCol ((List.range sJ.rows).map (eqW point)) sJ.rows x.2.col.words
        pure (x.1, fu.1, fu.2)) = some gens →
      gens.length = xs.length ∧
      (∀ e ∈ ((jcSrcColsOCA au tags root point xs).runLog G).2, e.2 = G e.1) ∧
      (∀ o ∈ xs.map Prod.snd, ∀ v ∈ oq tags G sJ o.pos o.col,
          v ∈ ((jcSrcColsOCA au tags root point xs).runLog G).2.map Prod.fst) := by
  intro xs
  induction xs with
  | nil =>
    intro gens h
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    simp only [jcSrcColsOCA, OC.runLog, List.length_nil, List.not_mem_nil, IsEmpty.forall_iff,
      List.map_nil, implies_true, and_self]
  | cons x xs ih =>
    intro gens h
    rw [List.mapM_cons] at h
    have hstep_eq : (do
        guard (x.1 = x.2.pos)
        guard (authenticateR lr (liftH G) tags sJ root x.1 x.2.col = true)
        let fu ← srcCol ((List.range sJ.rows).map (eqW point)) sJ.rows x.2.col.words
        pure (x.1, fu.1, fu.2)) =
        jcSrcColStep point x (authenticateR lr (liftH G) tags sJ root x.1 x.2.col) :=
      jcSrcColStepR_eq lr (liftH G) tags root point x
    cases hst : jcSrcColStep point x (authenticateR lr (liftH G) tags sJ root x.1 x.2.col) with
    | none => rw [hstep_eq] at h; simp [hst] at h
    | some y =>
      have hauth : authenticateR lr (liftH G) tags sJ root x.1 x.2.col = true := by
        unfold jcSrcColStep at hst
        by_cases h1 : x.1 = x.2.pos
        · rw [if_pos h1] at hst
          by_cases h2 : authenticateR lr (liftH G) tags sJ root x.1 x.2.col = true
          · exact h2
          · rw [if_neg h2] at hst; cases hst
        · rw [if_neg h1] at hst; cases hst
      have hxpos : x.1 = x.2.pos := by
        unfold jcSrcColStep at hst
        by_cases h1 : x.1 = x.2.pos
        · exact h1
        · rw [if_neg h1] at hst; cases hst
      rw [hstep_eq, hst] at h
      change (do
          let ys ← xs.mapM (fun x => do
            guard (x.1 = x.2.pos)
            guard (authenticateR lr (liftH G) tags sJ root x.1 x.2.col = true)
            let fu ← srcCol ((List.range sJ.rows).map (eqW point)) sJ.rows x.2.col.words
            pure (x.1, fu.1, fu.2))
          pure (y :: ys)) = some gens at h
      cases htl : xs.mapM (fun x => do
          guard (x.1 = x.2.pos)
          guard (authenticateR lr (liftH G) tags sJ root x.1 x.2.col = true)
          let fu ← srcCol ((List.range sJ.rows).map (eqW point)) sJ.rows x.2.col.words
          pure (x.1, fu.1, fu.2)) with
      | none => rw [htl] at h; cases h
      | some ys =>
        rw [htl] at h
        simp only [Bind.bind, Option.bind, Pure.pure, Option.some.injEq] at h
        subst h
        obtain ⟨ih_len, ih_log, ih_qs⟩ := ih ys htl
        refine ⟨by simp [ih_len], fun e he => OC.runLog_answer G _ e he, fun o ho v hv => ?_⟩
        unfold jcSrcColsOCA
        rw [OC.runLog_bind, ac.run_eq, hst]
        dsimp only
        rw [OC.runLog_bind]
        simp only [OC.runLog, List.append_nil, List.map_append, List.mem_append]
        simp only [List.map_cons, List.mem_cons] at ho
        rcases ho with rfl | ho_tl
        · left
          rw [← hxpos] at hv
          exact ac.openQs_mem G tags sJ root x.1 x.2.col hauth v hv
        · right
          exact ih_qs o ho_tl v hv

theorem srcColsR_canon (lr : LeafRule) (H : HIn → Dig) (tags : Role → MTag) (root : Dig) (point : List Fp2) :
    ∀ (pos : List ℕ) (cols : List Opened) (gens : List (ℕ × Fp2 × Fp2)),
      srcColsR lr H tags sJ root point pos cols = some gens →
      ∀ g ∈ gens, g.1 < 2 ^ 64 ∧ g.2.1.Canon ∧ g.2.2.Canon := by
  intro pos cols gens h
  unfold srcColsR at h
  have haux : ∀ (xs : List (ℕ × Opened)) (gens : List (ℕ × Fp2 × Fp2)),
      (xs.mapM fun x => do
        guard (x.1 = x.2.pos)
        guard (authenticateR lr H tags sJ root x.1 x.2.col = true)
        let fu ← srcCol ((List.range sJ.rows).map (eqW point)) sJ.rows x.2.col.words
        pure (x.1, fu.1, fu.2)) = some gens →
      ∀ g ∈ gens, g.1 < 2 ^ 64 ∧ g.2.1.Canon ∧ g.2.2.Canon := by
    intro xs
    induction xs with
    | nil =>
      intro gens h'; simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h'
      rw [← h']; intro g hg; cases hg
    | cons x xs ih =>
      intro gens h'
      simp only [List.mapM_cons, Bind.bind, Option.bind_eq_some_iff, Pure.pure,
        Option.some.injEq] at h'
      rcases h' with ⟨y, hy, ys, hys, rfl⟩
      simp only [Option.bind_eq_some_iff, guard_some_iff, exists_const, Option.some.injEq] at hy
      rcases hy with ⟨hx1, hauth, fu, hfu, rfl⟩
      intro g hg
      rcases List.mem_cons.mp hg with rfl | hg'
      · have hauth' : x.2.pos < sJ.domain ∧
            (x.2.col.words.all fun w => decide (w.v.toNat < P64.toNat)) = true := by
          unfold authenticateR at hauth
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hauth
          rw [hx1] at hauth
          exact ⟨hauth.1.1.1.1, hauth.1.2⟩
        have hw : ∀ w ∈ x.2.col.words, w.Canon := fun w hw' =>
          of_decide_eq_true ((List.all_eq_true.mp hauth'.2) w hw')
        have hfuc := srcCol_canon ((List.range sJ.rows).map (eqW point)) sJ.rows x.2.col.words fu hw hfu
        have hdom : sJ.domain = 2 ^ 20 := rfl
        refine ⟨by omega, hfuc.1, hfuc.2⟩
      · exact ih ys hys g hg'
  exact haux (pos.zip cols) gens h



end OCA

/-! ## Non-vacuity -/

section NonVac

/-- A column at position `0` opened as if at `1`. -/
def fxOpen : ℕ × Opened := (1, ⟨0, ⟨[], zeroDig, []⟩⟩)

/-- The component's non-vacuity: at S's authenticator (`L = 64`) the empty loop accepts with no generator, and a column
at the wrong position is refused (failure control). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := fxOpen.1 ≠ fxOpen.2.pos
  honestAccepts _ := (∀ (G : QB 64 → Dig) (tags : Role → MTag) (root : Dig) (point : List Fp2),
      (jcSrcColsOCA (auLeaf (lrV2OC (L := 64)).oc) tags root point []).run G = some [])
    ∧ (∀ (G : QB 64 → Dig) (tags : Role → MTag) (root : Dig) (point : List Fp2),
      (jcSrcColsOCA (auLeaf (lrV2OC (L := 64)).oc) tags root point [fxOpen]).run G = none)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := by
  refine ⟨(), Nat.one_ne_zero, fun _ _ _ _ => rfl, fun G tags root point => ?_⟩
  rw [jcSrcColsOCA_run (auContract_S le_rfl) G tags root point [fxOpen]]
  simp [fxOpen]

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.CenFjOCSJ
