/-
Profile J v2 (D109), the reduction lane, the first rung, part 3: **the joint opening's first rung as a chain
segment, generic in the column authenticator** (the twin of `FirstJointJCov.firstJointOC_chain`).

* `firstJointR_decompose`: an accepting `firstJointR lr` unpacked into its steps (`firstJoint_decompose`'s twin);
* **`firstJointOCA_chain`**: for an accepted bind and an accepting `firstJointR lr`, the queries of `bindJointOC` and of
  `firstJointOCA au` are the chain segments of the forest's items, in order, and the source columns' log `srcLog`
  answers the oracle and holds every accepted column's Merkle queries `oq` (the contract's `openQs_mem`, through
  `CenFjOCSJ.jcSrcColsOCA_chain`). Every other part is v1's, leaf-free.

Premise: the authenticator contract `CenAuSJ.AuContract au lr oq` (public facts, instantiated at S and at v1). No
conclusion is assumed.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `firstJointR lr` refuses an empty site list at every leaf rule (so the
decomposition's `wc ≠ []` is load-bearing), failure control: the decomposition's first clause fails at `[]`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.CenFjOCSJ
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.auxLemma false
set_option maxHeartbeats 1200000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.CenFjChSJ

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
open ZK60.Lib.SegmentRun.JTowerSound
open ZK60.Lib.SegmentRun.JTowerSound.FirstJointJCov hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwRung (AuOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CenAuSJ (OqF AuContract)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CenFjOCSJ
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule authenticateR srcColsR firstJointR)
open private tr_eq_of sqDigsOf_eq_some chainSeg_snd_append chainSeg_fst_append chainSeg_filter_sq_pair
  from ZK60Formal.Lib.SegmentRun.JTowerSound.FirstJointJCov
open scoped ENNReal
open Finset

section Chain

variable {L : ℕ}

theorem firstJointR_decompose (lr : LeafRule) (H : HIn → Dig) (tags : Role → MTag) (nttLog : ℕ)
    (kJoint : Dig) (wc : List SiteJ) (child : Tr) (ws : List Fp2) (root : Dig)
    (fr : LaterP) (b2 : Batch)
    (h : firstJointR lr H tags (attachmentCfg kJoint nttLog) wc child ws root fr = some b2) :
    ∃ tgt ts eps t1 point ptarget t2 c' pos t3' gens,
      wc ≠ [] ∧
      claimBatch sJ.rowVars sJ.width true [(0, wc.map fun c => (c.terms, c.value))] ws = some (tgt, ts) ∧
      fr.fold.rounds.length = sJ.rowVars ∧
      canon fr.fold.maskSum = true ∧
      drawField H ((child.absorbFp2 H (ascii "joint-classifier-fold-target") [tgt]).absorbFp2 H
        (ascii "joint-classifier-fold-mask-sum") [fr.fold.maskSum]) true = some (eps, t1) ∧
      ZK60.B6b.TowerExec.foldRounds H fr.fold.rounds [] (fr.fold.maskSum.add (eps.mul tgt)) t1 [] =
        some (point, ptarget, t2, c') ∧
      Tr.challengeIndices H
        (t2.absorb H (ascii "joint-classifier-w2-root-before-source-columns") fr.nextRoot.toList)
        sJ.checks sJ.domain = some (pos, t3') ∧
      pos.length = fr.cols.length ∧
      srcColsR lr H tags sJ root point pos fr.cols = some gens ∧
      firstBatchW H nttLog sJ sJ.maskWords s2J (jointT3 H t3' ptarget gens)
        (ascii "joint-classifier-w2-bat-weights") eps ptarget point ts gens true = some b2 := by
  unfold firstJointR at h
  dsimp only [attachmentCfg] at h
  by_cases hne : wc ≠ []
  swap
  · rw [jcOG_neg _ hne] at h; cases h
  rw [jcOG_pos _ hne] at h
  simp only [Bind.bind] at h
  rw [Option.bind_eq_some_iff] at h
  rcases h with ⟨⟨tgt, ts⟩, hcb, h⟩
  rw [Option.bind_eq_some_iff] at h
  rcases h with ⟨_, hhrd, h⟩
  have hrd : fr.fold.rounds.length = sJ.rowVars := by
    by_cases hp : fr.fold.rounds.length = sJ.rowVars
    · exact hp
    · simp [guard, hp] at hhrd
  rw [Option.bind_eq_some_iff] at h
  rcases h with ⟨_, hhms, h⟩
  have hms : canon fr.fold.maskSum = true := by
    by_cases hp : canon fr.fold.maskSum = true
    · exact hp
    · simp [guard, hp] at hhms
  rw [Option.bind_eq_some_iff] at h
  rcases h with ⟨⟨eps, t1⟩, hdf, h⟩
  rw [Option.bind_eq_some_iff] at h
  rcases h with ⟨⟨point, ptarget, t2, c'⟩, hfl, h⟩
  rw [Option.bind_eq_some_iff] at h
  rcases h with ⟨⟨pos, t3'⟩, hch, h⟩
  rw [Option.bind_eq_some_iff] at h
  rcases h with ⟨_, hhpos, h⟩
  have hpos : pos.length = fr.cols.length := by
    by_cases hp : pos.length = fr.cols.length
    · exact hp
    · simp [guard, hp] at hhpos
  rw [Option.bind_eq_some_iff] at h
  rcases h with ⟨gens, hsc, h⟩
  exact ⟨tgt, ts, eps, t1, point, ptarget, t2, c', pos, t3', gens,
    hne, hcb, hrd, hms, hdf, hfl, hch, hpos, hsc, h⟩

set_option maxHeartbeats 1600000 in
theorem firstJointOCA_chain {L : ℕ} {au : AuOC L} {lr : LeafRule} {oq : OqF L} (ac : AuContract au lr oq) {ι : Type}
    (C : ChainEncF ι (ItF R_J Ks_J L) (QB L) Dig) (G : QB L → Dig)
    (hC_link : ∀ d (it : ItF R_J Ks_J L), (C.link d it).1 = it.1.1.nkey ∧ (C.link d it).2.1 = NIt.nbytes d it.1.1)
    (hL384 : 384 ≤ L) (hLJ : (startMsg (ascii jointOpening)).length ≤ L)
    (i0 : ι) (kJoint : Dig) (hC_start : C.start i0 = (some kJoint, ⟨startMsg (ascii jointOpening), hLJ⟩))
    (tags : Role → MTag) (nttLog : ℕ)
    (c : ZK60.J.Census) (wc : List SiteJ) (heval : ZK60.Lib.SegmentRun.JHonest.WideExec.projectWide c = some wc)
    (outer : Tr) (key : Dig) (hkey : outer.key = some key) (root : Dig)
    (trial child : Tr) (ws : List Fp2)
    (hbind : bindJoint (liftH G) kJoint shield3bOutJointGeo 54 outer root wc = some (trial, child, ws))
    (fr : LaterP) (b2 : Batch)
    (hfirst : firstJointR lr (liftH G) tags (attachmentCfg kJoint nttLog) wc child ws root fr = some b2) :
    ∃ (hb_sites : ∀ o ∈ bindSitesOps wc root, match o with
        | .absorb l x => l.length < 2 ^ 64 ∧ x.length < 2 ^ 64 ∧ 48 + l.length + x.length ≤ L
        | .squeeze => 48 ≤ L)
      (hb_ch : ∀ o ∈ jointChildOps kJoint key shield3bOutJointGeo root trial, match o with
        | .absorb l x => l.length < 2 ^ 64 ∧ x.length < 2 ^ 64 ∧ 48 + l.length + x.length ≤ L
        | .squeeze => 48 ≤ L)
      (tgt : Fp2) (ts : List WTerm) (eps : Fp2) (point : List Fp2) (ptarget : Fp2)
      (pos : List ℕ) (gens : List (ℕ × Fp2 × Fp2))
      (sc tg : Fp2) (ps : List (ℕ × Fp2 × Fp2)) (t5 : Tr) (w : List Fp2)
      (it0 : ItF R_J Ks_J L) (tail : List (ItF R_J Ks_J L)) (ws_digs : List Dig)
      (hb_mk : ∀ o ∈ [Op.absorb (ascii "joint-classifier-fold-target") ([tgt].flatMap Fp2.toBytes),
          Op.absorb (ascii "joint-classifier-fold-mask-sum") ([fr.fold.maskSum].flatMap Fp2.toBytes)],
        match o with | .absorb l x => l.length < 2 ^ 64 ∧ x.length < 2 ^ 64 ∧ 48 + l.length + x.length ≤ L | .squeeze => 48 ≤ L)
      (hb_w2 : ∀ o ∈ [Op.absorb (ascii "joint-classifier-w2-root-before-source-columns") fr.nextRoot.toList],
        match o with | .absorb l x => l.length < 2 ^ 64 ∧ x.length < 2 ^ 64 ∧ 48 + l.length + x.length ≤ L | .squeeze => 48 ≤ L)
      (hb_t3 : ∀ o ∈ jointT3Ops ptarget gens,
        match o with | .absorb l x => l.length < 2 ^ 64 ∧ x.length < 2 ^ 64 ∧ 48 + l.length + x.length ≤ L | .squeeze => 48 ≤ L)
      (hb_t3all : ∀ o ∈ jointT3Ops ptarget gens ++
          [Op.absorb (ascii "joint-classifier-w2-bat-weights") (ascii "scalar,ordered-source-and-u")],
        match o with | .absorb l x => l.length < 2 ^ 64 ∧ x.length < 2 ^ 64 ∧ 48 + l.length + x.length ≤ L | .squeeze => 48 ≤ L)
      (srcLog : List (QB L × Dig)),
      let absIts := opsToIts (some key) (bindSitesOps wc root) hb_sites
      let sqIts := sqRangeIts (by omega) (some key) outer.counter 54
      let d_abs := (chainSeg C G [] outer.state absIts).2
      let d_ch0 := G (C.start i0)
      let childIts := opsToIts (some kJoint) (jointChildOps kJoint key shield3bOutJointGeo root trial) hb_ch
      let d_ch := (chainSeg C G [] d_ch0 childIts).2
      let maskIts := opsToIts (some kJoint)
        [.absorb (ascii "joint-classifier-fold-target") ([tgt].flatMap Fp2.toBytes),
         .absorb (ascii "joint-classifier-fold-mask-sum") ([fr.fold.maskSum].flatMap Fp2.toBytes)] hb_mk
      let d_mask := (chainSeg C G [] d_ch maskIts).2
      let epsIt := squeezeIt (by omega : 48 ≤ L) (some kJoint) 0
      let d_eps := G (C.link d_mask epsIt)
      let foldIts := foldRoundPairIts (some kJoint) 1 (by omega : 101 ≤ L) fr.fold.rounds
      let d_fold := (chainSeg C G [] d_eps foldIts).2
      let w2Its := opsToIts (some kJoint)
        [.absorb (ascii "joint-classifier-w2-root-before-source-columns") fr.nextRoot.toList] hb_w2
      let d_w2 := (chainSeg C G [] d_fold w2Its).2
      let chIdxIts := sqRangeIts (by omega : 48 ≤ L) (some kJoint) 6 69
      let d_chIdx := (chainSeg C G [] d_w2 chIdxIts).2
      let t3Its := opsToIts (some kJoint) (jointT3Ops ptarget gens) hb_t3
      let d_t3 := (chainSeg C G [] d_chIdx t3Its).2
      let abBatIt : ItF R_J Ks_J L := ⟨⟨.std (some kJoint)
        (.absorb (ascii "joint-classifier-w2-bat-weights") (ascii "scalar,ordered-source-and-u")),
        ⟨⟨by decide +kernel, by decide +kernel⟩, by
          have h1 : (ascii "joint-classifier-w2-bat-weights").length = 31 := by decide +kernel
          have h2 : (ascii "scalar,ordered-source-and-u").length = 27 := by decide +kernel
          simp only [TItem.len]; omega,
          by simp [rekeyShaped, R_J]⟩⟩, trivial⟩
      let d_bat0 := G (C.link d_t3 abBatIt)
      let batIts := sqRangeIts (by omega : 48 ≤ L) (some kJoint) 75 551
      let foldDigsL := ((chainSeg C G [] d_eps foldIts).1.filter
        (fun e => FirstJointJCov.sqDigsOf.match_1 (motive := fun _ => Bool) e.1.1.1 (fun _ _ => true) (fun _ => false))).map Prod.snd
      let chIdxDigs := (chainSeg C G [] d_w2 chIdxIts).1.map Prod.snd
      let batDigs := (chainSeg C G [] d_bat0 batIts).1.map Prod.snd
      claimBatch sJ.rowVars sJ.width true [(0, wc.map fun c => (c.terms, c.value))] ws = some (tgt, ts) ∧
      tgt.Canon ∧
      fr.fold.rounds.length = 5 ∧
      canon fr.fold.maskSum = true ∧
      (∀ m ∈ fr.fold.rounds, m.1.Canon ∧ m.2.Canon) ∧
      ptarget.Canon ∧
      point.length = 5 ∧
      (∀ x ∈ point, x.Canon) ∧
      pos.length = 275 ∧
      fr.cols.length = 275 ∧
      gens.length = 275 ∧
      (∀ g ∈ gens, g.1 < 2 ^ 64 ∧ g.2.1.Canon ∧ g.2.2.Canon) ∧
      srcColsR lr (liftH G) tags sJ root point pos fr.cols = some gens ∧
      (∀ o ∈ fr.cols, ∀ v ∈ oq tags G sJ o.pos o.col, v ∈ srcLog.map Prod.fst) ∧
      (∀ e ∈ srcLog, e.2 = G e.1) ∧
      foldDigsL.length = 5 ∧
      chIdxDigs.length = 69 ∧
      batDigs.length = 551 ∧
      eps = challengeFp2Of d_eps ∧
      draws (liftH G) { state := d_t3, counter := 75, key := some kJoint }
        (ascii "joint-classifier-w2-bat-weights") ptarget gens true = some (sc, tg, ps, t5) ∧
      generatorWeights nttLog sJ sJ.maskWords s2J ps = some w ∧
      b2 = ⟨s2J.rows, s2J.width, firstW sJ w ts sc eps point, tg, t5, true⟩ ∧
      ws_digs.length = 54 ∧
      ws = ws_digs.map challengeFp2Of ∧
      absIts = it0 :: tail ∧
      isBindRootIt it0 = true ∧
      (∀ it ∈ tail, isBindRootIt it = false) ∧
      (C.link outer.state it0).1 = some key ∧
      absAny (C.link outer.state it0) = some root ∧
      (OC.runLog G (bindJointOC kJoint shield3bOutJointGeo 54 outer root wc)).2 =
        chainLogSeg C G outer.state absIts ++
          chainLogSeg C G d_abs sqIts ++
          [(C.start i0, d_ch0)] ++
          chainLogSeg C G d_ch0 childIts ∧
      (OC.runLog G (firstJointOCA au tags (attachmentCfg kJoint nttLog) wc child ws root fr)).2 =
        chainLogSeg C G d_ch maskIts ++
          [(C.link d_mask epsIt, d_eps)] ++
          chainLogSeg C G d_eps foldIts ++
          chainLogSeg C G d_fold w2Its ++
          chainLogSeg C G d_w2 chIdxIts ++
          srcLog ++
          chainLogSeg C G d_chIdx t3Its ++
          [(C.link d_t3 abBatIt, d_bat0)] ++
          chainLogSeg C G d_bat0 batIts ∧
      (∀ P, (∀ e ∈ P, e.2 = G e.1) → NoCollL P →
        (∀ q ∈ chainSegQs C G outer.state absIts, q ∈ P.map Prod.fst) →
        traceBindAbs C P (C.link d_abs (squeezeIt (by omega) (some key) outer.counter)) = some (root, wc)) ∧
      (∀ P, (∀ e ∈ P, e.2 = G e.1) → NoCollL P →
        (∀ q ∈ chainSegQs C G outer.state absIts, q ∈ P.map Prod.fst) →
        (∀ q ∈ chainSegQs C G d_abs sqIts, q ∈ P.map Prod.fst) →
        (∀ q ∈ (C.start i0) :: chainSegQs C G d_ch0 childIts, q ∈ P.map Prod.fst) →
        (∀ q ∈ chainSegQs C G d_ch maskIts, q ∈ P.map Prod.fst) →
        traceFirstFromSq kJoint C P (C.link d_mask epsIt) =
          some ⟨key, trial.state, outer.counter + 54, root, ws_digs, wc,
            [tgt].flatMap Fp2.toBytes, [fr.fold.maskSum].flatMap Fp2.toBytes,
            none, [], [], none, none, [], none, []⟩) ∧
      (∀ (P : List (QB L × Dig)) (j : Fin 5), (∀ e ∈ P, e.2 = G e.1) → NoCollL P →
        (∀ q ∈ chainSegQs C G outer.state absIts, q ∈ P.map Prod.fst) →
        (∀ q ∈ chainSegQs C G d_abs sqIts, q ∈ P.map Prod.fst) →
        (∀ q ∈ (C.start i0) :: chainSegQs C G d_ch0 childIts, q ∈ P.map Prod.fst) →
        (∀ q ∈ chainSegQs C G d_ch maskIts, q ∈ P.map Prod.fst) →
        C.link d_mask epsIt ∈ P.map Prod.fst →
        let pre := fr.fold.rounds.take j.1
        let d_pre := (chainSeg C G [] d_eps (foldRoundPairIts (some kJoint) 1 (by omega : 101 ≤ L) pre)).2
        let curPr := fr.fold.rounds.getD j.1 (Fp2.zero, Fp2.zero)
        let abCur : ItF R_J Ks_J L := ⟨⟨.std (some kJoint) (.absorb (ascii "b6b-source-fold-round")
          ([curPr.1, curPr.2].flatMap Fp2.toBytes)),
          ⟨⟨by decide +kernel, by rw [flatMap_fp2_toBytes_length]; show 16 * 2 < 2 ^ 64; omega⟩, by
            have h1 : (ascii "b6b-source-fold-round").length = 21 := by decide +kernel
            have h2 : ([curPr.1, curPr.2].flatMap Fp2.toBytes).length = 32 := by rw [flatMap_fp2_toBytes_length]; rfl
            simp only [TItem.len]; omega,
            by simp [rekeyShaped, R_J]⟩⟩, trivial⟩
        let sqCur := squeezeIt (by omega : 48 ≤ L) (some kJoint) (UInt64.ofNat (j.1 + 1))
        let d_mid := G (C.link d_pre abCur)
        (∀ q ∈ chainSegQs C G d_eps (foldRoundPairIts (some kJoint) 1 (by omega : 101 ≤ L) pre), q ∈ P.map Prod.fst) →
        C.link d_pre abCur ∈ P.map Prod.fst →
        traceFirstFromSq kJoint C P (C.link d_mid sqCur) =
          some ⟨key, trial.state, outer.counter + 54, root, ws_digs, wc,
            [tgt].flatMap Fp2.toBytes, [fr.fold.maskSum].flatMap Fp2.toBytes,
            some d_eps, pre,
            ((chainSeg C G [] d_eps (foldRoundPairIts (some kJoint) 1 (by omega : 101 ≤ L) pre)).1.filter
              (fun e => FirstJointJCov.sqDigsOf.match_1 (motive := fun _ => Bool) e.1.1.1 (fun _ _ => true) (fun _ => false))).map Prod.snd,
            some curPr, none, [], none, []⟩) ∧
      (∀ P, (∀ e ∈ P, e.2 = G e.1) → NoCollL P →
        (∀ q ∈ chainSegQs C G outer.state absIts, q ∈ P.map Prod.fst) →
        (∀ q ∈ chainSegQs C G d_abs sqIts, q ∈ P.map Prod.fst) →
        (∀ q ∈ (C.start i0) :: chainSegQs C G d_ch0 childIts, q ∈ P.map Prod.fst) →
        (∀ q ∈ chainSegQs C G d_ch maskIts, q ∈ P.map Prod.fst) →
        C.link d_mask epsIt ∈ P.map Prod.fst →
        (∀ q ∈ chainSegQs C G d_eps foldIts, q ∈ P.map Prod.fst) →
        (∀ q ∈ chainSegQs C G d_fold w2Its, q ∈ P.map Prod.fst) →
        traceFirstFromSq kJoint C P (C.link d_w2 (squeezeIt (by omega : 48 ≤ L) (some kJoint) 6)) =
          some ⟨key, trial.state, outer.counter + 54, root, ws_digs, wc,
            [tgt].flatMap Fp2.toBytes, [fr.fold.maskSum].flatMap Fp2.toBytes,
            some d_eps, fr.fold.rounds, foldDigsL, none, some fr.nextRoot, [], none, []⟩) ∧
      (∀ P, (∀ e ∈ P, e.2 = G e.1) → NoCollL P →
        (∀ q ∈ chainSegQs C G outer.state absIts, q ∈ P.map Prod.fst) →
        (∀ q ∈ chainSegQs C G d_abs sqIts, q ∈ P.map Prod.fst) →
        (∀ q ∈ (C.start i0) :: chainSegQs C G d_ch0 childIts, q ∈ P.map Prod.fst) →
        (∀ q ∈ chainSegQs C G d_ch maskIts, q ∈ P.map Prod.fst) →
        C.link d_mask epsIt ∈ P.map Prod.fst →
        (∀ q ∈ chainSegQs C G d_eps foldIts, q ∈ P.map Prod.fst) →
        (∀ q ∈ chainSegQs C G d_fold w2Its, q ∈ P.map Prod.fst) →
        (∀ q ∈ chainSegQs C G d_w2 chIdxIts, q ∈ P.map Prod.fst) →
        (∀ q ∈ chainSegQs C G d_chIdx (opsToIts (some kJoint) (jointT3Ops ptarget gens ++
            [Op.absorb (ascii "joint-classifier-w2-bat-weights") (ascii "scalar,ordered-source-and-u")]) hb_t3all),
          q ∈ P.map Prod.fst) →
        traceFirstFromSq kJoint C P (C.link d_bat0 (squeezeIt (by omega : 48 ≤ L) (some kJoint) 75)) =
          some ⟨key, trial.state, outer.counter + 54, root, ws_digs, wc,
            [tgt].flatMap Fp2.toBytes, [fr.fold.maskSum].flatMap Fp2.toBytes,
            some d_eps, fr.fold.rounds, foldDigsL, none, some fr.nextRoot, chIdxDigs,
            some ptarget, gens⟩) ∧
      (opsToIts (some kJoint) (jointT3Ops ptarget gens ++
          [Op.absorb (ascii "joint-classifier-w2-bat-weights") (ascii "scalar,ordered-source-and-u")]) hb_t3all =
        t3Its ++ [abBatIt]) ∧
      ZK60.Exec.Link.sqDs (liftH G) { state := d_bat0, counter := 75, key := some kJoint } 551 = batDigs ∧
      { state := d_bat0, counter := 75, key := some kJoint } =
        Tr.absorb (liftH G) { state := d_t3, counter := 75, key := some kJoint }
          (ascii "joint-classifier-w2-bat-weights") (ascii "scalar,ordered-source-and-u") ∧
      d_ch = child.state ∧
      child.key = some kJoint ∧
      child.counter = 0 ∧
      { state := d_t3, counter := 75, key := some kJoint } =
        runOps (liftH G) { state := d_chIdx, counter := 75, key := some kJoint } (jointT3Ops ptarget gens) ∧
      (ZK60.B6b.TowerExec.foldRounds (liftH G) fr.fold.rounds [] (fr.fold.maskSum.add (eps.mul tgt))
        { state := d_eps, counter := 1, key := some kJoint } [] =
          some (point, ptarget, { state := d_fold, counter := 6, key := some kJoint }, [])) ∧
      (Tr.challengeIndices (liftH G) { state := d_w2, counter := 6, key := some kJoint } sJ.checks sJ.domain =
          some (pos, { state := d_chIdx, counter := 75, key := some kJoint })) ∧
      (foldDigsL = ZK60.Lib.SegmentRun.JTower.foldDigs (liftH G) fr.fold.rounds
        { state := d_eps, counter := 1, key := some kJoint }) ∧
      (chIdxDigs = ZK60.Exec.Link.sqDs (liftH G) { state := d_w2, counter := 6, key := some kJoint } 69) ∧
      (let t_pre := { state := d_ch, counter := 0, key := some kJoint }
       let t_m := Tr.absorbFp2 (liftH G) (Tr.absorbFp2 (liftH G) t_pre
         (ascii "joint-classifier-fold-target") [tgt]) (ascii "joint-classifier-fold-mask-sum") [fr.fold.maskSum]
       t_m = { state := d_mask, counter := 0, key := some kJoint } ∧
       t_m.squeeze (liftH G) = (d_eps, { state := d_eps, counter := 1, key := some kJoint })) := by
  obtain ⟨hb_sites, hb_ch, it0, tail, ws_digs, habs_cons, h0_root, htail_f, _,
    htrial_st, htrial_key, htrial_ctr, _, hws_digs_len, hws_eq, _,
    hchild_st, hchild_key, hchild_ctr, hbind_log, htb_bind_abs, htb_bind_anchor⟩ :=
    bindJointOC_chain C G hC_link hL384 hLJ i0 kJoint hC_start c wc heval outer key hkey root trial child ws hbind
  rcases trial with ⟨oAnc, oCnt, tr_key⟩
  dsimp only at htrial_st htrial_key htrial_ctr
  subst htrial_key
  obtain ⟨hwc_len, _⟩ := projectWide_site_props heval
  have h0_mem : (C.link outer.state it0).1 = some key ∧ absAny (C.link outer.state it0) = some root := by
    have h0_link := hC_link outer.state it0
    have h0_it : it0.1.1 = .std (some key) (.absorb (ascii "joint-classifier-final-source-root") root.toList) := by
      have h1 : opsToIts (some key) (bindSitesOps wc root) hb_sites =
          ⟨⟨.std (some key) (.absorb (ascii "joint-classifier-final-source-root") root.toList),
            ⟨⟨(hb_sites _ List.mem_cons_self).1, (hb_sites _ List.mem_cons_self).2.1⟩,
             by simp only [TItem.len]; exact (hb_sites _ List.mem_cons_self).2.2,
             by simp [rekeyShaped, R_J]⟩⟩, trivial⟩ ::
          opsToIts (some key)
            ([Op.absorb (ascii "joint-classifier-final-site-count") (le64 (UInt64.ofNat wc.length))] ++
             wc.zipIdx.flatMap fun x => siteAbsOps x.2 x.1)
            (fun o ho => hb_sites o (List.mem_cons_of_mem _ ho)) := rfl
      rw [habs_cons] at h1
      have h_eq := (List.cons.inj h1).1
      rw [h_eq]
    refine ⟨by rw [h0_link.1, h0_it]; rfl, ?_⟩
    unfold absAny
    have hld : decodeLink (C.link outer.state it0).2.1 =
        some (outer.state, ⟨.absorb (ascii "joint-classifier-final-source-root") root.toList,
          ⟨(hb_sites _ List.mem_cons_self).1, (hb_sites _ List.mem_cons_self).2.1⟩⟩) := by
      have h2 := h0_link.2
      rw [h2, h0_it]
      exact decodeLink_msg outer.state ⟨.absorb (ascii "joint-classifier-final-source-root") root.toList,
        ⟨(hb_sites _ List.mem_cons_self).1, (hb_sites _ List.mem_cons_self).2.1⟩⟩
    rw [hld]
    exact digOf?_toList root
  obtain ⟨tgt, ts, eps, t1, point, ptarget, t2, c', pos, t3', gens,
    hne, hcb, hrd, hms, hdf, hfl, hch, hpos, hsc, hfirst'⟩ :=
    firstJointR_decompose lr (liftH G) tags nttLog kJoint wc child ws root fr b2 hfirst
  have htgt_c : tgt.Canon := claimBatch_tgt_canon _ _ _ _ _ tgt ts hcb
  have hrd5 : fr.fold.rounds.length = 5 := by rw [hrd, hsJ_rowVars]
  let maskOps : List Op :=
    [.absorb (ascii "joint-classifier-fold-target") ([tgt].flatMap Fp2.toBytes),
     .absorb (ascii "joint-classifier-fold-mask-sum") ([fr.fold.maskSum].flatMap Fp2.toBytes)]
  have hb_mk : ∀ o ∈ maskOps, match o with
      | .absorb l x => l.length < 2 ^ 64 ∧ x.length < 2 ^ 64 ∧ 48 + l.length + x.length ≤ L
      | .squeeze => 48 ≤ L := maskOps_bounds hL384 tgt fr.fold.maskSum
  have hmask_all_abs : ∀ o ∈ maskOps, ∃ l x, o = Op.absorb l x := by
    intro o ho; simp only [maskOps, List.mem_cons, List.mem_nil_iff, or_false] at ho
    rcases ho with rfl | rfl <;> exact ⟨_, _, rfl⟩
  let t_mask_ops := (child.absorbFp2 (liftH G) (ascii "joint-classifier-fold-target") [tgt]).absorbFp2
    (liftH G) (ascii "joint-classifier-fold-mask-sum") [fr.fold.maskSum]
  have ht_mask_eq : t_mask_ops = runOps (liftH G) child maskOps := by
    simp [t_mask_ops, maskOps, runOps, Tr.absorbFp2]
  have ht_mask_cs := jOpsOC_chainSeg C G hC_link maskOps child hb_mk
  have ht_mask_its : opsToItsAt child.key child.counter maskOps hb_mk =
      opsToIts (some kJoint) maskOps hb_mk := by
    rw [hchild_key]
    exact opsToItsAt_of_all_absorb (some kJoint) child.counter maskOps hb_mk hmask_all_abs
  rw [ht_mask_its] at ht_mask_cs
  have ht_mask_kc := runOps_absorb_key_ctr (liftH G) maskOps child hmask_all_abs
  have ht_mask_key : t_mask_ops.key = some kJoint := by rw [ht_mask_eq, ht_mask_kc.1, hchild_key]
  have ht_mask_ctr : t_mask_ops.counter = 0 := by rw [ht_mask_eq, ht_mask_kc.2, hchild_ctr]
  have ht_mask_st : t_mask_ops.state =
      (chainSeg C G [] (chainSeg C G [] (G (C.start i0))
        (opsToIts (some kJoint) (jointChildOps kJoint key shield3bOutJointGeo root ⟨oAnc, oCnt, some key⟩) hb_ch)).2
        (opsToIts (some kJoint) maskOps hb_mk)).2 := by
    rw [ht_mask_eq, ht_mask_cs.2.1, hchild_st]
  have hdr1 := LaterExec.drawField_eq (H := liftH G) t_mask_ops true eps t1 hdf
  have hdeps_log := jcDrawFieldOC_chainSeg C G hC_link (by omega : 48 ≤ L) t_mask_ops true
  have hdeps_link := link_squeezeIt_eq C hC_link (by omega : 48 ≤ L) G t_mask_ops
  rw [ht_mask_key, ht_mask_ctr, ht_mask_st] at hdeps_link hdeps_log
  let sq0 := squeezeIt (by omega : 48 ≤ L) (some kJoint) 0
  have h_t1_eq : t1 = { state := G (C.link t_mask_ops.state sq0), counter := 1, key := some kJoint } := by
    rw [hdr1.2]
    have hs1 : (Tr.squeeze (liftH G) t_mask_ops).2.state = G (C.link t_mask_ops.state sq0) := by
      rw [ht_mask_st]; exact hdeps_link.2.symm
    have hs2 : (Tr.squeeze (liftH G) t_mask_ops).2.counter = 1 := by
      show t_mask_ops.counter + 1 = 1; rw [ht_mask_ctr]; rfl
    have hs3 : (Tr.squeeze (liftH G) t_mask_ops).2.key = some kJoint := by
      show t_mask_ops.key = some kJoint; exact ht_mask_key
    exact tr_eq_of hs1 hs2 hs3
  rw [ht_mask_st] at h_t1_eq
  have h_sq_st : (Tr.squeeze (liftH G) t_mask_ops).1 = t1.state := by
    rw [hdr1.2]; rfl
  have heps_val : eps = challengeFp2Of (G (C.link (chainSeg C G [] (chainSeg C G [] (G (C.start i0))
      (opsToIts (some kJoint) (jointChildOps kJoint key shield3bOutJointGeo root ⟨oAnc, oCnt, some key⟩) hb_ch)).2
      (opsToIts (some kJoint) maskOps hb_mk)).2 sq0)) := by
    rw [hdr1.1, h_sq_st, h_t1_eq]
  have hfl_cs := jcFoldRoundsOC_chainSeg C G hC_link (by omega : 101 ≤ L)
    fr.fold.rounds [] (fr.fold.maskSum.add (eps.mul tgt)) t1 [] point ptarget t2 c' hfl
  have hptg_c : ptarget.Canon := foldRounds_canon_tgt (liftH G)
    fr.fold.rounds [] (fr.fold.maskSum.add (eps.mul tgt)) t1 [] point ptarget t2 c'
    (Fp2.canon_add _ _) hfl
  have hc'_nil : c' = [] := by
    have aux : ∀ (ms : List (Fp2 × Fp2)) (pt : List Fp2) (tg0 : Fp2) (t0 : Tr) (c0 pt' : List Fp2)
        (tg' : Fp2) (t' : Tr) (c'' : List Fp2),
        c0 = [] → ZK60.B6b.TowerExec.foldRounds (liftH G) ms pt tg0 t0 c0 = some (pt', tg', t', c'') →
        c'' = [] := by
      intro ms
      induction ms with
      | nil =>
        intro pt tg0 t0 c0 pt' tg' t' c'' hc0 h
        simp only [ZK60.B6b.TowerExec.foldRounds, Option.some.injEq, Prod.mk.injEq] at h
        rw [← h.2.2.2, hc0]
      | cons m ms ihm =>
        intro pt tg0 t0 c0 pt' tg' t' c'' hc0 h
        rw [ZK60.B6b.TowerExec.foldRounds] at h
        cases ha : advance (liftH G) m tg0 t0 with
        | none => rw [ha] at h; cases h
        | some r =>
          rw [ha] at h
          exact ihm _ _ _ (shrink c0 r.1) _ _ _ _ (by rw [hc0]; rfl) h
    exact aux _ _ _ _ _ _ _ _ _ rfl hfl
  have hpt_len : point.length = 5 ∧ ∀ x ∈ point, x.Canon := by
    have aux : ∀ (ms : List (Fp2 × Fp2)) (pt : List Fp2) (tg0 : Fp2) (t0 : Tr) (c0 pt' : List Fp2)
        (tg' : Fp2) (t' : Tr) (c'' : List Fp2),
        (∀ x ∈ pt, x.Canon) →
        ZK60.B6b.TowerExec.foldRounds (liftH G) ms pt tg0 t0 c0 = some (pt', tg', t', c'') →
        pt'.length = pt.length + ms.length ∧ ∀ x ∈ pt', x.Canon := by
      intro ms
      induction ms with
      | nil =>
        intro pt tg0 t0 c0 pt' tg' t' c'' hpt h
        simp only [ZK60.B6b.TowerExec.foldRounds, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, _, _, _⟩
        exact ⟨by simp, hpt⟩
      | cons m ms ihm =>
        intro pt tg0 t0 c0 pt' tg' t' c'' hpt h
        rw [ZK60.B6b.TowerExec.foldRounds] at h
        cases ha : advance (liftH G) m tg0 t0 with
        | none => rw [ha] at h; cases h
        | some r =>
          rw [ha] at h
          have hr1_c : r.1.Canon := by
            unfold advance at ha
            by_cases hm1 : (canon m.1 && canon m.2) = true
            · simp only [hm1, ite_true] at ha
              by_cases hm2 : canon (Tr.challengeFp2 (liftH G) (Tr.absorbFp2 (liftH G) t0 (ascii "b6b-source-fold-round") [m.1, m.2])).1 = true
              · simp only [hm2, ite_true, Option.some.injEq] at ha
                rw [← ha]; exact (canon_iff _).mp hm2
              · simp [hm2] at ha
            · simp [hm1] at ha
          have hres := ihm (pt ++ [r.1]) r.2.1 r.2.2 (shrink c0 r.1) pt' tg' t' c''
            (fun x hx => by
              rcases List.mem_append.mp hx with hx1 | hx2
              · exact hpt x hx1
              · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx2
                rw [hx2]; exact hr1_c) h
          refine ⟨?_, hres.2⟩
          rw [hres.1, List.length_append, List.length_cons, List.length_nil, List.length_cons]
          omega
    have h0 := aux fr.fold.rounds [] (fr.fold.maskSum.add (eps.mul tgt)) t1 [] point ptarget t2 c'
      (fun _ hx => by cases hx) hfl
    rw [hrd5, List.length_nil, Nat.zero_add] at h0
    exact h0
  have hb_w2 := w2RootOp_bounds hL384 fr.nextRoot
  have ht3_cs := jcAbOC_chainSeg C G hC_link t2 (ascii "joint-classifier-w2-root-before-source-columns")
    fr.nextRoot.toList (hb_w2 _ List.mem_cons_self)
  have hw2_all_abs : ∀ o ∈ [Op.absorb (ascii "joint-classifier-w2-root-before-source-columns") fr.nextRoot.toList],
      ∃ l x, o = Op.absorb l x := fun o ho => by
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at ho; subst ho; exact ⟨_, _, rfl⟩
  have ht3_jops := jOpsOC_chainSeg C G hC_link
    [Op.absorb (ascii "joint-classifier-w2-root-before-source-columns") fr.nextRoot.toList] t2 hb_w2
  have ht3_its : opsToItsAt t2.key t2.counter
      [Op.absorb (ascii "joint-classifier-w2-root-before-source-columns") fr.nextRoot.toList] hb_w2 =
      opsToIts (some kJoint) [Op.absorb (ascii "joint-classifier-w2-root-before-source-columns") fr.nextRoot.toList] hb_w2 := by
    rw [hfl_cs.2.2.2.1, h_t1_eq]
    exact opsToItsAt_of_all_absorb _ _ _ hb_w2 hw2_all_abs
  rw [ht3_its] at ht3_jops
  set t3 := t2.absorb (liftH G) (ascii "joint-classifier-w2-root-before-source-columns") fr.nextRoot.toList
  have ht3_key : t3.key = some kJoint := by change t2.key = _; rw [hfl_cs.2.2.2.1, h_t1_eq]
  have ht3_ctr : t3.counter = 6 := by
    change t2.counter = 6
    rw [hfl_cs.2.2.2.2.1, hrd5, h_t1_eq]
    rfl
  have hch_cs := jcChIdxOC_chainSeg C G hC_link (by omega : 48 ≤ L) t3 sJ.checks sJ.domain
    pos t3' (by decide +kernel : sJ.domain = 2 ^ 20) hch
  have hch_cnt : idxCnt sJ.checks sJ.checks = 69 := by
    rw [hsJ_checks]; exact idxCnt_275_275
  rw [hch_cnt, ht3_key, ht3_ctr] at hch_cs
  have hpos_275 : pos.length = 275 := by rw [hch_cs.2.2.2.2, hsJ_checks]
  have hcols_275 : fr.cols.length = 275 := by rw [← hpos, hpos_275]
  have hcol : fr.cols.length ≤ sJ.checks := by rw [hcols_275, hsJ_checks]
  have hsc_c := srcColsR_canon lr (liftH G) tags root point pos fr.cols gens hsc
  have hgl : gens.length ≤ sJ.checks := by
    unfold srcColsR at hsc
    have := (jcSrcColsOCA_chain ac G tags root point (pos.zip fr.cols) gens hsc).1
    rw [List.length_zip, hpos, Nat.min_self, hcols_275] at this
    rw [this, hsJ_checks]
  have hgens_275 : gens.length = 275 := by
    have := (jcSrcColsOCA_chain ac G tags root point (pos.zip fr.cols) gens hsc).1
    rw [List.length_zip, hpos, Nat.min_self, hcols_275] at this
    exact this
  have hfb := firstBatchW_eq (liftH G) nttLog sJ sJ.maskWords s2J
    (jointT3 (liftH G) t3' ptarget gens) (ascii "joint-classifier-w2-bat-weights")
    eps ptarget point ts gens true b2 hfirst'
  rcases hfb with ⟨sc, tg, ps, t5, w, hdraws, hgw, hb2_eq⟩
  have hb_t3 := jointT3Ops_bounds hL384 ptarget gens
  have hb_t3all := t3AllOps_bounds hL384 ptarget gens
  have ht4_cs := jOpsOC_chainSeg C G hC_link (jointT3Ops ptarget gens) t3' hb_t3
  have ht4_its : opsToItsAt t3'.key t3'.counter (jointT3Ops ptarget gens) hb_t3 =
      opsToIts (some kJoint) (jointT3Ops ptarget gens) hb_t3 := by
    rw [hch_cs.2.2.1]
    exact opsToItsAt_of_all_absorb _ _ _ hb_t3 (jointT3Ops_all_absorb ptarget gens)
  rw [ht4_its] at ht4_cs
  have ht4_kc := runOps_absorb_key_ctr (liftH G) (jointT3Ops ptarget gens) t3'
    (jointT3Ops_all_absorb ptarget gens)
  have ht4_eq : jointT3 (liftH G) t3' ptarget gens = runOps (liftH G) t3' (jointT3Ops ptarget gens) :=
    jointT3_ops (liftH G) t3' ptarget gens
  have ht4_key : (jointT3 (liftH G) t3' ptarget gens).key = some kJoint := by
    rw [ht4_eq, ht4_kc.1, hch_cs.2.2.1]
  have ht4_ctr : (jointT3 (liftH G) t3' ptarget gens).counter = 75 := by
    rw [ht4_eq, ht4_kc.2, hch_cs.2.2.2.1]
    rfl
  have hdraws_cs := jcDrawsOC_chainSeg C G hC_link (by
    have h1 : (ascii "joint-classifier-w2-bat-weights").length = 31 := by decide +kernel
    have h2 : (ascii "scalar,ordered-source-and-u").length = 27 := by decide +kernel
    omega) (by omega : 48 ≤ L) (jointT3 (liftH G) t3' ptarget gens) ptarget gens sc tg ps t5 hdraws
  have h12_gens : 1 + 2 * gens.length = 551 := by rw [hgens_275]
  have hsc_chain := jcSrcColsOCA_chain ac G tags root point (pos.zip fr.cols) gens hsc
  let abBatIt : ItF R_J Ks_J L := ⟨⟨.std (some kJoint)
    (.absorb (ascii "joint-classifier-w2-bat-weights") (ascii "scalar,ordered-source-and-u")),
    ⟨⟨by decide +kernel, by decide +kernel⟩, by
      have h1 : (ascii "joint-classifier-w2-bat-weights").length = 31 := by decide +kernel
      have h2 : (ascii "scalar,ordered-source-and-u").length = 27 := by decide +kernel
      simp only [TItem.len]; omega,
      by simp [rekeyShaped, R_J]⟩⟩, trivial⟩
  let d_ch' := (chainSeg C G [] (G (C.start i0))
    (opsToIts (some kJoint) (jointChildOps kJoint key shield3bOutJointGeo root ⟨oAnc, oCnt, some key⟩) hb_ch)).2
  let d_mask' := (chainSeg C G [] d_ch' (opsToIts (some kJoint) maskOps hb_mk)).2
  let d_eps' := G (C.link d_mask' sq0)
  let d_fold' := (chainSeg C G [] d_eps' (foldRoundPairIts (some kJoint) 1 (by omega : 101 ≤ L) fr.fold.rounds)).2
  let d_w2' := (chainSeg C G [] d_fold' (opsToIts (some kJoint)
    [Op.absorb (ascii "joint-classifier-w2-root-before-source-columns") fr.nextRoot.toList] hb_w2)).2
  let d_chIdx' := (chainSeg C G [] d_w2' (sqRangeIts (by omega : 48 ≤ L) (some kJoint) 6 69)).2
  let d_t3' := (chainSeg C G [] d_chIdx' (opsToIts (some kJoint) (jointT3Ops ptarget gens) hb_t3)).2
  let d_bat0' := G (C.link d_t3' abBatIt)
  let srcLog := (OC.runLog G (jcSrcColsOCA au tags root point (pos.zip fr.cols))).2
  refine ⟨hb_sites, hb_ch, tgt, ts, eps, point, ptarget, pos, gens, sc, tg, ps, t5, w,
    it0, tail, ws_digs, hb_mk, hb_w2, hb_t3, hb_t3all, srcLog,
    hcb, htgt_c, hrd5, hms, hfl_cs.1, hptg_c, hpt_len.1, hpt_len.2,
    hpos_275, hcols_275, hgens_275, hsc_c, hsc, ?_, hsc_chain.2.1, ?_, ?_, ?_,
    heps_val, ?_, hgw, hb2_eq, hws_digs_len, hws_eq,
    habs_cons, h0_root, htail_f, h0_mem.1, h0_mem.2, hbind_log, ?_, htb_bind_abs,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, hchild_st.symm, hchild_key, hchild_ctr, ?_,
    ?_, ?_, ?_, ?_, ?_⟩
  -- 1. openQs membership in srcLog
  · intro o ho v hv
    have ho_zip : o ∈ (pos.zip fr.cols).map Prod.snd := by
      rw [List.map_snd_zip (le_of_eq hpos.symm)]; exact ho
    exact hsc_chain.2.2 o ho_zip v hv
  -- 2. foldDigsL.length = 5
  · have hl_fg : ∀ (ms : List (Fp2 × Fp2)) (tr : Tr),
        (ZK60.Lib.SegmentRun.JTower.foldDigs (liftH G) ms tr).length = ms.length := by
      intro ms; induction ms with
      | nil => intro _; rfl
      | cons _ _ ih => intro _; simp [ZK60.Lib.SegmentRun.JTower.foldDigs, ih]
    have hdigs_eq : ((chainSeg C G [] (G (C.link (chainSeg C G [] (chainSeg C G [] (G (C.start i0))
        (opsToIts (some kJoint) (jointChildOps kJoint key shield3bOutJointGeo root ⟨oAnc, oCnt, some key⟩) hb_ch)).2
        (opsToIts (some kJoint) maskOps hb_mk)).2 (squeezeIt (by omega : 48 ≤ L) (some kJoint) 0)))
        (foldRoundPairIts (some kJoint) 1 (by omega : 101 ≤ L) fr.fold.rounds)).1.filter
        (fun e => FirstJointJCov.sqDigsOf.match_1 (motive := fun _ => Bool) e.1.1.1 (fun _ _ => true) (fun _ => false))).map Prod.snd =
        ZK60.Lib.SegmentRun.JTower.foldDigs (liftH G) fr.fold.rounds
          { state := G (C.link (chainSeg C G [] (chainSeg C G [] (G (C.start i0))
              (opsToIts (some kJoint) (jointChildOps kJoint key shield3bOutJointGeo root ⟨oAnc, oCnt, some key⟩) hb_ch)).2
              (opsToIts (some kJoint) maskOps hb_mk)).2 (squeezeIt (by omega : 48 ≤ L) (some kJoint) 0)),
            counter := 1, key := some kJoint } := by
      have hs := hfl_cs.2.2.2.2.2
      rw [h_t1_eq] at hs
      exact sqDigsOf_eq_some _ _ hs
    rw [hdigs_eq, hl_fg, hrd5]
  -- 3. chIdxDigs.length = 69
  · rw [List.length_map]
    exact (chainSeg_sqRangeIts C G (by omega : 48 ≤ L) 69 (some kJoint) 6 d_w2').1
  -- 4. batDigs.length = 551
  · rw [List.length_map]
    exact (chainSeg_sqRangeIts C G (by omega : 48 ≤ L) 551 (some kJoint) 75 d_bat0').1
  -- 5. draws at { state := d_t3, ... }
  · have hs_w2 : t3.state = d_w2' := by
      change (runOps (liftH G) t2 [Op.absorb (ascii "joint-classifier-w2-root-before-source-columns") fr.nextRoot.toList]).state = d_w2'
      rw [ht3_jops.2.1, hfl_cs.2.2.1, h_t1_eq]
    have h_tr_eq : ({ state := d_t3', counter := (75 : UInt64), key := some kJoint } : Tr) =
        jointT3 (liftH G) t3' ptarget gens := by
      have hs1 : d_t3' = (jointT3 (liftH G) t3' ptarget gens).state := by
        rw [ht4_eq, ht4_cs.2.1, hch_cs.2.1, hs_w2]
      exact tr_eq_of hs1 ht4_ctr.symm ht4_key.symm
    rw [h_tr_eq]; exact hdraws
  -- 6. firstJointOCA au runLog
  · unfold firstJointOCA
    rw [jcOGuard_pos _ hcol, jcOGuard_pos _ hne, hcb]
    dsimp only
    rw [jcOGuard_pos _ hrd, jcOGuard_pos _ hms]
    rw [OC.runLog_bind, ht_mask_cs.1, jOpsOC_run, ← ht_mask_eq]
    dsimp only [jcOBind]
    rw [OC.runLog_bind, hdeps_log.1, jcDrawFieldOC_run, hdf]
    dsimp only
    rw [OC.runLog_bind, hfl_cs.2.1, jcFoldRoundsOC_run, hfl]
    dsimp only
    rw [OC.runLog_bind, ht3_cs.1, ht3_cs.2.1]
    have ht2_key : t2.key = some kJoint := by rw [hfl_cs.2.2.2.1, h_t1_eq]
    rw [OC.runLog_bind, hch_cs.1, jcChIdxOC_run, hch]
    dsimp only
    rw [jcOGuard_pos _ hpos, OC.runLog_bind]
    have hsc_run : OC.run G (jcSrcColsOCA au tags root point (pos.zip fr.cols)) = some gens := by
      rw [jcSrcColsOCA_run ac]; exact hsc
    rw [hsc_run]
    dsimp only
    rw [jcOGuard_pos _ hgl]
    rw [OC.runLog_bind, ht4_cs.1, jOpsOC_run, ← ht4_eq]
    rw [OC.runLog_bind, hdraws_cs.1]
    have h_dr_run : OC.run G (jcDrawsOC (jointT3 (liftH G) t3' ptarget gens)
        (ascii "joint-classifier-w2-bat-weights") ptarget gens true) = some (sc, tg, ps, t5) := by
      rw [jcDrawsOC_run]; exact hdraws
    rw [h_dr_run]
    dsimp only
    simp only [OC.runLog, List.append_nil, List.append_assoc]
    have h_dmask : t_mask_ops.state = d_mask' := ht_mask_st
    have h_dfold : t2.state = d_fold' := by rw [hfl_cs.2.2.1, h_t1_eq]
    have h_dw2 : t3.state = d_w2' := by
      change (runOps (liftH G) t2 [Op.absorb (ascii "joint-classifier-w2-root-before-source-columns") fr.nextRoot.toList]).state = d_w2'
      rw [ht3_jops.2.1, h_dfold]
    have h_dchIdx : t3'.state = d_chIdx' := by rw [hch_cs.2.1, h_dw2]
    have h_dt3 : (jointT3 (liftH G) t3' ptarget gens).state = d_t3' := by rw [ht4_eq, ht4_cs.2.1, h_dchIdx]
    have h_dbat : (Tr.absorb (liftH G) (jointT3 (liftH G) t3' ptarget gens)
        (ascii "joint-classifier-w2-bat-weights") (ascii "scalar,ordered-source-and-u")).state = d_bat0' := by
      have h_ab := jOpsOC_chainSeg C G hC_link
        [Op.absorb (ascii "joint-classifier-w2-bat-weights") (ascii "scalar,ordered-source-and-u")]
        (jointT3 (liftH G) t3' ptarget gens) (fun o ho => by
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at ho; subst ho
          exact hb_t3all _ (List.mem_append_right _ List.mem_cons_self))
      have h_ab_st : (Tr.absorb (liftH G) (jointT3 (liftH G) t3' ptarget gens)
          (ascii "joint-classifier-w2-bat-weights") (ascii "scalar,ordered-source-and-u")).state =
          (chainSeg C G [] (jointT3 (liftH G) t3' ptarget gens).state [abBatIt]).2 := by
        simpa [runOps, opsToItsAt, ht4_key] using h_ab.2.1
      rw [h_ab_st, h_dt3]; rfl
    have ht1_st : t1.state = d_eps' := by rw [h_t1_eq]
    have ht1_key : t1.key = some kJoint := by rw [h_t1_eq]
    have ht1_ctr : t1.counter = 1 := by rw [h_t1_eq]
    have ht2_key : t2.key = some kJoint := by rw [hfl_cs.2.2.2.1, h_t1_eq]
    rw [hchild_st, ht1_st, ht1_key, ht1_ctr, ht2_key, h_dfold, h_dw2, h_dchIdx, h_dt3, h_dbat, ht4_key, ht4_ctr, h12_gens]
    simp only [chainLogSeg, List.nil_append, List.cons_append]
    rfl
  -- 7. traceFirstFromSq at c = 0
  · intro P hP hnc habs_sub hsq_sub hch_sub hmk_sub
    let childIts' := opsToIts (some kJoint) (jointChildOps kJoint key shield3bOutJointGeo root ⟨oAnc, oCnt, some key⟩) hb_ch
    let d_ch' := (chainSeg C G [] (G (C.start i0)) childIts').2
    let maskIts' := opsToIts (some kJoint) maskOps hb_mk
    have htb_mk := traceBackStep_chain C G hP hnc d_ch' maskIts' hmk_sub
    have hlen_mk : maskIts'.length = 2 := rfl
    rw [hlen_mk] at htb_mk
    have habs_mk := absPairsOf_chainSeg_opsToIts C G (some kJoint) maskOps hb_mk hmask_all_abs d_ch'
    have htb_ch := traceBackStep_chain C G hP hnc (G (C.start i0)) childIts'
      (fun q hq => hch_sub q (List.mem_cons_of_mem _ hq))
    have hlen_ch : childIts'.length = 8 := rfl
    rw [hlen_ch] at htb_ch
    have habs_ch := absPairsOf_chainSeg_opsToIts C G (some kJoint)
      (jointChildOps kJoint key shield3bOutJointGeo root ⟨oAnc, oCnt, some key⟩) hb_ch
      (by intro o ho; simp only [jointChildOps, List.mem_cons, List.mem_nil_iff, or_false] at ho
          rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, _, rfl⟩)
      (G (C.start i0))
    have hdc := decChildOps_ops kJoint key root ⟨oAnc, oCnt, some key⟩
    unfold traceFirstFromSq
    dsimp only [Bind.bind, Option.bind, Pure.pure]
    rw [C.ldec_link]; dsimp only [squeezeIt, guard]
    simp only [ite_true, Pure.pure]
    rw [htb_mk]; dsimp only
    rw [habs_mk]; dsimp only
    simp only [maskOps, opsToPairs]
    rw [decMaskOps_ops tgt fr.fold.maskSum]; dsimp only
    rw [htb_ch]; dsimp only
    rw [habs_ch]; dsimp only
    rw [hdc]; dsimp only
    rw [htb_bind_anchor P hP hnc habs_sub hsq_sub]; dsimp only
    exact congrArg some (by rw [← htrial_ctr])
  -- 8. traceFirstFromSq at c = 1..5
  · intro P j hP hnc habs_sub hsq_sub hch_sub hmk_sub heps_sub pre d_pre curPr abCur sqCur d_mid hpre_sub h_abCur_mem
    have hj_lt : j.1 < fr.fold.rounds.length := by omega
    have hcur_eq : fr.fold.rounds[j.1]'hj_lt = curPr := by
      simp [curPr, List.getD_eq_getElem?_getD, hj_lt]
    have hpre_len : pre.length = j.1 := by simp [pre, hj_lt.le]
    have hc_nz : UInt64.ofNat (j.1 + 1) ≠ 0 := by
      intro h
      have := congrArg UInt64.toNat h
      simp at this
      omega
    have hc_rng : 1 ≤ (UInt64.ofNat (j.1 + 1)).toNat ∧ (UInt64.ofNat (j.1 + 1)).toNat ≤ 5 := by
      have hj5 : j.1 < 5 := j.2
      simp [UInt64.toNat_ofNat']; omega
    have hc_m1 : (UInt64.ofNat (j.1 + 1)).toNat - 1 = j.1 := by
      have hj5 : j.1 < 5 := j.2
      simp [UInt64.toNat_ofNat']; omega
    have hpre_c : ∀ m ∈ pre, m.1.Canon ∧ m.2.Canon := fun m hm =>
      hfl_cs.1 m (List.mem_of_mem_take hm)
    have hcur_c : curPr.1.Canon ∧ curPr.2.Canon := by
      rw [← hcur_eq]; exact hfl_cs.1 _ (List.getElem_mem hj_lt)
    unfold traceFirstFromSq
    dsimp only [Bind.bind, Option.bind, Pure.pure]
    have h_itc : (squeezeIt (by omega : 48 ≤ L) (some kJoint) (UInt64.ofNat (j.1 + 1))).1.1 =
        .std (some kJoint) (.squeeze (UInt64.ofNat (j.1 + 1))) := rfl
    rw [C.ldec_link]; dsimp only; rw [h_itc]; dsimp only [guard]
    simp only [ite_true, Pure.pure]
    rw [ite_eq_right_of_eq_false _ _ (eq_false hc_nz),
      ite_eq_left_of_eq_true _ _ (eq_true hc_rng)]
    have htb_1 := traceBackStep_chain C G hP hnc d_pre [abCur]
      (fun q hq => by
        simp only [chainSegQs, List.mem_cons, List.mem_nil_iff, or_false] at hq
        subst hq; exact h_abCur_mem)
    change traceBackStep C P 1 (G (C.link d_pre abCur)) = _ at htb_1
    rw [htb_1]; dsimp only
    simp only [absPairsOf, chainSeg, List.nil_append, abCur, Option.map_some]
    rw [decOneFoldOp_ops curPr.1 curPr.2 hcur_c.1 hcur_c.2]
    dsimp only
    rw [hc_m1, ← hpre_len]
    have htb_pre := traceFoldPairsBack_fds_of_chain C G hP hnc (some kJoint) (by omega : 101 ≤ L)
      pre 1 _ hpre_c hpre_sub
    rw [htb_pre]; dsimp only
    have htb_eps := traceFromAfterEps_of_chain C G P hP hnc kJoint key root oAnc oCnt
      wc ws_digs tgt fr.fold.maskSum (G (C.start i0))
      (chainSeg C G [] (G (C.start i0))
        (opsToIts (some kJoint) (jointChildOps kJoint key shield3bOutJointGeo root ⟨oAnc, oCnt, some key⟩) hb_ch)).2
      (chainSeg C G [] _ (opsToIts (some kJoint) maskOps hb_mk)).2
      (opsToIts (some kJoint) (jointChildOps kJoint key shield3bOutJointGeo root ⟨oAnc, oCnt, some key⟩) hb_ch) rfl rfl
      (fun q hq => hch_sub q (List.mem_cons_of_mem _ hq))
      (opsToIts (some kJoint) maskOps hb_mk) rfl rfl hmk_sub
      (squeezeIt (by omega : 48 ≤ L) (some kJoint) 0) rfl heps_sub
      (htb_bind_anchor P hP hnc habs_sub hsq_sub)
    unfold traceFromAfterEps at htb_eps ⊢
    rw [htb_eps]
    exact congrArg some (by rw [← htrial_ctr] <;> rfl)
  -- 9. traceFirstFromSq at c = 6
  · intro P hP hnc habs_sub hsq_sub hch_sub hmk_sub heps_sub hfold_sub hw2_sub
    unfold traceFirstFromSq
    dsimp only [Bind.bind, Option.bind, Pure.pure]
    have h_it6 : (squeezeIt (by omega : 48 ≤ L) (some kJoint) 6).1.1 = .std (some kJoint) (.squeeze 6) := rfl
    rw [C.ldec_link]; dsimp only; rw [h_it6]; dsimp only [guard]
    simp only [ite_true, Pure.pure]
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by decide : (6 : UInt64) ≠ 0)),
      ite_eq_right_of_eq_false _ _ (eq_false (by decide : ¬ (1 ≤ (6 : UInt64).toNat ∧ (6 : UInt64).toNat ≤ 5)))]
    have htb_w2 := traceBackStep_chain C G hP hnc _
      (opsToIts (some kJoint) [Op.absorb (ascii "joint-classifier-w2-root-before-source-columns") fr.nextRoot.toList] hb_w2)
      hw2_sub
    have h_w2_len : (opsToIts (some kJoint)
        [Op.absorb (ascii "joint-classifier-w2-root-before-source-columns") fr.nextRoot.toList] hb_w2).length = 1 :=
      opsToIts_length _ _ _
    rw [h_w2_len] at htb_w2
    rw [htb_w2]; dsimp only
    rw [absPairsOf_chainSeg_opsToIts C G (some kJoint)
      [Op.absorb (ascii "joint-classifier-w2-root-before-source-columns") fr.nextRoot.toList] hb_w2
      hw2_all_abs _]
    dsimp only [opsToPairs]
    rw [decW2RootOp_ops fr.nextRoot]; dsimp only
    have htb_fold := traceFoldPairsBack_fds_of_chain C G hP hnc (some kJoint) (by omega : 101 ≤ L)
      fr.fold.rounds 1 _ hfl_cs.1 hfold_sub
    rw [hrd5] at htb_fold
    rw [htb_fold]; dsimp only
    have htb_eps := traceFromAfterEps_of_chain C G P hP hnc kJoint key root oAnc oCnt
      wc ws_digs tgt fr.fold.maskSum (G (C.start i0))
      (chainSeg C G [] (G (C.start i0))
        (opsToIts (some kJoint) (jointChildOps kJoint key shield3bOutJointGeo root ⟨oAnc, oCnt, some key⟩) hb_ch)).2
      (chainSeg C G [] _ (opsToIts (some kJoint) maskOps hb_mk)).2
      (opsToIts (some kJoint) (jointChildOps kJoint key shield3bOutJointGeo root ⟨oAnc, oCnt, some key⟩) hb_ch) rfl rfl
      (fun q hq => hch_sub q (List.mem_cons_of_mem _ hq))
      (opsToIts (some kJoint) maskOps hb_mk) rfl rfl hmk_sub
      (squeezeIt (by omega : 48 ≤ L) (some kJoint) 0) rfl heps_sub
      (htb_bind_anchor P hP hnc habs_sub hsq_sub)
    unfold traceFromAfterEps at htb_eps ⊢
    rw [htb_eps]
    exact congrArg some (by rw [← htrial_ctr] <;> rfl)
  -- 10. traceFirstFromSq at c = 75
  · intro P hP hnc habs_sub hsq_sub hch_sub hmk_sub heps_sub hfold_sub hw2_sub hchIdx_sub ht3_sub
    unfold traceFirstFromSq
    dsimp only [Bind.bind, Option.bind, Pure.pure]
    have h_it75 : (squeezeIt (by omega : 48 ≤ L) (some kJoint) 75).1.1 = .std (some kJoint) (.squeeze 75) := rfl
    rw [C.ldec_link]; dsimp only; rw [h_it75]; dsimp only [guard]
    simp only [ite_true, Pure.pure]
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by decide : (75 : UInt64) ≠ 0)),
      ite_eq_right_of_eq_false _ _ (eq_false (by decide : ¬ (1 ≤ (75 : UInt64).toNat ∧ (75 : UInt64).toNat ≤ 5))),
      ite_eq_right_of_eq_false _ _ (eq_false (by decide : (75 : UInt64) ≠ 6))]
    let t3AllOps := jointT3Ops ptarget gens ++
      [Op.absorb (ascii "joint-classifier-w2-bat-weights") (ascii "scalar,ordered-source-and-u")]
    have ht3all_len : t3AllOps.length = 552 := by
      simp only [t3AllOps, List.length_append, jointT3Ops_length, hgens_275, List.length_cons, List.length_nil]
    have ht3_split : opsToIts (some kJoint) t3AllOps hb_t3all =
        opsToIts (some kJoint) (jointT3Ops ptarget gens) hb_t3 ++ [abBatIt] := by
      have aux : ∀ (ops : List Op) (hb1 : ∀ o ∈ ops, _) (hb2 : ∀ o ∈ ops ++
            [Op.absorb (ascii "joint-classifier-w2-bat-weights") (ascii "scalar,ordered-source-and-u")], _),
          opsToIts (some kJoint) (ops ++
            [Op.absorb (ascii "joint-classifier-w2-bat-weights") (ascii "scalar,ordered-source-and-u")]) hb2 =
            opsToIts (some kJoint) ops hb1 ++ [abBatIt] := by
        intro ops
        induction ops with
        | nil => intro _ _; rfl
        | cons o os iho =>
          intro hb1 hb2
          cases o <;> (simp only [List.cons_append, opsToIts]; exact congrArg (_ :: ·) (iho _ _))
      exact aux (jointT3Ops ptarget gens) hb_t3 hb_t3all
    have ht3_seg_eq : (chainSeg C G [] d_chIdx' (opsToIts (some kJoint) t3AllOps hb_t3all)).2 =
        G (C.link (chainSeg C G [] d_chIdx' (opsToIts (some kJoint) (jointT3Ops ptarget gens) hb_t3)).2 abBatIt) := by
      rw [ht3_split, chainSeg_append]; rfl
    have htb_t3 := traceBackStep_chain C G hP hnc d_chIdx' (opsToIts (some kJoint) t3AllOps hb_t3all) ht3_sub
    rw [opsToIts_length, ht3all_len] at htb_t3
    rw [← ht3_seg_eq, htb_t3]; dsimp only
    have ht3_all_abs : ∀ o ∈ t3AllOps, ∃ l x, o = Op.absorb l x := by
      intro o ho
      rcases List.mem_append.mp ho with h1 | h2
      · exact jointT3Ops_all_absorb ptarget gens o h1
      · simp only [List.mem_cons, List.mem_nil_iff, or_false] at h2; subst h2; exact ⟨_, _, rfl⟩
    rw [absPairsOf_chainSeg_opsToIts C G (some kJoint) t3AllOps hb_t3all ht3_all_abs _]
    dsimp only
    have hops_pairs : opsToPairs t3AllOps =
        (ascii "joint-classifier-scalar-target", [ptarget].flatMap Fp2.toBytes) ::
        (gens.flatMap fun g =>
          [(ascii "joint-classifier-sampled-source-index", le64 (UInt64.ofNat g.1)),
           (ascii "joint-classifier-authenticated-source-and-u", [g.2.1, g.2.2].flatMap Fp2.toBytes)]) ++
        [(ascii "joint-classifier-w2-bat-weights", ascii "scalar,ordered-source-and-u")] := by
      have aux : ∀ (gs : List (ℕ × Fp2 × Fp2)),
          opsToPairs ((gs.flatMap fun g =>
            [Op.absorb (ascii "joint-classifier-sampled-source-index") (le64 (UInt64.ofNat g.1)),
             Op.absorb (ascii "joint-classifier-authenticated-source-and-u") ([g.2.1, g.2.2].flatMap Fp2.toBytes)]) ++
            [Op.absorb (ascii "joint-classifier-w2-bat-weights") (ascii "scalar,ordered-source-and-u")]) =
          (gs.flatMap fun g =>
            [(ascii "joint-classifier-sampled-source-index", le64 (UInt64.ofNat g.1)),
             (ascii "joint-classifier-authenticated-source-and-u", [g.2.1, g.2.2].flatMap Fp2.toBytes)]) ++
          [(ascii "joint-classifier-w2-bat-weights", ascii "scalar,ordered-source-and-u")] := by
        intro gs
        rw [opsToPairs_append, opsToPairs_flatMap]
        rfl
      simp only [t3AllOps, jointT3Ops, List.cons_append, opsToPairs, aux]
    rw [hops_pairs]
    rw [decJointT3DrawsOps_of_pairs ptarget hptg_c gens hgens_275
      (decJointT3Pairs_of_gens 275 gens hgens_275 hsc_c)]
    dsimp only
    have htb_chIdx := traceBackStep_chain C G hP hnc _
      (sqRangeIts (by omega : 48 ≤ L) (some kJoint) 6 69) hchIdx_sub
    have hchIdx_rlen : (sqRangeIts (by omega : 48 ≤ L) (some kJoint) 6 69).length = 69 := by
      simp [sqRangeIts]
    rw [hchIdx_rlen] at htb_chIdx
    rw [htb_chIdx]; dsimp only
    have hchIdx_digs := (chainSeg_sqRangeIts C G (by omega : 48 ≤ L) 69 (some kJoint) 6 d_w2').2
    rw [hchIdx_digs]; dsimp only
    have htb_w2 := traceBackStep_chain C G hP hnc _
      (opsToIts (some kJoint) [Op.absorb (ascii "joint-classifier-w2-root-before-source-columns") fr.nextRoot.toList] hb_w2)
      hw2_sub
    have h_w2_len : (opsToIts (some kJoint)
        [Op.absorb (ascii "joint-classifier-w2-root-before-source-columns") fr.nextRoot.toList] hb_w2).length = 1 :=
      opsToIts_length _ _ _
    rw [h_w2_len] at htb_w2
    rw [htb_w2]; dsimp only
    rw [absPairsOf_chainSeg_opsToIts C G (some kJoint)
      [Op.absorb (ascii "joint-classifier-w2-root-before-source-columns") fr.nextRoot.toList] hb_w2
      hw2_all_abs _]
    dsimp only [opsToPairs]
    rw [decW2RootOp_ops fr.nextRoot]; dsimp only
    have htb_fold := traceFoldPairsBack_fds_of_chain C G hP hnc (some kJoint) (by omega : 101 ≤ L)
      fr.fold.rounds 1 _ hfl_cs.1 hfold_sub
    rw [hrd5] at htb_fold
    rw [htb_fold]; dsimp only
    have htb_eps := traceFromAfterEps_of_chain C G P hP hnc kJoint key root oAnc oCnt
      wc ws_digs tgt fr.fold.maskSum (G (C.start i0))
      (chainSeg C G [] (G (C.start i0))
        (opsToIts (some kJoint) (jointChildOps kJoint key shield3bOutJointGeo root ⟨oAnc, oCnt, some key⟩) hb_ch)).2
      (chainSeg C G [] _ (opsToIts (some kJoint) maskOps hb_mk)).2
      (opsToIts (some kJoint) (jointChildOps kJoint key shield3bOutJointGeo root ⟨oAnc, oCnt, some key⟩) hb_ch) rfl rfl
      (fun q hq => hch_sub q (List.mem_cons_of_mem _ hq))
      (opsToIts (some kJoint) maskOps hb_mk) rfl rfl hmk_sub
      (squeezeIt (by omega : 48 ≤ L) (some kJoint) 0) rfl heps_sub
      (htb_bind_anchor P hP hnc habs_sub hsq_sub)
    unfold traceFromAfterEps at htb_eps ⊢
    rw [htb_eps]
    exact congrArg some (by rw [← htrial_ctr] <;> rfl)
  -- 11. opsToIts t3All = t3Its ++ [abBatIt]
  · have aux : ∀ (ops : List Op) (hb1 : ∀ o ∈ ops, _) (hb2 : ∀ o ∈ ops ++
        [Op.absorb (ascii "joint-classifier-w2-bat-weights") (ascii "scalar,ordered-source-and-u")], _),
      opsToIts (some kJoint) (ops ++
        [Op.absorb (ascii "joint-classifier-w2-bat-weights") (ascii "scalar,ordered-source-and-u")]) hb2 =
        opsToIts (some kJoint) ops hb1 ++ [abBatIt] := by
      intro ops
      induction ops with
      | nil => intro _ _; rfl
      | cons o os iho =>
        intro hb1 hb2
        cases o <;> (simp only [List.cons_append, opsToIts]; exact congrArg (_ :: ·) (iho _ _))
    exact aux (jointT3Ops ptarget gens) hb_t3 hb_t3all
  -- 12. sqDs 551 = batDigs
  · rw [← h12_gens]
    let tr_bat0 : Tr := { state := d_bat0', counter := 75, key := some kJoint }
    exact (chainSeg_sqRangeIts_sqDs C G hC_link (by omega : 48 ≤ L) (1 + 2 * gens.length) tr_bat0).symm
  -- 13. Tr.absorb ... (scalar,ordered-source-and-u)
  · let tr_w2r : Tr := { state := (chainSeg C G [] d_chIdx' (opsToIts (some kJoint) (jointT3Ops ptarget gens) hb_t3)).2, counter := 75, key := some kJoint }
    have h_ab := jOpsOC_chainSeg C G hC_link
      [Op.absorb (ascii "joint-classifier-w2-bat-weights") (ascii "scalar,ordered-source-and-u")]
      tr_w2r
      (fun o ho => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at ho; subst ho
        exact hb_t3all _ (List.mem_append_right _ List.mem_cons_self))
    have hs1 : (Tr.absorb (liftH G) tr_w2r
        (ascii "joint-classifier-w2-bat-weights") (ascii "scalar,ordered-source-and-u")).state =
        G (C.link d_t3' abBatIt) := by
      have h1 : (runOps (liftH G) tr_w2r
          [Op.absorb (ascii "joint-classifier-w2-bat-weights") (ascii "scalar,ordered-source-and-u")]).state =
          (chainSeg C G [] tr_w2r.state _).2 := h_ab.2.1
      dsimp only [runOps, opsToItsAt, opsToIts, chainSeg] at h1
      rw [h1]
    exact tr_eq_of hs1.symm rfl rfl
  -- 14. runOps t3' (jointT3Ops ptarget gens)
  · let tr_chIdx : Tr := { state := (chainSeg C G [] d_w2' (sqRangeIts (by omega) (some kJoint) 6 69)).2, counter := 75, key := some kJoint }
    have hs_eq : (runOps (liftH G) tr_chIdx (jointT3Ops ptarget gens)).state =
        (chainSeg C G [] (chainSeg C G [] d_w2' (sqRangeIts (by omega) (some kJoint) 6 69)).2
          (opsToIts (some kJoint) (jointT3Ops ptarget gens) hb_t3)).2 := by
      have h2 := jOpsOC_chainSeg C G hC_link (jointT3Ops ptarget gens) tr_chIdx hb_t3
      have h3 : opsToItsAt (some kJoint) (75 : UInt64) (jointT3Ops ptarget gens) hb_t3 =
          opsToIts (some kJoint) (jointT3Ops ptarget gens) hb_t3 :=
        opsToItsAt_of_all_absorb _ _ _ hb_t3 (jointT3Ops_all_absorb ptarget gens)
      rw [h3] at h2
      exact h2.2.1
    have hkc := runOps_absorb_key_ctr (liftH G) (jointT3Ops ptarget gens)
      tr_chIdx (jointT3Ops_all_absorb ptarget gens)
    exact tr_eq_of hs_eq.symm hkc.2.symm hkc.1.symm
  -- 15. foldRounds
  · let tr_fold : Tr := { state := (chainSeg C G [] d_eps' (foldRoundPairIts (some kJoint) 1 (by omega : 101 ≤ L) fr.fold.rounds)).2, counter := 6, key := some kJoint }
    have h_t2_eq : tr_fold = t2 := by
      refine tr_eq_of ?_ ?_ ?_
      · rw [hfl_cs.2.2.1, h_t1_eq]
      · rw [hfl_cs.2.2.2.2.1, hrd5, h_t1_eq]; rfl
      · rw [hfl_cs.2.2.2.1, h_t1_eq]
    change ZK60.B6b.TowerExec.foldRounds (liftH G) fr.fold.rounds [] (fr.fold.maskSum.add (eps.mul tgt))
      { state := d_eps', counter := 1, key := some kJoint } [] = some (point, ptarget, tr_fold, [])
    conv_rhs => rw [← hc'_nil]
    rw [h_t2_eq, ← h_t1_eq]; exact hfl
  -- 16. challengeIndices
  · let tr_w2 : Tr := { state := (chainSeg C G [] d_fold' (opsToIts (some kJoint) [Op.absorb (ascii "joint-classifier-w2-root-before-source-columns") fr.nextRoot.toList] hb_w2)).2, counter := 6, key := some kJoint }
    have h_t3_eq : tr_w2 = t3 := by
      refine tr_eq_of ?_ ht3_ctr.symm ht3_key.symm
      change _ = (runOps (liftH G) t2 [Op.absorb (ascii "joint-classifier-w2-root-before-source-columns") fr.nextRoot.toList]).state
      rw [ht3_jops.2.1, hfl_cs.2.2.1, h_t1_eq]
    let tr_chIdx2 : Tr := { state := (chainSeg C G [] d_w2' (sqRangeIts (by omega : 48 ≤ L) (some kJoint) 6 69)).2, counter := 75, key := some kJoint }
    have h_t3'_eq : tr_chIdx2 = t3' := by
      refine tr_eq_of ?_ hch_cs.2.2.2.1.symm hch_cs.2.2.1.symm
      rw [hch_cs.2.1]
      change (chainSeg C G [] (chainSeg C G [] d_fold' (opsToIts (some kJoint)
        [Op.absorb (ascii "joint-classifier-w2-root-before-source-columns") fr.nextRoot.toList] hb_w2)).2 _).2 =
        (chainSeg C G [] t3.state _).2
      have hs : t3.state = (chainSeg C G [] d_fold' (opsToIts (some kJoint)
          [Op.absorb (ascii "joint-classifier-w2-root-before-source-columns") fr.nextRoot.toList] hb_w2)).2 := by
        show (runOps (liftH G) t2 [Op.absorb (ascii "joint-classifier-w2-root-before-source-columns") fr.nextRoot.toList]).state = _
        rw [ht3_jops.2.1, hfl_cs.2.2.1, h_t1_eq]
      rw [hs]
    change Tr.challengeIndices (liftH G) tr_w2 sJ.checks sJ.domain = some (pos, tr_chIdx2)
    rw [h_t3_eq, h_t3'_eq]; exact hch
  -- 17. foldDigsL = foldDigs ...
  · have hs := hfl_cs.2.2.2.2.2
    rw [h_t1_eq] at hs
    exact sqDigsOf_eq_some _ _ hs
  -- 18. chIdxDigs = sqDs 69
  · rw [show (69 : ℕ) = pos.length / 4 + 1 from by rw [hpos_275]]
    have h18 := chainSeg_sqRangeIts_sqDs C G hC_link (by omega : 48 ≤ L) (pos.length / 4 + 1)
      { state := d_w2', counter := 6, key := some kJoint }
    simpa only [d_w2', d_fold', d_eps', d_mask', d_ch', maskOps, sq0] using h18
  -- 19. t_m and t_m.squeeze
  · dsimp only
    have h_ch_eq : ({ state := d_ch', counter := (0 : UInt64), key := some kJoint } : Tr) = child :=
      tr_eq_of hchild_st.symm hchild_ctr.symm hchild_key.symm
    rw [h_ch_eq]
    let tr_tm : Tr := { state := d_mask', counter := 0, key := some kJoint }
    have h_tm_eq : Tr.absorbFp2 (liftH G) (Tr.absorbFp2 (liftH G) child
        (ascii "joint-classifier-fold-target") [tgt])
        (ascii "joint-classifier-fold-mask-sum") [fr.fold.maskSum] = tr_tm :=
      tr_eq_of ht_mask_st ht_mask_ctr ht_mask_key
    refine ⟨h_tm_eq, ?_⟩
    change Tr.squeeze (liftH G) t_mask_ops = _
    apply Prod.ext
    · change (Tr.squeeze (liftH G) t_mask_ops).1 = _
      rw [h_t1_eq] at hdr1
      exact (congrArg Tr.state hdr1.2).symm
    · rw [← h_t1_eq]
      exact hdr1.2.symm



end Chain

/-! ## Non-vacuity -/

section NonVac

/-- `firstJointR` refuses an empty site list (at every leaf rule). -/
theorem firstJointR_nil (lr : LeafRule) (H : HIn → Dig) (tags : Role → MTag) (C : JointCfg) (child : Tr)
    (ws : List Fp2) (root : Dig) (fr : LaterP) : firstJointR lr H tags C [] child ws root fr = none := by
  unfold firstJointR
  simp

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := LeafRule
  premises _ := ([] : List SiteJ) = []
  honestAccepts lr := (∀ (H : HIn → Dig) (tags : Role → MTag) (C : JointCfg) (child : Tr) (ws : List Fp2)
      (root : Dig) (fr : LaterP), firstJointR lr H tags C [] child ws root fr = none)
    ∧ ¬ (([] : List SiteJ) ≠ [])

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec.lrV2, rfl, firstJointR_nil _, fun h => h rfl⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.CenFjChSJ
