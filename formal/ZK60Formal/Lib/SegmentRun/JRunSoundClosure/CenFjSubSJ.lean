/-
Profile J v2 (D109), the reduction lane, the first rung, part 6: **an accepting first rung at S with a false wide site
lies in the cover event** (the twin of `FirstJointJCov.jointFirstBad_sub_ev_joint` at S's families, S's extracted
tables and a contract authenticator).

* **`jointFirstBad_sub_ev_jointS`**: `JointFirstBadS … G → Ev_jointS … G`. The proof is v1's, with the column loop
  `jcSrcColsOCA au` (its chain facts from `CenFjChSJ.firstJointOCA_chain`), the extracted table `jointSrcVS` and its
  link `CenSrcSJ.srcColsS_link` (the Merkle queries of an accepted column at the salted encoding are in the check's
  log: the contract's `oqS`), and the W2 reader at `Vw2AS`.

Premises: v1's (the pre-computation `PreOC` matching the run and keeping the W2 table), the authenticator contract
`AuContract au lrV2 (oqS _)` and the salted fits. None carries a conclusion.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the contract's instance at S exists (`CenAuSJ.auContract_S` at
`L = 384`); failure control: the authenticator that accepts everything violates it (`CenAuSJ.fx_auTrue_not`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.CenFjChSJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.CenFjEvSJ
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.auxLemma false
set_option maxHeartbeats 1200000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.CenFjSubSJ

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
open ZK60.Lib.SegmentRun.JTowerSound.LaterRecvA (cutAt_any_lbl)
open ZK60.Lib.SegmentRun.JTowerSound.LaterJ (ljCol)
open ZK60.Lib.SegmentRun.JTowerSound.LaterWeights (rowBits dotK)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwRung (AuOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CenAuSJ (OqF AuContract oqS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CenFjOCSJ
open ZK60.Lib.SegmentRun.JRunSoundClosure.CenFjBadSJ
open ZK60.Lib.SegmentRun.JRunSoundClosure.CenXSJ (XEvS xEvS_bound xLatS encS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CenSrcSJ (jointSrcVS jointSrcUS Vw2AS srcColsS_link)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CenLatJSJ (W2GoodJS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CenVerSJ (iJTL_verify jointVerifyXR_ok_iff firstJointR_eq_some_iff)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FamLJ (iRL iBTL iJTL)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RtIncLJ (RtIncL)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule lrV2 firstJointR laterChainR srcColsR)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CenFjChSJ (firstJointOCA_chain)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CenFjEvSJ
open private chainSeg_filter_sq_pair chainSeg_fst_append chainSeg_snd_append foldl_fents_congr jointSrcFlat_agree
  list_split_at list_take_zip mem_map_fst_of_chainLogSeg psOf_canon sqRangeIts_getElem sqRangeIts_length
  sqRangeIts_mem_chainSegQs sqRangeIts_widePts_vals from ZK60Formal.Lib.SegmentRun.JTowerSound.FirstJointJCov
open scoped ENNReal
open Finset

section Sub

set_option maxHeartbeats 4800000 in
/-- **Joint first-rung cover inclusion**: `JointFirstBad` on the extracted `jointSrcFlat` table implies
`Ev_joint`. -/
theorem jointFirstBad_sub_ev_jointS {PB : Type} {Vi : IncV} {p : RtPart} {L : ℕ} {Hdr : Type}
    {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]
    (U : K) (hU : U ^ 2 = algebraMap GF K 7)
    (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (hL384 : 384 ≤ L) (hr : 32 + 8 * sJ.lanes ≤ L) (hL2 : 32 + 8 * s2J.lanes ≤ L)
    {au : AuOC L} (ac : AuContract au lrV2 (oqS (by omega : 64 ≤ L)))
    (key : Option Dig) (domain : List UInt8) (V : PublicInstance PB)
    (base : Entry (Layout PB)) (hw : Hdr → ClsHdrW) (s : ClsStmt Hdr)
    (Ic : RtIncL lrV2 L (fun _ : Unit => Vi) (fun _ => gIn V) p)
    (Adv : OC (QB L) Dig (List (List UInt8)))
    (PreOC : List (List UInt8) → OC (QB L) Dig (Option (Tr × Dig × List SiteJ × LaterP)))
    (hPre_match : ∀ G
      (T : RunTrace (iEH (entryAt base domain key hw s) G) (iRL lrV2 V Ic G) (iB V G) (iI V G)
        (iBTL lrV2 V G) (iJTL lrV2 V G) blocks (Adv.run G))
      (fr : LaterP) (tail : LaterTail),
      decodeJoint shield3bOutJointGeo T.proof = some (fr, tail) →
      (PreOC (Adv.run G)).run G = some (T.tr2, T.root, T.wc, fr))
    (hPre_w2 : ∀ G
      (T : RunTrace (iEH (entryAt base domain key hw s) G) (iRL lrV2 V Ic G) (iB V G) (iI V G)
        (iBTL lrV2 V G) (iJTL lrV2 V G) blocks (Adv.run G))
      (fr : LaterP) (tail : LaterTail),
      decodeJoint shield3bOutJointGeo T.proof = some (fr, tail) →
      Vw2AS V.tags L (by omega) U s2J.role s2J.codeLog s2J.rowVars s2J.rows s2J.lanes hL2 ((Adv.bind PreOC).runLog G).2 fr.nextRoot =
        Vw2AS V.tags L (by omega) U s2J.role s2J.codeLog s2J.rowVars s2J.rows s2J.lanes hL2 (Adv.runLog G).2 fr.nextRoot)
    (e2J : ℕ) {ι : Type} [Nonempty ι] (C : ChainEncF ι (ItF R_J Ks_J L) (QB L) Dig)
    (hC_link : ∀ d (it : ItF R_J Ks_J L), (C.link d it).1 = it.1.1.nkey ∧ (C.link d it).2.1 = NIt.nbytes d it.1.1)
    (i0 : ι) (hLJ : (startMsg (ascii jointOpening)).length ≤ L)
    (hC_start : C.start i0 = (some V.jointKey, ⟨startMsg (ascii jointOpening), hLJ⟩))
    (G : QB L → Dig) :
    let A_xev := Adv.bind PreOC
    let r_xev : Option (Tr × Dig × List SiteJ × LaterP) → Dig :=
      fun res => match res with | some (_, root, _, _) => root | none => zeroDig
    let X : (QB L → Dig) → ℕ → K := fun G =>
      jointSrcFlat U (jointSrcVS (K := K) V.tags L (by omega) hr
        (cutAt absAny (r_xev (A_xev.run G)) (A_xev.runLog G).2)
        (r_xev (A_xev.run G)))
    JointFirstBadS U (by omega) hL2 key domain V base hw s Ic Adv e2J jcsEv X G →
      Ev_jointS U hbij (by omega) (by omega) hr hL2 au V.tags V.jointKey e2J V.nttLog C Adv PreOC G := by
  intro A_xev r_xev X hbad
  by_contra hnev
  unfold Ev_jointS at hnev
  dsimp only at hnev
  push Not at hnev
  rcases hnev with ⟨hnBind, hnFirst, hnColl, hnFresh, hnXEv⟩
  set Ls := (jfCheckOCA au Adv PreOC V.tags V.jointKey V.nttLog).runLog G |>.2
  have hL : ∀ e ∈ Ls, e.2 = G e.1 := mem_runLog_snd G _
  have hnc : NoCollL Ls := noCollL_of_not_coll _ G (fun ⟨a, ha, b, hb, hne, heq⟩ => hnColl a ha b hb hne heq)
  have hng_tgt : ¬ FreshHitQ C.tgtF Ls := fun h => hnFresh (tgtF_sub_F_joint C Ls h)
  rcases hbad with ⟨T, fr, tail, trial, child, ws, b2, terminal, hdec, hbind, hfirst, _, _, _, _, hbg, hnw⟩
  have hpre_run : (PreOC (Adv.run G)).run G = some (T.tr2, T.root, T.wc, fr) :=
    hPre_match G T fr tail hdec
  have hAxev_run : A_xev.run G = some (T.tr2, T.root, T.wc, fr) := by
    simp only [A_xev, OC.run_bind, hpre_run]
  have hr_eq : r_xev (A_xev.run G) = T.root := by
    rw [hAxev_run]
  have hkey_ex : ∃ outerKey, T.tr2.key = some outerKey := by
    cases hk : T.tr2.key with
    | none =>
      exfalso
      unfold bindJoint at hbind
      rw [hk] at hbind
      cases hbind
    | some outerKey => exact ⟨outerKey, rfl⟩
  obtain ⟨outerKey, houterKey⟩ := hkey_ex
  have heval : WideExec.projectWide T.c = some T.wc := T.heval
  obtain ⟨hwc_len, hwc_props⟩ := projectWide_site_props heval
  have hbind_props : 54 = 54 ∧ T.wc.length = 54 ∧ ∀ c ∈ T.wc, c.terms.length ≤ 3 :=
    ⟨rfl, hwc_len, fun c hc => by
      obtain ⟨i, hi⟩ := exists_mem_zipIdx_of_mem T.wc 0 c hc
      exact (hwc_props (c, i) hi).2.2.2.1⟩
  have hbindOC_run : (bindJointOC (L := L) V.jointKey shield3bOutJointGeo 54 T.tr2 T.root T.wc).run G =
      some (trial, child, ws) := by
    rw [bindJointOC_run G V.jointKey shield3bOutJointGeo 54 T.tr2 T.root T.wc hbind_props]
    exact hbind
  have hLs_eq : Ls = (A_xev.runLog G).2 ++
      ((bindJointOC (L := L) V.jointKey shield3bOutJointGeo 54 T.tr2 T.root T.wc).runLog G).2 ++
      ((firstJointOCA au V.tags (attachmentCfg V.jointKey V.nttLog) T.wc child ws T.root fr).runLog G).2 := by
    change ((A_xev.bind (jfCheckVA au V.tags V.jointKey V.nttLog)).runLog G).2 = _
    rw [OC.runLog_bind G A_xev, hAxev_run]
    dsimp only [jfCheckVA]
    rw [OC.runLog_bind G (bindJointOC V.jointKey shield3bOutJointGeo 54 T.tr2 T.root T.wc),
      hbindOC_run, List.append_assoc]
  obtain ⟨hb_sites, hb_ch, tgt, ts, eps, point, ptarget, pos, gens, sc, tg, ps, t5, w,
    it0, tail_its, ws_digs, hb_mk, hb_w2, hb_t3, hb_t3all, srcLog,
    hcb, htgt_c, hrd5, hms, hfold_c, hptg_c, hpt_len, hpt_c, hpos_275, hcols_275, hgens_275, hgens_c,
    hsc, hsrc_openQs, hsrc_log, hfold_len, hchIdx_len, hbat_len, heps_val, hdraws, hgw, hb2_eq,
    hws_digs_len, hws_eq, habs_cons, h0_root, htail_f, hit0_key, hit0_root,
    hbind_log, hfirst_log, htb_bind_abs, htb_0, htb_15, htb_6, htb_75, ht3all_its, hsq_bat, hbat0_eq,
    hd_ch_eq, hch_key, hch_ctr, h_t3_eq, hfl_tr, hch_tr, hfoldDigs_eq, hchIdxDigs_eq, h_tm_eq⟩ :=
    firstJointOCA_chain ac C G hC_link hL384 hLJ i0 V.jointKey hC_start V.tags V.nttLog
      T.c T.wc heval T.tr2 outerKey houterKey T.root trial child ws hbind fr b2 hfirst
  let absIts := opsToIts (some outerKey) (bindSitesOps T.wc T.root) hb_sites
  let sqIts := sqRangeIts (by omega : 48 ≤ L) (some outerKey) T.tr2.counter 54
  let d_abs := (chainSeg C G [] T.tr2.state absIts).2
  let d_ch0 := G (C.start i0)
  let childIts := opsToIts (some V.jointKey) (jointChildOps V.jointKey outerKey shield3bOutJointGeo T.root trial) hb_ch
  let d_ch := (chainSeg C G [] d_ch0 childIts).2
  let maskIts := opsToIts (some V.jointKey)
    [.absorb (ascii "joint-classifier-fold-target") ([tgt].flatMap Fp2.toBytes),
     .absorb (ascii "joint-classifier-fold-mask-sum") ([fr.fold.maskSum].flatMap Fp2.toBytes)] hb_mk
  let d_mask := (chainSeg C G [] d_ch maskIts).2
  let epsIt := squeezeIt (by omega : 48 ≤ L) (some V.jointKey) 0
  let d_eps := G (C.link d_mask epsIt)
  let foldIts := foldRoundPairIts (some V.jointKey) 1 (by omega : 101 ≤ L) fr.fold.rounds
  let d_fold := (chainSeg C G [] d_eps foldIts).2
  let w2Its := opsToIts (some V.jointKey)
    [.absorb (ascii "joint-classifier-w2-root-before-source-columns") fr.nextRoot.toList] hb_w2
  let d_w2 := (chainSeg C G [] d_fold w2Its).2
  let chIdxIts := sqRangeIts (by omega : 48 ≤ L) (some V.jointKey) 6 69
  let d_chIdx := (chainSeg C G [] d_w2 chIdxIts).2
  let t3Its := opsToIts (some V.jointKey) (jointT3Ops ptarget gens) hb_t3
  let d_t3 := (chainSeg C G [] d_chIdx t3Its).2
  let abBatIt : ItF R_J Ks_J L := ⟨⟨.std (some V.jointKey)
    (.absorb (ascii "joint-classifier-w2-bat-weights") (ascii "scalar,ordered-source-and-u")),
    ⟨⟨by decide +kernel, by decide +kernel⟩, by
      have h1 : (ascii "joint-classifier-w2-bat-weights").length = 31 := by decide +kernel
      have h2 : (ascii "scalar,ordered-source-and-u").length = 27 := by decide +kernel
      simp only [TItem.len]; omega,
      by simp [rekeyShaped, R_J]⟩⟩, trivial⟩
  let d_bat0 := G (C.link d_t3 abBatIt)
  let batIts := sqRangeIts (by omega : 48 ≤ L) (some V.jointKey) 75 551
  let foldDigsL := ((chainSeg C G [] d_eps foldIts).1.filter
    (fun e => FirstJointJCov.sqDigsOf.match_1 (motive := fun _ => Bool) e.1.1.1 (fun _ _ => true) (fun _ => false))).map Prod.snd
  let chIdxDigs := (chainSeg C G [] d_w2 chIdxIts).1.map Prod.snd
  let batDigs := (chainSeg C G [] d_bat0 batIts).1.map Prod.snd
  have hmem_bind : ∀ e ∈ ((bindJointOC (L := L) V.jointKey shield3bOutJointGeo 54 T.tr2 T.root T.wc).runLog G).2, e ∈ Ls :=
    fun e he => by rw [hLs_eq]; exact List.mem_append_left _ (List.mem_append_right _ he)
  have hmem_first : ∀ e ∈ ((firstJointOCA au V.tags (attachmentCfg V.jointKey V.nttLog) T.wc child ws T.root fr).runLog G).2, e ∈ Ls :=
    fun e he => by rw [hLs_eq]; exact List.mem_append_right _ he
  have habs_Ls : ∀ q ∈ chainSegQs C G T.tr2.state absIts, q ∈ Ls.map Prod.fst :=
    mem_map_fst_of_chainLogSeg C G (fun e he => hmem_bind e (by rw [hbind_log]; exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ he)))) rfl
  have hsq_Ls : ∀ q ∈ chainSegQs C G d_abs sqIts, q ∈ Ls.map Prod.fst :=
    mem_map_fst_of_chainLogSeg C G (fun e he => hmem_bind e (by rw [hbind_log]; exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ he)))) rfl
  have hstart_Ls : C.start i0 ∈ Ls.map Prod.fst := by
    refine List.mem_map.mpr ⟨(C.start i0, d_ch0), hmem_bind _ ?_, rfl⟩
    rw [hbind_log]; exact List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)
  have hch_Ls : ∀ q ∈ chainSegQs C G d_ch0 childIts, q ∈ Ls.map Prod.fst :=
    mem_map_fst_of_chainLogSeg C G (fun e he => hmem_bind e (by rw [hbind_log]; exact List.mem_append_right _ he)) rfl
  have hmk_Ls : ∀ q ∈ chainSegQs C G d_ch maskIts, q ∈ Ls.map Prod.fst :=
    mem_map_fst_of_chainLogSeg C G (fun e he => hmem_first e (by rw [hfirst_log]; exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ he))))))))) rfl
  have heps_Ls : C.link d_mask epsIt ∈ Ls.map Prod.fst := by
    refine List.mem_map.mpr ⟨(C.link d_mask epsIt, d_eps), hmem_first _ ?_, rfl⟩
    rw [hfirst_log]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)))))))
  have hfold_Ls : ∀ q ∈ chainSegQs C G d_eps foldIts, q ∈ Ls.map Prod.fst :=
    mem_map_fst_of_chainLogSeg C G (fun e he => hmem_first e (by rw [hfirst_log]; exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ he)))))))) rfl
  have hw2_Ls : ∀ q ∈ chainSegQs C G d_fold w2Its, q ∈ Ls.map Prod.fst :=
    mem_map_fst_of_chainLogSeg C G (fun e he => hmem_first e (by rw [hfirst_log]; exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ he))))))) rfl
  have hchIdx_Ls : ∀ q ∈ chainSegQs C G d_w2 chIdxIts, q ∈ Ls.map Prod.fst :=
    mem_map_fst_of_chainLogSeg C G (fun e he => hmem_first e (by rw [hfirst_log]; exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ he)))))) rfl
  have hsrc_Ls : ∀ e ∈ srcLog, e ∈ Ls :=
    fun e he => hmem_first e (by rw [hfirst_log]; exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ he))))
  have ht3_Ls : ∀ q ∈ chainSegQs C G d_chIdx t3Its, q ∈ Ls.map Prod.fst :=
    mem_map_fst_of_chainLogSeg C G (fun e he => hmem_first e (by rw [hfirst_log]; exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ he)))) rfl
  have hbat0_Ls : C.link d_t3 abBatIt ∈ Ls.map Prod.fst := by
    refine List.mem_map.mpr ⟨(C.link d_t3 abBatIt, d_bat0), hmem_first _ ?_, rfl⟩
    rw [hfirst_log]
    exact List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)
  have hbat_Ls : ∀ q ∈ chainSegQs C G d_bat0 batIts, q ∈ Ls.map Prod.fst :=
    mem_map_fst_of_chainLogSeg C G (fun e he => hmem_first e (by rw [hfirst_log]; exact List.mem_append_right _ he)) rfl
  let V_mat := jointSrcVS (K := K) V.tags L (by omega) hr (cutAt absAny T.root (A_xev.runLog G).2) T.root
  let u_mat := jointSrcUS V.tags L (by omega) U hr (cutAt absAny T.root (A_xev.runLog G).2) T.root
  have hV_mat_eq : V_mat = jointSrcVS (K := K) V.tags L (by omega) hr
      (cutAt absAny (r_xev (A_xev.run G)) (A_xev.runLog G).2) (r_xev (A_xev.run G)) := by
    rw [hr_eq]
  have hnsf : ¬ FirstSrcGood (encJ U) eJ (padC (jointSiteC U T.wc) 54) (jointSiteV U T.wc) V_mat := by
    intro hfg
    apply hnw
    have hfg' : FirstSrcGood (encJ U) eJ (jointSiteC U T.wc) (jointSiteV U T.wc) V_mat :=
      ⟨hfg.1, fun q => by simpa [padC] using hfg.2 q⟩
    have hwt := wideTrue_of_firstSrcGood U hU T.c T.wc heval V_mat (X G)
      (fun row hrow col hcol => by
        show jointSrcFlat U (jointSrcVS (K := K) V.tags L (by omega) hr
          (cutAt absAny (r_xev (A_xev.run G)) (A_xev.runLog G).2) (r_xev (A_xev.run G))) (row * sJ.width + col) = _
        rw [← hV_mat_eq]
        exact jointSrcFlat_agree U V_mat row hrow col hcol)
      hfg'
    exact hwt
  let θ : Fin 54 → K := fun q => (challengeFp2Of (ws_digs.getD q.1 zeroDig)).toK U
  have hθ_ws : ∀ q : Fin 54, θ q = (ws.getD q.1 Fp2.zero).toK U := by
    intro q
    have hq_lt : q.1 < ws_digs.length := by omega
    dsimp only [θ]
    rw [hws_eq, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem hq_lt, Option.map_some, Option.getD_some]
    rfl
  by_cases hfg_good : (firstRung (encJ U) eJ 5 (padC (jointSiteC U T.wc) 54) θ
      (jfUw sJ.width sJ.pads sJ.maskWords) (LaterJ.ljSrc sJ.width sJ.pads)
      (LaterJ.ljUp sJ.width sJ.pads sJ.maskWords)).Good V_mat (firstTarget (jointSiteV U T.wc) θ)
  · apply hnBind
    let it_sq0 := squeezeIt (by omega : 48 ≤ L) (some outerKey) T.tr2.counter
    let y0 := C.link d_abs it_sq0
    obtain ⟨hbind_pts, hbind_vals⟩ := sqRangeIts_widePts_vals (by omega : 48 ≤ L) C (S_bind (by omega : 48 ≤ L))
      G (some outerKey) T.tr2.counter 54 (by decide) rfl (fun _ => rfl) d_abs
    have hy0_mem : y0 ∈ Ls.map Prod.fst := hsq_Ls y0 (by
      have hsq_succ : sqIts = it_sq0 :: sqRangeIts (by omega : 48 ≤ L) (some outerKey) (T.tr2.counter + 1) 53 :=
        sqRangeIts_succ (by omega : 48 ≤ L) (some outerKey) T.tr2.counter 53
      change y0 ∈ chainSegQs C G d_abs sqIts
      rw [hsq_succ]
      exact List.mem_cons_self)
    refine wideHit_of_chainSeg_squeeze C (S_bind (by omega : 48 ≤ L)) G Ls hL hng_tgt
      (BadBindT U (jointSrcVS (K := K) V.tags L (by omega) hr) V.tags C A_xev) y0 d_abs it_sq0 (C.ldec_link d_abs it_sq0) hy0_mem ?_ ?_
    · intro j
      have hj_lt : j.1 < 54 := j.isLt
      rw [hbind_pts j]
      apply hsq_Ls
      have hj_len : j.1 < sqIts.length := by simp [sqIts, sqRangeIts, hj_lt]
      have hget : sqIts[j.1]'hj_len =
          squeezeIt (by omega : 48 ≤ L) (some outerKey) (T.tr2.counter + UInt64.ofNat j.1) := by
        simp [sqIts, sqRangeIts]
      have hsplit : sqIts = sqIts.take j.1 ++
          squeezeIt (by omega : 48 ≤ L) (some outerKey) (T.tr2.counter + UInt64.ofNat j.1) ::
            (sqIts.drop (j.1 + 1)) := by
        conv_lhs => rw [list_split_at sqIts hj_len, hget]
      have h_rhs : chainSegQs C G d_abs sqIts = chainSegQs C G d_abs (sqIts.take j.1) ++
          chainSegQs C G (chainSeg C G [] d_abs (sqIts.take j.1)).2
            (squeezeIt (by omega : 48 ≤ L) (some outerKey) (T.tr2.counter + UInt64.ofNat j.1) ::
              (sqIts.drop (j.1 + 1))) := by
        conv_lhs => rw [hsplit, chainSegQs_append]
      rw [h_rhs]
      exact List.mem_append_right _ List.mem_cons_self
    · intro t0 ht0 hfirst0
      have hnc0 : noCollB (Ls.take t0) = true := (noCollB_iff _).mpr (noCollL_take Ls t0 hnc)
      have habs_sub0 : ∀ q ∈ chainSegQs C G T.tr2.state absIts, q ∈ (Ls.take t0).map Prod.fst :=
        chainSeg_ordered C G hL hng_tgt T.tr2.state absIts habs_Ls it_sq0 ht0 rfl
      have htb_abs0 : traceBindAbs C (Ls.take t0) y0 = some (T.root, T.wc) :=
        htb_bind_abs (Ls.take t0) (fun e he => hL e (List.mem_of_mem_take he))
          (noCollL_take Ls t0 hnc) habs_sub0
      have h_it0_mem : C.link T.tr2.state it0 ∈ (Ls.take t0).map Prod.fst := by
        apply habs_sub0
        change C.link T.tr2.state it0 ∈ chainSegQs C G T.tr2.state absIts
        dsimp only [absIts]; rw [habs_cons]
        exact List.mem_cons_self
      have hcut_eq : cutAt absAny T.root (proverLog A_xev (Ls.take t0)) =
          cutAt absAny T.root (A_xev.runLog G).2 := by
        refine proverLog_cutAt_eq A_xev G absAny T.root (by rw [hLs_eq, List.append_assoc]) t0 ?_
        rcases List.mem_map.mp h_it0_mem with ⟨e, he, heq⟩
        refine ⟨e, he, ?_⟩
        unfold isAbsAt
        rw [heq, hit0_root]
        simp
      obtain ⟨hb_sites', _, _, _, ws_digs', _, _, _, _, _, _, _, hws_d'_eq, hws_d'_len, hws_d'_map, _⟩ :=
        bindJointOC_chain C G hC_link hL384 hLJ i0 V.jointKey hC_start T.c T.wc heval
          T.tr2 outerKey houterKey T.root trial child ws hbind
      have hb_ws' : List.ofFn (wideVals G y0 (C.nxF (S_bind (by omega : 48 ≤ L)) y0)
          ((S_bind (by omega : 48 ≤ L)).wd it_sq0)) = ws_digs' := by
        rw [hbind_vals, hws_d'_eq]
      have hθ_b : (fun q : Fin 54 => (challengeFp2Of ((List.ofFn (wideVals G y0 (C.nxF (S_bind (by omega : 48 ≤ L)) y0)
          ((S_bind (by omega : 48 ≤ L)).wd it_sq0))).getD q.1 zeroDig)).toK U) = θ := by
        funext q
        rw [hb_ws']
        have hq_lt : q.1 < ws_digs'.length := by omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq_lt, Option.getD_some, hθ_ws q]
        rw [hws_d'_map, List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_eq_getElem hq_lt, Option.map_some, Option.getD_some]
      refine ⟨hnc0, hfirst0, T.root, T.wc, htb_abs0, hwc_len, ?_, ?_, ?_⟩
      · rw [hcut_eq]; exact hnsf
      · rw [hb_ws']; exact hws_d'_len
      · rw [hθ_b, hcut_eq]
        exact hfg_good
  · let : NeZero gP := neZero_gP
    let eF : ZMod gP × ZMod gP ≃ K := Equiv.ofBijective _ hbij
    let Rd := rungRdCode gP eF 20 5 275 69 (by decide) (gM_first (K := K)) (gR_first (K := K)) (gY_first (K := K))
    let G_rung : Unit → LaterRung K (Fin (2 ^ 20)) (Fin (sJ.width + sJ.pads)) ℕ (Fin 5 → Bool) (K × K) :=
      fun _ => firstRung (encJ U) eJ 5 (padC (jointSiteC U T.wc) 54) θ
        (jfUw sJ.width sJ.pads sJ.maskWords) (LaterJ.ljSrc sJ.width sJ.pads)
        (LaterJ.ljUp sJ.width sJ.pads sJ.maskWords)
    let dat : Unit → RungData K (Fin (2 ^ 20)) (Fin 5 → Bool) :=
      fun _ => ⟨V_mat, u_mat, firstTarget (jointSiteV U T.wc) θ⟩
    let w2Y_full : ℕ → K := ZK60.B6b.gYlog (absLbl (ascii "joint-classifier-w2-root-before-source-columns")) digOf?
      (xW2D (encLin (ptsK s2J.codeLog) (coefForm hn2J)) e2J (rowBits s2J.rowVars)
        (ljCol s2J.width s2J.pads hn2J) s2J.width (Vw2AS V.tags L (by omega) U s2J.role s2J.codeLog s2J.rowVars s2J.rows s2J.lanes hL2))
      (A_xev.runLog G).2 fr.nextRoot.toList
    let m0 : FirstMsg K := (fr.fold.maskSum.toK U, (0, 0), fun _ => 0)
    let mFold (pr : Fp2 × Fp2) : FirstMsg K := (0, (pr.1.toK U, pr.2.toK U), fun _ => 0)
    let mCol : FirstMsg K := (0, (0, 0), w2Y_full)
    let mBat : FirstMsg K := (0, (0, 0), fun _ => 0)
    let epsEnt : FirstMsg K × List Sound.Dg := (m0, [FirstJointJCov.halvesEquiv d_eps])
    let foldEnts : List (FirstMsg K × List Sound.Dg) :=
      (fr.fold.rounds.zip foldDigsL).map fun (pr, d) => (mFold pr, [FirstJointJCov.halvesEquiv d])
    let colEnt : FirstMsg K × List Sound.Dg := (mCol, chIdxDigs.map FirstJointJCov.halvesEquiv)
    let batEnt : FirstMsg K × List Sound.Dg := (mBat, batDigs.map FirstJointJCov.halvesEquiv)
    let fullTau : List (FirstMsg K × List Sound.Dg) := [epsEnt] ++ foldEnts ++ [colEnt, batEnt]
    have hP0 : ¬ rungSt Rd G_rung dat () (fullTau.take 0) := by
      rw [List.take_zero, rungSt_nil]
      exact hfg_good
    have hP8 : rungSt Rd G_rung dat () (fullTau.take 8) := by
      have hfl_len' : foldDigsL.length = 5 := hfold_len
      have hlen_full : fullTau.length = 8 := by
        dsimp only [fullTau, foldEnts]
        rw [List.length_append, List.length_append, List.length_singleton, List.length_map,
          List.length_zip, hrd5, hfl_len']
        rfl
      rw [List.take_of_length_le hlen_full.le]
      have hms_c : fr.fold.maskSum.Canon := (canon_iff _).mp hms
      have hcb_match := jointClaims_match_batch U hU T.wc hwc_len ws tgt ts hcb θ hθ_ws
      have hT_tgt : firstTarget (jointSiteV U T.wc) θ = tgt.toK U := hcb_match.2.symm
      have hC_tab : (firstBatch (padC (jointSiteC U T.wc) 54) θ :
          (Fin 5 → Bool) → Fin (sJ.width + sJ.pads) → K) =
          termWt U 5 sJ.width (ljCol sJ.width sJ.pads hnJ) ts :=
        hcb_match.1
      obtain ⟨hsc_eq, hps_d, _⟩ := ZK60.Lib.SegmentRun.JTower.draws_rd (liftH G)
        { state := d_t3, counter := 75, key := some V.jointKey }
        (ascii "joint-classifier-w2-bat-weights") ptarget gens true sc tg ps t5 hdraws
      have hsc_c : sc.Canon := by rw [hsc_eq]; exact canon_challengeFp2Of _
      have hps_c : ∀ p ∈ ps, p.2.1.Canon ∧ p.2.2.Canon := by
        rw [hps_d]
        exact psOf_canon _ _
      have hgw_len := (dotK_generatorWeights (U := U) V.nttLog sJ sJ.maskWords s2J ps w hgw hps_c).1
      have hfw_len : (firstW sJ w ts sc eps point).length = s2J.rows * s2J.width := by
        rw [FirstW.firstW_length sJ w ts sc eps point (by rw [hgw_len, hpt_len, ← hsJ_rowVars]; exact hfitJ), hgw_len]
      have hbg' : BatchGood U (encLin (ptsK s2J.codeLog) (coefForm hn2J)) e2J (rowBits s2J.rowVars)
          (ljCol s2J.width s2J.pads hn2J) b2
          (Vw2AS V.tags L (by omega) U s2J.role s2J.codeLog s2J.rowVars s2J.rows s2J.lanes hL2 (A_xev.runLog G).2 fr.nextRoot) := by
        rw [hPre_w2 G T fr tail hdec]
        exact hbg
      have hrecv : dotK U (firstW sJ w ts sc eps point) w2Y_full = tg.toK U := by
        have hrr := firstJoint_w2_recvS U V.tags (by omega) hL2 A_xev G
          (((bindJointOC (L := L) V.jointKey shield3bOutJointGeo 54 T.tr2 T.root T.wc).runLog G).2 ++
           ((firstJointOCA au V.tags (attachmentCfg V.jointKey V.nttLog) T.wc child ws T.root fr).runLog G).2)
          fr.nextRoot e2J w ts sc eps point tg b2
          (by rw [hb2_eq]) (by rw [hb2_eq]) (by rw [hb2_eq])
          (by rw [hb2_eq]; exact hfw_len) hbg'
        simpa [w2Y_full, proverLog_runLog] using hrr
      have hsq_m : ({ state := d_mask, counter := 0, key := some V.jointKey } : Tr).squeeze (liftH G) =
          (d_eps, { state := d_eps, counter := 1, key := some V.jointKey }) := by
        rw [← h_tm_eq.1]
        exact h_tm_eq.2
      have heps_ch : Tr.challengeFp2 (liftH G) { state := d_mask, counter := 0, key := some V.jointKey } =
          (eps, { state := d_eps, counter := 1, key := some V.jointKey }) := by
        unfold Tr.challengeFp2
        rw [hsq_m, heps_val]
      have hd_rd := ZK60.Lib.SegmentRun.JTower.rd_acc U hU hbij 20 5 275 69 (by decide)
        (fun _ => w2Y_full) (liftH G)
        { state := d_mask, counter := 0, key := some V.jointKey }
        fr.fold.maskSum hms fr.fold.rounds hrd5 tgt eps
        { state := d_eps, counter := 1, key := some V.jointKey }
        heps_ch point ptarget
        { state := d_fold, counter := 6, key := some V.jointKey }
        [] hfl_tr fr.nextRoot.toList
        { state := d_w2, counter := 6, key := some V.jointKey }
        (2 ^ 20) 275 pos
        { state := d_chIdx, counter := 75, key := some V.jointKey }
        hch_tr (by decide) rfl rfl rfl
        { state := d_t3, counter := 75, key := some V.jointKey }
        (ascii "joint-classifier-w2-bat-weights") [] gens true sc tg ps t5 hdraws hgens_275
      let τ_acc := ZK60.Lib.SegmentRun.JTower.dRd id
        ((ZK60.Lib.SegmentRun.JTower.hdRd (ZK60.Lib.SegmentRun.JTower.fpB [fr.fold.maskSum])
          (({ state := d_mask, counter := 0, key := some V.jointKey } : Tr).squeeze (liftH G)).1
          fr.fold.rounds (ZK60.Lib.SegmentRun.JTower.foldDigs (liftH G) fr.fold.rounds
            { state := d_eps, counter := 1, key := some V.jointKey })
          fr.nextRoot.toList (ZK60.Exec.Link.sqDs (liftH G)
            { state := d_w2, counter := 6, key := some V.jointKey } 69)) ++
          [([], ZK60.Exec.Link.sqDs (liftH G)
            (({ state := d_t3, counter := 75, key := some V.jointKey } : Tr).absorb (liftH G)
              (ascii "joint-classifier-w2-bat-weights") (ascii "scalar,ordered-source-and-u"))
            (1 + 2 * gens.length))])
      let Rd_acc := rungRdCode gP eF 20 5 275 69 (by decide)
        (ZK60.Lib.SegmentRun.JTower.gMJ U) (ZK60.Lib.SegmentRun.JTower.gRJ U) (fun _ => w2Y_full)
      have hRd_k : Rd.k = 5 := rfl
      have hRd_acc_k : Rd_acc.k = 5 := rfl
      have hfl_len' : foldDigsL.length = 5 := hfold_len
      have hfoldEnts_len : foldEnts.length = 5 := by
        simp [foldEnts, hrd5, hfl_len']
      have hfe_full : Rd.fents fullTau = foldEnts := by
        unfold RungRd.fents
        rw [hRd_k]
        change (foldEnts ++ [colEnt, batEnt]).take 5 = foldEnts
        rw [List.take_append_of_le_length hfoldEnts_len.ge, List.take_of_length_le hfoldEnts_len.le]
      let accFoldEnts := (fr.fold.rounds.zip foldDigsL).map
        (fun p => (ZK60.Lib.SegmentRun.JTower.fpB [p.1.1, p.1.2], [halves p.2]))
      have haccFold_len : accFoldEnts.length = 5 := by
        simp [accFoldEnts, hrd5, hfl_len']
      have hτ_acc_eq : τ_acc =
          (ZK60.Lib.SegmentRun.JTower.fpB [fr.fold.maskSum], [halves d_eps]) ::
            (accFoldEnts ++ [(fr.nextRoot.toList, chIdxDigs.map halves), ([], batDigs.map halves)]) := by
        have hsq_m' : (({ state := d_mask, counter := 0, key := some V.jointKey } : Tr).squeeze (liftH G)).1 = d_eps :=
          congrArg Prod.fst hsq_m
        have hfd_eq' : ZK60.Lib.SegmentRun.JTower.foldDigs (liftH G) fr.fold.rounds
            { state := d_eps, counter := 1, key := some V.jointKey } = foldDigsL := hfoldDigs_eq.symm
        have hch_eq' : ZK60.Exec.Link.sqDs (liftH G) { state := d_w2, counter := 6, key := some V.jointKey } 69 = chIdxDigs :=
          hchIdxDigs_eq.symm
        have hbat_eq' : ZK60.Exec.Link.sqDs (liftH G)
            (Tr.absorb (liftH G) { state := d_t3, counter := 75, key := some V.jointKey }
              (ascii "joint-classifier-w2-bat-weights") (ascii "scalar,ordered-source-and-u"))
            (1 + 2 * gens.length) = batDigs := by
          rw [hgens_275, ← hbat0_eq, hsq_bat]
        dsimp only [τ_acc, accFoldEnts]
        rw [hsq_m', hfd_eq', hch_eq', hbat_eq']
        dsimp only [ZK60.Lib.SegmentRun.JTower.dRd, ZK60.Lib.SegmentRun.JTower.hdRd,
          ZK60.Lib.SegmentRun.JTower.fRd]
        rw [List.cons_append, List.map_cons, List.map_append, List.map_append, List.map_map,
          List.append_assoc]
        simp only [Function.comp_def, List.map_cons, List.map_nil, List.singleton_append, id_eq]
      have hfe_acc : Rd_acc.fents τ_acc = accFoldEnts := by
        unfold RungRd.fents
        rw [hRd_acc_k, hτ_acc_eq]
        change (accFoldEnts ++ [(fr.nextRoot.toList, chIdxDigs.map halves), ([], batDigs.map halves)]).take 5 = accFoldEnts
        rw [List.take_append_of_le_length haccFold_len.ge, List.take_of_length_le haccFold_len.le]
      have hp1 : fullTau[6]? = some colEnt := by
        have h1 : fullTau = ([epsEnt] ++ foldEnts) ++ [colEnt, batEnt] := rfl
        have hlen6 : ([epsEnt] ++ foldEnts).length = 6 := by simp [hfoldEnts_len]
        rw [h1, List.getElem?_append_right hlen6.le, hlen6, Nat.sub_self]
        rfl
      have hb1 : fullTau[7]? = some batEnt := by
        have h1 : fullTau = ([epsEnt] ++ foldEnts) ++ [colEnt, batEnt] := rfl
        have hlen6 : ([epsEnt] ++ foldEnts).length = 6 := by simp [hfoldEnts_len]
        rw [h1, List.getElem?_append_right (by omega), hlen6]
        rfl
      have heps_rd : Rd.eps fullTau = Rd_acc.eps τ_acc := by
        unfold RungRd.eps
        rw [hτ_acc_eq]
        dsimp only [Rd, Rd_acc, rungRdCode, fullTau, epsEnt]
        rw [FirstJointJCov.halvesEquiv_apply]
        rfl
      have hrho_rd : ∀ j < 5, Rd.rho fullTau j = Rd_acc.rho τ_acc j := by
        intro j hj
        have h1 : (Rd.fents fullTau)[j]? =
            some (mFold (fr.fold.rounds[j]'(by omega)), [FirstJointJCov.halvesEquiv (foldDigsL[j]'(by omega))]) := by
          rw [hfe_full]
          simp [foldEnts, List.getElem?_eq_getElem (show j < (fr.fold.rounds.zip foldDigsL).length by
            simp [hrd5, hfl_len', hj])]
        have h2 : (Rd_acc.fents τ_acc)[j]? =
            some (ZK60.Lib.SegmentRun.JTower.fpB [(fr.fold.rounds[j]'(by omega)).1, (fr.fold.rounds[j]'(by omega)).2],
              [halves (foldDigsL[j]'(by omega))]) := by
          rw [hfe_acc]
          simp [accFoldEnts, List.getElem?_eq_getElem (show j < (fr.fold.rounds.zip foldDigsL).length by
            simp [hrd5, hfl_len', hj])]
        unfold RungRd.rho
        rw [h1, h2]
        rfl
      have hpos_rd : Rd.pos fullTau = Rd_acc.pos τ_acc := by
        have hp2 : τ_acc[6]? = some (fr.nextRoot.toList, chIdxDigs.map halves) := by
          rw [hτ_acc_eq]
          change (((ZK60.Lib.SegmentRun.JTower.fpB [fr.fold.maskSum], [halves d_eps]) :: accFoldEnts) ++
            [(fr.nextRoot.toList, chIdxDigs.map halves), ([], batDigs.map halves)])[6]? = _
          have hlen6 : ((ZK60.Lib.SegmentRun.JTower.fpB [fr.fold.maskSum], [halves d_eps]) :: accFoldEnts).length = 6 := by
            simp [haccFold_len]
          rw [List.getElem?_append_right hlen6.le, hlen6, Nat.sub_self]
          rfl
        unfold RungRd.pos
        rw [hRd_k, hRd_acc_k, hp1, hp2]
        rfl
      have hbeta_rd : Rd.beta fullTau = Rd_acc.beta τ_acc := by
        have hb2 : τ_acc[7]? = some ([], batDigs.map halves) := by
          rw [hτ_acc_eq]
          change (((ZK60.Lib.SegmentRun.JTower.fpB [fr.fold.maskSum], [halves d_eps]) :: accFoldEnts) ++
            [(fr.nextRoot.toList, chIdxDigs.map halves), ([], batDigs.map halves)])[7]? = _
          have hlen6 : ((ZK60.Lib.SegmentRun.JTower.fpB [fr.fold.maskSum], [halves d_eps]) :: accFoldEnts).length = 6 := by
            simp [haccFold_len]
          rw [List.getElem?_append_right (by omega), hlen6]
          rfl
        unfold RungRd.beta
        rw [hRd_k, hRd_acc_k, hb1, hb2]
        rfl
      have hgY_rd : Rd.y fullTau = w2Y_full := by
        unfold RungRd.y
        rw [hRd_k, hp1]
        rfl
      have htgt_rd : Rd.tgt (G_rung ()).rp (dat ()).T fullTau = ptarget.toK U := by
        have hm_eq : Rd.mask fullTau = Rd_acc.mask τ_acc := by
          unfold RungRd.mask
          rw [hτ_acc_eq]
          dsimp only [Rd, Rd_acc, rungRdCode, fullTau]
          exact (ZK60.Lib.SegmentRun.JTower.gMJ_fpB U fr.fold.maskSum hms_c).symm
        have hlen_fe : (Rd.fents fullTau).length = (Rd_acc.fents τ_acc).length := by
          rw [hfe_full, hfe_acc, hfoldEnts_len, haccFold_len]
        have hf_fold : Rd.tgt (G_rung ()).rp (dat ()).T fullTau = Rd_acc.tgt quadRound (tgt.toK U) τ_acc := by
          unfold RungRd.tgt
          dsimp only [G_rung, dat, firstRung, binLaterRung]
          rw [hT_tgt, ← hm_eq, ← heps_rd]
          refine foldl_fents_congr (gR_first (K := K)) (ZK60.Lib.SegmentRun.JTower.gRJ U) quadRound
            (Rd.chR ∘ vecOf Rd.d₀ Rd.wR) (Rd_acc.chR ∘ vecOf Rd_acc.d₀ Rd_acc.wR)
            (fun _ => rfl) (Rd.fents fullTau) (Rd_acc.fents τ_acc) (Rd.mask fullTau + Rd.eps fullTau * tgt.toK U)
            hlen_fe ?_
          intro i hi
          have hi5 : i < 5 := by rw [hfe_full, hfoldEnts_len] at hi; exact hi
          have hf1 : (Rd.fents fullTau)[i] =
              (mFold (fr.fold.rounds[i]'(by omega)), [FirstJointJCov.halvesEquiv (foldDigsL[i]'(by omega))]) := by
            simp only [hfe_full, foldEnts, List.getElem_map, List.getElem_zip]
          have hf2 : (Rd_acc.fents τ_acc)[i]'(hlen_fe ▸ hi) =
              (ZK60.Lib.SegmentRun.JTower.fpB [(fr.fold.rounds[i]'(by omega)).1, (fr.fold.rounds[i]'(by omega)).2],
               [halves (foldDigsL[i]'(by omega))]) := by
            simp only [hfe_acc, accFoldEnts, List.getElem_map, List.getElem_zip]
          rw [hf1, hf2]
          have hri := hfold_c (fr.fold.rounds[i]'(by omega)) (List.getElem_mem (by omega))
          refine ⟨(ZK60.Lib.SegmentRun.JTower.gRJ_fpB U _ _ hri.1 hri.2).symm, rfl⟩
        rw [hf_fold]
        exact hd_rd.2.2.2.1
      refine ZK60.Lib.SegmentRun.JTower.fin_of_recv Rd G_rung dat () fullTau (by rw [hRd_k, hlen_full])
        (fun X' => dotK U (firstW sJ w ts sc eps point) X') id w2Y_full (tg.toK U) ?_ hgY_rd hrecv ?_
      · intro X'
        show dotK U (firstW sJ w ts sc eps point) X' =
          (ZK60.B6b.binLaterRung (encJ U) eJ 5 (firstBatch (padC (jointSiteC U T.wc) 54) θ)
            (jfUw sJ.width sJ.pads sJ.maskWords) (LaterJ.ljSrc sJ.width sJ.pads)
            (LaterJ.ljUp sJ.width sJ.pads sJ.maskWords)).nextVal (Rd.eps fullTau) (Rd.rho fullTau) X' (Rd.pos fullTau) (Rd.beta fullTau)
        rw [hC_tab]
        have hpos_get : ∀ q : Fin 275, (Rd.pos fullTau q : ℕ) = pos.getD q.1 0 := by
          intro q; rw [hpos_rd]; exact hd_rd.2.2.1 q
        have hbeta_eq : ∀ o, (ZK60.Lib.SegmentRun.JTower.betaX 275 sc ps o).toK U = Rd.beta fullTau o := by
          intro o; rw [hbeta_rd]; exact (hd_rd.2.2.2.2 o).symm
        have hps_get : ∀ q : Fin 275,
            ((ps.getD q.1 ZK60.Lib.SegmentRun.JTower.gd0).1,
             (ps.getD q.1 ZK60.Lib.SegmentRun.JTower.gd0).2.1,
             (ps.getD q.1 ZK60.Lib.SegmentRun.JTower.gd0).2.2) =
            ps.getD q.1 ZK60.Lib.SegmentRun.JTower.gd0 := fun _ => rfl
        obtain ⟨_, hps_d, _⟩ := ZK60.Lib.SegmentRun.JTower.draws_rd (liftH G)
          { state := d_t3, counter := 75, key := some V.jointKey }
          (ascii "joint-classifier-w2-bat-weights") ptarget gens true sc tg ps t5 hdraws
        have hdl : ((ZK60.Exec.Link.sqDs (liftH G) (({ state := d_t3, counter := 75, key := some V.jointKey } : Tr).absorb (liftH G)
            (ascii "joint-classifier-w2-bat-weights") (ascii "scalar,ordered-source-and-u")) (1 + 2 * gens.length)).drop 1).length = 2 * gens.length := by
          rw [List.length_drop, ZK60.Exec.Link.sqDs_length]; omega
        have hpl : ps.length = 275 := by
          rw [hps_d, ZK60.Lib.SegmentRun.JTower.psOf_length gens _ hdl, hgens_275]
        have hgw' : generatorWeights V.nttLog sJ sJ.maskWords s2J
            (List.ofFn fun q : Fin 275 =>
              ((ps.getD q.1 ZK60.Lib.SegmentRun.JTower.gd0).1,
               (ps.getD q.1 ZK60.Lib.SegmentRun.JTower.gd0).2.1,
               (ps.getD q.1 ZK60.Lib.SegmentRun.JTower.gd0).2.2)) = some w := by
          rw [show (List.ofFn fun q : Fin 275 => _) = ps from BatFinJ.ofFn_getDL ZK60.Lib.SegmentRun.JTower.gd0 ps 275 hpl]
          exact hgw
        have hpos_ps : ∀ q : Fin 275, (ps.getD q.1 ZK60.Lib.SegmentRun.JTower.gd0).1 = pos.getD q.1 0 := by
          intro q
          have hq : q.1 < gens.length := by omega
          have hps_elem := ZK60.Lib.SegmentRun.JTower.psOf_getElem gens _ hdl q.1 hq
          have hsc_elem := LaterXCol.mapM_getD _ (0, (⟨0, ⟨[], zeroDig, []⟩⟩ : Opened)) (0, Fp2.zero, Fp2.zero)
            (pos.zip fr.cols) gens hsc
          have hg1 := hsc_elem.2 q.1 (by omega)
          have hz : (pos.zip fr.cols).getD q.1 (0, ⟨0, ⟨[], zeroDig, []⟩⟩) =
              (pos.getD q.1 0, fr.cols.getD q.1 ⟨0, ⟨[], zeroDig, []⟩⟩) := by
            simp [List.getD_eq_getElem?_getD, hpos_275, hcols_275, q.isLt]
          rw [hz] at hg1
          simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, guard_some_iff, exists_const, Option.pure_def,
            Option.some.injEq] at hg1
          rcases hg1 with ⟨_, _, fu, _, hfu_eq⟩
          have hgens1 : (gens[q.1]'hq).1 = pos.getD q.1 0 := by
            have := congrArg Prod.fst hfu_eq
            simpa [List.getD_eq_getElem?_getD, hq] using this.symm
          rw [List.getD_eq_getElem?_getD, hps_d, hps_elem, Option.getD_some, hgens1]
        have hfit5 : sJ.width + sJ.pads + (1 + 2 * 5) ≤ s2J.rows * s2J.width := by
          rw [← hsJ_rowVars]; exact hfitJ
        exact nextVal_first U hU (encJ U) eJ 5 (ljCol sJ.width sJ.pads hnJ)
          (jfUw sJ.width sJ.pads sJ.maskWords) (LaterJ.ljSrc sJ.width sJ.pads)
          (LaterJ.ljUp sJ.width sJ.pads sJ.maskWords) V.nttLog sJ.maskWords sJ s2J
          (fun q => (ps.getD q.1 ZK60.Lib.SegmentRun.JTower.gd0).1)
          (fun q => (ps.getD q.1 ZK60.Lib.SegmentRun.JTower.gd0).2.1)
          (fun q => (ps.getD q.1 ZK60.Lib.SegmentRun.JTower.gd0).2.2)
          w point ts sc eps hgw' hpt_len hpt_c hfit5
          (fun q => hps_c _ (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]; exact List.getElem_mem _))
          hsc_c X' X' (Rd.pos fullTau)
          (Rd.beta fullTau) (Rd.eps fullTau) (Rd.rho fullTau)
          (fun j hj => by rw [hrho_rd j hj]; exact (hd_rd.2.1 j hj).symm)
          (hbeta_eq none) (by rw [heps_rd]; exact hd_rd.1.symm)
          (fun q => hbeta_eq (some (q, false))) (fun q => hbeta_eq (some (q, true)))
          (fun i hi => LaterJ.ljSrc_col sJ.width sJ.pads hnJ X' i hi)
          (fun j hj => FirstJ.jfUw_up sJ.width sJ.pads sJ.maskWords hmwJ X' j
            (by have := hu2J; rw [hsJ_rowVars] at this; omega))
          (fun q => by
            dsimp only [encJ]
            rw [LaterJ.ljEnc_src sJ.codeLog sJ.width sJ.pads hnJ h64J X' (Rd.pos fullTau q), hpos_get q, ← hpos_ps q])
          (fun q => by
            dsimp only [encJ]
            rw [LaterJ.ljEnc_up sJ.codeLog sJ.width sJ.pads sJ.maskWords hnJ h64J hmwJ X' (Rd.pos fullTau q),
              hpos_get q, ← hpos_ps q])
      · rw [htgt_rd, show Rd.beta fullTau = fun o => (ZK60.Lib.SegmentRun.JTower.betaX 275 sc ps o).toK U from funext fun o => by rw [hbeta_rd]; exact hd_rd.2.2.2.2 o]
        have hF_col : ∀ q : Fin 275,
            (G_rung ()).folded (Rd.rho fullTau) V_mat (Rd.pos fullTau q) =
              (gens.getD q.1 ZK60.Lib.SegmentRun.JTower.gd0).2.1.toK U := by
          intro q
          have hL_eq : (G_rung ()).L (Rd.rho fullTau) =
              (G_rung ()).L (fun n => (point.getD n Fp2.zero).toK U) :=
            BatFinJ.binL_congr _ _ 5 _ _ _ _ _ _ fun j hj => by rw [hrho_rd j hj]; exact hd_rd.2.1 j hj
          unfold ZK60.B6b.LaterRung.folded
          rw [hL_eq]
          have hq_pos : (Rd.pos fullTau q : ℕ) = pos.getD q.1 0 := by rw [hpos_rd]; exact hd_rd.2.2.1 q
          have hq_open : ∀ o ∈ fr.cols, ∀ hc : o.col.words.length = sJ.lanes,
              ∀ v ∈ (encS V.tags L (by omega) sJ.role sJ.lanes hr).openQs G o.pos
                ⟨⟨o.col.words, hc⟩, o.col.salt, o.col.path⟩,
                v ∈ OC.queries G (A_xev.bind (jfCheckVA au V.tags V.jointKey V.nttLog)) := by
            intro o ho hc v hv
            have hmem_src := hsrc_openQs o ho v (by unfold oqS; rw [dif_pos ⟨hr, hc⟩]; exact hv)
            rcases List.mem_map.mp hmem_src with ⟨e, he, rfl⟩
            exact List.mem_map.mpr ⟨e, hsrc_Ls e he, rfl⟩
          have hpt_len_s : point.length = sJ.rowVars := by rw [hpt_len, hsJ_rowVars]
          have hlink := (srcColsS_link V.tags L (by omega) U hU A_xev r_xev
            (jfCheckVA au V.tags V.jointKey V.nttLog) G hr hnXEv
            (((bindJointOC (L := L) V.jointKey shield3bOutJointGeo 54 T.tr2 T.root T.wc).runLog G).2 ++
             ((firstJointOCA au V.tags (attachmentCfg V.jointKey V.nttLog) T.wc child ws T.root fr).runLog G).2)
            point pos fr.cols gens (by omega) (by rw [hr_eq]; exact hsc) hq_open
            hpt_c hpt_len_s (encJ U) eJ (fun _ _ => 0) (jfUw sJ.width sJ.pads sJ.maskWords)
            (LaterJ.ljSrc sJ.width sJ.pads) (LaterJ.ljUp sJ.width sJ.pads sJ.maskWords)
            q.1 (by omega) (Rd.pos fullTau q) hq_pos).1
          unfold ZK60.B6b.LaterRung.folded at hlink
          simp only [ZK60.B6b.binLaterRung, firstRung, G_rung, hsJ_rowVars, V_mat,
            proverLog_runLog, hr_eq, ZK60.Lib.SegmentRun.JTower.gd0] at hlink ⊢
          exact hlink
        have hUu_col : ∀ q : Fin 275,
            u_mat (Rd.pos fullTau q) = (gens.getD q.1 ZK60.Lib.SegmentRun.JTower.gd0).2.2.toK U := by
          intro q
          have hq_pos : (Rd.pos fullTau q : ℕ) = pos.getD q.1 0 := by rw [hpos_rd]; exact hd_rd.2.2.1 q
          have hq_open : ∀ o ∈ fr.cols, ∀ hc : o.col.words.length = sJ.lanes,
              ∀ v ∈ (encS V.tags L (by omega) sJ.role sJ.lanes hr).openQs G o.pos
                ⟨⟨o.col.words, hc⟩, o.col.salt, o.col.path⟩,
                v ∈ OC.queries G (A_xev.bind (jfCheckVA au V.tags V.jointKey V.nttLog)) := by
            intro o ho hc v hv
            have hmem_src := hsrc_openQs o ho v (by unfold oqS; rw [dif_pos ⟨hr, hc⟩]; exact hv)
            rcases List.mem_map.mp hmem_src with ⟨e, he, rfl⟩
            exact List.mem_map.mpr ⟨e, hsrc_Ls e he, rfl⟩
          have hpt_len_s : point.length = sJ.rowVars := by rw [hpt_len, hsJ_rowVars]
          have hlink := (srcColsS_link V.tags L (by omega) U hU A_xev r_xev
            (jfCheckVA au V.tags V.jointKey V.nttLog) G hr hnXEv
            (((bindJointOC (L := L) V.jointKey shield3bOutJointGeo 54 T.tr2 T.root T.wc).runLog G).2 ++
             ((firstJointOCA au V.tags (attachmentCfg V.jointKey V.nttLog) T.wc child ws T.root fr).runLog G).2)
            point pos fr.cols gens (by omega) (by rw [hr_eq]; exact hsc) hq_open
            hpt_c hpt_len_s (encJ U) eJ (fun _ _ => 0) (jfUw sJ.width sJ.pads sJ.maskWords)
            (LaterJ.ljSrc sJ.width sJ.pads) (LaterJ.ljUp sJ.width sJ.pads sJ.maskWords)
            q.1 (by omega) (Rd.pos fullTau q) hq_pos).2
          simpa [V_mat, proverLog_runLog, hr_eq, ZK60.Lib.SegmentRun.JTower.gd0] using hlink
        exact ZK60.Lib.SegmentRun.JTower.tgt_next U hU (G_rung ()) (liftH G)
          { state := d_t3, counter := 75, key := some V.jointKey }
          (ascii "joint-classifier-w2-bat-weights") ptarget gens true sc tg ps t5 hdraws
          275 hgens_275 V_mat u_mat (Rd.rho fullTau) (Rd.pos fullTau) hF_col hUu_col
    obtain ⟨j_tel, hPj0, hPj1⟩ := fin8_telescope (fun k => rungSt Rd G_rung dat () (fullTau.take k)) hP0 hP8
    -- Helper: given `t0` where a query of `firstJointOCA` links after `childIts` is logged,
    -- all queries of `absIts`, `sqIts`, and `C.start i0 :: childIts` lie in `Ls.take t0`.
    have hpre_ordered : ∀ (seg : List (ItF R_J Ks_J L))
        (hseg_Ls : ∀ q ∈ chainSegQs C G d_ch0 seg, q ∈ Ls.map Prod.fst)
        {t0 : ℕ} {e0 : QB L × Dig} (it_next : ItF R_J Ks_J L)
        (ht0 : Ls[t0]? = some e0) (he0 : e0.1 = C.link (chainSeg C G [] d_ch0 seg).2 it_next)
        (hchild_pfx : childIts <+: seg),
        (∀ q ∈ chainSegQs C G T.tr2.state absIts, q ∈ (Ls.take t0).map Prod.fst) ∧
        (∀ q ∈ chainSegQs C G d_abs sqIts, q ∈ (Ls.take t0).map Prod.fst) ∧
        (∀ q ∈ C.start i0 :: chainSegQs C G d_ch0 childIts, q ∈ (Ls.take t0).map Prod.fst) := by
      intro seg hseg_Ls t0 e0 it_next ht0 he0 hchild_pfx
      have hseg_t0 := chainSeg_ordered C G hL hng_tgt d_ch0 seg hseg_Ls it_next ht0 he0
      obtain ⟨seg_rest, rfl⟩ := hchild_pfx
      have hch_t0 : ∀ q ∈ chainSegQs C G d_ch0 childIts, q ∈ (Ls.take t0).map Prod.fst := fun q hq =>
        hseg_t0 q (by rw [chainSegQs_append]; exact List.mem_append_left _ hq)
      have hstart_t0 : C.start i0 ∈ (Ls.take t0).map Prod.fst := by
        let ch0_it : ItF R_J Ks_J L := ⟨⟨.std (some V.jointKey)
          (.absorb (ascii "joint-classifier-outer-key") outerKey.toList),
          ⟨⟨(hb_ch _ List.mem_cons_self).1, (hb_ch _ List.mem_cons_self).2.1⟩,
            by simp only [TItem.len]; exact (hb_ch _ List.mem_cons_self).2.2,
            by simp [rekeyShaped, R_J]⟩⟩, trivial⟩
        have hq0_mem : C.link d_ch0 ch0_it ∈ (Ls.take t0).map Prod.fst := by
          apply hch_t0
          show C.link d_ch0 ch0_it ∈ chainSegQs C G d_ch0
            (opsToIts (some V.jointKey) (jointChildOps V.jointKey outerKey shield3bOutJointGeo T.root trial) hb_ch)
          exact List.mem_cons_self
        rcases List.mem_map.mp hq0_mem with ⟨e_ch0, he_ch0, he_ch0_q⟩
        rcases List.mem_take_iff_getElem.mp he_ch0 with ⟨t_ch0, ht_ch0, ht_ch0_eq⟩
        have h_get_ch0 : Ls[t_ch0]? = some e_ch0 :=
          List.getElem?_eq_some_iff.mpr ⟨(Nat.lt_min.mp ht_ch0).2, ht_ch0_eq⟩
        have hstart_before := (C.toEnc i0).inorder_step G hL hng_tgt hstart_Ls h_get_ch0 (it := ch0_it)
          (by rw [he_ch0_q]; exact (C.toEnc i0).ldec_link d_ch0 ch0_it)
        exact mem_take_mono hstart_before (Nat.lt_min.mp ht_ch0).1.le
      -- Outer anchor is `childIts[1]`, absorbing `trial.state.toList` under `"joint-classifier-outer-anchor"`
      let ch0_it : ItF R_J Ks_J L := ⟨⟨.std (some V.jointKey)
        (.absorb (ascii "joint-classifier-outer-key") outerKey.toList),
        ⟨⟨(hb_ch _ List.mem_cons_self).1, (hb_ch _ List.mem_cons_self).2.1⟩,
          by simp only [TItem.len]; exact (hb_ch _ List.mem_cons_self).2.2,
          by simp [rekeyShaped, R_J]⟩⟩, trivial⟩
      let it_anc : ItF R_J Ks_J L := ⟨⟨.std (some V.jointKey)
        (.absorb (ascii "joint-classifier-outer-anchor") trial.state.toList),
        ⟨⟨(hb_ch _ (List.mem_cons_of_mem _ List.mem_cons_self)).1,
          (hb_ch _ (List.mem_cons_of_mem _ List.mem_cons_self)).2.1⟩,
          by simp only [TItem.len]; exact (hb_ch _ (List.mem_cons_of_mem _ List.mem_cons_self)).2.2,
          by simp [rekeyShaped, R_J]⟩⟩, trivial⟩
      let d_anc := G (C.link d_ch0 ch0_it)
      have hq_anc_mem : C.link d_anc it_anc ∈ chainSegQs C G d_ch0 childIts := by
        show C.link d_anc it_anc ∈ chainSegQs C G d_ch0
          (opsToIts (some V.jointKey) (jointChildOps V.jointKey outerKey shield3bOutJointGeo T.root trial) hb_ch)
        exact List.mem_cons_of_mem _ List.mem_cons_self
      have hit_anc : it_anc.1.1 = .std (some V.jointKey) (.absorb (ascii "joint-classifier-outer-anchor") trial.state.toList) := rfl
      have hanc_t0 := hch_t0 _ hq_anc_mem
      rcases List.mem_map.mp hanc_t0 with ⟨e_anc, he_anc, he_anc_q⟩
      rcases List.mem_take_iff_getElem.mp he_anc with ⟨t_anc, ht_anc, ht_anc_eq⟩
      have h_get_anc : Ls[t_anc]? = some e_anc :=
        List.getElem?_eq_some_iff.mpr ⟨(Nat.lt_min.mp ht_anc).2, ht_anc_eq⟩
      have hsq_split : sqIts = sqRangeIts (by omega : 48 ≤ L) (some outerKey) T.tr2.counter 53 ++
          [squeezeIt (by omega : 48 ≤ L) (some outerKey) (T.tr2.counter + UInt64.ofNat 53)] := by
        simp only [sqIts, sqRangeIts, List.range_succ, List.map_append, List.map_singleton]
      let it_last := squeezeIt (by omega : 48 ≤ L) (some outerKey) (T.tr2.counter + UInt64.ofNat 53)
      let d_pre53 := (chainSeg C G [] d_abs (sqRangeIts (by omega : 48 ≤ L) (some outerKey) T.tr2.counter 53)).2
      let q_last := C.link d_pre53 it_last
      have hq_last_mem : q_last ∈ Ls.map Prod.fst := by
        apply hsq_Ls
        change q_last ∈ chainSegQs C G d_abs sqIts
        rw [hsq_split, chainSegQs_snoc]
        exact List.mem_append_right _ List.mem_cons_self
      have hG_last : G q_last = trial.state := by
        obtain ⟨hb_sites', _, _, _, _, _, _, _, _, htrial_st', _⟩ :=
          bindJointOC_chain C G hC_link hL384 hLJ i0 V.jointKey hC_start T.c T.wc heval
            T.tr2 outerKey houterKey T.root trial child ws hbind
        have h_abs_eq : opsToIts (some outerKey) (bindSitesOps T.wc T.root) hb_sites' = absIts := rfl
        dsimp only [sqIts] at hsq_split
        rw [htrial_st', h_abs_eq, hsq_split, chainSeg_snoc]
      have hne_anc : e_anc.1 ≠ q_last := by
        intro heq_ql
        have h1 := C.ldec_link d_pre53 it_last
        have hld_anc : C.ldec e_anc.1 = some (d_anc, it_anc) := by
          rw [he_anc_q]; exact C.ldec_link d_anc it_anc
        rw [heq_ql, h1, Option.some.injEq] at hld_anc
        have hitem := congrArg (fun p : Dig × ItF R_J Ks_J L => p.2.1.1) hld_anc
        dsimp only at hitem
        rw [hit_anc] at hitem
        simp [it_last, squeezeIt] at hitem
      have hanc_item_G : it_anc.1.1 = .std (some V.jointKey)
          (.absorb (ascii "joint-classifier-outer-anchor") (G q_last).toList) := by
        rw [hG_last]
      have hq_last_before : q_last ∈ (Ls.take t_anc).map Prod.fst :=
        anchor_before_child C G Ls hL hnFresh q_last hq_last_mem t_anc e_anc h_get_anc hne_anc
          it_anc d_anc (some V.jointKey) (by rw [he_anc_q]; exact C.ldec_link d_anc it_anc) hanc_item_G
      rcases List.mem_map.mp hq_last_before with ⟨e_last, he_last, he_last_q⟩
      rcases List.mem_take_iff_getElem.mp he_last with ⟨t_last, ht_last, ht_last_eq⟩
      have h_get_last : Ls[t_last]? = some e_last :=
        List.getElem?_eq_some_iff.mpr ⟨(Nat.lt_min.mp ht_last).2, ht_last_eq⟩
      have ht_last_lt_t0 : t_last < t0 := lt_trans (Nat.lt_min.mp ht_last).1 (Nat.lt_min.mp ht_anc).1
      have hcomb_Ls : ∀ q ∈ chainSegQs C G T.tr2.state
          (absIts ++ sqRangeIts (by omega : 48 ≤ L) (some outerKey) T.tr2.counter 53),
          q ∈ Ls.map Prod.fst := by
        intro q hq
        rw [chainSegQs_append] at hq
        rcases List.mem_append.mp hq with hq_abs | hq_sq
        · exact habs_Ls q hq_abs
        · apply hsq_Ls
          change q ∈ chainSegQs C G d_abs sqIts
          rw [hsq_split, chainSegQs_append]
          exact List.mem_append_left _ hq_sq
      have he_last_link : e_last.1 = C.link
          (chainSeg C G [] T.tr2.state (absIts ++ sqRangeIts (by omega : 48 ≤ L) (some outerKey) T.tr2.counter 53)).2
          it_last := by
        dsimp only [q_last, d_pre53, d_abs] at he_last_q
        rw [he_last_q, chainSeg_snd_append]
      have hcomb_sub := chainSeg_ordered C G hL hng_tgt T.tr2.state
        (absIts ++ sqRangeIts (by omega : 48 ≤ L) (some outerKey) T.tr2.counter 53)
        hcomb_Ls it_last h_get_last he_last_link
      rw [chainSegQs_append] at hcomb_sub
      refine ⟨fun q hq => mem_take_mono (hcomb_sub q (List.mem_append_left _ hq)) ht_last_lt_t0.le, ?_, ?_⟩
      · intro q hq
        change q ∈ chainSegQs C G d_abs sqIts at hq
        rw [hsq_split, chainSegQs_snoc, List.mem_append, List.mem_singleton] at hq
        rcases hq with hq53 | rfl
        · exact mem_take_mono (hcomb_sub q (List.mem_append_right _ hq53)) ht_last_lt_t0.le
        · exact List.mem_map.mpr ⟨e_last, List.mem_take_iff_getElem.mpr
            ⟨t_last, Nat.lt_min.mpr ⟨ht_last_lt_t0, (Nat.lt_min.mp ht_last).2⟩, ht_last_eq⟩, he_last_q⟩
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact hstart_t0
        · exact hch_t0 q hq'
    have hw2_log_eq : ∀ t0,
        (∀ q ∈ chainSegQs C G d_fold w2Its, q ∈ (Ls.take t0).map Prod.fst) →
        ZK60.B6b.gYlog (absLbl (ascii "joint-classifier-w2-root-before-source-columns")) digOf?
          (xW2D (encLin (ptsK s2J.codeLog) (coefForm hn2J)) e2J (rowBits s2J.rowVars)
            (ljCol s2J.width s2J.pads hn2J) s2J.width (Vw2AS V.tags L (by omega) U s2J.role s2J.codeLog s2J.rowVars s2J.rows s2J.lanes hL2))
          (proverLog A_xev (Ls.take t0)) fr.nextRoot.toList = w2Y_full := by
      intro t0 hw2_t0
      have h_w2_mem : ∃ e ∈ Ls.take t0,
          isAbsAt (absLbl (ascii "joint-classifier-w2-root-before-source-columns")) fr.nextRoot e = true := by
        let w2_it : ItF R_J Ks_J L := ⟨⟨.std (some V.jointKey)
          (.absorb (ascii "joint-classifier-w2-root-before-source-columns") fr.nextRoot.toList),
          ⟨⟨(hb_w2 _ List.mem_cons_self).1, (hb_w2 _ List.mem_cons_self).2.1⟩,
            by simp only [TItem.len]; exact (hb_w2 _ List.mem_cons_self).2.2,
            by simp [rekeyShaped, R_J]⟩⟩, trivial⟩
        have hw2_cons : w2Its = [w2_it] := rfl
        have hq_mem : C.link d_fold w2_it ∈ (Ls.take t0).map Prod.fst :=
          hw2_t0 _ (by rw [hw2_cons]; exact List.mem_cons_self)
        rcases List.mem_map.mp hq_mem with ⟨e, he, heq⟩
        refine ⟨e, he, ?_⟩
        unfold isAbsAt
        have habs : absLbl (ascii "joint-classifier-w2-root-before-source-columns") e.1 = some fr.nextRoot := by
          rw [heq]
          unfold absLbl
          have hlk := (hC_link d_fold w2_it).2
          have hld : decodeLink (C.link d_fold w2_it).2.1 =
              some (d_fold, ⟨.absorb (ascii "joint-classifier-w2-root-before-source-columns") fr.nextRoot.toList,
                ⟨(hb_w2 _ List.mem_cons_self).1, (hb_w2 _ List.mem_cons_self).2.1⟩⟩) := by
            rw [hlk]
            exact decodeLink_msg d_fold ⟨.absorb (ascii "joint-classifier-w2-root-before-source-columns") fr.nextRoot.toList,
              ⟨(hb_w2 _ List.mem_cons_self).1, (hb_w2 _ List.mem_cons_self).2.1⟩⟩
          rw [hld]
          simp [digOf?_toList]
        rw [habs]
        simp
      have hcut := proverLog_cutAt_eq A_xev G
        (absLbl (ascii "joint-classifier-w2-root-before-source-columns")) fr.nextRoot
        (by rw [hLs_eq, List.append_assoc]) t0 h_w2_mem
      dsimp only [w2Y_full, ZK60.B6b.gYlog]
      rw [digOf?_toList]
      exact congrArg (fun cut => xW2D (encLin (ptsK s2J.codeLog) (coefForm hn2J)) e2J (rowBits s2J.rowVars)
        (ljCol s2J.width s2J.pads hn2J) s2J.width
        (Vw2AS V.tags L (by omega) U s2J.role s2J.codeLog s2J.rowVars s2J.rows s2J.lanes hL2) cut fr.nextRoot) hcut
    have hsrc_cut_eq : ∀ t0,
        (∀ q ∈ chainSegQs C G T.tr2.state absIts, q ∈ (Ls.take t0).map Prod.fst) →
        cutAt absAny T.root (proverLog A_xev (Ls.take t0)) =
          cutAt absAny T.root (A_xev.runLog G).2 := by
      intro t0 habs_t0
      have h_it0_mem : C.link T.tr2.state it0 ∈ (Ls.take t0).map Prod.fst := by
        apply habs_t0
        change C.link T.tr2.state it0 ∈ chainSegQs C G T.tr2.state absIts
        dsimp only [absIts]; rw [habs_cons]
        exact List.mem_cons_self
      refine proverLog_cutAt_eq A_xev G absAny T.root (by rw [hLs_eq, List.append_assoc]) t0 ?_
      rcases List.mem_map.mp h_it0_mem with ⟨e, he, heq⟩
      refine ⟨e, he, ?_⟩
      unfold isAbsAt
      rw [heq, hit0_root]
      simp
    have hms_c : fr.fold.maskSum.Canon := (canon_iff _).mp hms
    have hm_mask : (decFp2Exact ([fr.fold.maskSum].flatMap Fp2.toBytes)).getD Fp2.zero = fr.fold.maskSum := by
      rw [decFp2Exact_toBytes fr.fold.maskSum hms_c]; rfl
    have hfl_len' : foldDigsL.length = 5 := hfold_len
    have hfoldEnts_len : foldEnts.length = 5 := by simp [foldEnts, hrd5, hfl_len']
    have hfull_len : fullTau.length = 8 := by simp [fullTau, hfoldEnts_len]
    apply hnFirst
    rcases j_tel with ⟨j_val, hj_lt⟩
    rcases (by omega : j_val = 0 ∨ (1 ≤ j_val ∧ j_val ≤ 5) ∨ j_val = 6 ∨ j_val = 7) with
      rfl | ⟨hj1, hj5⟩ | rfl | rfl
    · -- Case 1: `j_tel = 0` (`epsIt`)
      let y0 := C.link d_mask epsIt
      have hy0_mem : y0 ∈ Ls.map Prod.fst := heps_Ls
      refine wideHit_of_chainSeg_squeeze C (S_first (by omega : 48 ≤ L)) G Ls hL hng_tgt
        (BadFirstT U hbij (jointSrcVS (K := K) V.tags L (by omega) hr) (jointSrcUS V.tags L (by omega) U hr)
          (Vw2AS V.tags L (by omega) U s2J.role s2J.codeLog s2J.rowVars s2J.rows s2J.lanes hL2) (by omega) V.tags V.jointKey e2J C A_xev)
        y0 d_mask epsIt (C.ldec_link d_mask epsIt) hy0_mem ?_ ?_
      · intro j
        have hj0 : j.1 = 0 := by simpa [S_first, epsIt, squeezeIt] using j.isLt
        have hj_eq : j = ⟨0, hj0 ▸ j.isLt⟩ := Fin.ext hj0
        rw [hj_eq, widePts_zero]
        exact hy0_mem
      · intro t0 ht0 hfirst0
        have hnc0 : noCollB (Ls.take t0) = true := (noCollB_iff _).mpr (noCollL_take Ls t0 hnc)
        have hseg_Ls : ∀ q ∈ chainSegQs C G d_ch0 (childIts ++ maskIts), q ∈ Ls.map Prod.fst := by
          intro q hq
          rw [chainSegQs_append] at hq
          rcases List.mem_append.mp hq with hq1 | hq2
          · exact hch_Ls q hq1
          · exact hmk_Ls q hq2
        have h0_link : Ls[t0]? = some (y0, G y0) →
            (y0, G y0).1 = C.link (chainSeg C G [] d_ch0 (childIts ++ maskIts)).2 epsIt := fun _ => by
          dsimp only [y0, d_mask, d_ch]
          rw [chainSeg_snd_append]
        have hseg_t0 := chainSeg_ordered C G hL hng_tgt d_ch0 (childIts ++ maskIts) hseg_Ls epsIt ht0 (h0_link ht0)
        have hmk_t0 : ∀ q ∈ chainSegQs C G d_ch maskIts, q ∈ (Ls.take t0).map Prod.fst := fun q hq =>
          hseg_t0 q (by rw [chainSegQs_append]; exact List.mem_append_right _ hq)
        obtain ⟨habs_t0, hsq_t0, hstart_ch_t0⟩ := hpre_ordered (childIts ++ maskIts) hseg_Ls epsIt ht0
          (h0_link ht0) (List.prefix_append _ _)
        have htb := htb_0 (Ls.take t0) (fun e he => hL e (List.mem_of_mem_take he))
          (noCollL_take Ls t0 hnc) habs_t0 hsq_t0 hstart_ch_t0 hmk_t0
        have hwd_1 : (S_first (by omega : 48 ≤ L)).wd epsIt = 1 := rfl
        have hb_eq : List.ofFn (wideVals G y0 (C.nxF (S_first (by omega : 48 ≤ L)) y0)
            ((S_first (by omega : 48 ≤ L)).wd epsIt)) = [d_eps] := by
          apply List.ext_getElem
          · simp only [List.length_ofFn, hwd_1, List.length_singleton]
          · intro i hi1 hi2
            have hi0 : i = 0 := by simp only [List.length_ofFn, hwd_1] at hi1; omega
            subst hi0
            simp only [List.getElem_ofFn, wideVals, wideValsN, List.getElem_cons_zero]
            rfl
        have htm : firstTauMT U (Vw2AS V.tags L (by omega) U s2J.role s2J.codeLog s2J.rowVars s2J.rows s2J.lanes hL2) V.tags e2J A_xev (Ls.take t0)
            ⟨outerKey, trial.state, T.tr2.counter + 54, T.root, ws_digs, T.wc,
              [tgt].flatMap Fp2.toBytes, [fr.fold.maskSum].flatMap Fp2.toBytes,
              none, [], [], none, none, [], none, []⟩ 0 = (fullTau.take 0, m0) := by
          unfold firstTauMT
          dsimp only
          rw [ite_eq_left_of_eq_true _ _ (eq_true rfl), hm_mask, List.take_zero]
        refine ⟨hnc0, hfirst0, _, 0, htb, by simp only [y0, C.ldec_link, epsIt, squeezeIt, Option.map_some],
          Or.inl rfl, hws_digs_len, hwc_len, fun h => by simp at h,
          fun h => False.elim ((by decide : (0 : UInt64) ≠ 6) h),
          fun h => False.elim ((by decide : (0 : UInt64) ≠ 75) h),
          by dsimp only [ChainEncF.wdF, y0]; rw [C.ldec_link]; rfl, ?_⟩
        dsimp only
        rw [htm, hb_eq, hsrc_cut_eq t0 habs_t0]
        refine ⟨hPj0, ?_⟩
        have hPj1' : rungSt Rd G_rung dat () [(m0, [FirstJointJCov.halvesEquiv d_eps])] := hPj1
        exact hPj1'
    · -- Case 2: `1 ≤ j_val ≤ 5` (fold round `r = j_val - 1`)
      let r : Fin 5 := ⟨j_val - 1, by omega⟩
      let pre := fr.fold.rounds.take r.1
      let d_pre := (chainSeg C G [] d_eps (foldRoundPairIts (some V.jointKey) 1 (by omega : 101 ≤ L) pre)).2
      let curPr := fr.fold.rounds.getD r.1 (Fp2.zero, Fp2.zero)
      let abCur : ItF R_J Ks_J L := ⟨⟨.std (some V.jointKey) (.absorb (ascii "b6b-source-fold-round")
        ([curPr.1, curPr.2].flatMap Fp2.toBytes)),
        ⟨⟨by decide +kernel, by rw [flatMap_fp2_toBytes_length]; show 16 * 2 < 2 ^ 64; omega⟩, by
          have h1 : (ascii "b6b-source-fold-round").length = 21 := by decide +kernel
          have h2 : ([curPr.1, curPr.2].flatMap Fp2.toBytes).length = 32 := by rw [flatMap_fp2_toBytes_length]; rfl
          simp only [TItem.len]; omega,
          by simp [rekeyShaped, R_J]⟩⟩, trivial⟩
      let sqCur := squeezeIt (by omega : 48 ≤ L) (some V.jointKey) (UInt64.ofNat (r.1 + 1))
      let d_mid := G (C.link d_pre abCur)
      let y0 := C.link d_mid sqCur
      have hr_lt : r.1 < fr.fold.rounds.length := by omega
      have hpre_len : pre.length = r.1 := by simp [pre, hr_lt.le]
      have hcur_eq : fr.fold.rounds[r.1]'hr_lt = curPr := by
        simp [curPr, List.getD_eq_getElem?_getD, hr_lt]
      have htake_rnd : fr.fold.rounds.take (r.1 + 1) = pre ++ [curPr] := by
        rw [← hcur_eq]; exact List.take_succ_eq_append_getElem hr_lt
      have hrnd_split : fr.fold.rounds = (pre ++ [curPr]) ++ fr.fold.rounds.drop (r.1 + 1) := by
        rw [← htake_rnd, List.take_append_drop]
      have hfold_split : foldIts =
          foldRoundPairIts (some V.jointKey) 1 (by omega : 101 ≤ L) pre ++
            [abCur, sqCur] ++
            foldRoundPairIts (some V.jointKey) (1 + UInt64.ofNat (pre ++ [curPr]).length) (by omega : 101 ≤ L)
              (fr.fold.rounds.drop (r.1 + 1)) := by
        have h1 : foldIts = foldRoundPairIts (some V.jointKey) 1 (by omega : 101 ≤ L)
            ((pre ++ [curPr]) ++ fr.fold.rounds.drop (r.1 + 1)) := by
          dsimp only [foldIts]; conv_lhs => rw [hrnd_split]
        rw [h1, foldRoundPairIts_append, foldRoundPairIts_append]
        have hlast : foldRoundPairIts (some V.jointKey) (1 + UInt64.ofNat pre.length) (by omega : 101 ≤ L) [curPr] =
            [abCur, sqCur] := by
          have hu_eq : (1 : UInt64) + UInt64.ofNat pre.length = UInt64.ofNat (r.1 + 1) := by
            rw [hpre_len]
            apply UInt64.ext
            simp [UInt64.toNat_add, UInt64.toNat_ofNat']
            have : r.1 < 5 := r.isLt
            omega
          rw [hu_eq]
          rfl
        rw [hlast]
      have hy0_mem : y0 ∈ Ls.map Prod.fst := by
        apply hfold_Ls
        change y0 ∈ chainSegQs C G d_eps foldIts
        rw [hfold_split, chainSegQs_append]
        refine List.mem_append_left _ ?_
        rw [chainSegQs_append]
        refine List.mem_append_right _ ?_
        change y0 ∈ chainSegQs C G d_pre [abCur, sqCur]
        exact List.mem_cons_of_mem _ List.mem_cons_self
      have hwd_1 : (S_first (by omega : 48 ≤ L)).wd sqCur = 1 := by
        have h6 : UInt64.ofNat (r.1 + 1) ≠ 6 := by
          intro h; have := congrArg UInt64.toNat h; simp [UInt64.toNat_ofNat'] at this; omega
        have h75 : UInt64.ofNat (r.1 + 1) ≠ 75 := by
          intro h; have := congrArg UInt64.toNat h; simp [UInt64.toNat_ofNat'] at this; omega
        dsimp only [S_first, sqCur, squeezeIt]
        rw [ite_eq_right_of_eq_false _ _ (eq_false h6), ite_eq_right_of_eq_false _ _ (eq_false h75)]
      refine wideHit_of_chainSeg_squeeze C (S_first (by omega : 48 ≤ L)) G Ls hL hng_tgt
        (BadFirstT U hbij (jointSrcVS (K := K) V.tags L (by omega) hr) (jointSrcUS V.tags L (by omega) U hr)
          (Vw2AS V.tags L (by omega) U s2J.role s2J.codeLog s2J.rowVars s2J.rows s2J.lanes hL2) (by omega) V.tags V.jointKey e2J C A_xev)
        y0 d_mid sqCur (C.ldec_link d_mid sqCur) hy0_mem ?_ ?_
      · intro j
        have hj_lt1 : j.1 < 1 := hwd_1 ▸ j.isLt
        have hj0 : j.1 = 0 := by omega
        have hj_eq : j = ⟨0, hj0 ▸ j.isLt⟩ := Fin.ext hj0
        rw [hj_eq, widePts_zero]
        exact hy0_mem
      · intro t0 ht0 hfirst0
        have hnc0 : noCollB (Ls.take t0) = true := (noCollB_iff _).mpr (noCollL_take Ls t0 hnc)
        let seg := childIts ++ maskIts ++ [epsIt] ++
          foldRoundPairIts (some V.jointKey) 1 (by omega : 101 ≤ L) pre ++ [abCur]
        have hseg_eq : (chainSeg C G [] d_ch0 seg).2 = d_mid := by
          dsimp only [seg]
          rw [chainSeg_snoc]; dsimp only
          rw [chainSeg_snd_append, chainSeg_snd_append, chainSeg_snd_append]
          rfl
        have hseg_Ls : ∀ q ∈ chainSegQs C G d_ch0 seg, q ∈ Ls.map Prod.fst := by
          intro q hq
          simp only [seg, List.append_assoc, chainSegQs_append, List.mem_append] at hq
          rcases hq with hq_ch | hq_mk | hq_ep | hq_pre_ab
          · exact hch_Ls q hq_ch
          · exact hmk_Ls q hq_mk
          · simp only [chainSegQs, List.mem_cons, List.not_mem_nil, or_false] at hq_ep
            subst hq_ep; exact heps_Ls
          · apply hfold_Ls
            change q ∈ chainSegQs C G d_eps foldIts
            rw [hfold_split, chainSegQs_append]
            refine List.mem_append_left _ ?_
            rw [chainSegQs_append]
            rcases hq_pre_ab with hq_pre | hq_ab
            · exact List.mem_append_left _ hq_pre
            · exact List.mem_append_right _ (by
                change q ∈ chainSegQs C G d_pre [abCur, sqCur]
                simp only [chainSegQs, List.mem_cons, List.not_mem_nil, or_false] at hq_ab ⊢
                exact Or.inl hq_ab)
        have hseg_t0 := chainSeg_ordered C G hL hng_tgt d_ch0 seg hseg_Ls sqCur ht0 (by rw [hseg_eq])
        have hseg_pfx : childIts <+: seg := by
          simp only [seg, List.append_assoc]; exact List.prefix_append _ _
        obtain ⟨habs_t0, hsq_t0, hstart_ch_t0⟩ := hpre_ordered seg hseg_Ls sqCur ht0 (by rw [hseg_eq]) hseg_pfx
        simp only [seg, List.append_assoc, chainSegQs_append] at hseg_t0
        have hmk_t0 : ∀ q ∈ chainSegQs C G d_ch maskIts, q ∈ (Ls.take t0).map Prod.fst := fun q hq =>
          hseg_t0 q (List.mem_append_right _ (List.mem_append_left _ hq))
        have heps_t0 : C.link d_mask epsIt ∈ (Ls.take t0).map Prod.fst :=
          hseg_t0 _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ List.mem_cons_self)))
        have hpre_t0 : ∀ q ∈ chainSegQs C G d_eps (foldRoundPairIts (some V.jointKey) 1 (by omega : 101 ≤ L) pre),
            q ∈ (Ls.take t0).map Prod.fst := fun q hq =>
          hseg_t0 q (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
            (List.mem_append_left _ hq))))
        have habCur_t0 : C.link d_pre abCur ∈ (Ls.take t0).map Prod.fst :=
          hseg_t0 _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
            (List.mem_append_right _ List.mem_cons_self))))
        have htb := htb_15 (Ls.take t0) r (fun e he => hL e (List.mem_of_mem_take he))
          (noCollL_take Ls t0 hnc) habs_t0 hsq_t0 hstart_ch_t0 hmk_t0 heps_t0 hpre_t0 habCur_t0
        let foldDigsPre := ((chainSeg C G [] d_eps (foldRoundPairIts (some V.jointKey) 1 (by omega : 101 ≤ L) pre)).1.filter
          (fun e => FirstJointJCov.sqDigsOf.match_1 (motive := fun _ => Bool) e.1.1.1 (fun _ _ => true) (fun _ => false))).map Prod.snd
        have hfd_pre_len : foldDigsPre.length = r.1 := by
          have hfl_gen : ∀ (c0 : UInt64) (ms : List (Fp2 × Fp2)) (d0 : Dig),
              ((chainSeg C G [] d0 (foldRoundPairIts (some V.jointKey) c0 (by omega : 101 ≤ L) ms)).1.filter
                (fun e => FirstJointJCov.sqDigsOf.match_1 (motive := fun _ => Bool) e.1.1.1 (fun _ _ => true) (fun _ => false))).length = ms.length := by
            intro c0 ms
            induction ms generalizing c0 with
            | nil => intro d0; rfl
            | cons m ms ih =>
              intro d0
              rw [foldRoundPairIts]
              simp only [chainSeg_fst_append, List.filter_append, List.length_append, List.length_cons, ih (c0 + 1) _]
              rw [chainSeg_filter_sq_pair C G d0 _ _ rfl rfl]
              omega
          rw [List.length_map, hfl_gen 1 pre d_eps, hpre_len]
        have hfd_pre_eq : foldDigsPre = foldDigsL.take r.1 := by
          have hfold_seg1 : (chainSeg C G [] d_eps foldIts).1 =
              (chainSeg C G [] d_eps (foldRoundPairIts (some V.jointKey) 1 (by omega : 101 ≤ L) pre)).1 ++
              (chainSeg C G [] d_pre ([abCur, sqCur] ++
                foldRoundPairIts (some V.jointKey) (1 + UInt64.ofNat (pre ++ [curPr]).length) (by omega : 101 ≤ L)
                  (fr.fold.rounds.drop (r.1 + 1)))).1 := by
            conv_lhs => rw [hfold_split, List.append_assoc, chainSeg_fst_append]
          have hfd_split : foldDigsL = foldDigsPre ++
              ((chainSeg C G [] d_pre ([abCur, sqCur] ++
                foldRoundPairIts (some V.jointKey) (1 + UInt64.ofNat (pre ++ [curPr]).length) (by omega : 101 ≤ L)
                  (fr.fold.rounds.drop (r.1 + 1)))).1.filter
                (fun e => FirstJointJCov.sqDigsOf.match_1 (motive := fun _ => Bool) e.1.1.1 (fun _ _ => true) (fun _ => false))).map Prod.snd := by
            dsimp only [foldDigsL, foldDigsPre]
            rw [hfold_seg1, List.filter_append, List.map_append]
          rw [hfd_split, List.take_left' hfd_pre_len]
        have hfd_get : foldDigsL[r.1]'(by rw [hfl_len']; exact r.isLt) = G y0 := by
          have h1 : foldDigsL = foldDigsPre ++ (G y0 ::
              ((chainSeg C G [] (G y0)
                (foldRoundPairIts (some V.jointKey) (1 + UInt64.ofNat (pre ++ [curPr]).length) (by omega : 101 ≤ L)
                  (fr.fold.rounds.drop (r.1 + 1)))).1.filter
                (fun e => FirstJointJCov.sqDigsOf.match_1 (motive := fun _ => Bool) e.1.1.1 (fun _ _ => true) (fun _ => false))).map Prod.snd) := by
            have hfold_seg2 : (chainSeg C G [] d_eps foldIts).1 =
                (chainSeg C G [] d_eps (foldRoundPairIts (some V.jointKey) 1 (by omega : 101 ≤ L) pre)).1 ++
                [(abCur, d_mid), (sqCur, G y0)] ++
                (chainSeg C G [] (G y0)
                  (foldRoundPairIts (some V.jointKey) (1 + UInt64.ofNat (pre ++ [curPr]).length) (by omega : 101 ≤ L)
                    (fr.fold.rounds.drop (r.1 + 1)))).1 := by
              conv_lhs => rw [hfold_split, List.append_assoc, chainSeg_fst_append, chainSeg_fst_append]
              rw [← List.append_assoc]
              rfl
            dsimp only [foldDigsL, foldDigsPre]
            rw [hfold_seg2, List.filter_append, List.filter_append, List.map_append, List.map_append]
            have hmid : ([(abCur, d_mid), (sqCur, G y0)].filter
                (fun e => FirstJointJCov.sqDigsOf.match_1 (motive := fun _ => Bool) e.1.1.1 (fun _ _ => true) (fun _ => false))).map Prod.snd = [G y0] := rfl
            rw [List.append_assoc, hmid, List.singleton_append]
          have hlen_p : foldDigsPre.length = r.1 := hfd_pre_len
          simp only [h1, List.getElem_append_right (by omega : foldDigsPre.length ≤ r.1),
            hlen_p, Nat.sub_self, List.getElem_cons_zero]
        have hc_nz : UInt64.ofNat (r.1 + 1) ≠ 0 := by
          intro h; have := congrArg UInt64.toNat h; simp at this; omega
        have hc_rng : 1 ≤ (UInt64.ofNat (r.1 + 1)).toNat ∧ (UInt64.ofNat (r.1 + 1)).toNat ≤ 5 := by
          have hr5 : r.1 < 5 := r.isLt
          simp [UInt64.toNat_ofNat']; omega
        have hc_m1 : (UInt64.ofNat (r.1 + 1)).toNat - 1 = r.1 := by
          have hr5 : r.1 < 5 := r.isLt
          simp [UInt64.toNat_ofNat']; omega
        have hfull_take : fullTau.take (r.1 + 1) = epsEnt :: foldEnts.take r.1 := by
          change (epsEnt :: (foldEnts ++ [colEnt, batEnt])).take (r.1 + 1) = epsEnt :: foldEnts.take r.1
          rw [List.take_succ_cons, List.take_append_of_le_length (by rw [hfoldEnts_len]; exact r.isLt.le)]
        have hfoldEnts_take : foldEnts.take r.1 =
            (pre.zip foldDigsPre).map fun (pr, d) => (mFold pr, [FirstJointJCov.halvesEquiv d]) := by
          dsimp only [foldEnts]
          rw [← List.map_take, list_take_zip, ← hfd_pre_eq]
        have hrj : r.1 + 1 = j_val := by dsimp only [r]; omega
        have hfull_succ : fullTau.take (j_val + 1) =
            fullTau.take j_val ++ [(mFold curPr, [FirstJointJCov.halvesEquiv (G y0)])] := by
          rw [← hrj]
          have hlt : r.1 + 1 < fullTau.length := by rw [hfull_len]; omega
          rw [List.take_succ_eq_append_getElem hlt]
          have hget_fold : foldEnts[r.1]'(by rw [hfoldEnts_len]; exact r.isLt) =
              (mFold curPr, [FirstJointJCov.halvesEquiv (G y0)]) := by
            simp only [foldEnts, List.getElem_map, List.getElem_zip, hcur_eq, hfd_get]
          have hfull_get : fullTau[r.1 + 1]'hlt = foldEnts[r.1]'(by rw [hfoldEnts_len]; exact r.isLt) := by
            change (([epsEnt] ++ foldEnts) ++ [colEnt, batEnt])[r.1 + 1]'hlt = foldEnts[r.1]'_
            rw [List.getElem_append_left (by simp only [List.length_append, List.length_singleton, hfoldEnts_len]; omega)]
            rfl
          rw [hfull_get, hget_fold]
        have hb_eq : List.ofFn (wideVals G y0 (C.nxF (S_first (by omega : 48 ≤ L)) y0)
            ((S_first (by omega : 48 ≤ L)).wd sqCur)) = [G y0] := by
          apply List.ext_getElem
          · simp only [List.length_ofFn, hwd_1, List.length_singleton]
          · intro i hi1 hi2
            have hi0 : i = 0 := by simp only [List.length_ofFn, hwd_1] at hi1; omega
            subst hi0
            simp only [List.getElem_ofFn, wideVals, wideValsN, List.getElem_cons_zero]
        have htm : firstTauMT U (Vw2AS V.tags L (by omega) U s2J.role s2J.codeLog s2J.rowVars s2J.rows s2J.lanes hL2) V.tags e2J A_xev (Ls.take t0)
            ⟨outerKey, trial.state, T.tr2.counter + 54, T.root, ws_digs, T.wc,
              [tgt].flatMap Fp2.toBytes, [fr.fold.maskSum].flatMap Fp2.toBytes,
              some d_eps, pre, foldDigsPre, some curPr, none, [], none, []⟩
            (UInt64.ofNat (r.1 + 1)) = (fullTau.take (r.1 + 1), mFold curPr) := by
          unfold firstTauMT
          dsimp only
          rw [ite_eq_right_of_eq_false _ _ (eq_false hc_nz),
            ite_eq_left_of_eq_true _ _ (eq_true hc_rng),
            hm_mask, hfull_take, hfoldEnts_take]
          rfl
        refine ⟨hnc0, hfirst0, _, UInt64.ofNat (r.1 + 1), htb,
          by simp only [y0, C.ldec_link, sqCur, squeezeIt, Option.map_some],
          Or.inr (Or.inl hc_rng), hws_digs_len, hwc_len,
          fun _ => by rw [hc_m1, hpre_len, hfd_pre_len]; exact ⟨rfl, rfl⟩,
          fun h => by rw [h] at hc_rng; simp at hc_rng,
          fun h => by rw [h] at hc_rng; simp at hc_rng,
          by dsimp only [ChainEncF.wdF, y0]; rw [C.ldec_link, List.length_ofFn]; rfl, ?_⟩
        dsimp only
        rw [htm, hb_eq, hsrc_cut_eq t0 habs_t0, hrj]
        refine ⟨hPj0, ?_⟩
        have hPj1' : rungSt Rd G_rung dat ()
            (fullTau.take j_val ++ [(mFold curPr, [FirstJointJCov.halvesEquiv (G y0)])]) := hfull_succ ▸ hPj1
        exact hPj1'
    · -- Case 3: `j_tel = 6` (`chIdxIts`, starting at counter `6`)
      let sq6 := squeezeIt (by omega : 48 ≤ L) (some V.jointKey) 6
      let y0 := C.link d_w2 sq6
      have hwd69 : (S_first (by omega : 48 ≤ L)).wd sq6 = 69 := rfl
      obtain ⟨hpts69, hvals69⟩ := sqRangeIts_widePts_vals (by omega : 48 ≤ L) C (S_first (by omega : 48 ≤ L))
        G (some V.jointKey) 6 69 (by decide) rfl (fun _ => rfl) d_w2
      have hch_first : chIdxIts = sq6 :: sqRangeIts (by omega : 48 ≤ L) (some V.jointKey) (6 + 1) 68 :=
        sqRangeIts_succ (by omega : 48 ≤ L) (some V.jointKey) 6 68
      have hy0_mem : y0 ∈ Ls.map Prod.fst := by
        apply hchIdx_Ls
        change y0 ∈ chainSegQs C G d_w2 chIdxIts
        rw [hch_first]
        exact List.mem_cons_self
      refine wideHit_of_chainSeg_squeeze C (S_first (by omega : 48 ≤ L)) G Ls hL hng_tgt
        (BadFirstT U hbij (jointSrcVS (K := K) V.tags L (by omega) hr) (jointSrcUS V.tags L (by omega) U hr)
          (Vw2AS V.tags L (by omega) U s2J.role s2J.codeLog s2J.rowVars s2J.rows s2J.lanes hL2) (by omega) V.tags V.jointKey e2J C A_xev)
        y0 d_w2 sq6 (C.ldec_link d_w2 sq6) hy0_mem ?_ ?_
      · intro j
        rw [hpts69 j]
        apply hchIdx_Ls
        have hj_lt : j.1 < 69 := hwd69 ▸ j.isLt
        have hj_len : j.1 < chIdxIts.length := by
          rw [sqRangeIts_length]; exact hj_lt
        have hget : chIdxIts[j.1]'hj_len =
            squeezeIt (by omega : 48 ≤ L) (some V.jointKey) (6 + UInt64.ofNat j.1) :=
          sqRangeIts_getElem (by omega : 48 ≤ L) (some V.jointKey) 6 69 j.1 hj_len
        have hsplit : chIdxIts = chIdxIts.take j.1 ++
            squeezeIt (by omega : 48 ≤ L) (some V.jointKey) (6 + UInt64.ofNat j.1) ::
              chIdxIts.drop (j.1 + 1) := by
          conv_lhs => rw [list_split_at chIdxIts hj_len, hget]
        have h_rhs : chainSegQs C G d_w2 chIdxIts = chainSegQs C G d_w2 (chIdxIts.take j.1) ++
            chainSegQs C G (chainSeg C G [] d_w2 (chIdxIts.take j.1)).2
              (squeezeIt (by omega : 48 ≤ L) (some V.jointKey) (6 + UInt64.ofNat j.1) ::
                chIdxIts.drop (j.1 + 1)) := by
          conv_lhs => rw [hsplit, chainSegQs_append]
        rw [h_rhs]
        exact List.mem_append_right _ List.mem_cons_self
      · intro t0 ht0 hfirst0
        have hnc0 : noCollB (Ls.take t0) = true := (noCollB_iff _).mpr (noCollL_take Ls t0 hnc)
        let seg := childIts ++ maskIts ++ [epsIt] ++ foldIts ++ w2Its
        have hseg_eq : (chainSeg C G [] d_ch0 seg).2 = d_w2 := by
          dsimp only [seg]
          rw [chainSeg_snd_append, chainSeg_snd_append, chainSeg_snd_append, chainSeg_snd_append]
          rfl
        have hseg_Ls : ∀ q ∈ chainSegQs C G d_ch0 seg, q ∈ Ls.map Prod.fst := by
          intro q hq
          simp only [seg, List.append_assoc, chainSegQs_append, List.mem_append] at hq
          rcases hq with hq_ch | hq_mk | hq_ep | hq_fl | hq_w2
          · exact hch_Ls q hq_ch
          · exact hmk_Ls q hq_mk
          · simp only [chainSegQs, List.mem_cons, List.not_mem_nil, or_false] at hq_ep
            subst hq_ep; exact heps_Ls
          · exact hfold_Ls q hq_fl
          · exact hw2_Ls q hq_w2
        have hseg_t0 := chainSeg_ordered C G hL hng_tgt d_ch0 seg hseg_Ls sq6 ht0 (by rw [hseg_eq])
        have hseg_pfx : childIts <+: seg := by
          simp only [seg, List.append_assoc]; exact List.prefix_append _ _
        obtain ⟨habs_t0, hsq_t0, hstart_ch_t0⟩ := hpre_ordered seg hseg_Ls sq6 ht0 (by rw [hseg_eq]) hseg_pfx
        simp only [seg, List.append_assoc, chainSegQs_append] at hseg_t0
        have hmk_t0 : ∀ q ∈ chainSegQs C G d_ch maskIts, q ∈ (Ls.take t0).map Prod.fst := fun q hq =>
          hseg_t0 q (List.mem_append_right _ (List.mem_append_left _ hq))
        have heps_t0 : C.link d_mask epsIt ∈ (Ls.take t0).map Prod.fst :=
          hseg_t0 _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ List.mem_cons_self)))
        have hfold_t0 : ∀ q ∈ chainSegQs C G d_eps foldIts, q ∈ (Ls.take t0).map Prod.fst := fun q hq =>
          hseg_t0 q (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
            (List.mem_append_left _ hq))))
        have hw2_t0 : ∀ q ∈ chainSegQs C G d_fold w2Its, q ∈ (Ls.take t0).map Prod.fst := fun q hq =>
          hseg_t0 q (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
            (List.mem_append_right _ hq))))
        have htb := htb_6 (Ls.take t0) (fun e he => hL e (List.mem_of_mem_take he))
          (noCollL_take Ls t0 hnc) habs_t0 hsq_t0 hstart_ch_t0 hmk_t0 heps_t0 hfold_t0 hw2_t0
        have hfull_take : fullTau.take 6 = epsEnt :: foldEnts := by
          have hfull_6 : fullTau = ([epsEnt] ++ foldEnts) ++ [colEnt, batEnt] := rfl
          have hlen6 : ([epsEnt] ++ foldEnts).length = 6 := by
            simp only [List.length_append, List.length_singleton, hfoldEnts_len]
          rw [hfull_6, List.take_append_of_le_length hlen6.ge, List.take_of_length_le hlen6.le]
          rfl
        have hfull_succ : fullTau.take 7 = fullTau.take 6 ++ [(mCol, chIdxDigs.map FirstJointJCov.halvesEquiv)] := by
          rw [List.take_succ_eq_append_getElem (by omega)]
          have hcol_get : fullTau[6]'(by omega) = colEnt := by
            have h1 : fullTau = ([epsEnt] ++ foldEnts) ++ [colEnt, batEnt] := rfl
            have hlen6 : ([epsEnt] ++ foldEnts).length = 6 := by
              simp only [List.length_append, List.length_singleton, hfoldEnts_len]
            have hle : ([epsEnt] ++ foldEnts).length ≤ 6 := hlen6.le
            change (([epsEnt] ++ foldEnts) ++ [colEnt, batEnt])[6]'_ = colEnt
            rw [List.getElem_append_right hle]
            simp only [hlen6, Nat.sub_self, List.getElem_cons_zero]
          rw [hcol_get]
        have hc6_rng : ¬ (1 ≤ (6 : UInt64).toNat ∧ (6 : UInt64).toNat ≤ 5) := by decide
        have hc6_nz : (6 : UInt64) ≠ 0 := by decide
        have htm : firstTauMT U (Vw2AS V.tags L (by omega) U s2J.role s2J.codeLog s2J.rowVars s2J.rows s2J.lanes hL2) V.tags e2J A_xev (Ls.take t0)
            ⟨outerKey, trial.state, T.tr2.counter + 54, T.root, ws_digs, T.wc,
              [tgt].flatMap Fp2.toBytes, [fr.fold.maskSum].flatMap Fp2.toBytes,
              some d_eps, fr.fold.rounds, foldDigsL, none, some fr.nextRoot, [], none, []⟩ 6 =
            (fullTau.take 6, mCol) := by
          unfold firstTauMT
          dsimp only
          simp only [Option.getD_some]
          rw [ite_eq_right_of_eq_false _ _ (eq_false hc6_nz),
            ite_eq_right_of_eq_false _ _ (eq_false hc6_rng),
            ite_eq_left_of_eq_true _ _ (eq_true trivial),
            hm_mask, hw2_log_eq t0 hw2_t0, hfull_take]
        refine ⟨hnc0, hfirst0, _, 6, htb, by simp only [y0, C.ldec_link, sq6, squeezeIt, Option.map_some],
          Or.inr (Or.inr (Or.inl rfl)), hws_digs_len, hwc_len,
          fun h => False.elim (hc6_rng h), fun _ => ⟨hrd5, hfl_len'⟩,
          fun h => False.elim ((by decide : (6 : UInt64) ≠ 75) h),
          by dsimp only [ChainEncF.wdF, y0]; rw [C.ldec_link, List.length_ofFn]; rfl, ?_⟩
        rw [htm, hvals69, hsrc_cut_eq t0 habs_t0]
        refine ⟨hPj0, ?_⟩
        have hPj1' : rungSt Rd G_rung dat ()
            (fullTau.take 6 ++ [(mCol, chIdxDigs.map FirstJointJCov.halvesEquiv)]) := hfull_succ ▸ hPj1
        exact hPj1'
    · -- Case 4: `j_tel = 7` (`batIts`, starting at counter `75`)
      let sq75 := squeezeIt (by omega : 48 ≤ L) (some V.jointKey) 75
      let y0 := C.link d_bat0 sq75
      have hwd551 : (S_first (by omega : 48 ≤ L)).wd sq75 = 551 := rfl
      obtain ⟨hpts551, hvals551⟩ := sqRangeIts_widePts_vals (by omega : 48 ≤ L) C (S_first (by omega : 48 ≤ L))
        G (some V.jointKey) 75 551 (by decide) rfl (fun _ => rfl) d_bat0
      have hbat_first : batIts = sq75 :: sqRangeIts (by omega : 48 ≤ L) (some V.jointKey) (75 + 1) 550 :=
        sqRangeIts_succ (by omega : 48 ≤ L) (some V.jointKey) 75 550
      have hy0_mem : y0 ∈ Ls.map Prod.fst := by
        apply hbat_Ls
        change y0 ∈ chainSegQs C G d_bat0 batIts
        rw [hbat_first]
        exact List.mem_cons_self
      refine wideHit_of_chainSeg_squeeze C (S_first (by omega : 48 ≤ L)) G Ls hL hng_tgt
        (BadFirstT U hbij (jointSrcVS (K := K) V.tags L (by omega) hr) (jointSrcUS V.tags L (by omega) U hr)
          (Vw2AS V.tags L (by omega) U s2J.role s2J.codeLog s2J.rowVars s2J.rows s2J.lanes hL2) (by omega) V.tags V.jointKey e2J C A_xev)
        y0 d_bat0 sq75 (C.ldec_link d_bat0 sq75) hy0_mem ?_ ?_
      · intro j
        rw [hpts551 j]
        apply hbat_Ls
        exact sqRangeIts_mem_chainSegQs (by omega : 48 ≤ L) C G (some V.jointKey) 75 551 d_bat0 j.1 (hwd551 ▸ j.isLt)
      · intro t0 ht0 hfirst0
        have hnc0 : noCollB (Ls.take t0) = true := (noCollB_iff _).mpr (noCollL_take Ls t0 hnc)
        let t3allIts := opsToIts (some V.jointKey) (jointT3Ops ptarget gens ++
          [Op.absorb (ascii "joint-classifier-w2-bat-weights") (ascii "scalar,ordered-source-and-u")]) hb_t3all
        let seg := childIts ++ maskIts ++ [epsIt] ++ foldIts ++ w2Its ++ chIdxIts ++ t3allIts
        have hseg_eq : (chainSeg C G [] d_ch0 seg).2 = d_bat0 := by
          dsimp only [seg, t3allIts]
          rw [chainSeg_snd_append, chainSeg_snd_append, chainSeg_snd_append, chainSeg_snd_append,
            chainSeg_snd_append, chainSeg_snd_append, ht3all_its, chainSeg_snoc]; dsimp only
          rfl
        have hseg_Ls : ∀ q ∈ chainSegQs C G d_ch0 seg, q ∈ Ls.map Prod.fst := by
          intro q hq
          simp only [seg, List.append_assoc, chainSegQs_append, List.mem_append] at hq
          rcases hq with hq_ch | hq_mk | hq_ep | hq_fl | hq_w2 | hq_ci | hq_t3a
          · exact hch_Ls q hq_ch
          · exact hmk_Ls q hq_mk
          · simp only [chainSegQs, List.mem_cons, List.not_mem_nil, or_false] at hq_ep
            subst hq_ep; exact heps_Ls
          · exact hfold_Ls q hq_fl
          · exact hw2_Ls q hq_w2
          · exact hchIdx_Ls q hq_ci
          · rw [show t3allIts = t3Its ++ [abBatIt] from ht3all_its, chainSegQs_append] at hq_t3a
            rcases List.mem_append.mp hq_t3a with hq_t3 | hq_bat0
            · exact ht3_Ls q hq_t3
            · simp only [chainSegQs, List.mem_cons, List.not_mem_nil, or_false] at hq_bat0
              subst hq_bat0; exact hbat0_Ls
        have hseg_t0 := chainSeg_ordered C G hL hng_tgt d_ch0 seg hseg_Ls sq75 ht0 (by rw [hseg_eq])
        have hseg_pfx : childIts <+: seg := by
          simp only [seg, List.append_assoc]; exact List.prefix_append _ _
        obtain ⟨habs_t0, hsq_t0, hstart_ch_t0⟩ := hpre_ordered seg hseg_Ls sq75 ht0 (by rw [hseg_eq]) hseg_pfx
        simp only [seg, List.append_assoc, chainSegQs_append] at hseg_t0
        have hmk_t0 : ∀ q ∈ chainSegQs C G d_ch maskIts, q ∈ (Ls.take t0).map Prod.fst := fun q hq =>
          hseg_t0 q (List.mem_append_right _ (List.mem_append_left _ hq))
        have heps_t0 : C.link d_mask epsIt ∈ (Ls.take t0).map Prod.fst :=
          hseg_t0 _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ List.mem_cons_self)))
        have hfold_t0 : ∀ q ∈ chainSegQs C G d_eps foldIts, q ∈ (Ls.take t0).map Prod.fst := fun q hq =>
          hseg_t0 q (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
            (List.mem_append_left _ hq))))
        have hw2_t0 : ∀ q ∈ chainSegQs C G d_fold w2Its, q ∈ (Ls.take t0).map Prod.fst := fun q hq =>
          hseg_t0 q (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
            (List.mem_append_right _ (List.mem_append_left _ hq)))))
        have hchIdx_t0 : ∀ q ∈ chainSegQs C G d_w2 chIdxIts, q ∈ (Ls.take t0).map Prod.fst := fun q hq =>
          hseg_t0 q (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
            (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hq))))))
        have ht3all_t0 : ∀ q ∈ chainSegQs C G d_chIdx t3allIts, q ∈ (Ls.take t0).map Prod.fst := fun q hq =>
          hseg_t0 q (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
            (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ hq))))))
        have htb := htb_75 (Ls.take t0) (fun e he => hL e (List.mem_of_mem_take he))
          (noCollL_take Ls t0 hnc) habs_t0 hsq_t0 hstart_ch_t0 hmk_t0 heps_t0 hfold_t0 hw2_t0 hchIdx_t0 ht3all_t0
        have hfull_take : fullTau.take 7 = epsEnt :: foldEnts ++ [colEnt] := by
          have hfull_7 : fullTau = ([epsEnt] ++ foldEnts ++ [colEnt]) ++ [batEnt] :=
            (List.append_assoc ([epsEnt] ++ foldEnts) [colEnt] [batEnt]).symm
          have hlen7 : ([epsEnt] ++ foldEnts ++ [colEnt]).length = 7 := by
            simp only [List.length_append, List.length_singleton, hfoldEnts_len]
          rw [hfull_7, List.take_append_of_le_length hlen7.ge, List.take_of_length_le hlen7.le]
          rfl
        have hfull_succ : fullTau.take 8 = fullTau.take 7 ++ [(mBat, batDigs.map FirstJointJCov.halvesEquiv)] := by
          rw [List.take_succ_eq_append_getElem (by omega)]
          have hbat_get : fullTau[7]'(by omega) = batEnt := by
            have h1 : fullTau = ([epsEnt] ++ foldEnts) ++ [colEnt, batEnt] := rfl
            have hlen6 : ([epsEnt] ++ foldEnts).length = 6 := by
              simp only [List.length_append, List.length_singleton, hfoldEnts_len]
            have hle : ([epsEnt] ++ foldEnts).length ≤ 7 := by omega
            change (([epsEnt] ++ foldEnts) ++ [colEnt, batEnt])[7]'_ = batEnt
            rw [List.getElem_append_right hle]
            simp only [hlen6]
            rfl
          rw [hbat_get]
        have hc75_nz : (75 : UInt64) ≠ 0 := by decide
        have hc75_rng : ¬ (1 ≤ (75 : UInt64).toNat ∧ (75 : UInt64).toNat ≤ 5) := by decide
        have hc75_ne6 : (75 : UInt64) ≠ 6 := by decide
        let sd75 : FirstSqData :=
          ⟨outerKey, trial.state, T.tr2.counter + 54, T.root, ws_digs, T.wc,
            [tgt].flatMap Fp2.toBytes, [fr.fold.maskSum].flatMap Fp2.toBytes,
            some d_eps, fr.fold.rounds, foldDigsL, none, some fr.nextRoot, chIdxDigs,
            some ptarget, gens⟩
        have htb75_loc : traceFirstFromSq V.jointKey C (Ls.take t0) y0 = some sd75 := htb
        have hchIdx_len_loc : sd75.chIdxDigs.length = 69 := by
          dsimp only [sd75, chIdxDigs, chIdxIts]
          simp only [List.length_map, chainSeg_fst_length, List.length_nil, Nat.zero_add]
          exact sqRangeIts_length _ _ _ _
        have htm : firstTauMT U (Vw2AS V.tags L (by omega) U s2J.role s2J.codeLog s2J.rowVars s2J.rows s2J.lanes hL2) V.tags e2J A_xev (Ls.take t0) sd75 75 = (fullTau.take 7, mBat) := by
          unfold firstTauMT
          dsimp only [sd75]
          simp only [Option.getD_some]
          rw [ite_eq_right_of_eq_false _ _ (eq_false hc75_nz),
            ite_eq_right_of_eq_false _ _ (eq_false hc75_rng),
            ite_eq_right_of_eq_false _ _ (eq_false hc75_ne6),
            hm_mask, hw2_log_eq t0 hw2_t0, hfull_take]
        refine ⟨hnc0, hfirst0, sd75, 75, htb75_loc,
          by simp only [y0, C.ldec_link, sq75, squeezeIt, Option.map_some],
          Or.inr (Or.inr (Or.inr rfl)), hws_digs_len, hwc_len,
          fun h => False.elim (hc75_rng h),
          fun h => False.elim (hc75_ne6 h),
          fun _ => ⟨hrd5, hfl_len', hchIdx_len_loc⟩,
          by dsimp only [ChainEncF.wdF, y0]; rw [C.ldec_link, List.length_ofFn]; rfl, ?_⟩
        rw [htm, hvals551, hsrc_cut_eq t0 habs_t0]
        refine ⟨hPj0, ?_⟩
        have hPj1' : rungSt Rd G_rung dat ()
            (fullTau.take 7 ++ [(mBat, batDigs.map FirstJointJCov.halvesEquiv)]) := hfull_succ ▸ hPj1
        exact hPj1'



end Sub

/-! ## Non-vacuity -/

section NonVac

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := (64 : ℕ) ≤ 384
  honestAccepts _ :=
    AuContract (ZK60.Lib.SegmentRun.JRunSoundClosure.TwRung.auLeaf
      (ZK60.Lib.SegmentRun.JPrivacy.QLTree.lrV2OC (L := 384)).oc) lrV2 (oqS (by norm_num))
    ∧ ¬ AuContract (CenAuSJ.auTrue (L := 64)) lrV2 (oqS le_rfl)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), (by show (64 : ℕ) ≤ 384; norm_num), CenAuSJ.auContract_S _, CenAuSJ.fx_auTrue_not le_rfl⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.CenFjSubSJ
