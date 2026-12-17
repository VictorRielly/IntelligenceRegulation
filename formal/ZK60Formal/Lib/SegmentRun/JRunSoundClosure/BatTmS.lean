/-
D108, the S bundle's window system (the J7 instance lane): **`RungTrJ.TermW` at S's final pass** for every rung
window whose heads are block `k`'s gated rung heads (`RungGJ.rungHdG` at S's parameters `jpS`, cap `nBS`, span
`BatHdS.loGS` / `hiGS`, run key `cfg.key`) and whose start is at least `1`, at the window run
`runP Pr (vOCSE2 ..)` for EVERY prover `Pr` (so for every adversary).

* **`rec0_SubG`**: `BatMsP.rec0_SubT` with the rung gate as a premise in place of a trace (`BatPb.pass_blkG`): block
  `k`'s record in the final pass is the terminal part's, with the terminal part's queries in the recording pass's
  log;
* **`logS_liftT`**: a query of S's recording pass is one of the window run's (`runP`, `vOCSE2_log`, `vOCSE_log`);
* **`termW_S`**: the twin of `RungGJ.termW_J`, at the span end `hiGS k - 3` (the gate leaves room for the two
  terminal absorbs and the squeezes after the draws, so the run chain at the draws ends at least four items before
  `hiGS k`; this keeps the last block's run chain within the fuel `40989`): the gate comes from the nonempty gated heads (`rungHdG_of`), the
  record from `rec0_SubG`, the head from `TwHead.jcTermOCHT_hd` (the terminal part recorded, so the bind accepted),
  the run chain from `RungGJ.runChain_of_fa` at the run key `cfg.key = some _` (the configuration's key pin), the
  logs from `RungLogJ.jcTermOCHT_sub` and `logS_liftT`, the span from the gate.

Named premises (none carrying a conclusion): the public pins `hL20`, `h0`, the run key pin `hkey`, the run root's start
`hcR`, the window's heads pin `hheads` and start `hs1` (facts of S's window system, `rfl` at the pinned family). No
probability bound; the constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `BatMsP`'s (`jTowerOps` at two values and no draws has six operations;
failure control: not five).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatMsP
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RungGJ
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.BatTmS

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.ProtocolClassify
open ZK60.J ZK60.J.Blk ZK60.J.Run
open ZK60.Lib ZK60.Lib.SegmentRun ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Circuit (GF)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2 laterChainR firstBlockR)
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (lrV2OC)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.InstalledReceiptLaw (JFrames)
open ZK60.B6b.TowerExec (BlockCfg FirstBlock Role BlockSrc FirstRungP NIt NItB keyBytes LaterTail)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.RunShape.ShieldU1 (ShieldU1Run)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBVer (JAccWG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBInst (jpS fOutT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHBr (vOCS hdrLenS nBS fHS OutS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatGtS (TrGS gate_SE2 loGS_pos)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.D4R (JcRD)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBLs (b4SSw)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RDRc (oRC expS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RDRn (cntBS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatSI (jSegS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RDSe2 (vOCSE2 vOCSE2_run)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWPassE (vOCSE_run)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AsmInst (runP)
open ZK60.Lib.SegmentRun.JHonest.TowerBackend (blockFirstGeometry)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (ChainEncF Wins runF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF forestJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBind (JWin5)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJT (KsT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWTwB (rsLat)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWSdP (cInS gOS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt (stepsF liftF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatHgG (nHS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatHdS (mHS loGS hiGS hdwF opBk eBS sHdBS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatTk (nBtS hdBFt)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSWf (WfS offS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatXOt (FstMsg)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBAuS (firstOCTA)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwRung (auLeaf AuOC)
open ZK60.Lib.SegmentRun.JHonest.WireVerify (PublicInstance)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwTerm (jcTermOCHT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwHead (FirstOCTH parentOp)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwPrim (wRet)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermPrim (jcBindBlockOC jcContextOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermPos (bindOps)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BlkRep (jcPreOps)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RungLogJ (Sub)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFaJ (Fa)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatPbS (termPS hIn_S)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBChs (runHd)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RungGJ (rungHdG)
open ZK60.Lib.SegmentRun.JTowerSound.FirstCtRd (ctMsg)
open ZK60.Lib.SegmentRun.JTowerSound.LaterKWin (toTFK)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RungTrJ (TermW)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatMsP (firstOCTHS firstOCTHS_to cap_of_rec)

section AtS

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) {R : ClassifyRunPublicP shieldS0}
  (cfg : JDeployedConfigS Hdr PB Θ R) (sJ : ClsStmt Hdr)
  (decOut : ClsStmt Hdr → List UInt8 → Dig → Dig → OC (QB Lq) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
  (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut)

include hL20 in
/-- **`hrec0` at the final pass under the rung gate** (module header). -/
theorem rec0_SubG (h0 : o0.1.1 = []) (nE : ℕ) (kO : Dig) (nT : ℕ) (dT dA dP : List UInt8)
    (G : QB Lq → Dig) (b : ClsStmt Hdr × JFrames) (k : ℕ) (hk : k < blocks) (Rk : List UInt8 → Bool)
    (kR : Option Dig)
    (hg : RungGJ.GateR (L := Lq) Rk kR (jpS cfg sJ) (nBS cfg sJ) (loGS cfg sJ) (hiGS cfg sJ) o0 k
      ((vOCSE2 cfg Lq sJ decOut d0 o0 nE kO nT dT dA dP b).run G)) :
    ∃ (fr : Core × Option (List UInt8)) (sc : BlockSrc × List Fp2 × List Fp2) (tM : Tr) (opsK : List Op),
      ((vOCSE2 cfg Lq sJ decOut d0 o0 nE kO nT dT dA dP b).run G).1.1.1.getD k o0
        = ((opsK ++ jStageOps k ((cfg.pubAt b.1).blockDigest k), fr.2), fr.1)
      ∧ ((vOCSE2 cfg Lq sJ decOut d0 o0 nE kO nT dT dA dP b).run G).1.2.1.getD k []
        = opsK ++ (jStageOps k ((cfg.pubAt b.1).blockDigest k) ++ (jcPreOps (jpS cfg sJ) (fun _ => 23) k fr
            ++ jTowerOps fr.1.aRoot fr.1.hRoot sc.2.1 sc.2.2 ((termPS Lq cfg sJ k fr sc tM).run G).1))
      ∧ ((vOCSE2 cfg Lq sJ decOut d0 o0 nE kO nT dT dA dP b).run G).2.getD k []
        = ((termPS Lq cfg sJ k fr sc tM).run G).2
      ∧ Fa G cfg.domain cfg.key (vOCS Lq cfg sJ decOut d0 o0 b)
          (tM, opsK ++ (jStageOps k ((cfg.pubAt b.1).blockDigest k) ++ jcPreOps (jpS cfg sJ) (fun _ => 23) k fr))
      ∧ Sub G (termPS Lq cfg sJ k fr sc tM) (vOCS Lq cfg sJ decOut d0 o0 b) := by
  rw [vOCSE2_run, vOCSE_run] at hg ⊢
  obtain ⟨fr, sc, tM, opsK, e1, e2, e3, e4, e5⟩ := BatPb.pass_blkG G _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ o0 blocks _ _
    (hIn_S Lq hL20 cfg sJ) k hk Rk kR (loGS cfg sJ) (hiGS cfg sJ) (loGS_pos cfg sJ k) h0 hg
  exact ⟨fr, sc, tM, opsK, e1, e2, e3, e4, e5⟩

/-- **A query of S's recording pass is one of the window run's.** -/
theorem logS_liftT (nE : ℕ) (kO : Dig) (nT : ℕ) (dT dA dP : List UInt8) (Pr : OC (QB Lq) Dig (ClsStmt Hdr × JFrames))
    (G : QB Lq → Dig) (y : QB Lq)
    (hy : y ∈ ((vOCS Lq cfg sJ decOut d0 o0 (Pr.run G)).runLog G).2.map Prod.fst) :
    y ∈ (OC.runLog G (runP Pr (vOCSE2 cfg Lq sJ decOut d0 o0 nE kO nT dT dA dP))).2.map Prod.fst := by
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hy
  refine List.mem_map_of_mem ?_
  unfold runP
  rw [OC.runLog_bind, RDSe2.vOCSE2_log, SWPassE.vOCSE_log]
  exact List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ hq))

variable {ι : Type} (Ks : Option Dig → Prop) [DecidablePred Ks] (st : ι → QB Lq) (hinj : Function.Injective st)
  (hst : ∀ c, decodeLink (st c).2.1 = none) (S : Steps (ItF (fun _ => false) Ks Lq)) (W : UInt64 → ℕ)

include hL20 in
/-- **`TermW` AT S'S FINAL PASS** for a rung window whose heads are block `k`'s gated rung heads and whose start is
at least `1` (module header). -/
theorem termW_S (h0 : o0.1.1 = []) (nE : ℕ) (kT : Dig) (nT : ℕ) (dT dA dP : List UInt8)
    (Pr : OC (QB Lq) Dig (ClsStmt Hdr × JFrames)) (hkO : Ks (some (cfg.pubAt sJ).blockKey))
    (kR : Dig) (hkey : cfg.key = some kR) (hkR : Ks (some kR)) (hL : (startMsg cfg.domain).length ≤ Lq) (cR : ι)
    (hcR : st cR = (some kR, ⟨startMsg cfg.domain, hL⟩))
    (Wd : Wins JWin5 ι (ItF (fun _ => false) Ks Lq) (QB Lq) Dig OutS) (k : Fin blocks) (w : JWin5)
    (sHd sEnt nH mH : ℕ)
    (hheads : ∀ a, Wd.heads w a = rungHdG (fun _ => false) Ks S (cfg.pubAt sJ).blockKey hkO W sHd sEnt nH mH cfg.key
      (jpS cfg sJ) (nBS cfg sJ) (loGS cfg sJ) (hiGS cfg sJ) o0 k.1 a)
    (hs1 : 1 ≤ Wd.s w) (H : QB Lq → Dig) :
    TermW (fun _ => false) Ks st hinj hst S Wd (runP Pr (vOCSE2 cfg Lq sJ decOut d0 o0 nE kT nT dT dA dP))
      (cfg.pubAt sJ).blockKey cR (loGS cfg sJ) (fun j => hiGS cfg sJ j - 3) k w H := by
  intro pre it post hh hs
  have hpre : pre ≠ [] := by
    rintro rfl
    rw [List.length_nil] at hs
    omega
  have hL256 : 256 ≤ Lq := le_trans (by norm_num) hL20
  rw [hheads, BatXIn.runP_run] at hh
  obtain ⟨hG, hh2⟩ := RungGJ.rungHdG_of (fun _ => false) Ks S _ hkO W sHd sEnt nH mH cfg.key (jpS cfg sJ)
    (nBS cfg sJ) (loGS cfg sJ) (hiGS cfg sJ) o0 k.1 _ pre it post hh
  obtain ⟨fr, sc, tM, opsK, q1, q2, q3, q4, q5⟩ := rec0_SubG Lq hL20 cfg sJ decOut d0 o0 h0 nE kT nT dT dA dP H
    (Pr.run H) k.1 k.2 (fun _ => false) cfg.key hG
  obtain ⟨hg1, -, -, hg4, hg5⟩ := hG
  obtain ⟨a, pre', rfl⟩ := List.exists_cons_of_ne_nil hpre
  have hpf := ChsJ.gHdG_pfx S sHd sEnt nH mH (runHd (fun _ => false) Ks Lq (some (cfg.pubAt sJ).blockKey) hkO W
    (((vOCSE2 cfg Lq sJ decOut d0 o0 nE kT nT dT dA dP (Pr.run H)).run H).2.getD k.1 []))
  unfold RungHdJ.rungHd at hh2
  rw [hh2, q3] at hpf
  rcases TwHead.jcTermOCHT_hd H (auLeaf (lrV2OC (L := Lq)).oc) (cfg.pubAt sJ).tags
      (jCfgV2 (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog) (firstOCTHS (cfg.pubAt sJ)) (nBS cfg sJ) k.1 fr sc tM
    with hnil | ⟨d, r, rest, hd, hr, hrec⟩
  · exfalso
    rw [firstOCTHS_to] at hnil
    have hnil' : ((termPS Lq cfg sJ k.1 fr sc tM).run H).2 = [] := hnil
    rw [hnil', RungHdJ.runHd_nil (fun _ => false) Ks (L := Lq) (some (cfg.pubAt sJ).blockKey) hkO W] at hpf
    exact List.cons_ne_nil _ _ (List.prefix_nil.mp hpf)
  rw [firstOCTHS_to] at hrec hd
  have hrec' : ((termPS Lq cfg sJ k.1 fr sc tM).run H).2
      = .absorb (ascii "b6b-native-rung-parent")
        ((jcContextOC (L := Lq) (cfg.pubAt sJ).blockKey laterV2 r.2.1).run H).toList :: rest := hrec
  have hcap : sc.2.1.length + sc.2.2.length ≤ nBS cfg sJ k.1 :=
    cap_of_rec H (auLeaf (lrV2OC (L := Lq)).oc) (cfg.pubAt sJ).tags
      (jCfgV2 (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog) (firstOCTA (lrV2OC (L := Lq)) (cfg.pubAt sJ))
      (nBS cfg sJ) k.1 fr sc tM (by
        show ((termPS Lq cfg sJ k.1 fr sc tM).run H).2 ≠ []
        rw [hrec']
        exact List.cons_ne_nil _ _)
  obtain ⟨hB, hC⟩ := RungLogJ.jcTermOCHT_sub H (auLeaf (lrV2OC (L := Lq)).oc) (cfg.pubAt sJ).tags
    (jCfgV2 (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog) (firstOCTA (lrV2OC (L := Lq)) (cfg.pubAt sJ))
    (nBS cfg sJ) k.1 fr sc tM hcap d hd r hr
  rw [hrec'] at hpf
  obtain ⟨it1, h1, h2⟩ := RungHdJ.runHd_head (fun _ => false) Ks (some (cfg.pubAt sJ).blockKey) hkO W _ _ rest
    (RungFitJ.parent_fits (fun _ => false) Lq RungFitJ.rmPins_false hL256 (some (cfg.pubAt sJ).blockKey) _)
  have ha : a = it1 := by
    obtain ⟨u, hu⟩ := hpf
    rw [← hu, List.cons_append, List.cons_append, List.getElem?_cons_zero] at h1
    exact Option.some.inj h1
  subst ha
  -- the run chain
  set ops := opsK ++ (jStageOps k.1 ((cfg.pubAt (Pr.run H).1).blockDigest k.1)
    ++ jcPreOps (jpS cfg sJ) (fun _ => 23) k.1 fr) with hops
  set tw := jTowerOps fr.1.aRoot fr.1.hRoot sc.2.1 sc.2.2 ((termPS Lq cfg sJ k.1 fr sc tM).run H).1 with htw
  have hsnap : ((vOCSE2 cfg Lq sJ decOut d0 o0 nE kT nT dT dA dP (Pr.run H)).run H).1.2.1.getD k.1 [] = ops ++ tw := by
    rw [q2, hops]
    simp only [List.append_assoc]
  rw [hsnap] at hg4 hg5
  rw [q1] at hg1
  rw [hkey] at hg5 q4
  obtain ⟨c1, c2, c3, c4⟩ := RungGJ.runChain_of_fa (hinj := hinj) (hst := hst) H cR cfg.domain kR hkR hL hcR ops tw
    hg5 tM _ q4
  have hT := RungLogJ.sub_trans H hB q5
  have hTC := RungLogJ.sub_trans H hC q5
  have hlg : ∀ {β : Type} (X : OC (QB Lq) Dig β), Sub H X (vOCS Lq cfg sJ decOut d0 o0 (Pr.run H)) →
      ∀ y ∈ (X.runLog H).2.map Prod.fst,
        y ∈ (OC.runLog H (runP Pr (vOCSE2 cfg Lq sJ decOut d0 o0 nE kT nT dT dA dP))).2.map Prod.fst := by
    intro β X hX y hy
    refine logS_liftT Lq cfg sJ decOut d0 o0 nE kT nT dT dA dP Pr H y ?_
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hy
    exact List.mem_map_of_mem (hX q hq)
  have htwE : tw = (bindOps fr.1.aRoot fr.1.hRoot sc.2.1 sc.2.2 ++ List.replicate (sc.2.1.length + sc.2.2.length)
      Op.squeeze) ++ [.absorb (ascii "b6b-checked-tower-terminal")
        ((termPS Lq cfg sJ k.1 fr sc tM).run H).1.state.toList,
      .absorb (ascii "b6b-checked-tower-draws") (le64 ((termPS Lq cfg sJ k.1 fr sc tM).run H).1.counter)] := by
    rw [htw]
    exact BatMsP.jTow_split _ _ _ _ _
  refine ⟨_, _, r, tM, kR, fr.1.aRoot, fr.1.hRoot, sc.2.1, sc.2.2, _,
    liftF (fun _ => false) Ks Lq (some kR) hkR (opItems 0 (ops ++ tw)), ops.length,
    RungHdJ.flatMap_items_head S _ pre', h2, hr, c1, c2, ?_,
    fun y hy => logS_liftT Lq cfg sJ decOut d0 o0 nE kT nT dT dA dP Pr H y (c4 y hy), hlg _ hT, hlg _ hTC,
    RungFitJ.ctx_fits (fun _ => false) Lq RungFitJ.rmPins_false hL256 (some (cfg.pubAt sJ).blockKey) laterV2 r.2.1,
    RungFitJ.anchor_fits (fun _ => false) Lq RungFitJ.rmPins_false hL256 (some (cfg.pubAt sJ).blockKey) kR r.1, ?_,
    ?_⟩
  · refine List.IsPrefix.trans ?_ c3
    rw [htwE]
    exact RungGJ.opItems_map_pfx _ _ _ _
  · rw [hops]
    simp only [List.length_append, RunFaJ.jStageOps_length] at hg1 ⊢
    omega
  · have hl := jTowerOps_length fr.1.aRoot fr.1.hRoot sc.2.1 sc.2.2 ((termPS Lq cfg sJ k.1 fr sc tM).run H).1
    rw [← htw] at hl
    simp only [List.length_append] at hg4
    beta_reduce
    omega

end AtS

/-! ## Non-vacuity -/

/-- `BatMsP`'s (module header). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := BatMsP.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := BatMsP.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.BatTmS
