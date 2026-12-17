/-
Profile J v2 (D109), lane J7b, the block facts provider (`SBKlP.BlkFactsSG`), the reader fact at the block, part 3
(at S): **the plan, anchor and run chains of block `k` at S's final pass on every trace**, with their queries in the
block prover's pass `Pr.bind (vOCS ..)` (the log `SBLs.b4SSw_log` names), in the form `SBPrB.tsRead_chains` reads.

The twin of `BatTmS.termW_S`'s body with NO window heads: the rung gate comes from the trace (`BatGtS.gate_SE2`, at
the run key `cfg.key`), the record from `BatMsP.rec0_SubT`, the bind and the record's head from
`TwHead.jcTermOCHT_hd` (its nil case is excluded by a nonempty record, `hne`), the bind's and the context's logs from
`RungLogJ.jcTermOCHT_sub`, the run chain before the bind from `RungGJ.runChain_of_fa`, and the three chains from
`SBChB.chains_of_bind`.

* **`logS_bind`**: a query of S's recording pass is one of `Pr.bind (vOCS ..)`'s (`OC.runLog_bind`);
* **`chainsS`**: on every trace `T` and every block `k` whose record at the final pass is nonempty: the pass state
  and snapshot (`ops ++ tw`, the trace's operations then the tower's), the record's head (the plan digest's absorb
  under `b6b-native-rung-parent`), the accepted bind `r` on the outer transcript `tM` (key `some kR`), the plan,
  anchor and run chains with their queries in the block prover's pass, the plan's position `0` the anchor's last
  digest, the anchor's labelled position `1` the run chain's last digest (= `r.1.state`), and the fuel
  `τr.length + 1 ≤ 40989` (the gate's span and `BatCvF.hiGS3_le`).

Named premises: the public pins (`hL20`, `hhf`, `hL64`, `h0`), the run key pin `hkey`, the forest roots (`hcR`, `hcP`,
`hcA`: `ForestJT.stT_*` at the pinned family) and `hne`, the record's nonemptiness at the final pass (at the final
instance it is `SBPnB.pinB_rec`'s record `stpsOps (towStps ..) ++ ..`). None carries a conclusion. No probability
bound; the constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `SBChB`'s.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBChB
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatCvF
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SBTrB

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
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ
open ZK60.Lib.SegmentRun.JTowerSound.LaterKWin (toTFK)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermPos (ctxOps anchorOps)
open ZK60.Lib.SegmentRun.JTowerSound.FirstCtRd (absAtR)

section AtS

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) {R : ClassifyRunPublicP shieldS0}
  (cfg : JDeployedConfigS Hdr PB Θ R)
  (hhf : ∀ s : ClsStmt Hdr, 64 + ((cfg.hw s.hdr).shape.length + (cfg.hw s.hdr).params.length
    + (cfg.hw s.hdr).chunk.length + 84) ≤ Lq)
  (sJ : ClsStmt Hdr)
  (decOut : ClsStmt Hdr → List UInt8 → Dig → Dig → OC (QB Lq) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
  (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut)
  {ι : Type} (Ks : Option Dig → Prop) [DecidablePred Ks] (off : Option Dig → UInt64) (st : ι → QB Lq)
  (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none)

/-- A query of S's recording pass is one of the block prover's pass `Pr.bind (vOCS ..)`. -/
theorem logS_bind (Pr : OC (QB Lq) Dig (ClsStmt Hdr × JFrames)) (H : QB Lq → Dig) (y : QB Lq)
    (hy : y ∈ ((vOCS Lq cfg sJ decOut d0 o0 (Pr.run H)).runLog H).2.map Prod.fst) :
    y ∈ ((Pr.bind (vOCS Lq cfg sJ decOut d0 o0)).runLog H).2.map Prod.fst := by
  rw [OC.runLog_bind, List.map_append]
  exact List.mem_append_right _ hy

include hL20 hhf in
/-- **THE PLAN, ANCHOR AND RUN CHAINS OF BLOCK `k` AT S ON EVERY TRACE** (module header). -/
theorem chainsS (hL64 : Lq < 2 ^ 64) (h0 : o0.1.1 = []) (nE : ℕ) (kT : Dig) (nT : ℕ) (dT dA dP : List UInt8)
    (Pr : OC (QB Lq) Dig (ClsStmt Hdr × JFrames)) (H : QB Lq → Dig) (T : TrGS Lq hL20 cfg sJ Pr H) (k : Fin blocks)
    (hkO : Ks (some (cfg.pubAt sJ).blockKey)) (kR : Dig) (hkey : cfg.key = some kR) (hkR : Ks (some kR))
    (hL : (startMsg cfg.domain).length ≤ Lq) (cR cA cP : ι)
    (hcR : st cR = (some kR, ⟨startMsg cfg.domain, hL⟩))
    (hLP : (startMsg (ascii "b6b-native-tower-plan")).length ≤ Lq)
    (hcP : st cP = (some (cfg.pubAt sJ).blockKey, ⟨startMsg (ascii "b6b-native-tower-plan"), hLP⟩))
    (hLA : (startMsg (ascii "b6b-source-bat-outer-anchor")).length ≤ Lq)
    (hcA : st cA = (some (cfg.pubAt sJ).blockKey, ⟨startMsg (ascii "b6b-source-bat-outer-anchor"), hLA⟩))
    (hne : ((vOCSE2 cfg Lq sJ decOut d0 o0 nE kT nT dT dA dP (Pr.run H)).run H).2.getD k.1 [] ≠ []) :
    ∃ (fr : Core × Option (List UInt8)) (sc : BlockSrc × List Fp2 × List Fp2) (tM : Tr) (opsK ops tw : List Op)
      (r : Tr × Dig × List Fp2) (rest : List Op) (τp τa : List (ItF (fun _ => false) Ks Lq × Dig))
      (qsp qsa qsr : List (QB Lq)),
      ((vOCSE2 cfg Lq sJ decOut d0 o0 nE kT nT dT dA dP (Pr.run H)).run H).1.1.1.getD k.1 o0
        = ((opsK ++ jStageOps k.1 ((cfg.pubAt (Pr.run H).1).blockDigest k.1), fr.2), fr.1)
      ∧ ops = opsK ++ (jStageOps k.1 ((cfg.pubAt (Pr.run H).1).blockDigest k.1)
          ++ jcPreOps (jpS cfg sJ) (fun _ => 23) k.1 fr)
      ∧ tw = jTowerOps fr.1.aRoot fr.1.hRoot sc.2.1 sc.2.2 ((termPS Lq cfg sJ k.1 fr sc tM).run H).1
      ∧ ((vOCSE2 cfg Lq sJ decOut d0 o0 nE kT nT dT dA dP (Pr.run H)).run H).1.2.1.getD k.1 [] = ops ++ tw
      ∧ ((vOCSE2 cfg Lq sJ decOut d0 o0 nE kT nT dT dA dP (Pr.run H)).run H).2.getD k.1 []
        = .absorb (ascii "b6b-native-rung-parent")
          ((jcContextOC (L := Lq) (cfg.pubAt sJ).blockKey laterV2 r.2.1).run H).toList :: rest
      ∧ (jcBindBlockOC (L := Lq) (cfg.pubAt sJ).blockKey tM fr.1.aRoot fr.1.hRoot sc.2.1 sc.2.2 true).run H = some r
      ∧ tM.key = some kR
      ∧ ((forestJ (fun _ => false) Ks Lq st hinj hst).toEnc cP).Chain H τp qsp
      ∧ ((forestJ (fun _ => false) Ks Lq st hinj hst).toEnc cA).Chain H τa qsa
      ∧ ((forestJ (fun _ => false) Ks Lq st hinj hst).toEnc cR).Chain H
          (((forestJ (fun _ => false) Ks Lq st hinj hst).toEnc cR).chainFrom H []
            ((liftF (fun _ => false) Ks Lq (some kR) hkR (opItems 0 (ops ++ tw))).take
              (ops.length + (4 + (sc.2.1.length + sc.2.2.length))))) qsr
      ∧ (∀ y ∈ qsp, y ∈ ((Pr.bind (vOCS Lq cfg sJ decOut d0 o0)).runLog H).2.map Prod.fst)
      ∧ (∀ y ∈ qsa, y ∈ ((Pr.bind (vOCS Lq cfg sJ decOut d0 o0)).runLog H).2.map Prod.fst)
      ∧ (∀ y ∈ qsr, y ∈ ((Pr.bind (vOCS Lq cfg sJ decOut d0 o0)).runLog H).2.map Prod.fst)
      ∧ absAtR (τp.map (toTE (toTFK (fun _ => false) Ks Lq off))) 0
        = some (((forestJ (fun _ => false) Ks Lq st hinj hst).toEnc cA).lastD H τa)
      ∧ SBRdB.anchorAt (cfg.pubAt sJ).blockKey (τa.map (toTE (toTFK (fun _ => false) Ks Lq off)))
        = some (((forestJ (fun _ => false) Ks Lq st hinj hst).toEnc cR).lastD H
          (((forestJ (fun _ => false) Ks Lq st hinj hst).toEnc cR).chainFrom H []
            ((liftF (fun _ => false) Ks Lq (some kR) hkR (opItems 0 (ops ++ tw))).take
              (ops.length + (4 + (sc.2.1.length + sc.2.2.length))))))
      ∧ ((forestJ (fun _ => false) Ks Lq st hinj hst).toEnc cP).lastD H τp
        = (jcContextOC (L := Lq) (cfg.pubAt sJ).blockKey laterV2 r.2.1).run H
      ∧ τp.length = 3 ∧ τa.length = 3
      ∧ r.1.state = ((forestJ (fun _ => false) Ks Lq st hinj hst).toEnc cR).lastD H
          (((forestJ (fun _ => false) Ks Lq st hinj hst).toEnc cR).chainFrom H []
            ((liftF (fun _ => false) Ks Lq (some kR) hkR (opItems 0 (ops ++ tw))).take
              (ops.length + (4 + (sc.2.1.length + sc.2.2.length)))))
      ∧ (((forestJ (fun _ => false) Ks Lq st hinj hst).toEnc cR).chainFrom H []
            ((liftF (fun _ => false) Ks Lq (some kR) hkR (opItems 0 (ops ++ tw))).take
              (ops.length + (4 + (sc.2.1.length + sc.2.2.length))))).length + 1 ≤ 40989 := by
  have hL256 : 256 ≤ Lq := le_trans (by norm_num) hL20
  obtain ⟨fr, sc, tM, opsK, q1, q2, q3, q4, q5⟩ := BatMsP.rec0_SubT Lq hL20 cfg hhf sJ decOut d0 o0 hL64 h0 nE kT
    nT dT dA dP H Pr T k.1 k.2
  obtain ⟨hg1, -, -, hg4, hg5⟩ := BatGtS.gate_SE2 Lq hL20 cfg hhf sJ decOut d0 o0 hL64 nE kT nT dT dA dP H Pr T k.1
    k.2 (fun _ => false) (fun _ => rfl) cfg.key
  rcases TwHead.jcTermOCHT_hd H (auLeaf (lrV2OC (L := Lq)).oc) (cfg.pubAt sJ).tags
      (jCfgV2 (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog) (firstOCTHS (cfg.pubAt sJ)) (nBS cfg sJ) k.1 fr sc tM
    with hnil | ⟨d, r, rest, hd, hr, hrec⟩
  · exfalso
    rw [firstOCTHS_to] at hnil
    have hnil' : ((termPS Lq cfg sJ k.1 fr sc tM).run H).2 = [] := hnil
    exact hne (by rw [q3, hnil'])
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
  have hr' : (jcBindBlockOC (L := Lq) (cfg.pubAt sJ).blockKey tM fr.1.aRoot fr.1.hRoot sc.2.1 sc.2.2 true).run H
      = some r := hr
  set ops := opsK ++ (jStageOps k.1 ((cfg.pubAt (Pr.run H).1).blockDigest k.1)
    ++ jcPreOps (jpS cfg sJ) (fun _ => 23) k.1 fr) with hops
  set tw := jTowerOps fr.1.aRoot fr.1.hRoot sc.2.1 sc.2.2 ((termPS Lq cfg sJ k.1 fr sc tM).run H).1 with htw
  have hsnap : ((vOCSE2 cfg Lq sJ decOut d0 o0 nE kT nT dT dA dP (Pr.run H)).run H).1.2.1.getD k.1 [] = ops ++ tw := by
    rw [q2, hops]
    simp only [List.append_assoc]
  rw [hsnap] at hg4 hg5
  rw [hkey] at hg5 q4
  obtain ⟨c1, c2, c3, c4⟩ := RungGJ.runChain_of_fa (hinj := hinj) (hst := hst) H cR cfg.domain kR hkR hL hcR ops tw
    hg5 tM _ q4
  have hT := RungLogJ.sub_trans H hB q5
  have hTC := RungLogJ.sub_trans H hC q5
  have hlg : ∀ {β : Type} (X : OC (QB Lq) Dig β), Sub H X (vOCS Lq cfg sJ decOut d0 o0 (Pr.run H)) →
      ∀ y ∈ (X.runLog H).2.map Prod.fst,
        y ∈ ((Pr.bind (vOCS Lq cfg sJ decOut d0 o0)).runLog H).2.map Prod.fst := by
    intro β X hX y hy
    refine logS_bind Lq cfg sJ decOut d0 o0 Pr H y ?_
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hy
    exact List.mem_map_of_mem (hX q hq)
  have htwE : tw = (bindOps fr.1.aRoot fr.1.hRoot sc.2.1 sc.2.2 ++ List.replicate (sc.2.1.length + sc.2.2.length)
      Op.squeeze) ++ [.absorb (ascii "b6b-checked-tower-terminal")
        ((termPS Lq cfg sJ k.1 fr sc tM).run H).1.state.toList,
      .absorb (ascii "b6b-checked-tower-draws") (le64 ((termPS Lq cfg sJ k.1 fr sc tM).run H).1.counter)] := by
    rw [htw]
    exact BatMsP.jTow_split _ _ _ _ _
  have hpfx : (opItems tM.counter (bindOps fr.1.aRoot fr.1.hRoot sc.2.1 sc.2.2
      ++ List.replicate (sc.2.1.length + sc.2.2.length) Op.squeeze)).map (NIt.std (some kR))
      <+: ((liftF (fun _ => false) Ks Lq (some kR) hkR (opItems 0 (ops ++ tw))).drop ops.length).map
        (fun x => x.1.1) := by
    refine List.IsPrefix.trans ?_ c3
    rw [htwE]
    exact RungGJ.opItems_map_pfx _ _ _ _
  obtain ⟨τp, τa, qsp, qsa, qsr, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12⟩ :=
    SBChB.chains_of_bind (fun _ => false) Ks off st hinj hst (cfg.pubAt sJ).blockKey hkO cR cA cP hLP hcP hLA hcA H
      (Pr.bind (vOCS Lq cfg sJ decOut d0 o0)) laterV2 r tM kR fr.1.aRoot fr.1.hRoot sc.2.1 sc.2.2 true
      (liftF (fun _ => false) Ks Lq (some kR) hkR (opItems 0 (ops ++ tw))) ops.length hr' c1 c2 hpfx
      (fun y hy => logS_bind Lq cfg sJ decOut d0 o0 Pr H y (c4 y hy)) (hlg _ hT) (hlg _ hTC)
      (RungFitJ.ctx_fits (fun _ => false) Lq RungFitJ.rmPins_false hL256 (some (cfg.pubAt sJ).blockKey) laterV2 r.2.1)
      (RungFitJ.anchor_fits (fun _ => false) Lq RungFitJ.rmPins_false hL256 (some (cfg.pubAt sJ).blockKey) kR r.1)
  have hfu := BatCvF.hiGS3_le R cfg sJ k
  have hl := jTowerOps_length fr.1.aRoot fr.1.hRoot sc.2.1 sc.2.2 ((termPS Lq cfg sJ k.1 fr sc tM).run H).1
  rw [← htw] at hl
  simp only [List.length_append] at hg4
  have hlen : (((forestJ (fun _ => false) Ks Lq st hinj hst).toEnc cR).chainFrom H []
      ((liftF (fun _ => false) Ks Lq (some kR) hkR (opItems 0 (ops ++ tw))).take
        (ops.length + (4 + (sc.2.1.length + sc.2.2.length))))).length
      ≤ ops.length + (4 + (sc.2.1.length + sc.2.2.length)) := by
    rw [ChainEnc.chainFrom_length, List.length_nil, Nat.zero_add]
    exact List.length_take_le _ _
  exact ⟨fr, sc, tM, opsK, ops, tw, r, rest, τp, τa, qsp, qsa, qsr, q1, rfl, rfl, hsnap, q3.trans hrec', hr', c1,
    e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, by omega⟩

end AtS

/-! ## Non-vacuity -/

/-- `SBChB`'s (module header). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := SBChB.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := SBChB.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.SBTrB
