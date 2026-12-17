/-
D108, the S bundle's window system (the J7 instance lane), `FstBatS`'s `hTow` at S, part 6: **header identification,
first part**: the facts of `BatTwW.towHd_termSW`'s run header that follow from the recording pass on every trace.

* **`hlen_S`**: block `k`'s `JOut` in S's recording pass has S's header length `hdrLenS k` on every trace
  (`SBGateS.passRep_lo_eqG` at `BatGtS.passRep_S`, `SBHBr.rtSJ_hdrLen`);
* **`sum156_S`**: at any decomposition of block `k`'s `JOut` and per-block operations of the form `BatPbS.rec0_S`
  returns, the source values number `|va| + |vh| = 156` (`BatOp.vOCS_ops` at `hlen_S`, the two decompositions agree);
* **`hcap_S`**: `towHd_termSW`'s `hcap` (`156 ≤ nBS k = 1551`);
* **`htM_S`**: `towHd_termSW`'s `htM`: the terminal part's transcript `tM` of `rec0` is the fresh replay of `vSJ`'s
  operations at the block's `JOut` (`rec0`'s `Fa`, `BatOp.vSJ_recS`).

Premises: the trace, `hhf`, `hL20`, `hL64`, `hd0` (the recording pass's default source has `111` and `45` values,
as in `RDRc.runC_S`), `h0 : o0.1.1 = []`; the decomposition equations are `rec0`'s conclusions, given as inputs to be
instantiated by them. None carries a conclusion. No probability bound; the constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the tower's operations at `156` values number `162`, and at `157` values
they do not (`fx_len`, `fx_len_bad`), so the count `156` is load-bearing.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatGtS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatOp
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBHs2
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.BatHdI

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.ProtocolClassify
open ZK60.J ZK60.J.Blk ZK60.J.Run
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.InstalledReceiptLaw (JFrames)
open ZK60.B6b.TowerExec (BlockSrc)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBInst (jpS fOutT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBPar
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinASJ (sES sRS sIS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (viDS pDS icsDS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BlkRep (jcPreOps)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFaJ (Fa frOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Replay (jcNewOC_run)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBGateS (passRep_lo_eqG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHBr (rtSJ rtSJ_hdrLen vOCS nBS hdrLenS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHs2 (nBS_c)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatGtS (TrGS passRep_S rec0_SE2T)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatPbS (termPS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWPassE (vOCSE_run)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RDSe2 (vOCSE2 vOCSE2_run)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatOp (vOCS_ops vSJ_recS)

section AtS

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) {R0 : ClassifyRunPublicP shieldS0}
  (cfg : JDeployedConfigS Hdr PB Θ R0)
  (hhf : ∀ s : ClsStmt Hdr, 64 + ((cfg.hw s.hdr).shape.length + (cfg.hw s.hdr).params.length
    + (cfg.hw s.hdr).chunk.length + 84) ≤ Lq)
  (sJ : ClsStmt Hdr)
  (decOut : ClsStmt Hdr → List UInt8 → Dig → Dig →
    OC (QB Lq) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
  (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut)

include hhf in
/-- **Block `k`'s `JOut` has S's header length on every trace** (module header). -/
theorem hlen_S (G : QB Lq → Dig) (P : OC (QB Lq) Dig (ClsStmt Hdr × JFrames)) (T : TrGS Lq hL20 cfg sJ P G) (k : ℕ)
    (hk : k < blocks) :
    (fOutT o0 k ((vOCS Lq cfg sJ decOut d0 o0 (P.run G)).run G)).1.1.length = hdrLenS cfg sJ k :=
  (passRep_lo_eqG (E := sES (Vi := viDS cfg) (prt := pDS cfg) cfg (P.run G).1)
    (R := sRS cfg (icsDS hL20 cfg) (P.run G).1) (I := sIS (Vi := viDS cfg) (prt := pDS cfg) cfg (P.run G).1)
    (rtSJ Lq hL20 cfg hhf (P.run G).1) (fun _ => 23) jCntA jCntH (jpS_hdefA cfg sJ) (jpS_hdefH cfg sJ)
    (fun G' k raw b p fr fin h => sRS_hdecS cfg (icsDS hL20 cfg) sJ (P.run G).1 G' k raw b p fr fin h) T o0
    ((vOCS Lq cfg sJ decOut d0 o0 (P.run G)).run G) k hk
    (passRep_S Lq hL20 cfg hhf sJ decOut d0 o0 G P T k hk)).trans
    (rtSJ_hdrLen Lq hL20 cfg hhf sJ (P.run G).1 k)

include hhf in
/-- **The source values number `156`** at `rec0`'s decomposition (module header). -/
theorem sum156_S (hd0 : d0.2.1.length = 111 ∧ d0.2.2.length = 45) (h0 : o0.1.1 = []) (G : QB Lq → Dig)
    (P : OC (QB Lq) Dig (ClsStmt Hdr × JFrames)) (T : TrGS Lq hL20 cfg sJ P G) (k : ℕ) (hk : k < blocks)
    (fr : Core × Option (List UInt8)) (sc : BlockSrc × List Fp2 × List Fp2) (tw : Tr) (opsK : List Op)
    (e1 : ((vOCS Lq cfg sJ decOut d0 o0 (P.run G)).run G).1.1.1.getD k o0
      = ((opsK ++ jStageOps k ((cfg.pubAt (P.run G).1).blockDigest k), fr.2), fr.1))
    (e2 : ((vOCS Lq cfg sJ decOut d0 o0 (P.run G)).run G).1.2.1.getD k []
      = opsK ++ (jStageOps k ((cfg.pubAt (P.run G).1).blockDigest k) ++ (jcPreOps (jpS cfg sJ) (fun _ => 23) k fr
          ++ jTowerOps fr.1.aRoot fr.1.hRoot sc.2.1 sc.2.2 tw))) :
    sc.2.1.length + sc.2.2.length = 156 := by
  obtain ⟨opsK', fr', va, vh, term, h156, e1', e2'⟩ := vOCS_ops Lq cfg sJ decOut d0 o0 hd0 h0 k (P.run G) G
    (hlen_S Lq hL20 cfg hhf sJ decOut d0 o0 G P T k hk)
  have ej : ((opsK ++ jStageOps k ((cfg.pubAt (P.run G).1).blockDigest k), fr.2), fr.1)
      = ((opsK' ++ jStageOps k ((cfg.pubAt (P.run G).1).blockDigest k), fr'.2), fr'.1) := e1.symm.trans e1'
  have hl : opsK.length = opsK'.length := by
    have h := congrArg (fun x : JOut => x.1.1.length) ej
    simp only [List.length_append] at h
    omega
  have hfr : fr = fr' := by
    have h1 := congrArg (fun x : JOut => x.2) ej
    have h2 := congrArg (fun x : JOut => x.1.2) ej
    exact Prod.ext h1 h2
  subst hfr
  have h := congrArg List.length (e2.symm.trans e2')
  simp only [List.length_append, jTowerOps_length] at h
  omega

include hhf in
/-- **`towHd_termSW`'s `hcap` at S** (module header). -/
theorem hcap_S (hd0 : d0.2.1.length = 111 ∧ d0.2.2.length = 45) (h0 : o0.1.1 = []) (G : QB Lq → Dig)
    (P : OC (QB Lq) Dig (ClsStmt Hdr × JFrames)) (T : TrGS Lq hL20 cfg sJ P G) (k : ℕ) (hk : k < blocks)
    (fr : Core × Option (List UInt8)) (sc : BlockSrc × List Fp2 × List Fp2) (tw : Tr) (opsK : List Op)
    (e1 : ((vOCS Lq cfg sJ decOut d0 o0 (P.run G)).run G).1.1.1.getD k o0
      = ((opsK ++ jStageOps k ((cfg.pubAt (P.run G).1).blockDigest k), fr.2), fr.1))
    (e2 : ((vOCS Lq cfg sJ decOut d0 o0 (P.run G)).run G).1.2.1.getD k []
      = opsK ++ (jStageOps k ((cfg.pubAt (P.run G).1).blockDigest k) ++ (jcPreOps (jpS cfg sJ) (fun _ => 23) k fr
          ++ jTowerOps fr.1.aRoot fr.1.hRoot sc.2.1 sc.2.2 tw))) :
    sc.2.1.length + sc.2.2.length ≤ nBS cfg sJ k := by
  rw [sum156_S Lq hL20 cfg hhf sJ decOut d0 o0 hd0 h0 G P T k hk fr sc tw opsK e1 e2, nBS_c]
  norm_num

/-- **`towHd_termSW`'s `htM` at S** (module header): `rec0`'s faithful terminal transcript is the fresh replay of
`vSJ`'s operations at any header whose `JOut` is the recorded one. -/
theorem htM_S {β : Type} (G : QB Lq → Dig) (B : OC (QB Lq) Dig β) (k : ℕ) (dg : Dig)
    (fr : Core × Option (List UInt8)) (tM : Tr) (opsK : List Op)
    (hFa : Fa G cfg.domain cfg.key B (tM, opsK ++ (jStageOps k dg ++ jcPreOps (jpS cfg sJ) (fun _ => 23) k fr)))
    {SrcC FP : Type} {J' : JParams SrcC FP} (pr : JMProf J') (hS : pr.S = 23) (hP : J'.P = (jpS cfg sJ k).P)
    (hA : J'.srcA = (jpS cfg sJ k).srcA) (hH : J'.srcH = (jpS cfg sJ k).srcH) (jo : JOut)
    (hjo : jo = ((opsK ++ jStageOps k dg, fr.2), fr.1)) :
    tM = runOps (liftH G) (Tr.newKeyed (liftH G) cfg.domain cfg.key) (Link.stpsOps (vSJ pr jo)) := by
  rw [hjo, vSJ_recS cfg sJ pr k hS hP hA hH opsK dg fr]
  refine (hFa.1 : tM = _).trans ?_
  show (frOC cfg.domain cfg.key (opsK ++ (jStageOps k dg ++ jcPreOps (jpS cfg sJ) (fun _ => 23) k fr))).run G = _
  unfold frOC
  rw [OC.run_bind, jcNewOC_run, jOpsOC_run]

include hhf in
/-- **`hrec0`, `hcap` AND `htM` AT THE FINAL PASS ON EVERY TRACE** (module header): `BatGtS.rec0_SE2T` with
`hcap_S` and `htM_S` at its decomposition. -/
theorem rec0Hdr_SE2 (hL64 : Lq < 2 ^ 64) (hd0 : d0.2.1.length = 111 ∧ d0.2.2.length = 45) (h0 : o0.1.1 = [])
    (nE : ℕ) (kO : Dig) (nT : ℕ) (dT dA dP : List UInt8) (G : QB Lq → Dig) (P : OC (QB Lq) Dig (ClsStmt Hdr × JFrames))
    (T : TrGS Lq hL20 cfg sJ P G) (k : ℕ) (hk : k < blocks) :
    ∃ (fr : Core × Option (List UInt8)) (sc : BlockSrc × List Fp2 × List Fp2) (tM : Tr) (opsK : List Op),
      ((vOCSE2 cfg Lq sJ decOut d0 o0 nE kO nT dT dA dP (P.run G)).run G).1.1.1.getD k o0
        = ((opsK ++ jStageOps k ((cfg.pubAt (P.run G).1).blockDigest k), fr.2), fr.1)
      ∧ ((vOCSE2 cfg Lq sJ decOut d0 o0 nE kO nT dT dA dP (P.run G)).run G).1.2.1.getD k []
        = opsK ++ (jStageOps k ((cfg.pubAt (P.run G).1).blockDigest k) ++ (jcPreOps (jpS cfg sJ) (fun _ => 23) k fr
            ++ jTowerOps fr.1.aRoot fr.1.hRoot sc.2.1 sc.2.2 ((termPS Lq cfg sJ k fr sc tM).run G).1))
      ∧ ((vOCSE2 cfg Lq sJ decOut d0 o0 nE kO nT dT dA dP (P.run G)).run G).2.getD k []
        = ((termPS Lq cfg sJ k fr sc tM).run G).2
      ∧ sc.2.1.length + sc.2.2.length ≤ nBS cfg sJ k
      ∧ ∀ {SrcC FP : Type} {J' : JParams SrcC FP} (pr : JMProf J'), pr.S = 23 → J'.P = (jpS cfg sJ k).P →
        J'.srcA = (jpS cfg sJ k).srcA → J'.srcH = (jpS cfg sJ k).srcH → ∀ jo : JOut,
        jo = ((opsK ++ jStageOps k ((cfg.pubAt (P.run G).1).blockDigest k), fr.2), fr.1) →
        tM = runOps (liftH G) (Tr.newKeyed (liftH G) cfg.domain cfg.key) (Link.stpsOps (vSJ pr jo)) := by
  obtain ⟨fr, sc, tM, opsK, e1, e2, e3, hFa⟩ :=
    rec0_SE2T Lq hL20 cfg hhf sJ decOut d0 o0 hL64 h0 nE kO nT dT dA dP G P T k hk
  have e1' : ((vOCS Lq cfg sJ decOut d0 o0 (P.run G)).run G).1.1.1.getD k o0
      = ((opsK ++ jStageOps k ((cfg.pubAt (P.run G).1).blockDigest k), fr.2), fr.1) := by
    rw [vOCSE2_run, vOCSE_run] at e1
    exact e1
  have e2' : ((vOCS Lq cfg sJ decOut d0 o0 (P.run G)).run G).1.2.1.getD k []
      = opsK ++ (jStageOps k ((cfg.pubAt (P.run G).1).blockDigest k) ++ (jcPreOps (jpS cfg sJ) (fun _ => 23) k fr
          ++ jTowerOps fr.1.aRoot fr.1.hRoot sc.2.1 sc.2.2 ((termPS Lq cfg sJ k fr sc tM).run G).1)) := by
    rw [vOCSE2_run, vOCSE_run] at e2
    exact e2
  exact ⟨fr, sc, tM, opsK, e1, e2, e3, hcap_S Lq hL20 cfg hhf sJ decOut d0 o0 hd0 h0 G P T k hk fr sc _ opsK e1' e2',
    fun pr hS hP hA hH jo hjo => htM_S Lq cfg sJ G _ k _ fr tM opsK hFa pr hS hP hA hH jo hjo⟩

end AtS

/-! ## Non-vacuity -/

section NonVac

/-- **Witness**: at `111` and `45` values the tower's operations number `162`. -/
theorem fx_len : (jTowerOps zeroDig zeroDig (List.replicate 111 Fp2.zero) (List.replicate 45 Fp2.zero)
    (⟨zeroDig, 0, none⟩ : Tr)).length = 162 := by
  rw [jTowerOps_length, List.length_replicate, List.length_replicate]

/-- **Failure control**: at `112` and `45` values they do not. -/
theorem fx_len_bad : (jTowerOps zeroDig zeroDig (List.replicate 112 Fp2.zero) (List.replicate 45 Fp2.zero)
    (⟨zeroDig, 0, none⟩ : Tr)).length ≠ 162 := by
  rw [jTowerOps_length, List.length_replicate, List.length_replicate]
  norm_num

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises n := n = 111
  honestAccepts n := (jTowerOps zeroDig zeroDig (List.replicate n Fp2.zero) (List.replicate 45 Fp2.zero)
      (⟨zeroDig, 0, none⟩ : Tr)).length = 162
    ∧ (jTowerOps zeroDig zeroDig (List.replicate (n + 1) Fp2.zero) (List.replicate 45 Fp2.zero)
      (⟨zeroDig, 0, none⟩ : Tr)).length ≠ 162

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(111 : ℕ), rfl, fx_len, fx_len_bad⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.BatHdI
