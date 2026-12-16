/-
D108, the S bundle's window system (the J7 instance lane), ruling on FINDING J7-s53, option (a), part 5: **`FstMsg` AT S
AT THE FINAL PASS** (the S instance of `BatMsg.msgCore`), for every prover `Pr` (so for every adversary `A`, at
`Pr := aProj s0 A`), at the run prover `Ar := runP Pr (vOCSE2 ..)` and the bind window ended at the draws
(`BatTk.hdBFt` at the cap `nBtS`).

* generic: **`liftF_key`** (the lifted items depend on the key only), **`jTow_split`** (`jTowerOps` is the bind's four
  absorbs and draws, then the two closing absorbs), **`cap_of_rec`** (a terminal part that records met its cap);
* **`firstOCTHS`**: S's recording first rung `SBAuS.firstOCTA` with the head form (`TwHead.jcFirstReplayOCT_hd`);
* **`rec0_SubT`**: `BatGtS.rec0_SE2T` keeping `BatPb.pass_blkG`'s last conjunct (the terminal part's queries are in the
  recording pass's log), on every trace;
* **`msgPass_S`**: `BatXOt.FstMsg` at `iP = 0`, `iA = 1`, `aT = 10`, `lbl = keyBytes (some K_open) ++
  "b6b-native-rung-parent"`, at S's objects, on every trace `T`, every accepted block run `hw` and its source `hsc`.
  The `.first` heads are nonempty (`BatHdV.towHd_SXV`, `towHd_ne`), so the terminal part recorded (`jcTermOCHT_hd`'s
  right case): the bind accepted with `r`, and the record, hence the gated heads, start with the plan digest's absorb.
  The bind window's items are the first `|ops| + 4 + 156` lifted items (`BatBIt.bindIt_St`). The logs lift through
  `jcTermOCHT_sub`, the pass and `runP`. The parent message `m0` is the first absorb's payload (the same argument as
  the seal-pos lane's checked helper `parent_exists`, here inline).

Named premises: the run facts (`T`, `hw`, `hsc`), the standing public choices (`h0`, `hs`, `hL`, `hhf`, `hL64`), the
window pins `hhdF`, `hhdB`, `hrtB` and the plan / anchor roots `hcP`, `hcA` (facts of S's window system, `rfl` /
`ForestJT.stT_plan` / `stT_anchor` at the pinned family), and `4 ≤ f` (a public constant). None carries a conclusion.
No probability bound; the constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `jTowerOps` at two values and no draws has six operations (`fxTow_ok`);
failure control: not five (`fxTow_bad`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatHdV
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatBIt
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatXOt
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RungHdJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RungLogJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.TwHead
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option quotPrecheck false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.BatMsP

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

/-! ## 1. Generic -/

section Gen

/-- **The lifted items depend on the key only.** -/
theorem liftF_key {L : ℕ} (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] {k1 k2 : Option Dig}
    (h : k1 = k2) (h1 : Ks k1) (h2 : Ks k2) (ts : List TItem) :
    liftF R Ks L k1 h1 ts = liftF R Ks L k2 h2 ts := by
  subst h
  rfl

/-- **`jTowerOps` is the bind's four absorbs and draws, then the two closing absorbs.** -/
theorem jTow_split (aR hR : Dig) (va vh : List Fp2) (term : Tr) :
    jTowerOps aR hR va vh term = (bindOps aR hR va vh ++ List.replicate (va.length + vh.length) Op.squeeze)
      ++ [.absorb (ascii "b6b-checked-tower-terminal") term.state.toList,
        .absorb (ascii "b6b-checked-tower-draws") (le64 term.counter)] := rfl

/-- **A terminal part that records met its cap.** -/
theorem cap_of_rec {L : ℕ} {SrcC FP : Type} (G : QB L → Dig) (au : AuOC L) (tags : Role → MTag) (cfg : BlockCfg)
    (F : TwTerm.FirstOCT L SrcC FP) (nB : ℕ → ℕ) (j : ℕ) (fr : Core × Option (List UInt8))
    (sc : SrcC × List Fp2 × List Fp2) (tM : Tr) (h : ((jcTermOCHT au tags cfg F nB j fr sc tM).run G).2 ≠ []) :
    sc.2.1.length + sc.2.2.length ≤ nB j := by
  by_contra hc
  apply h
  unfold jcTermOCHT
  rw [if_neg hc]
  rfl

end Gen

/-! ## 2. S's recording first rung with the head form -/

/-- **S's recording first rung with the head form** (`SBAuS.firstOCTA`, whose recording replay is
`jcFirstReplayOCT` at `auLeaf`). -/
noncomputable def firstOCTHS {Lq : ℕ} {PB : Type} (V : PublicInstance PB) : FirstOCTH Lq BlockSrc FirstRungP where
  toFirstOCT := firstOCTA (lrV2OC (L := Lq)) V
  repT_hd Gr src cx ws a h p := TwHead.jcFirstReplayOCT_hd Gr (auLeaf (lrV2OC (L := Lq)).oc) V.tags
    (blockFirstGeometry V.blockKey V.nttLog) V.blockKey V.nttLog true src cx ws a h p

/-- Its recording first rung is `SBAuS.firstOCTA`. -/
theorem firstOCTHS_to {Lq : ℕ} {PB : Type} (V : PublicInstance PB) :
    (firstOCTHS (Lq := Lq) V).toFirstOCT = firstOCTA (lrV2OC (L := Lq)) V := rfl

/-! ## 3. At S -/

section AtS

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) {R : ClassifyRunPublicP shieldS0}
  (cfg : JDeployedConfigS Hdr PB Θ R)
  (hhf : ∀ s : ClsStmt Hdr, 64 + ((cfg.hw s.hdr).shape.length + (cfg.hw s.hdr).params.length
    + (cfg.hw s.hdr).chunk.length + 84) ≤ Lq)
  (sJ : ClsStmt Hdr)
  (decOut : ClsStmt Hdr → List UInt8 → Dig → Dig → OC (QB Lq) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))

include hhf in
/-- **`hrec0` at the final pass on every trace, with the terminal part's queries in the pass's log** (module header). -/
theorem rec0_SubT (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut) (hL64 : Lq < 2 ^ 64) (h0 : o0.1.1 = [])
    (nE : ℕ) (kO : Dig) (nT : ℕ) (dT dA dP : List UInt8)
    (G : QB Lq → Dig) (P : OC (QB Lq) Dig (ClsStmt Hdr × JFrames)) (T : TrGS Lq hL20 cfg sJ P G) (k : ℕ)
    (hk : k < blocks) :
    ∃ (fr : Core × Option (List UInt8)) (sc : BlockSrc × List Fp2 × List Fp2) (tM : Tr) (opsK : List Op),
      ((vOCSE2 cfg Lq sJ decOut d0 o0 nE kO nT dT dA dP (P.run G)).run G).1.1.1.getD k o0
        = ((opsK ++ jStageOps k ((cfg.pubAt (P.run G).1).blockDigest k), fr.2), fr.1)
      ∧ ((vOCSE2 cfg Lq sJ decOut d0 o0 nE kO nT dT dA dP (P.run G)).run G).1.2.1.getD k []
        = opsK ++ (jStageOps k ((cfg.pubAt (P.run G).1).blockDigest k) ++ (jcPreOps (jpS cfg sJ) (fun _ => 23) k fr
            ++ jTowerOps fr.1.aRoot fr.1.hRoot sc.2.1 sc.2.2 ((termPS Lq cfg sJ k fr sc tM).run G).1))
      ∧ ((vOCSE2 cfg Lq sJ decOut d0 o0 nE kO nT dT dA dP (P.run G)).run G).2.getD k []
        = ((termPS Lq cfg sJ k fr sc tM).run G).2
      ∧ Fa G cfg.domain cfg.key (vOCS Lq cfg sJ decOut d0 o0 (P.run G))
          (tM, opsK ++ (jStageOps k ((cfg.pubAt (P.run G).1).blockDigest k) ++ jcPreOps (jpS cfg sJ) (fun _ => 23) k fr))
      ∧ Sub G (termPS Lq cfg sJ k fr sc tM) (vOCS Lq cfg sJ decOut d0 o0 (P.run G)) := by
  have hg := gate_SE2 Lq hL20 cfg hhf sJ decOut d0 o0 hL64 nE kO nT dT dA dP G P T k hk (fun _ => false)
    (fun _ => rfl) none
  rw [vOCSE2_run, vOCSE_run] at hg ⊢
  obtain ⟨fr, sc, tM, opsK, e1, e2, e3, e4, e5⟩ := BatPb.pass_blkG G _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ o0 blocks _ _
    (hIn_S Lq hL20 cfg sJ) k hk (fun _ => false) none (loGS cfg sJ) (hiGS cfg sJ) (loGS_pos cfg sJ k) h0 hg
  exact ⟨fr, sc, tM, opsK, e1, e2, e3, e4, e5⟩

variable (b0 : BlockSrc) (o0 : JOut) (Pr : OC (QB Lq) Dig (ClsStmt Hdr × JFrames))
  {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K) (ev : (ℕ → K) → ℕ → ℕ → List K → K)
  (xJ : List (QB Lq × Dig) → Option (List UInt8) → ℕ → K)
  {kr' : ℕ} {μ ι' : Type} [Fintype μ] [DecidableEq μ] [Fintype ι']
  (hR : ShieldU1Run R) (RD : JcRD Lq kr' μ ι') (rE QE : ℕ → Cm → ℕ)
  (XE4 : (k : ℕ) → List (QB Lq × Dig) → Option (List UInt8) → Cuts3 Lq → RootsO → (cm : Cm) → Fin (rE k cm)
    → Fin (2 ^ rowLog (jpS cfg sJ k).P cm + QE k cm) → K)
  (Rm : ℕ → Cuts3 Lq → RootsO → ℕ → ℕ → K) (ioIn ioOut : ℕ)
  (msX : ℕ → Cuts3 Lq → RootsO → List (ℕ × List Fp2) → K)
  (h64 : 64 ≤ Lq) (hL2 : 32 + 8 * laterV2.w2.lanes ≤ Lq) (e2 : ℕ)

/-- S's block instances with the salted W2 goodness `b4SSw ..`. -/
local notation "BW" => b4SSw Lq cfg sJ decOut (SBHs2.d0F b0) o0 Pr U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2

/-- S's first-rung segment parameters at block `k` at the PIN (`m2 = 69`, `wB = 551`). -/
local notation "PSk" k:max => jSegS cfg.key (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog (cntBS cfg k) 69 551

/-- S's first-rung expansion at the oracle. -/
local notation "exS" G:max => (expS (L := Lq) (cfg.pubAt sJ).tags
  (blockFirstGeometry (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog)).expandH (liftH G)

/-- S's step rule at the PIN. -/
local notation "WS" => WfS (cInS cfg) (gOS cfg) 7 69 551 (rsLat laterV2)

include hhf in
/-- **`FstMsg` AT S AT THE FINAL PASS** (module header). -/
theorem msgPass_S (hL64 : Lq < 2 ^ 64) (h0 : o0.1.1 = [])
    (hs : decodeLink (startMsg cfg.domain) = none) (hL : (startMsg cfg.domain).length ≤ Lq)
    (G : QB Lq → Dig) (T : TrGS Lq hL20 cfg sJ Pr G) (k : Fin blocks)
    (nE : ℕ) (kO : Dig) (nT : ℕ) (dT dA dP : List UInt8)
    (bga : Fp2 × Fp2 × Fp2) (rs : List SlotRec) (acc : Acc)
    (hw : JAccWG (laterChainR lrV2) cfg.key cfg.domain { (BW k.1).jp with first := fHS cfg sJ (liftH G) } k.1
      (hdrLenS cfg sJ k.1) G ((BW k.1).A.run G) bga rs acc)
    (sc : BlockSrc) (hsc : (BW k.1).jp.srcEval acc.claims.a acc.claims.h (BW k.1).jp.P.logupSumClaim = some sc)
    (pv : Dig × Dig × Dig) (dfl : FirstRungP) (key : Option Dig)
    {ι : Type} (st : ι → QB Lq) (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none)
    (Wd : Wins JWin5 ι (ItF (fun _ => false) (KsT cfg.key (cfg.pubAt sJ).blockKey) Lq) (QB Lq) Dig OutS)
    (chs : OutS → List (ι × List (ItF (fun _ => false) (KsT cfg.key (cfg.pubAt sJ).blockKey) Lq)))
    (hhdF : Wd.heads (.inr (k, .first))
      = hdwF (fun _ => false) (KsT cfg.key (cfg.pubAt sJ).blockKey) (offS (PSk k.1).kOpen (cInS cfg) (gOS cfg)) WS
          (SWDry3.hW_S (cInS cfg) (gOS cfg)) (SWDry3.hW64_S (cInS cfg) (gOS cfg)) (PSk k.1).kOpen (Or.inr rfl) key
          (nHS (PSk k.1)) (mHS (PSk k.1)) (jpS cfg sJ) (nBS cfg sJ) (loGS cfg sJ) (hiGS cfg sJ) o0 k)
    (hhdB : Wd.heads (.inr (k, .bind))
      = hdBFt (fun _ => false) (KsT cfg.key (cfg.pubAt sJ).blockKey) (offS (PSk k.1).kOpen (cInS cfg) (gOS cfg)) WS
          (SWDry3.hW_S (cInS cfg) (gOS cfg)) (SWDry3.hW64_S (cInS cfg) (gOS cfg)) cfg.key (Or.inl rfl)
          (fun j => sHdBS cfg sJ j.1) (fun j => eBS cfg sJ j.1) (fun j => nBtS cfg sJ j.1) k)
    (hrtB : st (Wd.root (.inr (k, .bind))) = ((PSk k.1).key, ⟨startMsg cfg.domain, hL⟩))
    (cA cP : ι) (hLP : (startMsg (ascii "b6b-native-tower-plan")).length ≤ Lq)
    (hcP : st cP = (some (PSk k.1).kOpen, ⟨startMsg (ascii "b6b-native-tower-plan"), hLP⟩))
    (hLA : (startMsg (ascii "b6b-source-bat-outer-anchor")).length ≤ Lq)
    (hcA : st cA = (some (PSk k.1).kOpen, ⟨startMsg (ascii "b6b-source-bat-outer-anchor"), hLA⟩))
    (f : ℕ) (hf : 4 ≤ f) :
    FstMsg (KsT cfg.key (cfg.pubAt sJ).blockKey) (offS (PSk k.1).kOpen (cInS cfg) (gOS cfg)) st hinj hst WS
      (SWDry3.hW_S (cInS cfg) (gOS cfg)) (SWDry3.hW64_S (cInS cfg) (gOS cfg)) Wd (.inr (k, .bind)) k
      (runP Pr (vOCSE2 cfg Lq sJ decOut (SBHs2.d0F b0) o0 nE kO nT dT dA dP)) chs 0 1 f 10
      (keyBytes (some (PSk k.1).kOpen) ++ ascii "b6b-native-rung-parent") G := by
  have hL256 : 256 ≤ Lq := le_trans (by norm_num) hL20
  have hAr : (runP Pr (vOCSE2 cfg Lq sJ decOut (SBHs2.d0F b0) o0 nE kO nT dT dA dP)).run G
      = (vOCSE2 cfg Lq sJ decOut (SBHs2.d0F b0) o0 nE kO nT dT dA dP (Pr.run G)).run G :=
    BatXIn.runP_run _ _ _
  -- the record at the final pass, on every trace
  obtain ⟨fr, scR, tM, opsK, q1, q2, q3, q4, q5⟩ := rec0_SubT Lq hL20 cfg hhf sJ decOut (SBHs2.d0F b0) o0 hL64 h0
    nE kO nT dT dA dP G Pr T k.1 k.2
  -- the `.first` heads are nonempty and their key
  obtain ⟨pk, hpk, tgt, pt, gens, hTow⟩ := BatHdV.towHd_SXV Lq hL20 cfg hhf sJ decOut b0 o0 Pr U ev xJ hR RD rE QE
    XE4 Rm ioIn ioOut msX h64 hL2 e2 hL64 h0 hs hL G T k.1 k.2 nE kO nT dT dA dP bga rs acc hw sc hsc pv dfl key
  have hF1 : Wd.heads (.inr (k, .first)) ((runP Pr (vOCSE2 cfg Lq sJ decOut (SBHs2.d0F b0) o0 nE kO nT dT dA dP)).run G)
      = rungHdG (fun _ => false) (KsT cfg.key (cfg.pubAt sJ).blockKey)
          (stepsF (fun _ => false) (KsT cfg.key (cfg.pubAt sJ).blockKey) Lq (offS (PSk k.1).kOpen (cInS cfg) (gOS cfg))
            WS (SWDry3.hW_S (cInS cfg) (gOS cfg)) (SWDry3.hW64_S (cInS cfg) (gOS cfg)))
          (PSk k.1).kOpen (Or.inr rfl)
          (fun c => WS (c + offS (PSk k.1).kOpen (cInS cfg) (gOS cfg) (some (PSk k.1).kOpen))) 1 1 (nHS (PSk k.1))
          (mHS (PSk k.1)) key (jpS cfg sJ) (nBS cfg sJ) (loGS cfg sJ) (hiGS cfg sJ) o0 k.1
          ((vOCSE2 cfg Lq sJ decOut (SBHs2.d0F b0) o0 nE kO nT dT dA dP (Pr.run G)).run G) := by
    rw [hhdF, hAr]
    rfl
  have hne : Wd.heads (.inr (k, .first))
      ((runP Pr (vOCSE2 cfg Lq sJ decOut (SBHs2.d0F b0) o0 nE kO nT dT dA dP)).run G) ≠ [] := by
    rw [hF1]
    exact BatHdV.towHd_ne (h := hTow)
  obtain ⟨a, pre', hap⟩ := List.exists_cons_of_ne_nil hne
  -- the gated heads are a prefix of the record's lifted step heads
  have hgate := gate_SE2 Lq hL20 cfg hhf sJ decOut (SBHs2.d0F b0) o0 hL64 nE kO nT dT dA dP G Pr T k.1 k.2
    (fun _ => false) (fun _ => rfl) key
  have hpf : Wd.heads (.inr (k, .first))
      ((runP Pr (vOCSE2 cfg Lq sJ decOut (SBHs2.d0F b0) o0 nE kO nT dT dA dP)).run G)
      <+: runHd (fun _ => false) (KsT cfg.key (cfg.pubAt sJ).blockKey) Lq (some (PSk k.1).kOpen) (Or.inr rfl)
        (fun c => WS (c + offS (PSk k.1).kOpen (cInS cfg) (gOS cfg) (some (PSk k.1).kOpen)))
        (((vOCSE2 cfg Lq sJ decOut (SBHs2.d0F b0) o0 nE kO nT dT dA dP (Pr.run G)).run G).2.getD k.1 []) := by
    rw [hF1]
    unfold rungHdG
    rw [if_pos hgate]
    exact ChsJ.gHdG_pfx _ _ _ _ _ _
  rw [q3, hap] at hpf
  -- the terminal part recorded: the bind accepted and the record starts with the plan digest's absorb
  rcases TwHead.jcTermOCHT_hd G (auLeaf (lrV2OC (L := Lq)).oc) (cfg.pubAt sJ).tags
      (jCfgV2 (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog) (firstOCTHS (cfg.pubAt sJ)) (nBS cfg sJ) k.1 fr scR tM
    with hnil | ⟨d, r, rest, hd, hr, hrec⟩
  · exfalso
    rw [firstOCTHS_to] at hnil
    have hnil' : ((termPS Lq cfg sJ k.1 fr scR tM).run G).2 = [] := hnil
    rw [hnil', RungHdJ.runHd_nil (fun _ => false) (KsT cfg.key (cfg.pubAt sJ).blockKey) (L := Lq)
      (some (PSk k.1).kOpen) (Or.inr rfl)
      (fun c => WS (c + offS (PSk k.1).kOpen (cInS cfg) (gOS cfg) (some (PSk k.1).kOpen)))] at hpf
    exact List.cons_ne_nil _ _ (List.prefix_nil.mp hpf)
  rw [firstOCTHS_to] at hrec hd
  have hrec' : ((termPS Lq cfg sJ k.1 fr scR tM).run G).2
      = .absorb (ascii "b6b-native-rung-parent")
        ((jcContextOC (L := Lq) (PSk k.1).kOpen laterV2 r.2.1).run G).toList :: rest := hrec
  have hcap : scR.2.1.length + scR.2.2.length ≤ nBS cfg sJ k.1 :=
    cap_of_rec G (auLeaf (lrV2OC (L := Lq)).oc) (cfg.pubAt sJ).tags
      (jCfgV2 (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog) (firstOCTA (lrV2OC (L := Lq)) (cfg.pubAt sJ))
      (nBS cfg sJ) k.1 fr scR tM (by
        show ((termPS Lq cfg sJ k.1 fr scR tM).run G).2 ≠ []
        rw [hrec']
        exact List.cons_ne_nil _ _)
  rw [hrec'] at hpf
  obtain ⟨it1, h1, h2⟩ := RungHdJ.runHd_head (fun _ => false) (KsT cfg.key (cfg.pubAt sJ).blockKey)
    (some (PSk k.1).kOpen) (Or.inr rfl)
    (fun c => WS (c + offS (PSk k.1).kOpen (cInS cfg) (gOS cfg) (some (PSk k.1).kOpen))) _ _ rest
    (RungFitJ.parent_fits (fun _ => false) Lq RungFitJ.rmPins_false hL256 (some (PSk k.1).kOpen) _)
  have ha : a = it1 := by
    obtain ⟨u, hu⟩ := hpf
    rw [← hu, List.cons_append, List.getElem?_cons_zero] at h1
    exact Option.some.inj h1
  subst ha
  -- the `.first` window's first item
  have hFi : ∀ it0, ((Wd.heads (.inr (k, .first))
      ((runP Pr (vOCSE2 cfg Lq sJ decOut (SBHs2.d0F b0) o0 nE kO nT dT dA dP)).run G)).flatMap
        (stepsF (fun _ => false) (KsT cfg.key (cfg.pubAt sJ).blockKey) Lq (offS (PSk k.1).kOpen (cInS cfg) (gOS cfg))
          WS (SWDry3.hW_S (cInS cfg) (gOS cfg)) (SWDry3.hW64_S (cInS cfg) (gOS cfg))).items)[0]? = some it0 →
      it0.1.1 = NIt.std (some (PSk k.1).kOpen) (.absorb (ascii "b6b-native-rung-parent")
        ((jcContextOC (L := Lq) (PSk k.1).kOpen laterV2 r.2.1).run G).toList) := by
    intro it0 h0'
    rw [hap, RungHdJ.flatMap_items_head] at h0'
    rw [← Option.some.inj h0']
    exact h2
  -- the parent message exists (the first absorb's payload)
  have hm0 : ∃ m0, ctMsg (keyBytes (some (PSk k.1).kOpen) ++ ascii "b6b-native-rung-parent")
      ((((ChainEncF.toEnc (forestJ (fun _ => false) (KsT cfg.key (cfg.pubAt sJ).blockKey) Lq st hinj hst)
        (Wd.root (.inr (k, .first)))).chainFrom G []
        ((Wd.heads (.inr (k, .first))
          ((runP Pr (vOCSE2 cfg Lq sJ decOut (SBHs2.d0F b0) o0 nE kO nT dT dA dP)).run G)).flatMap
          (stepsF (fun _ => false) (KsT cfg.key (cfg.pubAt sJ).blockKey) Lq (offS (PSk k.1).kOpen (cInS cfg) (gOS cfg))
            WS (SWDry3.hW_S (cInS cfg) (gOS cfg)) (SWDry3.hW64_S (cInS cfg) (gOS cfg))).items)).map
        (toTE (toTFK (fun _ => false) (KsT cfg.key (cfg.pubAt sJ).blockKey) Lq
          (offS (PSk k.1).kOpen (cInS cfg) (gOS cfg))))).take 10) = some m0 := by
    have h0' : ((Wd.heads (.inr (k, .first))
        ((runP Pr (vOCSE2 cfg Lq sJ decOut (SBHs2.d0F b0) o0 nE kO nT dT dA dP)).run G)).flatMap
        (stepsF (fun _ => false) (KsT cfg.key (cfg.pubAt sJ).blockKey) Lq (offS (PSk k.1).kOpen (cInS cfg) (gOS cfg))
          WS (SWDry3.hW_S (cInS cfg) (gOS cfg)) (SWDry3.hW64_S (cInS cfg) (gOS cfg))).items)[0]? = some a := by
      rw [hap, RungHdJ.flatMap_items_head]
    obtain ⟨dg, hdg⟩ := RungChJ.chainFrom_getElem?
      ((forestJ (fun _ => false) (KsT cfg.key (cfg.pubAt sJ).blockKey) Lq st hinj hst).toEnc
        (Wd.root (.inr (k, .first)))) G _ 0 a h0'
    refine ⟨((jcContextOC (L := Lq) (PSk k.1).kOpen laterV2 r.2.1).run G).toList, ?_⟩
    rw [BatMsg.ctMsg_take _ _ 10 (by norm_num)]
    exact RungChJ.ctMsg_std (offS (PSk k.1).kOpen (cInS cfg) (gOS cfg)) _ a dg hdg (some (PSk k.1).kOpen) _ _
      (hFi a h0')
  -- the bind window's items at the cut (`BatBIt.bindIt_St`)
  have hAF : (RDJp.bi4F (BW k.1) (fHS cfg sJ (liftH G))).A.run G
      = fOutT o0 k.1 ((vOCS Lq cfg sJ decOut (SBHs2.d0F b0) o0 (Pr.run G)).run G) := by
    rw [RDJp.bi4F_A]
    exact SBLs.b4SSw_run Lq cfg sJ decOut (SBHs2.d0F b0) o0 Pr U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2
      k.1 G
  have hop : opBk k ((runP Pr (vOCSE2 cfg Lq sJ decOut (SBHs2.d0F b0) o0 nE kO nT dT dA dP)).run G)
      = ((vOCS Lq cfg sJ decOut (SBHs2.d0F b0) o0 (Pr.run G)).run G).1.2.1.getD k.1 [] := by
    rw [hAr]
    exact BatXOt.opBk_vOCSE2 Lq cfg sJ decOut o0 (SBHs2.d0F b0) nE kO nT dT dA dP (Pr.run G) G k
  have hPF := RDJp.hP_SSwF Lq cfg sJ decOut (SBHs2.d0F b0) o0 Pr U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2
    k.1 (fHS cfg sJ (liftH G))
  obtain ⟨hcs1, hcs2, -, -, -⟩ := BatHdS.constsS cfg sJ k.1 k.2 (RDJp.bi4F (BW k.1) (fHS cfg sJ (liftH G))).jp hPF
  have haM := BatHdS.aMS_eq cfg sJ k.1 k.2 (RDJp.bi4F (BW k.1) (fHS cfg sJ (liftH G))).jp hPF
  have hN : nBtS cfg sJ k.1
      = (SBHs2.prMS cfg sJ k.1 k.2 (RDJp.bi4F (BW k.1) (fHS cfg sJ (liftH G))).jp hPF).aM + 2 * 23 + 229 := by
    unfold nBtS
    omega
  obtain ⟨hI, hlen, hfit⟩ := BatBIt.bindIt_St Lq cfg sJ decOut (SBHs2.d0F b0) o0
    (KsT cfg.key (cfg.pubAt sJ).blockKey) (gOS cfg) 7 69 551 (rsLat laterV2) (PSk k.1).kOpen
    (SWDry3.hW_S (cInS cfg) (gOS cfg)) (SWDry3.hW64_S (cInS cfg) (gOS cfg)) cfg.key (Or.inl rfl)
    (BatWX.hkeyS cfg sJ) (opBk k) (nBtS cfg sJ k.1) (sHdBS cfg sJ k.1) (eBS cfg sJ k.1) (nBtS cfg sJ k.1)
    (RDJp.bi4F (BW k.1) (fHS cfg sJ (liftH G))) (runP Pr (vOCSE2 cfg Lq sJ decOut (SBHs2.d0F b0) o0 nE kO nT dT dA dP))
    G hL20 hL64 (SBHs2.d0F_hd0 b0) h0 k.1 k.2 (Pr.run G) hAF hop hPF
    (RDJp.hsA_SSwF Lq cfg sJ decOut (SBHs2.d0F b0) o0 Pr U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2 k.1
      (fHS cfg sJ (liftH G)))
    (RDJp.hsH_SSwF Lq cfg sJ decOut (SBHs2.d0F b0) o0 Pr U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2 k.1
      (fHS cfg sJ (liftH G)))
    hcs1 hcs2 hN le_rfl (laterChainR lrV2) hs hL bga rs acc hw
  -- block `k`'s recorded operations split at the bind
  have hopL : opBk k ((runP Pr (vOCSE2 cfg Lq sJ decOut (SBHs2.d0F b0) o0 nE kO nT dT dA dP)).run G)
      = (opsK ++ (jStageOps k.1 ((cfg.pubAt (Pr.run G).1).blockDigest k.1)
          ++ jcPreOps (jpS cfg sJ) (fun _ => 23) k.1 fr))
        ++ ((bindOps fr.1.aRoot fr.1.hRoot scR.2.1 scR.2.2 ++ List.replicate (scR.2.1.length + scR.2.2.length)
            Op.squeeze)
          ++ [.absorb (ascii "b6b-checked-tower-terminal") ((termPS Lq cfg sJ k.1 fr scR tM).run G).1.state.toList,
            .absorb (ascii "b6b-checked-tower-draws") (le64 ((termPS Lq cfg sJ k.1 fr scR tM).run G).1.counter)]) := by
    rw [hAr]
    show ((vOCSE2 cfg Lq sJ decOut (SBHs2.d0F b0) o0 nE kO nT dT dA dP (Pr.run G)).run G).1.2.1.getD k.1 [] = _
    rw [q2, jTow_split]
    simp only [List.append_assoc]
  have hb4 : (bindOps fr.1.aRoot fr.1.hRoot scR.2.1 scR.2.2).length = 4 := rfl
  rw [hopL] at hlen hfit hI
  simp only [List.length_append, List.length_replicate, hb4, List.length_cons, List.length_nil] at hlen
  have hNe : nBtS cfg sJ k.1 = (opsK ++ (jStageOps k.1 ((cfg.pubAt (Pr.run G).1).blockDigest k.1)
      ++ jcPreOps (jpS cfg sJ) (fun _ => 23) k.1 fr)).length + (4 + (scR.2.1.length + scR.2.2.length)) := by
    simp only [List.length_append]
    omega
  -- the logs: the terminal part's, the pass's, the run prover's
  have hlog : ∀ {β : Type} (X : OC (QB Lq) Dig β), Sub G X (termPS Lq cfg sJ k.1 fr scR tM) →
      ∀ y ∈ (X.runLog G).2.map Prod.fst,
        y ∈ ((runF (forestJ (fun _ => false) (KsT cfg.key (cfg.pubAt sJ).blockKey) Lq st hinj hst)
          (stepsF (fun _ => false) (KsT cfg.key (cfg.pubAt sJ).blockKey) Lq
            (offS (PSk k.1).kOpen (cInS cfg) (gOS cfg)) WS (SWDry3.hW_S (cInS cfg) (gOS cfg))
            (SWDry3.hW64_S (cInS cfg) (gOS cfg)))
          (runP Pr (vOCSE2 cfg Lq sJ decOut (SBHs2.d0F b0) o0 nE kO nT dT dA dP)) chs).runLog G).2.map Prod.fst := by
    intro β X hX y hy
    apply HcovJ.log_sub_runF
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hy
    refine List.mem_map_of_mem ?_
    have h1 := q5 q (hX q hq)
    unfold runP
    rw [OC.runLog_bind, RDSe2.vOCSE2_log, SWPassE.vOCSE_log]
    exact List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ h1))
  have hsubs := RungLogJ.jcTermOCHT_sub G (auLeaf (lrV2OC (L := Lq)).oc) (cfg.pubAt sJ).tags
    (jCfgV2 (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog) (firstOCTA (lrV2OC (L := Lq)) (cfg.pubAt sJ))
    (nBS cfg sJ) k.1 fr scR tM hcap d hd r hr
  -- the trace-back clause (`BatMsg.msgCore`)
  have hcR : st (Wd.root (.inr (k, .bind))) = (some pk, ⟨startMsg cfg.domain, hL⟩) := by
    rw [hrtB]
    show (cfg.key, _) = _
    rw [hpk]
  have hFa : Fa G cfg.domain (some pk) (vOCS Lq cfg sJ decOut (SBHs2.d0F b0) o0 (Pr.run G))
      (tM, opsK ++ (jStageOps k.1 ((cfg.pubAt (Pr.run G).1).blockDigest k.1)
        ++ jcPreOps (jpS cfg sJ) (fun _ => 23) k.1 fr)) := by
    rw [← hpk]
    exact q4
  exact BatMsg.msgCore (KsT cfg.key (cfg.pubAt sJ).blockKey) (offS (PSk k.1).kOpen (cInS cfg) (gOS cfg)) st hinj hst
    WS (SWDry3.hW_S (cInS cfg) (gOS cfg)) (SWDry3.hW64_S (cInS cfg) (gOS cfg)) Wd k
    (runP Pr (vOCSE2 cfg Lq sJ decOut (SBHs2.d0F b0) o0 nE kO nT dT dA dP)) chs f 10 G (by norm_num) hf hL256
    (PSk k.1).kOpen pk (Or.inr rfl) (Or.inl hpk.symm) cA cP hLP hcP hLA hcA cfg.domain hL hcR laterV2 r tM
    fr.1.aRoot fr.1.hRoot scR.2.1 scR.2.2 true _ _ (vOCS Lq cfg sJ decOut (SBHs2.d0F b0) o0 (Pr.run G)) hr hFa
    (fun t ht => by
      have h := hfit t ht
      rw [hpk] at h
      exact h)
    (hlog _ hsubs.1) (hlog _ hsubs.2) hFi (by
      rw [hhdB]
      exact hI.trans (by
        rw [hNe, liftF_key (fun _ => false) (KsT cfg.key (cfg.pubAt sJ).blockKey) hpk (Or.inl rfl)
          (Or.inl hpk.symm)])) hm0

end AtS

/-! ## Non-vacuity -/

section NonVac

theorem fxTow_ok : (jTowerOps zeroDig zeroDig [] [] (Tr.mk zeroDig 0 none)).length = 6 := rfl

theorem fxTow_bad : (jTowerOps zeroDig zeroDig [] [] (Tr.mk zeroDig 0 none)).length ≠ 5 := by
  rw [fxTow_ok]
  decide

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises n := n = (jTowerOps zeroDig zeroDig [] [] (Tr.mk zeroDig 0 none)).length
  honestAccepts n := n = 6 ∧ n ≠ 5

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨_, rfl, fxTow_ok, fxTow_bad⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.BatMsP
