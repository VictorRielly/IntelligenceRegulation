/-
D108, the S bundle's window system (the J7 instance lane), ruling on FINDING J7-s53, option (a), part 7: **`hBatX` AT
S** (the premise `hBatX` of `BatXF.hcFirst_SX`), for every prover `Pr` (so for every adversary `A`, at
`Pr := aProj s0 A`), at the run prover `runP Pr (vOCSE2 ..)`.

* **`hBatX_S`**: at every oracle `G`, from S's run acceptance (`RunAcc …`, which gives a trace by
  `BatXIn.trGS_of`), the first-rung event `evFirstG` at block `k` (its acceptance `hw` and `W2Good`; the source by
  `RDRc.runC_S`) and the side conjunct `¬ EvFirstAHS …` (which `hcFirst_SX` hands over), `FstBatS` at S's objects
  (`BatXSt.fstBatS_St`). The two other hypotheses `hBatX` receives (`¬ bndOf …`, `¬ XwF …`) are not needed.

Named premises: the window pins `hwin`, `hhdF`, `hhdB`, `hrtF`, `hrtB`, the plan / anchor roots `hcP`, `hcA` (facts of
S's window system), the public constants `rA`, `rH`, `hLa`, `hLh`, `hfB`, and the standing public choices. None
carries a conclusion. No probability bound; the constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `BatMsP`'s.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatXSt
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option quotPrecheck false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.BatHbX

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.ProtocolClassify
open ZK60.J ZK60.J.Blk ZK60.J.Run
open ZK60.Lib ZK60.Lib.SegmentRun ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Circuit (GF)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2 laterChainR firstBlockR maskFieldR)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.InstalledReceiptLaw (JFrames)
open ZK60.B6b.TowerExec (BlockCfg FirstBlock Role BlockSrc FirstRungP decodeTower)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.RunShape.ShieldU1 (ShieldU1Run)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBVer (LaterCh JAccWG evFirstG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBInst (jpS fOutT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinASJ (sES sRS sBS sIS sBTS sJTS aF aSg)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (viDS pDS icsDS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHBr (rtSJ vOCS hdrLenS nBS fHS OutS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatGtS (TrGS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.D4R (JcRD)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBLs (b4SSw)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RDRc (oRC expS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RDRn (cntBS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatSI (jSegS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RDSe2 (vOCSE2)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AsmInst (runP)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinASJ (sBTS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Run (jcAtH)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinJ4 (jb4At)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Base (BlkInst4)
open ZK60.Lib.SegmentRun.JHonest.TowerBackend (blockFirstGeometry)
open ZK60.Lib.SegmentRun.JTower
open ZK60.B6b.TowerExec (ptsK firstOpeningProfile NIt NItB)
open ZK60.Lib.SegmentRun.JTowerSound.LaterWeights (rowBits)
open ZK60.Lib.SegmentRun.JTowerSound.LaterJ (ljCol)
open ZK60.Lib.SegmentRun.JTowerSound.LaterKWin (toTFK)
open ZK60.Lib.SegmentRun.JTowerSound.FirstCtRd (ctMsg absAtR)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatRE (EvFirstAHS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatSV (firstVJS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (ChainEncF Wins runF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF forestJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBind (JWin5)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJT (KsT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWTwB (rsLat)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWSdP (cInS gOS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt (stepsF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatHgG (nHS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatHdS (mHS loGS hiGS hdwF opBk a₁S a₃S eBS nBdS sHdBS aMS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSWf (WfS offS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatSZ (hdBS GdBS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatSF (FstBatS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBLw (W2GoodAS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatTwJ (TowHd)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatST (TowVR)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RungGJ (rungHdG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.First (FirstExpandOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatXOt (FstMsg fstIn_S2 opBk_vOCSE2 items_ge_nHeads hdBS_items_le)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AsmInst (runP)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinASJ (sBTS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Run (jcAtH)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinJ4 (jb4At)
open ZK60.B6b.TowerExec (keyBytes)

section AtS

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) {R : ClassifyRunPublicP shieldS0}
  (cfg : JDeployedConfigS Hdr PB Θ R)
  (hhf : ∀ s : ClsStmt Hdr, 64 + ((cfg.hw s.hdr).shape.length + (cfg.hw s.hdr).params.length
    + (cfg.hw s.hdr).chunk.length + 84) ≤ Lq)
  (sJ : ClsStmt Hdr)
  (decOut : ClsStmt Hdr → List UInt8 → Dig → Dig → OC (QB Lq) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
  (b0 : BlockSrc) (o0 : JOut) (Pr : OC (QB Lq) Dig (ClsStmt Hdr × JFrames))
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
/-- **`hBatX` AT S** (module header). -/
theorem hBatX_S (hL64 : Lq < 2 ^ 64) (h0 : o0.1.1 = [])
    (hs : decodeLink (startMsg cfg.domain) = none) (hL : (startMsg cfg.domain).length ≤ Lq)
    (k : Fin blocks) (nE : ℕ) (kO : Dig) (nT : ℕ) (dT dA dP : List UInt8) (key : Option Dig)
    {ι : Type} (st : ι → QB Lq) (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none)
    (Wd : Wins JWin5 ι (ItF (fun _ => false) (KsT cfg.key (cfg.pubAt sJ).blockKey) Lq) (QB Lq) Dig OutS)
    (chs : OutS → List (ι × List (ItF (fun _ => false) (KsT cfg.key (cfg.pubAt sJ).blockKey) Lq)))
    (hwin : ∀ w o', ∃ hd, (Wd.root w, hd) ∈ chs o' ∧ Wd.heads w o' <+: hd)
    (hhdF : Wd.heads (.inr (k, .first))
      = hdwF (fun _ => false) (KsT cfg.key (cfg.pubAt sJ).blockKey) (offS (PSk k.1).kOpen (cInS cfg) (gOS cfg)) WS
          (SWDry3.hW_S (cInS cfg) (gOS cfg)) (SWDry3.hW64_S (cInS cfg) (gOS cfg)) (PSk k.1).kOpen (Or.inr rfl) key
          (nHS (PSk k.1)) (mHS (PSk k.1)) (jpS cfg sJ) (nBS cfg sJ) (loGS cfg sJ) (hiGS cfg sJ) o0 k)
    (hhdB : Wd.heads (.inr (k, .bind))
      = BatTk.hdBFt (fun _ => false) (KsT cfg.key (cfg.pubAt sJ).blockKey) (offS (PSk k.1).kOpen (cInS cfg) (gOS cfg))
          WS (SWDry3.hW_S (cInS cfg) (gOS cfg)) (SWDry3.hW64_S (cInS cfg) (gOS cfg)) cfg.key (Or.inl rfl)
          (fun j => sHdBS cfg sJ j.1) (fun j => eBS cfg sJ j.1) (fun j => BatTk.nBtS cfg sJ j.1) k)
    (hrtF : ∃ hLT : (startMsg (ascii firstOpeningProfile)).length ≤ Lq,
      st (Wd.root (.inr (k, .first))) = (some (PSk k.1).kOpen, ⟨startMsg (ascii firstOpeningProfile), hLT⟩))
    (hrtB : st (Wd.root (.inr (k, .bind))) = ((PSk k.1).key, ⟨startMsg cfg.domain, hL⟩))
    (rA rH : ℕ) (hrA : 2502 ≤ rA) (hrH : 2604 ≤ rH)
    (hLa : 32 + 8 * (PSk k.1).G.a.lanes ≤ Lq) (hLh : 32 + 8 * (PSk k.1).G.h.lanes ≤ Lq)
    (cA cP : ι) (hLP : (startMsg (ascii "b6b-native-tower-plan")).length ≤ Lq)
    (hcP : st cP = (some (PSk k.1).kOpen, ⟨startMsg (ascii "b6b-native-tower-plan"), hLP⟩))
    (hLA : (startMsg (ascii "b6b-source-bat-outer-anchor")).length ≤ Lq)
    (hcA : st cA = (some (PSk k.1).kOpen, ⟨startMsg (ascii "b6b-source-bat-outer-anchor"), hLA⟩))
    (f : ℕ) (hfB : BatTk.nBtS cfg sJ k.1 + 1 ≤ f) :
    ∀ G, RunAcc (aF (sES (Vi := viDS cfg) (prt := pDS cfg) cfg) Pr) (aF (sRS cfg (icsDS hL20 cfg)) Pr)
        (aF (sBS (Vi := viDS cfg) (prt := pDS cfg) cfg) Pr) (aF (sIS (Vi := viDS cfg) (prt := pDS cfg) cfg) Pr)
        (aF (sBTS (Vi := viDS cfg) (prt := pDS cfg) cfg) Pr) (aF (sJTS (Vi := viDS cfg) (prt := pDS cfg) cfg) Pr)
        blocks (aSg Pr) G →
      evFirstG (laterChainR lrV2) U cfg.key cfg.domain hs hL k.1
        (jcAtH (jb4At cfg.key cfg.domain hs hL BW G k.1) (fHS cfg sJ) G) G →
      ¬ EvFirstAHS (cfg.pubAt sJ).tags Lq h64 (absDigC (chainEncB (PSk k.1).key cfg.domain hs Lq hL))
        (PSk k.1).G.a.lanes (PSk k.1).G.h.lanes hLa hLh (BW k.1).A (fun o' => o'.2.aRoot) (fun o' => o'.2.hRoot)
        (firstVJS (cfg.pubAt sJ).tags Lq h64 (jCfgV2 (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog).later
          (expS (L := Lq) (cfg.pubAt sJ).tags (blockFirstGeometry (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog))
          (PSk k.1).G.a.checks (PSk k.1).G.a.lanes (PSk k.1).G.h.lanes hLa hLh (PSk k.1).G.a.codeLog
          (PSk k.1).G.h.codeLog) G →
      FstBatS U (KsT cfg.key (cfg.pubAt sJ).blockKey) (offS (PSk k.1).kOpen (cInS cfg) (gOS cfg)) st hinj hst WS
        (SWDry3.hW_S (cInS cfg) (gOS cfg)) (SWDry3.hW64_S (cInS cfg) (gOS cfg)) cfg.domain hs hL BW k
        (SBHs2.prMS cfg sJ k.1 k.2 (BW k.1).jp rfl) (PSk k.1) (cfg.pubAt sJ).tags h64 laterV2.w2.role
        laterV2.w2.codeLog laterV2.w2.rowVars laterV2.w2.rows laterV2.w2.lanes hL2
        (encLin (ptsK laterV2.w2.codeLog) (coefForm SBLs.hn2V)) e2 (rowBits laterV2.w2.rowVars)
        (ljCol laterV2.w2.width laterV2.w2.pads SBLs.hn2V) rA rH (a₁S cfg sJ k.1) (laterChainR lrV2) hLa hLh Wd
        (.inr (k, .bind)) (runP Pr (vOCSE2 cfg Lq sJ decOut (SBHs2.d0F b0) o0 nE kO nT dT dA dP)) chs 0 1 f 10
        (a₃S (PSk k.1)) (keyBytes (some (PSk k.1).kOpen) ++ ascii "b6b-native-rung-parent") G := by
  intro G hRA hev hnE
  obtain ⟨T⟩ := BatXIn.trGS_of (Lq := Lq) (hL20 := hL20) (cfg := cfg) (sJ := sJ) Pr G hRA
  obtain ⟨bga, rs, acc, hw, hW2, -⟩ := hev
  obtain ⟨sc', -, hsc', -⟩ :=
    RDRc.runC_S Lq cfg sJ decOut (SBHs2.d0F b0) o0 Pr U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2 hL20 hL64
      (SBHs2.d0F_hd0 b0) h0 k.1 k.2 G (laterChainR lrV2) hs hL bga rs acc hw 69 (zeroDig, zeroDig, zeroDig)
      ⟨zeroDig, ⟨Fp2.zero, []⟩, []⟩
  exact BatXSt.fstBatS_St Lq hL20 cfg hhf sJ decOut b0 o0 Pr U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2
    hL64 h0 hs hL G T k nE kO nT dT dA dP bga rs acc hw hW2 sc' hsc' (zeroDig, zeroDig, zeroDig)
    ⟨zeroDig, ⟨Fp2.zero, []⟩, []⟩ key st hinj hst Wd chs hwin hhdF hhdB hrtF hrtB rA rH hrA hrH hLa hLh hnE cA cP hLP
    hcP hLA hcA f hfB

end AtS

/-! ## Non-vacuity -/

/-- `BatMsP`'s (module header). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := BatMsP.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := BatMsP.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.BatHbX
