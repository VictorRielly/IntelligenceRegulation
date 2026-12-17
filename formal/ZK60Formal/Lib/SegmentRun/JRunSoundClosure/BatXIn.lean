/-
D108, the S bundle's window system (the J7 instance lane), `hBatX` part 1: **`FstBatS`'s acceptance conjuncts at S
from the run**, at the run header `o := RDRc.oRC ((b4SSw .. k).A.run G) acc pv sc (exS G) dfl` of an accepted block.

* **`trGS_of`**: S's run acceptance at the families read at the prover's statement (`RA`, at `viDS`, `pDS`,
  `icsDS`) gives a trace `TrGS .. P G` at the FIXED statement `sJ` (`accept_trace`): S's block steps and block tower
  read only `pubAt`'s block parameters, block key, NTT log and tags, none of which reads the statement
  (`SBPar.jpS_const`, `rfl`). This is the agreement check of the lane plan: no finding.
* **`runP_run`**: `(runP P v).run G = (v (P.run G)).run G` (so `Ar := runP (aProj s0 A) (vOCSE2 ..)` runs as
  `(vOCSE2 .. ((aProj s0 A).run G)).run G`, the form `BatHgS.towHd_SXF` reads);
* **`oRC_jo`**, **`oRC_aR`**, **`oRC_hR`**, **`oRC_va`**, **`oRC_vh`**, **`oRC_bindAb`**: the run header's fields
  (generic, `rfl`); **`jpCfg_S`**: S's block configuration is `jCfgV2 kO n` (`rfl`);
* **`vSJ_prF`** (generic): `vSJ` at S's profile does not read the first rung (`RDJp.vSJ_congr`);
* **`hfit1_G`** (generic in the block instance): `FstBatS`'s fits conjunct (the items of `vSJ` followed by the bind's
  absorbs and squeeze fit, at every key) on every accepted block reading S's pass (`BatGd.goodS_acc`, `recB_S`,
  `fitB_S`, `RDFz.recA_S` at a constant operations reader);
* **`fstIn_S`**: every conjunct of `FstBatS` from `∃ fR bga rs acc` on, at S's objects: `fR := fHS cfg sJ (liftH
  G)`, the acceptance's `bga`, `rs`, `acc`, `C := jCfgV2 kO n`, `nttLog := (cfg.pubAt sJ).nttLog`, `E := expS ..`,
  `scJ := sc`, the W2 goodness at `b4SSw`'s salted parameters (`SBLs.b4SSw_hW2`), the tower conjunct from
  `BatHgS.towHd_SXF` at the `.first` heads `rungHdG … ((vOCSE2 ..).run G)`.

Remaining premises of `fstIn_S`: run facts (`hw`, `hW2`, `hsc`: `evFirstG`'s acceptance and W2 goodness, the source
evaluation; `T`: `trGS_of`), public choices (`h0`, `hs`, `hL`, `hL64`, `hrA`, `hrH`, `hLa`, `hLh`), the window pins
`hhdF` (the `.first` heads ARE `rungHdG …` at the run prover's value: the `hdw` pin) and `hrtF` (the `.first` root's
start), and `hnE` (`¬ EvFirstAHS …`, which `BatXF.hcFirst_SX` hands to `hBatX` as a hypothesis). No premise carries
a conclusion. No probability bound; the constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): S's first-rung value count `wT = 156` (`BatSG.jSegS_cfg`); failure
control: not `155`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatHgS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatXF
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RDFz
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

set_option quotPrecheck false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.BatXIn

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
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBHdrJ (towAb1)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinASJ (sES sRS sBS sIS sBTS sJTS aF aSg)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (viDS pDS icsDS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHBr (rtSJ vOCS hdrLenS nBS fHS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatGtS (TrGS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.D4R (JcRD)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBLs (b4SSw)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RDRc (oRC expS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RDRn (cntBS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatSI (jSegS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RDSe2 (vOCSE2)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AsmInst (runP)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Run (jcAtH)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinJ4 (jb4At)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Base (BlkInst4)
open ZK60.Lib.SegmentRun.JHonest.TowerBackend (blockFirstGeometry)

open ZK60.Lib.SegmentRun.JTower
open ZK60.B6b.TowerExec (ptsK firstOpeningProfile NIt NItB)
open ZK60.Lib.SegmentRun.JTowerSound.LaterWeights (rowBits)
open ZK60.Lib.SegmentRun.JTowerSound.LaterJ (ljCol)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBLw (W2GoodAS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatRE (EvFirstAHS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatSV (firstVJS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatTwJ (TowHd)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatST (TowVR)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (Wins)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBind (JWin5)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJT (KsT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWTwB (rsLat)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWSdP (cInS gOS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt (stepsF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatHgG (nHS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatHdS (mHS loGS hiGS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSWf (WfS offS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RungGJ (rungHdG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.First (FirstExpandOC)

/-! ## 1. The trace and the run prover's value -/

section Gen

/-- **The run prover's value at `runP`** (module header). -/
theorem runP_run {L : ℕ} {α β : Type} (P : OC (QB L) Dig β) (v : β → OC (QB L) Dig α) (G : QB L → Dig) :
    (runP P v).run G = (v (P.run G)).run G := by
  simp [runP, OC.run_bind]

/-- `oRC`'s fields (generic, `rfl`). -/
theorem oRC_jo (jo : JOut) (acc : Acc) (pv : Dig × Dig × Dig) (sc : BlockSrc)
    (ex : Dig → Dig → List UInt8 → Option FirstRungP) (d : FirstRungP) : (oRC jo acc pv sc ex d).jo = jo := rfl

theorem oRC_aR (jo : JOut) (acc : Acc) (pv : Dig × Dig × Dig) (sc : BlockSrc)
    (ex : Dig → Dig → List UInt8 → Option FirstRungP) (d : FirstRungP) :
    (oRC jo acc pv sc ex d).jo.2.aRoot = (oRC jo acc pv sc ex d).aRoot := rfl

theorem oRC_hR (jo : JOut) (acc : Acc) (pv : Dig × Dig × Dig) (sc : BlockSrc)
    (ex : Dig → Dig → List UInt8 → Option FirstRungP) (d : FirstRungP) :
    (oRC jo acc pv sc ex d).jo.2.hRoot = (oRC jo acc pv sc ex d).hRoot := rfl

theorem oRC_va (jo : JOut) (acc : Acc) (pv : Dig × Dig × Dig) (sc : BlockSrc)
    (ex : Dig → Dig → List UInt8 → Option FirstRungP) (d : FirstRungP) :
    acc.claims.a.map Block.ZClaim.value = (oRC jo acc pv sc ex d).va := rfl

theorem oRC_vh (jo : JOut) (acc : Acc) (pv : Dig × Dig × Dig) (sc : BlockSrc)
    (ex : Dig → Dig → List UInt8 → Option FirstRungP) (d : FirstRungP) :
    acc.claims.h.map Block.ZClaim.value ++ [Fp2.zero] = (oRC jo acc pv sc ex d).vh := rfl

theorem oRC_bindAb (jo : JOut) (acc : Acc) (pv : Dig × Dig × Dig) (sc : BlockSrc)
    (ex : Dig → Dig → List UInt8 → Option FirstRungP) (d : FirstRungP) :
    bindAb (oRC jo acc pv sc ex d) = Link.opsStps (towAb1 jo.2.aRoot jo.2.hRoot (acc.claims.a.map Block.ZClaim.value)
      (acc.claims.h.map Block.ZClaim.value ++ [Fp2.zero])) :=
  rfl

/-- **`vSJ` does not read the first rung** (generic): at S's profile, the block instance and its first-rung
variant `RDJp.bi4F` give the same run through `M`. -/
theorem vSJ_prF {Hdr PB Θ : Type} {R : ClassifyRunPublicP shieldS0} (cfg : JDeployedConfigS Hdr PB Θ R)
    (sJ : ClsStmt Hdr) {K : Type} [Field K] [Algebra GF K] {L : ℕ} {SrcC FP : Type} {S : ZK60.Block.BlockShape}
    {Ct Cw Cg Cj Cd Cf : Type} {Lay : ZK60.Layout.W16Layout S Ct Cw Cg Cj Cd Cf}
    (bi : BlkInst4 K L SrcC FP S Lay) (fR : SrcC → FirstBlock FP) (k : ℕ) (hk : k < blocks)
    (hP : bi.jp.P = (jpS cfg sJ k).P) (o : JOut) :
    vSJ (SBHs2.prMS cfg sJ k hk bi.jp hP) o = vSJ (SBHs2.prMS cfg sJ k hk (RDJp.bi4F bi fR).jp hP) o :=
  RDJp.vSJ_congr _ _ rfl rfl rfl rfl o

/-- **`FstBatS`'s fits conjunct at a block instance reading S's pass** (generic in the block instance `bi`, at a
constant operations reader). -/
theorem hfit1_G {Hdr PB Θ : Type} (Lq : ℕ) {R : ClassifyRunPublicP shieldS0} (cfg : JDeployedConfigS Hdr PB Θ R)
    (sJ : ClsStmt Hdr)
    (decOut : ClsStmt Hdr → List UInt8 → Dig → Dig →
      OC (QB Lq) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
    (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut) {K : Type} [Field K] [Fintype K] [DecidableEq K]
    [Algebra GF K] {S : ZK60.Block.BlockShape} {Ct Cw Cg Cj Cd Cf : Type} {Lay : ZK60.Layout.W16Layout S Ct Cw Cg Cj Cd Cf}
    (bi : BlkInst4 K Lq BlockSrc FirstRungP S Lay) (G : QB Lq → Dig)
    (hL20 : 2 ^ 20 ≤ Lq) (hL64 : Lq < 2 ^ 64) (hd0 : d0.2.1.length = 111 ∧ d0.2.2.length = 45)
    (h0 : o0.1.1 = []) (k : ℕ) (hk : k < blocks) (b : ClsStmt Hdr × JFrames)
    (hA : bi.A.run G = fOutT o0 k ((vOCS Lq cfg sJ decOut d0 o0 b).run G))
    (hP : bi.jp.P = (jpS cfg sJ k).P) (hsA : bi.jp.srcA = (jpS cfg sJ k).srcA)
    (hsH : bi.jp.srcH = (jpS cfg sJ k).srcH) (hsE : bi.jp.srcEval = (jpS cfg sJ k).srcEval)
    (LC : (HIn → Dig) → LaterCh) (hs : decodeLink (startMsg cfg.domain) = none)
    (hL : (startMsg cfg.domain).length ≤ Lq) (bga : Fp2 × Fp2 × Fp2) (rs : List SlotRec) (acc : Acc)
    (hw : JAccWG LC cfg.key cfg.domain bi.jp k (hdrLenS cfg sJ k) G (bi.A.run G) bga rs acc)
    (sc : BlockSrc) (pv : Dig × Dig × Dig) (ex : Dig → Dig → List UInt8 → Option FirstRungP) (dfl : FirstRungP)
    (key : Option Dig) :
    ∀ it ∈ opItems 0 (Link.stpsOps (vSJ (SBHs2.prMS cfg sJ k hk bi.jp hP) (bi.A.run G)
        ++ (bindAb (oRC (bi.A.run G) acc pv sc ex dfl) ++ [.sq 156]))),
      NIt.Fits (fun _ => false) Lq (.std key it) := by
  obtain ⟨hgood, -⟩ := BatGd.goodS_acc Lq cfg sJ decOut d0 o0 bi G hL20 hL64 hd0 h0 k hk b hA hP LC hs hL bga rs
    acc hw
  have hsl : (fOutT o0 k ((vOCS Lq cfg sJ decOut d0 o0 b).run G)).1.1.length = hdrLenS cfg sJ k := by
    rw [← hA]
    exact hgood.1
  obtain ⟨aR, hR', va1, vh1, term1, h1561, h1, -⟩ := BatGd.recB_S Lq cfg sJ decOut d0 o0
    (fun _ : Unit => ((vOCS Lq cfg sJ decOut d0 o0 b).run G).1.2.1.getD k []) bi
    (SBHs2.prMS cfg sJ k hk bi.jp hP) (OC.ret ()) G hd0 h0 k b hA rfl hsl rfl hP hsA hsH
  have hfitR := (BatGd.fitB_S Lq key (fun _ : Unit => ((vOCS Lq cfg sJ decOut d0 o0 b).run G).1.2.1.getD k []) bi
    (SBHs2.prMS cfg sJ k hk bi.jp hP) (OC.ret ()) G hL20 hL64 aR hR' va1 vh1 term1 h1561 h1 hgood).2
  obtain ⟨term, -, hops⟩ := RDFz.recA_S Lq cfg sJ decOut d0 o0
    (fun _ : Unit => ((vOCS Lq cfg sJ decOut d0 o0 b).run G).1.2.1.getD k []) bi
    (SBHs2.prMS cfg sJ k hk bi.jp hP) (OC.ret ()) G hL20 hd0 h0 k b hA rfl hsl rfl hP hsA hsH hsE LC
    (hdrLenS cfg sJ k) bga rs acc hw
  intro it hit
  rw [oRC_bindAb] at hit
  refine hfitR it ?_
  rw [hops, ← Link.stpsOps_append, opItems_append]
  exact List.mem_append_left _ hit

end Gen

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

/-- **A trace of S's accepted run at the block families of the fixed statement `sJ`** (module header): S's block
steps and block tower read at the run's statement ARE the ones at `sJ` (`SBPar.jpS_const`; `pubAt`'s block key, NTT
log and tags do not read the statement), so `accept_trace` gives `TrGS` directly. -/
theorem trGS_of (P : OC (QB Lq) Dig (ClsStmt Hdr × JFrames)) (G : QB Lq → Dig)
    (h : RunAcc (aF (sES (Vi := viDS cfg) (prt := pDS cfg) cfg) P) (aF (sRS cfg (icsDS hL20 cfg)) P)
        (aF (sBS (Vi := viDS cfg) (prt := pDS cfg) cfg) P) (aF (sIS (Vi := viDS cfg) (prt := pDS cfg) cfg) P)
        (aF (sBTS (Vi := viDS cfg) (prt := pDS cfg) cfg) P) (aF (sJTS (Vi := viDS cfg) (prt := pDS cfg) cfg) P)
        blocks (aSg P) G) :
    Nonempty (TrGS Lq hL20 cfg sJ P G) :=
  ZK60.J.accept_trace _ _ _ _ _ _ _ _ h

/-- S's block instances with the salted W2 goodness `b4SSw ..`. -/
local notation "BW" => b4SSw Lq cfg sJ decOut (SBHs2.d0F b0) o0 Pr U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2

/-- S's first-rung segment parameters at block `k` at the PIN (`m2 = 69`, `wB = 551`). -/
local notation "PSk" k:max => jSegS cfg.key (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog (cntBS cfg k) 69 551

/-- S's first-rung expansion at the oracle. -/
local notation "exS" G:max => (expS (L := Lq) (cfg.pubAt sJ).tags
  (blockFirstGeometry (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog)).expandH (liftH G)

/-- **S's block configuration** (`rfl`). -/
theorem jpCfg_S (k : ℕ) : (BW k).jp.cfg = jCfgV2 (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog := rfl

include hhf in
/-- **`FstBatS`'S ACCEPTANCE CONJUNCTS AT S** (module header): at the run header `o := oRC ..` of an accepted block,
every conjunct of `FstBatS` after `P.G.a.width = shieldA.width`. -/
theorem fstIn_S (hL64 : Lq < 2 ^ 64) (h0 : o0.1.1 = [])
    (hs : decodeLink (startMsg cfg.domain) = none) (hL : (startMsg cfg.domain).length ≤ Lq)
    (G : QB Lq → Dig) (T : TrGS Lq hL20 cfg sJ Pr G) (k : Fin blocks)
    (nE : ℕ) (kO : Dig) (nT : ℕ) (dT dA dP : List UInt8)
    (bga : Fp2 × Fp2 × Fp2) (rs : List SlotRec) (acc : Acc)
    (hw : JAccWG (laterChainR lrV2) cfg.key cfg.domain { (BW k.1).jp with first := fHS cfg sJ (liftH G) } k.1
      (hdrLenS cfg sJ k.1) G ((BW k.1).A.run G) bga rs acc)
    (hW2 : (BW k.1).W2Good G)
    (sc : BlockSrc) (hsc : (BW k.1).jp.srcEval acc.claims.a acc.claims.h (BW k.1).jp.P.logupSumClaim = some sc)
    (pv : Dig × Dig × Dig) (dfl : FirstRungP) (key : Option Dig)
    {ι α : Type} (st : ι → QB Lq)
    (Wd : Wins JWin5 ι (ItF (fun _ => false) (KsT cfg.key (cfg.pubAt sJ).blockKey) Lq) (QB Lq) Dig α)
    (Ar : OC (QB Lq) Dig α)
    (hhdF : Wd.heads (.inr (k, .first)) (Ar.run G)
      = rungHdG (fun _ => false) (KsT cfg.key (cfg.pubAt sJ).blockKey)
          (stepsF (fun _ => false) (KsT cfg.key (cfg.pubAt sJ).blockKey) Lq
            (offS (PSk k.1).kOpen (cInS cfg) (gOS cfg))
            (WfS (cInS cfg) (gOS cfg) 7 69 551 (rsLat laterV2)) (SWDry3.hW_S (cInS cfg) (gOS cfg))
            (SWDry3.hW64_S (cInS cfg) (gOS cfg)))
          (PSk k.1).kOpen (Or.inr rfl)
          (fun c => WfS (cInS cfg) (gOS cfg) 7 69 551 (rsLat laterV2)
            (c + offS (PSk k.1).kOpen (cInS cfg) (gOS cfg) (some (PSk k.1).kOpen))) 1 1 (nHS (PSk k.1))
          (mHS (PSk k.1)) key (jpS cfg sJ) (nBS cfg sJ) (loGS cfg sJ) (hiGS cfg sJ) o0 k.1
          ((vOCSE2 cfg Lq sJ decOut (SBHs2.d0F b0) o0 nE kO nT dT dA dP (Pr.run G)).run G))
    (hrtF : ∃ hLT : (startMsg (ascii firstOpeningProfile)).length ≤ Lq,
      st (Wd.root (.inr (k, .first))) = (some (PSk k.1).kOpen, ⟨startMsg (ascii firstOpeningProfile), hLT⟩))
    (rA rH : ℕ) (hrA : 2502 ≤ rA) (hrH : 2604 ≤ rH)
    (hLa : 32 + 8 * (PSk k.1).G.a.lanes ≤ Lq) (hLh : 32 + 8 * (PSk k.1).G.h.lanes ≤ Lq)
    (hnE : ¬ EvFirstAHS (cfg.pubAt sJ).tags Lq h64 (absDigC (chainEncB (PSk k.1).key cfg.domain hs Lq hL))
      (PSk k.1).G.a.lanes (PSk k.1).G.h.lanes hLa hLh (BW k.1).A (fun o' => o'.2.aRoot) (fun o' => o'.2.hRoot)
      (firstVJS (cfg.pubAt sJ).tags Lq h64 (jCfgV2 (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog).later
        (expS (L := Lq) (cfg.pubAt sJ).tags (blockFirstGeometry (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog))
        (PSk k.1).G.a.checks (PSk k.1).G.a.lanes (PSk k.1).G.h.lanes hLa hLh (PSk k.1).G.a.codeLog
        (PSk k.1).G.h.codeLog) G) :
    ∃ (fR : BlockSrc → FirstBlock FirstRungP) (bga : Fp2 × Fp2 × Fp2) (rs : List SlotRec) (acc : Acc),
      (BW k.1).A.run G = (oRC ((BW k.1).A.run G) acc pv sc (exS G) dfl).jo
      ∧ JAccWG (laterChainR lrV2) (PSk k.1).key cfg.domain { (BW k.1).jp with first := fR } k.1 (BW k.1).hdrLen G
        (oRC ((BW k.1).A.run G) acc pv sc (exS G) dfl).jo bga rs acc
      ∧ BlockSources.mapShieldClaims acc.claims.a acc.claims.h (BW k.1).jp.P.logupSumClaim
        = some (oRC ((BW k.1).A.run G) acc pv sc (exS G) dfl).src
      ∧ 2502 ≤ rA ∧ 2604 ≤ rH ∧ 76 ≤ 2 ^ (PSk k.1).G.k
      ∧ (towerClaims (BW k.1).jp.P acc).length ≤ (PSk k.1).wT
      ∧ (PSk k.1).G.a.rows = 36 ∧ (PSk k.1).G.uWords ≤ (PSk k.1).G.a.width
      ∧ 1 + 2 * (PSk k.1).G.k ≤ (PSk k.1).G.uWords + (PSk k.1).G.a.pads
      ∧ (PSk k.1).G.a.width < 2 ^ 64
      ∧ (PSk k.1).G.a.width + (PSk k.1).G.a.pads + (1 + 2 * (PSk k.1).G.k)
        ≤ (PSk k.1).G.w2.rows * (PSk k.1).G.w2.width
      ∧ (BW k.1).jp.P.maskVerify = maskFieldR lrV2 (SBHs2.prMS cfg sJ k.1 k.2 (BW k.1).jp rfl).tag
        (SBHs2.prMS cfg sJ k.1 k.2 (BW k.1).jp rfl).S
      ∧ (∀ i, i < (oRC ((BW k.1).A.run G) acc pv sc (exS G) dfl).jo.2.slots.length
        → 1 ≤ (slotShape (BW k.1).jp.P i).2.2)
      ∧ ∃ (C : BlockCfg) (nttLog : ℕ) (E : FirstExpandOC Lq) (scJ : BlockSrc),
        (BW k.1).jp.srcEval acc.claims.a acc.claims.h (BW k.1).jp.P.logupSumClaim = some scJ
        ∧ fR scJ = firstBlockR lrV2 (liftH G) (cfg.pubAt sJ).tags (PSk k.1).G (PSk k.1).kOpen nttLog (PSk k.1).z
          (oRC ((BW k.1).A.run G) acc pv sc (exS G) dfl).src (E.expandH (liftH G))
        ∧ (BW k.1).jp.tags = (cfg.pubAt sJ).tags ∧ (BW k.1).jp.cfg = C
        ∧ (oRC ((BW k.1).A.run G) acc pv sc (exS G) dfl).jo.2.aRoot
          = (oRC ((BW k.1).A.run G) acc pv sc (exS G) dfl).aRoot
        ∧ (oRC ((BW k.1).A.run G) acc pv sc (exS G) dfl).jo.2.hRoot
          = (oRC ((BW k.1).A.run G) acc pv sc (exS G) dfl).hRoot
        ∧ acc.claims.a.map Block.ZClaim.value = (oRC ((BW k.1).A.run G) acc pv sc (exS G) dfl).va
        ∧ acc.claims.h.map Block.ZClaim.value ++ [Fp2.zero] = (oRC ((BW k.1).A.run G) acc pv sc (exS G) dfl).vh
        ∧ C.kOpen = (PSk k.1).kOpen ∧ C.later = (PSk k.1).Gg ∧ C.allowZero = (PSk k.1).zB
        ∧ (PSk k.1).wT = (oRC ((BW k.1).A.run G) acc pv sc (exS G) dfl).va.length
          + (oRC ((BW k.1).A.run G) acc pv sc (exS G) dfl).vh.length
        ∧ ∃ pk : Dig, (PSk k.1).key = some pk
          ∧ (blkTr cfg.domain (SBHs2.prMS cfg sJ k.1 k.2 (BW k.1).jp rfl) (liftH G) (PSk k.1)
            (oRC ((BW k.1).A.run G) acc pv sc (exS G) dfl)).counter = UInt64.ofNat (PSk k.1).cnt
          ∧ (∀ bytes, (oRC ((BW k.1).A.run G) acc pv sc (exS G) dfl).jo.1.2 = some bytes → ∀ fp tail,
              decodeTower C.later (E.expandH (liftH G) (oRC ((BW k.1).A.run G) acc pv sc (exS G) dfl).aRoot
                (oRC ((BW k.1).A.run G) acc pv sc (exS G) dfl).hRoot) bytes = some (fp, tail)
              → fp = (oRC ((BW k.1).A.run G) acc pv sc (exS G) dfl).rung)
          ∧ (PSk k.1).m2 = idxCnt (PSk k.1).G.a.checks (PSk k.1).G.a.checks
          ∧ (PSk k.1).wB = 1 + 2 * (oRC ((BW k.1).A.run G) acc pv sc (exS G) dfl).rung.cols.length
          ∧ W2GoodAS (cfg.pubAt sJ).tags h64 (PSk k.1).key cfg.domain { (BW k.1).jp with first := fR } (BW k.1).A U
            laterV2.w2.role laterV2.w2.codeLog laterV2.w2.rowVars laterV2.w2.rows laterV2.w2.lanes hL2
            (encLin (ptsK laterV2.w2.codeLog) (coefForm SBLs.hn2V)) e2 (rowBits laterV2.w2.rowVars)
            (ljCol laterV2.w2.width laterV2.w2.pads SBLs.hn2V) G
          ∧ (PSk k.1).G.a.role = .a ∧ (PSk k.1).G.h.role = .h
          ∧ (PSk k.1).G.a.rows + (PSk k.1).G.h.rows ≤ 2 ^ (PSk k.1).G.k
          ∧ (∀ it ∈ opItems 0 (Link.stpsOps (vSJ (SBHs2.prMS cfg sJ k.1 k.2 (BW k.1).jp rfl)
              (oRC ((BW k.1).A.run G) acc pv sc (exS G) dfl).jo
              ++ (bindAb (oRC ((BW k.1).A.run G) acc pv sc (exS G) dfl) ++ [.sq (PSk k.1).wT]))),
            NIt.Fits (fun _ => false) Lq (.std (PSk k.1).key it))
          ∧ (∃ hLT : (startMsg (ascii firstOpeningProfile)).length ≤ Lq,
            st (Wd.root (.inr (k, .first))) = (some (PSk k.1).kOpen, ⟨startMsg (ascii firstOpeningProfile), hLT⟩))
          ∧ (∀ tgt pt gens, TowVR lrV2 (liftH G) cfg.domain (SBHs2.prMS cfg sJ k.1 k.2 (BW k.1).jp rfl)
              (cfg.pubAt sJ).tags (PSk k.1) (oRC ((BW k.1).A.run G) acc pv sc (exS G) dfl) pk tgt pt gens →
            TowHd (liftH G) cfg.domain (SBHs2.prMS cfg sJ k.1 k.2 (BW k.1).jp rfl) (PSk k.1)
              (oRC ((BW k.1).A.run G) acc pv sc (exS G) dfl) pk (fun _ => false)
              (KsT cfg.key (cfg.pubAt sJ).blockKey) (offS (PSk k.1).kOpen (cInS cfg) (gOS cfg))
              (WfS (cInS cfg) (gOS cfg) 7 69 551 (rsLat laterV2)) (Wd.heads (.inr (k, .first)) (Ar.run G))
              tgt pt gens)
          ∧ ¬ EvFirstAHS (cfg.pubAt sJ).tags Lq h64 (absDigC (chainEncB (PSk k.1).key cfg.domain hs Lq hL))
            (PSk k.1).G.a.lanes (PSk k.1).G.h.lanes hLa hLh (BW k.1).A (fun o' => o'.2.aRoot)
            (fun o' => o'.2.hRoot)
            (firstVJS (cfg.pubAt sJ).tags Lq h64 C.later E (PSk k.1).G.a.checks (PSk k.1).G.a.lanes
              (PSk k.1).G.h.lanes hLa hLh (PSk k.1).G.a.codeLog (PSk k.1).G.h.codeLog) G := by
  -- the run conjuncts at the acceptance
  obtain ⟨sc', hms, hsc', hfS, hslot, hwT, pk, hpk, hctr, hdecR, hwB, -⟩ :=
    RDRc.runC_S Lq cfg sJ decOut (SBHs2.d0F b0) o0 Pr U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2 hL20 hL64
      (SBHs2.d0F_hd0 b0) h0 k.1 k.2 G (laterChainR lrV2) hs hL bga rs acc hw 69 pv dfl
  have hss : sc' = sc := Option.some.inj (hsc'.symm.trans hsc)
  subst hss
  -- the tower conjunct
  obtain ⟨pk', hpk', hTow⟩ := BatHgS.towHd_SXF Lq hL20 cfg hhf sJ decOut b0 o0 Pr U ev xJ hR RD rE QE XE4 Rm ioIn
    ioOut msX h64 hL2 e2 hL64 h0 hs hL G T k.1 k.2 nE kO nT dT dA dP bga rs acc hw sc' hsc pv dfl key
  have hpp : pk' = pk := Option.some.inj (hpk'.symm.trans hpk)
  subst hpp
  -- the static geometry
  obtain ⟨-, h76, hr36, huw, hup, hw64, hw2, hra, hrh, hrr, -, -⟩ :=
    BatSG.jSegS_geo cfg.key (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog (cntBS cfg k.1) 69 551
  obtain ⟨hcK, hcL, hcZ, hwT156⟩ :=
    BatSG.jSegS_cfg cfg.key (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog (cntBS cfg k.1) 69 551
  have hchk : (PSk k.1).G.a.checks = 275 :=
    (BatPin.gfS_nums (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog).2.2.1
  have hm2 : (PSk k.1).m2 = idxCnt (PSk k.1).G.a.checks (PSk k.1).G.a.checks := by
    rw [hchk, BatTwH.idx69]
    rfl
  have h156 : (towerClaims (BW k.1).jp.P acc).length = 156 :=
    BatSI.towerClaims_len_shield (laterChainR lrV2) cfg.key cfg.domain
      { (BW k.1).jp with first := fHS cfg sJ (liftH G) } (BatSI.b4SSw_srcEval Lq cfg sJ decOut (SBHs2.d0F b0) o0 Pr
        U ev xJ hR rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2 RD k.1) k.1 (hdrLenS cfg sJ k.1) G _ bga rs acc hw
  have htc : (towerClaims (BW k.1).jp.P acc).length ≤ (PSk k.1).wT := by
    rw [h156, hwT156]
  have hmask := SBHs2.prS_hPm cfg sJ k.1 k.2 (BW k.1).jp rfl
  have hW2' := (SBLs.b4SSw_hW2 Lq cfg sJ decOut (SBHs2.d0F b0) o0 Pr U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2
    e2 k.1 G).mp hW2
  have hTg := SBLs.b4SSw_hTgs Lq cfg sJ decOut (SBHs2.d0F b0) o0 Pr U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2
    e2 k.1
  have hTw : ∀ tgt pt gens, TowVR lrV2 (liftH G) cfg.domain (SBHs2.prMS cfg sJ k.1 k.2 (BW k.1).jp rfl)
      (cfg.pubAt sJ).tags (PSk k.1) (oRC ((BW k.1).A.run G) acc pv sc' (exS G) dfl) pk' tgt pt gens →
      TowHd (liftH G) cfg.domain (SBHs2.prMS cfg sJ k.1 k.2 (BW k.1).jp rfl) (PSk k.1)
        (oRC ((BW k.1).A.run G) acc pv sc' (exS G) dfl) pk' (fun _ => false)
        (KsT cfg.key (cfg.pubAt sJ).blockKey) (offS (PSk k.1).kOpen (cInS cfg) (gOS cfg))
        (WfS (cInS cfg) (gOS cfg) 7 69 551 (rsLat laterV2)) (Wd.heads (.inr (k, .first)) (Ar.run G))
        tgt pt gens := by
    intro tgt pt gens h
    rw [hhdF]
    exact hTow tgt pt gens h
  -- the fits conjunct, at the block instance with the acceptance's first rung
  have hAF : (RDJp.bi4F (BW k.1) (fHS cfg sJ (liftH G))).A.run G
      = fOutT o0 k.1 ((vOCS Lq cfg sJ decOut (SBHs2.d0F b0) o0 (Pr.run G)).run G) := by
    rw [RDJp.bi4F_A]
    exact SBLs.b4SSw_run Lq cfg sJ decOut (SBHs2.d0F b0) o0 Pr U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2
      k.1 G
  have hF := hfit1_G Lq cfg sJ decOut (SBHs2.d0F b0) o0 (RDJp.bi4F (BW k.1) (fHS cfg sJ (liftH G))) G hL20 hL64
    (SBHs2.d0F_hd0 b0) h0 k.1 k.2 (Pr.run G) hAF
    (RDJp.hP_SSwF Lq cfg sJ decOut (SBHs2.d0F b0) o0 Pr U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2 k.1
      (fHS cfg sJ (liftH G)))
    (RDJp.hsA_SSwF Lq cfg sJ decOut (SBHs2.d0F b0) o0 Pr U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2 k.1
      (fHS cfg sJ (liftH G)))
    (RDJp.hsH_SSwF Lq cfg sJ decOut (SBHs2.d0F b0) o0 Pr U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2 k.1
      (fHS cfg sJ (liftH G)))
    (RDJp.hsE_SSwF Lq cfg sJ decOut (SBHs2.d0F b0) o0 Pr U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2 k.1
      (fHS cfg sJ (liftH G)))
    (laterChainR lrV2) hs hL bga rs acc hw sc' pv (exS G) dfl (PSk k.1).key
  rw [RDJp.bi4F_A (BW k.1) (fHS cfg sJ (liftH G))] at hF
  have hfit : ∀ it ∈ opItems 0 (Link.stpsOps (vSJ (SBHs2.prMS cfg sJ k.1 k.2 (BW k.1).jp rfl)
        (oRC ((BW k.1).A.run G) acc pv sc' (exS G) dfl).jo
        ++ (bindAb (oRC ((BW k.1).A.run G) acc pv sc' (exS G) dfl) ++ [.sq (PSk k.1).wT]))),
      NIt.Fits (fun _ => false) Lq (.std (PSk k.1).key it) := by
    intro it hit
    rw [vSJ_prF cfg sJ (BW k.1) (fHS cfg sJ (liftH G)) k.1 k.2 rfl, oRC_jo, hwT156] at hit
    exact hF it hit
  exact ⟨fHS cfg sJ (liftH G), bga, rs, acc, (oRC_jo _ _ _ _ _ _).symm, hw, hms, hrA, hrH, h76, htc, hr36, huw, hup,
    hw64, hw2, hmask, hslot, jCfgV2 (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog, (cfg.pubAt sJ).nttLog,
    expS (L := Lq) (cfg.pubAt sJ).tags (blockFirstGeometry (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog), sc',
    hsc', hfS, hTg, jpCfg_S Lq cfg sJ decOut b0 o0 Pr U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2 k.1,
    oRC_aR _ _ _ _ _ _, oRC_hR _ _ _ _ _ _, oRC_va _ _ _ _ _ _, oRC_vh _ _ _ _ _ _, hcK, hcL, hcZ, hwT, pk', hpk,
    hctr, hdecR, hm2, hwB, hW2', hra, hrh, hrr,
    hfit, hrtF, hTw, hnE⟩

end AtS

/-! ## Non-vacuity -/

/-- S's first-rung value count (module header). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises n := n = (jSegS none zeroDig 0 0 69 551).wT
  honestAccepts n := n = 156 ∧ n ≠ 155

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨_, rfl, (BatSG.jSegS_cfg none zeroDig 0 0 69 551).2.2.2, by rw [(BatSG.jSegS_cfg none zeroDig 0 0 69 551).2.2.2]; decide⟩

end ZK60.Lib.SegmentRun.JRunSoundClosure.BatXIn
