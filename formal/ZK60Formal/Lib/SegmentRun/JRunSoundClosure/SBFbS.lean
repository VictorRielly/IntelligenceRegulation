/-
Profile J v2 (D109), lane J7b, the block facts provider (`SBKlP.BlkFactsSG`), item 5 (part c, at S): **the first
rung's values `LaterFirstVals` at the block**, at the block claim reader on the window log, pinned to the record's
tower values.

* **`towStps_hd`**, **`tw_tr`** (generic): the tower steps' first operation is the parent's absorb; the transcript
  after `Z ++ bindAb o` is the one after `Z` and `bindOps` at `o`'s roots and values;
* **`firstB_S`** (at S, every `Pr`): on the provider's inputs and `SBPnK.pinB_recK`'s outputs (`pk`, the replay at
  `cxJ .. pk` with draws `ws`, the draws' `drawFields` form, the record's `TowVR` triple `tgt pt gens` and the
  record), for every header `hdr` whose position `0` absorbs `cxJ .. pk`, every `θ` and every read messages `m0 w2
  mb`: a `LaterFirstVals` at every reader `J0` of the first geometry's shape, at the claim reader `SBRdB.blockTs` on
  the window log `(A.runLog H).2 ++ Rl` (the reader fact `SBRtS.readB_S`), whose `ε` transcript is the record's
  (`firstStartT` at `cxJ .. pk` and `tgt`), whose fold rounds, positions' transcript, `ptarget = pt`, `gens = gens`,
  `t5 = blockT3 .. t3 pt gens`, label, zero policy, statement `(hdr, θ)` and messages are named (`SBFvB.lfv_fbR`,
  then determinism against `TowVR`, as `SBLc.lcfC`).

Premises: the provider's (trace, acceptance, source, window guards), the forest's
roots and key pins, `pinB_recK`'s outputs, the reader's public shape equalities (`hkr ht hh`), and the header's first
absorb. None carries a conclusion. No probability bound; the constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `SBRtS`'s.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBRtS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBPnK
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBFvB
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option quotPrecheck false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SBFbS

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.ProtocolClassify
open ZK60.J ZK60.J.Blk ZK60.J.Run
open ZK60.Lib ZK60.Lib.SegmentRun ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Circuit (GF)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2 laterChainR firstBlockR)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.InstalledReceiptLaw (JFrames)
open ZK60.B6b.TowerExec (BlockCfg FirstBlock Role BlockSrc FirstRungP NIt NItB keyBytes drawFields)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.RunShape.ShieldU1 (ShieldU1Run)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBVer (JAccWG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBInst (jpS fOutT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHBr (vOCS hdrLenS fHS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.D4R (JcRD)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBLs (b4SSw)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RDRc (oRC expS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RDRn (cntBS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatSI (jSegS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RDSe2 (vOCSE2 vOCSE2_run)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWPassE (vOCSE_run)
open ZK60.Lib.SegmentRun.JHonest.TowerBackend (blockFirstGeometry)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWTwB (rsLat)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWSdP (cInS gOS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt (liftF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatHdS (eBS sHdBS a₁S opBk)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatTk (nBtS opBt)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSWf (WfS offS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermPrim (jcBindBlockOC jcDrawFieldsOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermPos (bindOps)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BlkRep (jcPreOps)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (pDS)
open ZK60.Lib.SegmentRun.JTowerSound.LaterKWin (toTFK)
open ZK60.Lib.SegmentRun.JTower (JHd bindAb i0J xOfJP clJC SxJ keyE)
open ZK60.Lib.SegmentRun.JTowerSound.FirstJ (jfJ)
open ZK60.Lib.SegmentRun.JTowerSound.BatChainJ (bdTh)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBHdrJ (towAb1 towAb2)

open ZK60.Lib.SegmentRun.JRunSoundClosure.SharpFS (NoCollL)
open ZK60.Lib.SegmentRun.JTowerSound.FirstCtOrd (guessTgtJ)
open ZK60.Lib.SegmentRun.JTowerSound.FirstCtRd (absAtR)
open ZK60.Lib.SegmentRun.JHonest.BlockSources (mapShieldClaims)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatGtS (TrGS)
open ZK60.B6b.TowerExec (claimBatch)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermPrim (jcContextOC)

open ZK60.B6b.TowerExec (firstStartT firstT0 blockT3 foldRounds Batch LaterTail bindBlock)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (firstBlockReplayR oldColsR replayR)
open ZK60.Lib.SegmentRun.JTowerSound.LaterEvW (LaterFirstVals)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatTwA (towStps towPre)
open ZK60.Lib.SegmentRun.JTower (JSegP)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatTwJ (cxJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatST (TowVR)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RDRc (oRC expS)
open ZK60.Lib.SegmentRun.JHonest.TowerBackend (blockFirstGeometry)

/-! ## 1. Generic -/

section Gen

/-- **The tower steps' first operation is the parent's absorb.** -/
theorem towStps_hd (P : JSegP) (o : JHd) (cx : Dig) (tgt pt : Fp2) (gens : List (ℕ × Fp2 × Fp2)) :
    ∃ rest, Link.stpsOps (towStps P o cx tgt pt gens) = .absorb (ascii "b6b-native-rung-parent") cx.toList :: rest := by
  refine ⟨Link.stpsOps (towStps P o cx tgt pt gens).tail, ?_⟩
  have h : towStps P o cx tgt pt gens
      = .ab (ascii "b6b-native-rung-parent") cx.toList :: (towStps P o cx tgt pt gens).tail := by
    unfold towStps towPre
    rfl
  conv_lhs => rw [h]
  rw [Link.stpsOps_cons]
  rfl

/-- **The transcript after `Z ++ bindAb o`** is the one after `Z`, then `bindOps` at `o`'s roots and values. -/
theorem tw_tr (H : HIn → Dig) (t : Tr) (Z : List Link.Stp) (o : JHd) :
    runOps H t (Link.stpsOps (Z ++ bindAb o)) = runOps H (runOps H t (Link.stpsOps Z)) (bindOps o.aRoot o.hRoot o.va o.vh) := by
  rw [Link.stpsOps_append, runOps_append]
  rfl

end Gen

/-! ## 2. At S -/

section AtS

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) {R : ClassifyRunPublicP shieldS0}
  (cfg : JDeployedConfigS Hdr PB Θ R)
  (hhf : ∀ s : ClsStmt Hdr, 64 + ((cfg.hw s.hdr).shape.length + (cfg.hw s.hdr).params.length
    + (cfg.hw s.hdr).chunk.length + 84) ≤ Lq)
  (sJ : ClsStmt Hdr)
  (decOut : ClsStmt Hdr → List UInt8 → Dig → Dig → OC (QB Lq) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
variable (b0 : BlockSrc) (o0 : JOut) (Pr : OC (QB Lq) Dig (ClsStmt Hdr × JFrames))
  {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (ev : (ℕ → K) → ℕ → ℕ → List K → K)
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

/-- S's step rule at the PIN. -/
local notation "WS" => WfS (cInS cfg) (gOS cfg) 7 69 551 (rsLat laterV2)

/-- S's first-rung expansion at the oracle. -/
local notation "exS" G:max => (expS (L := Lq) (cfg.pubAt sJ).tags
  (blockFirstGeometry (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog)).expandH (liftH G)

include hL20 hhf in
/-- **THE FIRST RUNG'S VALUES AT THE BLOCK, AT S** (module header). -/
theorem firstB_S (hU : U ^ 2 = algebraMap GF K 7) (hL64 : Lq < 2 ^ 64) (h0 : o0.1.1 = [])
    (hs : decodeLink (startMsg cfg.domain) = none)
    (hL : (startMsg cfg.domain).length ≤ Lq) (H : QB Lq → Dig) (T : TrGS Lq hL20 cfg sJ Pr H) (k : Fin blocks)
    (nE : ℕ) (kT : Dig) (nT : ℕ) (dT dA dP : List UInt8)
    (bga : Fp2 × Fp2 × Fp2) (rs : List SlotRec) (acc : Acc)
    (hw : JAccWG (laterChainR lrV2) cfg.key cfg.domain { (BW k.1).jp with first := fHS cfg sJ (liftH H) } k.1
      (hdrLenS cfg sJ k.1) H ((BW k.1).A.run H) bga rs acc)
    (sc : BlockSrc) (hsc : (BW k.1).jp.srcEval acc.claims.a acc.claims.h (BW k.1).jp.P.logupSumClaim = some sc)
    (pv : Dig × Dig × Dig) (dfl : FirstRungP) (b2 : Batch)
    (kR : Dig) (hkey : cfg.key = some kR)
    {ι : Type} (Ks : Option Dig → Prop) [DecidablePred Ks] (hkB : Ks (some (cfg.pubAt sJ).blockKey))
    (hkR : Ks (some kR)) (st : ι → QB Lq)
    (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none) (cR cA cP : ι)
    (hcR : st cR = (some kR, ⟨startMsg cfg.domain, hL⟩))
    (hLP : (startMsg (ascii "b6b-native-tower-plan")).length ≤ Lq)
    (hcP : st cP = (some (cfg.pubAt sJ).blockKey, ⟨startMsg (ascii "b6b-native-tower-plan"), hLP⟩))
    (hLA : (startMsg (ascii "b6b-source-bat-outer-anchor")).length ≤ Lq)
    (hcA : st cA = (some (cfg.pubAt sJ).blockKey, ⟨startMsg (ascii "b6b-source-bat-outer-anchor"), hLA⟩))
    -- `pinB_recK`'s outputs
    (pk : Dig) (tgt pt : Fp2) (gens : List (ℕ × Fp2 × Fp2)) (ws : List Fp2) (tb : Tr)
    (hacc : firstBlockReplayR lrV2 (liftH H) (cfg.pubAt sJ).tags (PSk k.1).G (PSk k.1).kOpen (cfg.pubAt sJ).nttLog
      (PSk k.1).z (oRC ((BW k.1).A.run H) acc pv sc (exS H) dfl).src
      (cxJ (liftH H) cfg.domain (SBHs2.prMS cfg sJ k.1 k.2 (BW k.1).jp rfl) (PSk k.1)
        (oRC ((BW k.1).A.run H) acc pv sc (exS H) dfl) pk)
      ws (oRC ((BW k.1).A.run H) acc pv sc (exS H) dfl).aRoot (oRC ((BW k.1).A.run H) acc pv sc (exS H) dfl).hRoot
      (oRC ((BW k.1).A.run H) acc pv sc (exS H) dfl).rung = some b2)
    (hdw : drawFields (liftH H) (runOps (liftH H) (runOps (liftH H) (Tr.newKeyed (liftH H) cfg.domain cfg.key)
        (Link.stpsOps (vSJ (SBHs2.prMS cfg sJ k.1 k.2 (BW k.1).jp rfl) ((BW k.1).A.run H))))
        (bindOps ((BW k.1).A.run H).2.aRoot ((BW k.1).A.run H).2.hRoot (acc.claims.a.map Block.ZClaim.value)
          (acc.claims.h.map Block.ZClaim.value ++ [Fp2.zero])))
        ((acc.claims.a.map Block.ZClaim.value).length + (acc.claims.h.map Block.ZClaim.value ++ [Fp2.zero]).length)
        true = some (ws, tb))
    (hT : TowVR lrV2 (liftH H) cfg.domain (SBHs2.prMS cfg sJ k.1 k.2 (BW k.1).jp rfl) (cfg.pubAt sJ).tags (PSk k.1)
      (oRC ((BW k.1).A.run H) acc pv sc (exS H) dfl) pk tgt pt gens)
    (restZ : List Op)
    (hrecZ : ((vOCSE2 cfg Lq sJ decOut (SBHs2.d0F b0) o0 nE kT nT dT dA dP (Pr.run H)).run H).2.getD k.1 []
      = Link.stpsOps (towStps (PSk k.1) (oRC ((BW k.1).A.run H) acc pv sc (exS H) dfl)
          (cxJ (liftH H) cfg.domain (SBHs2.prMS cfg sJ k.1 k.2 (BW k.1).jp rfl) (PSk k.1)
            (oRC ((BW k.1).A.run H) acc pv sc (exS H) dfl) pk) tgt pt gens) ++ restZ)
    -- the window guards
    (Rl : List (QB Lq × Dig))
    (hng : ¬ FreshHitQ (guessTgtJ (fun _ => false) Ks st hinj hst) (((BW k.1).A.runLog H).2 ++ Rl))
    (hnc : NoCollL (((BW k.1).A.runLog H).2 ++ Rl))
    -- the block rung's reader on the run chain
    (hn : 0 < (PSk k.1).G.a.width)
    (hnQ : (PSk k.1).G.a.checks ≤ ZK60.Lib.SegmentRun.JTower.idxCnt (PSk k.1).G.a.checks (PSk k.1).G.a.checks * 4)
    (mw e kr B a₂ : ℕ) (kk : Option Dig) (labA labH : List UInt8)
    (datB : List (QB Lq × Dig) → SxJ →
      ZK60.B6b.BindData K (Fin (2 ^ (PSk k.1).G.a.codeLog)) (Fin ((PSk k.1).G.a.width + (PSk k.1).G.a.pads))
        (Fin (PSk k.1).wT) kr)
    (uB : List (QB Lq × Dig) → SxJ → Fin (2 ^ (PSk k.1).G.a.codeLog) → K)
    (gYP : List (QB Lq × Dig) → List UInt8 → ℕ → K)
    -- the first rung's reader in the later chain
    {μ₀ ν₀ M₁ M₂ Q₀ : Type} [Fintype μ₀]
    (J0 : ZK60.Lib.SegmentRun.JTower.JFirst K μ₀ ν₀ (Fin (PSk k.1).wT) M₁ M₂ (List (TItem × Dig)) Q₀)
    (hkr : J0.kr = (PSk k.1).G.k) (ht : J0.t = (PSk k.1).G.a.checks) (hh : 2 ^ J0.h = (PSk k.1).G.a.domain)
    (hdr : List (TItem × Dig)) (θ : Fin (PSk k.1).wT → K) (lbl : List UInt8) (d : Dig)
    (hh0 : hdr[0]? = some (TItem.absorb lbl (cxJ (liftH H) cfg.domain (SBHs2.prMS cfg sJ k.1 k.2 (BW k.1).jp rfl)
      (PSk k.1) (oRC ((BW k.1).A.run H) acc pv sc (exS H) dfl) pk).toList, d))
    (m0 w2 mb : List UInt8) :
    ∃ fv : LaterFirstVals J0 (cfg.pubAt sJ).nttLog (PSk k.1).G.a (PSk k.1).G.uWords
        (SBRdB.blockTs U hbij
          (jfJ U hbij (PSk k.1).G.a hn hnQ mw e kr B (PSk k.1).wT WS (a₁S cfg sJ k.1) a₂ kk
            (xOfJP (PSk k.1).key labA labH (BW k.1).hdrLen ((BW k.1).hdrLen + 10)
              (clJC (L := Lq) (SBHs2.prMS cfg sJ k.1 k.2 (BW k.1).jp rfl) (PSk k.1).key cfg.domain
                (offS (cfg.pubAt sJ).blockKey (cInS cfg) (gOS cfg)) (BW k.1).hdrLen)) datB uB gYP)
          (forestJ (fun _ => false) Ks Lq st hinj hst)
          (toTFK (fun _ => false) Ks Lq (offS (cfg.pubAt sJ).blockKey (cInS cfg) (gOS cfg))) (BW k.1).A
          (cfg.pubAt sJ).blockKey 40989 (BW k.1).jp.P (PSk k.1).G.k (PSk k.1).G.a.width true
          (((BW k.1).A.runLog H).2 ++ Rl))
        (PSk k.1).G.w2 Lq b2 H,
      fv.T = firstStartT (liftH H) (PSk k.1).G (firstT0 (liftH H) (PSk k.1).kOpen (PSk k.1).G
          (cxJ (liftH H) cfg.domain (SBHs2.prMS cfg sJ k.1 k.2 (BW k.1).jp rfl) (PSk k.1)
            (oRC ((BW k.1).A.run H) acc pv sc (exS H) dfl) pk))
          (oRC ((BW k.1).A.run H) acc pv sc (exS H) dfl).aRoot (oRC ((BW k.1).A.run H) acc pv sc (exS H) dfl).hRoot
          tgt (oRC ((BW k.1).A.run H) acc pv sc (exS H) dfl).rung.fold.maskSum
      ∧ fv.rounds = (oRC ((BW k.1).A.run H) acc pv sc (exS H) dfl).rung.fold.rounds
      ∧ fv.x0 = (oRC ((BW k.1).A.run H) acc pv sc (exS H) dfl).rung.fold.maskSum.add (fv.eps.mul tgt)
      ∧ fv.tw = fv.t2.absorb (liftH H) (ascii "b6b-bind-w2-before-old-positions")
          (oRC ((BW k.1).A.run H) acc pv sc (exS H) dfl).rung.w2Root.toList
      ∧ fv.ptarget = pt ∧ fv.gens = gens
      ∧ fv.t5 = blockT3 (liftH H) fv.t3 pt gens
      ∧ fv.label = ascii "b6b-w2-bat-weights"
      ∧ fv.z = true
      ∧ fv.xθ = (hdr, θ) ∧ fv.m0 = m0 ∧ fv.w2 = w2 ∧ fv.mb = mb := by
  -- the record starts with the tower parent's absorb
  obtain ⟨restT, hhd⟩ := towStps_hd (PSk k.1) (oRC ((BW k.1).A.run H) acc pv sc (exS H) dfl)
    (cxJ (liftH H) cfg.domain (SBHs2.prMS cfg sJ k.1 k.2 (BW k.1).jp rfl) (PSk k.1)
      (oRC ((BW k.1).A.run H) acc pv sc (exS H) dfl) pk) tgt pt gens
  have hrec := hrecZ.trans (by rw [hhd]; rfl :
    Link.stpsOps (towStps (PSk k.1) (oRC ((BW k.1).A.run H) acc pv sc (exS H) dfl)
      (cxJ (liftH H) cfg.domain (SBHs2.prMS cfg sJ k.1 k.2 (BW k.1).jp rfl) (PSk k.1)
        (oRC ((BW k.1).A.run H) acc pv sc (exS H) dfl) pk) tgt pt gens) ++ restZ
      = .absorb (ascii "b6b-native-rung-parent") (cxJ (liftH H) cfg.domain (SBHs2.prMS cfg sJ k.1 k.2 (BW k.1).jp rfl)
        (PSk k.1) (oRC ((BW k.1).A.run H) acc pv sc (exS H) dfl) pk).toList :: (restT ++ restZ))
  -- the reader fact
  have hR' := SBRtS.readB_S Lq hL20 cfg hhf sJ decOut b0 o0 Pr U hbij ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2
    e2 hU hL64 h0 hs hL H T k nE kT nT dT dA dP bga rs acc hw sc hsc kR hkey Ks hkB hkR st hinj hst cR cA cP hcR hLP
    hcP hLA hcA _ _ hrec ws tb hdw Rl hng hnc hn hnQ mw e kr B a₂ kk labA labH datB uB gYP hdr θ lbl d hh0
  -- the first rung's values
  have hgeo := BatSG.jSegS_geo cfg.key (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog (cntBS cfg k.1) 69 551
  obtain ⟨tgt', fv, hcb', eT, er, ex0, etw, -, hpl, et5, hlab, hz, exθ, em0, ew2, emb⟩ :=
    SBFvB.lfv_fbR J0 (PSk k.1).G hkr ht hh hgeo.2.2.2.2.2.2.1 H lrV2 (cfg.pubAt sJ).tags (PSk k.1).kOpen
      (cfg.pubAt sJ).nttLog (PSk k.1).z (oRC ((BW k.1).A.run H) acc pv sc (exS H) dfl).src _ ws _ _ _ b2 hacc _ (hdr, θ)
      hR' m0 w2 mb
  refine ⟨fv, ?_⟩
  -- the record's draws are the provider's
  obtain ⟨ws', tb', ts', eps', t2', point', t3', c'', pos', t4', hdf', hcb'', hch', hfl', hpos', hold'⟩ := hT
  rw [tw_tr (liftH H) _ _ (oRC ((BW k.1).A.run H) acc pv sc (exS H) dfl)] at hdf'
  have hcnt := BatSG.bat_len_shield (laterChainR lrV2) cfg.key cfg.domain
    { (BW k.1).jp with first := fHS cfg sJ (liftH H) } (BatSI.b4SSw_srcEval Lq cfg sJ decOut (SBHs2.d0F b0) o0 Pr
      U ev xJ hR rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2 RD k.1) k.1 (hdrLenS cfg sJ k.1) H _ bga rs acc hw
  have hdw' := hdw
  rw [hcnt] at hdw'
  have hwe : (ws', tb') = (ws, tb) := Option.some.inj (hdf'.symm.trans hdw')
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hwe
  have htg : tgt' = tgt := (Prod.mk.inj (Option.some.inj (hcb'.symm.trans hcb''))).1
  subst htg
  -- determinism of the first rung's draws (as `SBLc.lcfC`)
  have he : (fv.eps, fv.t1) = (eps', t2') := by
    have h := fv.heps
    rw [eT] at h
    exact h.symm.trans hch'
  obtain ⟨q1, q2⟩ := Prod.mk.inj he
  have hf : (fv.point, fv.ptarget, fv.t2, fv.c') = (point', pt, t3', c'') := by
    have h := fv.hfr
    rw [er, ex0, q1, q2] at h
    exact Option.some.inj (h.symm.trans hfl')
  simp only [Prod.mk.injEq] at hf
  obtain ⟨f1, f2, f3, -⟩ := hf
  have hp : (fv.pos, fv.t3) = (pos', t4') := by
    have h := fv.hpos
    rw [etw, ht, hh, f3] at h
    exact Option.some.inj (h.symm.trans hpos')
  obtain ⟨p1, -⟩ := Prod.mk.inj hp
  have hg : fv.gens = gens := by
    rw [f1, p1] at hpl
    exact Option.some.inj (hpl.symm.trans hold')
  exact ⟨eT, er, ex0, etw, f2, hg, by rw [et5, f2, hg], hlab, hz, exθ, em0, ew2, emb⟩

end AtS

/-! ## Non-vacuity -/

/-- `SBRtS`'s. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := SBRtS.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := SBRtS.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.SBFbS
