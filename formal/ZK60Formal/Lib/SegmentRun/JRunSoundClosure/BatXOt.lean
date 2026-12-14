/-
D108, the S bundle's window system (the J7 instance lane), `hBatX` part 2: **`FstBatS`'s outer conjuncts at S at the
final pass `vOCSE2`**, for every prover `Pr` (so for every adversary `A`, at `Pr := aProj s0 A`).

* **`hdBS_items_le`** (generic): the bind window's heads `BatSZ.hdBS … n` carry at most `n` items;
* **`items_ge_nHeads`** (generic): heads whose values are `nHeads` of a fitting whole-step parse `ss` followed by any
  heads carry at least `|stpsOps ss|` items;
* **`pin_wdB`** (generic): block `k`'s kind-`j` window of the bundle's family `HdisJ.wdB gS gB hi` reads `gB k j`
  (the window pins `hhdF`, `hhdB`, `hrtF`, `hrtB` below are then `rfl` at `gB k j := WdTwJ.wK2 ..`, with the roots
  `ForestJT.stT_tower` / `stT_run`; `hwin` is `CBFor2.chsW_hwin`);
* **`FstMsg`**: `FstBatS`'s two message conjuncts (the parent message's trace-back chains and the parent message
  `m0`), verbatim, as one proposition;
* **`opBk_vOCSE2`**: block `k`'s recorded operations at the final pass are `vOCS`'s (`vOCSE2_run`, `vOCSE_run`;
  `outE` keeps the per-block operations);
* **`fstIn_S2`**: `BatXIn.fstIn_S` restated with the run header `o` fixed OUTSIDE the acceptance existential (in
  `fstIn_S` the existential's `acc` also binds the `acc` of `o := oRC .. acc ..`, so its conclusion is not
  `FstBatS`'s tail at a fixed `o`); same proof, witness the given acceptance;
* **`fstBatS_S`**: `FstBatS` at S's objects (block instances `b4SSw ..`, `PSk k` at the PIN `m2 = 69`, `wB = 551`,
  the run header `o := oRC ..`, `a₁ := a₁S k`, `aT := 10`, `a₃ := a₃S (PSk k)`, the final pass's run `Ar` with
  `hAr : Ar.run G = (vOCSE2 ..).run G`), from `fstIn_S2` (every conjunct from the acceptance existential on),
  `RDFz.fstHdr_SA` (`i0J`, the bind heads at `Z`), `RDRc.runC_S` (`n2J`), the window pins `hhdF`, `hhdB`, `hrtF`,
  `hrtB`, `hwin`, the fuel bound `hfB`, and `FstMsg`.

Named premises: run facts (`hw`, `hW2`, `hsc`, `T`, `hAr`), public choices, the window pins (facts of S's window
system, `rfl` at the pinned family), the fuel bound `hfB` (public constants), and `hMsg : FstMsg …`, which is the
OPEN remaining part of `hBatX` (two conjuncts of the conclusion `FstBatS`; to be discharged before the READY post).
No probability bound; the constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): S's first window end `a₃S (jSegS ..) = 647` at the PIN; failure control:
not `646`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatXIn
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.CBFor2
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.HdisJ
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option quotPrecheck false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.BatXOt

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

/-! ## 1. Generic item counts -/

section Gen

variable (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] (L : ℕ)
  (off : Option Dig → UInt64) (W : UInt64 → ℕ) (hW : ∀ c, 0 < W c) (hW64 : ∀ c, W c ≤ 2 ^ 64)

/-- **The bind window's heads carry at most `n` items** (module header). -/
theorem hdBS_items_le (key : Option Dig) (hk : Ks key) {α : Type} (opB : α → List Op) (sHdB e n : ℕ) (a : α) :
    ((hdBS R Ks L W hW hW64 off key hk opB sHdB e n a).flatMap (stepsF R Ks L off W hW hW64).items).length ≤ n := by
  by_cases h : GdBS R Ks L W hW hW64 off key hk opB sHdB e n a
  · rw [BatSZ.hdBS_pos R Ks L W hW hW64 off key hk opB sHdB e n a h]
    exact h.2
  · rw [BatSZ.hdBS_neg R Ks L W hW hW64 off key hk opB sHdB e n a h]
    exact Nat.zero_le _

/-- **Heads starting with `nHeads` of a fitting whole-step parse carry at least its operations' count of items.** -/
theorem items_ge_nHeads (key : Option Dig) (hF : List (ItF R Ks L)) (ss : List Link.Stp) (rB : List (NItB R L))
    (ops : List Op) (hops : Link.stpsOps ss = ops)
    (hFv : hF.map Subtype.val = nHeads R L key 0 ss ++ rB)
    (hok : Link.StpOK (fun c => W (c + off key)) 0 ss)
    (hfit : ∀ it ∈ opItems 0 ops, NIt.Fits R L (.std key it)) :
    ops.length ≤ (hF.flatMap (stepsF R Ks L off W hW hW64).items).length := by
  subst hops
  have h1 := congrArg List.length (WinSt.flatMap_stepsF_val R Ks L off W hW hW64 hF)
  rw [List.length_map] at h1
  rw [h1, hFv, List.flatMap_append, List.length_append, len_nHeads R L off W hW hW64 key 0 ss hok hfit]
  exact Nat.le_add_right _ _

end Gen

/-! ## 1b. The window pins at the bundle's family -/

section Pin

variable {ι It Q D α : Type} (gS : CBStW.JStW4 → Wins Unit ι It Q D α)
  (gB : Fin blocks → CBBind.JBW8 → Wins Unit ι It Q D α) (hi : ℕ → ℕ)

/-- **The window pins `hhdF` / `hhdB` / `hrtF` / `hrtB` at the bundle's family `HdisJ.wdB gS gB hi`**: block `k`'s
kind-`j` window reads the block component `gB k j` (at `gB k j := WdTwJ.wK2 c .. hd`, as `BatTwS.gTS` pins the
`.first` and `.bind` kinds, its heads are `hd` and its root `c`, both `rfl`). -/
theorem pin_wdB (k : Fin blocks) (j : CBBind.JBW8) (w0 : Wins Unit ι It Q D α) (hg : gB k j = w0) :
    (HdisJ.wdB gS gB hi).heads (.inr (k, j)) = w0.heads () ∧ (HdisJ.wdB gS gB hi).root (.inr (k, j)) = w0.root () := by
  subst hg
  exact ⟨rfl, rfl⟩

end Pin

/-! ## 2. The message conjuncts, as one proposition -/

section Msg

variable (Ks : Option Dig → Prop) [DecidablePred Ks] {L : ℕ} (off : Option Dig → UInt64) {ι : Type}
  (st : ι → QB L) (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none)
  (Wf : UInt64 → ℕ) (hW : ∀ k, 0 < Wf k) (hW64 : ∀ k, Wf k ≤ 2 ^ 64)

/-- **`FstBatS`'s two message conjuncts** (verbatim): every parent message of the `.first` window's first `aT`
entries traces back through a plan chain and an anchor chain to the bind window's chain digest; a parent message
exists. -/
def FstMsg {α : Type} (Wd : Wins JWin5 ι (ItF (fun _ => false) Ks L) (QB L) Dig α) (wB : JWin5) (k : Fin blocks)
    (Ar : OC (QB L) Dig α) (chs : α → List (ι × List (ItF (fun _ => false) Ks L))) (iP iA f aT : ℕ)
    (lbl : List UInt8) (G : QB L → Dig) : Prop :=
  (∀ m, ctMsg lbl ((((ChainEncF.toEnc (forestJ (fun _ => false) Ks L st hinj hst) (Wd.root (.inr (k, .first)))).chainFrom
        G [] ((Wd.heads (.inr (k, .first)) (Ar.run G)).flatMap (stepsF (fun _ => false) Ks L off Wf hW hW64).items)).map
        (toTE (toTFK (fun _ => false) Ks L off))).take aT) = some m →
      ∃ (cp ca : ι) (τp τa : List (ItF (fun _ => false) Ks L × Dig)) (qsp qsa : List (QB L)),
        (ChainEncF.toEnc (forestJ (fun _ => false) Ks L st hinj hst) cp).Chain G τp qsp
        ∧ (ChainEncF.toEnc (forestJ (fun _ => false) Ks L st hinj hst) ca).Chain G τa qsa
        ∧ (∀ y ∈ qsp, y ∈ ((runF (forestJ (fun _ => false) Ks L st hinj hst)
            (stepsF (fun _ => false) Ks L off Wf hW hW64) Ar chs).runLog G).2.map Prod.fst)
        ∧ (∀ y ∈ qsa, y ∈ ((runF (forestJ (fun _ => false) Ks L st hinj hst)
            (stepsF (fun _ => false) Ks L off Wf hW hW64) Ar chs).runLog G).2.map Prod.fst)
        ∧ absAtR (τp.map (toTE (toTFK (fun _ => false) Ks L off))) iP
          = some ((ChainEncF.toEnc (forestJ (fun _ => false) Ks L st hinj hst) ca).lastD G τa)
        ∧ absAtR (τa.map (toTE (toTFK (fun _ => false) Ks L off))) iA
          = some ((ChainEncF.toEnc (forestJ (fun _ => false) Ks L st hinj hst) (Wd.root wB)).lastD G
            ((ChainEncF.toEnc (forestJ (fun _ => false) Ks L st hinj hst) (Wd.root wB)).chainFrom G []
              ((Wd.heads wB (Ar.run G)).flatMap (stepsF (fun _ => false) Ks L off Wf hW hW64).items)))
        ∧ digOf? m = some ((ChainEncF.toEnc (forestJ (fun _ => false) Ks L st hinj hst) cp).lastD G τp)
        ∧ τp.length + 1 ≤ f ∧ τa.length + 1 ≤ f)
  ∧ (∃ m0, ctMsg lbl ((((ChainEncF.toEnc (forestJ (fun _ => false) Ks L st hinj hst)
        (Wd.root (.inr (k, .first)))).chainFrom G []
        ((Wd.heads (.inr (k, .first)) (Ar.run G)).flatMap (stepsF (fun _ => false) Ks L off Wf hW hW64).items)).map
        (toTE (toTFK (fun _ => false) Ks L off))).take aT) = some m0)

end Msg

/-! ## 3. At S at the final pass -/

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

/-- **Block `k`'s recorded operations at the final pass are `vOCS`'s** (module header). -/
theorem opBk_vOCSE2 (d0 : BlockSrc × List Fp2 × List Fp2) (nE : ℕ) (kO : Dig) (nT : ℕ) (dT dA dP : List UInt8)
    (b : ClsStmt Hdr × JFrames) (G : QB Lq → Dig) (k : Fin blocks) :
    opBk k ((vOCSE2 cfg Lq sJ decOut d0 o0 nE kO nT dT dA dP b).run G)
      = ((vOCS Lq cfg sJ decOut d0 o0 b).run G).1.2.1.getD k.1 [] := by
  unfold opBk
  rw [RDSe2.vOCSE2_run, SWPassE.vOCSE_run]
  rfl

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
/-- **`BatXIn.fstIn_S` with the run header `o` OUTSIDE the acceptance existential** (module header): at the run
header `o := oRC ..` of an accepted block,
every conjunct of `FstBatS` after `P.G.a.width = shieldA.width`. -/
theorem fstIn_S2 (hL64 : Lq < 2 ^ 64) (h0 : o0.1.1 = [])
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
    ∃ (fR : BlockSrc → FirstBlock FirstRungP) (bga : Fp2 × Fp2 × Fp2) (rs : List SlotRec) (acc' : Acc),
      (BW k.1).A.run G = (oRC ((BW k.1).A.run G) acc pv sc (exS G) dfl).jo
      ∧ JAccWG (laterChainR lrV2) (PSk k.1).key cfg.domain { (BW k.1).jp with first := fR } k.1 (BW k.1).hdrLen G
        (oRC ((BW k.1).A.run G) acc pv sc (exS G) dfl).jo bga rs acc'
      ∧ BlockSources.mapShieldClaims acc'.claims.a acc'.claims.h (BW k.1).jp.P.logupSumClaim
        = some (oRC ((BW k.1).A.run G) acc pv sc (exS G) dfl).src
      ∧ 2502 ≤ rA ∧ 2604 ≤ rH ∧ 76 ≤ 2 ^ (PSk k.1).G.k
      ∧ (towerClaims (BW k.1).jp.P acc').length ≤ (PSk k.1).wT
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
        (BW k.1).jp.srcEval acc'.claims.a acc'.claims.h (BW k.1).jp.P.logupSumClaim = some scJ
        ∧ fR scJ = firstBlockR lrV2 (liftH G) (cfg.pubAt sJ).tags (PSk k.1).G (PSk k.1).kOpen nttLog (PSk k.1).z
          (oRC ((BW k.1).A.run G) acc pv sc (exS G) dfl).src (E.expandH (liftH G))
        ∧ (BW k.1).jp.tags = (cfg.pubAt sJ).tags ∧ (BW k.1).jp.cfg = C
        ∧ (oRC ((BW k.1).A.run G) acc pv sc (exS G) dfl).jo.2.aRoot
          = (oRC ((BW k.1).A.run G) acc pv sc (exS G) dfl).aRoot
        ∧ (oRC ((BW k.1).A.run G) acc pv sc (exS G) dfl).jo.2.hRoot
          = (oRC ((BW k.1).A.run G) acc pv sc (exS G) dfl).hRoot
        ∧ acc'.claims.a.map Block.ZClaim.value = (oRC ((BW k.1).A.run G) acc pv sc (exS G) dfl).va
        ∧ acc'.claims.h.map Block.ZClaim.value ++ [Fp2.zero] = (oRC ((BW k.1).A.run G) acc pv sc (exS G) dfl).vh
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
  have hF := BatXIn.hfit1_G Lq cfg sJ decOut (SBHs2.d0F b0) o0 (RDJp.bi4F (BW k.1) (fHS cfg sJ (liftH G))) G hL20 hL64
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
    rw [BatXIn.vSJ_prF cfg sJ (BW k.1) (fHS cfg sJ (liftH G)) k.1 k.2 rfl, BatXIn.oRC_jo, hwT156] at hit
    exact hF it hit
  exact ⟨fHS cfg sJ (liftH G), bga, rs, acc, (BatXIn.oRC_jo _ _ _ _ _ _).symm, hw, hms, hrA, hrH, h76, htc, hr36, huw, hup,
    hw64, hw2, hmask, hslot, jCfgV2 (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog, (cfg.pubAt sJ).nttLog,
    expS (L := Lq) (cfg.pubAt sJ).tags (blockFirstGeometry (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog), sc',
    hsc', hfS, hTg, BatXIn.jpCfg_S Lq cfg sJ decOut b0 o0 Pr U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2 k.1,
    BatXIn.oRC_aR _ _ _ _ _ _, BatXIn.oRC_hR _ _ _ _ _ _, BatXIn.oRC_va _ _ _ _ _ _, BatXIn.oRC_vh _ _ _ _ _ _, hcK, hcL, hcZ, hwT, pk', hpk,
    hctr, hdecR, hm2, hwB, hW2', hra, hrh, hrr,
    hfit, hrtF, hTw, hnE⟩


include hhf in
/-- **`FstBatS` AT S AT THE FINAL PASS** (module header): from the run, the window pins and `FstMsg`. -/
theorem fstBatS_S (hL64 : Lq < 2 ^ 64) (h0 : o0.1.1 = [])
    (hs : decodeLink (startMsg cfg.domain) = none) (hL : (startMsg cfg.domain).length ≤ Lq)
    (G : QB Lq → Dig) (T : TrGS Lq hL20 cfg sJ Pr G) (k : Fin blocks)
    (nE : ℕ) (kO : Dig) (nT : ℕ) (dT dA dP : List UInt8)
    (bga : Fp2 × Fp2 × Fp2) (rs : List SlotRec) (acc : Acc)
    (hw : JAccWG (laterChainR lrV2) cfg.key cfg.domain { (BW k.1).jp with first := fHS cfg sJ (liftH G) } k.1
      (hdrLenS cfg sJ k.1) G ((BW k.1).A.run G) bga rs acc)
    (hW2 : (BW k.1).W2Good G)
    (sc : BlockSrc) (hsc : (BW k.1).jp.srcEval acc.claims.a acc.claims.h (BW k.1).jp.P.logupSumClaim = some sc)
    (pv : Dig × Dig × Dig) (dfl : FirstRungP) (key : Option Dig)
    {ι : Type} (st : ι → QB Lq) (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none)
    (Wd : Wins JWin5 ι (ItF (fun _ => false) (KsT cfg.key (cfg.pubAt sJ).blockKey) Lq) (QB Lq) Dig OutS)
    (Ar : OC (QB Lq) Dig OutS)
    (hAr : Ar.run G = (vOCSE2 cfg Lq sJ decOut (SBHs2.d0F b0) o0 nE kO nT dT dA dP (Pr.run G)).run G)
    (chs : OutS → List (ι × List (ItF (fun _ => false) (KsT cfg.key (cfg.pubAt sJ).blockKey) Lq)))
    (hwin : ∀ w o', ∃ hd, (Wd.root w, hd) ∈ chs o' ∧ Wd.heads w o' <+: hd)
    (hhdF : Wd.heads (.inr (k, .first))
      = hdwF (fun _ => false) (KsT cfg.key (cfg.pubAt sJ).blockKey) (offS (PSk k.1).kOpen (cInS cfg) (gOS cfg)) WS
          (SWDry3.hW_S (cInS cfg) (gOS cfg)) (SWDry3.hW64_S (cInS cfg) (gOS cfg)) (PSk k.1).kOpen (Or.inr rfl) key
          (nHS (PSk k.1)) (mHS (PSk k.1)) (jpS cfg sJ) (nBS cfg sJ) (loGS cfg sJ) (hiGS cfg sJ) o0 k)
    (hhdB : Wd.heads (.inr (k, .bind))
      = hdBS (fun _ => false) (KsT cfg.key (cfg.pubAt sJ).blockKey) Lq WS (SWDry3.hW_S (cInS cfg) (gOS cfg))
          (SWDry3.hW64_S (cInS cfg) (gOS cfg)) (offS (PSk k.1).kOpen (cInS cfg) (gOS cfg)) cfg.key (Or.inl rfl)
          (opBk k) (sHdBS cfg sJ k.1) (eBS cfg sJ k.1) (nBdS cfg sJ k.1))
    (hrtF : ∃ hLT : (startMsg (ascii firstOpeningProfile)).length ≤ Lq,
      st (Wd.root (.inr (k, .first))) = (some (PSk k.1).kOpen, ⟨startMsg (ascii firstOpeningProfile), hLT⟩))
    (hrtB : st (Wd.root (.inr (k, .bind))) = ((PSk k.1).key, ⟨startMsg cfg.domain, hL⟩))
    (rA rH : ℕ) (hrA : 2502 ≤ rA) (hrH : 2604 ≤ rH)
    (hLa : 32 + 8 * (PSk k.1).G.a.lanes ≤ Lq) (hLh : 32 + 8 * (PSk k.1).G.h.lanes ≤ Lq)
    (hnE : ¬ EvFirstAHS (cfg.pubAt sJ).tags Lq h64 (absDigC (chainEncB (PSk k.1).key cfg.domain hs Lq hL))
      (PSk k.1).G.a.lanes (PSk k.1).G.h.lanes hLa hLh (BW k.1).A (fun o' => o'.2.aRoot) (fun o' => o'.2.hRoot)
      (firstVJS (cfg.pubAt sJ).tags Lq h64 (jCfgV2 (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog).later
        (expS (L := Lq) (cfg.pubAt sJ).tags (blockFirstGeometry (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog))
        (PSk k.1).G.a.checks (PSk k.1).G.a.lanes (PSk k.1).G.h.lanes hLa hLh (PSk k.1).G.a.codeLog
        (PSk k.1).G.h.codeLog) G)
    (f : ℕ) (hfB : nBdS cfg sJ k.1 + 1 ≤ f) (iP iA : ℕ) (lbl : List UInt8)
    (hMsg : FstMsg (KsT cfg.key (cfg.pubAt sJ).blockKey) (offS (PSk k.1).kOpen (cInS cfg) (gOS cfg)) st hinj hst WS
      (SWDry3.hW_S (cInS cfg) (gOS cfg)) (SWDry3.hW64_S (cInS cfg) (gOS cfg)) Wd (.inr (k, .bind)) k Ar chs iP iA f
      10 lbl G) :
    FstBatS U (KsT cfg.key (cfg.pubAt sJ).blockKey) (offS (PSk k.1).kOpen (cInS cfg) (gOS cfg)) st hinj hst WS
      (SWDry3.hW_S (cInS cfg) (gOS cfg)) (SWDry3.hW64_S (cInS cfg) (gOS cfg)) cfg.domain hs hL BW k
      (SBHs2.prMS cfg sJ k.1 k.2 (BW k.1).jp rfl) (PSk k.1) (cfg.pubAt sJ).tags h64 laterV2.w2.role
      laterV2.w2.codeLog laterV2.w2.rowVars laterV2.w2.rows laterV2.w2.lanes hL2
      (encLin (ptsK laterV2.w2.codeLog) (coefForm SBLs.hn2V)) e2 (rowBits laterV2.w2.rowVars)
      (ljCol laterV2.w2.width laterV2.w2.pads SBLs.hn2V) rA rH (a₁S cfg sJ k.1) (laterChainR lrV2) hLa hLh Wd
      (.inr (k, .bind)) Ar chs iP iA f 10 (a₃S (PSk k.1)) lbl G := by
  -- the run conjuncts at the acceptance (`n2J`)
  obtain ⟨sc', -, hsc', -, -, -, -, -, -, -, -, hn2⟩ :=
    RDRc.runC_S Lq cfg sJ decOut (SBHs2.d0F b0) o0 Pr U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2 hL20 hL64
      (SBHs2.d0F_hd0 b0) h0 k.1 k.2 G (laterChainR lrV2) hs hL bga rs acc hw 69 pv dfl
  have hss : sc' = sc := Option.some.inj (hsc'.symm.trans hsc)
  subst hss
  -- the acceptance conjuncts (`BatXIn.fstIn_S`)
  have hhdF' : Wd.heads (.inr (k, .first)) (Ar.run G)
      = RungGJ.rungHdG (fun _ => false) (KsT cfg.key (cfg.pubAt sJ).blockKey)
          (stepsF (fun _ => false) (KsT cfg.key (cfg.pubAt sJ).blockKey) Lq
            (offS (PSk k.1).kOpen (cInS cfg) (gOS cfg)) WS (SWDry3.hW_S (cInS cfg) (gOS cfg))
            (SWDry3.hW64_S (cInS cfg) (gOS cfg)))
          (PSk k.1).kOpen (Or.inr rfl)
          (fun c => WS (c + offS (PSk k.1).kOpen (cInS cfg) (gOS cfg) (some (PSk k.1).kOpen))) 1 1 (nHS (PSk k.1))
          (mHS (PSk k.1)) key (jpS cfg sJ) (nBS cfg sJ) (loGS cfg sJ) (hiGS cfg sJ) o0 k.1
          ((vOCSE2 cfg Lq sJ decOut (SBHs2.d0F b0) o0 nE kO nT dT dA dP (Pr.run G)).run G) := by
    rw [hhdF, hAr]
    rfl
  have hIn := fstIn_S2 Lq hL20 cfg hhf sJ decOut b0 o0 Pr U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2
    hL64 h0 hs hL G T k nE kO nT dT dA dP bga rs acc hw hW2 sc' hsc pv dfl key st Wd Ar hhdF' hrtF rA rH hrA hrH hLa
    hLh hnE
  -- the header and the bind heads at `Z` (`RDFz.fstHdr_SA` at the first-rung variant of block `k`)
  have hAF : (RDJp.bi4F (BW k.1) (fHS cfg sJ (liftH G))).A.run G
      = fOutT o0 k.1 ((vOCS Lq cfg sJ decOut (SBHs2.d0F b0) o0 (Pr.run G)).run G) := by
    rw [RDJp.bi4F_A]
    exact SBLs.b4SSw_run Lq cfg sJ decOut (SBHs2.d0F b0) o0 Pr U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2
      k.1 G
  have hop : opBk k (Ar.run G) = ((vOCS Lq cfg sJ decOut (SBHs2.d0F b0) o0 (Pr.run G)).run G).1.2.1.getD k.1 [] := by
    rw [hAr]
    exact opBk_vOCSE2 Lq cfg sJ decOut o0 (SBHs2.d0F b0) nE kO nT dT dA dP (Pr.run G) G k
  obtain ⟨hcs1, hcs2, hcs3, -, -⟩ := BatHdS.constsS cfg sJ k.1 k.2 (RDJp.bi4F (BW k.1) (fHS cfg sJ (liftH G))).jp
    (RDJp.hP_SSwF Lq cfg sJ decOut (SBHs2.d0F b0) o0 Pr U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2 k.1
      (fHS cfg sJ (liftH G)))
  obtain ⟨hi0, -, -, -, -, -, Z, rB, hZ, hok, hZv⟩ := RDFz.fstHdr_SA Lq cfg sJ decOut (SBHs2.d0F b0) o0
    (KsT cfg.key (cfg.pubAt sJ).blockKey) (gOS cfg) 7 69 551 (rsLat laterV2) (PSk k.1).kOpen
    (SWDry3.hW_S (cInS cfg) (gOS cfg)) (SWDry3.hW64_S (cInS cfg) (gOS cfg)) cfg.key (Or.inl rfl)
    (BatWX.hkeyS cfg sJ) (opBk k) (sHdBS cfg sJ k.1) (eBS cfg sJ k.1) (nBdS cfg sJ k.1)
    (RDJp.bi4F (BW k.1) (fHS cfg sJ (liftH G))) Wd (.inr (k, .bind)) Ar G hL20 hL64 (SBHs2.d0F_hd0 b0) h0 k.1 k.2
    (Pr.run G) hAF hop
    (RDJp.hP_SSwF Lq cfg sJ decOut (SBHs2.d0F b0) o0 Pr U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2 k.1
      (fHS cfg sJ (liftH G)))
    (RDJp.hsA_SSwF Lq cfg sJ decOut (SBHs2.d0F b0) o0 Pr U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2 k.1
      (fHS cfg sJ (liftH G)))
    (RDJp.hsH_SSwF Lq cfg sJ decOut (SBHs2.d0F b0) o0 Pr U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2 k.1
      (fHS cfg sJ (liftH G)))
    (RDJp.hsE_SSwF Lq cfg sJ decOut (SBHs2.d0F b0) o0 Pr U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2 k.1
      (fHS cfg sJ (liftH G)))
    hhdB hcs1 hcs2 hcs3 (laterChainR lrV2) hs hL bga rs acc hw
    (oRC ((BW k.1).A.run G) acc pv sc' (exS G) dfl) (BatXIn.oRC_jo _ _ _ _ _ _)
    (BatXIn.oRC_aR _ _ _ _ _ _).symm (BatXIn.oRC_hR _ _ _ _ _ _).symm (BatXIn.oRC_va _ _ _ _ _ _).symm
    (BatXIn.oRC_vh _ _ _ _ _ _).symm
  have hA := BatHdS.aMS_eq cfg sJ k.1 k.2 (RDJp.bi4F (BW k.1) (fHS cfg sJ (liftH G))).jp
    (RDJp.hP_SSwF Lq cfg sJ decOut (SBHs2.d0F b0) o0 Pr U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2 k.1
      (fHS cfg sJ (liftH G)))
  have hb : a₁S cfg sJ k.1 = (SBHs2.prMS cfg sJ k.1 k.2 (RDJp.bi4F (BW k.1) (fHS cfg sJ (liftH G))).jp
      (RDJp.hP_SSwF Lq cfg sJ decOut (SBHs2.d0F b0) o0 Pr U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2 k.1
        (fHS cfg sJ (liftH G)))).aM + 2 * 23 + 73 := by
    rw [hA]
    unfold a₁S
    omega
  have hS1 : (SBHs2.prMS cfg sJ k.1 k.2 (BW k.1).jp rfl).S = 23 := rfl
  have hS2 : (SBHs2.prMS cfg sJ k.1 k.2 (RDJp.bi4F (BW k.1) (fHS cfg sJ (liftH G))).jp
      (RDJp.hP_SSwF Lq cfg sJ decOut (SBHs2.d0F b0) o0 Pr U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2 k.1
        (fHS cfg sJ (liftH G)))).S = 23 := rfl
  have hi0' : i0J (SBHs2.prMS cfg sJ k.1 k.2 (BW k.1).jp rfl) (oRC ((BW k.1).A.run G) acc pv sc' (exS G) dfl)
      = a₁S cfg sJ k.1 :=
    (RDJp.i0J_congr (SBHs2.prMS cfg sJ k.1 k.2 (BW k.1).jp rfl)
      (SBHs2.prMS cfg sJ k.1 k.2 (RDJp.bi4F (BW k.1) (fHS cfg sJ (liftH G))).jp
        (RDJp.hP_SSwF Lq cfg sJ decOut (SBHs2.d0F b0) o0 Pr U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2 k.1
          (fHS cfg sJ (liftH G))))
      (RDJp.bi4F_P (BW k.1) (fHS cfg sJ (liftH G))).symm (RDJp.bi4F_srcA (BW k.1) (fHS cfg sJ (liftH G))).symm
      (RDJp.bi4F_srcH (BW k.1) (fHS cfg sJ (liftH G))).symm (hS1.trans hS2.symm)
      (oRC ((BW k.1).A.run G) acc pv sc' (exS G) dfl)).trans (hi0.trans hb.symm)
  have hZ' : Link.stpsOps Z = Link.stpsOps (vSJ (SBHs2.prMS cfg sJ k.1 k.2 (BW k.1).jp rfl)
      (oRC ((BW k.1).A.run G) acc pv sc' (exS G) dfl).jo) :=
    hZ.trans (congrArg Link.stpsOps (RDJp.vSJ_congr (SBHs2.prMS cfg sJ k.1 k.2 (BW k.1).jp rfl)
      (SBHs2.prMS cfg sJ k.1 k.2 (RDJp.bi4F (BW k.1) (fHS cfg sJ (liftH G))).jp
        (RDJp.hP_SSwF Lq cfg sJ decOut (SBHs2.d0F b0) o0 Pr U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2 k.1
          (fHS cfg sJ (liftH G))))
      (RDJp.bi4F_P (BW k.1) (fHS cfg sJ (liftH G))).symm (RDJp.bi4F_srcA (BW k.1) (fHS cfg sJ (liftH G))).symm
      (RDJp.bi4F_srcH (BW k.1) (fHS cfg sJ (liftH G))).symm (hS1.trans hS2.symm)
      (oRC ((BW k.1).A.run G) acc pv sc' (exS G) dfl).jo).symm)
  -- the fits of the run through `M` and the bind (as in `BatXIn.fstIn_S`)
  have hF := BatXIn.hfit1_G Lq cfg sJ decOut (SBHs2.d0F b0) o0 (RDJp.bi4F (BW k.1) (fHS cfg sJ (liftH G))) G hL20 hL64
    (SBHs2.d0F_hd0 b0) h0 k.1 k.2 (Pr.run G) hAF
    (RDJp.hP_SSwF Lq cfg sJ decOut (SBHs2.d0F b0) o0 Pr U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2 k.1
      (fHS cfg sJ (liftH G)))
    (RDJp.hsA_SSwF Lq cfg sJ decOut (SBHs2.d0F b0) o0 Pr U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2 k.1
      (fHS cfg sJ (liftH G)))
    (RDJp.hsH_SSwF Lq cfg sJ decOut (SBHs2.d0F b0) o0 Pr U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2 k.1
      (fHS cfg sJ (liftH G)))
    (RDJp.hsE_SSwF Lq cfg sJ decOut (SBHs2.d0F b0) o0 Pr U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2 k.1
      (fHS cfg sJ (liftH G)))
    (laterChainR lrV2) hs hL bga rs acc hw sc' pv (exS G) dfl cfg.key
  rw [RDJp.bi4F_A (BW k.1) (fHS cfg sJ (liftH G))] at hF
  have hcnt := items_ge_nHeads (fun _ => false) (KsT cfg.key (cfg.pubAt sJ).blockKey) Lq
    (offS (PSk k.1).kOpen (cInS cfg) (gOS cfg)) WS (SWDry3.hW_S (cInS cfg) (gOS cfg))
    (SWDry3.hW64_S (cInS cfg) (gOS cfg)) cfg.key _ _ rB _ (BatZB.opsZ_app _ _ Z _ hZ) hZv hok
    (fun it hit => hF it (by rw [BatXIn.oRC_jo] at hit; exact hit))
  have hcnt2 := (len_ops_bind (SBHs2.prMS cfg sJ k.1 k.2 (RDJp.bi4F (BW k.1) (fHS cfg sJ (liftH G))).jp
      (RDJp.hP_SSwF Lq cfg sJ decOut (SBHs2.d0F b0) o0 Pr U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2 k.1
        (fHS cfg sJ (liftH G)))) (PSk k.1)
    (oRC ((BW k.1).A.run G) acc pv sc' (exS G) dfl)).symm.trans_le hcnt
  rw [hi0, ← hb] at hcnt2
  -- assemble
  unfold FstBatS
  refine ⟨oRC ((BW k.1).A.run G) acc pv sc' (exS G) dfl, hi0', rfl, ?_, hwin _ _, hrtB, ⟨Z, rB, hZ', hok, hZv⟩, ?_, ?_,
    hMsg.1, hMsg.2, (BatSG.jSegS_geo cfg.key (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog (cntBS cfg k.1) 69 551).1,
    hIn⟩
  · unfold a₃S
    rw [hn2]
    rfl
  · refine ⟨a₁S cfg sJ k.1, le_of_eq hi0'.symm, ?_, ?_, ?_⟩
    · show hdrLenS cfg sJ k.1 < a₁S cfg sJ k.1
      unfold a₁S aMS
      omega
    · show hdrLenS cfg sJ k.1 + 10 < a₁S cfg sJ k.1
      unfold a₁S aMS
      omega
    · exact le_trans (Nat.le_add_right _ _) hcnt2
  · rw [hhdB]
    exact (Nat.add_le_add_right (hdBS_items_le _ _ _ _ _ _ _ _ _ _ _ _ _ _) 1).trans hfB

end AtS

/-! ## Non-vacuity -/

/-- S's `.first` window end at the PIN (module header). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises n := n = a₃S (jSegS none zeroDig 0 0 69 551)
  honestAccepts n := n = 647 ∧ n ≠ 646

theorem a₃S_pin : a₃S (jSegS none zeroDig 0 0 69 551) = 647 := by
  unfold a₃S
  rw [BatHgS.gk7]
  rfl

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨_, rfl, a₃S_pin, by rw [a₃S_pin]; decide⟩

end ZK60.Lib.SegmentRun.JRunSoundClosure.BatXOt
