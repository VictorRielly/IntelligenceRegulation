/-
Profile J v2 (D109), lane J7b, the block facts provider (`SBKlP.BlkFactsSG`), the reader fact at the block, part 4b
(at S, second half): **the first rung's statement and accumulator read off the run chain behind block `k`'s accepted
bind**, at S's objects (`b4SSw`, `jSegS`, `WfS`, `offS`, `laterChainR lrV2`, the bundle's first rung `fHS`).

The run chain of `SBTrF.chainsFS` reads the lifted operations of `ops ++ tw` cut at `|ops| + 4 + n`. Here, at block
`k`'s acceptance `hw`:

* **`bind_draws`** (generic): an accepted keyed bind `jcBindBlockOC` draws its `|va| + |vh|` weights from the outer
  transcript after the four bind absorbs (`TermPos.jcBindBlockOC_eq`, `TermPrim.jcDrawFieldsOC_run`);
* **`wd1`**, **`wd1_heads`**: a one-window family with given heads (the header lemma `BatTk.fstHdr_SAt` reads only
  its heads, so it is instantiated at this family);
* **`readS`**: `n = 156`; and on the run chain's reading `τ`, the first rung `jfJ` at S's step rule `WfS`, header
  window `a₁S k` and `(PSk k).wT` draws reads `(xOf (τ.take (a₁S k)), bdTh U 156 r.2.2)` (`SBCxB.hcx_trB`), and the
  positional claims reader on `τ.take (a₁S k)` returns the acceptance's accumulator (`SBCxB.hx_trB`); and, for the
  determinism against the provider's pinned hand-off (`SBPnB.pinB_hand`'s bind), the acceptance's claim values number
  `156` and the bind's draws `r.2.2` are the draws after J's block steps and the bind's four absorbs at those values.

The identification: the pass state gives the recorded `JOut` (`SBLs.b4SSw_run`), so `ops` is J's block steps
(`BatOp.vSJ_recS`); the record carries the acceptance's claim values (`RDFz.recA_S`), so the snapshot's tower part is
the bind's four absorbs, `156` draws and two absorbs, hence `n = 156` and the bind's absorbs are `bindAb o` at the
run header `o := oRC ..`; the reading is the keyed trace of `ops ++ bindOps .. ++ replicate 156 squeeze`
(`SBTc.forest_trace`, `BatMsg.liftF_take`, `RungChJ.liftF_full`); the whole-step parse `Z`, `hZ`, `h1ok` and
`i0J = a₁S k` come from `BatTk.fstHdr_SAt` (profiles moved as in `BatXSt`, `RDJp.i0J_congr`, `vSJ_congr`); the draws
from the bind on `tM`, the fresh replay of `ops`.

Premises: the acceptance `hw`, and `SBTrF.chainsFS`'s outputs (the pass state `q1`, `hops`, `htw`, the snapshot
`hsnap`, the bind `hr`, the outer transcript `htM`, the fits `hfit`), the run key pin `hkey`, `hkO` (the run key is
not the block key, `BatWX.hkeyS`), the run root `hcR`. None carries a conclusion. No probability bound; the constant
does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `SBCxB`'s.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBTrB
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBCxB
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBTc
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option quotPrecheck false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SBRnB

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

/-! ## 1. Generic -/

section Gen

variable {L : ℕ}

/-- **An accepted keyed bind draws its weights after the four bind absorbs** (module header). -/
theorem bind_draws (H : QB L → Dig) (kOpen : Dig) (outer : Tr) (key : Dig) (hk : outer.key = some key)
    (aRoot hRoot : Dig) (va vh : List Fp2) (z : Bool) (r : Tr × Dig × List Fp2)
    (hr : (jcBindBlockOC (L := L) kOpen outer aRoot hRoot va vh z).run H = some r) :
    drawFields (liftH H) (runOps (liftH H) outer (bindOps aRoot hRoot va vh)) (va.length + vh.length) z
      = some (r.2.2, r.1) := by
  rw [TermPos.jcBindBlockOC_eq (L := L) kOpen outer key hk aRoot hRoot va vh z, OC.run_bind, OC.run_bind] at hr
  rw [← jOpsOC_run H outer (bindOps aRoot hRoot va vh), ← TermPrim.jcDrawFieldsOC_run]
  rcases hD : (jcDrawFieldsOC (L := L) ((jOpsOC (L := L) outer (bindOps aRoot hRoot va vh)).run H)
      (va.length + vh.length) z).run H with _ | ⟨ws, t⟩
  · rw [hD] at hr
    cases hr
  rw [hD] at hr
  dsimp only at hr
  rw [OC.run_bind, OC.run_bind] at hr
  cases hr
  rfl

/-- A one-window family whose only window has the given heads. -/
def wd1 {It Q D α : Type} (hd : α → List It) : Wins Unit Unit It Q D α :=
  ⟨fun _ => (), fun _ _ => True, fun _ _ _ => True, fun _ => 0, fun _ => hd, fun _ _ _ => 0⟩

theorem wd1_heads {It Q D α : Type} (hd : α → List It) : (wd1 (Q := Q) (D := D) hd).heads () = hd := rfl

end Gen

/-! ## 2. At S -/

section AtS

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) {R : ClassifyRunPublicP shieldS0}
  (cfg : JDeployedConfigS Hdr PB Θ R) (sJ : ClsStmt Hdr)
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

include hL20 in
/-- **THE FIRST RUNG'S STATEMENT AND ACCUMULATOR ON THE RUN CHAIN BEHIND BLOCK `k`'S BIND, AT S** (module header). -/
theorem readS (hL64 : Lq < 2 ^ 64) (h0 : o0.1.1 = []) (hs : decodeLink (startMsg cfg.domain) = none)
    (hL : (startMsg cfg.domain).length ≤ Lq) (H : QB Lq → Dig) (k : Fin blocks)
    (nE : ℕ) (kT : Dig) (nT : ℕ) (dT dA dP : List UInt8)
    (bga : Fp2 × Fp2 × Fp2) (rs : List SlotRec) (acc : Acc)
    (hw : JAccWG (laterChainR lrV2) cfg.key cfg.domain { (BW k.1).jp with first := fHS cfg sJ (liftH H) } k.1
      (hdrLenS cfg sJ k.1) H ((BW k.1).A.run H) bga rs acc)
    (kR : Dig) (hkey : cfg.key = some kR) (kO : Dig) (hkO : cfg.key ≠ some kO)
    {ι : Type} (Ks : Option Dig → Prop) [DecidablePred Ks] (hkR : Ks (some kR)) (st : ι → QB Lq)
    (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none) (cR : ι)
    (hcR : st cR = (some kR, ⟨startMsg cfg.domain, hL⟩))
    (fr : Core × Option (List UInt8)) (sc : BlockSrc × List Fp2 × List Fp2) (tM : Tr) (opsK ops tw : List Op)
    (term : Tr) (r : Tr × Dig × List Fp2)
    (q1 : ((vOCSE2 cfg Lq sJ decOut (SBHs2.d0F b0) o0 nE kT nT dT dA dP (Pr.run H)).run H).1.1.1.getD k.1 o0
        = ((opsK ++ jStageOps k.1 ((cfg.pubAt (Pr.run H).1).blockDigest k.1), fr.2), fr.1))
    (hops : ops = opsK ++ (jStageOps k.1 ((cfg.pubAt (Pr.run H).1).blockDigest k.1)
      ++ jcPreOps (jpS cfg sJ) (fun _ => 23) k.1 fr))
    (htw : tw = jTowerOps fr.1.aRoot fr.1.hRoot sc.2.1 sc.2.2 term)
    (hsnap : ((vOCSE2 cfg Lq sJ decOut (SBHs2.d0F b0) o0 nE kT nT dT dA dP (Pr.run H)).run H).1.2.1.getD k.1 []
      = ops ++ tw)
    (hr : (jcBindBlockOC (L := Lq) (cfg.pubAt sJ).blockKey tM fr.1.aRoot fr.1.hRoot sc.2.1 sc.2.2 true).run H
      = some r)
    (htM : tM = runOps (liftH H) (Tr.newKeyed (liftH H) cfg.domain (some kR)) ops)
    (hfit : ∀ t ∈ opItems 0 (ops ++ tw), (NIt.std (some kR) t).Fits (fun _ => false) Lq)
    (hn : 0 < (PSk k.1).G.a.width)
    (hnQ : (PSk k.1).G.a.checks ≤ ZK60.Lib.SegmentRun.JTower.idxCnt (PSk k.1).G.a.checks (PSk k.1).G.a.checks * 4)
    (mw e kr B a₂ : ℕ) (kk : Option Dig) (xOf : List (TItem × Dig) → SxJ)
    (datB : List (QB Lq × Dig) → SxJ →
      ZK60.B6b.BindData K (Fin (2 ^ (PSk k.1).G.a.codeLog)) (Fin ((PSk k.1).G.a.width + (PSk k.1).G.a.pads))
        (Fin (PSk k.1).wT) kr)
    (uB : List (QB Lq × Dig) → SxJ → Fin (2 ^ (PSk k.1).G.a.codeLog) → K)
    (gYP : List (QB Lq × Dig) → List UInt8 → ℕ → K) (labA labH : List UInt8) (pv : Dig × Dig × Dig)
    (dfl : FirstRungP) :
    sc.2.1.length + sc.2.2.length = 156
    ∧ (jfJ U hbij (PSk k.1).G.a hn hnQ mw e kr B (PSk k.1).wT WS (a₁S cfg sJ k.1) a₂ kk xOf datB uB gYP).childX
        ((((forestJ (fun _ => false) Ks Lq st hinj hst).toEnc cR).chainFrom H []
          ((liftF (fun _ => false) Ks Lq (some kR) hkR (opItems 0 (ops ++ tw))).take
            (ops.length + (4 + (sc.2.1.length + sc.2.2.length))))).map
          (toTE (toTFK (fun _ => false) Ks Lq (offS kO (cInS cfg) (gOS cfg)))))
      = some (xOf (((((forestJ (fun _ => false) Ks Lq st hinj hst).toEnc cR).chainFrom H []
          ((liftF (fun _ => false) Ks Lq (some kR) hkR (opItems 0 (ops ++ tw))).take
            (ops.length + (4 + (sc.2.1.length + sc.2.2.length))))).map
          (toTE (toTFK (fun _ => false) Ks Lq (offS kO (cInS cfg) (gOS cfg))))).take (a₁S cfg sJ k.1)),
        bdTh U (PSk k.1).wT r.2.2)
    ∧ (xOfJP (PSk k.1).key labA labH (BW k.1).hdrLen ((BW k.1).hdrLen + 10)
        (clJC (L := Lq) (SBHs2.prMS cfg sJ k.1 k.2 (BW k.1).jp rfl) (PSk k.1).key cfg.domain
          (offS kO (cInS cfg) (gOS cfg)) (BW k.1).hdrLen)
        (((((forestJ (fun _ => false) Ks Lq st hinj hst).toEnc cR).chainFrom H []
          ((liftF (fun _ => false) Ks Lq (some kR) hkR (opItems 0 (ops ++ tw))).take
            (ops.length + (4 + (sc.2.1.length + sc.2.2.length))))).map
          (toTE (toTFK (fun _ => false) Ks Lq (offS kO (cInS cfg) (gOS cfg))))).take (a₁S cfg sJ k.1))).2.2
      = acc
    ∧ (acc.claims.a.map Block.ZClaim.value).length + (acc.claims.h.map Block.ZClaim.value ++ [Fp2.zero]).length
      = 156
    ∧ drawFields (liftH H) (runOps (liftH H) (runOps (liftH H) (Tr.newKeyed (liftH H) cfg.domain cfg.key)
        (Link.stpsOps (vSJ (SBHs2.prMS cfg sJ k.1 k.2 (BW k.1).jp rfl) ((BW k.1).A.run H))))
        (bindOps ((BW k.1).A.run H).2.aRoot ((BW k.1).A.run H).2.hRoot (acc.claims.a.map Block.ZClaim.value)
          (acc.claims.h.map Block.ZClaim.value ++ [Fp2.zero]))) 156 true
      = some (r.2.2, r.1) := by
  -- the recorded `JOut` and J's block steps
  have hjo0 : (BW k.1).A.run H = fOutT o0 k.1 ((vOCS Lq cfg sJ decOut (SBHs2.d0F b0) o0 (Pr.run H)).run H) :=
    SBLs.b4SSw_run Lq cfg sJ decOut (SBHs2.d0F b0) o0 Pr U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2 k.1 H
  have hq1 : fOutT o0 k.1 ((vOCS Lq cfg sJ decOut (SBHs2.d0F b0) o0 (Pr.run H)).run H)
      = ((opsK ++ jStageOps k.1 ((cfg.pubAt (Pr.run H).1).blockDigest k.1), fr.2), fr.1) := by
    have h := q1
    rw [vOCSE2_run, vOCSE_run] at h
    exact h
  have hjo := hjo0.trans hq1
  have hvS : Link.stpsOps (vSJ (SBHs2.prMS cfg sJ k.1 k.2 (BW k.1).jp rfl) ((BW k.1).A.run H)) = ops := by
    rw [hjo, BatOp.vSJ_recS cfg sJ (SBHs2.prMS cfg sJ k.1 k.2 (BW k.1).jp rfl) k.1 rfl rfl rfl rfl, hops]
  have hsnapS : ((vOCS Lq cfg sJ decOut (SBHs2.d0F b0) o0 (Pr.run H)).run H).1.2.1.getD k.1 [] = ops ++ tw := by
    have h := hsnap
    rw [vOCSE2_run, vOCSE_run] at h
    exact h
  -- the acceptance's instance and the record with the acceptance's values (`RDFz.recA_S`)
  have hPF := RDJp.hP_SSwF Lq cfg sJ decOut (SBHs2.d0F b0) o0 Pr U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2
    k.1 (fHS cfg sJ (liftH H))
  have hsA := RDJp.hsA_SSwF Lq cfg sJ decOut (SBHs2.d0F b0) o0 Pr U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2
    k.1 (fHS cfg sJ (liftH H))
  have hsH := RDJp.hsH_SSwF Lq cfg sJ decOut (SBHs2.d0F b0) o0 Pr U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2
    k.1 (fHS cfg sJ (liftH H))
  have hsE := RDJp.hsE_SSwF Lq cfg sJ decOut (SBHs2.d0F b0) o0 Pr U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2
    k.1 (fHS cfg sJ (liftH H))
  have hAF : (RDJp.bi4F (BW k.1) (fHS cfg sJ (liftH H))).A.run H
      = fOutT o0 k.1 ((vOCS Lq cfg sJ decOut (SBHs2.d0F b0) o0 (Pr.run H)).run H) := by
    rw [RDJp.bi4F_A]
    exact hjo0
  obtain ⟨hgood, -⟩ := BatGd.goodS_acc Lq cfg sJ decOut (SBHs2.d0F b0) o0 (RDJp.bi4F (BW k.1) (fHS cfg sJ (liftH H)))
    H hL20 hL64 (SBHs2.d0F_hd0 b0) h0 k.1 k.2 (Pr.run H) hAF hPF (laterChainR lrV2) hs hL bga rs acc hw
  have hsl : (fOutT o0 k.1 ((vOCS Lq cfg sJ decOut (SBHs2.d0F b0) o0 (Pr.run H)).run H)).1.1.length
      = hdrLenS cfg sJ k.1 := by
    rw [← hAF]
    exact hgood.1
  obtain ⟨term', hacc156, hrecA⟩ := RDFz.recA_S Lq cfg sJ decOut (SBHs2.d0F b0) o0 (opBk k)
    (RDJp.bi4F (BW k.1) (fHS cfg sJ (liftH H)))
    (SBHs2.prMS cfg sJ k.1 k.2 (RDJp.bi4F (BW k.1) (fHS cfg sJ (liftH H))).jp hPF)
    (vOCS Lq cfg sJ decOut (SBHs2.d0F b0) o0 (Pr.run H)) H hL20 (SBHs2.d0F_hd0 b0) h0 k.1 (Pr.run H) hAF rfl hsl
    rfl hPF hsA hsH hsE (laterChainR lrV2) (hdrLenS cfg sJ k.1) bga rs acc hw
  obtain ⟨X, hX⟩ : ∃ X, X = Link.stpsOps (Link.opsStps (towAb1 ((BW k.1).A.run H).2.aRoot
      ((BW k.1).A.run H).2.hRoot (acc.claims.a.map Block.ZClaim.value)
      (acc.claims.h.map Block.ZClaim.value ++ [Fp2.zero])) ++ [.sq 156]) := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = Link.stpsOps (Link.opsStps (towAb2 term')) := ⟨_, rfl⟩
  have hrecA' : ((vOCS Lq cfg sJ decOut (SBHs2.d0F b0) o0 (Pr.run H)).run H).1.2.1.getD k.1 []
      = Link.stpsOps (vSJ (SBHs2.prMS cfg sJ k.1 k.2 (RDJp.bi4F (BW k.1) (fHS cfg sJ (liftH H))).jp hPF)
          ((BW k.1).A.run H)) ++ X ++ Y := by
    rw [hX, hY]
    exact hrecA
  have hSa : (SBHs2.prMS cfg sJ k.1 k.2 (BW k.1).jp rfl).S = 23 := rfl
  have hSb : (SBHs2.prMS cfg sJ k.1 k.2 (RDJp.bi4F (BW k.1) (fHS cfg sJ (liftH H))).jp hPF).S = 23 := rfl
  have hA1 : Link.stpsOps (vSJ (SBHs2.prMS cfg sJ k.1 k.2 (RDJp.bi4F (BW k.1) (fHS cfg sJ (liftH H))).jp hPF)
      ((BW k.1).A.run H)) = ops :=
    (congrArg Link.stpsOps (RDJp.vSJ_congr
      (SBHs2.prMS cfg sJ k.1 k.2 (RDJp.bi4F (BW k.1) (fHS cfg sJ (liftH H))).jp hPF)
      (SBHs2.prMS cfg sJ k.1 k.2 (BW k.1).jp rfl)
      (RDJp.bi4F_P (BW k.1) (fHS cfg sJ (liftH H))) (RDJp.bi4F_srcA (BW k.1) (fHS cfg sJ (liftH H)))
      (RDJp.bi4F_srcH (BW k.1) (fHS cfg sJ (liftH H))) (hSb.trans hSa.symm) ((BW k.1).A.run H))).trans hvS
  have hcat : ops ++ tw = ops ++ (X ++ Y) :=
    hsnapS.symm.trans (hrecA'.trans ((congrArg (fun l => l ++ X ++ Y) hA1).trans (List.append_assoc _ _ _)))
  have htwX := List.append_cancel_left hcat
  -- the tower part: `n = 156`, and the bind's absorbs are the acceptance's
  have hsq : Link.stpsOps [Link.Stp.sq 156] = List.replicate 156 Op.squeeze := by
    simp only [Link.stpsOps, List.flatMap_cons, List.flatMap_nil, Link.Stp.ops, List.append_nil]
  have hXe : X = towAb1 ((BW k.1).A.run H).2.aRoot ((BW k.1).A.run H).2.hRoot
      (acc.claims.a.map Block.ZClaim.value) (acc.claims.h.map Block.ZClaim.value ++ [Fp2.zero])
      ++ List.replicate 156 Op.squeeze := by
    rw [hX, Link.stpsOps_append, Link.stpsOps_opsStps, hsq]
  have hXl : X.length = 160 := by
    rw [hX]
    exact BatTk.bindY_len _ _ _ _
  have hYl : Y.length = 2 := by
    rw [hY, Link.stpsOps_opsStps]
    rfl
  have htwS := BatMsP.jTow_split fr.1.aRoot fr.1.hRoot sc.2.1 sc.2.2 term
  rw [← htw] at htwS
  have hb4 : (bindOps fr.1.aRoot fr.1.hRoot sc.2.1 sc.2.2).length = 4 := rfl
  have h156 : sc.2.1.length + sc.2.2.length = 156 := by
    have h1 := congrArg List.length htwX
    have h2 := congrArg List.length htwS
    rw [List.length_append, hXl, hYl] at h1
    simp only [List.length_append, List.length_replicate, hb4, List.length_cons, List.length_nil] at h2
    omega
  rw [h156] at htwS
  have hpart := List.append_inj (htwS.symm.trans htwX) (by
    rw [List.length_append, List.length_replicate, hb4, hXl])
  have hbX : bindOps fr.1.aRoot fr.1.hRoot sc.2.1 sc.2.2 ++ List.replicate 156 Op.squeeze = X := hpart.1
  have hbA : bindOps fr.1.aRoot fr.1.hRoot sc.2.1 sc.2.2 = towAb1 ((BW k.1).A.run H).2.aRoot
      ((BW k.1).A.run H).2.hRoot (acc.claims.a.map Block.ZClaim.value)
      (acc.claims.h.map Block.ZClaim.value ++ [Fp2.zero]) := by
    rw [hXe] at hbX
    exact (List.append_inj hbX rfl).1
  -- the run header `o` and the reading's operations
  set o := oRC ((BW k.1).A.run H) acc pv sc.1 ((expS (L := Lq) (cfg.pubAt sJ).tags
    (blockFirstGeometry (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog)).expandH (liftH H)) dfl with ho
  have hjoO : o.jo = (BW k.1).A.run H := rfl
  have hbo : Link.stpsOps (bindAb o ++ [.sq 156]) = X := by
    rw [hX, ho, BatXIn.oRC_bindAb]
  have hvS' : Link.stpsOps (vSJ (SBHs2.prMS cfg sJ k.1 k.2 (BW k.1).jp rfl) o.jo) = ops := hvS
  have hRd : Link.stpsOps (vSJ (SBHs2.prMS cfg sJ k.1 k.2 (BW k.1).jp rfl) o.jo ++ (bindAb o ++ [.sq 156]))
      = ops ++ X :=
    (Link.stpsOps_append _ _).trans (congrArg₂ (· ++ ·) hvS' hbo)
  have hops' : (ops ++ tw).take (ops.length + (4 + 156))
      = Link.stpsOps (vSJ (SBHs2.prMS cfg sJ k.1 k.2 (BW k.1).jp rfl) o.jo ++ (bindAb o ++ [.sq 156])) := by
    rw [hRd, htwX, ← List.append_assoc]
    exact List.take_left' (by rw [List.length_append, hXl])
  -- the header lemma at the acceptance's instance (one-window family)
  have hkK : Ks cfg.key := by
    rw [hkey]
    exact hkR
  obtain ⟨hcs1, hcs2, -, -, -⟩ := BatHdS.constsS cfg sJ k.1 k.2 (RDJp.bi4F (BW k.1) (fHS cfg sJ (liftH H))).jp hPF
  have haM := BatHdS.aMS_eq cfg sJ k.1 k.2 (RDJp.bi4F (BW k.1) (fHS cfg sJ (liftH H))).jp hPF
  have hN : nBtS cfg sJ k.1
      = (SBHs2.prMS cfg sJ k.1 k.2 (RDJp.bi4F (BW k.1) (fHS cfg sJ (liftH H))).jp hPF).aM + 2 * 23 + 229 := by
    unfold nBtS
    omega
  obtain ⟨hi0, -, -, -, -, -, Z, hZ, hok, -⟩ := BatTk.fstHdr_SAt Lq cfg sJ decOut (SBHs2.d0F b0) o0 Ks (gOS cfg) 7 69
    551 (rsLat laterV2) kO (SWDry3.hW_S (cInS cfg) (gOS cfg)) (SWDry3.hW64_S (cInS cfg) (gOS cfg)) cfg.key hkK hkO
    (opBk k) (nBtS cfg sJ k.1) (sHdBS cfg sJ k.1) (eBS cfg sJ k.1) (nBtS cfg sJ k.1)
    (RDJp.bi4F (BW k.1) (fHS cfg sJ (liftH H)))
    (wd1 (Q := QB Lq) (D := Dig) (BatSZ.hdBS (fun _ => false) Ks Lq
      (WfS (jIncPart (pDS cfg)).sq (gOS cfg) 7 69 551 (rsLat laterV2)) (SWDry3.hW_S (cInS cfg) (gOS cfg))
      (SWDry3.hW64_S (cInS cfg) (gOS cfg)) (offS kO (jIncPart (pDS cfg)).sq (gOS cfg)) cfg.key hkK
      (opBt (nBtS cfg sJ k.1) (opBk k)) (sHdBS cfg sJ k.1) (eBS cfg sJ k.1) (nBtS cfg sJ k.1)))
    () (vOCS Lq cfg sJ decOut (SBHs2.d0F b0) o0 (Pr.run H)) H hL20 hL64 (SBHs2.d0F_hd0 b0) h0 k.1 k.2 (Pr.run H)
    hAF rfl hPF hsA hsH hsE (wd1_heads _) hcs1 hcs2 hN le_rfl (laterChainR lrV2) hs hL bga rs acc hw o
    (BatXIn.oRC_jo _ _ _ _ _ _) (BatXIn.oRC_aR _ _ _ _ _ _).symm (BatXIn.oRC_hR _ _ _ _ _ _).symm
    (BatXIn.oRC_va _ _ _ _ _ _).symm (BatXIn.oRC_vh _ _ _ _ _ _).symm
  -- the profiles moved to the instance's (as in `BatXSt`)
  have hb : a₁S cfg sJ k.1 = (SBHs2.prMS cfg sJ k.1 k.2 (RDJp.bi4F (BW k.1) (fHS cfg sJ (liftH H))).jp hPF).aM
      + 2 * 23 + 73 := by
    rw [haM]
    unfold a₁S
    omega
  have hS1 : (SBHs2.prMS cfg sJ k.1 k.2 (BW k.1).jp rfl).S = 23 := rfl
  have hS2 : (SBHs2.prMS cfg sJ k.1 k.2 (RDJp.bi4F (BW k.1) (fHS cfg sJ (liftH H))).jp hPF).S = 23 := rfl
  have hi0' : i0J (SBHs2.prMS cfg sJ k.1 k.2 (BW k.1).jp rfl) o = a₁S cfg sJ k.1 :=
    (RDJp.i0J_congr (SBHs2.prMS cfg sJ k.1 k.2 (BW k.1).jp rfl)
      (SBHs2.prMS cfg sJ k.1 k.2 (RDJp.bi4F (BW k.1) (fHS cfg sJ (liftH H))).jp hPF)
      (RDJp.bi4F_P (BW k.1) (fHS cfg sJ (liftH H))).symm (RDJp.bi4F_srcA (BW k.1) (fHS cfg sJ (liftH H))).symm
      (RDJp.bi4F_srcH (BW k.1) (fHS cfg sJ (liftH H))).symm (hS1.trans hS2.symm) o).trans (hi0.trans hb.symm)
  have hZ' : Link.stpsOps Z = Link.stpsOps (vSJ (SBHs2.prMS cfg sJ k.1 k.2 (BW k.1).jp rfl) o.jo) :=
    hZ.trans (congrArg Link.stpsOps (RDJp.vSJ_congr (SBHs2.prMS cfg sJ k.1 k.2 (BW k.1).jp rfl)
      (SBHs2.prMS cfg sJ k.1 k.2 (RDJp.bi4F (BW k.1) (fHS cfg sJ (liftH H))).jp hPF)
      (RDJp.bi4F_P (BW k.1) (fHS cfg sJ (liftH H))).symm (RDJp.bi4F_srcA (BW k.1) (fHS cfg sJ (liftH H))).symm
      (RDJp.bi4F_srcH (BW k.1) (fHS cfg sJ (liftH H))).symm (hS1.trans hS2.symm) o.jo).symm)
  -- the reading is the keyed trace of J's block steps, the bind's absorbs and the draws
  rw [h156]
  have hfitT : ∀ t ∈ opItems 0 ((ops ++ tw).take (ops.length + (4 + 156))),
      (NIt.std (some kR) t).Fits (fun _ => false) Lq := by
    intro t ht
    rw [BatMsg.opItems_takeB] at ht
    exact hfit t (List.mem_of_mem_take ht)
  have hits : ((liftF (fun _ => false) Ks Lq (some kR) hkR (opItems 0 (ops ++ tw))).take
      (ops.length + (4 + 156))).map (fun y => y.1.1)
      = (opItems 0 ((ops ++ tw).take (ops.length + (4 + 156)))).map (NIt.std (some kR)) := by
    rw [BatMsg.liftF_take (fun _ => false) Ks (some kR) hkR (ops ++ tw) _ hfit]
    exact RungChJ.liftF_full (some kR) hkR _ hfitT
  have hτ0 := SBTc.forest_trace (fun _ => false) Ks Lq (offS kO (cInS cfg) (gOS cfg)) st hinj hst (some kR)
    cfg.domain hs hL cR hcR H _ _ hits
  rw [hops'] at hτ0
  have hlenT : (((((forestJ (fun _ => false) Ks Lq st hinj hst).toEnc cR).chainFrom H []
      ((liftF (fun _ => false) Ks Lq (some kR) hkR (opItems 0 (ops ++ tw))).take (ops.length + (4 + 156)))).map
        (toTE (toTFK (fun _ => false) Ks Lq (offS kO (cInS cfg) (gOS cfg)))))).length
      ≤ i0J (SBHs2.prMS cfg sJ k.1 k.2 (BW k.1).jp rfl) o + (PSk k.1).wT := by
    rw [hτ0, List.length_map, Block.opTrace_length, hRd, List.length_append, hXl]
    show _ ≤ (Link.stpsOps (vSJ (SBHs2.prMS cfg sJ k.1 k.2 (BW k.1).jp rfl) o.jo)).length + 4 + 156
    rw [hvS']
  have hkP : (PSk k.1).key = some kR := hkey
  have hτ : ((((forestJ (fun _ => false) Ks Lq st hinj hst).toEnc cR).chainFrom H []
      ((liftF (fun _ => false) Ks Lq (some kR) hkR (opItems 0 (ops ++ tw))).take (ops.length + (4 + 156)))).map
        (toTE (toTFK (fun _ => false) Ks Lq (offS kO (cInS cfg) (gOS cfg))))).take
        (i0J (SBHs2.prMS cfg sJ k.1 k.2 (BW k.1).jp rfl) o + (PSk k.1).wT)
      = (opTrace (liftH H) (Tr.newKeyed (liftH H) cfg.domain (PSk k.1).key)
        (Link.stpsOps (vSJ (SBHs2.prMS cfg sJ k.1 k.2 (BW k.1).jp rfl) o.jo ++ (bindAb o ++ [.sq (PSk k.1).wT])))).map
          (keyE (PSk k.1).key (offS kO (cInS cfg) (gOS cfg))) := by
    rw [List.take_of_length_le hlenT, hkP]
    exact hτ0
  -- the bind's draws on the fresh replay of `ops`
  have htMk : tM.key = some kR := by
    rw [htM, runOps_key]
    rfl
  have hdr := bind_draws H (cfg.pubAt sJ).blockKey tM kR htMk fr.1.aRoot fr.1.hRoot sc.2.1 sc.2.2 true r hr
  rw [h156, hbA, htM, ← runOps_append] at hdr
  have hbA' : Link.stpsOps (bindAb o) = towAb1 ((BW k.1).A.run H).2.aRoot ((BW k.1).A.run H).2.hRoot
      (acc.claims.a.map Block.ZClaim.value) (acc.claims.h.map Block.ZClaim.value ++ [Fp2.zero]) := by
    rw [ho, BatXIn.oRC_bindAb, Link.stpsOps_opsStps]
  have hB : Link.stpsOps (vSJ (SBHs2.prMS cfg sJ k.1 k.2 (BW k.1).jp rfl) o.jo ++ bindAb o)
      = ops ++ towAb1 ((BW k.1).A.run H).2.aRoot ((BW k.1).A.run H).2.hRoot
        (acc.claims.a.map Block.ZClaim.value) (acc.claims.h.map Block.ZClaim.value ++ [Fp2.zero]) :=
    (Link.stpsOps_append _ _).trans (congrArg₂ (· ++ ·) hvS' hbA')
  have hws : drawFields (liftH H) (runOps (liftH H) (Tr.newKeyed (liftH H) cfg.domain (PSk k.1).key)
      (Link.stpsOps (vSJ (SBHs2.prMS cfg sJ k.1 k.2 (BW k.1).jp rfl) o.jo ++ bindAb o))) (PSk k.1).wT (PSk k.1).zB
      = some (r.2.2, r.1) := by
    rw [hkP, hB]
    exact hdr
  -- the two readings
  have hcx := SBCxB.hcx_trB (offS kO (cInS cfg) (gOS cfg)) WS cfg.domain H
    (SBHs2.prMS cfg sJ k.1 k.2 (BW k.1).jp rfl) (PSk k.1) o U hbij hn hnQ mw e kr B kk xOf a₂ _ hτ Z hZ' hok
    datB uB gYP r.2.2 r.1 hws
  have hx := SBCxB.hx_trB (offS kO (cInS cfg) (gOS cfg)) cfg.domain H (SBHs2.prMS cfg sJ k.1 k.2 (BW k.1).jp rfl)
    (PSk k.1) o (laterChainR lrV2) k.1 (BW k.1).hdrLen (fHS cfg sJ (liftH H)) bga rs acc hw labA labH _ hτ
  rw [hi0'] at hcx hx
  have hdrA : drawFields (liftH H) (runOps (liftH H) (runOps (liftH H) (Tr.newKeyed (liftH H) cfg.domain cfg.key)
      (Link.stpsOps (vSJ (SBHs2.prMS cfg sJ k.1 k.2 (BW k.1).jp rfl) ((BW k.1).A.run H))))
      (bindOps ((BW k.1).A.run H).2.aRoot ((BW k.1).A.run H).2.hRoot (acc.claims.a.map Block.ZClaim.value)
        (acc.claims.h.map Block.ZClaim.value ++ [Fp2.zero]))) 156 true = some (r.2.2, r.1) := by
    rw [hkey, hvS, ← runOps_append]
    exact hdr
  exact ⟨rfl, hcx, hx, hacc156, hdrA⟩

end AtS

/-! ## Non-vacuity -/

/-- `SBCxB`'s (module header). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := SBCxB.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := SBCxB.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.SBRnB
