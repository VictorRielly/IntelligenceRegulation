/-
Profile J v2 (D109), the J7 bundle at S: **the field form of `hcM` at S's block instances `SBLs.b4SSw`** (work item 2,
part `M`).

* **`cbM_coverS`**: `SBMp.cbM_coverG` at ANY block instance whose prover, header length and block parameters are S's
  block `k`'s, with every instance premise DISCHARGED at S's actual objects: the profile `SBHs2.prMS` (`hpr` by the
  header length, `hPm` by `SBHs2.prS_hPm` at `maskFieldR lrV2`), `hgt` / `hgeomL` (`SBPar.jpS_hgt`, `jpS_hgeom`,
  `jPkR_geomL`), the extraction link `hext := SBMs.mExtL_S` at the salted extractor `SWExt.cxS` (side event
  `SBMs.EvXJS`), `hdec := SBDc.hdecS_bi`, `hsq := SBHs2.hsqS_bi`, `hlab` from the window system's `Rm` refusing every
  label (J7's `WinSWf` choice `Rm := fun _ => false`);
* **`msXS`** (`M`'s table read at the salted extractor, the instance's `msX` choice), `msXS_hms` (`rfl`);
* **`hcM_SS`**: the field `hcM` of `SBVdS.J7RestS` at `b4SSw` (its three run guards unused), at the later chains
  `laterChainR lrV2`, the first rung `SBHBr.fHS`, the pass `SBHBr.vOCS`, the run prover `AsmInst.runP P (vOCS …)`.

Named inputs (none carries a conclusion; owners): the window system's data (J7): `Rw`, `Ks`, `off`, `Wf`, `st`, `Wd`,
`chs` and, per block `k`, `M`'s window `hw k` (`CBBRB.IsBWinRB` at `prMS k`), `hoff k`, `hWr k`, `hok k`, the block
projection `fk k` with `hrun k` / `hlog k`; the side-event containment `hXw : EvXJS ⊆ Xw (.inr (k, .m))` (Xw owner
J7c); the instance choices `hd0`, `h0` (`SBHs2.d0F`, an empty `o0` header) and `hmsX` (`msX := msXS`, `rfl`); `hRw`
(the window system's label rule refuses every label). No probability bound; the constant does not move.

This lane's premises are shown satisfiable at a concrete instance (`ownSat`). Non-vacuity (`nonVacuitySpec`, `nonVacuity`):
the fixture `Lq = 2^20` meets the numeric premises; failure control: `Lq = 431` fails `hr`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBHs2
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBMp
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBMs
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBVw
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SBFm

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.ProtocolClassify
open ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.Lib ZK60.Lib.SegmentRun ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Circuit (GF gP)
open ZK60.B6b.TowerExec (FirstBlock BlockSrc FirstRungP)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0 shieldShape)
open ZK60.RunShape.ShieldU1 (ShieldU1Run)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.InstalledReceiptLaw (JFrames)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2 laterChainR)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (Wins)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt (stepsF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF forestJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBRB (IsBWinRB OKRB)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Run (jcAtH)
open ZK60.Lib.SegmentRun.JTowerSound.BindEvJ (evWin)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWExt (colsG cxS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBVer (LaterCh evMG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBMw (mCsG mSkG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBMs (EvXJS mExtL_S)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHs2 (prMS prS_hPm hsqS_bi)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBDc (hdecS_bi)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHBr (vOCS fHS hdrLenS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBInst (jpS fOutT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (pDS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.D4R (JcRD)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinJ4 (jb4At)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AsmJ (jcLyJ jcLayJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBLs (b4SSw b4SSw_run)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBind (JWin5)
open scoped ENNReal

/-! ## 1. `hcM` at an S block instance -/

section Cov

variable {Hdr PB Θ : Type} (Lq : ℕ) {R : ClassifyRunPublicP shieldS0}
  (cfg : JDeployedConfigS Hdr PB Θ R) (sJ : ClsStmt Hdr)
  (decOut : ClsStmt Hdr → List UInt8 → Dig → Dig → OC (QB Lq) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
  (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut) (P : OC (QB Lq) Dig (ClsStmt Hdr × JFrames))
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K)
  {S : ZK60.Block.BlockShape} {Ct Cw Cg Cj Cd Cf : Type} [Fintype Ct] [Fintype Cw]
  [Fintype Cg] [Fintype Cj] [Fintype Cd] [Fintype Cf] [DecidableEq Ct] [DecidableEq Cw] [DecidableEq Cg]
  [DecidableEq Cj] [DecidableEq Cd] [DecidableEq Cf] {Lay : ZK60.Layout.W16Layout S Ct Cw Cg Cj Cd Cf}

/-- **`hcM` AT AN S BLOCK INSTANCE** (`SBMp.cbM_coverG` with every instance premise discharged at S's actual objects):
`evMG (laterChainR lrV2)` at the oracle-indexed instance gives `M`'s window event on the run prover, or the salted
extraction failure `SBMs.EvXJS` of the block's prover. -/
theorem cbM_coverS (hU : U ^ 2 = algebraMap GF K 7) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (hL20 : 2 ^ 20 ≤ Lq) (hL64 : Lq < 2 ^ 64) (h64 : 64 ≤ Lq) (hr : 32 + 8 * (2 * 23 + 4) ≤ Lq)
    (hs : decodeLink (startMsg cfg.domain) = none) (hL : (startMsg cfg.domain).length ≤ Lq)
    (hd0 : d0.2.1.length = 111 ∧ d0.2.2.length = 45) (h0 : o0.1.1 = [])
    (k : ℕ) (hk : k < blocks) (bi : BlkInst K Lq BlockSrc FirstRungP S Lay)
    (hA : ∀ G, bi.A.run G = fOutT o0 k ((vOCS Lq cfg sJ decOut d0 o0 (P.run G)).run G))
    (hhl : bi.hdrLen = hdrLenS cfg sJ k) (hjp : bi.jp.P = (jpS cfg sJ k).P)
    (hms : ∀ cu rt ts, bi.msX cu rt ts
      = Link.msOfTab U 23 (colsG (cxS cfg.P₀.stageTag Lq h64) 23 cu.2.1 rt.2.1) ts)
    (fH : (HIn → Dig) → BlockSrc → FirstBlock FirstRungP)
    (Rw : List UInt8 → Bool) (hRw : ∀ l, Rw l = false) (Ks : Option Dig → Prop) [DecidablePred Ks]
    {ι : Type} {st : ι → QB Lq} {hinj : Function.Injective st} {hst : ∀ c, decodeLink (st c).2.1 = none}
    {hk' : Ks cfg.key} {off : Option Dig → UInt64} {o : UInt64} {Wf : UInt64 → ℕ} {hW : ∀ k, 0 < Wf k}
    {hW64 : ∀ k, Wf k ≤ 2 ^ 64} {Zh : JOut → List Link.Stp} {sH eI : ℕ} {W α : Type}
    {Wd : Wins W ι (ItF Rw Ks Lq) (QB Lq) Dig α} {Ap : OC (QB Lq) Dig α} {f : α → JOut} {w : W}
    (hoff : off cfg.key = o)
    (hWr : ∀ k', (prMS cfg sJ k hk bi.jp hjp).hdrSq ≤ k' →
      k' < (prMS cfg sJ k hk bi.jp hjp).cM + (2 * (prMS cfg sJ k hk bi.jp hjp).S + 67) →
      Wf (UInt64.ofNat k' + o) = (prMS cfg sJ k hk bi.jp hjp).W (UInt64.ofNat k'))
    (hw : IsBWinRB Rw Ks (prMS cfg sJ k hk bi.jp hjp) cfg.key hk' off o Wf hW hW64 Zh sH
      ((prMS cfg sJ k hk bi.jp hjp).hdrLen + 8) eI st cfg.domain hL
      (mCsG U hbij (prMS cfg sJ k hk bi.jp hjp) Lq (cxS cfg.P₀.stageTag Lq h64) cfg.key cfg.domain hs hL
        (Ap.bind (fun a => OC.ret (f a))))
      (mSkG U hbij (prMS cfg sJ k hk bi.jp hjp) Lq (cxS cfg.P₀.stageTag Lq h64) cfg.key cfg.domain hs hL)
      (maskEps (K := K) bi.jp.P.nFunctionals (prMS cfg sJ k hk bi.jp hjp).S) Wd f w)
    (chs : α → List (ι × List (ItF Rw Ks Lq))) (G : QB Lq → Dig)
    (hrun : bi.A.run G = f (Ap.run G)) (hlog : (bi.A.runLog G).2 = (Ap.runLog G).2)
    (hok : GoodOJ (prMS cfg sJ k hk bi.jp hjp) Lq (f (Ap.run G)) →
      Link.fullSq bi.jp.P 0 (f (Ap.run G)).2.slots = Link.shapeSq bi.jp.P 0 bi.jp.P.geom.slots →
      (∀ t ∈ opItems 0 (Link.stpsOps (vSJ (prMS cfg sJ k hk bi.jp hjp) (f (Ap.run G)))),
        ¬ ZK60.B6b.TowerExec.rekeyShaped Rw t) →
      OKRB (L := Lq) Rw Ks (prMS cfg sJ k hk bi.jp hjp) cfg.key hk' off o Wf hW hW64 Zh sH
        ((prMS cfg sJ k hk bi.jp hjp).hdrLen + 8) eI (f (Ap.run G)))
    (hev : evMG (laterChainR lrV2) U cfg.key cfg.domain hs hL k (jcAtH bi fH G) G) :
    evWin (forestJ Rw Ks Lq st hinj hst) (stepsF Rw Ks Lq off Wf hW hW64) Wd Ap chs w G
      ∨ EvXJS cfg.P₀.stageTag Lq 23 h64 hr cfg.key cfg.domain hs hL bi.A G := by
  have hgeo : bi.jp.P.geom = (jpS cfg sJ k).P.geom := by rw [hjp]
  refine SBMp.cbM_coverG U hU hbij (laterChainR lrV2) lrV2 (cxS cfg.P₀.stageTag Lq h64) cfg.key cfg.domain hs hL k bi fH
    (prMS cfg sJ k hk bi.jp hjp) hhl.symm hL20 hL64 (prS_hPm cfg sJ k hk bi.jp hjp)
    (by rw [hjp]; exact SBPar.jpS_hgt cfg sJ k)
    (fun j hj => by
      rw [hjp] at hj ⊢
      refine ⟨SBPar.jpS_hgeom cfg sJ k j hj, ?_⟩
      rw [SBPar.jpS_P] at hj ⊢
      exact SBPar.jPkR_geomL lrV2 _ _ _ _ _ Lq hL20 k j hj)
    hms (EvXJS cfg.P₀.stageTag Lq 23 h64 hr cfg.key cfg.domain hs hL bi.A)
    (mExtL_S cfg.P₀.stageTag Lq 23 h64 hr cfg.key cfg.domain hs hL bi.A)
    (hdecS_bi Lq cfg sJ decOut d0 o0 h0 P k bi hA hhl hgeo (laterChainR lrV2) _)
    (hsqS_bi Lq cfg sJ decOut d0 o0 hL20 hd0 h0 P k bi hA hhl _ rfl (laterChainR lrV2) _)
    Rw Ks hoff hWr hw chs G (fun l _ _ => hRw l) hrun hlog hok hev

end Cov

/-! ## 2. The field at `b4SSw` -/

section Fld

/-- **`M`'s table read at the salted extractor** (the instance's `msX` choice at every block). -/
noncomputable def msXS {K : Type} [Field K] [Algebra GF K] (U : K) (tag : MTag) (Lq : ℕ) (h64 : 64 ≤ Lq) :
    ℕ → Cuts3 Lq → RootsO → List (ℕ × List Fp2) → K :=
  fun _ cu rt ts => Link.msOfTab U 23 (colsG (cxS tag Lq h64) 23 cu.2.1 rt.2.1) ts

theorem msXS_hms {K : Type} [Field K] [Algebra GF K] (U : K) (tag : MTag) (Lq : ℕ) (h64 : 64 ≤ Lq) (k : ℕ)
    (cu : Cuts3 Lq) (rt : RootsO) (ts : List (ℕ × List Fp2)) :
    msXS U tag Lq h64 k cu rt ts = Link.msOfTab U 23 (colsG (cxS tag Lq h64) 23 cu.2.1 rt.2.1) ts := rfl


/-- **THE FIELD `hcM` AT `b4SSw`** (`SBVdS.J7RestS.hcM` without its three unused run guards, at any run prover
computation `Ap`; the bundle's is `AsmInst.runP P (vOCS …)`): at every block `k` and oracle `G`, `evMG (laterChainR
lrV2)` at the oracle-indexed instance gives `M`'s window event or `Xw (.inr (k, .m))`. -/
theorem hcM_SS {Hdr PB Θ : Type} (Lq : ℕ) {R : ClassifyRunPublicP shieldS0}
    (cfg : JDeployedConfigS Hdr PB Θ R) (sJ : ClsStmt Hdr)
    (decOut : ClsStmt Hdr → List UInt8 → Dig → Dig → OC (QB Lq) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
    (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut) (P : OC (QB Lq) Dig (ClsStmt Hdr × JFrames))
    {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K) (ev : (ℕ → K) → ℕ → ℕ → List K → K)
    (xJ : List (QB Lq × Dig) → Option (List UInt8) → ℕ → K)
    {kr : ℕ} {μ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype ι]
    (hR : ShieldU1Run R) (RD : JcRD Lq kr μ ι) (rE QE : ℕ → Cm → ℕ)
    (XE4 : (k : ℕ) → List (QB Lq × Dig) → Option (List UInt8) → Cuts3 Lq → RootsO → (cm : Cm) → Fin (rE k cm)
      → Fin (2 ^ rowLog (jpS cfg sJ k).P cm + QE k cm) → K)
    (Rm : ℕ → Cuts3 Lq → RootsO → ℕ → ℕ → K) (ioIn ioOut : ℕ)
    (msX : ℕ → Cuts3 Lq → RootsO → List (ℕ × List Fp2) → K)
    (h64 : 64 ≤ Lq) (hL2 : 32 + 8 * laterV2.w2.lanes ≤ Lq) (e2 : ℕ)
    (hU : U ^ 2 = algebraMap GF K 7) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (hL20 : 2 ^ 20 ≤ Lq) (hL64 : Lq < 2 ^ 64) (hr : 32 + 8 * (2 * 23 + 4) ≤ Lq)
    (hs : decodeLink (startMsg cfg.domain) = none) (hL : (startMsg cfg.domain).length ≤ Lq)
    (hd0 : d0.2.1.length = 111 ∧ d0.2.2.length = 45) (h0 : o0.1.1 = [])
    (hmsX : ∀ k cu rt ts, msX k cu rt ts = Link.msOfTab U 23 (colsG (cxS cfg.P₀.stageTag Lq h64) 23 cu.2.1 rt.2.1) ts)
    -- the window system (owner J7)
    (Rw : List UInt8 → Bool) (hRw : ∀ l, Rw l = false) (Ks : Option Dig → Prop) [DecidablePred Ks]
    {ιw : Type} (st : ιw → QB Lq) (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none)
    (hk' : Ks cfg.key) (off : Option Dig → UInt64) (Wf : UInt64 → ℕ) (hW : ∀ k, 0 < Wf k)
    (hW64 : ∀ k, Wf k ≤ 2 ^ 64) {α : Type} (Wd : Wins JWin5 ιw (ItF Rw Ks Lq) (QB Lq) Dig α) (Ap : OC (QB Lq) Dig α)
    (chs : α → List (ιw × List (ItF Rw Ks Lq)))
    (o : Fin blocks → UInt64) (Zh : Fin blocks → JOut → List Link.Stp) (sH eI : Fin blocks → ℕ)
    (fk : Fin blocks → α → JOut) (hoff : ∀ k, off cfg.key = o k)
    (hWr : ∀ (k : Fin blocks) k', (prMS cfg sJ k.1 k.2 (jpS cfg sJ k.1) rfl).hdrSq ≤ k' →
      k' < (prMS cfg sJ k.1 k.2 (jpS cfg sJ k.1) rfl).cM + (2 * 23 + 67) →
      Wf (UInt64.ofNat k' + o k) = (prMS cfg sJ k.1 k.2 (jpS cfg sJ k.1) rfl).W (UInt64.ofNat k'))
    (hw : ∀ k : Fin blocks, IsBWinRB Rw Ks (prMS cfg sJ k.1 k.2 (jpS cfg sJ k.1) rfl) cfg.key hk' off (o k) Wf hW hW64
      (Zh k) (sH k) (hdrLenS cfg sJ k.1 + 8) (eI k) st cfg.domain hL
      (mCsG U hbij (prMS cfg sJ k.1 k.2 (jpS cfg sJ k.1) rfl) Lq (cxS cfg.P₀.stageTag Lq h64) cfg.key cfg.domain hs hL
        (Ap.bind (fun a => OC.ret (fk k a))))
      (mSkG U hbij (prMS cfg sJ k.1 k.2 (jpS cfg sJ k.1) rfl) Lq (cxS cfg.P₀.stageTag Lq h64) cfg.key cfg.domain hs hL)
      (maskEps (K := K) (jpS cfg sJ k.1).P.nFunctionals 23) Wd (fk k) (.inr (k, .m)))
    (hrun : ∀ (k : Fin blocks) G, (b4SSw Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2
      k.1).A.run G = fk k (Ap.run G))
    (hlog : ∀ (k : Fin blocks) G, ((b4SSw Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2
      k.1).A.runLog G).2 = (Ap.runLog G).2)
    (hok : ∀ (k : Fin blocks) G, GoodOJ (prMS cfg sJ k.1 k.2 (jpS cfg sJ k.1) rfl) Lq (fk k (Ap.run G)) →
      Link.fullSq (jpS cfg sJ k.1).P 0 (fk k (Ap.run G)).2.slots
        = Link.shapeSq (jpS cfg sJ k.1).P 0 (jpS cfg sJ k.1).P.geom.slots →
      (∀ t ∈ opItems 0 (Link.stpsOps (vSJ (prMS cfg sJ k.1 k.2 (jpS cfg sJ k.1) rfl) (fk k (Ap.run G)))),
        ¬ ZK60.B6b.TowerExec.rekeyShaped Rw t) →
      OKRB (L := Lq) Rw Ks (prMS cfg sJ k.1 k.2 (jpS cfg sJ k.1) rfl) cfg.key hk' off (o k) Wf hW hW64 (Zh k) (sH k)
        (hdrLenS cfg sJ k.1 + 8) (eI k) (fk k (Ap.run G)))
    -- the side-event containment (owner J7c)
    (Xw : JWin5 → (QB Lq → Dig) → Prop)
    (hXw : ∀ (k : Fin blocks) G, EvXJS cfg.P₀.stageTag Lq 23 h64 hr cfg.key cfg.domain hs hL
      (b4SSw Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2 k.1).A G
        → Xw (.inr (k, .m)) G) :
    ∀ (k : Fin blocks) G, evMG (laterChainR lrV2) U cfg.key cfg.domain hs hL k.1
      (jcAtH (jb4At cfg.key cfg.domain hs hL
        (b4SSw Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2) G k.1) (fHS cfg sJ) G) G →
    evWin (forestJ Rw Ks Lq st hinj hst) (stepsF Rw Ks Lq off Wf hW hW64) Wd Ap chs (.inr (k, .m)) G
      ∨ Xw (.inr (k, .m)) G := by
  intro k G hev
  rcases cbM_coverS Lq cfg sJ decOut d0 o0 P U hU hbij hL20 hL64 h64 hr hs hL hd0 h0 k.1 k.2
    (jb4At cfg.key cfg.domain hs hL
      (b4SSw Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2) G k.1)
    (fun G' => b4SSw_run Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2 k.1 G') rfl rfl
    (fun cu rt ts => hmsX k.1 cu rt ts) (fHS cfg sJ) Rw hRw Ks (hoff k) (hWr k) (hw k) chs G (hrun k G) (hlog k G)
    (hok k G) hev with h | h
  · exact Or.inl h
  · exact Or.inr (hXw k G h)

end Fld

/-! ## 3. This lane's premises are satisfiable at S -/

section Sat

/-- **This lane's own premises of `hcM_SS` hold at a concrete instance**: `Lq = 2^20` (J's parameter size) meets
`hL20`, `hL64`, `h64`, `hr`; the default `SBHs2.d0F` meets `hd0`; the empty-header default `SBDc.fxO` meets `h0`;
`msXS` meets `hmsX` (`rfl`); the label rule refusing every label meets `hRw`. -/
theorem ownSat {K : Type} [Field K] [Algebra GF K] (U : K) (tag : MTag) (sc : BlockSrc) :
    2 ^ 20 ≤ 2 ^ 20 ∧ (2 : ℕ) ^ 20 < 2 ^ 64 ∧ 64 ≤ 2 ^ 20 ∧ 32 + 8 * (2 * 23 + 4) ≤ 2 ^ 20
      ∧ ((SBHs2.d0F sc).2.1.length = 111 ∧ (SBHs2.d0F sc).2.2.length = 45) ∧ SBDc.fxO.1.1 = []
      ∧ (∀ k cu rt ts, msXS U tag (2 ^ 20) (by norm_num) k cu rt ts
          = Link.msOfTab U 23 (colsG (cxS tag (2 ^ 20) (by norm_num)) 23 cu.2.1 rt.2.1) ts)
      ∧ (∀ l : List UInt8, (fun _ : List UInt8 => false) l = false) :=
  ⟨le_rfl, by norm_num, by norm_num, by norm_num, SBHs2.d0F_hd0 sc, rfl, fun _ _ _ _ => rfl, fun _ => rfl⟩

end Sat

/-! ## Non-vacuity -/

/-- The component's non-vacuity: the fixture `Lq = 2^20` meets the numeric premises of `hcM_SS` (`hr`: `432 ≤ Lq`);
failure control: `Lq = 431` does not meet `hr`, so the bound is load-bearing. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises n := n = 2 ^ 20
  honestAccepts n := (2 ^ 20 ≤ n ∧ 64 ≤ n ∧ 32 + 8 * (2 * 23 + 4) ≤ n) ∧ ¬ 32 + 8 * (2 * 23 + 4) ≤ 431

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(2 ^ 20 : ℕ), rfl, ⟨le_rfl, by norm_num, by norm_num⟩, by norm_num⟩

end ZK60.Lib.SegmentRun.JRunSoundClosure.SBFm
