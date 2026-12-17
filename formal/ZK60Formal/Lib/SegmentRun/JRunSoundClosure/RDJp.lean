/-
D108, the S bundle's window system (the J7 instance lane), the replay's tower values, piece 4: **the acceptance's
block parameters at S's block instances**, and `FstBatS`'s header conjuncts at S's ACTUAL objects.

The first-rung event `evFirstG` at S's bundle accepts block `k` at `jcJpH (b4 k).jp fH G`, i.e. at the instance's
parameters with only the first rung replaced (`{ (b4 k).jp with first := fH (liftH G) }`), while `FstBatS` and
`BindHdZ` read the profile `pr : JMProf (b4 k).jp` of the instance's own parameters. Here:

* **`bi4F`**: a block instance with its parameters' first rung replaced; `bi4F_A`, `bi4F_P`, `bi4F_srcA`,
  `bi4F_srcH`, `bi4F_srcEval`, `bi4F_hdrLen`, `bi4F_W2` (`rfl`: nothing else changes);
* **`vSJ_congr`**, **`aM_congr`**, **`i0J_congr`**: the run through `M`, `M`'s window and `i0J` read the parameters
  only through `P`, `srcA`, `srcH` and the profile only through `S` and `hdrLen`;
* **`bindHdZ_tr`**: `BindHdZ` moves between two instances with the same prover and the same run through `M`;
* **`hsE_SS`**, **`hsE_SSw`**, **`hsE_SSwF`**: the source-evaluation value equation `hsE` of `RDFz` holds by `rfl` at
  S's block instances `b4SS`, at `b4SSw` and at `b4SSw` with any first rung (the acceptance's parameters); likewise
  `hP`, `hsA`, `hsH` (`hP_SSwF`, `hsA_SSwF`, `hsH_SSwF`);
* **`fstHdr_SS`**: `RDFz.fstHdr_SA` at S's block instance `b4SSw .. k` with the acceptance at
  `{ (b4SSw .. k).jp with first := fR }`, the run equation `hA` discharged (`SBLs.b4SSw_run`) and every conclusion
  stated at the instance's own profile `prMS cfg sJ k hkb (b4SSw .. k).jp rfl` (the `pr` `FstBatS` reads).

Named premises (none carries a conclusion): as `RDFz.fstHdr_SA` less `hA`, `hP`, `hsA`, `hsH`, `hsE` (all discharged
here); `hop` (the bind window's per-block list reader), `hhd` (its heads) remain value equations of the window
instance. No probability bound; the constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `M`'s window at equal header lengths agrees (`aM`'s arithmetic at
`hdrLen = 5`); failure control: one more header operation moves it.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RDFz
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBLs
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.RDJp

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.ProtocolClassify
open ZK60.Exec.Link (sqN)
open ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.Lib ZK60.Lib.SegmentRun ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Circuit (GF)
open ZK60.B6b.TowerExec (NIt NItB FirstBlock BlockSrc FirstRungP BlockCfg Role)
open ZK60.Lib.SegmentRun.JTower (JHd bindAb nHeads i0J)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (Wins)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Base (BlkInst4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatZB (BindHdZ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatSZ (hdBS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSWf (WfS offS)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.InstalledReceiptLaw (JFrames)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0 shieldShape)
open ZK60.RunShape.ShieldU1 (ShieldU1Run)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBVer (LaterCh JAccWG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHBr (vOCS hdrLenS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBInst (jpS fOutT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (pDS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.D4R (JcRD)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBVd (b4SS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBLs (b4SSw)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AsmJ (jcLyJ jcLayJ)

/-! ## 1. A block instance with its first rung replaced -/

section Gen

variable {K : Type} [Field K] [Algebra GF K] {L : ℕ} {SrcC FP : Type} {S : ZK60.Block.BlockShape}
  {Ct Cw Cg Cj Cd Cf : Type} {Lay : ZK60.Layout.W16Layout S Ct Cw Cg Cj Cd Cf}

/-- **Block instance `bi` with its parameters' first rung `fR`**, every other field unchanged. -/
def bi4F (bi : BlkInst4 K L SrcC FP S Lay) (fR : SrcC → FirstBlock FP) : BlkInst4 K L SrcC FP S Lay :=
  { bi with jp := { bi.jp with first := fR } }

variable (bi : BlkInst4 K L SrcC FP S Lay) (fR : SrcC → FirstBlock FP)

theorem bi4F_jp : (bi4F bi fR).jp = { bi.jp with first := fR } := rfl
theorem bi4F_A : (bi4F bi fR).A = bi.A := rfl
theorem bi4F_P : (bi4F bi fR).jp.P = bi.jp.P := rfl
theorem bi4F_srcA : (bi4F bi fR).jp.srcA = bi.jp.srcA := rfl
theorem bi4F_srcH : (bi4F bi fR).jp.srcH = bi.jp.srcH := rfl
theorem bi4F_srcEval : (bi4F bi fR).jp.srcEval = bi.jp.srcEval := rfl
theorem bi4F_hdrLen : (bi4F bi fR).hdrLen = bi.hdrLen := rfl
theorem bi4F_W2 : (bi4F bi fR).W2Good = bi.W2Good := rfl

/-- **The run through `M` reads the parameters only through `P`, `srcA`, `srcH` and the profile only through `S`.** -/
theorem vSJ_congr {J1 J2 : JParams SrcC FP} (pr1 : JMProf J1) (pr2 : JMProf J2) (hP : J1.P = J2.P)
    (hA : J1.srcA = J2.srcA) (hH : J1.srcH = J2.srcH) (hS : pr1.S = pr2.S) (o : JOut) : vSJ pr1 o = vSJ pr2 o := by
  unfold vSJ
  rw [hP, hA, hH, hS]

/-- **`M`'s window reads the parameters only through `P` and the profile only through `hdrLen`.** -/
theorem aM_congr {J1 J2 : JParams SrcC FP} (pr1 : JMProf J1) (pr2 : JMProf J2) (hP : J1.P = J2.P)
    (hl : pr1.hdrLen = pr2.hdrLen) : pr1.aM = pr2.aM := by
  unfold JMProf.aM
  rw [hP, hl]

/-- **`i0J` likewise.** -/
theorem i0J_congr {J1 J2 : JParams SrcC FP} (pr1 : JMProf J1) (pr2 : JMProf J2) (hP : J1.P = J2.P)
    (hA : J1.srcA = J2.srcA) (hH : J1.srcH = J2.srcH) (hS : pr1.S = pr2.S) (o : JHd) : i0J pr1 o = i0J pr2 o := by
  unfold i0J
  rw [vSJ_congr pr1 pr2 hP hA hH hS]

variable [Fintype K] [DecidableEq K] in
/-- **`BindHdZ` moves between two instances with the same prover and the same run through `M`.** -/
theorem bindHdZ_tr (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] {ι W α : Type}
    (Wf : UInt64 → ℕ) (a₁ : ℕ) (key : Option Dig) (off : Option Dig → UInt64) (bi1 bi2 : BlkInst4 K L SrcC FP S Lay)
    (pr1 : JMProf bi1.jp) (pr2 : JMProf bi2.jp) (hA : bi1.A = bi2.A) (hv : ∀ o, vSJ pr1 o = vSJ pr2 o)
    (Wd : Wins W ι (ItF R Ks L) (QB L) Dig α) (wB : W) (Ar : OC (QB L) Dig α) (G : QB L → Dig)
    (h : BindHdZ R Ks Wf a₁ key off bi1 pr1 Wd wB Ar G) : BindHdZ R Ks Wf a₁ key off bi2 pr2 Wd wB Ar G := by
  unfold BindHdZ at h ⊢
  rw [← hA, ← hv]
  exact h

end Gen

/-! ## 2. The value equations at S's block instances -/

section AtS

variable {Hdr PB Θ : Type} (Lq : ℕ) {R : ClassifyRunPublicP shieldS0}
  (cfg : JDeployedConfigS Hdr PB Θ R) (sJ : ClsStmt Hdr)
  (decOut : ClsStmt Hdr → List UInt8 → Dig → Dig → OC (QB Lq) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
  (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut) (Pr : OC (QB Lq) Dig (ClsStmt Hdr × JFrames))
  {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K) (ev : (ℕ → K) → ℕ → ℕ → List K → K)
  (xJ : List (QB Lq × Dig) → Option (List UInt8) → ℕ → K)
  {kr' : ℕ} {μ ι' : Type} [Fintype μ] [DecidableEq μ] [Fintype ι']
  (hR : ShieldU1Run R) (RD : JcRD Lq kr' μ ι') (rE QE : ℕ → Cm → ℕ)
  (XE4 : (k : ℕ) → List (QB Lq × Dig) → Option (List UInt8) → Cuts3 Lq → RootsO → (cm : Cm) → Fin (rE k cm)
    → Fin (2 ^ rowLog (jpS cfg sJ k).P cm + QE k cm) → K)
  (Rm : ℕ → Cuts3 Lq → RootsO → ℕ → ℕ → K) (ioIn ioOut : ℕ)
  (msX : ℕ → Cuts3 Lq → RootsO → List (ℕ × List Fp2) → K)
  (h64 : 64 ≤ Lq) (hL2 : 32 + 8 * laterV2.w2.lanes ≤ Lq) (e2 : ℕ)

/-- S's block instances `b4SS ..`. -/
local notation "BS" => b4SS Lq cfg sJ decOut d0 o0 Pr U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX
/-- S's block instances with the salted W2 goodness `b4SSw ..`. -/
local notation "BW" => b4SSw Lq cfg sJ decOut d0 o0 Pr U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2

/-- **`hsE` at `b4SS`** (`rfl`). -/
theorem hsE_SS (k : ℕ) : (BS k).jp.srcEval = (jpS cfg sJ k).srcEval := rfl

/-- **`hsE` at `b4SSw`** (`rfl`). -/
theorem hsE_SSw (k : ℕ) : (BW k).jp.srcEval = (jpS cfg sJ k).srcEval := rfl

/-- **`hsE` at the acceptance's parameters** (`b4SSw` with any first rung; `rfl`). -/
theorem hsE_SSwF (k : ℕ) (fR : BlockSrc → FirstBlock FirstRungP) :
    (bi4F (BW k) fR).jp.srcEval = (jpS cfg sJ k).srcEval := rfl

theorem hP_SSwF (k : ℕ) (fR : BlockSrc → FirstBlock FirstRungP) : (bi4F (BW k) fR).jp.P = (jpS cfg sJ k).P := rfl

theorem hsA_SSwF (k : ℕ) (fR : BlockSrc → FirstBlock FirstRungP) :
    (bi4F (BW k) fR).jp.srcA = (jpS cfg sJ k).srcA := rfl

theorem hsH_SSwF (k : ℕ) (fR : BlockSrc → FirstBlock FirstRungP) :
    (bi4F (BW k) fR).jp.srcH = (jpS cfg sJ k).srcH := rfl

/-- The two profiles (the acceptance's parameters, the instance's) have the same header length. -/
theorem prF_hdrLen (k : ℕ) (hkb : k < blocks) (fR : BlockSrc → FirstBlock FirstRungP) :
    (SBHs2.prMS cfg sJ k hkb (bi4F (BW k) fR).jp rfl).hdrLen = (SBHs2.prMS cfg sJ k hkb (BW k).jp rfl).hdrLen :=
  (SBHs2.prS_hdrLen cfg sJ k hkb _ rfl).trans (SBHs2.prS_hdrLen cfg sJ k hkb _ rfl).symm

/-- `M`'s window agrees at the two profiles. -/
theorem prF_aM (k : ℕ) (hkb : k < blocks) (fR : BlockSrc → FirstBlock FirstRungP) :
    (SBHs2.prMS cfg sJ k hkb (bi4F (BW k) fR).jp rfl).aM = (SBHs2.prMS cfg sJ k hkb (BW k).jp rfl).aM :=
  aM_congr _ _ (bi4F_P (BW k) fR) (prF_hdrLen Lq cfg sJ decOut d0 o0 Pr U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64
    hL2 e2 k hkb fR)

/-- The run through `M` agrees at the two profiles. -/
theorem prF_vSJ (k : ℕ) (hkb : k < blocks) (fR : BlockSrc → FirstBlock FirstRungP) (o : JOut) :
    vSJ (SBHs2.prMS cfg sJ k hkb (bi4F (BW k) fR).jp rfl) o = vSJ (SBHs2.prMS cfg sJ k hkb (BW k).jp rfl) o :=
  vSJ_congr _ _ (bi4F_P (BW k) fR) (bi4F_srcA (BW k) fR) (bi4F_srcH (BW k) fR) rfl o

variable (Ks : Option Dig → Prop) [DecidablePred Ks]
  (gO kr m2 wB : ℕ) (lat : List ℕ) (kO : Dig)
  (hW : ∀ c, 0 < WfS (jIncPart (pDS cfg)).sq gO kr m2 wB lat c)
  (hW64 : ∀ c, WfS (jIncPart (pDS cfg)).sq gO kr m2 wB lat c ≤ 2 ^ 64)
  (key : Option Dig) (hk : Ks key) (hkey : key ≠ some kO) {α : Type} (opB : α → List Op) (sHdB e n : ℕ)
variable {W ι : Type} (Wd : Wins W ι (ItF (fun _ => false) Ks Lq) (QB Lq) Dig α) (wB' : W) (Ar : OC (QB Lq) Dig α)
  (G : QB Lq → Dig)

include hkey in
/-- **`FstBatS`'S HEADER CONJUNCTS AT S'S BLOCK INSTANCE `b4SSw .. k`** with the acceptance at the instance's
parameters with any first rung `fR` (the form `evFirstG` gives), every conclusion at the instance's own profile
`prMS cfg sJ k hkb (b4SSw .. k).jp rfl`; `hA`, `hP`, `hsA`, `hsH`, `hsE` discharged. -/
theorem fstHdr_SS (hL20 : 2 ^ 20 ≤ Lq) (hL64 : Lq < 2 ^ 64) (hd0 : d0.2.1.length = 111 ∧ d0.2.2.length = 45)
    (h0 : o0.1.1 = []) (k : ℕ) (hkb : k < blocks) (fR : BlockSrc → FirstBlock FirstRungP)
    (hop : opB (Ar.run G) = ((vOCS Lq cfg sJ decOut d0 o0 (Pr.run G)).run G).1.2.1.getD k [])
    (hhd : Wd.heads wB' = hdBS (fun _ => false) Ks Lq (WfS (jIncPart (pDS cfg)).sq gO kr m2 wB lat) hW hW64
      (offS kO (jIncPart (pDS cfg)).sq gO) key hk opB sHdB e n)
    (hsHd : sHdB + 265 * k = (SBHs2.prMS cfg sJ k hkb (BW k).jp rfl).aM + 8)
    (he : e = (SBHs2.prMS cfg sJ k hkb (BW k).jp rfl).aM + 2 * 23 + 72)
    (hn : (SBHs2.prMS cfg sJ k hkb (BW k).jp rfl).aM + 2 * 23 + 231 ≤ n)
    (LC : (HIn → Dig) → LaterCh) (hs : decodeLink (startMsg cfg.domain) = none)
    (hL : (startMsg cfg.domain).length ≤ Lq) (bga : Fp2 × Fp2 × Fp2) (rs : List SlotRec) (acc : Acc)
    (hw : JAccWG LC cfg.key cfg.domain { (BW k).jp with first := fR } k (hdrLenS cfg sJ k) G ((BW k).A.run G) bga
      rs acc)
    (o : JHd) (ho : o.jo = (BW k).A.run G) (ha : o.aRoot = ((BW k).A.run G).2.aRoot)
    (hh : o.hRoot = ((BW k).A.run G).2.hRoot)
    (hva : o.va = acc.claims.a.map Block.ZClaim.value)
    (hvh : o.vh = acc.claims.h.map Block.ZClaim.value ++ [Fp2.zero]) :
    i0J (SBHs2.prMS cfg sJ k hkb (BW k).jp rfl) o = (SBHs2.prMS cfg sJ k hkb (BW k).jp rfl).aM + 2 * 23 + 73
      ∧ o.jo.2.aRoot = o.aRoot ∧ o.jo.2.hRoot = o.hRoot
      ∧ acc.claims.a.map Block.ZClaim.value = o.va ∧ acc.claims.h.map Block.ZClaim.value ++ [Fp2.zero] = o.vh
      ∧ 156 = o.va.length + o.vh.length
      ∧ ∃ (Z : List Link.Stp) (rB : List (NItB (fun _ => false) Lq)),
        Link.stpsOps Z = Link.stpsOps (vSJ (SBHs2.prMS cfg sJ k hkb (BW k).jp rfl) o.jo)
        ∧ Link.StpOK (fun c => WfS (jIncPart (pDS cfg)).sq gO kr m2 wB lat (c + offS kO (jIncPart (pDS cfg)).sq gO key))
          0 (Z ++ (bindAb o ++ [.sq 156]))
        ∧ (Wd.heads wB' (Ar.run G)).map Subtype.val
          = nHeads (fun _ => false) Lq key 0 (Z ++ (bindAb o ++ [.sq 156])) ++ rB := by
  have hAM := prF_aM Lq cfg sJ decOut d0 o0 Pr U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2 k hkb fR
  have hrun : (bi4F (BW k) fR).A.run G = fOutT o0 k ((vOCS Lq cfg sJ decOut d0 o0 (Pr.run G)).run G) :=
    SBLs.b4SSw_run Lq cfg sJ decOut d0 o0 Pr U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2 k G
  obtain ⟨h1, h2, h3, h4, h5, h6, Z, rB, hZ, hok, hhds⟩ := RDFz.fstHdr_SA Lq cfg sJ decOut d0 o0 Ks gO kr m2 wB lat kO
    hW hW64 key hk hkey opB sHdB e n (bi4F (BW k) fR) Wd wB' Ar G hL20 hL64 hd0 h0 k hkb (Pr.run G) hrun hop
    (hP_SSwF Lq cfg sJ decOut d0 o0 Pr U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2 k fR)
    (hsA_SSwF Lq cfg sJ decOut d0 o0 Pr U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2 k fR)
    (hsH_SSwF Lq cfg sJ decOut d0 o0 Pr U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2 k fR)
    (hsE_SSwF Lq cfg sJ decOut d0 o0 Pr U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2 k fR)
    hhd (by rw [hAM]; exact hsHd) (by rw [hAM]; exact he) (by rw [hAM]; exact hn) LC hs hL bga rs acc hw o ho ha hh
    hva hvh
  refine ⟨?_, h2, h3, h4, h5, h6, Z, rB, ?_, hok, hhds⟩
  · rw [← i0J_congr (SBHs2.prMS cfg sJ k hkb (bi4F (BW k) fR).jp rfl) (SBHs2.prMS cfg sJ k hkb (BW k).jp rfl)
      (bi4F_P (BW k) fR) (bi4F_srcA (BW k) fR) (bi4F_srcH (BW k) fR) rfl o, ← hAM]
    exact h1
  · rw [hZ, prF_vSJ Lq cfg sJ decOut d0 o0 Pr U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2 k hkb fR]

end AtS

/-! ## Non-vacuity -/

section NonVac

/-- `M`'s window arithmetic at equal header lengths `5` (sixteen root operations, no slot). -/
theorem fxAM_ok : (5 : ℕ) + 16 + 0 = 5 + 16 + 0 := rfl

/-- **Failure control**: one more header operation moves the window. -/
theorem fxAM_bad : (5 : ℕ) + 1 + 16 + 0 ≠ 5 + 16 + 0 := by decide

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ × ℕ
  premises p := p.1 = p.2
  honestAccepts p := p.1 + 16 = p.2 + 16 ∧ p.1 + 1 + 16 ≠ p.2 + 16

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(5, 5), rfl, rfl, by decide⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.RDJp
