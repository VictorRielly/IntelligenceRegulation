/-
Profile J v2 (D109), lane J7b, work item 5 of session 14: **J7's block `Rel` window meets `SBFl.hcRel_SS`'s `hw` form**.

`BatWn.hwRel_wdJT` (the window system's lane) gives block `k`'s `Rel` window of `WdAsmJ.wdJT gS g` as
`IsBUWinRB … 5 (sqAt U (defSx … (DS i)) …) (sqSk (defSx … (DS i))) (scEps 80)` whenever `g k .rel` is `wDef … 5 DS 80`.
**`hwRel_SS`** instantiates it at `pr := prMS`, `kB := cfg.key`, `domain := cfg.domain` and `DS := SBFrR.DSF` (the
finding J7b-hdr1's restricted schedule) and states the result in exactly `SBFl.hcRel_SS`'s `hw` form (with
`sk k := fun i => sqSk (defSx …)`, `εmax k := scEps 80`, `Wd := wdJT gS g`). So the two lanes' `Rel` forms agree; no mismatch.

No premise carries a conclusion: `hg` (the window family's `Rel` entry) and `hc` (the window root at the run's start)
are the window system's data equations (`BatWn.gRunS_rel` gives `hg` by `rfl`). No probability bound.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `BatWn`'s.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBFl
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatWn
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SBRw

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.ProtocolClassify
open ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.Lib ZK60.Lib.SegmentRun ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Circuit (GF gP)
open ZK60.B6b.TowerExec (FirstBlock BlockSrc FirstRungP)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0 shieldShape)
open ZK60.RunShape.ShieldU1 (ShieldU1Run famsLogUpW16U1)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.InstalledReceiptLaw (JFrames)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2 laterChainR)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Base (BlkInst4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.D4R (JcRD jcDof4R jcDofAR)
open ZK60.Exec.Block.Join.W16U1
open ZK60.Exec.Block.Join.W16U1.Help (spHU1 HGdU1)
open ZK60.Exec.Block.Join.W16U1.Look (AlkU1 TU1 mlkU1 SgIxU1 PrIxU1 TbIxU1)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (Wins)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt (stepsF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF forestJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBRB (IsBWinRB OKRB)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBURB (IsBUWinRB)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBKind
open ZK60.Lib.SegmentRun.JTowerSound.BindEvJ (evWin)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Run (jcAtH jcJpH)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Blk4 (jcAt4H)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBVer (LaterCh evRelG evLkG JBlockAccG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBRc (EvHlpJG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBPo2 (d4R)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBFr (DRb DHb)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBFz (drawF drawF_hdr1 drawF_mem drawF_van gd_of_drawF rs_some_of_acc)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBPo3 (bS bS_hsl bS_hdef bS_hNs bS_hdec)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHs2 (prMS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHBr (vOCS fHS hdrLenS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBInst (jpS jpS_hlc fOutT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBLs (b4SSw b4SSw_run)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinJ4 (jb4At)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBind (JWin5)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBFrR (DSF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AsmJ (jcLyJ jcLayJ jcLyJ_mem)
open ZK60.Layout (W16Layout)
open scoped ENNReal
open ZK60.Lib.SegmentRun.JRunSoundClosure.WdRunJ (wDef defSx)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WdAsmJ (wdJT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBind (JBW8)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSc (scEps)

section FldRel

variable {Hdr PB Θ : Type} (Lq : ℕ) {R : ClassifyRunPublicP shieldS0}
  (cfg : JDeployedConfigS Hdr PB Θ R) (sJ : ClsStmt Hdr)
  (decOut : ClsStmt Hdr → List UInt8 → Dig → Dig → OC (QB Lq) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
  (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut) (P : OC (QB Lq) Dig (ClsStmt Hdr × JFrames))
  {K : Type} [Field K] [Algebra GF K] [Fintype K] [DecidableEq K] (U : K) (ev : (ℕ → K) → ℕ → ℕ → List K → K)
  (xJ : List (QB Lq × Dig) → Option (List UInt8) → ℕ → K)
  {kr : ℕ} {μ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype ι]
  (hR : ShieldU1Run R) (RD : JcRD Lq kr μ ι) (rE QE : ℕ → Cm → ℕ)
  (XE4 : (k : ℕ) → List (QB Lq × Dig) → Option (List UInt8) → Cuts3 Lq → RootsO → (cm : Cm) → Fin (rE k cm)
    → Fin (2 ^ rowLog (jpS cfg sJ k).P cm + QE k cm) → K)
  (Rm : ℕ → Cuts3 Lq → RootsO → ℕ → ℕ → K)
  (msX : ℕ → Cuts3 Lq → RootsO → List (ℕ × List Fp2) → K)
  (h64 : 64 ≤ Lq) (hL2 : 32 + 8 * laterV2.w2.lanes ≤ Lq) (e2 : ℕ)

/-- **J7's block `Rel` window in `SBFl.hcRel_SS`'s `hw` form at block `k`** (`BatWn.hwRel_wdJT` at `pr := prMS`,
`kB := cfg.key`, `domain := cfg.domain`, `DS := SBFrR.DSF`). -/
theorem hwRel_SS (hcard : 78 < Fintype.card K)
    (hs : decodeLink (startMsg cfg.domain) = none) (hL : (startMsg cfg.domain).length ≤ Lq)
    (Rw : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks]
    {ιw : Type} (st : ιw → QB Lq) (c : ιw) (hc : st c = (cfg.key, ⟨startMsg cfg.domain, hL⟩))
    (hk' : Ks cfg.key) (off : Option Dig → UInt64) (Wf : UInt64 → ℕ) (hW : ∀ k, 0 < Wf k)
    (hW64 : ∀ k, Wf k ≤ 2 ^ 64) {α : Type} (Ap : OC (QB Lq) Dig α)
    (o : Fin blocks → UInt64) (Zh : Fin blocks → JOut → List Link.Stp) (sH eI : Fin blocks → ℕ)
    (fk : Fin blocks → α → JOut)
    (gS : CBStW.JStW4 → Wins Unit ιw (ItF Rw Ks Lq) (QB Lq) Dig α)
    (g : Fin blocks → JBW8 → Wins Unit ιw (ItF Rw Ks Lq) (QB Lq) Dig α) (k : Fin blocks)
    (hg : g k .rel = wDef U Rw Ks (prMS cfg sJ k.1 k.2 (jpS cfg sJ k.1) rfl) cfg.key hk' off (o k) Wf hW hW64 (Zh k)
      (sH k) (eI k) c (fk k) Ap cfg.domain hs hL 5
      (DSF U (bS Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm msX h64 hL2 e2 k.1) (SBHg.b4SSw_hdr Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm cfg.P₀.ioIn cfg.P₀.ioOut msX h64 hL2 e2 k.1) (jpS_hlc cfg sJ k.1) RD (rE k.1) (QE k.1) (XE4 k.1) hcard) 80) :
    IsBUWinRB Rw Ks (prMS cfg sJ k.1 k.2 (jpS cfg sJ k.1) rfl) cfg.key hk' off (o k) Wf hW hW64 (Zh k) (sH k)
      ((prMS cfg sJ k.1 k.2 (jpS cfg sJ k.1) rfl).hdrLen + (jRootHdr (jpS cfg sJ k.1).srcA (jpS cfg sJ k.1).srcH).posH + 1) (eI k) st cfg.domain hL (4 + 1)
      (fun i => sqAt U ((DSF U (bS Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm msX h64 hL2 e2 k.1) (SBHg.b4SSw_hdr Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm cfg.P₀.ioIn cfg.P₀.ioOut msX h64 hL2 e2 k.1) (jpS_hlc cfg sJ k.1) RD (rE k.1) (QE k.1) (XE4 k.1) hcard i).ks.map
        (defSqR (jRootHdr (jpS cfg sJ k.1).srcA (jpS cfg sJ k.1).srcH) (jpS cfg sJ k.1).P (prMS cfg sJ k.1 k.2 (jpS cfg sJ k.1) rfl).hdrLen (absOfC (chainEncB cfg.key cfg.domain hs Lq hL)) (DSF U (bS Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm msX h64 hL2 e2 k.1) (SBHg.b4SSw_hdr Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm cfg.P₀.ioIn cfg.P₀.ioOut msX h64 hL2 e2 k.1) (jpS_hlc cfg sJ k.1) RD (rE k.1) (QE k.1) (XE4 k.1) hcard i).Φ (DSF U (bS Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm msX h64 hL2 e2 k.1) (SBHg.b4SSw_hdr Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm cfg.P₀.ioIn cfg.P₀.ioOut msX h64 hL2 e2 k.1) (jpS_hlc cfg sJ k.1) RD (rE k.1) (QE k.1) (XE4 k.1) hcard i).dg))
        (Ap.bind (fun a => OC.ret (fk k a))))
      (fun i => sqSk (defSx (prMS cfg sJ k.1 k.2 (jpS cfg sJ k.1) rfl) cfg.key cfg.domain hs hL
        (DSF U (bS Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm msX h64 hL2 e2 k.1) (SBHg.b4SSw_hdr Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm cfg.P₀.ioIn cfg.P₀.ioOut msX h64 hL2 e2 k.1) (jpS_hlc cfg sJ k.1) RD (rE k.1) (QE k.1) (XE4 k.1) hcard i)))
      (scEps 80) (wdJT gS g) (fk k) (.inr (k, .rel)) :=
  BatWn.hwRel_wdJT (U := U) (R := Rw) (Ks := Ks) (pr := prMS cfg sJ k.1 k.2 (jpS cfg sJ k.1) rfl) (kB := cfg.key)
    (hk := hk') (off := off) (o := o k) (Wf := Wf) (hW := hW) (hW64 := hW64) (Zh := Zh k) (sH := sH k) (eI := eI k)
    (c := c) (f := fk k) (Ap := Ap) (domain := cfg.domain) (hs := hs) (hL := hL)
    (DSF U (bS Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm msX h64 hL2 e2 k.1) (SBHg.b4SSw_hdr Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm cfg.P₀.ioIn cfg.P₀.ioOut msX h64 hL2 e2 k.1) (jpS_hlc cfg sJ k.1) RD (rE k.1) (QE k.1) (XE4 k.1) hcard)
    st hc gS g k hg

end FldRel

/-! ## Non-vacuity -/

/-- The component's non-vacuity: `BatWn`'s (no probability bound). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := BatWn.nonVacuitySpec.Fixture
  premises x := BatWn.nonVacuitySpec.premises x
  honestAccepts x := BatWn.nonVacuitySpec.honestAccepts x

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  BatWn.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.SBRw
