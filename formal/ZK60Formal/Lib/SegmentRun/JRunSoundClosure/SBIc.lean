/-
Profile J v2 (D109), the J7 bundle at S, work item 1: **`hEvalN` at S's block instances (the IO agreement
discharged) and the field `hcSc` of `SBVdS.J7RestS` at `SBLs.b4SSw`**.

S's block instances are fixed here at the bundle's data evaluation `ev := Stages.jcsEv` (the final instance's) and
the endpoint matrices laid out from J's matrix (`SBIb.XE4S`, rows `SBIb.rES`, pads `SBIb.QES`), `XE4Sk`:

* `jPkR_epS` (`endpointLogN = 14` at every block of `jPkR lr …`), **`hIOS`** (`SBIb.hIOC_U1` at S's block `k < 26`),
  **`hEvalNS`** (`SlotEvalN` of S's four-cut instance at every cut: `SBIb.jcHEval4_polySC` with `hAH :=
  D4R.jcHAHR`, `hIO := hIOS`);
* **`cbSc_coverS`**: `SBRk.cbSc_cover4G` at S's block `k` with `hpolyC` (`defineS_polyC`), `hEvalN` (`hEvalNS`),
  `hdeg` (`EvJ4.jcHdeg4_polyS`) and every instance premise (`SBIs`) discharged;
* **`hcSc_SS`**: the field without its three unused run guards, at any run prover computation `Ap` (`Or.inl`).

Named inputs (none carries a conclusion; owners): the window system's data (J7: `Rw`, `hRw`, `Ks`, `st`, `hinj`, `hst`,
`hk'`, `off`, `Wf`, `hW`, `hW64`, `Wd`, `Ap`, `chs`, per block `o`, `Zh`, `sH`, `eI`, `sk`, `εmax`, `fk`, `hoff`, `hWr`,
`hw`, `hrun`, `hlog`, `hok`); this lane's instance choices `hlin`, `hd0`, `h0` (satisfiable: `SBPo3.ownSatPo`,
`SBHs2.d0F_hd0`); the public-configuration fact **`hio : 32 ≤ cfg.P₀.ioIn ∧ 32 ≤ cfg.P₀.ioOut`** (the endpoint
matrices' mask rows clear the 32 data rows; `130`, `128` at the deployed configuration: `ioSatS`). No probability
bound; the constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the deployed configuration's IO rows meet `hio` (`130`, `128`); failure
control: a mask row `31` would not.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBIb
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBFl
import ZK60Formal.Lib.SegmentRun.JPrivacy.DeployedV2Inst
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SBIc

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
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule lrV2 laterChainR jPkR)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Base (BlkInst4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.D4R (JcRD jcDof4R jcCsAHR jcHAHR)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Pfx (xc4J)
open ZK60.Exec.Block.Join.W16U1
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (Wins)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt (stepsF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF forestJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBRB (IsBWinRB OKRB)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBKind
open ZK60.Lib.SegmentRun.JTowerSound.BindEvJ (evWin)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Blk4 (jcAt4H)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBVer (LaterCh evScG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBPo3 (bS bS_hsl bS_hdef bS_hNs bS_hdec)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHs2 (prMS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHBr (vOCS fHS hdrLenS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBInst (jpS jpS_hlc fOutT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBLs (b4SSw b4SSw_run)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Sc (blockSchedXR4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBind (JWin5)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AsmJ (jcLyJ jcLayJ jcPbJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages (jcsEv)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBIb (XE4S rES QES)
open scoped ENNReal

/-! ## 1. The endpoint row log at a leaf rule -/

section Pk

variable (lr : LeafRule) (tag : MTag) (ioIn ioOut : ℕ)
  (co : (HIn → Dig) → Cm → List Block.ZClaim → Tr → Except String Unit) (Rp : ClassifyRunPublicP shieldS0)

/-- **The endpoint row log at a leaf rule**: `endpointLogN = 14` at every block. -/
theorem jPkR_epS (k : ℕ) : (jPkR lr tag ioIn ioOut co Rp k).endpointLogN = 14 := by
  obtain ⟨Ly, Pb, e⟩ := SBInst.jPkR_cov lr tag ioIn ioOut co Rp k
  rw [e]
  rfl

end Pk

/-! ## 2. `hEvalN` at S -/

section EvalS

variable {Hdr PB Θ : Type} (Lq : ℕ) {R : ClassifyRunPublicP shieldS0}
  (cfg : JDeployedConfigS Hdr PB Θ R) (sJ : ClsStmt Hdr)
  (decOut : ClsStmt Hdr → List UInt8 → Dig → Dig → OC (QB Lq) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
  (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut) (P : OC (QB Lq) Dig (ClsStmt Hdr × JFrames))
  {K : Type} [Field K] [Algebra GF K] [Fintype K] [DecidableEq K] (U : K)
  (xJ : List (QB Lq × Dig) → Option (List UInt8) → ℕ → K)
  {kr : ℕ} {μ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype ι]
  (hR : ShieldU1Run R) (RD : JcRD Lq kr μ ι)
  (Rm : ℕ → Cuts3 Lq → RootsO → ℕ → ℕ → K)
  (msX : ℕ → Cuts3 Lq → RootsO → List (ℕ × List Fp2) → K)
  (h64 : 64 ≤ Lq) (hL2 : 32 + 8 * laterV2.w2.lanes ≤ Lq) (e2 : ℕ)

/-- **S's endpoint matrices**: `SBIb.XE4S` at block `k`'s parameters and the configuration's IO rows. -/
noncomputable abbrev XE4Sk : (k : ℕ) → List (QB Lq × Dig) → Option (List UInt8) → Cuts3 Lq → RootsO → (cm : Cm)
    → Fin (rES cfg.P₀.ioIn cfg.P₀.ioOut cm) → Fin (2 ^ rowLog (jpS cfg sJ k).P cm + QES cm) → K :=
  fun k => XE4S (jpS cfg sJ k).P (rES cfg.P₀.ioIn cfg.P₀.ioOut) QES xJ k cfg.P₀.ioIn cfg.P₀.ioOut

/-- **S's block instance `k` at the final choices** (`ev := jcsEv`, the endpoint matrices `XE4Sk`). -/
noncomputable abbrev bSS (k : ℕ) : BlkInst4 K Lq BlockSrc FirstRungP (shieldShape (jcLyJ k)) (jcLayJ k) :=
  bS Lq cfg sJ decOut d0 o0 P U jcsEv xJ hR RD (fun _ => rES cfg.P₀.ioIn cfg.P₀.ioOut) (fun _ => QES)
    (XE4Sk Lq cfg sJ xJ) Rm msX h64 hL2 e2 k

include hR in
/-- **The IO agreement at S's block `k`** (at canonical challenges). -/
theorem hIOS (hU : U ^ 2 = algebraMap GF K 7) (hio : 32 ≤ cfg.P₀.ioIn ∧ 32 ≤ cfg.P₀.ioOut) (k : ℕ) (hk : k < 26) :
    ∀ cu c4 jr rt, SBIb.JcIOAgreeC U (jpS cfg sJ k).P jcsEv k (xJ c4 jr)
      (jcDof4R (jpS cfg sJ k).P (jpS_hlc cfg sJ k) RD (rES cfg.P₀.ioIn cfg.P₀.ioOut) QES (XE4Sk Lq cfg sJ xJ k)
        cu c4 jr rt) := by
  have hep : (jpS cfg sJ k).P.endpointLogN = 14 := by
    rw [SBPar.jpS_P]
    exact jPkR_epS lrV2 _ _ _ _ _ k
  exact SBIb.hIOC_U1 U hU (jpS cfg sJ k).P (jpS_hlc cfg sJ k) RD xJ k (jcLyJ k).cnA (jcLyJ k).cnM cfg.P₀.ioIn
    cfg.P₀.ioOut (ZK60.Exec.Block.Join.W16U1.Tab.pubsU1 (jcPbJ hR k) (shdP_bitLay (jcLyJ k)) (shdP_w16Pub (jcLyJ k) (jcPbJ hR k))
      (shieldShape (jcLyJ k)).nG)
    (by rw [SBPar.jpS_P]; exact SBPo3.jPkR_defS lrV2 _ _ _ _ _ R cfg.hStmt₀ hR k hk)
    (by rw [hep]; norm_num) (by rw [hep]; norm_num) (by rw [hep]; exact hio.1) (by rw [hep]; exact hio.2)

/-- **`hEvalN` AT S'S BLOCK `k`**: `SlotEvalN` of the four-cut instance at every cut (the IO agreement discharged). -/
theorem hEvalNS (hU : U ^ 2 = algebraMap GF K 7) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (hio : 32 ≤ cfg.P₀.ioIn ∧ 32 ≤ cfg.P₀.ioOut) (hlin : ∀ k cu rt, MLin U (msX k cu rt) (Rm k cu rt) 512)
    (k : ℕ) (hk : k < 26) :
    ∀ cu c4 jr rt, SlotEvalN U (bSS Lq cfg sJ decOut d0 o0 P U xJ hR RD Rm msX h64 hL2 e2 k).jp.P
      ((bSS Lq cfg sJ decOut d0 o0 P U xJ hR RD Rm msX h64 hL2 e2 k).csX4 cu c4 jr rt)
      ((bSS Lq cfg sJ decOut d0 o0 P U xJ hR RD Rm msX h64 hL2 e2 k).msX cu rt)
      ((bSS Lq cfg sJ decOut d0 o0 P U xJ hR RD Rm msX h64 hL2 e2 k).F4 cu c4 jr rt) :=
  SBIb.jcHEval4_polySC U hU hbij (bSS Lq cfg sJ decOut d0 o0 P U xJ hR RD Rm msX h64 hL2 e2 k) (Rm k) 512
    (jcDof4R (jpS cfg sJ k).P (jpS_hlc cfg sJ k) RD (rES cfg.P₀.ioIn cfg.P₀.ioOut) QES (XE4Sk Lq cfg sJ xJ k)) _ _
    (fun _ _ _ _ => rfl) (hlin k)
    (fun j hj => ⟨(bS_hNs Lq cfg sJ decOut d0 o0 P U jcsEv xJ hR RD (fun _ => rES cfg.P₀.ioIn cfg.P₀.ioOut)
      (fun _ => QES) (XE4Sk Lq cfg sJ xJ) Rm msX h64 hL2 e2 k j hj).1,
      (bS_hNs Lq cfg sJ decOut d0 o0 P U jcsEv xJ hR RD (fun _ => rES cfg.P₀.ioIn cfg.P₀.ioOut)
      (fun _ => QES) (XE4Sk Lq cfg sJ xJ) Rm msX h64 hL2 e2 k j hj).2.2⟩)
    (bS_hdef Lq cfg sJ decOut d0 o0 P U jcsEv xJ hR RD (fun _ => rES cfg.P₀.ioIn cfg.P₀.ioOut)
      (fun _ => QES) (XE4Sk Lq cfg sJ xJ) Rm msX h64 hL2 e2 k hk)
    (DefW16.progW16_shieldU1_okP _ (bS_hsl Lq cfg sJ decOut d0 o0 P U jcsEv xJ hR RD
      (fun _ => rES cfg.P₀.ioIn cfg.P₀.ioOut) (fun _ => QES) (XE4Sk Lq cfg sJ xJ) Rm msX h64 hL2 e2 k)
      (by show 0 < (jpS cfg sJ k).P.logCols; rw [jpS_hlc cfg sJ k]; norm_num)
      (by show 0 < (jpS cfg sJ k).P.endpointLogN; rw [SBPar.jpS_P, jPkR_epS]; norm_num) _ _ _ _)
    (SBIb.jcAgree_withIO4C U jcsEv k (bSS Lq cfg sJ decOut d0 o0 P U xJ hR RD Rm msX h64 hL2 e2 k) (jcCsAHR U RD)
      (xc4J xJ) rfl _ (jcHAHR U (jpS cfg sJ k).P (jpS_hlc cfg sJ k) RD (rES cfg.P₀.ioIn cfg.P₀.ioOut) QES
        (XE4Sk Lq cfg sJ xJ k))
      (hIOS Lq cfg sJ U xJ hR RD hU hio k hk))

end EvalS

/-! ## 3. `hcSc` at S's block `k`, and the field -/

section ScS

variable {Hdr PB Θ : Type} (Lq : ℕ) {R : ClassifyRunPublicP shieldS0}
  (cfg : JDeployedConfigS Hdr PB Θ R) (sJ : ClsStmt Hdr)
  (decOut : ClsStmt Hdr → List UInt8 → Dig → Dig → OC (QB Lq) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
  (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut) (P : OC (QB Lq) Dig (ClsStmt Hdr × JFrames))
  {K : Type} [Field K] [Algebra GF K] [Fintype K] [DecidableEq K] (U : K)
  (xJ : List (QB Lq × Dig) → Option (List UInt8) → ℕ → K)
  {kr : ℕ} {μ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype ι]
  (hR : ShieldU1Run R) (RD : JcRD Lq kr μ ι)
  (Rm : ℕ → Cuts3 Lq → RootsO → ℕ → ℕ → K)
  (msX : ℕ → Cuts3 Lq → RootsO → List (ℕ × List Fp2) → K)
  (h64 : 64 ≤ Lq) (hL2 : 32 + 8 * laterV2.w2.lanes ≤ Lq) (e2 : ℕ)

/-- **`hcSc` AT S'S BLOCK `k`** (`SBRk.cbSc_cover4G` at `bSS … k`; `hpolyC`, `hEvalN`, `hdeg` and every instance premise
discharged): the slots' event at the oracle-indexed four-cut instance gives the slots' window event on the run
prover. -/
theorem cbSc_coverS (hU : U ^ 2 = algebraMap GF K 7) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (hL20 : 2 ^ 20 ≤ Lq) (hL64 : Lq < 2 ^ 64) (hs : decodeLink (startMsg cfg.domain) = none)
    (hL : (startMsg cfg.domain).length ≤ Lq) (hd0 : d0.2.1.length = 111 ∧ d0.2.2.length = 45) (h0 : o0.1.1 = [])
    (hio : 32 ≤ cfg.P₀.ioIn ∧ 32 ≤ cfg.P₀.ioOut) (hlin : ∀ k cu rt, MLin U (msX k cu rt) (Rm k cu rt) 512)
    (k : ℕ) (hk : k < blocks) (fH : (HIn → Dig) → BlockSrc → FirstBlock FirstRungP)
    (Rw : List UInt8 → Bool) (hRw : ∀ l, Rw l = false) (Ks : Option Dig → Prop) [DecidablePred Ks]
    (G : QB Lq → Dig)
    {ιw : Type} {st : ιw → QB Lq} {hinj : Function.Injective st} {hst : ∀ c, decodeLink (st c).2.1 = none}
    {hk' : Ks cfg.key} {off : Option Dig → UInt64} {o : UInt64} {Wf : UInt64 → ℕ} {hW : ∀ k, 0 < Wf k}
    {hW64 : ∀ k, Wf k ≤ 2 ^ 64} {Zh : JOut → List Link.Stp} {sH eI : ℕ} {W α : Type}
    {Wd : Wins W ιw (ItF Rw Ks Lq) (QB Lq) Dig α} {Ap : OC (QB Lq) Dig α} {f : α → JOut} {w : W}
    {sk : List CSk} {εmax : ℝ≥0∞} (hoff : off cfg.key = o)
    (hWr : ∀ k', (prMS cfg sJ k hk (jpS cfg sJ k) rfl).hdrSq ≤ k' → k' < (prMS cfg sJ k hk (jpS cfg sJ k) rfl).cM
      + (2 * (prMS cfg sJ k hk (jpS cfg sJ k) rfl).S + 67) →
      Wf (UInt64.ofNat k' + o) = (prMS cfg sJ k hk (jpS cfg sJ k) rfl).W (UInt64.ofNat k'))
    (hw : IsBWinRB Rw Ks (prMS cfg sJ k hk (jpS cfg sJ k) rfl) cfg.key hk' off o Wf hW hW64 Zh sH
      ((prMS cfg sJ k hk (jpS cfg sJ k) rfl).hdrLen + (jRootHdr (jpS cfg sJ k).srcA (jpS cfg sJ k).srcH).posH + 1) eI st
      cfg.domain hL
      (csAt U (blockSchedXR4 (jRootHdr (jpS cfg sJ k).srcA (jpS cfg sJ k).srcH) (jpS cfg sJ k).P
        (prMS cfg sJ k hk (jpS cfg sJ k) rfl).hdrLen 9 (absOfC (chainEncB cfg.key cfg.domain hs Lq hL))
        (bSS Lq cfg sJ decOut d0 o0 P U xJ hR RD Rm msX h64 hL2 e2 k).F4) (Ap.bind (fun a => OC.ret (f a))))
      sk εmax Wd f w)
    (chs : α → List (ιw × List (ItF Rw Ks Lq)))
    (hrun : (bSS Lq cfg sJ decOut d0 o0 P U xJ hR RD Rm msX h64 hL2 e2 k).A.run G = f (Ap.run G))
    (hlog : ((bSS Lq cfg sJ decOut d0 o0 P U xJ hR RD Rm msX h64 hL2 e2 k).A.runLog G).2 = (Ap.runLog G).2)
    (hok : GoodOJ (prMS cfg sJ k hk (jpS cfg sJ k) rfl) Lq (f (Ap.run G)) →
      Link.fullSq (jpS cfg sJ k).P 0 (f (Ap.run G)).2.slots = Link.shapeSq (jpS cfg sJ k).P 0 (jpS cfg sJ k).P.geom.slots →
      (∀ t ∈ opItems 0 (Link.stpsOps (vSJ (prMS cfg sJ k hk (jpS cfg sJ k) rfl) (f (Ap.run G)))),
        ¬ ZK60.B6b.TowerExec.rekeyShaped Rw t) →
      OKRB (L := Lq) Rw Ks (prMS cfg sJ k hk (jpS cfg sJ k) rfl) cfg.key hk' off o Wf hW hW64 Zh sH
        ((prMS cfg sJ k hk (jpS cfg sJ k) rfl).hdrLen + (jRootHdr (jpS cfg sJ k).srcA (jpS cfg sJ k).srcH).posH + 1) eI
        (f (Ap.run G)))
    (hev : evScG (laterChainR lrV2) U cfg.key cfg.domain hs hL k
      ((jcAt4H (bSS Lq cfg sJ decOut d0 o0 P U xJ hR RD Rm msX h64 hL2 e2 k) fH G).atG cfg.key cfg.domain hs hL G) G) :
    evWin (forestJ Rw Ks Lq st hinj hst) (stepsF Rw Ks Lq off Wf hW hW64) Wd Ap chs w G := by
  have hA : ∀ G', (bSS Lq cfg sJ decOut d0 o0 P U xJ hR RD Rm msX h64 hL2 e2 k).base.A.run G'
      = fOutT o0 k ((vOCS Lq cfg sJ decOut d0 o0 (P.run G')).run G') :=
    fun G' => b4SSw_run Lq cfg sJ decOut d0 o0 P U jcsEv xJ hR RD (fun _ => rES cfg.P₀.ioIn cfg.P₀.ioOut)
      (fun _ => QES) (XE4Sk Lq cfg sJ xJ) Rm cfg.P₀.ioIn cfg.P₀.ioOut msX h64 hL2 e2 k G'
  have hdef := bS_hdef Lq cfg sJ decOut d0 o0 P U jcsEv xJ hR RD (fun _ => rES cfg.P₀.ioIn cfg.P₀.ioOut)
    (fun _ => QES) (XE4Sk Lq cfg sJ xJ) Rm msX h64 hL2 e2 k hk
  have hsl := bS_hsl Lq cfg sJ decOut d0 o0 P U jcsEv xJ hR RD (fun _ => rES cfg.P₀.ioIn cfg.P₀.ioOut)
    (fun _ => QES) (XE4Sk Lq cfg sJ xJ) Rm msX h64 hL2 e2 k
  have hprog := DefW16.progW16_shieldU1_okP _ hsl
    (by show 0 < (jpS cfg sJ k).P.logCols; rw [jpS_hlc cfg sJ k]; norm_num)
    (by show 0 < (jpS cfg sJ k).P.endpointLogN; rw [SBPar.jpS_P, jPkR_epS]; norm_num)
    (jcLyJ k).cnA (jcLyJ k).cnM cfg.P₀.ioIn cfg.P₀.ioOut
  exact SBRk.cbSc_cover4G U (laterChainR lrV2) lrV2 hU cfg.key cfg.domain hs hL k
    (bSS Lq cfg sJ decOut d0 o0 P U xJ hR RD Rm msX h64 hL2 e2 k) fH (prMS cfg sJ k hk (jpS cfg sJ k) rfl) rfl hL20
    hL64 (SBIs.hL81S Lq hL20) (SBHs2.prS_hPm cfg sJ k hk (jpS cfg sJ k) rfl) (SBPar.jpS_hgt cfg sJ k)
    (SBIs.hgeomLS Lq cfg sJ hL20 k (bSS Lq cfg sJ decOut d0 o0 P U xJ hR RD Rm msX h64 hL2 e2 k).base rfl)
    (SBIs.hgeomS Lq cfg sJ hL20 k (bSS Lq cfg sJ decOut d0 o0 P U xJ hR RD Rm msX h64 hL2 e2 k).base rfl) Rw Ks G
    (bS_hdec Lq cfg sJ decOut d0 o0 P U jcsEv xJ hR RD (fun _ => rES cfg.P₀.ioIn cfg.P₀.ioOut) (fun _ => QES)
      (XE4Sk Lq cfg sJ xJ) Rm msX h64 hL2 e2 h0 (laterChainR lrV2) fH k G)
    (SBIs.hsqS1 Lq cfg sJ decOut d0 o0 P hL20 hd0 h0 k hk _ hA rfl rfl (laterChainR lrV2) fH G)
    (fun l _ _ => hRw l)
    (defineS_polyC _ _ _ hdef)
    (hEvalNS Lq cfg sJ decOut d0 o0 P U xJ hR RD Rm msX h64 hL2 e2 hU hbij hio hlin k hk)
    (FourCut.EvJ4.jcHdeg4_polyS U (bSS Lq cfg sJ decOut d0 o0 P U xJ hR RD Rm msX h64 hL2 e2 k) (Rm k)
      (jcDof4R (jpS cfg sJ k).P (jpS_hlc cfg sJ k) RD (rES cfg.P₀.ioIn cfg.P₀.ioOut) QES (XE4Sk Lq cfg sJ xJ k)) _ _
      (fun _ _ _ _ => rfl) (fun j hj => (SBIs.hgeomLS Lq cfg sJ hL20 k
        (bSS Lq cfg sJ decOut d0 o0 P U xJ hR RD Rm msX h64 hL2 e2 k).base rfl j hj).1) hprog)
    (SBIs.hjposS cfg sJ k)
    hoff hWr hw chs hrun hlog hok hev

/-- **THE FIELD `hcSc` AT `b4SSw`** (`SBVdS.J7RestS.hcSc` without its three unused run guards, at any run prover
computation `Ap`; `ev := jcsEv`, endpoint matrices `XE4Sk`): at every block `k` and oracle `G`, the slots' event at the
oracle-indexed four-cut instance gives the slots' window event (`Xw` is not needed). -/
theorem hcSc_SS (hU : U ^ 2 = algebraMap GF K 7) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (hL20 : 2 ^ 20 ≤ Lq) (hL64 : Lq < 2 ^ 64)
    (hs : decodeLink (startMsg cfg.domain) = none) (hL : (startMsg cfg.domain).length ≤ Lq)
    (hd0 : d0.2.1.length = 111 ∧ d0.2.2.length = 45) (h0 : o0.1.1 = [])
    (hio : 32 ≤ cfg.P₀.ioIn ∧ 32 ≤ cfg.P₀.ioOut) (hlin : ∀ k cu rt, MLin U (msX k cu rt) (Rm k cu rt) 512)
    -- the window system (owner J7)
    (Rw : List UInt8 → Bool) (hRw : ∀ l, Rw l = false) (Ks : Option Dig → Prop) [DecidablePred Ks]
    {ιw : Type} (st : ιw → QB Lq) (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none)
    (hk' : Ks cfg.key) (off : Option Dig → UInt64) (Wf : UInt64 → ℕ) (hW : ∀ k, 0 < Wf k)
    (hW64 : ∀ k, Wf k ≤ 2 ^ 64) {α : Type} (Wd : Wins JWin5 ιw (ItF Rw Ks Lq) (QB Lq) Dig α) (Ap : OC (QB Lq) Dig α)
    (chs : α → List (ιw × List (ItF Rw Ks Lq)))
    (o : Fin blocks → UInt64) (Zh : Fin blocks → JOut → List Link.Stp) (sH eI : Fin blocks → ℕ)
    (sk : Fin blocks → List CSk) (εmax : Fin blocks → ℝ≥0∞) (fk : Fin blocks → α → JOut)
    (hoff : ∀ k, off cfg.key = o k)
    (hWr : ∀ (k : Fin blocks) k', (prMS cfg sJ k.1 k.2 (jpS cfg sJ k.1) rfl).hdrSq ≤ k'
      → k' < (prMS cfg sJ k.1 k.2 (jpS cfg sJ k.1) rfl).cM + (2 * (prMS cfg sJ k.1 k.2 (jpS cfg sJ k.1) rfl).S + 67) →
      Wf (UInt64.ofNat k' + o k) = (prMS cfg sJ k.1 k.2 (jpS cfg sJ k.1) rfl).W (UInt64.ofNat k'))
    (hw : ∀ k : Fin blocks, IsBWinRB Rw Ks (prMS cfg sJ k.1 k.2 (jpS cfg sJ k.1) rfl) cfg.key hk' off (o k) Wf hW hW64
      (Zh k) (sH k)
      ((prMS cfg sJ k.1 k.2 (jpS cfg sJ k.1) rfl).hdrLen + (jRootHdr (jpS cfg sJ k.1).srcA (jpS cfg sJ k.1).srcH).posH
        + 1) (eI k) st cfg.domain hL
      (csAt U (blockSchedXR4 (jRootHdr (jpS cfg sJ k.1).srcA (jpS cfg sJ k.1).srcH) (jpS cfg sJ k.1).P
        (prMS cfg sJ k.1 k.2 (jpS cfg sJ k.1) rfl).hdrLen 9 (absOfC (chainEncB cfg.key cfg.domain hs Lq hL))
        (bSS Lq cfg sJ decOut d0 o0 P U xJ hR RD Rm msX h64 hL2 e2 k.1).F4) (Ap.bind (fun a => OC.ret (fk k a))))
      (sk k) (εmax k) Wd (fk k) (.inr (k, .sc)))
    (hrun : ∀ (k : Fin blocks) G, (bSS Lq cfg sJ decOut d0 o0 P U xJ hR RD Rm msX h64 hL2 e2 k.1).A.run G
      = fk k (Ap.run G))
    (hlog : ∀ (k : Fin blocks) G, ((bSS Lq cfg sJ decOut d0 o0 P U xJ hR RD Rm msX h64 hL2 e2 k.1).A.runLog G).2
      = (Ap.runLog G).2)
    (hok : ∀ (k : Fin blocks) G, GoodOJ (prMS cfg sJ k.1 k.2 (jpS cfg sJ k.1) rfl) Lq (fk k (Ap.run G)) →
      Link.fullSq (jpS cfg sJ k.1).P 0 (fk k (Ap.run G)).2.slots
        = Link.shapeSq (jpS cfg sJ k.1).P 0 (jpS cfg sJ k.1).P.geom.slots →
      (∀ t ∈ opItems 0 (Link.stpsOps (vSJ (prMS cfg sJ k.1 k.2 (jpS cfg sJ k.1) rfl) (fk k (Ap.run G)))),
        ¬ ZK60.B6b.TowerExec.rekeyShaped Rw t) →
      OKRB (L := Lq) Rw Ks (prMS cfg sJ k.1 k.2 (jpS cfg sJ k.1) rfl) cfg.key hk' off (o k) Wf hW hW64 (Zh k) (sH k)
        ((prMS cfg sJ k.1 k.2 (jpS cfg sJ k.1) rfl).hdrLen + (jRootHdr (jpS cfg sJ k.1).srcA (jpS cfg sJ k.1).srcH).posH
          + 1) (eI k) (fk k (Ap.run G)))
    (Xw : JWin5 → (QB Lq → Dig) → Prop) :
    ∀ (k : Fin blocks) G, evScG (laterChainR lrV2) U cfg.key cfg.domain hs hL k.1
        ((jcAt4H (b4SSw Lq cfg sJ decOut d0 o0 P U jcsEv xJ hR RD (fun _ => rES cfg.P₀.ioIn cfg.P₀.ioOut)
          (fun _ => QES) (XE4Sk Lq cfg sJ xJ) Rm cfg.P₀.ioIn cfg.P₀.ioOut msX h64 hL2 e2 k.1) (fHS cfg sJ) G).atG
          cfg.key cfg.domain hs hL G) G →
      evWin (forestJ Rw Ks Lq st hinj hst) (stepsF Rw Ks Lq off Wf hW hW64) Wd Ap chs (.inr (k, .sc)) G
        ∨ Xw (.inr (k, .sc)) G := by
  intro k G hev
  exact Or.inl (cbSc_coverS Lq cfg sJ decOut d0 o0 P U xJ hR RD Rm msX h64 hL2 e2 hU hbij hL20 hL64 hs hL hd0 h0 hio
    hlin k.1 k.2 (fHS cfg sJ) Rw hRw Ks G (hoff k) (hWr k) (hw k) chs (hrun k G) (hlog k G) (hok k G) hev)

end ScS

/-! ## 4. The configuration fact is satisfiable -/

open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2Inst (jDeployedConfigS jDeployedConfigS_rowPins) in
/-- **`hio` at the deployed configuration** (IO rows `130`, `128`). -/
theorem ioSatS (R : ClassifyRunPublicP shieldS0) :
    32 ≤ (jDeployedConfigS R).P₀.ioIn ∧ 32 ≤ (jDeployedConfigS R).P₀.ioOut := by
  obtain ⟨-, h1, h2, -, -⟩ := jDeployedConfigS_rowPins (R := R)
  rw [h1, h2]
  norm_num

/-! ## Non-vacuity -/

section NonVac

/-- The component's non-vacuity: the deployed IO rows `(130, 128)` meet `hio`; failure control: a mask row `31` would
collide with the endpoint matrix's data rows. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ × ℕ
  premises x := x = (130, 128)
  honestAccepts x := (32 ≤ x.1 ∧ 32 ≤ x.2) ∧ ¬ (32 ≤ 31)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨((130 : ℕ), (128 : ℕ)), rfl, by norm_num, by norm_num⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.SBIc
