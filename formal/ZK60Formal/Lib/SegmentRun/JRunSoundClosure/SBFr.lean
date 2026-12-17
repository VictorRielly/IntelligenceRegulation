/-
Profile J v2 (D109), the J7 bundle at S, work item 2: **`hcLk` at S's block instances `SBLs.b4SSw`** with every
per-outcome fact and instance premise discharged (`SBPo2`, `SBPo3`, `SBIs`), and `Rel`'s schedules at S.

* `Rel`'s schedules at S's block `k`: **`DRb`** (the four relation layers `w16r2DR` over `export_u1`'s algebra data on
  the per-role family), **`DHb`** (the helper layer), **`DSb`** (their union), with `hΦS` (zero-checks give the start
  claims). `SBRk.cbRel_coverG`'s third schedule premise `hdr1` (every schedule slot has
  a draw) is FALSE at `DSb`: slot `20` is in relation layer `0` and in the helper layer and has no draw
  (`shieldDraws_20`, `relKs0_20`); the coordinator's log has the finding and the proposed filtered twin. So `hcRel`
  is not closed here.
* **`AlkS`**, **`mlkS`** (the lookups read off the A-cut reading `jcDofAR`) and **`cbLk_coverS`**:
  `SBRk.cbLk_coverG` at block `k`'s instance at oracle `G` (`(b4SSw … k).atG … G`, the bundle's `jb4At`),
  `fams := famsLogUpW16U1`, `T := TU1`, start claims `SBHg.HGdS4` (the bundle's `hlp`), `hbr`, `hhr` and every
  instance premise (`hpr`, `hPm`, `hgt`, `hgeomL`, `hdec`, `hsq`, `hlab`, `hL81`) DISCHARGED.

Named inputs (none carries a conclusion; owners): the window system's data (J7): the label rule `Rw` with `hRw`
(every label refused), `Ks`, `off`, `Wf`, `st`, `Wd`, `chs`, and per block LogUp's window `hw` (`CBBRB.IsBWinRB` at
`lkSqR`), `hoff`, `hWr`, `hok`, the block projection `f` with `hrun` / `hlog`; this lane's instance choices, shown
satisfiable at S by `SBPo3.ownSatPo`: the role data's `hρA`, `hVA`, `h0`, `hd0` (`SBHs2.d0F`). No probability bound;
the constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): slot `2` of relation layer `0` has a draw; failure control: slot `20`
of the same layer has none (the finding's fact).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBPo3
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBRk
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SBFr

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
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Run (jcAtH)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBVer (LaterCh evRelG evLkG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBRc (EvHlpJG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBPo2 (d4R)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBPo3 (bS bS_hsl bS_hdef bS_hNs bS_hdec)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHs2 (prMS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHBr (vOCS fHS hdrLenS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBInst (jpS jpS_hlc fOutT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBLs (b4SSw b4SSw_run)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AsmJ (jcLyJ jcLayJ jcLyJ_mem)
open ZK60.Layout (W16Layout)
open scoped ENNReal

/-! ## 1. The schedules at a four-cut instance of the family -/

section Sched

variable {K : Type} [Field K] [Algebra GF K] [Fintype K] [DecidableEq K] {L : ℕ}
variable {S : ZK60.Block.BlockShape} {SrcC FP : Type} {Lay : W16Layout S CtU1 CwU1 CgU1 CjU1 CdU1 CfU1}
variable {kr : ℕ} {μ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype ι]

/-- **The four relation layers** over `export_u1`'s algebra data on the family (`D4R.jcBlk4NH_R`'s `DR`). -/
noncomputable abbrev DRb (U : K) (b : BlkInst4 K L SrcC FP S Lay)
    (hdr : b.jp.P.draws = ZK60.Exec.Block.W16R2.shieldDraws) (hlc : b.jp.P.logCols = 14) (RD : JcRD L kr μ ι)
    (rE QE : Cm → ℕ)
    (XE4 : List (QB L × Dig) → Option (List UInt8) → Cuts3 L → RootsO → (cm : Cm) → Fin (rE cm)
      → Fin (2 ^ rowLog b.jp.P cm + QE cm) → K) (hcard : 78 < Fintype.card K) : ℕ → DefSched K L b.jp.P :=
  w16r2DR b.jp.P (algSp U (algShapeU1 b.jp.P hdr) (dtU1 b.Pb Lay b.Bp b.jp.P hdr b.xtE
    (xcU1 U b.jp.P (d4R b.jp.P hlc RD rE QE XE4) b.Pb Lay b.Bp)
    (pwcU1 U b.jp.P (d4R b.jp.P hlc RD rE QE XE4) b.Pb Lay b.Bp)) hcard)

/-- **The helper layer** (`D4R.jcBlk4NH_R`'s `DH`). -/
noncomputable abbrev DHb (U : K) (b : BlkInst4 K L SrcC FP S Lay)
    (hdr : b.jp.P.draws = ZK60.Exec.Block.W16R2.shieldDraws) (hlc : b.jp.P.logCols = 14) (RD : JcRD L kr μ ι)
    (rE QE : Cm → ℕ)
    (XE4 : List (QB L × Dig) → Option (List UInt8) → Cuts3 L → RootsO → (cm : Cm) → Fin (rE cm)
      → Fin (2 ^ rowLog b.jp.P cm + QE cm) → K) (hcard : 78 < Fintype.card K) : ℕ → DefSched K L b.jp.P :=
  w16r2DH b.jp.P (spHU1 U hcard b.jp.P hdr (algShapeU1 b.jp.P hdr) (dtU1 b.Pb Lay b.Bp b.jp.P hdr b.xtE
    (xcU1 U b.jp.P (d4R b.jp.P hlc RD rE QE XE4) b.Pb Lay b.Bp)
    (pwcU1 U b.jp.P (d4R b.jp.P hlc RD rE QE XE4) b.Pb Lay b.Bp)) (d4R b.jp.P hlc RD rE QE XE4) b.Pb S.nG)

/-- **`Rel`'s union schedule** (`SBRk.cbRel_coverG`'s at `nR := 4`, `nH := 1`). -/
noncomputable abbrev DSb (U : K) (b : BlkInst4 K L SrcC FP S Lay)
    (hdr : b.jp.P.draws = ZK60.Exec.Block.W16R2.shieldDraws) (hlc : b.jp.P.logCols = 14) (RD : JcRD L kr μ ι)
    (rE QE : Cm → ℕ)
    (XE4 : List (QB L × Dig) → Option (List UInt8) → Cuts3 L → RootsO → (cm : Cm) → Fin (rE cm)
      → Fin (2 ^ rowLog b.jp.P cm + QE cm) → K) (hcard : 78 < Fintype.card K) : ℕ → DefSched K L b.jp.P :=
  fun i => if i < 4 then DRb U b hdr hlc RD rE QE XE4 hcard i else DHb U b hdr hlc RD rE QE XE4 hcard (i - 4)

/-- **Slot `20` of W16R2's Shieldstral parameters has no draw** (the reason `SBRk.cbRel_coverG`'s `hdr1` fails at the
union schedule: slot `20` is in relation layer `0` and in the helper layer). -/
theorem shieldDraws_20 : ZK60.Exec.Block.W16R2.shieldDraws 20 = 0 := by decide

/-- Slot `20` is in relation layer `0` (so in the helper layer, which has layer `0`'s slots). -/
theorem relKs0_20 : (20 : ℕ) ∈ w16r2RelKs 0 := by decide

/-- The union's zero-checks give its start claims. -/
theorem hΦS (U : K) (b : BlkInst4 K L SrcC FP S Lay)
    (hdr : b.jp.P.draws = ZK60.Exec.Block.W16R2.shieldDraws) (hlc : b.jp.P.logCols = 14) (RD : JcRD L kr μ ι)
    (rE QE : Cm → ℕ)
    (XE4 : List (QB L × Dig) → Option (List UInt8) → Cuts3 L → RootsO → (cm : Cm) → Fin (rE cm)
      → Fin (2 ^ rowLog b.jp.P cm + QE cm) → K) (hcard : 78 < Fintype.card K) :
    ∀ i < 4 + 1, ∀ cu rt j h, j ∈ (DSb U b hdr hlc RD rE QE XE4 hcard i).ks →
      (∀ x, (DSb U b hdr hlc RD rE QE XE4 hcard i).Φ cu rt j h x = 0) →
      (DSb U b hdr hlc RD rE QE XE4 hcard i).Gd cu rt j h := by
  intro i hi cu rt j h hj h0
  by_cases h4 : i < 4
  · simp only [DSb, h4, ↓reduceIte] at hj h0 ⊢
    exact FourCut.SchedH4.jcR4_hΦ b.jp.P _ i h4 cu rt j h hj h0
  · simp only [DSb, h4, ↓reduceIte] at hj h0 ⊢
    exact FourCut.SchedH4.jcH4_hΦ b.jp.P _ (i - 4) (by omega) cu rt j h hj h0

end Sched

/-! ## 2. `hcLk` at S's block `k` -/

section LkS

/-- The lookups' entries read off the A-cut reading of the family (`D4R.jcBlk4NH_R`'s `Alk`). -/
noncomputable abbrev AlkS {K : Type} [Field K] [Algebra GF K] {L : ℕ} {S : ZK60.Block.BlockShape} {SrcC FP : Type}
    {Lay : W16Layout S CtU1 CwU1 CgU1 CjU1 CdU1 CfU1} {kr : ℕ} {μ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype ι]
    (U : K) (b : BlkInst4 K L SrcC FP S Lay) (hlc : b.jp.P.logCols = 14) (RD : JcRD L kr μ ι) (rE QE : Cm → ℕ)
    (XE4 : List (QB L × Dig) → Option (List UInt8) → Cuts3 L → RootsO → (cm : Cm) → Fin (rE cm)
      → Fin (2 ^ rowLog b.jp.P cm + QE cm) → K) (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L) :
    List (QB L × Dig) → SgIxU1 ⊕ (PrIxU1 ⊕ PrIxU1) → Tup K :=
  AlkU1 U b.jp.P b.Pb Lay b.Bp (jcDofAR b.jp.P hlc RD rE QE (XE4 [] none) (absOfC (chainEncB key domain hs L hL)) b.A)

/-- The lookups' multiplicities read off the A-cut reading (`D4R.jcBlk4NH_R`'s `mlk`). -/
noncomputable abbrev mlkS {K : Type} [Field K] [Algebra GF K] {L : ℕ} {S : ZK60.Block.BlockShape} {SrcC FP : Type}
    {Lay : W16Layout S CtU1 CwU1 CgU1 CjU1 CdU1 CfU1} {kr : ℕ} {μ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype ι]
    (U : K) (b : BlkInst4 K L SrcC FP S Lay) (hlc : b.jp.P.logCols = 14) (RD : JcRD L kr μ ι) (rE QE : Cm → ℕ)
    (XE4 : List (QB L × Dig) → Option (List UInt8) → Cuts3 L → RootsO → (cm : Cm) → Fin (rE cm)
      → Fin (2 ^ rowLog b.jp.P cm + QE cm) → K) (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L) :
    List (QB L × Dig) → TbIxU1 → K :=
  mlkU1 U b.jp.P (jcDofAR b.jp.P hlc RD rE QE (XE4 [] none) (absOfC (chainEncB key domain hs L hL)) b.A)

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

/-- **`hcLk` AT S'S BLOCK `k`** (`SBRk.cbLk_coverG` at `(b4SSw … k).atG … G`, `fams := famsLogUpW16U1`, `Alk := AlkS`,
`T := TU1`, `mlk := mlkS`, start claims `SBHg.HGdS4`; `hbr`, `hhr` and every instance premise discharged): LogUp's
event at the oracle-indexed instance, outside the helpers' event, gives LogUp's window event on the run prover. -/
theorem cbLk_coverS (hU : U ^ 2 = algebraMap GF K 7) (hcard : 78 < Fintype.card K) (hL20 : 2 ^ 20 ≤ Lq)
    (hL64 : Lq < 2 ^ 64) (hs : decodeLink (startMsg cfg.domain) = none) (hL : (startMsg cfg.domain).length ≤ Lq)
    (hd0 : d0.2.1.length = 111 ∧ d0.2.2.length = 45) (h0 : o0.1.1 = [])
    (hρA : ∀ i s, RD.isA (RD.ρA i s).1 = true)
    (hVA : ∀ cu rt, RD.VA cu rt = RD.VA (cu.1, [], []) (rt.1, none, none))
    (k : ℕ) (hk : k < blocks) (fH : (HIn → Dig) → BlockSrc → FirstBlock FirstRungP)
    (Rw : List UInt8 → Bool) (hRw : ∀ l, Rw l = false) (Ks : Option Dig → Prop) [DecidablePred Ks]
    (G : QB Lq → Dig)
    {ιw : Type} {st : ιw → QB Lq} {hinj : Function.Injective st} {hst : ∀ c, decodeLink (st c).2.1 = none}
    {hk' : Ks cfg.key} {off : Option Dig → UInt64} {o : UInt64} {Wf : UInt64 → ℕ} {hW : ∀ k, 0 < Wf k}
    {hW64 : ∀ k, Wf k ≤ 2 ^ 64} {Zh : JOut → List Link.Stp} {sH eI : ℕ} {W α : Type}
    {Wd : Wins W ιw (ItF Rw Ks Lq) (QB Lq) Dig α} {Ap : OC (QB Lq) Dig α} {f : α → JOut} {w : W}
    {sk : List CSk} {εmax : ℝ≥0∞} (hoff : off cfg.key = o)
    (hWr : ∀ k', (prMS cfg sJ k hk (jpS cfg sJ k) rfl).hdrSq ≤ k' → k' < (prMS cfg sJ k hk (jpS cfg sJ k) rfl).cM + (2 * (prMS cfg sJ k hk (jpS cfg sJ k) rfl).S + 67) →
      Wf (UInt64.ofNat k' + o) = (prMS cfg sJ k hk (jpS cfg sJ k) rfl).W (UInt64.ofNat k'))
    (hw : IsBWinRB Rw Ks (prMS cfg sJ k hk (jpS cfg sJ k) rfl) cfg.key hk' off o Wf hW hW64 Zh sH
      ((prMS cfg sJ k hk (jpS cfg sJ k) rfl).hdrLen + (jRootHdr (jpS cfg sJ k).srcA (jpS cfg sJ k).srcH).posA + 1) eI st cfg.domain hL
      (sqAt U [lkSqR (jRootHdr (jpS cfg sJ k).srcA (jpS cfg sJ k).srcH) (prMS cfg sJ k hk (jpS cfg sJ k) rfl).hdrLen
          (absOfC (chainEncB cfg.key cfg.domain hs Lq hL)) (AlkS U (bS Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm msX h64 hL2 e2 k) (jpS_hlc cfg sJ k) RD (rE k) (QE k) (XE4 k) cfg.key cfg.domain hs hL) (TU1 (bS Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm msX h64 hL2 e2 k).Pb (shieldShape (jcLyJ k)).nG) (mlkS U (bS Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm msX h64 hL2 e2 k) (jpS_hlc cfg sJ k) RD (rE k) (QE k) (XE4 k) cfg.key cfg.domain hs hL)]
        (Ap.bind (fun a => OC.ret (f a))))
      sk εmax Wd f w)
    (chs : α → List (ιw × List (ItF Rw Ks Lq)))
    (hrun : (bS Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm msX h64 hL2 e2 k).A.run G = f (Ap.run G)) (hlog : ((bS Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm msX h64 hL2 e2 k).A.runLog G).2 = (Ap.runLog G).2)
    (hok : GoodOJ (prMS cfg sJ k hk (jpS cfg sJ k) rfl) Lq (f (Ap.run G)) →
      Link.fullSq (jpS cfg sJ k).P 0 (f (Ap.run G)).2.slots = Link.shapeSq (jpS cfg sJ k).P 0 (jpS cfg sJ k).P.geom.slots →
      (∀ t ∈ opItems 0 (Link.stpsOps (vSJ (prMS cfg sJ k hk (jpS cfg sJ k) rfl) (f (Ap.run G)))), ¬ ZK60.B6b.TowerExec.rekeyShaped Rw t) →
      OKRB (L := Lq) Rw Ks (prMS cfg sJ k hk (jpS cfg sJ k) rfl) cfg.key hk' off o Wf hW hW64 Zh sH
        ((prMS cfg sJ k hk (jpS cfg sJ k) rfl).hdrLen + (jRootHdr (jpS cfg sJ k).srcA (jpS cfg sJ k).srcH).posA + 1) eI (f (Ap.run G)))
    (hev : evLkG (laterChainR lrV2) U cfg.key cfg.domain hs hL famsLogUpW16U1 k
      (jcAtH ((bS Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm msX h64 hL2 e2 k).atG cfg.key cfg.domain hs hL G) fH G) G)
    (hnh : ¬ EvHlpJG U (laterChainR lrV2) cfg.key cfg.domain hs hL k (jcAtH ((bS Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm msX h64 hL2 e2 k).atG cfg.key cfg.domain hs hL G) fH G)
      (SBHg.HGdS4 U (bS Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm msX h64 hL2 e2 k) (SBHg.b4SSw_hdr Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm cfg.P₀.ioIn cfg.P₀.ioOut msX h64 hL2 e2 k) (jpS_hlc cfg sJ k) RD (rE k) (QE k) (XE4 k)) G) :
    evWin (forestJ Rw Ks Lq st hinj hst) (stepsF Rw Ks Lq off Wf hW hW64) Wd Ap chs w G := by
  have hdr := (SBHg.b4SSw_hdr Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm cfg.P₀.ioIn cfg.P₀.ioOut msX h64 hL2 e2 k)
  have hsl := bS_hsl Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm msX h64 hL2 e2 k
  have hdef := bS_hdef Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm msX h64 hL2 e2 k hk
  have hdec := bS_hdec Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm msX h64 hL2 e2 h0 (laterChainR lrV2) fH k
  have hls : (jpS cfg sJ k).P.logupSumClaim = DefW16.logupSumW16 (cfgU1 (jcLyJ k).cnA (jcLyJ k).cnM) := by
    rw [SBPar.jpS_P]
    exact SBPo3.jPkR_lscS lrV2 _ _ _ _ _ k _ _
  obtain ⟨-, hS, hnG, -⟩ := FourCut.D4RJ.jcRJ_layer (jcLyJ k) (jcLyJ_mem k)
  have hA : ∀ G', ((bS Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm msX h64 hL2 e2 k).atG cfg.key cfg.domain hs hL G).A.run G'
      = fOutT o0 k ((vOCS Lq cfg sJ decOut d0 o0 (P.run G')).run G') :=
    fun G' => b4SSw_run Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm cfg.P₀.ioIn cfg.P₀.ioOut msX h64 hL2 e2 k G'
  exact SBRk.cbLk_coverG U (laterChainR lrV2) lrV2 cfg.key cfg.domain hs hL famsLogUpW16U1 k
    ((bS Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm msX h64 hL2 e2 k).atG cfg.key cfg.domain hs hL G) fH (prMS cfg sJ k hk (jpS cfg sJ k) rfl) rfl hL20 hL64 (SBIs.hL81S Lq hL20)
    (SBHs2.prS_hPm cfg sJ k hk (jpS cfg sJ k) rfl) (SBPar.jpS_hgt cfg sJ k) (SBIs.hgeomLS Lq cfg sJ hL20 k _ rfl) Rw Ks
    G (hdec G) (SBIs.hsqS1 Lq cfg sJ decOut d0 o0 P hL20 hd0 h0 k hk _ hA rfl rfl (laterChainR lrV2) fH G)
    (fun l _ _ => hRw l) _ (AlkS U (bS Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm msX h64 hL2 e2 k) (jpS_hlc cfg sJ k) RD (rE k) (QE k) (XE4 k) cfg.key cfg.domain hs hL) (TU1 (bS Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm msX h64 hL2 e2 k).Pb (shieldShape (jcLyJ k)).nG) (mlkS U (bS Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm msX h64 hL2 e2 k) (jpS_hlc cfg sJ k) RD (rE k) (QE k) (XE4 k) cfg.key cfg.domain hs hL)
    (fun bga rs acc hT => SBPo2.hbr_R (laterChainR lrV2) U cfg.key cfg.domain hs hL k (bS Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm msX h64 hL2 e2 k) fH (jpS_hlc cfg sJ k) hS hnG
      RD hρA hVA (rE k) (QE k) (XE4 k) (fun _ _ => rfl) G bga rs acc hT)
    (fun bga rs acc hT => SBPo2.hhr_R (laterChainR lrV2) U hU cfg.key cfg.domain hs hL k (bS Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm msX h64 hL2 e2 k) fH (jpS_hlc cfg sJ k) hdr
      hsl _ _ _ _ hdef hls RD hρA hVA (rE k) (QE k) (XE4 k) ev (FourCut.Pfx.xc4J xJ) rfl hdec G bga rs acc hT)
    hoff hWr hw chs hrun hlog hok hev hnh

end LkS

/-! ## Non-vacuity -/

section NonVac

/-- The component's non-vacuity: the fixture slot `2` is in relation layer `0` and has a draw; failure control: slot
`20` of the same layer has none. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises j := j = 2
  honestAccepts j := (j ∈ w16r2RelKs 0 ∧ 0 < ZK60.Exec.Block.W16R2.shieldDraws j)
    ∧ ¬ 0 < ZK60.Exec.Block.W16R2.shieldDraws 20

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(2 : ℕ), rfl, by decide, by decide⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.SBFr
