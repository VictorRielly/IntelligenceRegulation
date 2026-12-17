/-
D108, the S bundle's window system (the J7 instance lane), ruling on FINDING J7-s56, option (a), part 4: **the
prefix twin of `BatSF.hcFirst_fldGS`** (the field `hcFirst` at block `k` at S's extractor, every later chain family).

* **`hcFirst_fldGSP`**: `BatSF.hcFirst_fldGS` with the equality `hbiA : (b4 k).A = (runP Adv vOC).bind (ret ∘ fk)`
  replaced by the PREFIX premise `hpfx : ∀ G, ∃ R0, ((runP Adv vOC).runLog G).2 = ((b4 k).A.runLog G).2 ++ R0`,
  passed to `BatPfD.hcFirst_jBXZP` and (at the oracle) to `BatPfB.hbat_jBFSP`. Same conclusion; `FstBatS` is
  `BatSF`'s.

No premise carries a conclusion; `hpfx` is a fact of the run, shown at S's actual objects by
`BatPfx.b4SSw_pfx` (every prover, every oracle). No probability bound; the constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `BatSF`'s.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatSF
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatPfD
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatPfB
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option quotPrecheck false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.BatPfF

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.Exec.Link (merkleEncV)
open ZK60.Circuit (GF gP)
open ZK60.B6b.TowerExec (Role Shp FirstBlock FirstRungP BlockCfg NIt NItB firstOpeningProfile decodeTower)
open ZK60.Lib.SegmentRun.JTower
open ZK60.Lib.SegmentRun.JTowerSound
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (ChainEncF Wins runF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF forestJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt
open ZK60.Lib.SegmentRun.JRunSoundClosure.AsmInst (runP)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Base (BlkInst4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.LayJ4 (jcLayA jcLayH)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.AHJ4 (jcCoefJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.First (FirstExpandOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Run (jcAtH)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinJ4 (jb4At)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBind (JWin5)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SharpFS (NoCollL)
open ZK60.Lib.SegmentRun.JTowerSound.LaterKWin (toTFK)
open ZK60.Lib.SegmentRun.JTowerSound.LaterKWin2 (IsLWinK2)
open ZK60.Lib.SegmentRun.JTowerSound.FirstJ (jfJL layX)
open ZK60.Lib.SegmentRun.JTowerSound.BatFinJ (jfI)
open ZK60.Lib.SegmentRun.JTowerSound.BatAliveJ (jfBatLab)
open ZK60.Lib.SegmentRun.JTowerSound.FirstVJ (firstVJ)
open ZK60.Lib.SegmentRun.JTowerSound.HrecvJ (xW2D)
open ZK60.Lib.SegmentRun.JTowerSound.LaterW2Any (Vw2A W2GoodA)
open ZK60.Lib.SegmentRun.JTowerSound.FirstCtRd (ctMsg absAtR)
open ZK60.Lib.SegmentRun.JTowerSound.FirstCtSub (stM cutL batCt csT skT)
open ZK60.Lib.SegmentRun.JTowerSound.FirstCtOrd (guessTgtJ)
open ZK60.Lib.SegmentRun.JTowerSound.FirstCtAsm (XwF GdLen BindHd MsgIn)
open ZK60.Lib.SegmentRun.JTowerSound.BindWin (bindCs)
open ZK60.Lib.SegmentRun.JTowerSound.BindEvJ (evWin bndOf HdShape)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatTwJ (TowV TowHd)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBVer (LaterCh JAccWG evFirstG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatFstG (hbat_jBFG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatDoomG (hcFirst_jBG)
open scoped ENNReal
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatFldG (FstBatG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatZB (BindHdZ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatZF1 (hbat_jBFGZ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatZD (hcFirst_jBGZ)

open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2 jPkR maskFieldR firstBlockR)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBLw (W2GoodAS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CenSrcSJ (Vw2AS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatRE (EvFirstAHS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatRX (cxSR VxAJG VxHJG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatRJ (jfJLG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatSV (firstVJS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatSC (jfIG jfJLG_lsc)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatST (TowVR)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatPfB (hbat_jBFSP)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatPfD (hcFirst_jBXZP)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatSF (FstBatS)

section Fld

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K)
  (hU : U ^ 2 = algebraMap GF K 7) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
variable (Ks : Option Dig → Prop) [DecidablePred Ks] {L : ℕ} (off : Option Dig → UInt64)
  {ι : Type} (st : ι → QB L) (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none)
  (Wf : UInt64 → ℕ) (hW : ∀ k, 0 < Wf k) (hW64 : ∀ k, Wf k ≤ 2 ^ 64)
  (domain : List UInt8) (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)
variable {SrcC : Type} {S : ℕ → ZK60.Block.BlockShape} {Ct Cw Cg Cj Cd Cf : Type}
  {Lay : (k : ℕ) → ZK60.Layout.W16Layout (S k) Ct Cw Cg Cj Cd Cf}
  (b4 : (k : ℕ) → BlkInst4 K L SrcC FirstRungP (S k) (Lay k)) (k : Fin blocks) (pr : JMProf (b4 k.1).jp)
  (P : JSegP)
variable (hn : 0 < P.G.a.width) (hnQ : P.G.a.checks ≤ idxCnt P.G.a.checks P.G.a.checks * 4) (e B : ℕ)
variable (tag : MTag) (ioIn ioOut : ℕ) (checkOpening : (HIn → Dig) → Cm → List Block.ZClaim → Tr → Except String Unit)
  (Rp : ZK60.RunShape.ClassifyRunPublicP ZK60.RunShape.Shield.shieldS0)
variable (tags : Role → MTag) (h64L : 64 ≤ L)
  {μ : Type} (ro : Role) (dep kv rw2 nw : ℕ) (hrw : 32 + 8 * nw ≤ L) (enc : (μ → K) →ₗ[K] (Fin (2 ^ dep) → K)) (eW : ℕ)
  (rowOf : ℕ → (Fin kv → Bool)) (colOf : ℕ → μ)
  (rA rH Q : ℕ) (hle : 2 ^ 20 ≤ P.G.a.width + P.G.a.pads) (a₁ a₂ : ℕ)
variable (LC : (HIn → Dig) → LaterCh)

/-- The forest under `Rm := fun _ => false`. -/
local notation "Fo" => forestJ (fun _ => false) Ks L st hinj hst
local notation "Sj" => stepsF (fun _ => false) Ks L off Wf hW hW64
local notation "Ef" => ChainEncF.toEnc (forestJ (fun _ => false) Ks L st hinj hst)
local notation "Tk" => toTE (toTFK (fun _ => false) Ks L off)

/-- S's first rung at the block's own parameters `(b4 k).jp.P` and S's extractor (`BatSD.hcFirst_jBXZ`'s `jB`). -/
local notation "jL" => jfJLG U hbij (cxSR tags L h64L) P.G.a hn hnQ P.G.uWords e P.G.k B P.wT Wf a₁ a₂
  (some P.kOpen) (xOfJP P.key labA labH (b4 k.1).hdrLen ((b4 k.1).hdrLen + 10)
    (clJC (L := L) pr P.key domain off (b4 k.1).hdrLen)) (b4 k.1).A
  (absDigC (chainEncB P.key domain hs L hL)) P.G.a.lanes P.G.h.lanes P.G.a.codeLog P.G.h.codeLog (fun j => (j : ℕ))
  (P.G.a.rows + P.G.h.rows) (jcCoefJ U rA rH 14 Q (layX hle (jcLayA P.G.k Q)) (layX hle (jcLayH P.G.k Q)))
  (b4 k.1).jp.P (xW2D enc eW rowOf colOf P.G.w2.width (Vw2AS tags L h64L U ro dep kv rw2 nw hrw))

include hU in
/-- **`hcFirst` IN THE EXACT FORM OF `BundleLG.J7DataTQG`'S FIELD** (module header), at block `k`, for every later
chain family `LC`, run families, prover `Adv` and replay pass `vOC`, at `Rm := fun _ => false` and
`Xw (.inr (k, .first)) := XwF … X0`. -/
theorem hcFirst_fldGSP {Sg : Sig} (E : (QB L → Dig) → Entry Sg) (R : (QB L → Dig) → RunSteps Sg)
    (Bs : (QB L → Dig) → BlockSteps Sg) (I : (QB L → Dig) → StageSteps Sg)
    (BT : (QB L → Dig) → ZK60.B6b.BlockTowerIface Sg.TS Sg.CS Sg.Dig Sg.SrcClaims Sg.TowerProof)
    (JT : (QB L → Dig) → ZK60.B6b.TowerIface Sg.TS Sg.CS Sg.Dig Sg.WideClaims Sg.JointProof)
    (segs : (QB L → Dig) → List Sg.Bytes) {β α : Type} (Adv : OC (QB L) Dig β) (vOC : β → OC (QB L) Dig α)
    (key : Option Dig) (hkeyP : P.key = key)
    (hPeq : (b4 k.1).jp.P = jPkR lrV2 tag ioIn ioOut checkOpening Rp k.1)
    (hLa : 32 + 8 * P.G.a.lanes ≤ L) (hLh : 32 + 8 * P.G.h.lanes ≤ L)
    {Wd : Wins JWin5 ι (ItF (fun _ => false) Ks L) (QB L) Dig α} {hdw hdB : α → List (ItF (fun _ => false) Ks L)}
    {εmax εB : ℝ≥0∞} {sHd sEnt sHdB : ℕ} {kT : Option Dig} {domT : List UInt8} {hLT : (startMsg domT).length ≤ L}
    (iP iA f aT a₃ : ℕ) (lbl : List UInt8) (chs : α → List (ι × List (ItF (fun _ => false) Ks L)))
    (hsT : sEnt < aT) (haT : aT ≤ a₃) (ha : 0 < a₁)
    (hwT : IsLWinK2 (fun _ => false) Ks st kT domT hLT off Wf
      (csT (jL) (fun _ => false) Ks off st hinj hst (runF (Fo) (Sj) (runP Adv vOC) chs) iP iA f lbl aT a₃
        (jfBatLab (some P.kOpen)))
      (skT (jL) aT a₃ (jfBatLab (some P.kOpen))) εmax sHd sEnt Wd hdw (.inr (k, .first)))
    (hwB : IsLWinK2 (fun _ => false) Ks st P.key domain hL off Wf (bindCs (jL)) [⟨a₁, (jL).R₁, (jL).errB⟩] εB sHdB
      (a₁ - 1) Wd hdB (.inr (k, .bind)))
    (hshT : HdShape hdw (Sj) sHd sEnt) (hshB : HdShape hdB (Sj) sHdB (a₁ - 1))
    (hwin : ∀ w o', ∃ hd, (Wd.root w, hd) ∈ chs o' ∧ Wd.heads w o' <+: hd)
    (fH : (HIn → Dig) → SrcC → FirstBlock FirstRungP)
    (encG : (Fin (P.G.a.width + P.G.a.pads) → GF) →ₗ[GF] (Fin (2 ^ P.G.a.codeLog) → GF))
    (hcode : ExtCode (jL).enc encG e)
    (htie : ∀ c4 jr, CsTieR (jcCoefJ U rA rH 14 Q (layX hle (jcLayA P.G.k Q)) (layX hle (jcLayH P.G.k Q)))
      (isAJ P.G.k P.G.a.lanes) encG e (VxAJG (cxSR tags L h64L) P.G.a.lanes P.G.a.codeLog
        (fun j : Fin (2 ^ P.G.a.codeLog) => (j : ℕ)) P.G.k (P.G.a.rows + P.G.h.rows))
      (VxHJG (cxSR tags L h64L) P.G.a.lanes P.G.h.lanes P.G.a.codeLog P.G.h.codeLog
        (fun j : Fin (2 ^ P.G.a.codeLog) => (j : ℕ)) P.G.k (P.G.a.rows + P.G.h.rows))
      (fun cu rt => (b4 k.1).csX4 cu c4 jr rt))
    (hpfx : ∀ G, ∃ R0, ((runP Adv vOC).runLog G).2 = ((b4 k.1).A.runLog G).2 ++ R0)
    (hn' : ∀ G, ∀ bga rs acc, JAccWG LC P.key domain { (b4 k.1).jp with first := fH (liftH G) } k.1 (b4 k.1).hdrLen G
      ((b4 k.1).A.run G) bga rs acc → (towerClaims (b4 k.1).jp.P acc).length ≤ P.wT)
    (X0 : (QB L → Dig) → Prop) (wB : JWin5)
    (hgl : ∀ G, RunAcc E R Bs I BT JT blocks segs G →
      evFirstG LC U key domain hs hL k.1 (jcAtH (jb4At key domain hs hL b4 G k.1) fH G) G →
      ¬ bndOf (evWin (Fo) (Sj) Wd (runP Adv vOC) chs) k.1 G →
      ¬ XwF (fun _ => false) Ks st hinj hst Wf hW hW64 off (runP Adv vOC) chs X0 G →
      GdLen (fun _ => false) Ks st hinj hst Wf hW hW64 a₁ P.key off Wd (.inr (k, .first)) (.inr (k, .bind))
        (runP Adv vOC) sEnt aT a₃ kT G)
    (hbh : ∀ G, RunAcc E R Bs I BT JT blocks segs G →
      evFirstG LC U key domain hs hL k.1 (jcAtH (jb4At key domain hs hL b4 G k.1) fH G) G →
      ¬ bndOf (evWin (Fo) (Sj) Wd (runP Adv vOC) chs) k.1 G →
      ¬ XwF (fun _ => false) Ks st hinj hst Wf hW hW64 off (runP Adv vOC) chs X0 G →
      BindHdZ (fun _ => false) Ks Wf a₁ P.key off (b4 k.1) pr Wd (.inr (k, .bind)) (runP Adv vOC) G)
    (hmsg : ∀ G, RunAcc E R Bs I BT JT blocks segs G →
      evFirstG LC U key domain hs hL k.1 (jcAtH (jb4At key domain hs hL b4 G k.1) fH G) G →
      ¬ bndOf (evWin (Fo) (Sj) Wd (runP Adv vOC) chs) k.1 G →
      ¬ XwF (fun _ => false) Ks st hinj hst Wf hW hW64 off (runP Adv vOC) chs X0 G →
      MsgIn (fun _ => false) Ks st hinj hst Wf hW hW64 a₁ off (b4 k.1) Wd (.inr (k, .first)) (.inr (k, .bind))
        (runP Adv vOC) chs iP iA f aT lbl G)
    (hBatData : ∀ G, RunAcc E R Bs I BT JT blocks segs G →
      evFirstG LC U key domain hs hL k.1 (jcAtH (jb4At key domain hs hL b4 G k.1) fH G) G →
      ¬ bndOf (evWin (Fo) (Sj) Wd (runP Adv vOC) chs) k.1 G →
      ¬ XwF (fun _ => false) Ks st hinj hst Wf hW hW64 off (runP Adv vOC) chs X0 G →
      FstBatS U Ks off st hinj hst Wf hW hW64 domain hs hL b4 k pr P tags h64L ro dep kv rw2 nw hrw enc eW rowOf
        colOf rA rH a₁ LC hLa hLh Wd wB (runP Adv vOC) chs iP iA f aT a₃ lbl G) :
    ∀ G, RunAcc E R Bs I BT JT blocks segs G →
      evFirstG LC U key domain hs hL k.1 (jcAtH (jb4At key domain hs hL b4 G k.1) fH G) G →
      ¬ bndOf (evWin (Fo) (Sj) Wd (runP Adv vOC) chs) k.1 G →
      evWin (Fo) (Sj) Wd (runP Adv vOC) chs (.inr (k, .first)) G
        ∨ XwF (fun _ => false) Ks st hinj hst Wf hW hW64 off (runP Adv vOC) chs X0 G := by
  subst hkeyP
  have hwT' : IsLWinK2 (fun _ => false) Ks st kT domT hLT off Wf
      (csT (jL) (fun _ => false) Ks off st hinj hst (runF (Fo) (Sj) (runP Adv vOC) chs) iP iA f lbl aT a₃
        (jfBatLab (some P.kOpen)))
      (skT (jL) aT a₃ (jfBatLab (some P.kOpen))) εmax sHd sEnt Wd hdw (.inr (k, .first)) := by
    exact hwT
  have hwB' : IsLWinK2 (fun _ => false) Ks st P.key domain hL off Wf (bindCs (jL)) [⟨a₁, (jL).R₁, (jL).errB⟩] εB
      sHdB (a₁ - 1) Wd hdB (.inr (k, .bind)) := by
    exact hwB
  have hcode' : ExtCode (jL).enc encG e := by
    exact hcode
  refine hcFirst_jBXZP U hbij (fun _ => false) Ks st hinj hst (cxSR tags L h64L) P.G.a hn hnQ P.G.uWords e P.G.k B
    P.wT Wf hW hW64 a₁ a₂ (some P.kOpen) P.key domain hs hL off (b4 k.1) pr P.G.a.lanes P.G.h.lanes P.G.a.codeLog
    P.G.h.codeLog
    (fun j => (j : ℕ)) (P.G.a.rows + P.G.h.rows)
    (jcCoefJ U rA rH 14 Q (layX hle (jcLayA P.G.k Q)) (layX hle (jcLayH P.G.k Q)))
    (xW2D enc eW rowOf colOf P.G.w2.width (Vw2AS tags L h64L U ro dep kv rw2 nw hrw)) LC
    k iP iA f aT a₃ lbl (jfBatLab (some P.kOpen)) (runP Adv vOC) chs hsT haT ha hwT' hwB' hshT hshB
    hwin fH encG hcode' htie hpfx hn'
    (RunAcc E R Bs I BT JT blocks segs)
    (fun G => evFirstG LC U P.key domain hs hL k.1 (jcAtH (jb4At P.key domain hs hL b4 G k.1) fH G) G)
    X0 (fun G h => h) hgl hbh hmsg ?_
  intro G hAcc hBad hNbd hNx
  rw [hPeq, jfJLG_lsc (h := BatSP.jPkR_lsc tag ioIn ioOut checkOpening Rp lrV2 k.1)]
  have hng : ¬ FreshHitQ (guessTgtJ (fun _ => false) Ks st hinj hst)
      ((runF (Fo) (Sj) (runP Adv vOC) chs).runLog G).2 := fun h => hNx (Or.inl h)
  have hnc : NoCollL ((runF (Fo) (Sj) (runP Adv vOC) chs).runLog G).2 :=
    Classical.byContradiction fun h => hNx (Or.inr (Or.inl h))
  obtain ⟨o, hio, haT10, ha₃, hwinB, hrootB, ⟨Z, rB, hZ, h1ok, hFvB⟩, ⟨s0, hsa, hiA, hiH, hlS⟩, hfr, hpl, ⟨m0, hm0⟩, hsw, fR, bga,
    rs, acc, hAo, hWa, hsrc, hrA, hrH, hkr, hnw, hrows, hmw, hu2, h64a, hfit, hPm, hd1, C, nttLog, E', scJ, hse, hf,
    htg, hcf, hoA, hoH, hva, hvh, hkO, hGg, hzB, hwT'', pk, hpk, hsq, hdec, hm2, hwB'', hW2, hra, hrh,
    hrowsK, h1fit, ⟨hLT', hrootT⟩, hTow, hXAH⟩ := hBatData G hAcc hBad hNbd hNx
  have h := hbat_jBFSP U hU hbij (fun _ => false) Ks off st hinj hst Wf hW hW64 domain hs hL (b4 k.1) pr P o hn hnQ
    e B tag ioIn ioOut checkOpening Rp tags h64L ro dep kv rw2 nw hrw enc eW rowOf colOf rA rH Q hle k.1 a₂ LC
    Wd (.inr (k, .first)) wB (runP Adv vOC) chs G iP iA f aT a₃ lbl (hpfx G) hng hnc hwinB hrootB rB Z hZ hFvB s0
    hsa hiA hiH hlS hfr hpl m0 hm0 hsw fR bga rs acc hAo hWa hPeq hsrc hrA hrH hkr hnw hrows hmw hu2 h64a hfit hPm
    hd1 C nttLog E' scJ hse hf htg hcf hoA hoH hva hvh hkO hGg hzB hwT'' pk hpk hsq hdec hm2 hwB'' hW2 hra hrh hLa hLh
    hrowsK h1ok h1fit hLT' hrootT hTow haT10 ha₃ hXAH
  rw [hio] at h
  exact h

end Fld

/-! ## Non-vacuity -/

section NonVac

/-- `BatSF`'s. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := ZK60.Lib.SegmentRun.JRunSoundClosure.BatSF.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness ZK60.Lib.SegmentRun.JRunSoundClosure.BatPfF.nonVacuitySpec := ZK60.Lib.SegmentRun.JRunSoundClosure.BatSF.nonVacuity

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.BatPfF
