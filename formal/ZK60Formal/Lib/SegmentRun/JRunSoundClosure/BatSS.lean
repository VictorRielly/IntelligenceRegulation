/-
Profile J v2 (D109), lane J7 instance, ruling (a) on the first-rung S-instance finding, layer E (part 5): **`hcFirst`
at S's families, in the form of the guarded bundle `BundleSG.J7DataTQS`'s field, at S's objects** (the twin of
`BatZS`, hence of `BatFldS` / `BatFldSG`, with the bind window's heads at a whole-step parse `Z`).

* **`hcFirst_fldSS`**: `BatSF.hcFirst_fldGS` at `LC := laterChainR lrV2`, S's families at the prover's statement,
  `Adv := aProj s0 A`, `key := cfg.key`;
* **`hcFirst_fldSGS`**: the guarded form: the conclusion is `J7DataTQS.hcFirst`'s body at block `k` with
  `Xw (.inr (k, .first)) := X0` (the guards refute the guess and collision disjuncts, `BatFldSG.xwF_guard`).

Every object is S's: block parameters `hPeq : (b4 k).jp.P = jPkR lrV2 ..`, the first rung `BatRJ.jfJLG` at S's
extractor `BatRX.cxSR` (windows and code tie at it, the tie at `VxAJG`/`VxHJG (cxSR ..)`), per-oracle data
`BatSF.FstBatS` (`maskFieldR lrV2`, `firstBlockR lrV2`, `W2GoodAS`, `TowVR lrV2`, `EvFirstAHS` with `firstVJS`), the
bind window's heads `BatZB.BindHdZ`. At S's bundle the block instances are `b4 := SBLs.b4SSw ..`; with its `RD` at `BatRS.jcRJS ..` (the
recorded interface) `htie` comes from `BatRS.jcRJS_tie`; every other argument is a parameter here. No premise carries a
conclusion; no probability bound; the constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `BatZB`'s, at block `1` (the header parse `zhJ` parses under the shared
rule and has the header's operations; failure control: the unit-step form does not parse).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatSF
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatZS
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option quotPrecheck false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.BatSS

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
open ZK60.ProtocolClassify (RtPart ClsStmt)
open ZK60.Exec.StageV (IncV)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2 laterChainR)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.InstalledReceiptLaw (JFrames)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RtIncLJ (RtIncL)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SigAd (gIn)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AdaptDeployedJ (aProj)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinASJ (sES sRS sBS sIS sBTS sJTS aF aSg)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinalSJ (AdvS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatFldG (FstBatG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatFldS (hcFirst_fldS)
open scoped ENNReal
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatFldSG (xwF_guard)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatZB (BindHdZ)

open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (jPkR)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CenSrcSJ (Vw2AS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatRX (cxSR VxAJG VxHJG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatRJ (jfJLG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatSF (FstBatS hcFirst_fldGS)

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

/-- S's first rung at the block's own parameters `(b4 k).jp.P` and S's extractor (`BatSF.hcFirst_fldGS`'s `jL`). -/
local notation "jI" => jfJLG U hbij (cxSR tags L h64L) P.G.a hn hnQ P.G.uWords e P.G.k B P.wT Wf a₁ a₂
  (some P.kOpen) (xOfJP P.key labA labH (b4 k.1).hdrLen ((b4 k.1).hdrLen + 10)
    (clJC (L := L) pr P.key domain off (b4 k.1).hdrLen)) (b4 k.1).A
  (absDigC (chainEncB P.key domain hs L hL)) P.G.a.lanes P.G.h.lanes P.G.a.codeLog P.G.h.codeLog (fun j => (j : ℕ))
  (P.G.a.rows + P.G.h.rows) (jcCoefJ U rA rH 14 Q (layX hle (jcLayA P.G.k Q)) (layX hle (jcLayH P.G.k Q)))
  (b4 k.1).jp.P (xW2D enc eW rowOf colOf P.G.w2.width (Vw2AS tags L h64L U ro dep kv rw2 nw hrw))

variable {Hdr PB Θ : Type} {Rr : ClassifyRunPublicP shieldS0} (cfg : JDeployedConfigS Hdr PB Θ Rr)
  {Vi : IncV} {prt : RtPart}
  (Ics : ∀ s : ClsStmt Hdr, RtIncL lrV2 L (fun _ : Unit => Vi) (fun _ => gIn (cfg.pubAt s)) prt)
  (s0 : ClsStmt Hdr) (A : AdvS Hdr L)

/-- S's run acceptance at the prover's statement. -/
local notation "RA" => RunAcc (aF (sES (Vi := Vi) (prt := prt) cfg) (aProj s0 A)) (aF (sRS cfg Ics) (aProj s0 A))
  (aF (sBS (Vi := Vi) (prt := prt) cfg) (aProj s0 A)) (aF (sIS (Vi := Vi) (prt := prt) cfg) (aProj s0 A))
  (aF (sBTS (Vi := Vi) (prt := prt) cfg) (aProj s0 A)) (aF (sJTS (Vi := Vi) (prt := prt) cfg) (aProj s0 A)) blocks
  (aSg (aProj s0 A))

include hU in
/-- **`hcFirst` AT S IN THE FORM OF `BundleLG.J7DataTQG`'S FIELD** (module header): `hcFirst_fldG` at
`LC := laterChainR lrV2`, S's families at the prover's statement, `Adv := aProj s0 A`, `key := cfg.key`. -/
theorem hcFirst_fldSS {α : Type} (vOC : ClsStmt Hdr × JFrames → OC (QB L) Dig α)
    (hkeyP : P.key = cfg.key)
    (hPeq : (b4 k.1).jp.P = jPkR lrV2 tag ioIn ioOut checkOpening Rp k.1)
    (hLa : 32 + 8 * P.G.a.lanes ≤ L) (hLh : 32 + 8 * P.G.h.lanes ≤ L)
    {Wd : Wins JWin5 ι (ItF (fun _ => false) Ks L) (QB L) Dig α} {hdw hdB : α → List (ItF (fun _ => false) Ks L)}
    {εmax εB : ℝ≥0∞} {sHd sEnt sHdB : ℕ} {kT : Option Dig} {domT : List UInt8} {hLT : (startMsg domT).length ≤ L}
    (iP iA f aT a₃ : ℕ) (lbl : List UInt8) (chs : α → List (ι × List (ItF (fun _ => false) Ks L)))
    (hsT : sEnt < aT) (haT : aT ≤ a₃) (ha : 0 < a₁)
    (hwT : IsLWinK2 (fun _ => false) Ks st kT domT hLT off Wf
      (csT (jI) (fun _ => false) Ks off st hinj hst (runF (Fo) (Sj) (runP (aProj s0 A) vOC) chs) iP iA f lbl aT a₃
        (jfBatLab (some P.kOpen)))
      (skT (jI) aT a₃ (jfBatLab (some P.kOpen))) εmax sHd sEnt Wd hdw (.inr (k, .first)))
    (hwB : IsLWinK2 (fun _ => false) Ks st P.key domain hL off Wf (bindCs (jI)) [⟨a₁, (jI).R₁, (jI).errB⟩] εB sHdB
      (a₁ - 1) Wd hdB (.inr (k, .bind)))
    (hshT : HdShape hdw (Sj) sHd sEnt) (hshB : HdShape hdB (Sj) sHdB (a₁ - 1))
    (hwin : ∀ w o', ∃ hd, (Wd.root w, hd) ∈ chs o' ∧ Wd.heads w o' <+: hd)
    (fH : (HIn → Dig) → SrcC → FirstBlock FirstRungP)
    (encG : (Fin (P.G.a.width + P.G.a.pads) → GF) →ₗ[GF] (Fin (2 ^ P.G.a.codeLog) → GF))
    (hcode : ExtCode (jI).enc encG e)
    (htie : ∀ c4 jr, CsTieR (jcCoefJ U rA rH 14 Q (layX hle (jcLayA P.G.k Q)) (layX hle (jcLayH P.G.k Q)))
      (isAJ P.G.k P.G.a.lanes) encG e (VxAJG (cxSR tags L h64L) P.G.a.lanes P.G.a.codeLog
        (fun j : Fin (2 ^ P.G.a.codeLog) => (j : ℕ)) P.G.k (P.G.a.rows + P.G.h.rows))
      (VxHJG (cxSR tags L h64L) P.G.a.lanes P.G.h.lanes P.G.a.codeLog P.G.h.codeLog
        (fun j : Fin (2 ^ P.G.a.codeLog) => (j : ℕ)) P.G.k (P.G.a.rows + P.G.h.rows))
      (fun cu rt => (b4 k.1).csX4 cu c4 jr rt))
    (fk : α → JOut) (hbiA : (b4 k.1).A = (runP (aProj s0 A) vOC).bind (fun a => OC.ret (fk a)))
    (hn' : ∀ G, ∀ bga rs acc, JAccWG (laterChainR lrV2) P.key domain { (b4 k.1).jp with first := fH (liftH G) } k.1 (b4 k.1).hdrLen G
      ((b4 k.1).A.run G) bga rs acc → (towerClaims (b4 k.1).jp.P acc).length ≤ P.wT)
    (X0 : (QB L → Dig) → Prop) (wB : JWin5)
    (hgl : ∀ G, (RA) G →
      evFirstG (laterChainR lrV2) U cfg.key domain hs hL k.1 (jcAtH (jb4At cfg.key domain hs hL b4 G k.1) fH G) G →
      ¬ bndOf (evWin (Fo) (Sj) Wd (runP (aProj s0 A) vOC) chs) k.1 G →
      ¬ XwF (fun _ => false) Ks st hinj hst Wf hW hW64 off (runP (aProj s0 A) vOC) chs X0 G →
      GdLen (fun _ => false) Ks st hinj hst Wf hW hW64 a₁ P.key off Wd (.inr (k, .first)) (.inr (k, .bind))
        (runP (aProj s0 A) vOC) sEnt aT a₃ kT G)
    (hbh : ∀ G, (RA) G →
      evFirstG (laterChainR lrV2) U cfg.key domain hs hL k.1 (jcAtH (jb4At cfg.key domain hs hL b4 G k.1) fH G) G →
      ¬ bndOf (evWin (Fo) (Sj) Wd (runP (aProj s0 A) vOC) chs) k.1 G →
      ¬ XwF (fun _ => false) Ks st hinj hst Wf hW hW64 off (runP (aProj s0 A) vOC) chs X0 G →
      BindHdZ (fun _ => false) Ks Wf a₁ P.key off (b4 k.1) pr Wd (.inr (k, .bind)) (runP (aProj s0 A) vOC) G)
    (hmsg : ∀ G, (RA) G →
      evFirstG (laterChainR lrV2) U cfg.key domain hs hL k.1 (jcAtH (jb4At cfg.key domain hs hL b4 G k.1) fH G) G →
      ¬ bndOf (evWin (Fo) (Sj) Wd (runP (aProj s0 A) vOC) chs) k.1 G →
      ¬ XwF (fun _ => false) Ks st hinj hst Wf hW hW64 off (runP (aProj s0 A) vOC) chs X0 G →
      MsgIn (fun _ => false) Ks st hinj hst Wf hW hW64 a₁ off (b4 k.1) Wd (.inr (k, .first)) (.inr (k, .bind))
        (runP (aProj s0 A) vOC) chs iP iA f aT lbl G)
    (hBatData : ∀ G, (RA) G →
      evFirstG (laterChainR lrV2) U cfg.key domain hs hL k.1 (jcAtH (jb4At cfg.key domain hs hL b4 G k.1) fH G) G →
      ¬ bndOf (evWin (Fo) (Sj) Wd (runP (aProj s0 A) vOC) chs) k.1 G →
      ¬ XwF (fun _ => false) Ks st hinj hst Wf hW hW64 off (runP (aProj s0 A) vOC) chs X0 G →
      FstBatS U Ks off st hinj hst Wf hW hW64 domain hs hL b4 k pr P tags h64L ro dep kv rw2 nw hrw enc eW rowOf
        colOf rA rH a₁ (laterChainR lrV2) hLa hLh Wd wB (runP (aProj s0 A) vOC) chs iP iA f aT a₃ lbl G) :
    ∀ G, (RA) G →
      evFirstG (laterChainR lrV2) U cfg.key domain hs hL k.1 (jcAtH (jb4At cfg.key domain hs hL b4 G k.1) fH G) G →
      ¬ bndOf (evWin (Fo) (Sj) Wd (runP (aProj s0 A) vOC) chs) k.1 G →
      evWin (Fo) (Sj) Wd (runP (aProj s0 A) vOC) chs (.inr (k, .first)) G
        ∨ XwF (fun _ => false) Ks st hinj hst Wf hW hW64 off (runP (aProj s0 A) vOC) chs X0 G :=
  hcFirst_fldGS U hU hbij Ks off st hinj hst Wf hW hW64 domain hs hL b4 k pr P hn hnQ e B tag ioIn ioOut checkOpening Rp
    tags h64L ro dep kv rw2 nw hrw enc eW rowOf colOf rA rH Q hle a₁ a₂ (laterChainR lrV2)
    (aF (sES (Vi := Vi) (prt := prt) cfg) (aProj s0 A)) (aF (sRS cfg Ics) (aProj s0 A))
    (aF (sBS (Vi := Vi) (prt := prt) cfg) (aProj s0 A)) (aF (sIS (Vi := Vi) (prt := prt) cfg) (aProj s0 A))
    (aF (sBTS (Vi := Vi) (prt := prt) cfg) (aProj s0 A)) (aF (sJTS (Vi := Vi) (prt := prt) cfg) (aProj s0 A))
    (aSg (aProj s0 A)) (aProj s0 A) vOC cfg.key hkeyP hPeq hLa hLh iP iA f aT a₃ lbl chs hsT haT ha hwT hwB hshT hshB hwin fH
    encG hcode htie fk hbiA hn' X0 wB hgl hbh hmsg hBatData

end Fld

/-! ## 2. At S -/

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

/-- S's first rung at the block's own parameters `(b4 k).jp.P` and S's extractor (`BatSF.hcFirst_fldGS`'s `jL`). -/
local notation "jI" => jfJLG U hbij (cxSR tags L h64L) P.G.a hn hnQ P.G.uWords e P.G.k B P.wT Wf a₁ a₂
  (some P.kOpen) (xOfJP P.key labA labH (b4 k.1).hdrLen ((b4 k.1).hdrLen + 10)
    (clJC (L := L) pr P.key domain off (b4 k.1).hdrLen)) (b4 k.1).A
  (absDigC (chainEncB P.key domain hs L hL)) P.G.a.lanes P.G.h.lanes P.G.a.codeLog P.G.h.codeLog (fun j => (j : ℕ))
  (P.G.a.rows + P.G.h.rows) (jcCoefJ U rA rH 14 Q (layX hle (jcLayA P.G.k Q)) (layX hle (jcLayH P.G.k Q)))
  (b4 k.1).jp.P (xW2D enc eW rowOf colOf P.G.w2.width (Vw2AS tags L h64L U ro dep kv rw2 nw hrw))

variable {Hdr PB Θ : Type} {Rr : ClassifyRunPublicP shieldS0} (cfg : JDeployedConfigS Hdr PB Θ Rr)
  {Vi : IncV} {prt : RtPart}
  (Ics : ∀ s : ClsStmt Hdr, RtIncL lrV2 L (fun _ : Unit => Vi) (fun _ => gIn (cfg.pubAt s)) prt)
  (s0 : ClsStmt Hdr) (A : AdvS Hdr L)

/-- S's run acceptance at the prover's statement. -/
local notation "RA" => RunAcc (aF (sES (Vi := Vi) (prt := prt) cfg) (aProj s0 A)) (aF (sRS cfg Ics) (aProj s0 A))
  (aF (sBS (Vi := Vi) (prt := prt) cfg) (aProj s0 A)) (aF (sIS (Vi := Vi) (prt := prt) cfg) (aProj s0 A))
  (aF (sBTS (Vi := Vi) (prt := prt) cfg) (aProj s0 A)) (aF (sJTS (Vi := Vi) (prt := prt) cfg) (aProj s0 A)) blocks
  (aSg (aProj s0 A))

include hU in
/-- **`hcFirst` AT S IN THE FORM OF THE GUARDED BUNDLE `BundleSG.J7DataTQS`'S FIELD** (module header): under the
guards the side event is `X0`; the bind window's heads at ANY whole-step parse `Z` (`BindHdZ`, `FstBatS`), so
the premises are dischargeable at every block. -/
theorem hcFirst_fldSGS {α : Type} (vOC : ClsStmt Hdr × JFrames → OC (QB L) Dig α)
    (hkeyP : P.key = cfg.key)
    (hPeq : (b4 k.1).jp.P = jPkR lrV2 tag ioIn ioOut checkOpening Rp k.1)
    (hLa : 32 + 8 * P.G.a.lanes ≤ L) (hLh : 32 + 8 * P.G.h.lanes ≤ L)
    {Wd : Wins JWin5 ι (ItF (fun _ => false) Ks L) (QB L) Dig α} {hdw hdB : α → List (ItF (fun _ => false) Ks L)}
    {εmax εB : ℝ≥0∞} {sHd sEnt sHdB : ℕ} {kT : Option Dig} {domT : List UInt8} {hLT : (startMsg domT).length ≤ L}
    (iP iA f aT a₃ : ℕ) (lbl : List UInt8) (chs : α → List (ι × List (ItF (fun _ => false) Ks L)))
    (hsT : sEnt < aT) (haT : aT ≤ a₃) (ha : 0 < a₁)
    (hwT : IsLWinK2 (fun _ => false) Ks st kT domT hLT off Wf
      (csT (jI) (fun _ => false) Ks off st hinj hst (runF (Fo) (Sj) (runP (aProj s0 A) vOC) chs) iP iA f lbl aT a₃
        (jfBatLab (some P.kOpen)))
      (skT (jI) aT a₃ (jfBatLab (some P.kOpen))) εmax sHd sEnt Wd hdw (.inr (k, .first)))
    (hwB : IsLWinK2 (fun _ => false) Ks st P.key domain hL off Wf (bindCs (jI)) [⟨a₁, (jI).R₁, (jI).errB⟩] εB sHdB
      (a₁ - 1) Wd hdB (.inr (k, .bind)))
    (hshT : HdShape hdw (Sj) sHd sEnt) (hshB : HdShape hdB (Sj) sHdB (a₁ - 1))
    (hwin : ∀ w o', ∃ hd, (Wd.root w, hd) ∈ chs o' ∧ Wd.heads w o' <+: hd)
    (fH : (HIn → Dig) → SrcC → FirstBlock FirstRungP)
    (encG : (Fin (P.G.a.width + P.G.a.pads) → GF) →ₗ[GF] (Fin (2 ^ P.G.a.codeLog) → GF))
    (hcode : ExtCode (jI).enc encG e)
    (htie : ∀ c4 jr, CsTieR (jcCoefJ U rA rH 14 Q (layX hle (jcLayA P.G.k Q)) (layX hle (jcLayH P.G.k Q)))
      (isAJ P.G.k P.G.a.lanes) encG e (VxAJG (cxSR tags L h64L) P.G.a.lanes P.G.a.codeLog
        (fun j : Fin (2 ^ P.G.a.codeLog) => (j : ℕ)) P.G.k (P.G.a.rows + P.G.h.rows))
      (VxHJG (cxSR tags L h64L) P.G.a.lanes P.G.h.lanes P.G.a.codeLog P.G.h.codeLog
        (fun j : Fin (2 ^ P.G.a.codeLog) => (j : ℕ)) P.G.k (P.G.a.rows + P.G.h.rows))
      (fun cu rt => (b4 k.1).csX4 cu c4 jr rt))
    (fk : α → JOut) (hbiA : (b4 k.1).A = (runP (aProj s0 A) vOC).bind (fun a => OC.ret (fk a)))
    (hn' : ∀ G, ∀ bga rs acc, JAccWG (laterChainR lrV2) P.key domain { (b4 k.1).jp with first := fH (liftH G) } k.1 (b4 k.1).hdrLen G
      ((b4 k.1).A.run G) bga rs acc → (towerClaims (b4 k.1).jp.P acc).length ≤ P.wT)
    (X0 : (QB L → Dig) → Prop) (wB : JWin5)
    (hgl : ∀ G, (RA) G →
      evFirstG (laterChainR lrV2) U cfg.key domain hs hL k.1 (jcAtH (jb4At cfg.key domain hs hL b4 G k.1) fH G) G →
      ¬ bndOf (evWin (Fo) (Sj) Wd (runP (aProj s0 A) vOC) chs) k.1 G →
      ¬ XwF (fun _ => false) Ks st hinj hst Wf hW hW64 off (runP (aProj s0 A) vOC) chs X0 G →
      GdLen (fun _ => false) Ks st hinj hst Wf hW hW64 a₁ P.key off Wd (.inr (k, .first)) (.inr (k, .bind))
        (runP (aProj s0 A) vOC) sEnt aT a₃ kT G)
    (hbh : ∀ G, (RA) G →
      evFirstG (laterChainR lrV2) U cfg.key domain hs hL k.1 (jcAtH (jb4At cfg.key domain hs hL b4 G k.1) fH G) G →
      ¬ bndOf (evWin (Fo) (Sj) Wd (runP (aProj s0 A) vOC) chs) k.1 G →
      ¬ XwF (fun _ => false) Ks st hinj hst Wf hW hW64 off (runP (aProj s0 A) vOC) chs X0 G →
      BindHdZ (fun _ => false) Ks Wf a₁ P.key off (b4 k.1) pr Wd (.inr (k, .bind)) (runP (aProj s0 A) vOC) G)
    (hmsg : ∀ G, (RA) G →
      evFirstG (laterChainR lrV2) U cfg.key domain hs hL k.1 (jcAtH (jb4At cfg.key domain hs hL b4 G k.1) fH G) G →
      ¬ bndOf (evWin (Fo) (Sj) Wd (runP (aProj s0 A) vOC) chs) k.1 G →
      ¬ XwF (fun _ => false) Ks st hinj hst Wf hW hW64 off (runP (aProj s0 A) vOC) chs X0 G →
      MsgIn (fun _ => false) Ks st hinj hst Wf hW hW64 a₁ off (b4 k.1) Wd (.inr (k, .first)) (.inr (k, .bind))
        (runP (aProj s0 A) vOC) chs iP iA f aT lbl G)
    (hBatData : ∀ G, (RA) G →
      evFirstG (laterChainR lrV2) U cfg.key domain hs hL k.1 (jcAtH (jb4At cfg.key domain hs hL b4 G k.1) fH G) G →
      ¬ bndOf (evWin (Fo) (Sj) Wd (runP (aProj s0 A) vOC) chs) k.1 G →
      ¬ XwF (fun _ => false) Ks st hinj hst Wf hW hW64 off (runP (aProj s0 A) vOC) chs X0 G →
      FstBatS U Ks off st hinj hst Wf hW hW64 domain hs hL b4 k pr P tags h64L ro dep kv rw2 nw hrw enc eW rowOf
        colOf rA rH a₁ (laterChainR lrV2) hLa hLh Wd wB (runP (aProj s0 A) vOC) chs iP iA f aT a₃ lbl G) :
    ∀ G, (RA) G →
      ¬ FreshHitQ (guessTgtJ (fun _ => false) Ks st hinj hst) (OC.runLog G (runF (Fo) (Sj) ((aProj s0 A).bind vOC)
        chs)).2 →
      NoCollL (OC.runLog G (runF (Fo) (Sj) ((aProj s0 A).bind vOC) chs)).2 →
      evFirstG (laterChainR lrV2) U cfg.key domain hs hL k.1 (jcAtH (jb4At cfg.key domain hs hL b4 G k.1) fH G) G →
      ¬ bndOf (evWin (Fo) (Sj) Wd (runP (aProj s0 A) vOC) chs) k.1 G →
      evWin (Fo) (Sj) Wd (runP (aProj s0 A) vOC) chs (.inr (k, .first)) G ∨ X0 G := fun G hRA hng hnc hev hbnd =>
  xwF_guard _ chs X0 G _ hng hnc
    (hcFirst_fldSS U hU hbij Ks off st hinj hst Wf hW hW64 domain hs hL b4 k pr P hn hnQ e B tag ioIn ioOut checkOpening
      Rp tags h64L ro dep kv rw2 nw hrw enc eW rowOf colOf rA rH Q hle a₁ a₂ cfg Ics s0 A vOC hkeyP hPeq hLa hLh iP iA f aT a₃ lbl chs
      hsT haT ha hwT hwB hshT hshB hwin fH encG hcode htie fk hbiA hn' X0 wB hgl hbh hmsg hBatData G hRA hev hbnd)

end Fld

/-! ## Non-vacuity -/

section NonVac

/-- The component's non-vacuity (gate convention): `BatZB`'s, at block `1` (the header parse `zhJ` parses under the
shared rule and has the header's operations; failure control: the unit-step form does not parse). No probability
bound. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := BatZB.nonVacuitySpec.Fixture
  premises x := BatZB.nonVacuitySpec.premises x
  honestAccepts x := BatZB.nonVacuitySpec.honestAccepts x

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := by
  obtain ⟨x, h1, h2⟩ := BatZB.nonVacuity
  exact ⟨x, h1, h2⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.BatSS
