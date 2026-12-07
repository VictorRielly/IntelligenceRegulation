/-
Profile J v2 (D109), lane J7 instance (ruling J7b-2 (a)), the `evFirstG` restatement of `hcFirst`, part 7: **the
field form of `hcFirst` at S**.

* **`hcFirst_fldS`**: `BatFldG.hcFirst_fldG` at S's later chain `LC := laterChainR lrV2`, S's run families read at the
  prover's statement (`E := aF (sES cfg) (aProj s0 A)`, `R := aF (sRS cfg Ics) (aProj s0 A)`, `B := aF (sBS cfg) …`,
  `I := aF (sIS cfg) …`, `BT := aF (sBTS cfg) …`, `JT := aF (sJTS cfg) …`, `segs := aSg (aProj s0 A)`), the prover
  `Adv := aProj s0 A` and `key := cfg.key`: the conclusion is `BundleLG.J7DataTQG`'s field `hcFirst` at
  `FinalCSJ.jDeployedSU_knowledgeSoundF`'s `vd` (with `Rm := fun _ => false`, `Xw (.inr (k, .first)) := XwF … X0`,
  and `domain`, `hs`, `hL`, `b4` the bundle's: `cfg.domain`, `hs_of_domS hdom`, `hL_of_domS hdom hL20`, `b4f A`).
  The premises are `hcFirst_fldG`'s at these values (none carrying a conclusion). No probability bound; the constant
  does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `FirstCtAsm`'s (the side event holds through `X0`; failure fixture: with
`X0` false and no guess or collision it fails).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatFldG
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FinalSJ
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option quotPrecheck false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.BatFldS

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
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatFldG (FstBatG hcFirst_fldG)
open scoped ENNReal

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
  {μ : Type} (ro : Role) (dep kv rw2 : ℕ) (enc : (μ → K) →ₗ[K] (Fin (2 ^ dep) → K)) (eW : ℕ)
  (rowOf : ℕ → (Fin kv → Bool)) (colOf : ℕ → μ)
  (rA rH Q : ℕ) (hle : 2 ^ 20 ≤ P.G.a.width + P.G.a.pads) (a₁ a₂ : ℕ)
variable (LC : (HIn → Dig) → LaterCh)

/-- The forest under `Rm := fun _ => false`. -/
local notation "Fo" => forestJ (fun _ => false) Ks L st hinj hst
local notation "Sj" => stepsF (fun _ => false) Ks L off Wf hW hW64
local notation "Ef" => ChainEncF.toEnc (forestJ (fun _ => false) Ks L st hinj hst)
local notation "Tk" => toTE (toTFK (fun _ => false) Ks L off)

/-- J's first rung at its installed tables, at the constant windows `a₁`, `a₂` (the bundle's `.first`/`.bind`). -/
local notation "jI" => jfI U hbij P.G.a hn hnQ P.G.uWords e P.G.k B P.wT Wf a₁ a₂
  (some P.kOpen) (xOfJP P.key labA labH (b4 k.1).hdrLen ((b4 k.1).hdrLen + 10)
    (clJC (L := L) pr P.key domain off (b4 k.1).hdrLen)) tag ioIn ioOut checkOpening Rp tags h64L (b4 k.1).A
  (absDigC (chainEncB P.key domain hs L hL)) P.G.a.lanes P.G.a.codeLog P.G.h.codeLog (fun j => (j : ℕ))
  (P.G.a.rows + P.G.h.rows) (xW2D enc eW rowOf colOf P.G.w2.width (Vw2A tags L h64L U ro dep kv rw2)) rA rH Q hle k.1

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
theorem hcFirst_fldS {α : Type} (vOC : ClsStmt Hdr × JFrames → OC (QB L) Dig α)
    (hkeyP : P.key = cfg.key)
    (hPeq : (b4 k.1).jp.P = jPk tag ioIn ioOut checkOpening Rp k.1)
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
      (isAJ P.G.k P.G.a.lanes) encG e (VxAJ tags L h64L P.G.a.lanes P.G.a.codeLog P.G.h.codeLog
        (fun j : Fin (2 ^ P.G.a.codeLog) => (j : ℕ)) P.G.k (P.G.a.rows + P.G.h.rows))
      (VxHJ tags L h64L P.G.a.lanes P.G.a.codeLog P.G.h.codeLog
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
      BindHd (fun _ => false) Ks Wf a₁ P.key off (b4 k.1) pr Wd (.inr (k, .bind)) (runP (aProj s0 A) vOC) G)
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
      FstBatG U Ks off st hinj hst Wf hW hW64 domain hs hL b4 k pr P tag ioIn ioOut checkOpening Rp tags h64L ro dep kv
        rw2 enc eW rowOf colOf rA rH a₁ (laterChainR lrV2) Wd wB (runP (aProj s0 A) vOC) chs iP iA f aT a₃ lbl G) :
    ∀ G, (RA) G →
      evFirstG (laterChainR lrV2) U cfg.key domain hs hL k.1 (jcAtH (jb4At cfg.key domain hs hL b4 G k.1) fH G) G →
      ¬ bndOf (evWin (Fo) (Sj) Wd (runP (aProj s0 A) vOC) chs) k.1 G →
      evWin (Fo) (Sj) Wd (runP (aProj s0 A) vOC) chs (.inr (k, .first)) G
        ∨ XwF (fun _ => false) Ks st hinj hst Wf hW hW64 off (runP (aProj s0 A) vOC) chs X0 G :=
  hcFirst_fldG U hU hbij Ks off st hinj hst Wf hW hW64 domain hs hL b4 k pr P hn hnQ e B tag ioIn ioOut checkOpening Rp
    tags h64L ro dep kv rw2 enc eW rowOf colOf rA rH Q hle a₁ a₂ (laterChainR lrV2)
    (aF (sES (Vi := Vi) (prt := prt) cfg) (aProj s0 A)) (aF (sRS cfg Ics) (aProj s0 A))
    (aF (sBS (Vi := Vi) (prt := prt) cfg) (aProj s0 A)) (aF (sIS (Vi := Vi) (prt := prt) cfg) (aProj s0 A))
    (aF (sBTS (Vi := Vi) (prt := prt) cfg) (aProj s0 A)) (aF (sJTS (Vi := Vi) (prt := prt) cfg) (aProj s0 A))
    (aSg (aProj s0 A)) (aProj s0 A) vOC cfg.key hkeyP hPeq iP iA f aT a₃ lbl chs hsT haT ha hwT hwB hshT hshB hwin fH
    encG hcode htie fk hbiA hn' X0 wB hgl hbh hmsg hBatData

end Fld

/-! ## Non-vacuity -/

section NonVac

/-- The component's non-vacuity (gate convention): `FirstCtAsm`'s (the side event holds through `X0`; failure fixture:
with `X0` false and no guess or collision it fails). No probability bound. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := FirstCtAsm.nonVacuitySpec.Fixture
  premises x := FirstCtAsm.nonVacuitySpec.premises x
  honestAccepts x := FirstCtAsm.nonVacuitySpec.honestAccepts x

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := by
  obtain ⟨x, h1, h2⟩ := FirstCtAsm.nonVacuity
  exact ⟨x, h1, h2⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.BatFldS
