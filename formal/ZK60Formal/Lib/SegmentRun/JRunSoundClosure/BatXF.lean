/-
D108, the S bundle's window system (the J7 instance lane), coordinator ruling M4: **`hcFirst` at S concluding at the
final side family's `.first` event** `SWSdS.xFS … k` (= `SWDry.XwFin (.inr (k, .first))` by `SWXw.XwS_first`, `rfl`),
at `BatPin`'s objects: the prover `AfS … (aProj s0 A)`, the roots `rAS`, `rHS`, the salted verifier part `VfS`, the
digest reader `absOfS`, the lanes of `GfS` with `hLaS`, `hLhS`.

* **`nEvF_S`**: the alignment: `¬ xFS … k G` is `FstBatS`'s side conjunct `¬ EvFirstAHS …` at block `k`'s prover
  `Ab`, S's first parameters `PS := BatSI.jSegS cfg.key kO n cnt m2 wB`, the later geometry `laterV2` and the expansion
  `RDRc.expS`, given the value equation `Ab = AfS … k` (at S: `SBLs.b4SSw_hbiA`, `rfl` at `decOut := decOutS`);
* **`hcFirst_SX`**: `BatHcS.hcFirst_SGL` at `P` with `hP : P = PS`, `domain := cfg.domain`, `tags := (cfg.pubAt sJ).tags`,
  `X0 := xFS … k`, its per-oracle premise `hBatData` replaced by `hBatX`, which receives the run's freshness and
  no-collision facts and the side conjunct `¬ EvFirstAHS …` (from `¬ XwF … X0` by `nEvF_S`) as hypotheses.

So the side conjunct of `FstBatS` is no longer data to discharge: what remains of `hBatX` is `FstBatS`'s run
conjuncts. No premise carries a conclusion (`hBatX` is weaker than `hBatData`). No probability bound; the constant
does not move (the side event's term is `SWSdS.xFS_units`).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `BatHcS`'s.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatHcS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatPin
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWSdS
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option quotPrecheck false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.BatXF

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.Circuit (GF gP)
open ZK60.B6b.TowerExec (Role FirstBlock FirstRungP BlockSrc)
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
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Run (jcAtH)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinJ4 (jb4At)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBind (JWin5)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SharpFS (NoCollL)
open ZK60.Lib.SegmentRun.JTowerSound.LaterKWin (toTFK)
open ZK60.Lib.SegmentRun.JTowerSound.LaterKWin2 (IsLWinK2)
open ZK60.Lib.SegmentRun.JTowerSound.FirstJ (layX)
open ZK60.Lib.SegmentRun.JTowerSound.HrecvJ (xW2D)
open ZK60.Lib.SegmentRun.JTowerSound.BatAliveJ (jfBatLab)
open ZK60.Lib.SegmentRun.JTowerSound.FirstCtSub (csT skT)
open ZK60.Lib.SegmentRun.JTowerSound.FirstCtOrd (guessTgtJ)
open ZK60.Lib.SegmentRun.JTowerSound.FirstCtAsm (XwF)
open ZK60.Lib.SegmentRun.JTowerSound.BindWin (bindCs)
open ZK60.Lib.SegmentRun.JTowerSound.BindEvJ (evWin bndOf HdShape)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBVer (JAccWG evFirstG)
open ZK60.ProtocolClassify (RtPart ClsStmt)
open ZK60.Exec.StageV (IncV)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2 laterChainR jPkR)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.InstalledReceiptLaw (JFrames)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RtIncLJ (RtIncL)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SigAd (gIn)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AdaptDeployedJ (aProj)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinASJ (sES sRS sBS sIS sBTS sJTS aF aSg)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinalSJ (AdvS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatZB (BindHdZ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CenSrcSJ (Vw2AS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatRX (cxSR VxAJG VxHJG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatRJ (jfJLG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatSF (FstBatS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatHcS (hcFirst_SGL)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatRE (EvFirstAHS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatSV (firstVJS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatSI (jSegS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RDRc (expS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatPin (GfS hLaS hLhS absOfS AfS rAS rHS VfS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWSdS (xFS)
open scoped ENNReal

/-! ## 1. The alignment of the side conjunct -/

section Align

variable {Hdr PB Θ : Type} (Lq : ℕ) {Rr : ClassifyRunPublicP shieldS0} (cfg : JDeployedConfigS Hdr PB Θ Rr)
  (sJ : ClsStmt Hdr) (cnt m2 wB : ℕ) (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut) (h64L : 64 ≤ Lq)
  (hL20 : 2 ^ 20 ≤ Lq) (hs : decodeLink (startMsg cfg.domain) = none) (hL : (startMsg cfg.domain).length ≤ Lq)

/-- S's first-rung segment parameters. -/
local notation "PS" => jSegS cfg.key (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog cnt m2 wB

/-- **M4: `¬ xFS … k` IS `FstBatS`'s side conjunct at block `k`'s prover** (module header). -/
theorem nEvF_S (P0 : OC (QB Lq) Dig (ClsStmt Hdr × JFrames)) (k : Fin blocks) (Ab : OC (QB Lq) Dig JOut)
    (hA : Ab = AfS Lq cfg sJ d0 o0 P0 k) (hLa : 32 + 8 * (PS).G.a.lanes ≤ Lq) (hLh : 32 + 8 * (PS).G.h.lanes ≤ Lq)
    (G : QB Lq → Dig)
    (h : ¬ xFS (cfg.pubAt sJ).tags Lq h64L (absOfS Lq cfg hs hL)
      (fun _ => (GfS (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog).a.lanes)
      (fun _ => (GfS (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog).h.lanes)
      (fun _ => hLaS Lq hL20 _ _) (fun _ => hLhS Lq hL20 _ _) (AfS Lq cfg sJ d0 o0 P0) rAS rHS
      (VfS Lq cfg sJ h64L hL20) k G) :
    ¬ EvFirstAHS (cfg.pubAt sJ).tags Lq h64L (absDigC (chainEncB (PS).key cfg.domain hs Lq hL)) (PS).G.a.lanes
      (PS).G.h.lanes hLa hLh Ab (fun o' => o'.2.aRoot) (fun o' => o'.2.hRoot)
      (firstVJS (cfg.pubAt sJ).tags Lq h64L laterV2 (expS (L := Lq) (cfg.pubAt sJ).tags (PS).G) (PS).G.a.checks
        (PS).G.a.lanes (PS).G.h.lanes hLa hLh (PS).G.a.codeLog (PS).G.h.codeLog) G := by
  subst hA
  exact h

end Align

/-! ## 2. `hcFirst` at S at the final side family -/

section Fld

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K)
  (hU : U ^ 2 = algebraMap GF K 7) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
variable (Ks : Option Dig → Prop) [DecidablePred Ks] {Lq : ℕ} (off : Option Dig → UInt64)
  {ι : Type} (st : ι → QB Lq) (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none)
  (Wf : UInt64 → ℕ) (hW : ∀ k, 0 < Wf k) (hW64 : ∀ k, Wf k ≤ 2 ^ 64)
variable {Hdr PB Θ : Type} {Rr : ClassifyRunPublicP shieldS0} (cfg : JDeployedConfigS Hdr PB Θ Rr)
  (sJ : ClsStmt Hdr) (cnt m2 wB : ℕ) (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut) (h64L : 64 ≤ Lq)
  (hL20 : 2 ^ 20 ≤ Lq) (hs : decodeLink (startMsg cfg.domain) = none) (hL : (startMsg cfg.domain).length ≤ Lq)
variable {S : ℕ → ZK60.Block.BlockShape} {Ct Cw Cg Cj Cd Cf : Type}
  {Lay : (k : ℕ) → ZK60.Layout.W16Layout (S k) Ct Cw Cg Cj Cd Cf}
  (b4 : (k : ℕ) → BlkInst4 K Lq BlockSrc FirstRungP (S k) (Lay k)) (k : Fin blocks) (pr : JMProf (b4 k.1).jp)
  (P : JSegP)

/-- S's first-rung segment parameters. -/
local notation "PS" => jSegS cfg.key (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog cnt m2 wB

variable (hn : 0 < P.G.a.width) (hnQ : P.G.a.checks ≤ idxCnt P.G.a.checks P.G.a.checks * 4) (e B : ℕ)
variable (tag : MTag) (ioIn ioOut : ℕ) (checkOpening : (HIn → Dig) → Cm → List Block.ZClaim → Tr → Except String Unit)
  (Rp : ZK60.RunShape.ClassifyRunPublicP ZK60.RunShape.Shield.shieldS0)
variable {μ : Type} (ro : Role) (dep kv rw2 nw : ℕ) (hrw : 32 + 8 * nw ≤ Lq)
  (enc : (μ → K) →ₗ[K] (Fin (2 ^ dep) → K)) (eW : ℕ) (rowOf : ℕ → (Fin kv → Bool)) (colOf : ℕ → μ)
  (rA rH Q : ℕ) (hle : 2 ^ 20 ≤ P.G.a.width + P.G.a.pads) (a₁ a₂ : ℕ)
variable {Vi : IncV} {prt : RtPart}
  (Ics : ∀ s : ClsStmt Hdr, RtIncL lrV2 Lq (fun _ : Unit => Vi) (fun _ => gIn (cfg.pubAt s)) prt)
  (s0 : ClsStmt Hdr) (A : AdvS Hdr Lq)

/-- The forest under `Rm := fun _ => false`. -/
local notation "Fo" => forestJ (fun _ => false) Ks Lq st hinj hst
local notation "Sj" => stepsF (fun _ => false) Ks Lq off Wf hW hW64

/-- S's first rung (`BatHcS`'s `jI` at `P := PS`, `domain := cfg.domain`, `tags := (cfg.pubAt sJ).tags`). -/
local notation "jI" => jfJLG U hbij (cxSR (cfg.pubAt sJ).tags Lq h64L) P.G.a hn hnQ P.G.uWords e P.G.k B
  P.wT Wf a₁ a₂ (some P.kOpen) (xOfJP P.key labA labH (b4 k.1).hdrLen ((b4 k.1).hdrLen + 10)
    (clJC (L := Lq) pr P.key cfg.domain off (b4 k.1).hdrLen)) (b4 k.1).A
  (absDigC (chainEncB P.key cfg.domain hs Lq hL)) P.G.a.lanes P.G.h.lanes P.G.a.codeLog
  P.G.h.codeLog (fun j => (j : ℕ)) (P.G.a.rows + P.G.h.rows)
  (jcCoefJ U rA rH 14 Q (layX hle (jcLayA P.G.k Q)) (layX hle (jcLayH P.G.k Q))) (b4 k.1).jp.P
  (xW2D enc eW rowOf colOf P.G.w2.width (Vw2AS (cfg.pubAt sJ).tags Lq h64L U ro dep kv rw2 nw hrw))

/-- S's run acceptance at the prover's statement. -/
local notation "RA" => RunAcc (aF (sES (Vi := Vi) (prt := prt) cfg) (aProj s0 A)) (aF (sRS cfg Ics) (aProj s0 A))
  (aF (sBS (Vi := Vi) (prt := prt) cfg) (aProj s0 A)) (aF (sIS (Vi := Vi) (prt := prt) cfg) (aProj s0 A))
  (aF (sBTS (Vi := Vi) (prt := prt) cfg) (aProj s0 A)) (aF (sJTS (Vi := Vi) (prt := prt) cfg) (aProj s0 A)) blocks
  (aSg (aProj s0 A))

/-- **The final side family's `.first` event at block `k`**, at the run prover `aProj s0 A`. -/
local notation "xFk" => xFS (cfg.pubAt sJ).tags Lq h64L (absOfS Lq cfg hs hL)
  (fun _ => (GfS (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog).a.lanes)
  (fun _ => (GfS (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog).h.lanes)
  (fun _ => hLaS Lq hL20 _ _) (fun _ => hLhS Lq hL20 _ _) (AfS Lq cfg sJ d0 o0 (aProj s0 A)) rAS rHS
  (VfS Lq cfg sJ h64L hL20)

include hU in
/-- **`hcFirst` AT S CONCLUDING AT THE FINAL SIDE FAMILY'S `.first` EVENT** (module header, M4). -/
theorem hcFirst_SX {α : Type} (vOC : ClsStmt Hdr × JFrames → OC (QB Lq) Dig α)
    (hPeq : (b4 k.1).jp.P = jPkR lrV2 tag ioIn ioOut checkOpening Rp k.1)
    (hbA : (b4 k.1).A = AfS Lq cfg sJ d0 o0 (aProj s0 A) k) (hP : P = PS)
    (hLa : 32 + 8 * P.G.a.lanes ≤ Lq) (hLh : 32 + 8 * P.G.h.lanes ≤ Lq)
    {Wd : Wins JWin5 ι (ItF (fun _ => false) Ks Lq) (QB Lq) Dig α} {hdw hdB : α → List (ItF (fun _ => false) Ks Lq)}
    {εmax εB : ℝ≥0∞} {sHd sEnt sHdB : ℕ} {kT : Option Dig} {domT : List UInt8} {hLT : (startMsg domT).length ≤ Lq}
    (iP iA f aT a₃ : ℕ) (lbl : List UInt8) (chs : α → List (ι × List (ItF (fun _ => false) Ks Lq)))
    (hsT : sEnt < aT) (haT : aT ≤ a₃) (ha : 0 < a₁)
    (hwT : IsLWinK2 (fun _ => false) Ks st kT domT hLT off Wf
      (csT (jI) (fun _ => false) Ks off st hinj hst (runF (Fo) (Sj) (runP (aProj s0 A) vOC) chs) iP iA f lbl aT a₃
        (jfBatLab (some P.kOpen)))
      (skT (jI) aT a₃ (jfBatLab (some P.kOpen))) εmax sHd sEnt Wd hdw (.inr (k, .first)))
    (hwB : IsLWinK2 (fun _ => false) Ks st P.key cfg.domain hL off Wf (bindCs (jI)) [⟨a₁, (jI).R₁, (jI).errB⟩] εB
      sHdB (a₁ - 1) Wd hdB (.inr (k, .bind)))
    (hshT : HdShape hdw (Sj) sHd sEnt) (hshB : HdShape hdB (Sj) sHdB (a₁ - 1))
    (hwin : ∀ w o', ∃ hd, (Wd.root w, hd) ∈ chs o' ∧ Wd.heads w o' <+: hd)
    (fH : (HIn → Dig) → BlockSrc → FirstBlock FirstRungP)
    (encG : (Fin (P.G.a.width + P.G.a.pads) → GF) →ₗ[GF] (Fin (2 ^ P.G.a.codeLog) → GF))
    (hcode : ExtCode (jI).enc encG e)
    (htie : ∀ c4 jr, CsTieR (jcCoefJ U rA rH 14 Q (layX hle (jcLayA P.G.k Q)) (layX hle (jcLayH P.G.k Q)))
      (isAJ P.G.k P.G.a.lanes) encG e (VxAJG (cxSR (cfg.pubAt sJ).tags Lq h64L) P.G.a.lanes
        P.G.a.codeLog (fun j : Fin (2 ^ P.G.a.codeLog) => (j : ℕ)) P.G.k (P.G.a.rows + P.G.h.rows))
      (VxHJG (cxSR (cfg.pubAt sJ).tags Lq h64L) P.G.a.lanes P.G.h.lanes P.G.a.codeLog P.G.h.codeLog
        (fun j : Fin (2 ^ P.G.a.codeLog) => (j : ℕ)) P.G.k (P.G.a.rows + P.G.h.rows))
      (fun cu rt => (b4 k.1).csX4 cu c4 jr rt))
    (fk : α → JOut) (hbiA : (b4 k.1).A = (runP (aProj s0 A) vOC).bind (fun a => OC.ret (fk a)))
    (hn' : ∀ G, ∀ bga rs acc, JAccWG (laterChainR lrV2) P.key cfg.domain
      { (b4 k.1).jp with first := fH (liftH G) } k.1 (b4 k.1).hdrLen G
      ((b4 k.1).A.run G) bga rs acc → (towerClaims (b4 k.1).jp.P acc).length ≤ P.wT)
    (hsE : sEnt ≤ 10) (hkT : kT = some P.kOpen)
    (hbh : ∀ G, (RA) G →
      evFirstG (laterChainR lrV2) U cfg.key cfg.domain hs hL k.1 (jcAtH (jb4At cfg.key cfg.domain hs hL b4 G k.1) fH G)
        G →
      ¬ bndOf (evWin (Fo) (Sj) Wd (runP (aProj s0 A) vOC) chs) k.1 G →
      ¬ XwF (fun _ => false) Ks st hinj hst Wf hW hW64 off (runP (aProj s0 A) vOC) chs ((xFk) k) G →
      BindHdZ (fun _ => false) Ks Wf a₁ P.key off (b4 k.1) pr Wd (.inr (k, .bind)) (runP (aProj s0 A) vOC) G)
    (hBatX : ∀ G, (RA) G →
      evFirstG (laterChainR lrV2) U cfg.key cfg.domain hs hL k.1 (jcAtH (jb4At cfg.key cfg.domain hs hL b4 G k.1) fH G)
        G →
      ¬ bndOf (evWin (Fo) (Sj) Wd (runP (aProj s0 A) vOC) chs) k.1 G →
      ¬ XwF (fun _ => false) Ks st hinj hst Wf hW hW64 off (runP (aProj s0 A) vOC) chs (fun _ => False) G →
      ¬ EvFirstAHS (cfg.pubAt sJ).tags Lq h64L (absDigC (chainEncB P.key cfg.domain hs Lq hL)) P.G.a.lanes
        P.G.h.lanes hLa hLh (b4 k.1).A (fun o' => o'.2.aRoot)
        (fun o' => o'.2.hRoot)
        (firstVJS (cfg.pubAt sJ).tags Lq h64L laterV2 (expS (L := Lq) (cfg.pubAt sJ).tags P.G) P.G.a.checks
          P.G.a.lanes P.G.h.lanes hLa hLh P.G.a.codeLog P.G.h.codeLog) G →
      FstBatS U Ks off st hinj hst Wf hW hW64 cfg.domain hs hL b4 k pr P (cfg.pubAt sJ).tags h64L ro dep kv rw2 nw
        hrw enc eW rowOf colOf rA rH a₁ (laterChainR lrV2) hLa hLh Wd (.inr (k, .bind))
        (runP (aProj s0 A) vOC) chs iP iA f aT a₃ lbl G) :
    ∀ G, (RA) G →
      ¬ FreshHitQ (guessTgtJ (fun _ => false) Ks st hinj hst) (OC.runLog G (runF (Fo) (Sj) ((aProj s0 A).bind vOC)
        chs)).2 →
      NoCollL (OC.runLog G (runF (Fo) (Sj) ((aProj s0 A).bind vOC) chs)).2 →
      evFirstG (laterChainR lrV2) U cfg.key cfg.domain hs hL k.1 (jcAtH (jb4At cfg.key cfg.domain hs hL b4 G k.1) fH G)
        G →
      ¬ bndOf (evWin (Fo) (Sj) Wd (runP (aProj s0 A) vOC) chs) k.1 G →
      evWin (Fo) (Sj) Wd (runP (aProj s0 A) vOC) chs (.inr (k, .first)) G ∨ (xFk) k G :=
  hcFirst_SGL U hU hbij Ks off st hinj hst Wf hW hW64 cfg.domain hs hL b4 k pr P hn hnQ e B tag ioIn ioOut
    checkOpening Rp (cfg.pubAt sJ).tags h64L ro dep kv rw2 nw hrw enc eW rowOf colOf rA rH Q hle a₁ a₂ cfg Ics s0 A
    vOC (by rw [hP]; rfl) hPeq hLa hLh iP iA f aT a₃ lbl chs hsT haT ha hwT hwB hshT hshB hwin fH
    encG hcode htie fk hbiA hn' ((xFk) k) hsE hkT hbh
    (fun G hRA hev hbnd hX => hBatX G hRA hev hbnd
      (fun h => hX (by
        rcases h with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact h.elim))
      (by
        subst hP
        exact nEvF_S Lq cfg sJ cnt m2 wB d0 o0 h64L hL20 hs hL (aProj s0 A) k (b4 k.1).A hbA hLa hLh G
          (fun h => hX (Or.inr (Or.inr h)))))

end Fld

/-! ## Non-vacuity -/

/-- `BatHcS`'s (module header). -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := BatHcS.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := BatHcS.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.BatXF
