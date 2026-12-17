/-
D108, the S bundle's window system (the J7 instance lane), ruling on FINDING J7-s56, option (a), part 8: **`hcFirst`
AT S AT THE FINAL PASS** (`O.hcFirst`'s form, block `k`), for every adversary `A` (prover `aProj s0 A`), at the
reduction lane's role data `RD := RedPn.rdS`, the final pass `vOC := vOCSE2 ..` and the bounded window family
`bndW Wd ub` (the reduction lane's `HdisJ.wdB gS g hi` is `bndW (wdJT gS g) (ubJ hi)`), the listing
`chs := CBFor2.chsW (bndW Wd ub)`.

* **`hcFirst_St`**: `BatPfT.hcFirst_SXP` (the prefix twin of `BatXF.hcFirst_SX`) at S's actual objects (block
  instances `b4SSw ..` at `decOutS`, first rung `fHS`, first parameters `jSegS .. (cntBS cfg k) 69 551`, extractor
  `cxSR`, code `jcEncGJ` at the installed radius `524150`, coefficient tables at `rA = 2502`, `rH = 2604`, `Q = 256`,
  W2 at `laterV2.w2`), with every run premise discharged:
  `hpfx` by `BatPfx.b4SSw_pfx`, `hbh` by `BatBhT.bindHdZ_St`, `hBatX` by `BatHbX.hBatX_S`, `hn'` by `BatSI.hn'_S`,
  `hcode` by `BatSI.hcodeS_radius`, `htie` by `BatSI.htieS`, the head shapes by `BatHdS.hshT_F` / `BatTk.hshB_Ft`,
  `hwin` by `CBFor2.chsW_hwin`, the head and root pins of `hBatX_S` / `bindHdZ_St` read off `hwT` / `hwB`
  (`IsLWinK2.heads_eq`, `root_eq`); the conclusion moves from `Wd` to `bndW Wd ub` definitionally
  (`CBSeg.evWin_bndW`).

Remaining premises (classified): the two WINDOW PINS `hwT`, `hwB` (`IsLWinK2` of block `k`'s `.first` / `.bind`
windows of `Wd`, given at the reduction lane's family by `BatHdS.hwT_F` / `hwB_F` at the tower family `gT`); the
ROOTS `hcA`, `hcP` of the anchor and plan chains (facts of the pinned forest, `ForestJT.stT_anchor` / `stT_plan`);
PUBLIC CONSTANTS `hL20`, `hL64`, `hhf`, `hs`, `hL`, `h0`, `hU`, `hfB` (`f ≥ nBtS k + 1`). None carries a conclusion.
No probability bound; the constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `BatPfx`'s (the prefix fact holds where the equality fails).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatPfT
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatHbX
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatBhT
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatSI
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RedPn
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatHdS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatTk
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatPfx
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option quotPrecheck false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.BatHcF

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.ProtocolClassify
open ZK60.J ZK60.J.Blk ZK60.J.Run
open ZK60.Lib ZK60.Lib.SegmentRun ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Circuit (GF gP)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2 laterChainR firstBlockR maskFieldR jPkR)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.InstalledReceiptLaw (JFrames)
open ZK60.B6b.TowerExec (BlockCfg FirstBlock Role BlockSrc FirstRungP decodeTower ptsK firstOpeningProfile keyBytes)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.RunShape.ShieldU1 (ShieldU1Run)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBVer (LaterCh JAccWG evFirstG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBInst (jpS fOutT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinASJ (sES sRS sBS sIS sBTS sJTS aF aSg)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (viDS pDS icsDS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHBr (vOCS hdrLenS nBS fHS OutS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.D4R (JcRD)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBLs (b4SSw)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RDRn (cntBS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatSI (jSegS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RDSe2 (vOCSE2)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AsmInst (runP)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Run (jcAtH)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinJ4 (jb4At)
open ZK60.Lib.SegmentRun.JHonest.TowerBackend (blockFirstGeometry)
open ZK60.Lib.SegmentRun.JTower
open ZK60.Lib.SegmentRun.JTowerSound.LaterWeights (rowBits)
open ZK60.Lib.SegmentRun.JTowerSound.LaterJ (ljCol)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (ChainEncF Wins runF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF forestJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBind (JWin5)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJT (KsT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWTwB (rsLat)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWSdP (cInS gOS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt (stepsF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatHgG (nHS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatHdS (mHS loGS hiGS hdwF a₁S a₂S a₃S eBS sHdBS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSWf (WfS offS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.LayJ4 (jcLayA jcLayH)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.AHJ4 (jcCoefJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SharpFS (NoCollL)
open ZK60.Lib.SegmentRun.JTowerSound.LaterKWin2 (IsLWinK2)
open ZK60.Lib.SegmentRun.JTowerSound.FirstJ (layX)
open ZK60.Lib.SegmentRun.JTowerSound.HrecvJ (xW2D)
open ZK60.Lib.SegmentRun.JTowerSound.BatAliveJ (jfBatLab)
open ZK60.Lib.SegmentRun.JTowerSound.FirstCtSub (csT skT)
open ZK60.Lib.SegmentRun.JTowerSound.FirstCtOrd (guessTgtJ)
open ZK60.Lib.SegmentRun.JTowerSound.BindWin (bindCs)
open ZK60.Lib.SegmentRun.JTowerSound.BindEvJ (evWin bndOf)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AdaptDeployedJ (aProj)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinalSJ (AdvS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CenSrcSJ (Vw2AS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatRX (cxSR VxAJG VxHJG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Pfx (xc4J)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatRJ (jfJLG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatPin (absOfS GfS hLaS hLhS AfS rAS rHS VfS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.D4RX (jcEncGJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatZB (BindHdZ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatRE (EvFirstAHS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWSdS (xFS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.DecOutS (decOutS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBSeg (bndW)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBFor2 (chsW)
open ZK60.Lib.SegmentRun.JTowerSound.FirstCtAsm (XwF)
open scoped ENNReal

section AtS

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) {R : ClassifyRunPublicP shieldS0}
  (cfg : JDeployedConfigS Hdr PB Θ R)
  (hhf : ∀ s : ClsStmt Hdr, 64 + ((cfg.hw s.hdr).shape.length + (cfg.hw s.hdr).params.length
    + (cfg.hw s.hdr).chunk.length + 84) ≤ Lq)
  (sJ : ClsStmt Hdr) (b0 : BlockSrc) (o0 : JOut) (s0 : ClsStmt Hdr) (A : AdvS Hdr Lq)
  {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K)
  (hU : U ^ 2 = algebraMap GF K 7) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
  (ev : (ℕ → K) → ℕ → ℕ → List K → K) (xJ : List (QB Lq × Dig) → Option (List UInt8) → ℕ → K)
  (hR : ShieldU1Run R) (rE QE : ℕ → Cm → ℕ)
  (XE4 : (k : ℕ) → List (QB Lq × Dig) → Option (List UInt8) → Cuts3 Lq → RootsO → (cm : Cm) → Fin (rE k cm)
    → Fin (2 ^ rowLog (jpS cfg sJ k).P cm + QE k cm) → K)
  (Rm : ℕ → Cuts3 Lq → RootsO → ℕ → ℕ → K) (ioIn ioOut : ℕ)
  (msX : ℕ → Cuts3 Lq → RootsO → List (ℕ × List Fp2) → K)
  (h64 : 64 ≤ Lq) (hL2 : 32 + 8 * laterV2.w2.lanes ≤ Lq) (e2 : ℕ)

/-- S's block instances at the final pass's decoder, the adversary's prover and the reduction lane's role data. -/
local notation "BW" => b4SSw Lq cfg sJ (decOutS Lq cfg) (SBHs2.d0F b0) o0 (aProj s0 A) U ev xJ hR
  (RedPn.rdS (cfg.pubAt sJ).tags Lq h64) rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2

/-- S's first-rung segment parameters at block `k` at the PIN (`m2 = 69`, `wB = 551`). -/
local notation "PSk" k:max => jSegS cfg.key (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog (cntBS cfg k) 69 551

/-- S's step rule at the PIN. -/
local notation "WS" => WfS (cInS cfg) (gOS cfg) 7 69 551 (rsLat laterV2)

/-- S's forest key set. -/
local notation "KS" => KsT cfg.key (cfg.pubAt sJ).blockKey

/-- **`hn` at S**: the first rung's A width is `2^20`. -/
theorem hnS (k : ℕ) : 0 < (PSk k).G.a.width := by
  rw [(BatSI.jSegS_shape cfg.key (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog (cntBS cfg k) 69 551).2.2.2.2.1]
  norm_num

/-- **`hnQ` at S**: `275 ≤ 4 · idxCnt 275 275 = 276`. -/
theorem hnQS (k : ℕ) : (PSk k).G.a.checks ≤ idxCnt (PSk k).G.a.checks (PSk k).G.a.checks * 4 := by
  have hchk : (PSk k).G.a.checks = 275 :=
    (BatPin.gfS_nums (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog).2.2.1
  rw [hchk, BatTwH.idx69]
  norm_num

/-- **`hle` at S**: `2^20 ≤ 2^20 + 275`. -/
theorem hleS (k : ℕ) : 2 ^ 20 ≤ (PSk k).G.a.width + (PSk k).G.a.pads := by
  obtain ⟨-, -, -, -, hw, hp⟩ :=
    BatSI.jSegS_shape cfg.key (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog (cntBS cfg k) 69 551
  rw [hw, hp]
  norm_num

include hL20 in
/-- **`hLa` at S** (`36` lanes). -/
theorem hLaSk (k : ℕ) : 32 + 8 * (PSk k).G.a.lanes ≤ Lq := by
  rw [(BatSI.jSegS_shape cfg.key (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog (cntBS cfg k) 69 551).1]
  omega

include hL20 in
/-- **`hLh` at S** (`42` lanes). -/
theorem hLhSk (k : ℕ) : 32 + 8 * (PSk k).G.h.lanes ≤ Lq := by
  rw [(BatSI.jSegS_shape cfg.key (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog (cntBS cfg k) 69 551).2.1]
  omega

/-- **`haT` at S**: `10 ≤ a₃`. -/
theorem haTS (k : ℕ) : 10 ≤ a₃S (PSk k) := by
  unfold a₃S
  omega

/-- **`htie` at S at the reduction lane's role data `rdS`** (`kr = 7`, `rows = 76`, radius `524150`, `Q = 256`): the
twin of `BatSI.htieS` with S's `G.k` and row count rewritten to `rdS`'s (`RedPn.jSegS_k`, `RedPn.jSegS_rows`) before
`BatRS.jcRJS_tie`, so that no definitional unfolding of the geometry is asked. -/
theorem htieSR (k : ℕ) :
    ∀ c4 jr, CsTieR (jcCoefJ U 2502 2604 14 256 (layX (hleS cfg sJ k) (jcLayA (PSk k).G.k 256))
        (layX (hleS cfg sJ k) (jcLayH (PSk k).G.k 256)))
      (isAJ (PSk k).G.k (PSk k).G.a.lanes) jcEncGJ 524150
      (VxAJG (cxSR (cfg.pubAt sJ).tags Lq h64) (PSk k).G.a.lanes (PSk k).G.a.codeLog
        (fun j : Fin (2 ^ (PSk k).G.a.codeLog) => (j : ℕ)) (PSk k).G.k ((PSk k).G.a.rows + (PSk k).G.h.rows))
      (VxHJG (cxSR (cfg.pubAt sJ).tags Lq h64) (PSk k).G.a.lanes (PSk k).G.h.lanes (PSk k).G.a.codeLog
        (PSk k).G.h.codeLog (fun j : Fin (2 ^ (PSk k).G.a.codeLog) => (j : ℕ)) (PSk k).G.k
        ((PSk k).G.a.rows + (PSk k).G.h.rows))
      (fun cu rt => (BW k).csX4 cu c4 jr rt) := by
  intro c4 jr
  obtain ⟨hla, hhl, -⟩ :=
    BatSI.jSegS_shape cfg.key (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog (cntBS cfg k) 69 551
  rw [hla, hhl, RedPn.jSegS_k, RedPn.jSegS_rows]
  exact BatRS.jcRJS_tie (cfg.pubAt sJ).tags h64 21 21 42 (fun j => (j : ℕ)) 7 76 524150 256 U ev k (xc4J xJ) _ rfl
    c4 jr

include hL20 hhf hU in
/-- **`hcFirst` AT S AT THE FINAL PASS** (module header): block `k`'s first-rung window event or the final side
family's `.first` event, at S's actual objects, for every adversary `A`, at the bounded family `bndW Wd ub` and its
per-window listing. -/
theorem hcFirst_St (hL64 : Lq < 2 ^ 64) (h0 : o0.1.1 = [])
    (hs : decodeLink (startMsg cfg.domain) = none) (hL : (startMsg cfg.domain).length ≤ Lq)
    (k : Fin blocks) (nE : ℕ) (kO : Dig) (nT : ℕ) (dT dA dP : List UInt8)
    {ι : Type} (st : ι → QB Lq) (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none)
    (Wd : Wins JWin5 ι (ItF (fun _ => false) (KS) Lq) (QB Lq) Dig OutS) (ub : JWin5 → Option ℕ)
    {εmax εB : ℝ≥0∞} (B f : ℕ) (hfB : BatTk.nBtS cfg sJ k.1 + 1 ≤ f)
    (hLT : (startMsg (ascii firstOpeningProfile)).length ≤ Lq)
    (hwT : IsLWinK2 (fun _ => false) (KS) st (some (PSk k.1).kOpen) (ascii firstOpeningProfile) hLT
      (offS (PSk k.1).kOpen (cInS cfg) (gOS cfg)) WS
      (csT (jfJLG U hbij (cxSR (cfg.pubAt sJ).tags Lq h64) (PSk k.1).G.a (hnS cfg sJ k.1) (hnQS cfg sJ k.1)
        (PSk k.1).G.uWords 524150 (PSk k.1).G.k B (PSk k.1).wT WS (a₁S cfg sJ k.1) (a₂S cfg sJ k.1)
        (some (PSk k.1).kOpen) (xOfJP (PSk k.1).key labA labH (BW k.1).hdrLen ((BW k.1).hdrLen + 10)
          (clJC (L := Lq) (SBHs2.prMS cfg sJ k.1 k.2 (BW k.1).jp rfl) (PSk k.1).key cfg.domain
            (offS (PSk k.1).kOpen (cInS cfg) (gOS cfg)) (BW k.1).hdrLen)) (BW k.1).A
        (absDigC (chainEncB (PSk k.1).key cfg.domain hs Lq hL)) (PSk k.1).G.a.lanes (PSk k.1).G.h.lanes
        (PSk k.1).G.a.codeLog (PSk k.1).G.h.codeLog (fun j => (j : ℕ)) ((PSk k.1).G.a.rows + (PSk k.1).G.h.rows)
        (jcCoefJ U 2502 2604 14 256 (layX (hleS cfg sJ k.1) (jcLayA (PSk k.1).G.k 256))
          (layX (hleS cfg sJ k.1) (jcLayH (PSk k.1).G.k 256))) (BW k.1).jp.P
        (xW2D (encLin (ptsK laterV2.w2.codeLog) (coefForm SBLs.hn2V)) e2 (rowBits laterV2.w2.rowVars)
          (ljCol laterV2.w2.width laterV2.w2.pads SBLs.hn2V) (PSk k.1).G.w2.width
          (Vw2AS (cfg.pubAt sJ).tags Lq h64 U laterV2.w2.role laterV2.w2.codeLog laterV2.w2.rowVars laterV2.w2.rows
            laterV2.w2.lanes hL2))) (fun _ => false) (KS) (offS (PSk k.1).kOpen (cInS cfg) (gOS cfg)) st hinj hst
        (runF (forestJ (fun _ => false) (KS) Lq st hinj hst) (stepsF (fun _ => false) (KS) Lq (offS (PSk k.1).kOpen (cInS cfg) (gOS cfg)) WS (SWDry3.hW_S (cInS cfg) (gOS cfg))
        (SWDry3.hW64_S (cInS cfg) (gOS cfg))) (runP (aProj s0 A) (vOCSE2 cfg Lq sJ (decOutS Lq cfg) (SBHs2.d0F b0) o0 nE kO nT dT dA dP)) (chsW (bndW Wd ub))) 0 1 f (keyBytes (some (PSk k.1).kOpen) ++ ascii "b6b-native-rung-parent") 10 (a₃S (PSk k.1))
        (jfBatLab (some (PSk k.1).kOpen)))
      (skT (jfJLG U hbij (cxSR (cfg.pubAt sJ).tags Lq h64) (PSk k.1).G.a (hnS cfg sJ k.1) (hnQS cfg sJ k.1)
        (PSk k.1).G.uWords 524150 (PSk k.1).G.k B (PSk k.1).wT WS (a₁S cfg sJ k.1) (a₂S cfg sJ k.1)
        (some (PSk k.1).kOpen) (xOfJP (PSk k.1).key labA labH (BW k.1).hdrLen ((BW k.1).hdrLen + 10)
          (clJC (L := Lq) (SBHs2.prMS cfg sJ k.1 k.2 (BW k.1).jp rfl) (PSk k.1).key cfg.domain
            (offS (PSk k.1).kOpen (cInS cfg) (gOS cfg)) (BW k.1).hdrLen)) (BW k.1).A
        (absDigC (chainEncB (PSk k.1).key cfg.domain hs Lq hL)) (PSk k.1).G.a.lanes (PSk k.1).G.h.lanes
        (PSk k.1).G.a.codeLog (PSk k.1).G.h.codeLog (fun j => (j : ℕ)) ((PSk k.1).G.a.rows + (PSk k.1).G.h.rows)
        (jcCoefJ U 2502 2604 14 256 (layX (hleS cfg sJ k.1) (jcLayA (PSk k.1).G.k 256))
          (layX (hleS cfg sJ k.1) (jcLayH (PSk k.1).G.k 256))) (BW k.1).jp.P
        (xW2D (encLin (ptsK laterV2.w2.codeLog) (coefForm SBLs.hn2V)) e2 (rowBits laterV2.w2.rowVars)
          (ljCol laterV2.w2.width laterV2.w2.pads SBLs.hn2V) (PSk k.1).G.w2.width
          (Vw2AS (cfg.pubAt sJ).tags Lq h64 U laterV2.w2.role laterV2.w2.codeLog laterV2.w2.rowVars laterV2.w2.rows
            laterV2.w2.lanes hL2))) 10 (a₃S (PSk k.1)) (jfBatLab (some (PSk k.1).kOpen))) εmax 1 1 Wd
      (hdwF (fun _ => false) (KS) (offS (PSk k.1).kOpen (cInS cfg) (gOS cfg)) WS
        (SWDry3.hW_S (cInS cfg) (gOS cfg)) (SWDry3.hW64_S (cInS cfg) (gOS cfg)) (PSk k.1).kOpen (Or.inr rfl) cfg.key
        (nHS (PSk k.1)) (mHS (PSk k.1)) (jpS cfg sJ) (nBS cfg sJ) (loGS cfg sJ) (hiGS cfg sJ) o0 k) (.inr (k, .first)))
    (hwB : IsLWinK2 (fun _ => false) (KS) st (PSk k.1).key cfg.domain hL (offS (PSk k.1).kOpen (cInS cfg) (gOS cfg)) WS
      (bindCs (jfJLG U hbij (cxSR (cfg.pubAt sJ).tags Lq h64) (PSk k.1).G.a (hnS cfg sJ k.1) (hnQS cfg sJ k.1)
        (PSk k.1).G.uWords 524150 (PSk k.1).G.k B (PSk k.1).wT WS (a₁S cfg sJ k.1) (a₂S cfg sJ k.1)
        (some (PSk k.1).kOpen) (xOfJP (PSk k.1).key labA labH (BW k.1).hdrLen ((BW k.1).hdrLen + 10)
          (clJC (L := Lq) (SBHs2.prMS cfg sJ k.1 k.2 (BW k.1).jp rfl) (PSk k.1).key cfg.domain
            (offS (PSk k.1).kOpen (cInS cfg) (gOS cfg)) (BW k.1).hdrLen)) (BW k.1).A
        (absDigC (chainEncB (PSk k.1).key cfg.domain hs Lq hL)) (PSk k.1).G.a.lanes (PSk k.1).G.h.lanes
        (PSk k.1).G.a.codeLog (PSk k.1).G.h.codeLog (fun j => (j : ℕ)) ((PSk k.1).G.a.rows + (PSk k.1).G.h.rows)
        (jcCoefJ U 2502 2604 14 256 (layX (hleS cfg sJ k.1) (jcLayA (PSk k.1).G.k 256))
          (layX (hleS cfg sJ k.1) (jcLayH (PSk k.1).G.k 256))) (BW k.1).jp.P
        (xW2D (encLin (ptsK laterV2.w2.codeLog) (coefForm SBLs.hn2V)) e2 (rowBits laterV2.w2.rowVars)
          (ljCol laterV2.w2.width laterV2.w2.pads SBLs.hn2V) (PSk k.1).G.w2.width
          (Vw2AS (cfg.pubAt sJ).tags Lq h64 U laterV2.w2.role laterV2.w2.codeLog laterV2.w2.rowVars laterV2.w2.rows
            laterV2.w2.lanes hL2)))) [⟨a₁S cfg sJ k.1, (jfJLG U hbij (cxSR (cfg.pubAt sJ).tags Lq h64) (PSk k.1).G.a (hnS cfg sJ k.1) (hnQS cfg sJ k.1)
        (PSk k.1).G.uWords 524150 (PSk k.1).G.k B (PSk k.1).wT WS (a₁S cfg sJ k.1) (a₂S cfg sJ k.1)
        (some (PSk k.1).kOpen) (xOfJP (PSk k.1).key labA labH (BW k.1).hdrLen ((BW k.1).hdrLen + 10)
          (clJC (L := Lq) (SBHs2.prMS cfg sJ k.1 k.2 (BW k.1).jp rfl) (PSk k.1).key cfg.domain
            (offS (PSk k.1).kOpen (cInS cfg) (gOS cfg)) (BW k.1).hdrLen)) (BW k.1).A
        (absDigC (chainEncB (PSk k.1).key cfg.domain hs Lq hL)) (PSk k.1).G.a.lanes (PSk k.1).G.h.lanes
        (PSk k.1).G.a.codeLog (PSk k.1).G.h.codeLog (fun j => (j : ℕ)) ((PSk k.1).G.a.rows + (PSk k.1).G.h.rows)
        (jcCoefJ U 2502 2604 14 256 (layX (hleS cfg sJ k.1) (jcLayA (PSk k.1).G.k 256))
          (layX (hleS cfg sJ k.1) (jcLayH (PSk k.1).G.k 256))) (BW k.1).jp.P
        (xW2D (encLin (ptsK laterV2.w2.codeLog) (coefForm SBLs.hn2V)) e2 (rowBits laterV2.w2.rowVars)
          (ljCol laterV2.w2.width laterV2.w2.pads SBLs.hn2V) (PSk k.1).G.w2.width
          (Vw2AS (cfg.pubAt sJ).tags Lq h64 U laterV2.w2.role laterV2.w2.codeLog laterV2.w2.rowVars laterV2.w2.rows
            laterV2.w2.lanes hL2))).R₁, (jfJLG U hbij (cxSR (cfg.pubAt sJ).tags Lq h64) (PSk k.1).G.a (hnS cfg sJ k.1) (hnQS cfg sJ k.1)
        (PSk k.1).G.uWords 524150 (PSk k.1).G.k B (PSk k.1).wT WS (a₁S cfg sJ k.1) (a₂S cfg sJ k.1)
        (some (PSk k.1).kOpen) (xOfJP (PSk k.1).key labA labH (BW k.1).hdrLen ((BW k.1).hdrLen + 10)
          (clJC (L := Lq) (SBHs2.prMS cfg sJ k.1 k.2 (BW k.1).jp rfl) (PSk k.1).key cfg.domain
            (offS (PSk k.1).kOpen (cInS cfg) (gOS cfg)) (BW k.1).hdrLen)) (BW k.1).A
        (absDigC (chainEncB (PSk k.1).key cfg.domain hs Lq hL)) (PSk k.1).G.a.lanes (PSk k.1).G.h.lanes
        (PSk k.1).G.a.codeLog (PSk k.1).G.h.codeLog (fun j => (j : ℕ)) ((PSk k.1).G.a.rows + (PSk k.1).G.h.rows)
        (jcCoefJ U 2502 2604 14 256 (layX (hleS cfg sJ k.1) (jcLayA (PSk k.1).G.k 256))
          (layX (hleS cfg sJ k.1) (jcLayH (PSk k.1).G.k 256))) (BW k.1).jp.P
        (xW2D (encLin (ptsK laterV2.w2.codeLog) (coefForm SBLs.hn2V)) e2 (rowBits laterV2.w2.rowVars)
          (ljCol laterV2.w2.width laterV2.w2.pads SBLs.hn2V) (PSk k.1).G.w2.width
          (Vw2AS (cfg.pubAt sJ).tags Lq h64 U laterV2.w2.role laterV2.w2.codeLog laterV2.w2.rowVars laterV2.w2.rows
            laterV2.w2.lanes hL2))).errB⟩] εB (sHdBS cfg sJ k.1) (a₁S cfg sJ k.1 - 1) Wd
      (BatTk.hdBFt (fun _ => false) (KS) (offS (PSk k.1).kOpen (cInS cfg) (gOS cfg))
        WS (SWDry3.hW_S (cInS cfg) (gOS cfg)) (SWDry3.hW64_S (cInS cfg) (gOS cfg)) cfg.key (Or.inl rfl)
        (fun j => sHdBS cfg sJ j.1) (fun j => eBS cfg sJ j.1) (fun j => BatTk.nBtS cfg sJ j.1) k) (.inr (k, .bind)))
    (cA cP : ι) (hLP : (startMsg (ascii "b6b-native-tower-plan")).length ≤ Lq)
    (hcP : st cP = (some (PSk k.1).kOpen, ⟨startMsg (ascii "b6b-native-tower-plan"), hLP⟩))
    (hLA : (startMsg (ascii "b6b-source-bat-outer-anchor")).length ≤ Lq)
    (hcA : st cA = (some (PSk k.1).kOpen, ⟨startMsg (ascii "b6b-source-bat-outer-anchor"), hLA⟩)) :
    ∀ G, RunAcc (aF (sES (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A)) (aF (sRS cfg (icsDS hL20 cfg)) (aProj s0 A))
        (aF (sBS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A)) (aF (sIS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A))
        (aF (sBTS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A)) (aF (sJTS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A))
        blocks (aSg (aProj s0 A)) G →
      ¬ FreshHitQ (guessTgtJ (fun _ => false) (KS) st hinj hst)
        (OC.runLog G (runF (forestJ (fun _ => false) (KS) Lq st hinj hst) (stepsF (fun _ => false) (KS) Lq (offS (PSk k.1).kOpen (cInS cfg) (gOS cfg)) WS (SWDry3.hW_S (cInS cfg) (gOS cfg))
        (SWDry3.hW64_S (cInS cfg) (gOS cfg))) ((aProj s0 A).bind (vOCSE2 cfg Lq sJ (decOutS Lq cfg) (SBHs2.d0F b0) o0 nE kO nT dT dA dP)) (chsW (bndW Wd ub)))).2 →
      NoCollL (OC.runLog G (runF (forestJ (fun _ => false) (KS) Lq st hinj hst) (stepsF (fun _ => false) (KS) Lq (offS (PSk k.1).kOpen (cInS cfg) (gOS cfg)) WS (SWDry3.hW_S (cInS cfg) (gOS cfg))
        (SWDry3.hW64_S (cInS cfg) (gOS cfg))) ((aProj s0 A).bind (vOCSE2 cfg Lq sJ (decOutS Lq cfg) (SBHs2.d0F b0) o0 nE kO nT dT dA dP)) (chsW (bndW Wd ub)))).2 →
      evFirstG (laterChainR lrV2) U cfg.key cfg.domain hs hL k.1
        (jcAtH (jb4At cfg.key cfg.domain hs hL BW G k.1) (fHS cfg sJ) G) G →
      ¬ bndOf (evWin (forestJ (fun _ => false) (KS) Lq st hinj hst) (stepsF (fun _ => false) (KS) Lq (offS (PSk k.1).kOpen (cInS cfg) (gOS cfg)) WS (SWDry3.hW_S (cInS cfg) (gOS cfg))
        (SWDry3.hW64_S (cInS cfg) (gOS cfg))) (bndW Wd ub) (runP (aProj s0 A) (vOCSE2 cfg Lq sJ (decOutS Lq cfg) (SBHs2.d0F b0) o0 nE kO nT dT dA dP)) (chsW (bndW Wd ub))) k.1 G →
      evWin (forestJ (fun _ => false) (KS) Lq st hinj hst) (stepsF (fun _ => false) (KS) Lq (offS (PSk k.1).kOpen (cInS cfg) (gOS cfg)) WS (SWDry3.hW_S (cInS cfg) (gOS cfg))
        (SWDry3.hW64_S (cInS cfg) (gOS cfg))) (bndW Wd ub) (runP (aProj s0 A) (vOCSE2 cfg Lq sJ (decOutS Lq cfg) (SBHs2.d0F b0) o0 nE kO nT dT dA dP)) (chsW (bndW Wd ub)) (.inr (k, .first)) G
        ∨ xFS (cfg.pubAt sJ).tags Lq h64 (absOfS Lq cfg hs hL)
        (fun _ => (GfS (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog).a.lanes)
        (fun _ => (GfS (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog).h.lanes)
        (fun _ => hLaS Lq hL20 _ _) (fun _ => hLhS Lq hL20 _ _) (AfS Lq cfg sJ (SBHs2.d0F b0) o0 (aProj s0 A)) rAS rHS
        (VfS Lq cfg sJ h64 hL20) k G := by
  have hwin : ∀ w o', ∃ hd, (Wd.root w, hd) ∈ (chsW (bndW Wd ub)) o' ∧ Wd.heads w o' <+: hd :=
    CBFor2.chsW_hwin (bndW Wd ub)
  have h := BatPfT.hcFirst_SXP (U := U) (hU := hU) (hbij := hbij) (Ks := KS)
    (off := offS (PSk k.1).kOpen (cInS cfg) (gOS cfg)) (st := st) (hinj := hinj) (hst := hst) (Wf := WS)
    (hW := SWDry3.hW_S (cInS cfg) (gOS cfg)) (hW64 := SWDry3.hW64_S (cInS cfg) (gOS cfg)) (cfg := cfg) (sJ := sJ)
    (cnt := cntBS cfg k.1) (m2 := 69) (wB := 551) (d0 := SBHs2.d0F b0) (o0 := o0) (h64L := h64) (hL20 := hL20)
    (hs := hs) (hL := hL) (b4 := BW) (k := k) (pr := SBHs2.prMS cfg sJ k.1 k.2 (BW k.1).jp rfl) (P := PSk k.1)
    (hn := hnS cfg sJ k.1) (hnQ := hnQS cfg sJ k.1) (e := 524150) (B := B) (tag := cfg.P₀.stageTag)
    (ioIn := cfg.P₀.ioIn) (ioOut := cfg.P₀.ioOut) (checkOpening := cfg.P₀.checkOpening) (Rp := cfg.P₀.statement)
    (ro := laterV2.w2.role) (dep := laterV2.w2.codeLog) (kv := laterV2.w2.rowVars) (rw2 := laterV2.w2.rows)
    (nw := laterV2.w2.lanes) (hrw := hL2) (enc := encLin (ptsK laterV2.w2.codeLog) (coefForm SBLs.hn2V)) (eW := e2)
    (rowOf := rowBits laterV2.w2.rowVars) (colOf := ljCol laterV2.w2.width laterV2.w2.pads SBLs.hn2V) (rA := 2502)
    (rH := 2604) (Q := 256) (hle := hleS cfg sJ k.1) (a₁ := a₁S cfg sJ k.1) (a₂ := a₂S cfg sJ k.1)
    (Vi := viDS cfg) (prt := pDS cfg) (Ics := icsDS hL20 cfg) (s0 := s0) (A := A)
    (vOCSE2 cfg Lq sJ (decOutS Lq cfg) (SBHs2.d0F b0) o0 nE kO nT dT dA dP) (SBPar.jpS_P cfg sJ k.1) rfl rfl (hLaSk Lq hL20 cfg sJ k.1) (hLhSk Lq hL20 cfg sJ k.1)
    0 1 f 10 (a₃S (PSk k.1)) (keyBytes (some (PSk k.1).kOpen) ++ ascii "b6b-native-rung-parent") (chsW (bndW Wd ub)) (by norm_num) (haTS cfg sJ k.1)
    (by unfold a₁S; omega) hwT hwB
    (BatHdS.hshT_F (fun _ => false) (KS) (offS (PSk k.1).kOpen (cInS cfg) (gOS cfg)) WS
      (SWDry3.hW_S (cInS cfg) (gOS cfg)) (SWDry3.hW64_S (cInS cfg) (gOS cfg)) (PSk k.1).kOpen (Or.inr rfl) cfg.key
      (nHS (PSk k.1)) (mHS (PSk k.1)) (jpS cfg sJ) (nBS cfg sJ) (loGS cfg sJ) (hiGS cfg sJ) o0 k)
    (BatTk.hshB_Ft (fun _ => false) (KS) (offS (PSk k.1).kOpen (cInS cfg) (gOS cfg)) WS
      (SWDry3.hW_S (cInS cfg) (gOS cfg)) (SWDry3.hW64_S (cInS cfg) (gOS cfg)) cfg.key (Or.inl rfl)
      (fun j => sHdBS cfg sJ j.1) (fun j => eBS cfg sJ j.1) (fun j => BatTk.nBtS cfg sJ j.1) k (a₁S cfg sJ k.1)
      (BatHdS.constsS cfg sJ k.1 k.2 (jpS cfg sJ k.1) rfl).2.2.2.2)
    hwin (fHS cfg sJ) jcEncGJ
    (BatSI.hcodeS K cfg.key (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog (cntBS cfg k.1) 69 551 (hnS cfg sJ k.1)
      (e := 524150) (by norm_num))
    (htieSR Lq cfg sJ b0 o0 s0 A U ev xJ hR rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2 k.1)
    (fun G => BatPfx.b4SSw_pfx Lq cfg sJ (decOutS Lq cfg) (SBHs2.d0F b0) o0 (aProj s0 A) U ev xJ hR
      (RedPn.rdS (cfg.pubAt sJ).tags Lq h64) rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2 nE kO nT dT dA dP k.1 G)
    (BatSI.hn'_S (Lq := Lq) (cfg := cfg) (sJ := sJ) (decOut := decOutS Lq cfg) (d0 := SBHs2.d0F b0) (o0 := o0)
      (Pr := aProj s0 A) (U := U) (ev := ev) (xJ := xJ) (hR := hR) (rE := rE) (QE := QE) (XE4 := XE4) (Rm := Rm)
      (ioIn := ioIn) (ioOut := ioOut) (msX := msX) (h64 := h64) (hL2 := hL2) (e2 := e2) (key := cfg.key)
      (kO := (cfg.pubAt sJ).blockKey) (n := (cfg.pubAt sJ).nttLog) (cnt := cntBS cfg k.1) (m2 := 69) (wB := 551)
      (RedPn.rdS (cfg.pubAt sJ).tags Lq h64) (laterChainR lrV2) cfg.domain k.1 (fHS cfg sJ))
    (by norm_num) rfl
    (fun G _ hev _ _ => by
      obtain ⟨bga, rs, acc, hw, -⟩ := hev
      exact BatBhT.bindHdZ_St Lq hL20 cfg sJ (decOutS Lq cfg) b0 o0 (aProj s0 A) U ev xJ hR
        (RedPn.rdS (cfg.pubAt sJ).tags Lq h64) rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2 hL64 h0 hs hL G k nE kO nT dT dA
        dP bga rs acc hw Wd hwB.heads_eq)
    (fun G hRA hev _ _ hnE => BatHbX.hBatX_S Lq hL20 cfg hhf sJ (decOutS Lq cfg) b0 o0 (aProj s0 A) U ev xJ hR
      (RedPn.rdS (cfg.pubAt sJ).tags Lq h64) rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2 hL64 h0 hs hL k nE kO nT dT dA dP
      cfg.key st hinj hst Wd (chsW (bndW Wd ub)) hwin hwT.heads_eq hwB.heads_eq ⟨hLT, hwT.root_eq⟩ hwB.root_eq 2502 2604 le_rfl
      le_rfl (hLaSk Lq hL20 cfg sJ k.1) (hLhSk Lq hL20 cfg sJ k.1) cA cP hLP hcP hLA hcA f hfB G hRA hev hnE)
  exact h

end AtS


/-! ## Non-vacuity -/

section NonVac

/-- `BatPfx`'s (the prefix fact holds on a concrete pair of logs where the equality fails; failure controls
`BatPfx.fxPfx_ne`, `BatPfx.fxPfx_bad`). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := BatPfx.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness ZK60.Lib.SegmentRun.JRunSoundClosure.BatHcF.nonVacuitySpec :=
  BatPfx.nonVacuity

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.BatHcF
