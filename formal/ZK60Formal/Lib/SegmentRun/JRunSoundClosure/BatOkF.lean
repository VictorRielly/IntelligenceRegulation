/-
D108, the S bundle's window system (the J7 instance lane): **the tower family `gTL`'s `.first` window is `WinOK`** at
S's forest and steps, at the cap `capB .first · uJ` (ruling on FINDING J7-s60).

* **`winOK_ctE`**: `BatSW.winOK_ctJS` with the rung's prover `A'` apart from the window's run `A`. The window's state
  reads the run `A` (the cut readers) and the rung's W2 reader `gYlog .. (proverLog A' P)`; the W2 family premise
  `hgy` is `FirstCtStab.gyF_fam` AT `A'` (that lemma is generic in the prover: the W2 read is frozen along every
  log prefix, whichever prover is replayed);
* **`hTfOk_L`**: block `k`'s `.first` window of `gTL` (rung `jIk k` at the block prover `(b4SSw .. k).A`, state at the
  window run `runS`) is `WinOK` (code log `21`, `275` checks, width `2^20` plus `275` pads, radius `ljRad = 524150`,
  `aT = 10 ≤ a₃S`, the tower start, `sHd = sEnt = 1`, head shape `BatHdS.hshT_F`, heads within `nHS` by
  `HpfxTJ.rungHdG_bnd`).

No premise carries a conclusion. No probability bound; the cap is `ConstJ.εJ`'s, the constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `BatSW`'s (S's first-rung A shape meets the code premises).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatOkT
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.BatOkF

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.ProtocolClassify
open ZK60.J ZK60.J.Blk ZK60.J.Run
open ZK60.Lib ZK60.Lib.SegmentRun ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Circuit (GF gP)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.B6b.TowerExec (BlockSrc)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.RunShape.ShieldU1 (ShieldU1Run)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (Wins ChainEncF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt (stepsF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF forestJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBWd (WinOK)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBind (JBW8 JWin5)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBStW (JStW4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJT (JRootT KsT stT stT_inj stT_hst)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJ (uJ εJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSWf (WfS offS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWSdP (cInS gOS MS NOS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWTwB (rsLat)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBInst (jpS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHBr (hdrLenS OutS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinalSJ (AdvS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (hs_of_domS hL_of_domS)
open scoped ENNReal

open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJ (capB)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatOkS (fSF stpSF)

section Gen

open ZK60.B6b ZK60.B6b.TowerExec
open ZK60.Lib.SegmentRun.JTower
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinCs
open ZK60.Lib.SegmentRun.JTowerSound.LaterWin
open ZK60.Lib.SegmentRun.JRunSoundClosure.LaterCodeJ (ptsK_inj_of ljCode_facts)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WdTwJ (wK2_is)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBTw (winOK_ct)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwOkJ (jfLab_w2)
open ZK60.Lib.SegmentRun.JTowerSound.FirstJ (digOf_toList)
open ZK60.Lib.SegmentRun.JTowerSound.FirstCtStab (gyF_fam)
open ZK60.Lib.SegmentRun.JTowerSound.LaterKWin (toTFK)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJT (ljRad)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WdTwJ (wK2)
open ZK60.Lib.SegmentRun.JTowerSound.FirstCtSub (csT skT)
open ZK60.Lib.SegmentRun.JTowerSound.BindWin (bindCs)
open ZK60.Lib.SegmentRun.JTowerSound.BindEvJ (HdShape)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWExt (ColEx)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatRJ (jfJLG)

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
variable (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] {L : ℕ}
variable {ι : Type} (st : ι → QB L) (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none)
  (off : Option Dig → UInt64) (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
  (hL : (startMsg domain).length ≤ L) (Wf : UInt64 → ℕ) (hW : ∀ k, 0 < Wf k) (hW64 : ∀ k, Wf k ≤ 2 ^ 64)
variable (cxr : Role → ColEx L)
variable (sh : Shp) (hn : 0 < sh.width) (hnQ : sh.checks ≤ JTower.idxCnt sh.checks sh.checks * 4)
  (mw e kr B wT : ℕ) (a₁ a₂ : ℕ) (kk : Option Dig) (xOf : List (TItem × Dig) → JTower.SxJ)
  {γ : Type} (A : OC (QB L) Dig γ) (nA nH dA dH : ℕ)
  (pos : Fin (2 ^ sh.codeLog) → ℕ) (rows : ℕ) (coef : Cm → Block.ZClaim → (Fin kr → Bool) → Fin (sh.width + sh.pads) → K)
  (Pb : BlockParams) (xW2 : List (QB L × Dig) → Dig → ℕ → K)
variable {α : Type} (sHd sEnt n : ℕ) (hd : α → List (ItF R Ks L))

/-- **`BatSW.winOK_ctJS` with the rung's prover `A'` apart from the window's run `A`**, at any radius
`e = ljRad sh` and `B = 2^codeLog` (the same proof: the window's code facts, cap and reader family do not read the
rung's prover). -/
theorem winOK_ctE {γ' : Type} (A' : OC (QB L) Dig γ') (he : e = ljRad sh) (hB : B = 2 ^ sh.codeLog)
    (hK : Fintype.card K = gP ^ 2) (hc21 : sh.codeLog = 21) (ht : sh.checks = 275)
    (hfit : sh.width + sh.pads ≤ 2 ^ sh.codeLog) (hrad : 524150 ≤ ljRad sh) (k : Fin ZK60.J.blocks)
    (iP iA f : ℕ) (lbl : List UInt8) (aT a₃ : ℕ) (labB : List UInt8) (ha : aT ≤ a₃)
    (cT : ι) (kT : Option Dig) (domT : List UInt8) (hLT : (startMsg domT).length ≤ L)
    (hcT : st cT = (kT, ⟨startMsg domT, hLT⟩)) (hs1 : 1 ≤ sEnt) (h0 : 0 < sHd)
    (hsh : HdShape hd (stepsF R Ks L off Wf hW hW64) sHd sEnt)
    (hhb : ∀ a, ((hd a).flatMap (stepsF R Ks L off Wf hW hW64).items).length ≤ n) :
    WinOK (forestJ R Ks L st hinj hst) (stepsF R Ks L off Wf hW hW64)
      (wK2 cT kT off Wf (csT (jfJLG U hbij cxr sh hn hnQ mw e kr B wT Wf a₁ a₂ kk xOf A' (absDigC (chainEncB key domain hs L hL)) nA nH dA dH pos rows
          coef Pb xW2) R Ks off st hinj hst A iP iA f lbl aT a₃ labB) (skT (jfJLG U hbij cxr sh hn hnQ mw e kr B wT Wf a₁ a₂ kk xOf A' (absDigC (chainEncB key domain hs L hL)) nA nH dA dH pos rows
          coef Pb xW2) aT a₃ labB)
        (εJ (.inr (k, .first))) sHd sEnt hd)
      (εJ (.inr (k, .first))) n () := by
  subst he hB
  have hpts : Function.Injective (ptsK (K := K) sh.codeLog) := by
    rw [hc21]
    exact ptsK_inj_of (by norm_num) ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.D4RX.twoAdicRoot21_toGF
  obtain ⟨henc, hdm, h2, hmca⟩ := ljCode_facts sh hn hfit hpts
  have : NeZero (jfJLG U hbij cxr sh hn hnQ mw (ljRad sh) kr (2 ^ sh.codeLog) wT Wf a₁ a₂ kk xOf A' (absDigC (chainEncB key domain hs L hL)) nA nH dA dH pos rows
          coef Pb xW2).p := ⟨by show (18446744069414584321 : ℕ) ≠ 0; decide⟩
  have hgy : ∀ WR : UInt64 → ℕ, JFamEq ((forestJ R Ks L st hinj hst).toEnc cT) (toTFK R Ks L off)
      (stepsF R Ks L off Wf hW hW64) sEnt (fun P Lr => (cRd (jfJLG U hbij cxr sh hn hnQ mw (ljRad sh) kr (2 ^ sh.codeLog) wT Wf a₁ a₂ kk xOf A' (absDigC (chainEncB key domain hs L hL)) nA nH dA dH pos rows
          coef Pb xW2).R₂h WR (Lr.drop aT)).map
        (fun st => (st.1[(jfJLG U hbij cxr sh hn hnQ mw (ljRad sh) kr (2 ^ sh.codeLog) wT Wf a₁ a₂ kk xOf A' (absDigC (chainEncB key domain hs L hL)) nA nH dA dH pos rows
          coef Pb xW2).kr + 1]?).map (fun r => (jfJLG U hbij cxr sh hn hnQ mw (ljRad sh) kr (2 ^ sh.codeLog) wT Wf a₁ a₂ kk xOf A' (absDigC (chainEncB key domain hs L hL)) nA nH dA dH pos rows
          coef Pb xW2).gYP P ((jfJLG U hbij cxr sh hn hnQ mw (ljRad sh) kr (2 ^ sh.codeLog) wT Wf a₁ a₂ kk xOf A' (absDigC (chainEncB key domain hs L hL)) nA nH dA dH pos rows
          coef Pb xW2).dec₂ r.1)))) := fun WR =>
    gyF_fam R Ks off st hinj hst Wf hW hW64 (jfJLG U hbij cxr sh hn hnQ mw (ljRad sh) kr (2 ^ sh.codeLog) wT Wf a₁ a₂ kk xOf A' (absDigC (chainEncB key domain hs L hL)) nA nH dA dH pos rows
          coef Pb xW2).R₂h WR aT (kr + 1) kk
      (ascii "b6b-bind-w2-before-old-positions") (jfLab_w2 kr kk) rfl A' (M := List UInt8) id digOf?
      (fun x r h => digOf_toList x r h) xW2 cT sEnt
  exact winOK_ct (jfJLG U hbij cxr sh hn hnQ mw (ljRad sh) kr (2 ^ sh.codeLog) wT Wf a₁ a₂ kk xOf A' (absDigC (chainEncB key domain hs L hL)) nA nH dA dH pos rows
          coef Pb xW2) R Ks off st hinj hst A iP iA f lbl aT a₃ labB Wf hW hW64 henc hdm h2 hmca
    (by show sh.codeLog ≤ 64; omega) ha
    (BatSW.errR_jfJLG_le U hbij key domain hs hL Wf cxr sh hn hnQ mw (ljRad sh) kr (2 ^ sh.codeLog) wT a₁ a₂ kk xOf
      A' nA nH dA dH pos rows coef Pb xW2 hK hc21 ht (by rw [hc21]) hrad k)
    hs1 hgy h0 hsh n hhb (wK2_is cT kT off Wf _ _ _ sHd sEnt hd st domT hLT hcT)

end Gen

section AtS

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (R : ClassifyRunPublicP shieldS0)
  (cfg : JDeployedConfigS Hdr PB Θ R)
  (hdom : cfg.domain = ZK60.Lib.SegmentRun.JPrivacy.JDeployedConstsJ.jRunDomainBytes)
  {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]
  (h64 : 64 ≤ Lq) (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (hK : Fintype.card K = gP ^ 2)
  (sJ0 : ClsStmt Hdr) (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut) (s0 : ClsStmt Hdr) (A : AdvS Hdr Lq)
  (hR : ShieldU1Run R) (nI : ℕ)
  (csL : Fin blocks → List (QB Lq × Dig) → List (CSub Dig)) (skL : Fin blocks → List CSk)

include hK in
/-- **`gTL`'s `.first` windows are `WinOK`** (module header). -/
theorem hTfOk_L (k : Fin blocks) :
    WinOK (fSF Lq hL20 R cfg hdom h64 sJ0) (stpSF Lq R cfg)
      (BatGTL.gTL Lq hL20 R cfg hdom h64 U hbij hK sJ0 d0 o0 s0 A hR nI csL skL k .first)
      ((capB .first : ℝ≥0∞) * uJ)
      (BatHgG.nHS (BatSI.jSegS cfg.key (cfg.pubAt sJ0).blockKey (cfg.pubAt sJ0).nttLog (RDRn.cntBS cfg k.1) 69 551))
      () := by
  refine winOK_ctE (U := U) (hbij := hbij) (domT := ForestJT.towerDom)
    (hLT := by rw [ForestJT.towerDom_len]; omega) (R := fun _ => false) (Ks := KsT cfg.key cfg.P₀.blockKey)
    (st := stT cfg.key cfg.domain (hL_of_domS hdom hL20) cfg.P₀.blockKey h64)
    (hinj := stT_inj cfg.key cfg.domain (hL_of_domS hdom hL20) cfg.P₀.blockKey h64 (BatWX.hkeyS cfg sJ0))
    (hst := stT_hst cfg.key cfg.domain (hL_of_domS hdom hL20) cfg.P₀.blockKey h64 (hs_of_domS hdom))
    (hK := hK) (k := k) (he := ?_) (hB := ?_) (hc21 := ?_) (ht := ?_) (hfit := ?_) (hrad := ?_) (ha := ?_) (hcT := ?_) (hs1 := ?_)
    (h0 := ?_) (hsh := ?_) (hhb := ?_) ..
  · show 524150 = (2 ^ 21 - (2 ^ 20 + 275)) / 2
    norm_num
  · rfl
  · rfl
  · exact (BatPin.gfS_nums _ _).2.2.1
  · show 2 ^ 20 + 275 ≤ 2 ^ 21
    norm_num
  · show 524150 ≤ (2 ^ 21 - (2 ^ 20 + 275)) / 2
    norm_num
  · beta_reduce
    unfold BatHdS.a₃S
    omega
  · rfl
  · exact le_rfl
  · exact Nat.one_pos
  · exact BatHdS.hshT_F (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) (offS cfg.P₀.blockKey (cInS cfg) (gOS cfg))
      (WfS (cInS cfg) (gOS cfg) 7 69 551 (rsLat laterV2)) (SWDry3.hW_S (cInS cfg) (gOS cfg))
      (SWDry3.hW64_S (cInS cfg) (gOS cfg)) (BatSI.jSegS cfg.key (cfg.pubAt sJ0).blockKey (cfg.pubAt sJ0).nttLog
        (RDRn.cntBS cfg k.1) 69 551).kOpen (Or.inr rfl) cfg.key
      (BatHgG.nHS (BatSI.jSegS cfg.key (cfg.pubAt sJ0).blockKey (cfg.pubAt sJ0).nttLog (RDRn.cntBS cfg k.1) 69 551))
      (BatHdS.mHS (BatSI.jSegS cfg.key (cfg.pubAt sJ0).blockKey (cfg.pubAt sJ0).nttLog (RDRn.cntBS cfg k.1) 69 551))
      (jpS cfg sJ0) (SBHBr.nBS cfg sJ0) (BatHdS.loGS cfg sJ0) (BatHdS.hiGS cfg sJ0) o0 k
  · exact fun o => HpfxTJ.rungHdG_bnd ..

end AtS

/-! ## Non-vacuity -/

/-- `BatSW`'s (module header). -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := BatSW.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := BatSW.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.BatOkF
