/-
D108, the S bundle's window system (the J7 instance lane): **the tower family `gTL`'s bind windows are `WinOK`** at
S's forest and steps, at the cap `capB .bind · uJ`, within the bind cut.

* **`winOK_bindE`** (generic): `BatSW.winOK_bindVS` at any radius `e = ljRad sh` and bad count `B = 2^codeLog`
  (S's rung is built at the numerals `524150`, `2^21`);
* **`hTbOk_L`**: block `k`'s bind window (`BatSW.winOK_bindVS`: `wT = 156 ≤ 2^60`, the run start, the reader's
  roots inside the window's entries `PosRd.haR_xOfJP` / `hhR_xOfJP` since `hdrLenS k + 10 < a₁S k − 1`, head shape
  `BatTk.hshB_St`, heads within `nBtS` by `BatSZ.hdBS_hhb`);
* **`hnb_L`**: the bind window's heads bound `nBtS k` is below the bind cut `hiSJ k` (`nBtS k = hdrLenS k + 1549`,
  `hiSJ k = hdrLenS k + 1553`).

No premise carries a conclusion. No probability bound; the caps are `ConstJ.εJ`'s, the constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `BatSW`'s (S's first-rung A shape meets the code premises).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatOkS
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.BatOkT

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

/-- **`BatSW.winOK_bindVS` at any radius `e = ljRad sh` and any `B = 2^codeLog`.** -/
theorem winOK_bindE (he : e = ljRad sh) (hB : B = 2 ^ sh.codeLog) (hK : Fintype.card K = gP ^ 2)
    (hw60 : wT ≤ 2 ^ 60) (k : Fin ZK60.J.blocks)
    (cB : ι) (kB : Option Dig) (domB : List UInt8) (hLB : (startMsg domB).length ≤ L)
    (hcB : st cB = (kB, ⟨startMsg domB, hLB⟩)) (hsa : sEnt ≤ a₁) (labA labH : List UInt8)
    (haR : ∀ hdr a, JTower.aRJ (xOf hdr) = some a →
      ∃ d, (TItem.absorb (keyBytes key ++ labA) a.toList, d) ∈ hdr.take sEnt)
    (hhR : ∀ hdr r, JTower.hRJ (xOf hdr) = some r →
      ∃ d, (TItem.absorb (keyBytes key ++ labH) r.toList, d) ∈ hdr.take sEnt)
    (h0 : 0 < sHd) (hsh : HdShape hd (stepsF R Ks L off Wf hW hW64) sHd sEnt)
    (hhb : ∀ a, ((hd a).flatMap (stepsF R Ks L off Wf hW hW64).items).length ≤ n) :
    WinOK (forestJ R Ks L st hinj hst) (stepsF R Ks L off Wf hW hW64)
      (wK2 cB kB off Wf (bindCs (jfJLG U hbij cxr sh hn hnQ mw e kr B wT Wf a₁ a₂ kk xOf A
          (absDigC (chainEncB key domain hs L hL)) nA nH dA dH pos rows coef Pb xW2))
        [⟨a₁, (jfJLG U hbij cxr sh hn hnQ mw e kr B wT Wf a₁ a₂ kk xOf A
          (absDigC (chainEncB key domain hs L hL)) nA nH dA dH pos rows coef Pb xW2).R₁,
          (jfJLG U hbij cxr sh hn hnQ mw e kr B wT Wf a₁ a₂ kk xOf A
          (absDigC (chainEncB key domain hs L hL)) nA nH dA dH pos rows coef Pb xW2).errB⟩]
        (εJ (.inr (k, .bind))) sHd sEnt hd)
      (εJ (.inr (k, .bind))) n () := by
  subst he hB
  exact BatSW.winOK_bindVS U hbij R Ks st hinj hst off key domain hs hL Wf hW hW64 cxr sh hn hnQ mw kr wT a₁ a₂ kk xOf
    A nA nH dA dH pos rows coef Pb xW2 sHd sEnt n hd hK hw60 k cB kB domB hLB hcB hsa labA labH haR hhR h0 hsh hhb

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
/-- **`gTL`'s bind windows are `WinOK`** (module header). -/
theorem hTbOk_L (k : Fin blocks) :
    WinOK (fSF Lq hL20 R cfg hdom h64 sJ0) (stpSF Lq R cfg)
      (BatGTL.gTL Lq hL20 R cfg hdom h64 U hbij hK sJ0 d0 o0 s0 A hR nI csL skL k .bind)
      ((capB .bind : ℝ≥0∞) * uJ) (BatTk.nBtS cfg sJ0 k.1) () := by
  have hl : hdrLenS cfg sJ0 k.1 + 10 < BatHdS.a₁S cfg sJ0 k.1 - 1 := by
    unfold BatHdS.a₁S BatHdS.aMS
    omega
  refine winOK_bindE (U := U) (hbij := hbij) (domB := cfg.domain) (hLB := hL_of_domS hdom hL20) (R := fun _ => false) (Ks := KsT cfg.key cfg.P₀.blockKey)
    (st := stT cfg.key cfg.domain (hL_of_domS hdom hL20) cfg.P₀.blockKey h64)
    (hinj := stT_inj cfg.key cfg.domain (hL_of_domS hdom hL20) cfg.P₀.blockKey h64 (BatWX.hkeyS cfg sJ0))
    (hst := stT_hst cfg.key cfg.domain (hL_of_domS hdom hL20) cfg.P₀.blockKey h64 (hs_of_domS hdom))
    (hK := hK) (k := k) (he := ?_) (hB := ?_) (hw60 := ?_) (hcB := ?_) (hsa := ?_) (labA := labA)
    (labH := labH) (haR := ?_) (hhR := ?_) (h0 := ?_) (hsh := ?_)
    (hhb := ?_) ..
  · show 524150 = (2 ^ 21 - (2 ^ 20 + 275)) / 2
    norm_num
  · rfl
  · show (156 : ℕ) ≤ 2 ^ 60
    norm_num
  · rfl
  · exact Nat.sub_le _ _
  · exact ZK60.Lib.SegmentRun.JTower.haR_xOfJP _ _ _ _ _ _ _ (by show hdrLenS cfg sJ0 k.1 < BatHdS.a₁S cfg sJ0 k.1 - 1; omega)
  · exact ZK60.Lib.SegmentRun.JTower.hhR_xOfJP _ _ _ _ _ _ _ (by show hdrLenS cfg sJ0 k.1 + 10 < BatHdS.a₁S cfg sJ0 k.1 - 1; omega)
  · show 0 < BatHdS.sHdBS cfg sJ0 k.1
    unfold BatHdS.sHdBS BatHdS.aMS
    rw [SBHs2.hdrLenS_eq]
    omega
  · exact BatTk.hshB_St _ _ _ _ _ _ _ _ cfg sJ0 k
  · exact fun o => BatSZ.hdBS_hhb ..

/-- **The bind window's heads bound is below the bind cut.** -/
theorem hnb_L (hhf : ∀ s : ClsStmt Hdr, 64 + ((cfg.hw s.hdr).shape.length + (cfg.hw s.hdr).params.length
    + (cfg.hw s.hdr).chunk.length + 84) ≤ Lq) (k : Fin blocks) :
    BatTk.nBtS cfg sJ0 k.1 < SBRg.hiSJ Lq hL20 cfg hhf sJ0 k.1 := by
  rw [SBRg.hiSJ_eq]
  have h2 := (SBHs2.jpS_shape cfg sJ0 k.1).1
  unfold BatTk.nBtS BatHdS.aMS
  rw [h2, SBHs2.hdrLenS_eq, SBHs2.hdrLenS_eq]
  ring_nf
  omega

end AtS

/-! ## Non-vacuity -/

/-- `BatSW`'s (module header). -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := BatSW.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := BatSW.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.BatOkT
