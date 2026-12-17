/-
Profile J v2 (D109), the reduction lane, the ruling on FINDING red-sH2 (option (a), generic in the block family) and
the accepted classification (item 13): **the window-family step of the final chain over ANY block family `gB` that is
kind-wise the single-start family** (`BatGTG`'s `hkw` form), the IO window's inputs kept at `RedHk.sHS`.

* **`bURB_congr`** (generic): `IsBUWinRB` at a window reads the family only through that window's six fields;
  **`bURB_wdB_io`**: the IO window of `HdisJ.wdB gS g hi` depends only on `g k .io`;
* **`sHKS cfg sJ0`**: the per-kind head starts of the ruling (`.m ↦ SBShF.sHM`, `.lk ↦ SBShF.sHL`, every other kind
  `↦ RedHk.sHS`); **`sHKS_io`**: `rfl` at the IO kind;
* **`kw_io`**: for `gB` kind-wise equal to `gBF` at starts `sHK` (`hkw`) with `sHK .io = sHS`, the IO kind of `gB gT`
  is the single-start family's at `sHS`;
* **`dry6m_badSUV`**: `RedCh9.dry6h_badSUV` over `RedCm.dry5m_badSUV` (the M side slot, ruling (a) on FINDING
  J7b-m1; the census slot supplied by `SBCqS.cenSU_coS_kc`; every other argument unchanged);
* **`dry7k_badSUV`** / **`soundSUV7k`**: `RedCh9.dry7h_badSUV` over `dry6m_badSUV` with the block family `gB gT` in
  place of `RedGs.gBF … Zh sH eI gT`: the header data `Zh`, `sH`, `eI` of the IO field are `RedHk.ZhS`, `sHS`, `eIS`,
  and its window input `hw` is `BatIoF.hw_SE2F` at `gBF … sHS …` moved to `gB gT` by `bURB_wdB_io` and `kw_io`.
  New binders: `gB`, `sHK`, `hkw`, `hsIO` (all `rfl` at `BatGTG.gBK … (sHKS cfg sJ0)`); gone: `Zh`, `sH`, `eI`.

Definitions whose types are the theorems; their binder lists are the punch list. No premise carries a conclusion
(`hkw`, `hsIO` are data equations, `rfl` at the per-kind family). No new probability bound; the bound is `RedCm`'s
(`(52,347,025·qa + 7,461,525,369)·2^-128 ≤ εJ_d111`).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `RedXm`'s (via `RedCm`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RedCm
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RedCh9
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatGTG
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBShF
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 1024

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.RedGk

open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound ZK60.ProtocolClassify
open ZK60.Circuit (GF gP)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.B6b.TowerExec (BlockSrc)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (JHdrPinS hs_of_domS hL_of_domS hhf_of_pinS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinalSJ (AdvS)
open ZK60.RunShape.ShieldU1 (ShieldU1Run)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJT (JRootT KsT stT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSWf (WfS offS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWSdP (cInS gOS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWTwB (rsLat)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBInst (fOutT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.DecOutS (decOutS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AdaptDeployedJ (aProj)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RDLn (NRS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (Wins)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBURB (IsBUWinRB)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBind (JBW8 JWin5)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBStW (JStW4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHBr (OutS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OpnOutE2 (ApSE2)
open scoped ENNReal

/-! ## 1. The IO window reads the family only through its own block kind (generic) -/

section Gen

open ZK60.Exec.Block

variable {R : List UInt8 → Bool} {Ks : Option Dig → Prop} [DecidablePred Ks] {L : ℕ}
  {SrcC FP : Type} {J : JParams SrcC FP} {pr : JMProf J} {kB : Option Dig} {hk : Ks kB}
  {off : Option Dig → UInt64} {o : UInt64} {Wf : UInt64 → ℕ} {hW : ∀ k, 0 < Wf k} {hW64 : ∀ k, Wf k ≤ 2 ^ 64}
  {Zh : JOut → List Link.Stp} {sH sI eI : ℕ} {ι : Type} {st : ι → QB L} {domain : List UInt8}
  {hL : (startMsg domain).length ≤ L} {n : ℕ} {cs : ℕ → List (QB L × Dig) → List (CSub Dig)}
  {sk : ℕ → List CSk} {εmax : ℝ≥0∞} {W α : Type} {f : α → JOut}

/-- **`IsBUWinRB` at `w` reads the family only through `w`'s six fields.** -/
theorem bURB_congr {Wd Wd' : Wins W ι (ItF R Ks L) (QB L) Dig α} {w : W}
    (hr : Wd'.root w = Wd.root w) (hi : Wd'.inW w = Wd.inW w) (hS : Wd'.St w = Wd.St w)
    (hs : Wd'.s w = Wd.s w) (hh : Wd'.heads w = Wd.heads w) (he : Wd'.e w = Wd.e w)
    (hw : IsBUWinRB R Ks pr kB hk off o Wf hW hW64 Zh sH sI eI st domain hL n cs sk εmax Wd f w) :
    IsBUWinRB R Ks pr kB hk off o Wf hW hW64 Zh sH sI eI st domain hL n cs sk εmax Wd' f w where
  root_eq := by rw [hr]; exact hw.root_eq
  inW_eq := by rw [hi]; exact hw.inW_eq
  St_eq := by rw [hS]; exact hw.St_eq
  s_eq := by rw [hs]; exact hw.s_eq
  heads_eq := by rw [hh]; exact hw.heads_eq
  e_eq := by rw [he]; exact hw.e_eq

/-- **A block window of the bounded family depends only on the block family's kind `j` at block `k`.** -/
theorem bURB_wdB_at {gS : JStW4 → Wins Unit ι (ItF R Ks L) (QB L) Dig α}
    {g g' : Fin blocks → JBW8 → Wins Unit ι (ItF R Ks L) (QB L) Dig α} {hi : ℕ → ℕ} (k : Fin blocks) (j : JBW8)
    (h : g k j = g' k j)
    (hw : IsBUWinRB R Ks pr kB hk off o Wf hW hW64 Zh sH sI eI st domain hL n cs sk εmax (HdisJ.wdB gS g hi) f
      (.inr (k, j))) :
    IsBUWinRB R Ks pr kB hk off o Wf hW hW64 Zh sH sI eI st domain hL n cs sk εmax (HdisJ.wdB gS g' hi) f
      (.inr (k, j)) :=
  bURB_congr (congrArg (fun x => x.root ()) h.symm)
    (congrArg (fun x => fun its => x.inW () its ∧ ∀ e, HdisJ.ubJ hi (.inr (k, j)) = some e → its.length < e)
      h.symm)
    (congrArg (fun x => x.St ()) h.symm) (congrArg (fun x => x.s ()) h.symm)
    (congrArg (fun x => x.heads ()) h.symm) (congrArg (fun x => x.e ()) h.symm) hw

/-- **`IsBWinRB` at `w` reads the family only through `w`'s six fields.** -/
theorem bWRB_congr {cs1 : List (QB L × Dig) → List (CSub Dig)} {sk1 : List CSk}
    {Wd Wd' : Wins W ι (ItF R Ks L) (QB L) Dig α} {w : W}
    (hr : Wd'.root w = Wd.root w) (hi : Wd'.inW w = Wd.inW w) (hS : Wd'.St w = Wd.St w)
    (hs : Wd'.s w = Wd.s w) (hh : Wd'.heads w = Wd.heads w) (he : Wd'.e w = Wd.e w)
    (hw : CBBRB.IsBWinRB R Ks pr kB hk off o Wf hW hW64 Zh sH sI eI st domain hL cs1 sk1 εmax Wd f w) :
    CBBRB.IsBWinRB R Ks pr kB hk off o Wf hW hW64 Zh sH sI eI st domain hL cs1 sk1 εmax Wd' f w where
  root_eq := by rw [hr]; exact hw.root_eq
  inW_eq := by rw [hi]; exact hw.inW_eq
  St_eq := by rw [hS]; exact hw.St_eq
  s_eq := by rw [hs]; exact hw.s_eq
  heads_eq := by rw [hh]; exact hw.heads_eq
  e_eq := by rw [he]; exact hw.e_eq

/-- **A block window of the bounded family depends only on the block family's kind `j` at block `k`**
(`IsBWinRB`). -/
theorem bWRB_wdB_at {cs1 : List (QB L × Dig) → List (CSub Dig)} {sk1 : List CSk}
    {gS : JStW4 → Wins Unit ι (ItF R Ks L) (QB L) Dig α}
    {g g' : Fin blocks → JBW8 → Wins Unit ι (ItF R Ks L) (QB L) Dig α} {hi : ℕ → ℕ} (k : Fin blocks) (j : JBW8)
    (h : g k j = g' k j)
    (hw : CBBRB.IsBWinRB R Ks pr kB hk off o Wf hW hW64 Zh sH sI eI st domain hL cs1 sk1 εmax (HdisJ.wdB gS g hi) f
      (.inr (k, j))) :
    CBBRB.IsBWinRB R Ks pr kB hk off o Wf hW hW64 Zh sH sI eI st domain hL cs1 sk1 εmax (HdisJ.wdB gS g' hi) f
      (.inr (k, j)) :=
  bWRB_congr (congrArg (fun x => x.root ()) h.symm)
    (congrArg (fun x => fun its => x.inW () its ∧ ∀ e, HdisJ.ubJ hi (.inr (k, j)) = some e → its.length < e)
      h.symm)
    (congrArg (fun x => x.St ()) h.symm) (congrArg (fun x => x.s ()) h.symm)
    (congrArg (fun x => x.heads ()) h.symm) (congrArg (fun x => x.e ()) h.symm) hw

end Gen

/-! ## 2. The per-kind head starts and the IO kind of a kind-wise family -/

section Starts

variable {Hdr PB Θ : Type} {R : ClassifyRunPublicP shieldS0} (cfg : JDeployedConfigS Hdr PB Θ R) (sJ0 : ClsStmt Hdr)

/-- **The per-kind head starts** (the coordinator's ruling on FINDING red-sH2 with the window lane's suggestion):
`M` at `SBShF.sHM`, `Lk` at `SBShF.sHL`, every other kind at `RedHk.sHS`. -/
noncomputable def sHKS : JBW8 → Fin blocks → ℕ
  | .m => SBShF.sHM cfg sJ0
  | .lk => SBShF.sHL cfg sJ0
  | _ => RedHk.sHS cfg sJ0

theorem sHKS_io : sHKS cfg sJ0 .io = RedHk.sHS cfg sJ0 := rfl

theorem sHKS_m : sHKS cfg sJ0 .m = SBShF.sHM cfg sJ0 := rfl

theorem sHKS_lk : sHKS cfg sJ0 .lk = SBShF.sHL cfg sJ0 := rfl

end Starts

section Kw

variable {Hdr PB Θ : Type} {Lq : ℕ} {hL20 : 2 ^ 20 ≤ Lq} {R : ClassifyRunPublicP shieldS0}
  {cfg : JDeployedConfigS Hdr PB Θ R}
  {hdom : cfg.domain = ZK60.Lib.SegmentRun.JPrivacy.JDeployedConstsJ.jRunDomainBytes}
  {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]
  {h64 : 64 ≤ Lq} {U : K} {hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)} {hK : Fintype.card K = gP ^ 2}
  {sJ0 : ClsStmt Hdr} {d0 : BlockSrc × List Fp2 × List Fp2} {o0 : JOut} {s0 : ClsStmt Hdr} {A : AdvS Hdr Lq}
  {hR : ShieldU1Run R}

/-- **Kind `j` of a kind-wise family whose start at `j` is `s` is the single-start family's at `s`.** -/
theorem kw_at
    (gB : (Fin blocks → JBW8 → Wins Unit JRootT (ItF (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq) (QB Lq) Dig
      OutS) → Fin blocks → JBW8 → Wins Unit JRootT (ItF (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq) (QB Lq)
      Dig OutS) (sHK : JBW8 → Fin blocks → ℕ)
    (hkw : ∀ gT k j, gB gT k j = RedGs.gBF Lq hL20 R cfg hdom h64 U hbij hK sJ0 d0 o0 s0 A hR (RedHk.ZhS cfg)
      (sHK j) (RedHk.eIS cfg sJ0) gT k j)
    (j : JBW8) (s : Fin blocks → ℕ) (hsj : sHK j = s)
    (gT : Fin blocks → JBW8 → Wins Unit JRootT (ItF (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq) (QB Lq) Dig
      OutS) (k : Fin blocks) :
    RedGs.gBF Lq hL20 R cfg hdom h64 U hbij hK sJ0 d0 o0 s0 A hR (RedHk.ZhS cfg) s (RedHk.eIS cfg sJ0) gT k j
      = gB gT k j := by
  rw [hkw gT k j, hsj]

end Kw

/-! ## 3. The chain over the block family -/

section Final6

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (R : ClassifyRunPublicP shieldS0)
  (cfg : JDeployedConfigS Hdr PB Θ R) (hp : JHdrPinS cfg.hw)
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]
variable (hL64 : Lq < 2 ^ 64) (h64 : 64 ≤ Lq) (U : K) (hU : U ^ 2 = algebraMap GF K 7)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (hK : Fintype.card K = gP ^ 2)
variable (sJ0 : ClsStmt Hdr) (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut) (s0 : ClsStmt Hdr)
  (A : AdvS Hdr Lq) (nI : ℕ) (hR : ShieldU1Run R) (qa : ℕ)

set_option linter.defProp false in
include hp hU hbij hK hL64 in
/-- **`RedCh9.dry6h_badSUV` OVER THE M SIDE SLOT** (`RedCm.dry5m_badSUV`): the census slot supplied by
`SBCqS.cenSU_coS_kc`, every other argument as in `dry6h_badSUV`. A definition whose type is the theorem; its binder
list is the punch list. -/
noncomputable def dry6m_badSUV :=
  fun (hdom : cfg.domain = ZK60.Lib.SegmentRun.JPrivacy.JDeployedConstsJ.jRunDomainBytes) hWeights hIn hOut dBase
    rJ tJ rB tB (h1 : 1 ≤ qa) (hqa : qa < 2 ^ 100) (hA0 : A.Bounded qa) hd0 hPV hVV hEF hPv hnI gS gB hgI hgL
    hgO hgK O hcR hcT hcA hcP hS hSi hB hBi hBT hposN hFn hcLaterF hcMF hcScF hcRelF hcLkF h0 hio o Zh sH eI sk εmax
    hoff hWr hw hok =>
  RedCm.dry5m_badSUV Lq hL20 R cfg hp (FarDepSJ.hs_of_domS hdom) (FarDepSJ.hL_of_domS hdom hL20) hL64 h64 U hU hbij
    hK sJ0 d0 o0 s0 A nI (KcS.kcS Lq cfg (XsS.XsS Lq cfg) (KcS.RpS Lq hL20 cfg) (KcS.BpS Lq cfg)) hR
    (RedPn.rdS (cfg.pubAt sJ0).tags Lq h64) (SBPo3.RmS U cfg.P₀.stageTag Lq h64)
    (SBFm.msXS U cfg.P₀.stageTag Lq h64) (RedPn.hL2S hL20) RedPn.e2S qa
    hWeights hIn hOut dBase rJ tJ rB tB h1 hdom
    (FarDepSJ.farFactsS_pin Lq hL20 hL64 R cfg hdom hp (HcanS.hcanS Lq cfg)) hqa hA0 hd0 hPV hVV hEF hPv hnI gS gB
    hgI hgL hgO hgK
    (RedOq.J7OthQ.toP O hU RDLn.bVE2S
      (fun b => RDLn.vOCSE2S_bounded Lq cfg sJ0 (DecOutS.decOutS Lq cfg) d0 o0 cfg.P₀.blockKey ForestJT.towerDom
        ForestJT.anchorDom ForestJT.planDom (fun b' r x y => DecOutS.decOutS_bounded Lq cfg b' r x y) b)
      (AdaptDeployedJ.aProj_bounded s0 hA0) RedFin.hVS)
    hcR hcT hcA hcP hS hSi hB hBi hBT hposN hFn
    (SBCqS.cenSU_coS_kc Lq hL20 U hbij R cfg hU hL64 hdom hp hK s0 A qa hA0 hqa h1)
    hcLaterF hcMF hcScF hcRelF hcLkF h0 hio
    (SBPo3.hlinS U cfg.P₀.stageTag Lq h64) o Zh sH eI sk εmax hoff hWr hw hok

set_option linter.defProp false in
include hp hU hbij hK hL64 in
/-- **THE WINDOW-FAMILY STEP OVER A KIND-WISE BLOCK FAMILY** (`RedCh9.dry7h_badSUV` over `dry6m_badSUV` with `gB gT` in
place of `RedGs.gBF … Zh sH eI gT`): the IO field's header data at `ZhS`, `sHS`, `eIS`, its window input
`BatIoF.hw_SE2F` moved to `gB gT` by `bURB_wdB_io` and `kw_io`. A definition whose type is the theorem; its binder
list is the punch list. -/
noncomputable def dry7k_badSUV :=
  fun (hdom : cfg.domain = ZK60.Lib.SegmentRun.JPrivacy.JDeployedConstsJ.jRunDomainBytes) hWeights hIn hOut dBase
    rJ tJ rB tB h1 hqa (hA0 : A.Bounded qa) hd0 hPV hVV hEF hPv hnI
    (gB : (Fin blocks → JBW8 → Wins Unit JRootT (ItF (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq) (QB Lq) Dig
      OutS) → Fin blocks → JBW8 → Wins Unit JRootT (ItF (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq) (QB Lq)
      Dig OutS) (sHK : JBW8 → Fin blocks → ℕ)
    (hkw : ∀ gT k j, gB gT k j = RedGs.gBF Lq hL20 R cfg hdom h64 U hbij hK sJ0 d0 o0 s0 A hR (RedHk.ZhS cfg)
      (sHK j) (RedHk.eIS cfg sJ0) gT k j)
    (hsIO : sHK .io = RedHk.sHS cfg sJ0)
    (gT : Fin blocks → JBW8 → Wins Unit JRootT (ItF (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq) (QB Lq) Dig
      OutS) O hcR hcT hcA hcP hS hSi hB hBi hBT hposN hFn hcLaterF hcMF hcScF hcRelF hcLkF h0 hio hok =>
  dry6m_badSUV Lq hL20 R cfg hp hL64 h64 U hU hbij hK sJ0 d0 o0 s0 A nI hR qa hdom hWeights hIn hOut dBase rJ tJ
    rB tB h1 hqa hA0 hd0 hPV hVV hEF hPv hnI
    (RedGs.gSF Lq hL20 R cfg hdom U hbij sJ0 d0 o0 s0 A nI) (gB gT)
    (RedGs.gSF_pins Lq hL20 R cfg hdom U hbij sJ0 d0 o0 s0 A nI).1
    (RedGs.gSF_pins Lq hL20 R cfg hdom U hbij sJ0 d0 o0 s0 A nI).2.1
    (RedGs.gSF_pins Lq hL20 R cfg hdom U hbij sJ0 d0 o0 s0 A nI).2.2.1
    (RedGs.gSF_pins Lq hL20 R cfg hdom U hbij sJ0 d0 o0 s0 A nI).2.2.2
    O hcR hcT hcA hcP hS hSi hB hBi hBT hposN hFn hcLaterF hcMF hcScF hcRelF hcLkF h0 hio
    (RedGs.oS cfg) (RedHk.ZhS cfg) (RedHk.sHS cfg sJ0) (RedHk.eIS cfg sJ0) _ _ (RedGs.hoffS cfg) (RedGs.hWrS cfg sJ0)
    (fun k => bURB_wdB_at
      (g := RedGs.gBF Lq hL20 R cfg hdom h64 U hbij hK sJ0 d0 o0 s0 A hR (RedHk.ZhS cfg) (RedHk.sHS cfg sJ0)
        (RedHk.eIS cfg sJ0) gT) (g' := gB gT) k .io
      (kw_at gB sHK hkw .io (RedHk.sHS cfg sJ0) hsIO gT k)
      (BatIoF.hw_SE2F (cfg := cfg) (sJ := sJ0) (Lq := Lq) (h64 := h64) (U := U) (hbij := hbij)
        (Rw := fun _ => false)
        (Ks := KsT cfg.key cfg.P₀.blockKey) (hk' := Or.inl rfl) (off := offS cfg.P₀.blockKey (cInS cfg) (gOS cfg))
        (o := RedGs.oS cfg) (Wf := WfS (cInS cfg) (gOS cfg) 7 69 551 (rsLat laterV2))
        (hW := SWDry3.hW_S (cInS cfg) (gOS cfg)) (hW64 := SWDry3.hW64_S (cInS cfg) (gOS cfg))
        (Zh := RedHk.ZhS cfg) (sH := RedHk.sHS cfg sJ0)
        (eI := RedHk.eIS cfg sJ0) (c := JRootT.run) (hs := hs_of_domS hdom) (hL := hL_of_domS hdom hL20)
        (Alk := BatWX.AlkSk Lq cfg sJ0 (decOutS Lq cfg) d0 o0 (aProj s0 A) U
          (SBX.xJB U (FinalCSJ2.tgS cfg) (FinalCSJ.fit64S hL20) (FinalCSJ.fitRS hL20)) hR
          (RedPn.rdS (cfg.pubAt sJ0).tags Lq h64) (SBPo3.RmS U cfg.P₀.stageTag Lq h64)
          (SBFm.msXS U cfg.P₀.stageTag Lq h64) h64 (RedPn.hL2S hL20) RedPn.e2S (hs_of_domS hdom)
          (hL_of_domS hdom hL20))
        (T := BatWX.TSk Lq cfg sJ0 (decOutS Lq cfg) d0 o0 (aProj s0 A) U
          (SBX.xJB U (FinalCSJ2.tgS cfg) (FinalCSJ.fit64S hL20) (FinalCSJ.fitRS hL20)) hR
          (RedPn.rdS (cfg.pubAt sJ0).tags Lq h64) (SBPo3.RmS U cfg.P₀.stageTag Lq h64)
          (SBFm.msXS U cfg.P₀.stageTag Lq h64) h64 (RedPn.hL2S hL20) RedPn.e2S)
        (mlk := BatWX.mlkSk Lq cfg sJ0 (decOutS Lq cfg) d0 o0 (aProj s0 A) U
          (SBX.xJB U (FinalCSJ2.tgS cfg) (FinalCSJ.fit64S hL20) (FinalCSJ.fitRS hL20)) hR
          (RedPn.rdS (cfg.pubAt sJ0).tags Lq h64) (SBPo3.RmS U cfg.P₀.stageTag Lq h64)
          (SBFm.msXS U cfg.P₀.stageTag Lq h64) h64 (RedPn.hL2S hL20) RedPn.e2S (hs_of_domS hdom)
          (hL_of_domS hdom hL20))
        (F4 := BatWX.F4Sk Lq cfg sJ0 (decOutS Lq cfg) d0 o0 (aProj s0 A) U
          (SBX.xJB U (FinalCSJ2.tgS cfg) (FinalCSJ.fit64S hL20) (FinalCSJ.fitRS hL20)) hR
          (RedPn.rdS (cfg.pubAt sJ0).tags Lq h64) (SBPo3.RmS U cfg.P₀.stageTag Lq h64)
          (SBFm.msXS U cfg.P₀.stageTag Lq h64) h64 (RedPn.hL2S hL20) RedPn.e2S)
        (DS := BatWX.DSk Lq cfg sJ0 (decOutS Lq cfg) d0 o0 (aProj s0 A) U
          (SBX.xJB U (FinalCSJ2.tgS cfg) (FinalCSJ.fit64S hL20) (FinalCSJ.fitRS hL20)) hR
          (RedPn.rdS (cfg.pubAt sJ0).tags Lq h64) (SBPo3.RmS U cfg.P₀.stageTag Lq h64)
          (SBFm.msXS U cfg.P₀.stageTag Lq h64) h64 (RedPn.hL2S hL20) RedPn.e2S (RedGs.hcardS hK))
        (gT := gT) (gS := RedGs.gSF Lq hL20 R cfg hdom U hbij sJ0 d0 o0 s0 A nI)
        (hi := SBRg.hiSJ Lq hL20 cfg (hhf_of_pinS cfg.hw hp hL20) sJ0)
        (st := stT cfg.key cfg.domain (hL_of_domS hdom hL20) cfg.P₀.blockKey h64) (decOut := decOutS Lq cfg)
        (d0 := d0) (o0 := o0) (xJ := SBX.xJB U (FinalCSJ2.tgS cfg) (FinalCSJ.fit64S hL20) (FinalCSJ.fitRS hL20))
        (RD := RedPn.rdS (cfg.pubAt sJ0).tags Lq h64) (nE := NRS) (kO := cfg.P₀.blockKey) (nT := NRS)
        (dT := ForestJT.towerDom) (dA := ForestJT.anchorDom) (dP := ForestJT.planDom) (s0 := s0) (A := A) rfl k))
    hok

set_option linter.defProp false in
include hp in
/-- **`M`'S WINDOW INPUT AT ITS OWN HEAD START** (`SBMhK.hcM_SE2H`'s `hw`): `BatWB.hwM_BJ` at the single-start family at `sHM`, moved to `gB gT` (kind `.m` at start `sHM`). A definition whose type is the theorem. -/
noncomputable def hwM_K :=
  fun (hdom : cfg.domain = ZK60.Lib.SegmentRun.JPrivacy.JDeployedConstsJ.jRunDomainBytes)
    (gB : (Fin blocks → JBW8 → Wins Unit JRootT (ItF (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq) (QB Lq) Dig
      OutS) → Fin blocks → JBW8 → Wins Unit JRootT (ItF (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq) (QB Lq)
      Dig OutS) (sHK : JBW8 → Fin blocks → ℕ)
    (hkw : ∀ gT k j, gB gT k j = RedGs.gBF Lq hL20 R cfg hdom h64 U hbij hK sJ0 d0 o0 s0 A hR (RedHk.ZhS cfg)
      (sHK j) (RedHk.eIS cfg sJ0) gT k j)
    (hsM : sHK .m = SBShF.sHM cfg sJ0)
    (gT : Fin blocks → JBW8 → Wins Unit JRootT (ItF (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq) (QB Lq) Dig
      OutS) (k : Fin blocks) =>
  bWRB_wdB_at
    (g := RedGs.gBF Lq hL20 R cfg hdom h64 U hbij hK sJ0 d0 o0 s0 A hR (RedHk.ZhS cfg) (SBShF.sHM cfg sJ0)
        (RedHk.eIS cfg sJ0) gT) (g' := gB gT) k .m
    (kw_at gB sHK hkw .m (SBShF.sHM cfg sJ0) hsM gT k)
    (BatWB.hwM_BJ
        (Lq := Lq) (cfg := cfg) (sJ := sJ0) (U := U) (h64 := h64)
        (hs := hs_of_domS hdom) (hL := hL_of_domS hdom hL20) (hbij := hbij)
        (Alk := BatWX.AlkSk Lq cfg sJ0 (decOutS Lq cfg) d0 o0 (aProj s0 A) U
          (SBX.xJB U (FinalCSJ2.tgS cfg) (FinalCSJ.fit64S hL20) (FinalCSJ.fitRS hL20)) hR
          (RedPn.rdS (cfg.pubAt sJ0).tags Lq h64) (SBPo3.RmS U cfg.P₀.stageTag Lq h64)
          (SBFm.msXS U cfg.P₀.stageTag Lq h64) h64 (RedPn.hL2S hL20) RedPn.e2S (hs_of_domS hdom)
          (hL_of_domS hdom hL20))
        (T := BatWX.TSk Lq cfg sJ0 (decOutS Lq cfg) d0 o0 (aProj s0 A) U
          (SBX.xJB U (FinalCSJ2.tgS cfg) (FinalCSJ.fit64S hL20) (FinalCSJ.fitRS hL20)) hR
          (RedPn.rdS (cfg.pubAt sJ0).tags Lq h64) (SBPo3.RmS U cfg.P₀.stageTag Lq h64)
          (SBFm.msXS U cfg.P₀.stageTag Lq h64) h64 (RedPn.hL2S hL20) RedPn.e2S)
        (mlk := BatWX.mlkSk Lq cfg sJ0 (decOutS Lq cfg) d0 o0 (aProj s0 A) U
          (SBX.xJB U (FinalCSJ2.tgS cfg) (FinalCSJ.fit64S hL20) (FinalCSJ.fitRS hL20)) hR
          (RedPn.rdS (cfg.pubAt sJ0).tags Lq h64) (SBPo3.RmS U cfg.P₀.stageTag Lq h64)
          (SBFm.msXS U cfg.P₀.stageTag Lq h64) h64 (RedPn.hL2S hL20) RedPn.e2S (hs_of_domS hdom)
          (hL_of_domS hdom hL20))
        (F4 := BatWX.F4Sk Lq cfg sJ0 (decOutS Lq cfg) d0 o0 (aProj s0 A) U
          (SBX.xJB U (FinalCSJ2.tgS cfg) (FinalCSJ.fit64S hL20) (FinalCSJ.fitRS hL20)) hR
          (RedPn.rdS (cfg.pubAt sJ0).tags Lq h64) (SBPo3.RmS U cfg.P₀.stageTag Lq h64)
          (SBFm.msXS U cfg.P₀.stageTag Lq h64) h64 (RedPn.hL2S hL20) RedPn.e2S)
        (DS := BatWX.DSk Lq cfg sJ0 (decOutS Lq cfg) d0 o0 (aProj s0 A) U
          (SBX.xJB U (FinalCSJ2.tgS cfg) (FinalCSJ.fit64S hL20) (FinalCSJ.fitRS hL20)) hR
          (RedPn.rdS (cfg.pubAt sJ0).tags Lq h64) (SBPo3.RmS U cfg.P₀.stageTag Lq h64)
          (SBFm.msXS U cfg.P₀.stageTag Lq h64) h64 (RedPn.hL2S hL20) RedPn.e2S (RedGs.hcardS hK))
        (Rw := fun _ => false) (Ks := KsT cfg.key cfg.P₀.blockKey) (hk' := Or.inl rfl)
        (off := offS cfg.P₀.blockKey (cInS cfg) (gOS cfg)) (o := RedGs.oS cfg)
        (Wf := WfS (cInS cfg) (gOS cfg) 7 69 551 (rsLat laterV2)) (hW := SWDry3.hW_S (cInS cfg) (gOS cfg))
        (hW64 := SWDry3.hW64_S (cInS cfg) (gOS cfg)) (Zh := RedHk.ZhS cfg) (sH := SBShF.sHM cfg sJ0) (eI := RedHk.eIS cfg sJ0)
        (c := JRootT.run) (fk := fun k => fOutT o0 k.1)
        (Ap := ApSE2 Lq cfg sJ0 (decOutS Lq cfg) d0 o0 NRS cfg.P₀.blockKey NRS ForestJT.towerDom ForestJT.anchorDom
          ForestJT.planDom s0 A)
        (wIO := BatIo.wIOS cfg sJ0 Lq U (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) (Or.inl rfl)
          (offS cfg.P₀.blockKey (cInS cfg) (gOS cfg)) (RedGs.oS cfg) (WfS (cInS cfg) (gOS cfg) 7 69 551 (rsLat laterV2))
          (SWDry3.hW_S (cInS cfg) (gOS cfg)) (SWDry3.hW64_S (cInS cfg) (gOS cfg)) (RedHk.ZhS cfg) (SBShF.sHM cfg sJ0)
          (RedHk.eIS cfg sJ0) JRootT.run (fun k => fOutT o0 k.1)
          (ApSE2 Lq cfg sJ0 (decOutS Lq cfg) d0 o0 NRS cfg.P₀.blockKey NRS ForestJT.towerDom ForestJT.anchorDom
            ForestJT.planDom s0 A)
          (RedGs.sxS Lq hL20 R cfg hdom h64 U sJ0))
        (gT := gT) (gS := RedGs.gSF Lq hL20 R cfg hdom U hbij sJ0 d0 o0 s0 A nI)
        (hi := SBRg.hiSJ Lq hL20 cfg (hhf_of_pinS cfg.hw hp hL20) sJ0)
        (st := stT cfg.key cfg.domain (hL_of_domS hdom hL20) cfg.P₀.blockKey h64) (hc := rfl) k)


set_option linter.defProp false in
include hp in
/-- **`Lk`'S WINDOW INPUT AT ITS OWN HEAD START** (`SBLkH.hcLk_SE2H`'s `hw`): `BatWX.hwLk_BJS` at the single-start family at `sHL`, moved to `gB gT` (kind `.lk` at start `sHL`). A definition whose type is the theorem. -/
noncomputable def hwLk_K :=
  fun (hdom : cfg.domain = ZK60.Lib.SegmentRun.JPrivacy.JDeployedConstsJ.jRunDomainBytes)
    (gB : (Fin blocks → JBW8 → Wins Unit JRootT (ItF (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq) (QB Lq) Dig
      OutS) → Fin blocks → JBW8 → Wins Unit JRootT (ItF (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq) (QB Lq)
      Dig OutS) (sHK : JBW8 → Fin blocks → ℕ)
    (hkw : ∀ gT k j, gB gT k j = RedGs.gBF Lq hL20 R cfg hdom h64 U hbij hK sJ0 d0 o0 s0 A hR (RedHk.ZhS cfg)
      (sHK j) (RedHk.eIS cfg sJ0) gT k j)
    (hsL : sHK .lk = SBShF.sHL cfg sJ0)
    (gT : Fin blocks → JBW8 → Wins Unit JRootT (ItF (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq) (QB Lq) Dig
      OutS) (k : Fin blocks) =>
  bWRB_wdB_at
    (g := RedGs.gBF Lq hL20 R cfg hdom h64 U hbij hK sJ0 d0 o0 s0 A hR (RedHk.ZhS cfg) (SBShF.sHL cfg sJ0)
        (RedHk.eIS cfg sJ0) gT) (g' := gB gT) k .lk
    (kw_at gB sHK hkw .lk (SBShF.sHL cfg sJ0) hsL gT k)
    (BatWX.hwLk_BJS
        (Lq := Lq) (cfg := cfg) (sJ := sJ0) (decOut := decOutS Lq cfg) (d0 := d0) (o0 := o0) (P := aProj s0 A)
        (U := U) (xJ := SBX.xJB U (FinalCSJ2.tgS cfg) (FinalCSJ.fit64S hL20) (FinalCSJ.fitRS hL20)) (hR := hR)
        (RD := RedPn.rdS (cfg.pubAt sJ0).tags Lq h64) (Rm := SBPo3.RmS U cfg.P₀.stageTag Lq h64)
        (msX := SBFm.msXS U cfg.P₀.stageTag Lq h64) (h64 := h64) (hL2 := RedPn.hL2S hL20) (e2 := RedPn.e2S)
        (hs := hs_of_domS hdom) (hL := hL_of_domS hdom hL20) (hcard := RedGs.hcardS hK) (hbij := hbij)
        (Rw := fun _ => false) (Ks := KsT cfg.key cfg.P₀.blockKey) (hk' := Or.inl rfl)
        (off := offS cfg.P₀.blockKey (cInS cfg) (gOS cfg)) (o := RedGs.oS cfg)
        (Wf := WfS (cInS cfg) (gOS cfg) 7 69 551 (rsLat laterV2)) (hW := SWDry3.hW_S (cInS cfg) (gOS cfg))
        (hW64 := SWDry3.hW64_S (cInS cfg) (gOS cfg)) (Zh := RedHk.ZhS cfg) (sH := SBShF.sHL cfg sJ0) (eI := RedHk.eIS cfg sJ0)
        (c := JRootT.run) (fk := fun k => fOutT o0 k.1)
        (Ap := ApSE2 Lq cfg sJ0 (decOutS Lq cfg) d0 o0 NRS cfg.P₀.blockKey NRS ForestJT.towerDom ForestJT.anchorDom
          ForestJT.planDom s0 A)
        (wIO := BatIo.wIOS cfg sJ0 Lq U (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) (Or.inl rfl)
          (offS cfg.P₀.blockKey (cInS cfg) (gOS cfg)) (RedGs.oS cfg) (WfS (cInS cfg) (gOS cfg) 7 69 551 (rsLat laterV2))
          (SWDry3.hW_S (cInS cfg) (gOS cfg)) (SWDry3.hW64_S (cInS cfg) (gOS cfg)) (RedHk.ZhS cfg) (SBShF.sHL cfg sJ0)
          (RedHk.eIS cfg sJ0) JRootT.run (fun k => fOutT o0 k.1)
          (ApSE2 Lq cfg sJ0 (decOutS Lq cfg) d0 o0 NRS cfg.P₀.blockKey NRS ForestJT.towerDom ForestJT.anchorDom
            ForestJT.planDom s0 A)
          (RedGs.sxS Lq hL20 R cfg hdom h64 U sJ0))
        (gT := gT) (gS := RedGs.gSF Lq hL20 R cfg hdom U hbij sJ0 d0 o0 s0 A nI)
        (hi := SBRg.hiSJ Lq hL20 cfg (hhf_of_pinS cfg.hw hp hL20) sJ0)
        (st := stT cfg.key cfg.domain (hL_of_domS hdom hL20) cfg.P₀.blockKey h64) (hc := rfl) k)


set_option linter.defProp false in
include hp in
/-- **`Sc`'S WINDOW INPUT AT `sHS`** (`BatWX.hwSc_BJS` moved to `gB gT`, kind `.sc` at start `sHS`). A definition whose type is the theorem. -/
noncomputable def hwSc_K :=
  fun (hdom : cfg.domain = ZK60.Lib.SegmentRun.JPrivacy.JDeployedConstsJ.jRunDomainBytes)
    (gB : (Fin blocks → JBW8 → Wins Unit JRootT (ItF (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq) (QB Lq) Dig
      OutS) → Fin blocks → JBW8 → Wins Unit JRootT (ItF (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq) (QB Lq)
      Dig OutS) (sHK : JBW8 → Fin blocks → ℕ)
    (hkw : ∀ gT k j, gB gT k j = RedGs.gBF Lq hL20 R cfg hdom h64 U hbij hK sJ0 d0 o0 s0 A hR (RedHk.ZhS cfg)
      (sHK j) (RedHk.eIS cfg sJ0) gT k j)
    (hsSc : sHK .sc = RedHk.sHS cfg sJ0)
    (gT : Fin blocks → JBW8 → Wins Unit JRootT (ItF (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq) (QB Lq) Dig
      OutS) (k : Fin blocks) =>
  bWRB_wdB_at
    (g := RedGs.gBF Lq hL20 R cfg hdom h64 U hbij hK sJ0 d0 o0 s0 A hR (RedHk.ZhS cfg) (RedHk.sHS cfg sJ0)
        (RedHk.eIS cfg sJ0) gT) (g' := gB gT) k .sc
    (kw_at gB sHK hkw .sc (RedHk.sHS cfg sJ0) hsSc gT k)
    (BatWX.hwSc_BJS
        (Lq := Lq) (cfg := cfg) (sJ := sJ0) (decOut := decOutS Lq cfg) (d0 := d0) (o0 := o0) (P := aProj s0 A)
        (U := U) (xJ := SBX.xJB U (FinalCSJ2.tgS cfg) (FinalCSJ.fit64S hL20) (FinalCSJ.fitRS hL20)) (hR := hR)
        (RD := RedPn.rdS (cfg.pubAt sJ0).tags Lq h64) (Rm := SBPo3.RmS U cfg.P₀.stageTag Lq h64)
        (msX := SBFm.msXS U cfg.P₀.stageTag Lq h64) (h64 := h64) (hL2 := RedPn.hL2S hL20) (e2 := RedPn.e2S)
        (hs := hs_of_domS hdom) (hL := hL_of_domS hdom hL20) (hcard := RedGs.hcardS hK) (hbij := hbij)
        (Rw := fun _ => false) (Ks := KsT cfg.key cfg.P₀.blockKey) (hk' := Or.inl rfl)
        (off := offS cfg.P₀.blockKey (cInS cfg) (gOS cfg)) (o := RedGs.oS cfg)
        (Wf := WfS (cInS cfg) (gOS cfg) 7 69 551 (rsLat laterV2)) (hW := SWDry3.hW_S (cInS cfg) (gOS cfg))
        (hW64 := SWDry3.hW64_S (cInS cfg) (gOS cfg)) (Zh := RedHk.ZhS cfg) (sH := RedHk.sHS cfg sJ0) (eI := RedHk.eIS cfg sJ0)
        (c := JRootT.run) (fk := fun k => fOutT o0 k.1)
        (Ap := ApSE2 Lq cfg sJ0 (decOutS Lq cfg) d0 o0 NRS cfg.P₀.blockKey NRS ForestJT.towerDom ForestJT.anchorDom
          ForestJT.planDom s0 A)
        (wIO := BatIo.wIOS cfg sJ0 Lq U (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) (Or.inl rfl)
          (offS cfg.P₀.blockKey (cInS cfg) (gOS cfg)) (RedGs.oS cfg) (WfS (cInS cfg) (gOS cfg) 7 69 551 (rsLat laterV2))
          (SWDry3.hW_S (cInS cfg) (gOS cfg)) (SWDry3.hW64_S (cInS cfg) (gOS cfg)) (RedHk.ZhS cfg) (RedHk.sHS cfg sJ0)
          (RedHk.eIS cfg sJ0) JRootT.run (fun k => fOutT o0 k.1)
          (ApSE2 Lq cfg sJ0 (decOutS Lq cfg) d0 o0 NRS cfg.P₀.blockKey NRS ForestJT.towerDom ForestJT.anchorDom
            ForestJT.planDom s0 A)
          (RedGs.sxS Lq hL20 R cfg hdom h64 U sJ0))
        (gT := gT) (gS := RedGs.gSF Lq hL20 R cfg hdom U hbij sJ0 d0 o0 s0 A nI)
        (hi := SBRg.hiSJ Lq hL20 cfg (hhf_of_pinS cfg.hw hp hL20) sJ0)
        (st := stT cfg.key cfg.domain (hL_of_domS hdom hL20) cfg.P₀.blockKey h64) (hc := rfl) k)


set_option linter.defProp false in
include hp in
/-- **`Rel`'S WINDOW INPUT AT `sHS`** (`BatWX.hwRel_BJS` moved to `gB gT`, kind `.rel` at start `sHS`). A definition whose type is the theorem. -/
noncomputable def hwRel_K :=
  fun (hdom : cfg.domain = ZK60.Lib.SegmentRun.JPrivacy.JDeployedConstsJ.jRunDomainBytes)
    (gB : (Fin blocks → JBW8 → Wins Unit JRootT (ItF (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq) (QB Lq) Dig
      OutS) → Fin blocks → JBW8 → Wins Unit JRootT (ItF (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq) (QB Lq)
      Dig OutS) (sHK : JBW8 → Fin blocks → ℕ)
    (hkw : ∀ gT k j, gB gT k j = RedGs.gBF Lq hL20 R cfg hdom h64 U hbij hK sJ0 d0 o0 s0 A hR (RedHk.ZhS cfg)
      (sHK j) (RedHk.eIS cfg sJ0) gT k j)
    (hsRel : sHK .rel = RedHk.sHS cfg sJ0)
    (gT : Fin blocks → JBW8 → Wins Unit JRootT (ItF (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq) (QB Lq) Dig
      OutS) (k : Fin blocks) =>
  bURB_wdB_at
    (g := RedGs.gBF Lq hL20 R cfg hdom h64 U hbij hK sJ0 d0 o0 s0 A hR (RedHk.ZhS cfg) (RedHk.sHS cfg sJ0)
        (RedHk.eIS cfg sJ0) gT) (g' := gB gT) k .rel
    (kw_at gB sHK hkw .rel (RedHk.sHS cfg sJ0) hsRel gT k)
    (BatWX.hwRel_BJS
        (Lq := Lq) (cfg := cfg) (sJ := sJ0) (decOut := decOutS Lq cfg) (d0 := d0) (o0 := o0) (P := aProj s0 A)
        (U := U) (xJ := SBX.xJB U (FinalCSJ2.tgS cfg) (FinalCSJ.fit64S hL20) (FinalCSJ.fitRS hL20)) (hR := hR)
        (RD := RedPn.rdS (cfg.pubAt sJ0).tags Lq h64) (Rm := SBPo3.RmS U cfg.P₀.stageTag Lq h64)
        (msX := SBFm.msXS U cfg.P₀.stageTag Lq h64) (h64 := h64) (hL2 := RedPn.hL2S hL20) (e2 := RedPn.e2S)
        (hs := hs_of_domS hdom) (hL := hL_of_domS hdom hL20) (hcard := RedGs.hcardS hK) (hbij := hbij)
        (Rw := fun _ => false) (Ks := KsT cfg.key cfg.P₀.blockKey) (hk' := Or.inl rfl)
        (off := offS cfg.P₀.blockKey (cInS cfg) (gOS cfg)) (o := RedGs.oS cfg)
        (Wf := WfS (cInS cfg) (gOS cfg) 7 69 551 (rsLat laterV2)) (hW := SWDry3.hW_S (cInS cfg) (gOS cfg))
        (hW64 := SWDry3.hW64_S (cInS cfg) (gOS cfg)) (Zh := RedHk.ZhS cfg) (sH := RedHk.sHS cfg sJ0) (eI := RedHk.eIS cfg sJ0)
        (c := JRootT.run) (fk := fun k => fOutT o0 k.1)
        (Ap := ApSE2 Lq cfg sJ0 (decOutS Lq cfg) d0 o0 NRS cfg.P₀.blockKey NRS ForestJT.towerDom ForestJT.anchorDom
          ForestJT.planDom s0 A)
        (wIO := BatIo.wIOS cfg sJ0 Lq U (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) (Or.inl rfl)
          (offS cfg.P₀.blockKey (cInS cfg) (gOS cfg)) (RedGs.oS cfg) (WfS (cInS cfg) (gOS cfg) 7 69 551 (rsLat laterV2))
          (SWDry3.hW_S (cInS cfg) (gOS cfg)) (SWDry3.hW64_S (cInS cfg) (gOS cfg)) (RedHk.ZhS cfg) (RedHk.sHS cfg sJ0)
          (RedHk.eIS cfg sJ0) JRootT.run (fun k => fOutT o0 k.1)
          (ApSE2 Lq cfg sJ0 (decOutS Lq cfg) d0 o0 NRS cfg.P₀.blockKey NRS ForestJT.towerDom ForestJT.anchorDom
            ForestJT.planDom s0 A)
          (RedGs.sxS Lq hL20 R cfg hdom h64 U sJ0))
        (gT := gT) (gS := RedGs.gSF Lq hL20 R cfg hdom U hbij sJ0 d0 o0 s0 A nI)
        (hi := SBRg.hiSJ Lq hL20 cfg (hhf_of_pinS cfg.hw hp hL20) sJ0)
        (st := stT cfg.key cfg.domain (hL_of_domS hdom hL20) cfg.P₀.blockKey h64) (hc := rfl) k)

end Final6

/-- **THE FINAL THEOREM AT SUV OVER A KIND-WISE BLOCK FAMILY, M SIDE SLOT, CENSUS DISCHARGED** (the statement of
`dry7k_badSUV`). -/
theorem soundSUV7k : type_of% @dry7k_badSUV := @dry7k_badSUV

/-! ## Non-vacuity -/

/-- `RedXm`'s (via `RedCm`, module header). -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := RedCm.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := RedCm.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.RedGk
