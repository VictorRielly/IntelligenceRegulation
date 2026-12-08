/-
Profile J v2 (D109), lane J7 instance, ruling (a) on the first-rung S-instance finding, layer D (part 1): **J's first
rung with its log readers generic in the column extractor** (`FirstJ.jfJL` at `BatRX`'s readers) and the reader
lemmas that unfold the bind's data.

`FirstJ.jfJ` is generic in its log readers; v1's instance `jfJL` reads the bind's data through v1's two-query leaf
(`FirstData.datLog` / `uLog`). Here:

* **`jfJLG cxr ..`**: `jfJ` with the bind's data `BatRX.datLogG cxr` at the tables `CfJ coef P wT`, the values `vfJ U P
  wT` and the roots `aRJ` / `hRJ`, U's row `BatRX.uLogG cxr`, the W2 message `gYlog` (as `jfJL`); `P` stays a
  parameter, so S's instance reads S's block parameters;
* **`hdat_forestG`** (`BindWin.hdat_forest` at the generic readers, from `BatRX.hdat_of_rootsG` and the
  extractor-free `BindWin.hroot_forest`);
* **`datLogG_xOfJP`**, **`not_src_xOfJPG`** (`PosRd.datLog_xOfJP` / `not_src_xOfJP` at the generic readers);
* **`hfam_jBG`**, **`hrd_jBG`** (`FirstCtPl.hfam_jB` / `hrd_jB`, the per-message conjunct of `CtFactsR`, at
  `jfJLG`; `FirstCtMsg.hrd_cov` is generic in the first rung and is applied unchanged).

Every statement is word for word its v1 original with `datLog`/`uLog`/`vxLog` replaced by `BatRX`'s generic readers
and the H lane count `nH` added (the generic extractor reads H's columns at `nH` words). No premise carries a
conclusion; no probability bound.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `BatRX`'s (S's extractor returns a logged column; failure control: on
the empty log S's column reads zero past A's lanes), with this module's own fixture: at a statement naming no root the
generic bind data is the log-independent zero table (`datLogG_none`), and naming both roots it reads the log table
(`datLogG_xOfJP`), so the two cases of `datLogG` are both reached.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatRX
import ZK60Formal.Lib.SegmentRun.JTowerSound.FirstCtPl
import ZK60Formal.Lib.SegmentRun.JTowerSound.PosRd
import ZK60Formal.Lib.SegmentRun.JTowerSound.BindWin
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.BatRJ

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.J.Blk ZK60.J.Run
open ZK60.Circuit (GF gP)
open ZK60.B6b.TowerExec (Role Shp keyBytes absLbl)
open ZK60.Lib.SegmentRun.JTower
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (ChainEncF Wins runF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF forestJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Base (BlkInst4)
open ZK60.Lib.SegmentRun.JTowerSound.LaterKWin (toTFK)
open ZK60.Lib.SegmentRun.JTowerSound.FirstJ (jfJ)
open ZK60.Lib.SegmentRun.JTowerSound.FirstCtRd (ctMsg absAtR)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SharpFS (NoCollL)
open ZK60.Lib.SegmentRun.JTowerSound.FirstCtSub (stM cutL)
open ZK60.Lib.SegmentRun.JTowerSound.FirstCtOrd (guessTgtJ)
open ZK60.Lib.SegmentRun.JTowerSound.FirstCtMsg (hrd_cov)
open ZK60.Lib.SegmentRun.JTowerSound.FirstCtPl (hqr_chs)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWExt (ColEx)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatRX (datLogG uLogG vxLogG uxLogG hdat_of_rootsG)

/-! ## 1. The first rung at the generic readers -/

section Inst

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
variable {L : ℕ} (cxr : Role → ColEx L)
variable (s : Shp) (hn : 0 < s.width) (hnQ : s.checks ≤ idxCnt s.checks s.checks * 4)
  (mw e kr B wT : ℕ) (W : UInt64 → ℕ) (a₁ a₂ : ℕ) (kk : Option Dig) (xOf : List (TItem × Dig) → SxJ)

/-- **J's first rung at the generic log readers** (`FirstJ.jfJL` at `BatRX.datLogG cxr` / `uLogG cxr`). -/
noncomputable def jfJLG {γ : Type} (A : OC (QB L) Dig γ) (absOf : QB L → Option Dig) (nA nH dA dH : ℕ)
    (pos : Fin (2 ^ s.codeLog) → ℕ) (rows : ℕ)
    (coef : Cm → Block.ZClaim → (Fin kr → Bool) → Fin (s.width + s.pads) → K) (P : BlockParams)
    (xW2 : List (QB L × Dig) → Dig → ℕ → K) :
    JFirst K (Fin (s.width + s.pads)) ℕ (Fin wT) (List UInt8) (List UInt8) SxJ (QB L) :=
  jfJ U hbij s hn hnQ mw e kr B wT W a₁ a₂ kk xOf
    (datLogG cxr A absOf nA nH dA dH pos rows (CfJ coef P wT) (vfJ U P wT) aRJ hRJ)
    (uLogG cxr A absOf U nA nH dA dH pos rows aRJ hRJ)
    (fun Pl => ZK60.B6b.gYlog (absLbl (ascii "b6b-bind-w2-before-old-positions")) digOf? xW2 (proverLog A Pl))

end Inst

/-! ## 2. The bind's data frozen on a forest root's family -/

section Forest

variable (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] (L : ℕ)
  {ι : Type} (st : ι → QB L) (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none)
  (off : Option Dig → UInt64) (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
  (hL : (startMsg domain).length ≤ L) (cxr : Role → ColEx L)

/-- **The generic bind data and U's row are frozen on a forest root's family** (`BindWin.hdat_forest` at
`BatRX`'s readers). -/
theorem hdat_forestG {K μ Qc Sx : Type} [Field K] [Algebra GF K] [Fintype μ] [Fintype Qc] {kr h : ℕ} {γ : Type}
    (A : OC (QB L) Dig γ) (U : K) (nA nH dA dH : ℕ) (pos : Fin (2 ^ h) → ℕ) (rows : ℕ)
    (Cf : Sx → Qc → (Fin kr → Bool) → μ → K) (vf : Sx → Qc → K) (aR hR : Sx → Option Dig)
    (S : Steps (ItF R Ks L)) (s a₁ : ℕ) (hsa : s ≤ a₁) (c : ι) (xOf₁ : List (TItem × Dig) → Sx)
    (labA labH : List UInt8)
    (haR : ∀ hdr a, aR (xOf₁ hdr) = some a → ∃ d, (TItem.absorb (keyBytes key ++ labA) a.toList, d) ∈ hdr.take s)
    (hhR : ∀ hdr r, hR (xOf₁ hdr) = some r → ∃ d, (TItem.absorb (keyBytes key ++ labH) r.toList, d) ∈ hdr.take s) :
    JFamEq ((forestJ R Ks L st hinj hst).toEnc c) (toTFK R Ks L off) S s (fun P Lr =>
      (datLogG cxr A (absDigC (chainEncB key domain hs L hL)) nA nH dA dH pos rows Cf vf aR hR P (xOf₁ (Lr.take a₁)),
        uLogG cxr A (absDigC (chainEncB key domain hs L hL)) U nA nH dA dH pos rows aR hR P (xOf₁ (Lr.take a₁)))) :=
  hdat_of_rootsG cxr A _ U nA nH dA dH pos rows Cf vf aR hR _ (toTFK R Ks L off) S s a₁ xOf₁
    (ZK60.Lib.SegmentRun.JTowerSound.BindWin.hroot_forest R Ks L st hinj hst off key domain hs hL S s a₁ hsa c xOf₁
      aR hR labA labH haR hhR)

end Forest

/-! ## 3. The statement reader with positional roots -/

section Reader

variable {K : Type} [Field K] [Algebra GF K] {μ : Type} [Fintype μ] {kr : ℕ}
variable {L : ℕ} (cxr : Role → ColEx L)

/-- The generic bind data at `xOfJP` with both roots named (`PosRd.datLog_xOfJP` at `BatRX.datLogG`). -/
theorem datLogG_xOfJP {h : ℕ} {γ : Type} (A : OC (QB L) Dig γ) (absOf : QB L → Option Dig) (nA nH dA dH : ℕ)
    (pos : Fin (2 ^ h) → ℕ) (rows : ℕ) (coef : Cm → Block.ZClaim → (Fin kr → Bool) → μ → K) (U : K)
    (P : BlockParams) (wT : ℕ) (key : Option Dig) (labA labH : List UInt8) (iA iH : ℕ)
    (cl : List (TItem × Dig) → Acc) (Plog : List (QB L × Dig)) (hdr : List (TItem × Dig)) (a r : Dig)
    (ha : posRoot key labA iA hdr = some a) (hh : posRoot key labH iH hdr = some r) :
    datLogG cxr A absOf nA nH dA dH pos rows (CfJ coef P wT) (vfJ U P wT) aRJ hRJ Plog
        (xOfJP key labA labH iA iH cl hdr)
      = ⟨padC (towerC coef P (cl hdr)) wT, padV (towerV U P (cl hdr)) wT,
          vxLogG cxr A absOf nA nH dA dH pos kr rows Plog a r⟩ := by
  unfold datLogG
  simp only [aRJ, hRJ, xOfJP, ha, hh]
  rfl

/-- The generic bind data at a statement naming no A root is the log-independent zero table. -/
theorem datLogG_none {Sx Qc : Type} [Fintype Qc] {h : ℕ} {γ : Type} (A : OC (QB L) Dig γ)
    (absOf : QB L → Option Dig) (nA nH dA dH : ℕ) (pos : Fin (2 ^ h) → ℕ) (rows : ℕ)
    (Cf : Sx → Qc → (Fin kr → Bool) → μ → K) (vf : Sx → Qc → K) (aR hR : Sx → Option Dig) (P : List (QB L × Dig))
    (x : Sx) (hx : aR x = none) :
    datLogG cxr A absOf nA nH dA dH pos rows Cf vf aR hR P x = ⟨Cf x, vf x, fun _ _ => 0⟩ := by
  unfold datLogG
  rw [hx]

/-- **The statement conjunct at `xOfJP`** at the generic readers (`PosRd.not_src_xOfJP`). -/
theorem not_src_xOfJPG {h : ℕ} {γ : Type} (A : OC (QB L) Dig γ) (absOf : QB L → Option Dig) (nA nH dA dH : ℕ)
    (pos : Fin (2 ^ h) → ℕ) (rows : ℕ) (coef : Cm → Block.ZClaim → (Fin kr → Bool) → μ → K) (U : K)
    (P : BlockParams) (wT : ℕ) (key : Option Dig) (labA labH : List UInt8) (iA iH : ℕ)
    (cl : List (TItem × Dig) → Acc) (Plog : List (QB L × Dig)) (hdr : List (TItem × Dig)) (a r : Dig)
    (ha : posRoot key labA iA hdr = some a) (hh : posRoot key labH iH hdr = some r)
    (enc : (μ → K) →ₗ[K] (Fin (2 ^ h) → K)) (e : ℕ) (acc : Acc) (V : (Fin kr → Bool) → Fin (2 ^ h) → K)
    (hacc : cl hdr = acc) (hV : vxLogG cxr A absOf nA nH dA dH pos kr rows Plog a r = V)
    (hn : (towerClaims P acc).length ≤ wT)
    (hsrc : ¬ ZK60.B6b.FirstSrcGood enc e (towerC coef P acc) (towerV U P acc) V) :
    ¬ ZK60.B6b.FirstSrcGood enc e
      (datLogG cxr A absOf nA nH dA dH pos rows (CfJ coef P wT) (vfJ U P wT) aRJ hRJ Plog
        (xOfJP key labA labH iA iH cl hdr)).C
      (datLogG cxr A absOf nA nH dA dH pos rows (CfJ coef P wT) (vfJ U P wT) aRJ hRJ Plog
        (xOfJP key labA labH iA iH cl hdr)).v
      (datLogG cxr A absOf nA nH dA dH pos rows (CfJ coef P wT) (vfJ U P wT) aRJ hRJ Plog
        (xOfJP key labA labH iA iH cl hdr)).V := by
  rw [datLogG_xOfJP cxr A absOf nA nH dA dH pos rows coef U P wT key labA labH iA iH cl Plog hdr a r ha hh]
  dsimp only
  rw [hacc, hV]
  exact not_pad_of_not enc e _ _ V wT hn hsrc

end Reader

/-! ## 4. `CtFactsR`' per-message conjunct at the generic first rung -/

section Fam

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
variable (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] {L : ℕ}
  {ι : Type} (st : ι → QB L) (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none)
variable (cxr : Role → ColEx L)
variable (sh : Shp) (hn : 0 < sh.width) (hnQ : sh.checks ≤ idxCnt sh.checks sh.checks * 4)
  (mw e kr B wT : ℕ) (Wf : UInt64 → ℕ) (hW : ∀ k, 0 < Wf k) (hW64 : ∀ k, Wf k ≤ 2 ^ 64) (a₁ a₂ : ℕ)
  (kk : Option Dig)
variable {S : ZK60.Block.BlockShape} {Ct Cw Cg Cj Cd Cf : Type} {SrcC FP : Type}
  {Lay : ZK60.Layout.W16Layout S Ct Cw Cg Cj Cd Cf}
variable (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
  (hL : (startMsg domain).length ≤ L) (off : Option Dig → UInt64)
variable (bi : BlkInst4 K L SrcC FP S Lay) (pr : JMProf bi.jp) (nA nH dA dH : ℕ) (pos : Fin (2 ^ sh.codeLog) → ℕ)
  (rows : ℕ) (coef : Cm → Block.ZClaim → (Fin kr → Bool) → Fin (sh.width + sh.pads) → K) (Pb : BlockParams)
  (xW2 : List (QB L × Dig) → Dig → ℕ → K)

/-- J's first rung on the block's log with J's positional statement reader, at the generic readers and block
parameters `Pb` (`FirstCtSt`'s instance at `BatRX`'s readers). -/
local notation "jB" => jfJLG U hbij cxr sh hn hnQ mw e kr B wT Wf a₁ a₂ kk
  (xOfJP key labA labH bi.hdrLen (bi.hdrLen + 10) (clJC (L := L) pr key domain off bi.hdrLen)) bi.A
  (absDigC (chainEncB key domain hs L hL)) nA nH dA dH pos rows coef Pb xW2

/-- **`hrd_cov`'s `hfam` at the generic first rung** (`FirstCtPl.hfam_jB` at `jfJLG`). -/
theorem hfam_jBG (s : ℕ) (hsa : s ≤ a₁) (hiA : bi.hdrLen < s) (hiH : bi.hdrLen + 10 < s) (c : ι) :
    JFamEq ((forestJ R Ks L st hinj hst).toEnc c) (toTFK R Ks L off) (stepsF R Ks L off Wf hW hW64) s
      (fun P Lr => ((jB).datB P ((jB).xOf₁ (Lr.take (jB).a₁)), (jB).uB P ((jB).xOf₁ (Lr.take (jB).a₁)))) :=
  hdat_forestG R Ks L st hinj hst off key domain hs hL cxr bi.A U nA nH dA dH pos rows (CfJ coef Pb wT)
    (vfJ U Pb wT) aRJ hRJ (stepsF R Ks L off Wf hW hW64) s a₁ hsa c
    (xOfJP key labA labH bi.hdrLen (bi.hdrLen + 10) (clJC (L := L) pr key domain off bi.hdrLen)) labA labH
    (haR_xOfJP key labA labH _ _ s _ hiA) (hhR_xOfJP key labA labH _ _ s _ hiH)

local notation "Rn" => runF (forestJ R Ks L st hinj hst) (stepsF R Ks L off Wf hW hW64)
local notation "Ef" => ChainEncF.toEnc (forestJ R Ks L st hinj hst)
local notation "Sj" => stepsF R Ks L off Wf hW hW64

/-- **`CtFactsR`' per-message conjunct at the generic first rung** (`FirstCtPl.hrd_jB` at `jfJLG`). -/
theorem hrd_jBG {W α : Type} (Wd : Wins W ι (ItF R Ks L) (QB L) Dig α) (w wB : W) (Ar : OC (QB L) Dig α)
    (chs : α → List (ι × List (ItF R Ks L))) (G : QB L → Dig) (iP iA f aT : ℕ) (lbl : List UInt8)
    (hng : ¬ FreshHitQ (guessTgtJ R Ks st hinj hst) (((Rn) Ar chs).runLog G).2)
    (hnc : NoCollL (((Rn) Ar chs).runLog G).2)
    (hwin : ∃ hd, (Wd.root wB, hd) ∈ chs (Ar.run G) ∧ Wd.heads wB (Ar.run G) <+: hd)
    (s : ℕ) (hsa : s ≤ a₁) (hiA : bi.hdrLen < s) (hiH : bi.hdrLen + 10 < s)
    (hl : s ≤ ((Wd.heads wB (Ar.run G)).flatMap (Sj).items).length)
    (hfr : ((Wd.heads wB (Ar.run G)).flatMap (Sj).items).length + 1 ≤ f)
    (hpl : ∀ m, ctMsg lbl ((((Ef (Wd.root w)).chainFrom G []
        ((Wd.heads w (Ar.run G)).flatMap (Sj).items)).map (toTE (toTFK R Ks L off))).take aT) = some m →
      ∃ (cp ca : ι) (τp τa : List (ItF R Ks L × Dig)) (qsp qsa : List (QB L)),
        (Ef cp).Chain G τp qsp
        ∧ (Ef ca).Chain G τa qsa
        ∧ (∀ y ∈ qsp, y ∈ (((Rn) Ar chs).runLog G).2.map Prod.fst)
        ∧ (∀ y ∈ qsa, y ∈ (((Rn) Ar chs).runLog G).2.map Prod.fst)
        ∧ absAtR (τp.map (toTE (toTFK R Ks L off))) iP = some ((Ef ca).lastD G τa)
        ∧ absAtR (τa.map (toTE (toTFK R Ks L off))) iA
          = some ((Ef (Wd.root wB)).lastD G ((Ef (Wd.root wB)).chainFrom G []
            ((Wd.heads wB (Ar.run G)).flatMap (Sj).items)))
        ∧ digOf? m = some ((Ef cp).lastD G τp)
        ∧ τp.length + 1 ≤ f ∧ τa.length + 1 ≤ f) :
    ∀ m, ctMsg lbl ((((Ef (Wd.root w)).chainFrom G []
        ((Wd.heads w (Ar.run G)).flatMap (Sj).items)).map (toTE (toTFK R Ks L off))).take aT) = some m →
      stM (jB) R Ks off st hinj hst ((Rn) Ar chs) iP iA f lbl (((Rn) Ar chs).runLog G).2 m
        = (jB).childX (((Ef (Wd.root wB)).chainFrom G []
          ((Wd.heads wB (Ar.run G)).flatMap (Sj).items)).map (toTE (toTFK R Ks L off)))
      ∧ (jB).datB (cutL ((Rn) Ar chs) lbl (((Rn) Ar chs).runLog G).2 m)
          ((jB).xOf₁ ((((Ef (Wd.root wB)).chainFrom G []
            ((Wd.heads wB (Ar.run G)).flatMap (Sj).items)).map (toTE (toTFK R Ks L off))).take (jB).a₁))
        = (jB).datB (((Rn) Ar chs).runLog G).2
          ((jB).xOf₁ ((((Ef (Wd.root wB)).chainFrom G []
            ((Wd.heads wB (Ar.run G)).flatMap (Sj).items)).map (toTE (toTFK R Ks L off))).take (jB).a₁)) := by
  obtain ⟨hd, hmem, hpre⟩ := hwin
  exact hrd_cov R Ks off st hinj hst (jB) Wf hW hW64 Wd w wB Ar chs G iP iA f aT lbl hng hnc
    (hqr_chs (forestJ R Ks L st hinj hst) (Sj) Ar chs G (Wd.root wB) _ hd hmem hpre) (Sj) s
    (hfam_jBG U hbij R Ks st hinj hst cxr sh hn hnQ mw e kr B wT Wf hW hW64 a₁ a₂ kk key domain hs hL off bi pr
      nA nH dA dH pos rows coef Pb xW2 s hsa hiA hiH (Wd.root wB)) hl hfr hpl

end Fam

/-! ## Non-vacuity -/

section NonVac

/-- **Both cases of `datLogG` are reached**: at the statement `(none, none, acc)` the generic bind data is the zero
table, whatever the log. -/
theorem nv_none {L : ℕ} (cxr : Role → ColEx L) (A : OC (QB L) Dig Unit) (absOf : QB L → Option Dig)
    (Cf : SxJ → Unit → (Fin 0 → Bool) → Fin 1 → GF) (vf : SxJ → Unit → GF) (P : List (QB L × Dig)) (acc : Acc) :
    datLogG (h := 0) cxr A absOf 1 1 0 0 (fun _ => 0) 1 Cf vf aRJ hRJ P (none, none, acc)
      = ⟨Cf (none, none, acc), vf (none, none, acc), fun _ _ => 0⟩ :=
  datLogG_none cxr A absOf 1 1 0 0 (fun _ => 0) 1 Cf vf aRJ hRJ P _ rfl

/-- The component's non-vacuity (gate convention): `BatRX`'s (S's extractor returns a logged column; failure
control: on the empty log S's column reads zero past A's lanes), and this module's `datLogG_none` (a statement naming
no root gives the log-independent zero table) through `nv_none`. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ZK60.Lib.SegmentRun.JRunSoundClosure.BatRX.nonVacuitySpec.Fixture
  premises x := ZK60.Lib.SegmentRun.JRunSoundClosure.BatRX.nonVacuitySpec.premises x
  honestAccepts x := ZK60.Lib.SegmentRun.JRunSoundClosure.BatRX.nonVacuitySpec.honestAccepts x
    ∧ ∀ (cxr : Role → ColEx 64) (P : List (QB 64 × Dig)) (acc : Acc),
      datLogG (K := GF) (μ := Fin 1) (Qc := Unit) (kr := 0) (h := 0) cxr (OC.ret ()) (fun _ => none) 1 1 0 0
          (fun _ => 0) 1 (fun _ _ _ _ => (0 : GF)) (fun _ _ => (0 : GF)) aRJ hRJ P (none, none, acc)
        = ⟨fun _ _ _ => 0, fun _ => 0, fun _ _ => 0⟩

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := by
  obtain ⟨x, h1, h2⟩ := ZK60.Lib.SegmentRun.JRunSoundClosure.BatRX.nonVacuity
  exact ⟨x, h1, h2, fun cxr P acc => nv_none cxr (OC.ret ()) (fun _ => none) _ _ P acc⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.BatRJ
