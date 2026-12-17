/-
D108, the S bundle's window system (the J7 instance lane), work item 1 (part): **S's tower windows `gT`** (the
`.first` window on the tower root and the `.bind` window on the run root, each the two-start keyed one-window family
`WdTwJ.wK2` at the first rung's schedules) and **`hwT` / `hwB` of `BatSS.hcFirst_fldSGS` at the bundle's block
family**.

* **`gTS J ..`** (generic in the first rung `J`): `.first := wK2 cT kT off Wf (csT J .. A ..) (skT J ..) εmax sHd sEnt
  hdw` (`FirstCtSub.csT`: the head rounds and the BAT round on the tower chain, `A` the run whose log the child
  transcript reads); `.bind := wK2 c key off Wf (bindCs J) [⟨a₁, J.R₁, J.errB⟩] εB sHdB (a₁ - 1) hdB`; `.later := wL`
  (the later-rungs window, given), the run-root kinds unused (`BatMS.gRunSM` reads only the three tower kinds);
* **`hwT_gTS`**, **`hwB_gTS`** (generic): block `k`'s `.first` / `.bind` window of `WdAsmJ.wdJT gS g` is
  `IsLWinK2` at exactly `hcFirst_fldSGS`'s schedule, skeleton, cap, head counts and heads whenever `g k` reads `gTS`
  on the tower kinds (`BatSZ.hwK2_wdJT`);
* **`hwT_BJS`**, **`hwB_BJS`**: the same at S's block family `BatWX.gBJSS .. (gT := fun k => gTS (J k) ..)` (the
  tower kinds of `gBJSS` are `gT`'s by definition); with the tower root `ForestJT.JRootT.tower` at `stS`
  (`(some kOS, towerDom)`) and the run root at `(cfg.key, cfg.domain)` the root equations are `rfl`.

Named premises (none carrying a conclusion): the root equations `hcT`, `hc` (met by `rfl` at `BatWX.stS`). No
probability bound; the constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `BatWX`'s (the start map at the deployed keys is injective; failure
control: a run key equal to `K_open` at the plan's domain collides).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatWX
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatSZ
import ZK60Formal.Lib.SegmentRun.JTowerSound.FirstCtSub
import ZK60Formal.Lib.SegmentRun.JTowerSound.BindWin
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.BatTwS

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.ProtocolClassify
open ZK60.J ZK60.J.Blk ZK60.J.Run
open ZK60.Lib ZK60.Lib.SegmentRun ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JTowerSound
open ZK60.Circuit (gP GF)
open ZK60.B6b.TowerExec (BlockSrc)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.RunShape.ShieldU1 (ShieldU1Run)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.InstalledReceiptLaw (JFrames)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.D4R (JcRD)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (Wins)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinCs
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBind (JBW8 JWin5)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBStW (JStW4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WdAsmJ (wdJT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WdTwJ (wK2)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatSZ (hwK2_wdJT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatWX (gBJSS)
open ZK60.Lib.SegmentRun.JTower (JFirst)
open ZK60.Lib.SegmentRun.JTowerSound.FirstCtSub (csT skT)
open ZK60.Lib.SegmentRun.JTowerSound.BindWin (bindCs)
open ZK60.Lib.SegmentRun.JTowerSound.LaterKWin2 (IsLWinK2)
open scoped ENNReal

/-! ## 1. The tower windows, generic in the first rung -/

section Gen

variable {F μ ν Qc M₁ M₂ Sx : Type} [Field F] [Fintype F] [DecidableEq F] [Fintype μ] [Fintype Qc] {L : ℕ}
  (J : JFirst F μ ν Qc M₁ M₂ Sx (QB L))
  (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] (off : Option Dig → UInt64)
  {ι : Type} (st : ι → QB L) (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none)
  {γ : Type} (A : OC (QB L) Dig γ) (iP iA f : ℕ) (lbl : List UInt8) (aT a₃ : ℕ) (labB : List UInt8)
  (Wf : UInt64 → ℕ) {α : Type} (cT c : ι) (kT key : Option Dig) (εmax εB : ℝ≥0∞) (sHd sEnt sHdB a₁ : ℕ)
  (hdw hdB : α → List (ItF R Ks L)) (wL : Wins Unit ι (ItF R Ks L) (QB L) Dig α)

/-- **The tower windows at a first rung `J`**: the `.first` window on `cT` (the first rung's head and BAT rounds), the
`.bind` window on `c` (the bind alone), the `.later` window `wL`. -/
noncomputable def gTS : JBW8 → Wins Unit ι (ItF R Ks L) (QB L) Dig α
  | .first => wK2 cT kT off Wf (csT J R Ks off st hinj hst A iP iA f lbl aT a₃ labB) (skT J aT a₃ labB) εmax sHd sEnt
      hdw
  | .bind => wK2 c key off Wf (bindCs J) [⟨a₁, J.R₁, J.errB⟩] εB sHdB (a₁ - 1) hdB
  | _ => wL

theorem gTS_first : gTS J R Ks off st hinj hst A iP iA f lbl aT a₃ labB Wf cT c kT key εmax εB sHd sEnt sHdB a₁ hdw hdB
    wL .first = wK2 cT kT off Wf (csT J R Ks off st hinj hst A iP iA f lbl aT a₃ labB) (skT J aT a₃ labB) εmax sHd
      sEnt hdw := rfl

theorem gTS_bind : gTS J R Ks off st hinj hst A iP iA f lbl aT a₃ labB Wf cT c kT key εmax εB sHd sEnt sHdB a₁ hdw hdB
    wL .bind = wK2 c key off Wf (bindCs J) [⟨a₁, J.R₁, J.errB⟩] εB sHdB (a₁ - 1) hdB := rfl

theorem gTS_later : gTS J R Ks off st hinj hst A iP iA f lbl aT a₃ labB Wf cT c kT key εmax εB sHd sEnt sHdB a₁ hdw
    hdB wL .later = wL := rfl

/-- **`hwT`**: block `k`'s `.first` window of `wdJT gS g` is the first rung's two-start keyed window on `cT` when
`g k .first` is `gTS`'s. -/
theorem hwT_gTS (domT : List UInt8) (hLT : (startMsg domT).length ≤ L) (hcT : st cT = (kT, ⟨startMsg domT, hLT⟩))
    (gS : JStW4 → Wins Unit ι (ItF R Ks L) (QB L) Dig α) (g : Fin blocks → JBW8 → Wins Unit ι (ItF R Ks L) (QB L) Dig α)
    (k : Fin blocks)
    (hg : g k .first = gTS J R Ks off st hinj hst A iP iA f lbl aT a₃ labB Wf cT c kT key εmax εB sHd sEnt sHdB a₁ hdw
      hdB wL .first) :
    IsLWinK2 R Ks st kT domT hLT off Wf (csT J R Ks off st hinj hst A iP iA f lbl aT a₃ labB) (skT J aT a₃ labB) εmax
      sHd sEnt (wdJT gS g) hdw (.inr (k, .first)) :=
  hwK2_wdJT st kT domT hLT off Wf _ _ εmax sHd sEnt hdw gS g k .first cT hg hcT

/-- **`hwB`**: block `k`'s `.bind` window of `wdJT gS g` is the bind's two-start keyed window on `c` when `g k .bind`
is `gTS`'s. -/
theorem hwB_gTS (domain : List UInt8) (hL : (startMsg domain).length ≤ L) (hc : st c = (key, ⟨startMsg domain, hL⟩))
    (gS : JStW4 → Wins Unit ι (ItF R Ks L) (QB L) Dig α) (g : Fin blocks → JBW8 → Wins Unit ι (ItF R Ks L) (QB L) Dig α)
    (k : Fin blocks)
    (hg : g k .bind = gTS J R Ks off st hinj hst A iP iA f lbl aT a₃ labB Wf cT c kT key εmax εB sHd sEnt sHdB a₁ hdw
      hdB wL .bind) :
    IsLWinK2 R Ks st key domain hL off Wf (bindCs J) [⟨a₁, J.R₁, J.errB⟩] εB sHdB (a₁ - 1) (wdJT gS g) hdB
      (.inr (k, .bind)) :=
  hwK2_wdJT st key domain hL off Wf _ _ εB sHdB (a₁ - 1) hdB gS g k .bind c hg hc

end Gen

/-! ## 2. At S's block family -/

section AtS

variable {Hdr PB Θ : Type} (Lq : ℕ) {R : ClassifyRunPublicP shieldS0}
  (cfg : JDeployedConfigS Hdr PB Θ R) (sJ : ClsStmt Hdr)
  (decOut : ClsStmt Hdr → List UInt8 → Dig → Dig → OC (QB Lq) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
  (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut) (P : OC (QB Lq) Dig (ClsStmt Hdr × JFrames))
  {K : Type} [Field K] [Algebra GF K] [Fintype K] [DecidableEq K] (U : K)
  (xJ : List (QB Lq × Dig) → Option (List UInt8) → ℕ → K)
  {kr : ℕ} {μr ιr : Type} [Fintype μr] [DecidableEq μr] [Fintype ιr]
  (hR : ShieldU1Run R) (RD : JcRD Lq kr μr ιr)
  (Rm : ℕ → Cuts3 Lq → RootsO → ℕ → ℕ → K)
  (msX : ℕ → Cuts3 Lq → RootsO → List (ℕ × List Fp2) → K)
  (h64 : 64 ≤ Lq) (hL2 : 32 + 8 * laterV2.w2.lanes ≤ Lq) (e2 : ℕ)
  (hs : decodeLink (startMsg cfg.domain) = none) (hL : (startMsg cfg.domain).length ≤ Lq)
  (hcard : 78 < Fintype.card K)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
  (Rw : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] (hk' : Ks cfg.key)
  (off : Option Dig → UInt64) (o : Fin blocks → UInt64) (Wf : UInt64 → ℕ)
  (hW : ∀ k, 0 < Wf k) (hW64 : ∀ k, Wf k ≤ 2 ^ 64) (Zh : Fin blocks → JOut → List Link.Stp) (sH eI : Fin blocks → ℕ)
  {ι α : Type} (c : ι) (fk : Fin blocks → α → JOut) (Ap : OC (QB Lq) Dig α)
  (wIO : Fin blocks → Wins Unit ι (ItF Rw Ks Lq) (QB Lq) Dig α)
  (gS : JStW4 → Wins Unit ι (ItF Rw Ks Lq) (QB Lq) Dig α)
  (st : ι → QB Lq) (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none)
  {F μ ν Qc M₁ M₂ Sx : Type} [Field F] [Fintype F] [DecidableEq F] [Fintype μ] [Fintype Qc]
  (J : Fin blocks → JFirst F μ ν Qc M₁ M₂ Sx (QB Lq))
  {γ : Type} (A : OC (QB Lq) Dig γ) (iP iA f : ℕ) (lbl : List UInt8) (aT a₃ : ℕ) (labB : List UInt8)
  (cT : ι) (kT : Option Dig) (εmax εB : ℝ≥0∞) (sHd sEnt sHdB a₁ : ℕ)
  (hdw hdB : Fin blocks → α → List (ItF Rw Ks Lq)) (wL : Fin blocks → Wins Unit ι (ItF Rw Ks Lq) (QB Lq) Dig α)

/-- S's tower windows per block (`gTS` at block `k`'s first rung, heads and later window). -/
noncomputable abbrev gTSk (k : Fin blocks) : JBW8 → Wins Unit ι (ItF Rw Ks Lq) (QB Lq) Dig α :=
  gTS (J k) Rw Ks off st hinj hst A iP iA f lbl aT a₃ labB Wf cT c kT cfg.key εmax εB sHd sEnt sHdB a₁ (hdw k)
    (hdB k) (wL k)

/-- **`hcFirst_fldSGS`'s `hwT` at S's block family** (tower kinds from `gTSk`). -/
theorem hwT_BJS (domT : List UInt8) (hLT : (startMsg domT).length ≤ Lq) (hcT : st cT = (kT, ⟨startMsg domT, hLT⟩))
    (k : Fin blocks) :
    IsLWinK2 Rw Ks st kT domT hLT off Wf (csT (J k) Rw Ks off st hinj hst A iP iA f lbl aT a₃ labB)
      (skT (J k) aT a₃ labB) εmax sHd sEnt
      (wdJT gS (gBJSS Lq cfg sJ decOut d0 o0 P U xJ hR RD Rm msX h64 hL2 e2 hs hL hcard hbij Rw Ks hk' off o Wf hW
        hW64 Zh sH eI c fk Ap wIO
        (gTSk Lq cfg Rw Ks off Wf c st hinj hst J A iP iA f lbl aT a₃ labB cT kT εmax εB sHd sEnt sHdB a₁ hdw hdB wL)))
      (hdw k) (.inr (k, .first)) :=
  hwT_gTS (J k) Rw Ks off st hinj hst A iP iA f lbl aT a₃ labB Wf cT c kT cfg.key εmax εB sHd sEnt sHdB a₁ (hdw k)
    (hdB k) (wL k) domT hLT hcT gS _ k rfl

/-- **`hcFirst_fldSGS`'s `hwB` at S's block family** (the bind on the run root `c`, under the run key). -/
theorem hwB_BJS (hc : st c = (cfg.key, ⟨startMsg cfg.domain, hL⟩)) (k : Fin blocks) :
    IsLWinK2 Rw Ks st cfg.key cfg.domain hL off Wf (bindCs (J k)) [⟨a₁, (J k).R₁, (J k).errB⟩] εB sHdB (a₁ - 1)
      (wdJT gS (gBJSS Lq cfg sJ decOut d0 o0 P U xJ hR RD Rm msX h64 hL2 e2 hs hL hcard hbij Rw Ks hk' off o Wf hW
        hW64 Zh sH eI c fk Ap wIO
        (gTSk Lq cfg Rw Ks off Wf c st hinj hst J A iP iA f lbl aT a₃ labB cT kT εmax εB sHd sEnt sHdB a₁ hdw hdB wL)))
      (hdB k) (.inr (k, .bind)) :=
  hwB_gTS (J k) Rw Ks off st hinj hst A iP iA f lbl aT a₃ labB Wf cT c kT cfg.key εmax εB sHd sEnt sHdB a₁ (hdw k)
    (hdB k) (wL k) cfg.domain hL hc gS _ k rfl

end AtS

/-! ## Non-vacuity -/

/-- `BatWX`'s (module header). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := BatWX.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := BatWX.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.BatTwS
