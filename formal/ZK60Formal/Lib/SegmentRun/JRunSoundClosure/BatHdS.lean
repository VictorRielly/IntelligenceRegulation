/-
D108, the S bundle's window system (the J7 instance lane), work item 1: **the first rung at every block of S
(`J k := jI`), the `.first` window's heads (`RungGJ.rungHdG`), the `.bind` window's heads (`BatSZ.hdBS` at
`BatGd.consts_S`'s constants), all PER BLOCK**, and `hcFirst_fldSGS`'s `hwT` / `hwB` / `hshT` / `hshB` at them.

The bind window's constants depend on the block (`consts_S`: `sHdB + 265·k = aM + 8`, `a₁ = aM + 119` with
`aM = hdrLenS k + 16 + |shape|`, `hdrLenS k = 614 + 1553·k`), and so does the first rung (`jfJLG` reads `a₁`, `a₂`, the
block's `JSegP` with its counter `cntBS k`, the block's header length and prover). `BatTwS.gTSk` takes one `a₁` and
one `sHdB` for all blocks, so it cannot carry S; here:

* **`hdwF`** (the `.first` heads: `rungHdG` on block `k`'s tower record under `some kO`, `sHd = sEnt = 1`, head count
  `mH`, cap `nH`, the gate's `Jp nB lo hi o0`), **`hshT_F`** (`HpfxTJ.rungHdG_shape`);
* **`opBk k`** (block `k`'s per-block operations in the pass output), **`hdBF`** (the `.bind` heads: `hdBS` at
  `opBk k` and the block's `sHdB k`, `eB k`, `nBd k`), **`hshB_F`** (`BatSZ.hdBS_shape`, at `a₁ k - 1 = eB k`);
* S's numbers: **`aMS`**, **`aMS_eq`** (`prMS`'s `aM`), **`a₁S`**, **`a₂S`** (`n1J + 1`), **`eBS`**, **`nBdS`**,
  **`sHdBS`**, **`constsS`** (all of `BatGd.bindHdZ_SA`'s constant premises `hsHd`, `he`, `hn`, `ha₁` at once, and
  `a₁S k - 1 = eBS k`), the gate's `loGS`, `hiGS`; the first window's `aTS = 10`, `a₃S P = 9 + n2J + wB` (`n2J` is the
  constant `3 + 2·G.k + 1 + m2`, `RDRn.n2J_of_shape`), `mHS P = 16 + 2·G.k + wB` (`WinSWf.hm_S`);
* **`jIk k`**: `BatSS`'s first rung `jI` at block `k`'s `JSegP` `P k`, profile `pr k`, `a₁ k`, `a₂ k` (VERBATIM the
  `jI` of `hcFirst_fldSGS` at those arguments);
* **`gTSF`** (block `k`'s tower windows: `BatTwS.gTS` at `jIk k` and the block's constants and heads),
  **`hwT_F`**, **`hwB_F`**: `hcFirst_fldSGS`'s `hwT` / `hwB` at block `k` of `wdJT gS (BatWX.gBJSS .. (gT := gTSF ..))`.

Named premises (none carrying a conclusion): the root equations `hcT`, `hc` (`rfl` at `BatWX.stS`). No probability
bound; the constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): S's per-block bind constants at the IN-C count `602` (block `0`:
`sHdB + 0 = aM + 8`; block `1`: the same equation with `265`); failure control: block `1` read with block `0`'s
`sHdB` breaks the equation (the per-block family is load-bearing).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatTwS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatSS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatGd
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.HpfxTJ
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option quotPrecheck false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.BatHdS

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.ProtocolClassify
open ZK60.J ZK60.J.Blk ZK60.J.Run
open ZK60.Lib ZK60.Lib.SegmentRun ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JTower
open ZK60.Lib.SegmentRun.JTowerSound
open ZK60.Circuit (gP GF)
open ZK60.B6b.TowerExec (Role BlockSrc FirstRungP FirstBlock)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.RunShape.ShieldU1 (ShieldU1Run)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.InstalledReceiptLaw (JFrames)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Base (BlkInst4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.D4R (JcRD)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.LayJ4 (jcLayA jcLayH)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.AHJ4 (jcCoefJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (Wins)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt (stepsF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBind (JBW8 JWin5)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBStW (JStW4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WdAsmJ (wdJT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RungGJ (rungHdG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.HpfxTJ (rungHdG_shape)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatSZ (hdBS hdBS_shape)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatTwS (gTS hwT_gTS hwB_gTS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatWX (gBJSS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatRX (cxSR)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatRJ (jfJLG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CenSrcSJ (Vw2AS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHBr (hdrLenS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBInst (jpS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (pDS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHs2 (prMS hdrLenS_eq)
open ZK60.Lib.SegmentRun.JTowerSound.FirstJ (layX)
open ZK60.Lib.SegmentRun.JTowerSound.HrecvJ (xW2D)
open ZK60.Lib.SegmentRun.JTowerSound.FirstCtSub (csT skT)
open ZK60.Lib.SegmentRun.JTowerSound.BindWin (bindCs)
open ZK60.Lib.SegmentRun.JTowerSound.BatAliveJ (jfBatLab)
open ZK60.Lib.SegmentRun.JTowerSound.BindEvJ (HdShape)
open ZK60.Lib.SegmentRun.JTowerSound.LaterKWin2 (IsLWinK2)
open scoped ENNReal

/-! ## 1. The per-block heads (generic) -/

section Heads

variable {L : ℕ} {SrcC FP Oo : Type} (Rw : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks]
  (off : Option Dig → UInt64) (Wf : UInt64 → ℕ) (hW : ∀ k, 0 < Wf k) (hW64 : ∀ k, Wf k ≤ 2 ^ 64)
  (kO : Dig) (hkO : Ks (some kO)) (key : Option Dig) (hk : Ks key) (nH mH : ℕ) (Jp : ℕ → JParams SrcC FP)
  (nB lo hi : ℕ → ℕ) (o0 : JOut) (sHdB eB nBd : Fin blocks → ℕ)

/-- The pass output's type (the gate's and the heads' argument). -/
abbrev OutT (Oo : Type) : Type := ((List JOut × Oo) × List (List Op) × List Op) × List (List Op)

/-- **Block `k`'s `.first` heads**: the gated rung heads of block `k`'s tower record under `some kO`, one head and
one entry before the window (`sHd = sEnt = 1`, the parent absorb). -/
noncomputable def hdwF (k : Fin blocks) (o : OutT Oo) : List (ItF Rw Ks L) :=
  rungHdG Rw Ks (stepsF Rw Ks L off Wf hW hW64) kO hkO (fun c => Wf (c + off (some kO))) 1 1 nH mH key Jp nB lo hi
    o0 k.1 o

/-- **`hshT`** at block `k`. -/
theorem hshT_F (k : Fin blocks) :
    HdShape (hdwF Rw Ks off Wf hW hW64 kO hkO key nH mH Jp nB lo hi o0 k (Oo := Oo)) (stepsF Rw Ks L off Wf hW hW64)
      1 1 :=
  rungHdG_shape Rw Ks (stepsF Rw Ks L off Wf hW hW64) kO hkO (fun c => Wf (c + off (some kO))) 1 1 nH mH key Jp nB lo
    hi o0 k.1

/-- **Block `k`'s recorded per-block operations** (`BatGd`'s `opB`). -/
def opBk (k : Fin blocks) (o : OutT Oo) : List Op := o.1.2.1.getD k.1 []

/-- **Block `k`'s `.bind` heads**: `hdBS` at block `k`'s operations and constants. -/
noncomputable def hdBF (k : Fin blocks) : OutT Oo → List (ItF Rw Ks L) :=
  hdBS Rw Ks L Wf hW hW64 off key hk (opBk k) (sHdB k) (eB k) (nBd k)

/-- **`hshB`** at block `k`, at any `a₁` with `a₁ - 1 = eB k`. -/
theorem hshB_F (k : Fin blocks) (a₁ : ℕ) (h : a₁ - 1 = eB k) :
    HdShape (hdBF Rw Ks off Wf hW hW64 key hk sHdB eB nBd k (Oo := Oo)) (stepsF Rw Ks L off Wf hW hW64) (sHdB k)
      (a₁ - 1) := by
  rw [h]
  exact hdBS_shape Rw Ks L Wf hW hW64 off key hk (opBk k) (sHdB k) (eB k) (nBd k)

end Heads

/-! ## 2. S's per-block numbers -/

section Num

variable {Hdr PB Θ : Type} {R : ClassifyRunPublicP shieldS0} (cfg : JDeployedConfigS Hdr PB Θ R) (sJ : ClsStmt Hdr)

/-- Block `k`'s `aM` at S (`prMS`'s, read off `jpS`). -/
noncomputable def aMS (k : ℕ) : ℕ :=
  hdrLenS cfg sJ k + 16 + Link.shapeLen (jpS cfg sJ k).P 0 (jpS cfg sJ k).P.geom.slots

theorem aMS_eq {SrcC FP : Type} (k : ℕ) (hkb : k < blocks) (J : JParams SrcC FP) (hP : J.P = (jpS cfg sJ k).P) :
    (prMS cfg sJ k hkb J hP).aM = aMS cfg sJ k := by
  have h1 : (prMS cfg sJ k hkb J hP).aM = hdrLenS cfg sJ k + 16 + Link.shapeLen J.P 0 J.P.geom.slots := rfl
  rw [h1, hP]
  rfl

theorem aMS_ge (k : ℕ) : 1553 * k ≤ aMS cfg sJ k := by
  unfold aMS
  rw [hdrLenS_eq cfg sJ k]
  omega

/-- The bind window's end `a₁ = i0J = aM + 2·23 + 73`. -/
noncomputable def a₁S (k : ℕ) : ℕ := aMS cfg sJ k + 119
/-- The first rung's second cut `a₂ = n1J + 1 = i0J + wT + 14 + 1`. -/
noncomputable def a₂S (k : ℕ) : ℕ := aMS cfg sJ k + 290
/-- The bind window's entries before the window, `e = aM + 2·23 + 72`. -/
noncomputable def eBS (k : ℕ) : ℕ := aMS cfg sJ k + 118
/-- The bind window's heads cap, `n = aM + 2·23 + 231`. -/
noncomputable def nBdS (k : ℕ) : ℕ := aMS cfg sJ k + 277
/-- The bind window's heads before the window, `sHdB = aM + 8 - 265·k`. -/
noncomputable def sHdBS (k : ℕ) : ℕ := aMS cfg sJ k + 8 - 265 * k
/-- The rung gate's span: block `k`'s header length and the next block's. -/
noncomputable def loGS (k : ℕ) : ℕ := hdrLenS cfg sJ k
noncomputable def hiGS (k : ℕ) : ℕ := hdrLenS cfg sJ (k + 1)

/-- **S's bind constants meet `BatGd.bindHdZ_SA`'s premises `hsHd`, `he`, `hn`, `ha₁` at once**, and
`a₁ - 1 = e`. -/
theorem constsS {SrcC FP : Type} (k : ℕ) (hkb : k < blocks) (J : JParams SrcC FP) (hP : J.P = (jpS cfg sJ k).P) :
    sHdBS cfg sJ k + 265 * k = (prMS cfg sJ k hkb J hP).aM + 8
      ∧ eBS cfg sJ k = (prMS cfg sJ k hkb J hP).aM + 2 * 23 + 72
      ∧ (prMS cfg sJ k hkb J hP).aM + 2 * 23 + 231 ≤ nBdS cfg sJ k
      ∧ (prMS cfg sJ k hkb J hP).aM + 2 * 23 + 69 ≤ a₁S cfg sJ k
      ∧ a₁S cfg sJ k - 1 = eBS cfg sJ k := by
  have h := aMS_ge cfg sJ k
  rw [aMS_eq cfg sJ k hkb J hP]
  unfold sHdBS eBS nBdS a₁S
  omega

/-- The `.first` window's start (`aT = 10`) and end (`a₃ = 9 + n2J + wB`, `n2J = 3 + 2·G.k + 1 + m2`), and the
head count `mH = 16 + 2·G.k + wB` (`WinSWf.hm_S`). -/
def aTS : ℕ := 10
def a₃S (P : JSegP) : ℕ := 9 + (3 + 2 * P.G.k + 1 + P.m2) + P.wB
def mHS (P : JSegP) : ℕ := 16 + 2 * P.G.k + P.wB

end Num

section HdS

variable {L : ℕ} {Oo : Type} (Rw : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks]
  (off : Option Dig → UInt64) (Wf : UInt64 → ℕ) (hW : ∀ k, 0 < Wf k) (hW64 : ∀ k, Wf k ≤ 2 ^ 64)
  (key : Option Dig) (hk : Ks key)
  {Hdr PB Θ : Type} {R : ClassifyRunPublicP shieldS0} (cfg : JDeployedConfigS Hdr PB Θ R) (sJ : ClsStmt Hdr)

/-- **`hshB` at S's per-block bind constants** (`a₁ := a₁S`). -/
theorem hshB_S (k : Fin blocks) :
    HdShape (hdBF Rw Ks off Wf hW hW64 key hk (fun j => sHdBS cfg sJ j.1) (fun j => eBS cfg sJ j.1)
        (fun j => nBdS cfg sJ j.1) k (L := L) (Oo := Oo))
      (stepsF Rw Ks L off Wf hW hW64) (sHdBS cfg sJ k.1) (a₁S cfg sJ k.1 - 1) :=
  hshB_F Rw Ks off Wf hW hW64 key hk (fun j => sHdBS cfg sJ j.1) (fun j => eBS cfg sJ j.1) (fun j => nBdS cfg sJ j.1) k
    (a₁S cfg sJ k.1) (constsS cfg sJ k.1 k.2 (jpS cfg sJ k.1) rfl).2.2.2.2

end HdS

/-! ## 3. The first rung at every block and the per-block tower windows -/

section Fam

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
variable (Rw : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] {L : ℕ} (off : Option Dig → UInt64)
  {ι : Type} (st : ι → QB L) (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none)
  (Wf : UInt64 → ℕ) (hW : ∀ k, 0 < Wf k) (hW64 : ∀ k, Wf k ≤ 2 ^ 64)
  (domain : List UInt8) (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)
variable {SrcC : Type} {S : ℕ → ZK60.Block.BlockShape} {Ct Cw Cg Cj Cd Cf : Type}
  {Lay : (k : ℕ) → ZK60.Layout.W16Layout (S k) Ct Cw Cg Cj Cd Cf}
  (b4 : (k : ℕ) → BlkInst4 K L SrcC FirstRungP (S k) (Lay k)) (pr : (k : Fin blocks) → JMProf (b4 k.1).jp)
  (P : Fin blocks → JSegP)
variable (hn : ∀ k, 0 < (P k).G.a.width)
  (hnQ : ∀ k, (P k).G.a.checks ≤ idxCnt (P k).G.a.checks (P k).G.a.checks * 4) (e B : ℕ)
variable (tags : Role → MTag) (h64L : 64 ≤ L)
  {μ : Type} (ro : Role) (dep kv rw2 nw : ℕ) (hrw : 32 + 8 * nw ≤ L) (enc : (μ → K) →ₗ[K] (Fin (2 ^ dep) → K))
  (eW : ℕ) (rowOf : ℕ → (Fin kv → Bool)) (colOf : ℕ → μ)
  (rA rH Q : ℕ) (hle : ∀ k, 2 ^ 20 ≤ (P k).G.a.width + (P k).G.a.pads) (a₁ a₂ : Fin blocks → ℕ)

/-- **`J k := jI`**: `BatSS`'s first rung at block `k`'s `JSegP`, profile, `a₁`, `a₂` (the `jI` of
`hcFirst_fldSGS` at those arguments, verbatim). -/
noncomputable abbrev jIk (k : Fin blocks) :=
  jfJLG U hbij (cxSR tags L h64L) (P k).G.a (hn k) (hnQ k) (P k).G.uWords e (P k).G.k B (P k).wT Wf (a₁ k) (a₂ k)
    (some (P k).kOpen) (xOfJP (P k).key labA labH (b4 k.1).hdrLen ((b4 k.1).hdrLen + 10)
      (clJC (L := L) (pr k) (P k).key domain off (b4 k.1).hdrLen)) (b4 k.1).A
    (absDigC (chainEncB (P k).key domain hs L hL)) (P k).G.a.lanes (P k).G.h.lanes (P k).G.a.codeLog
    (P k).G.h.codeLog (fun j => (j : ℕ)) ((P k).G.a.rows + (P k).G.h.rows)
    (jcCoefJ U rA rH 14 Q (layX (hle k) (jcLayA (P k).G.k Q)) (layX (hle k) (jcLayH (P k).G.k Q)))
    (b4 k.1).jp.P (xW2D enc eW rowOf colOf (P k).G.w2.width (Vw2AS tags L h64L U ro dep kv rw2 nw hrw))

variable {γ α : Type} (A : OC (QB L) Dig γ) (iP iA f : ℕ) (lbl : List UInt8) (aT : ℕ) (a₃ : Fin blocks → ℕ)
  (cT c : ι) (kT key : Option Dig) (εmax εB : ℝ≥0∞) (sHd sEnt : ℕ) (sHdB : Fin blocks → ℕ)
  (hdw hdB : Fin blocks → α → List (ItF Rw Ks L)) (wL : Fin blocks → Wins Unit ι (ItF Rw Ks L) (QB L) Dig α)

/-- **Block `k`'s tower windows at block `k`'s first rung, constants and heads.** -/
noncomputable def gTSF (k : Fin blocks) : JBW8 → Wins Unit ι (ItF Rw Ks L) (QB L) Dig α :=
  gTS (jIk U hbij off Wf domain hs hL b4 pr P hn hnQ e B tags h64L ro dep kv rw2 nw hrw enc eW rowOf colOf rA rH Q
      hle a₁ a₂ k) Rw Ks off st hinj hst A iP iA f lbl aT (a₃ k) (jfBatLab (some (P k).kOpen)) Wf cT c kT key εmax
    εB sHd sEnt (sHdB k) (a₁ k) (hdw k) (hdB k) (wL k)

variable (gS : JStW4 → Wins Unit ι (ItF Rw Ks L) (QB L) Dig α)

/-- **`hcFirst_fldSGS`'s `hwT` at block `k`** of any family whose block `k` reads `gTSF`. -/
theorem hwT_F (domT : List UInt8) (hLT : (startMsg domT).length ≤ L) (hcT : st cT = (kT, ⟨startMsg domT, hLT⟩))
    (g : Fin blocks → JBW8 → Wins Unit ι (ItF Rw Ks L) (QB L) Dig α) (k : Fin blocks)
    (hg : g k .first = gTSF U hbij Rw Ks off st hinj hst Wf domain hs hL b4 pr P hn hnQ e B tags h64L ro dep kv rw2
      nw hrw enc eW rowOf colOf rA rH Q hle a₁ a₂ A iP iA f lbl aT a₃ cT c kT key εmax εB sHd sEnt sHdB hdw hdB wL k
      .first) :
    IsLWinK2 Rw Ks st kT domT hLT off Wf
      (csT (jIk U hbij off Wf domain hs hL b4 pr P hn hnQ e B tags h64L ro dep kv rw2 nw hrw enc eW rowOf colOf rA rH
        Q hle a₁ a₂ k) Rw Ks off st hinj hst A iP iA f lbl aT (a₃ k) (jfBatLab (some (P k).kOpen)))
      (skT (jIk U hbij off Wf domain hs hL b4 pr P hn hnQ e B tags h64L ro dep kv rw2 nw hrw enc eW rowOf colOf rA rH
        Q hle a₁ a₂ k) aT (a₃ k) (jfBatLab (some (P k).kOpen))) εmax sHd sEnt (wdJT gS g) (hdw k)
      (.inr (k, .first)) :=
  hwT_gTS _ Rw Ks off st hinj hst A iP iA f lbl aT (a₃ k) _ Wf cT c kT key εmax εB sHd sEnt (sHdB k) (a₁ k) (hdw k)
    (hdB k) (wL k) domT hLT hcT gS g k hg

/-- **`hcFirst_fldSGS`'s `hwB` at block `k`** of any family whose block `k` reads `gTSF`. -/
theorem hwB_F (hc : st c = (key, ⟨startMsg domain, hL⟩))
    (g : Fin blocks → JBW8 → Wins Unit ι (ItF Rw Ks L) (QB L) Dig α) (k : Fin blocks)
    (hg : g k .bind = gTSF U hbij Rw Ks off st hinj hst Wf domain hs hL b4 pr P hn hnQ e B tags h64L ro dep kv rw2
      nw hrw enc eW rowOf colOf rA rH Q hle a₁ a₂ A iP iA f lbl aT a₃ cT c kT key εmax εB sHd sEnt sHdB hdw hdB wL k
      .bind) :
    IsLWinK2 Rw Ks st key domain hL off Wf
      (bindCs (jIk U hbij off Wf domain hs hL b4 pr P hn hnQ e B tags h64L ro dep kv rw2 nw hrw enc eW rowOf colOf rA
        rH Q hle a₁ a₂ k))
      [⟨a₁ k, (jIk U hbij off Wf domain hs hL b4 pr P hn hnQ e B tags h64L ro dep kv rw2 nw hrw enc eW rowOf colOf rA
        rH Q hle a₁ a₂ k).R₁, (jIk U hbij off Wf domain hs hL b4 pr P hn hnQ e B tags h64L ro dep kv rw2 nw hrw enc eW
        rowOf colOf rA rH Q hle a₁ a₂ k).errB⟩]
      εB (sHdB k) (a₁ k - 1) (wdJT gS g) (hdB k) (.inr (k, .bind)) :=
  hwB_gTS _ Rw Ks off st hinj hst A iP iA f lbl aT (a₃ k) _ Wf cT c kT key εmax εB sHd sEnt (sHdB k) (a₁ k) (hdw k)
    (hdB k) (wL k) domain hL hc gS g k hg

end Fam

/-! ## Non-vacuity -/

section NonVac

/-- The bind constants' equation `sHdB + 265·k = aM + 8` at two blocks of the profile (`aM = 2000 + 1553·k`). -/
def fxBC (k : ℕ) : ℕ := 2000 + 1553 * k + 8 - 265 * k

theorem fxC_ok : fxBC 0 + 265 * 0 = 2000 + 8 ∧ fxBC 1 + 265 * 1 = 2000 + 1553 + 8 := by
  unfold fxBC
  omega

/-- **Failure control**: block `1` read with block `0`'s `sHdB` breaks the equation. -/
theorem fxC_bad : ¬ (fxBC 0 + 265 * 1 = 2000 + 1553 + 8) := by
  unfold fxBC
  omega

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ → ℕ
  premises x := x 0 + 265 * 0 = 2000 + 8 ∧ x 1 + 265 * 1 = 2000 + 1553 + 8
  honestAccepts x := ¬ (x 0 + 265 * 1 = 2000 + 1553 + 8)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨fxBC, fxC_ok, fxC_bad⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.BatHdS
