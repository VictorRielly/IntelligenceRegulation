/-
Profile J (`w16b6j-dev-v1`), lane J7 instance (D108), the window family at J, part 6: **the assembled family `wdJ`
from the block instances `b4 k`, with every per-block public fact discharged at J's installed parameters**.

Block `k`'s windows are `WdBlkJ.gRunJ` at `J := (b4 k).jp`, its header position `(b4 k).jpos`, its slot polynomials
`(b4 k).F4`, the `M` profile `prJ` (tag, `S = 23`, the header's length `(b4 k).hdrLen` and squeeze count), the relation
layers `algSp` and the helper layer `spHU1` over the block's algebraic data, on the run root `JRootT.run` of J's forest
`ForestJT.stT`.

* **`prJ`**: a `JMProf` at any block parameters pinned to J's installed ones (`J.P = jPk … k`), `S = 23`;
* **`jpos_lt_hdrLen`**: J's root position `Rt.hdr.length + 1` is inside every block's header `Rt.hdrLen bl k`;
* **`gBJ`**, **`wdJ`** `:= WdAsmJ.wdJT gS gBJ`;
* **`gBJ_ok`**: every block window is `WinOK`, with the per-block public facts DISCHARGED: the root's start
  (`ForestJT.stT_run`), `off key = o` (`o := off key`), `0 < nFunctionals` (`InstGeo.jPk_nFun`: `34`), `jpos < hdrLen`
  (`jpos_lt_hdrLen` from the pins `hjpos`, `hhl` the run engine already takes), the slot degrees `≤ 5`
  (`WinCapJ.jPk_dmax`), the relation and helper degrees `≤ 80` (`BlockAlgInst.algSp_dg`,
  `BlockW16U1Help.helperU1_dg`); only the tower kinds' `WinOK` stay (item 3);
* **`gBJ_cap`**: every block cap is at most `εJ` (`|K| = p²`; `34` functionals and `S = 23` discharged);
* **`wdJ_root`**, **`wdJ_ok`**, **`wdJ_he`**, **`wdJ_round`**, **`wdJ_stab`**: the bundle's `hroot`, `he`, `hround`, `hstab`
  from the stage components' `WinOK` and caps and the tower kinds'.

Premises (public instance facts or pins; none carries a conclusion): the pins `hP : (b4 k).jp.P = jPk … k`,
`hjpos : (b4 k).jpos = Rt.hdr.length + 1`, `hhl : (b4 k).hdrLen = Rt.hdrLen bl k` (as `RunBlk4`, `FinJ4`); the header
bounds `hdrLen + 1389 ≤ 2^20`, `hdrSq + 935 < 2^64` (`InstGeo.jcInst_pr`'s); `78 < |K|`; the stage windows' and the
tower kinds' `WinOK` and caps.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `jpos_lt_hdrLen` at a one-operation header, and the failure fixture
`fxPos_fail`: the position `hdr.length + 2 + inLen + jBlksLen + 2` (past the header) is not inside it. No new
probability bound.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.WdBlkJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.WdAsmJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.ForestJT
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.InstGeo
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FourCut.Base
import ZK60Formal.BlockAlgInst
import ZK60Formal.BlockW16U1Help
import ZK60Formal.JRunHdr
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.WdJ

open ZK60 ZK60.Sound ZK60.Exec
open ZK60.Exec.Block
open ZK60.J ZK60.J.Blk ZK60.J.Run
open ZK60.Sound.SlotW16 (SlotPoly)
open ZK60.Circuit (gP GF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (Wins ChainEncF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF forestJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJT (JRootT stT stT_inj stT_hst KsT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBWd (WinOK)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBind (JBW8 JWin5)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBStW (JStW4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBForest (rtJ onT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJ (εJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Base (BlkInst4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WdBlkJ (gRunJ εRunJ nRunJ gRunJ_ok gRunJ_cap gRunJ_root)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WdAsmJ (wdJT εOfJ nOfJ wdJT_ok wdJT_he wdJT_root wdJT_round wdJT_stab)
open ZK60.Exec.Block.Join.W16U1.Look (SgIxU1 PrIxU1 TbIxU1)
open ZK60.Exec.Block.Join.W16U1.Help (spHU1 helperU1_dg)
open scoped ENNReal

/-! ## 1. The `M` profile and the header position at J -/

section Prof

variable (tag : MTag) (ioIn ioOut : ℕ) (checkOpening : (HIn → Dig) → Cm → List Block.ZClaim → Tr → Except String Unit)
  (Rp : ZK60.RunShape.ClassifyRunPublicP ZK60.RunShape.Shield.shieldS0)

/-- **J's `M` profile at block parameters pinned to J's installed ones**: tag `tag`, `S = 23`, the header's length
and squeeze count (as `InstGeo.jcInst_pr`, for any `J` with `J.P = jPk … k`). -/
def prJ {SrcC FP : Type} (J : JParams SrcC FP) (k : ℕ) (hP : J.P = jPk tag ioIn ioOut checkOpening Rp k)
    (hdrLen hdrSq : ℕ) (h1 : hdrLen + 1389 ≤ 2 ^ 20) (h2 : hdrSq + 935 < 2 ^ 64) : JMProf J where
  tag := tag
  S := 23
  hdrLen := hdrLen
  hdrSq := hdrSq
  hS := by norm_num
  hlen := by
    rw [hP, (InstGeo.jPk_shape tag ioIn ioOut checkOpening Rp k).1]
    have e : (2 : ℕ) ^ 20 = 1048576 := by norm_num
    omega
  hsq := by
    rw [hP, (InstGeo.jPk_shape tag ioIn ioOut checkOpening Rp k).2]
    have e : (2 : ℕ) ^ 64 = 18446744073709551616 := by norm_num
    omega

end Prof

/-- **J's root position is inside every block's header**: `Rt.hdr.length + 1 < Rt.hdrLen bl k`. -/
theorem jpos_lt_hdrLen {L : ℕ} {SrcC Bytes InSeg OutSeg Blk WideClaims JointProof : Type} {key : Option Dig}
    {domain : List UInt8} {E : (QB L → Dig) → Entry (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof)}
    {R : (QB L → Dig) → RunSteps (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof)}
    {I : (QB L → Dig) → StageSteps (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof)}
    (Rt : JRt key domain L E R I) (bl : ℕ → ℕ) (k : ℕ) : Rt.hdr.length + 1 < Rt.hdrLen bl k := by
  unfold JRt.hdrLen
  omega

/-! ## 2. Block `k`'s windows from its instance -/

section Blk

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (hcard : 78 < Fintype.card K)
variable (Rm : List UInt8 → Bool) {L : ℕ} (h64 : 64 ≤ L)
variable (key : Option Dig) (kO : Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
  (hL : (startMsg domain).length ≤ L)
variable (off : Option Dig → UInt64) (Wf : UInt64 → ℕ) (hW : ∀ k, 0 < Wf k) (hW64 : ∀ k, Wf k ≤ 2 ^ 64)
variable {SrcC FP : Type} {S : ℕ → ZK60.Block.BlockShape} {Ct Cw Cg Cj Cd Cf : Type}
  {Lay : (k : ℕ) → ZK60.Layout.W16Layout (S k) Ct Cw Cg Cj Cd Cf}
  (b4 : (k : ℕ) → BlkInst4 K L SrcC FP (S k) (Lay k))
variable (tag : MTag) (ioIn ioOut : ℕ) (checkOpening : (HIn → Dig) → Cm → List Block.ZClaim → Tr → Except String Unit)
  (Rp : ZK60.RunShape.ClassifyRunPublicP ZK60.RunShape.Shield.shieldS0)
  (hP : ∀ k, (b4 k).jp.P = jPk tag ioIn ioOut checkOpening Rp k)
variable (hdrSq : ℕ → ℕ) (h1 : ∀ k, (b4 k).hdrLen + 1389 ≤ 2 ^ 20) (h2 : ∀ k, hdrSq k + 935 < 2 ^ 64)
variable {α : Type} (fK : ℕ → α → JOut) (Ap : OC (QB L) Dig α)
variable (Zh : ℕ → JOut → List Link.Stp) (sH eI : ℕ → ℕ)
variable (Alk : ℕ → List (QB L × Dig) → SgIxU1 ⊕ (PrIxU1 ⊕ PrIxU1) → Tup K) (T : ℕ → TbIxU1 → Tup K)
  (mlk : ℕ → List (QB L × Dig) → TbIxU1 → K)
variable (sh : (k : ℕ) → AlgShape (b4 k).jp.P) (dt : (k : ℕ) → AlgData K L (sh k))
  (Dof : (k : ℕ) → Cuts3 L → RootsO → CmData K (b4 k).jp.P) (nG : ℕ → ℕ)
variable (m : ℕ → ℕ) (h21 : ∀ k, m k ≤ (b4 k).jp.P.draws 21) (h22 : ∀ k, m k ≤ (b4 k).jp.P.draws 22)
  (aIn aOut bIn bOut : (k : ℕ) → Cuts3 L → RootsO → (Fin (m k) → Bool) → K)
variable (gT : Fin blocks → JBW8 → Wins Unit JRootT (ItF Rm (KsT key kO) L) (QB L) Dig α)

include hP in
/-- Block `k`'s draw schedule is Shieldstral's. -/
theorem drwJ (k : ℕ) : (b4 k).jp.P.draws = ZK60.Exec.Block.W16R2.shieldDraws := by
  rw [hP k]
  exact InstGeo.jPk_draws tag ioIn ioOut checkOpening Rp k

/-- **Block `k`'s `M` profile**: `prJ` at the instance's header length. -/
def prB (k : ℕ) : JMProf (b4 k).jp :=
  prJ tag ioIn ioOut checkOpening Rp (b4 k).jp k (hP k) (b4 k).hdrLen (hdrSq k) (h1 k) (h2 k)

/-- **Block `k`'s eight windows from its instance** (on the run root, run key `key`, offset `off key`). -/
noncomputable def gBJ (k : Fin blocks) : JBW8 → Wins Unit JRootT (ItF Rm (KsT key kO) L) (QB L) Dig α :=
  gRunJ U hbij Rm (KsT key kO) h64 (prB b4 tag ioIn ioOut checkOpening Rp hP hdrSq h1 h2 k.1) key (Or.inl rfl) off
    (off key) Wf hW hW64 (Zh k.1) (sH k.1) (eI k.1) JRootT.run (fK k.1) Ap domain hs hL (Alk k.1) (T k.1) (mlk k.1)
    (b4 k.1).jpos (b4 k.1).F4 (algSp U (sh k.1) (dt k.1) hcard)
    (spHU1 U hcard (b4 k.1).jp.P (drwJ b4 tag ioIn ioOut checkOpening Rp hP k.1) (sh k.1) (dt k.1) (Dof k.1)
      (b4 k.1).Pb (nG k.1))
    (m k.1) (h21 k.1) (h22 k.1) (aIn k.1) (aOut k.1) (bIn k.1) (bOut k.1) (gT k)

/-- **J's window family**: the stage components `gS` and the blocks' `gBJ`. -/
noncomputable def wdJ (gS : JStW4 → Wins Unit JRootT (ItF Rm (KsT key kO) L) (QB L) Dig α) :
    Wins JWin5 JRootT (ItF Rm (KsT key kO) L) (QB L) Dig α :=
  wdJT gS (gBJ U hbij hcard Rm h64 key kO domain hs hL off Wf hW hW64 b4 tag ioIn ioOut checkOpening Rp hP hdrSq h1 h2
    fK Ap Zh sH eI Alk T mlk sh dt Dof nG m h21 h22 aIn aOut bIn bOut gT)

variable (εT : Fin blocks → JBW8 → ℝ≥0∞) (nT : Fin blocks → JBW8 → ℕ)

/-- Block `k`'s caps (`εRunJ` at `prB`). -/
noncomputable def εBJ (k : Fin blocks) : JBW8 → ℝ≥0∞ :=
  εRunJ (K := K) (prB b4 tag ioIn ioOut checkOpening Rp hP hdrSq h1 h2 k.1) (εT k)

/-- Block `k`'s heads bounds. -/
def nBJ (k : Fin blocks) : JBW8 → ℕ := nRunJ (eI k.1) (nT k)

/-- **The roots**: the run-root kinds on `JRootT.run`, the tower kinds where `gT` puts them. -/
theorem gBJ_root (hTf : ∀ k, (gT k .first).root () = JRootT.tower) (hTb : ∀ k, (gT k .bind).root () = JRootT.run)
    (hTl : ∀ k, (gT k .later).root () = JRootT.tower) :
    ∀ k j, (gBJ U hbij hcard Rm h64 key kO domain hs hL off Wf hW hW64 b4 tag ioIn ioOut checkOpening Rp hP hdrSq h1 h2
      fK Ap Zh sH eI Alk T mlk sh dt Dof nG m h21 h22 aIn aOut bIn bOut gT k j).root ()
      = if onT j then JRootT.tower else JRootT.run :=
  fun k => gRunJ_root U hbij Rm (KsT key kO) h64 _ key (Or.inl rfl) off (off key) Wf hW hW64 (Zh k.1) (sH k.1)
    (eI k.1) JRootT.run (fK k.1) Ap domain hs hL (Alk k.1) (T k.1) (mlk k.1) _ _ _ _ (m k.1) (h21 k.1) (h22 k.1)
    _ _ _ _ (gT k) JRootT.tower (hTf k) (hTb k) (hTl k)

variable (hkey : key ≠ some kO)

/-- **Every block window is `WinOK`**, every per-block public fact discharged at J (the pins `hP`, `hjpos`, `hhl`);
the tower kinds' `WinOK` as given. -/
theorem gBJ_ok {E' : Type} {Bytes InSeg OutSeg Blk WideClaims JointProof : Type}
    {Ee : (QB L → Dig) → Entry (jSig E' Bytes InSeg OutSeg Blk WideClaims JointProof)}
    {Re : (QB L → Dig) → RunSteps (jSig E' Bytes InSeg OutSeg Blk WideClaims JointProof)}
    {Ie : (QB L → Dig) → StageSteps (jSig E' Bytes InSeg OutSeg Blk WideClaims JointProof)}
    (Rt : JRt key domain L Ee Re Ie) (bl : ℕ → ℕ) (hjpos : ∀ k, (b4 k).jpos = Rt.hdr.length + 1)
    (hhl : ∀ k, (b4 k).hdrLen = Rt.hdrLen bl k)
    (hTf : ∀ k, WinOK (forestJ Rm (KsT key kO) L (stT key domain hL kO h64) (stT_inj key domain hL kO h64 hkey)
      (stT_hst key domain hL kO h64 hs)) (stepsF Rm (KsT key kO) L off Wf hW hW64) (gT k .first) (εT k .first)
      (nT k .first) ())
    (hTb : ∀ k, WinOK (forestJ Rm (KsT key kO) L (stT key domain hL kO h64) (stT_inj key domain hL kO h64 hkey)
      (stT_hst key domain hL kO h64 hs)) (stepsF Rm (KsT key kO) L off Wf hW hW64) (gT k .bind) (εT k .bind)
      (nT k .bind) ())
    (hTl : ∀ k, WinOK (forestJ Rm (KsT key kO) L (stT key domain hL kO h64) (stT_inj key domain hL kO h64 hkey)
      (stT_hst key domain hL kO h64 hs)) (stepsF Rm (KsT key kO) L off Wf hW hW64) (gT k .later) (εT k .later)
      (nT k .later) ()) :
    ∀ k j, WinOK (forestJ Rm (KsT key kO) L (stT key domain hL kO h64) (stT_inj key domain hL kO h64 hkey)
      (stT_hst key domain hL kO h64 hs)) (stepsF Rm (KsT key kO) L off Wf hW hW64)
      (gBJ U hbij hcard Rm h64 key kO domain hs hL off Wf hW hW64 b4 tag ioIn ioOut checkOpening Rp hP hdrSq h1 h2
        fK Ap Zh sH eI Alk T mlk sh dt Dof nG m h21 h22 aIn aOut bIn bOut gT k j)
      (εBJ b4 tag ioIn ioOut checkOpening Rp hP hdrSq h1 h2 εT k j) (nBJ eI nT k j) () := by
  intro k
  have hkF : 0 < (b4 k.1).jp.P.nFunctionals := by
    rw [hP k.1, InstGeo.jPk_nFun]
    norm_num
  have hjp : (b4 k.1).jpos < (prB b4 tag ioIn ioOut checkOpening Rp hP hdrSq h1 h2 k.1).hdrLen := by
    show (b4 k.1).jpos < (b4 k.1).hdrLen
    rw [hjpos k.1, hhl k.1]
    exact jpos_lt_hdrLen Rt bl k.1
  have hdm : ∀ i, i < (b4 k.1).jp.P.geom.slots.length → (slotShape (b4 k.1).jp.P i).2.2 ≤ 5 := by
    intro i hi
    rw [hP k.1] at hi ⊢
    exact WinCapJ.jPk_dmax tag ioIn ioOut checkOpening Rp k.1 i hi
  exact gRunJ_ok U hbij Rm (KsT key kO) h64 _ key (Or.inl rfl) off (off key) Wf hW hW64 (Zh k.1) (sH k.1) (eI k.1)
    JRootT.run (fK k.1) Ap domain hs hL (Alk k.1) (T k.1) (mlk k.1) _ _ _ _ (m k.1) (h21 k.1) (h22 k.1) _ _ _ _
    (gT k) (εT k) (nT k) (stT key domain hL kO h64) (stT_inj key domain hL kO h64 hkey)
    (stT_hst key domain hL kO h64 hs) rfl rfl hkF hjp hdm
    (algSp_dg U (sh k.1) (dt k.1) hcard)
    (helperU1_dg U hcard (b4 k.1).jp.P (drwJ b4 tag ioIn ioOut checkOpening Rp hP k.1) (sh k.1) (dt k.1) (Dof k.1)
      (b4 k.1).Pb (nG k.1))
    (hTf k) (hTb k) (hTl k)

/-- **Every block cap is at most `εJ`** (`|K| = p²`; `34` functionals and `S = 23` at J). -/
theorem gBJ_cap (hK : Fintype.card K = gP ^ 2) (hTf : ∀ k, εT k .first ≤ εJ (.inr (k, .first)))
    (hTb : ∀ k, εT k .bind ≤ εJ (.inr (k, .bind))) (hTl : ∀ k, εT k .later ≤ εJ (.inr (k, .later))) :
    ∀ k j, εBJ b4 tag ioIn ioOut checkOpening Rp hP hdrSq h1 h2 εT k j ≤ εJ (.inr (k, j)) := by
  intro k
  have hnF : (b4 k.1).jp.P.nFunctionals = 34 := by
    rw [hP k.1]
    exact InstGeo.jPk_nFun tag ioIn ioOut checkOpening Rp k.1
  exact gRunJ_cap (K := K) _ (εT k) hK hnF rfl k (hTf k) (hTb k) (hTl k)

end Blk

/-! ## 3. The assembled family's bundle fields -/

section Asm

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (hcard : 78 < Fintype.card K)
variable (Rm : List UInt8 → Bool) {L : ℕ} (h64 : 64 ≤ L)
variable (key : Option Dig) (kO : Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
  (hL : (startMsg domain).length ≤ L)
variable (off : Option Dig → UInt64) (Wf : UInt64 → ℕ) (hW : ∀ k, 0 < Wf k) (hW64 : ∀ k, Wf k ≤ 2 ^ 64)
variable {SrcC FP : Type} {S : ℕ → ZK60.Block.BlockShape} {Ct Cw Cg Cj Cd Cf : Type}
  {Lay : (k : ℕ) → ZK60.Layout.W16Layout (S k) Ct Cw Cg Cj Cd Cf}
  (b4 : (k : ℕ) → BlkInst4 K L SrcC FP (S k) (Lay k))
variable (tag : MTag) (ioIn ioOut : ℕ) (checkOpening : (HIn → Dig) → Cm → List Block.ZClaim → Tr → Except String Unit)
  (Rp : ZK60.RunShape.ClassifyRunPublicP ZK60.RunShape.Shield.shieldS0)
  (hP : ∀ k, (b4 k).jp.P = jPk tag ioIn ioOut checkOpening Rp k)
variable (hdrSq : ℕ → ℕ) (h1 : ∀ k, (b4 k).hdrLen + 1389 ≤ 2 ^ 20) (h2 : ∀ k, hdrSq k + 935 < 2 ^ 64)
variable {α : Type} (fK : ℕ → α → JOut) (Ap : OC (QB L) Dig α)
variable (Zh : ℕ → JOut → List Link.Stp) (sH eI : ℕ → ℕ)
variable (Alk : ℕ → List (QB L × Dig) → SgIxU1 ⊕ (PrIxU1 ⊕ PrIxU1) → Tup K) (T : ℕ → TbIxU1 → Tup K)
  (mlk : ℕ → List (QB L × Dig) → TbIxU1 → K)
variable (sh : (k : ℕ) → AlgShape (b4 k).jp.P) (dt : (k : ℕ) → AlgData K L (sh k))
  (Dof : (k : ℕ) → Cuts3 L → RootsO → CmData K (b4 k).jp.P) (nG : ℕ → ℕ)
variable (m : ℕ → ℕ) (h21 : ∀ k, m k ≤ (b4 k).jp.P.draws 21) (h22 : ∀ k, m k ≤ (b4 k).jp.P.draws 22)
  (aIn aOut bIn bOut : (k : ℕ) → Cuts3 L → RootsO → (Fin (m k) → Bool) → K)
variable (gT : Fin blocks → JBW8 → Wins Unit JRootT (ItF Rm (KsT key kO) L) (QB L) Dig α)
variable (gS : JStW4 → Wins Unit JRootT (ItF Rm (KsT key kO) L) (QB L) Dig α)
variable (εT : Fin blocks → JBW8 → ℝ≥0∞) (nT : Fin blocks → JBW8 → ℕ) (εS : JStW4 → ℝ≥0∞) (nS : JStW4 → ℕ)

/-- **`hroot`**: `rtJ JRootT.run JRootT.tower`. -/
theorem wdJ_root (hS : ∀ s, (gS s).root () = JRootT.run) (hTf : ∀ k, (gT k .first).root () = JRootT.tower)
    (hTb : ∀ k, (gT k .bind).root () = JRootT.run) (hTl : ∀ k, (gT k .later).root () = JRootT.tower) :
    ∀ w, (wdJ U hbij hcard Rm h64 key kO domain hs hL off Wf hW hW64 b4 tag ioIn ioOut checkOpening Rp hP hdrSq h1 h2
      fK Ap Zh sH eI Alk T mlk sh dt Dof nG m h21 h22 aIn aOut bIn bOut gT gS).root w
      = rtJ JRootT.run JRootT.tower w :=
  wdJT_root gS _ JRootT.run JRootT.tower hS
    (gBJ_root U hbij hcard Rm h64 key kO domain hs hL off Wf hW hW64 b4 tag ioIn ioOut checkOpening Rp hP hdrSq h1 h2
      fK Ap Zh sH eI Alk T mlk sh dt Dof nG m h21 h22 aIn aOut bIn bOut gT hTf hTb hTl)

variable (hkey : key ≠ some kO)
variable {E' Bytes InSeg OutSeg Blk WideClaims JointProof : Type}
  {Ee : (QB L → Dig) → Entry (jSig E' Bytes InSeg OutSeg Blk WideClaims JointProof)}
  {Re : (QB L → Dig) → RunSteps (jSig E' Bytes InSeg OutSeg Blk WideClaims JointProof)}
  {Ie : (QB L → Dig) → StageSteps (jSig E' Bytes InSeg OutSeg Blk WideClaims JointProof)}
  (Rt : JRt key domain L Ee Re Ie) (bl : ℕ → ℕ) (hjpos : ∀ k, (b4 k).jpos = Rt.hdr.length + 1)
  (hhl : ∀ k, (b4 k).hdrLen = Rt.hdrLen bl k)

/-- J's forest at `stT`. -/
noncomputable abbrev fJ : ChainEncF JRootT (ItF Rm (KsT key kO) L) (QB L) Dig :=
  forestJ Rm (KsT key kO) L (stT key domain hL kO h64) (stT_inj key domain hL kO h64 hkey)
    (stT_hst key domain hL kO h64 hs)

variable (hSok : ∀ s, WinOK (fJ Rm h64 key kO domain hs hL hkey) (stepsF Rm (KsT key kO) L off Wf hW hW64) (gS s)
    (εS s) (nS s) ())
  (hTf : ∀ k, WinOK (fJ Rm h64 key kO domain hs hL hkey) (stepsF Rm (KsT key kO) L off Wf hW hW64) (gT k .first)
    (εT k .first) (nT k .first) ())
  (hTb : ∀ k, WinOK (fJ Rm h64 key kO domain hs hL hkey) (stepsF Rm (KsT key kO) L off Wf hW hW64) (gT k .bind)
    (εT k .bind) (nT k .bind) ())
  (hTl : ∀ k, WinOK (fJ Rm h64 key kO domain hs hL hkey) (stepsF Rm (KsT key kO) L off Wf hW hW64) (gT k .later)
    (εT k .later) (nT k .later) ())

include hjpos hhl hSok hTf hTb hTl in
/-- **Every window of `wdJ` is `WinOK`.** -/
theorem wdJ_ok :
    ∀ w, WinOK (fJ Rm h64 key kO domain hs hL hkey) (stepsF Rm (KsT key kO) L off Wf hW hW64)
      (wdJ U hbij hcard Rm h64 key kO domain hs hL off Wf hW hW64 b4 tag ioIn ioOut checkOpening Rp hP hdrSq h1 h2
        fK Ap Zh sH eI Alk T mlk sh dt Dof nG m h21 h22 aIn aOut bIn bOut gT gS)
      (εOfJ εS (εBJ b4 tag ioIn ioOut checkOpening Rp hP hdrSq h1 h2 εT) w) (nOfJ nS (nBJ eI nT) w) w :=
  wdJT_ok gS _ _ _ _ _ _ _ hSok
    (gBJ_ok U hbij hcard Rm h64 key kO domain hs hL off Wf hW hW64 b4 tag ioIn ioOut checkOpening Rp hP hdrSq h1 h2
      fK Ap Zh sH eI Alk T mlk sh dt Dof nG m h21 h22 aIn aOut bIn bOut gT εT nT hkey Rt bl hjpos hhl hTf hTb hTl)

include hjpos hhl hSok hTf hTb hTl in
/-- **`he` at `εJ`**, from the stage caps and the tower caps (`|K| = p²`). -/
theorem wdJ_he (hK : Fintype.card K = gP ^ 2) (hcS : ∀ s, εS s ≤ εJ (.inl s))
    (hcf : ∀ k, εT k .first ≤ εJ (.inr (k, .first))) (hcb : ∀ k, εT k .bind ≤ εJ (.inr (k, .bind)))
    (hcl : ∀ k, εT k .later ≤ εJ (.inr (k, .later))) :
    ∀ w τ it, (wdJ U hbij hcard Rm h64 key kO domain hs hL off Wf hW hW64 b4 tag ioIn ioOut checkOpening Rp hP hdrSq
      h1 h2 fK Ap Zh sH eI Alk T mlk sh dt Dof nG m h21 h22 aIn aOut bIn bOut gT gS).e w τ it ≤ εJ w :=
  wdJT_he gS _ _ _ _ _ _ _ hSok
    (gBJ_ok U hbij hcard Rm h64 key kO domain hs hL off Wf hW hW64 b4 tag ioIn ioOut checkOpening Rp hP hdrSq h1 h2
      fK Ap Zh sH eI Alk T mlk sh dt Dof nG m h21 h22 aIn aOut bIn bOut gT εT nT hkey Rt bl hjpos hhl hTf hTb hTl)
    hcS (gBJ_cap b4 tag ioIn ioOut checkOpening Rp hP hdrSq h1 h2 εT hK hcf hcb hcl)

include hjpos hhl hSok hTf hTb hTl in
/-- **`hround`** in the bundle's form. -/
theorem wdJ_round :
    ∀ w P τ it, (wdJ U hbij hcard Rm h64 key kO domain hs hL off Wf hW hW64 b4 tag ioIn ioOut checkOpening Rp hP hdrSq
      h1 h2 fK Ap Zh sH eI Alk T mlk sh dt Dof nG m h21 h22 aIn aOut bIn bOut gT gS).inW w (τ.map Prod.fst) →
      (∃ hs' : List (ItF Rm (KsT key kO) L), τ.map Prod.fst = hs'.flatMap (stepsF Rm (KsT key kO) L off Wf hW hW64).items) →
      ¬ (wdJ U hbij hcard Rm h64 key kO domain hs hL off Wf hW hW64 b4 tag ioIn ioOut checkOpening Rp hP hdrSq
        h1 h2 fK Ap Zh sH eI Alk T mlk sh dt Dof nG m h21 h22 aIn aOut bIn bOut gT gS).St w P τ →
      (PMF.uniformOfFintype (Fin ((stepsF Rm (KsT key kO) L off Wf hW hW64).wd it) → Dig)).toOuterMeasure
        {b | (wdJ U hbij hcard Rm h64 key kO domain hs hL off Wf hW hW64 b4 tag ioIn ioOut checkOpening Rp hP hdrSq
          h1 h2 fK Ap Zh sH eI Alk T mlk sh dt Dof nG m h21 h22 aIn aOut bIn bOut gT gS).St w P
          (τ ++ (stepsF Rm (KsT key kO) L off Wf hW hW64).ents it (List.ofFn b))}
        ≤ (wdJ U hbij hcard Rm h64 key kO domain hs hL off Wf hW hW64 b4 tag ioIn ioOut checkOpening Rp hP hdrSq
          h1 h2 fK Ap Zh sH eI Alk T mlk sh dt Dof nG m h21 h22 aIn aOut bIn bOut gT gS).e w τ it :=
  wdJT_round gS _ (fJ Rm h64 key kO domain hs hL hkey) _ _ _ _ _ hSok
    (gBJ_ok U hbij hcard Rm h64 key kO domain hs hL off Wf hW hW64 b4 tag ioIn ioOut checkOpening Rp hP hdrSq h1 h2
      fK Ap Zh sH eI Alk T mlk sh dt Dof nG m h21 h22 aIn aOut bIn bOut gT εT nT hkey Rt bl hjpos hhl hTf hTb hTl)

include hjpos hhl hSok hTf hTb hTl in
/-- **`hstab`** in the bundle's form. -/
theorem wdJ_stab :
    ∀ w (H : QB L → Dig) (P P' : List (QB L × Dig)) (τ : List (ItF Rm (KsT key kO) L × Dig)) (qs : List (QB L)),
      ((fJ Rm h64 key kO domain hs hL hkey).toEnc
        ((wdJ U hbij hcard Rm h64 key kO domain hs hL off Wf hW hW64 b4 tag ioIn ioOut checkOpening Rp hP hdrSq
          h1 h2 fK Ap Zh sH eI Alk T mlk sh dt Dof nG m h21 h22 aIn aOut bIn bOut gT gS).root w)).Chain H τ qs →
      (wdJ U hbij hcard Rm h64 key kO domain hs hL off Wf hW hW64 b4 tag ioIn ioOut checkOpening Rp hP hdrSq
        h1 h2 fK Ap Zh sH eI Alk T mlk sh dt Dof nG m h21 h22 aIn aOut bIn bOut gT gS).inW w (τ.map Prod.fst) →
      (∀ y ∈ qs, y ∈ P.map Prod.fst) → P <+: P' → (∀ e ∈ P', e.2 = H e.1) →
      ((wdJ U hbij hcard Rm h64 key kO domain hs hL off Wf hW hW64 b4 tag ioIn ioOut checkOpening Rp hP hdrSq
        h1 h2 fK Ap Zh sH eI Alk T mlk sh dt Dof nG m h21 h22 aIn aOut bIn bOut gT gS).St w P τ ↔
        (wdJ U hbij hcard Rm h64 key kO domain hs hL off Wf hW hW64 b4 tag ioIn ioOut checkOpening Rp hP hdrSq
          h1 h2 fK Ap Zh sH eI Alk T mlk sh dt Dof nG m h21 h22 aIn aOut bIn bOut gT gS).St w P' τ)
      ∧ ∀ (it : ItF Rm (KsT key kO) L) (ds : List Dig),
        ((wdJ U hbij hcard Rm h64 key kO domain hs hL off Wf hW hW64 b4 tag ioIn ioOut checkOpening Rp hP hdrSq
          h1 h2 fK Ap Zh sH eI Alk T mlk sh dt Dof nG m h21 h22 aIn aOut bIn bOut gT gS).St w P
          (τ ++ (stepsF Rm (KsT key kO) L off Wf hW hW64).ents it ds) ↔
        (wdJ U hbij hcard Rm h64 key kO domain hs hL off Wf hW hW64 b4 tag ioIn ioOut checkOpening Rp hP hdrSq
          h1 h2 fK Ap Zh sH eI Alk T mlk sh dt Dof nG m h21 h22 aIn aOut bIn bOut gT gS).St w P'
          (τ ++ (stepsF Rm (KsT key kO) L off Wf hW hW64).ents it ds)) :=
  wdJT_stab gS _ (fJ Rm h64 key kO domain hs hL hkey) _ _ _ _ _ hSok
    (gBJ_ok U hbij hcard Rm h64 key kO domain hs hL off Wf hW hW64 b4 tag ioIn ioOut checkOpening Rp hP hdrSq h1 h2
      fK Ap Zh sH eI Alk T mlk sh dt Dof nG m h21 h22 aIn aOut bIn bOut gT εT nT hkey Rt bl hjpos hhl hTf hTb hTl)

end Asm

/-! ## Non-vacuity -/

section NonVac

/-- **Failure fixture**: a position past the header (`hdr.length + 2 + inLen + jBlksLen + 2`) is not inside it. -/
theorem fxPos_fail : ¬ (1 + 2 + 0 + 0 + 2 < 1 + 2 + 0 + 0 + 2) := by decide

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := (1 : ℕ) + 1 < 1 + 2 + 0 + 0 + 2
  honestAccepts _ := ¬ (1 + 2 + 0 + 0 + 2 < 1 + 2 + 0 + 0 + 2)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), by show (1 : ℕ) + 1 < 1 + 2 + 0 + 0 + 2; decide, fxPos_fail⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.WdJ
