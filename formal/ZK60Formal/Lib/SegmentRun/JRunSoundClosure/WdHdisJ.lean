/-
Profile J (`w16b6j-dev-v1`), lane J7 instance (D108), the window family at J, part 14: **the bundle's `hdis` for J's
bounded family `WdOkJ.wdBJ` at the spans `loJ`/`hiJ`**.

* **`hgO_J`**: OUT-C's two stage windows (`GsOkJ.gSJc`, LogUp from `hdrO + 1`, slots and define from `hdrO + 8`) read
  only chains of at least `hdrO + 1` items;
* **`htopJ`**: every block's span ends at or before `Rt.hdrLen bl blocks` (`WdOkJ.jBlksLen_mono`), so below the OUT-C
  start once `Rt.hdrLen bl blocks ≤ hdrO + 1`;
* **`wdBJ_hdis`**: the bundle's `hdis` on the run root `JRootT.run` for `wdBJ … hiJ`: `HdisJ.wdB_hdis` with
  `HdisJ.gBJ_rg` at `loJ`/`hiJ` (`loJ k = (b4 k).hdrLen` by the pin `hhl`), the bind window from `loJ k` on (`hgb`),
  OUT-C from `hdrO + 1` on, the spans ordered (`WdOkJ.hrgJ`).

Premises (public position facts, none carrying a conclusion): `hhl` (block `k`'s header length is J's schedule's),
`eI k ≤ hiJ k` (block `k`'s run-root windows end inside its span), the bind window's entries from `loJ k` on (at
`GtJ.gTJ`: `GtJ.gTJ_bind_rg` and `loJ k ≤ a₁ k − 1`), `Rt.hdrLen bl blocks ≤ hdrO + 1`.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at `bl = 3` the spans end at the last block's header length
(`fxTop`); failure fixture `fxTop_fail`: a later span end exceeds an earlier block's bound (monotonicity is
load-bearing). No new probability bound.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.WdOkJ
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.WdHdisJ

open ZK60 ZK60.Sound ZK60.Exec
open ZK60.Exec.Block
open ZK60.J ZK60.J.Blk ZK60.J.Run
open ZK60.Exec.StageV ZK60.Exec.StageCheck
open ZK60.Exec.Link (ogStage)
open ZK60.ProtocolClassify
open ZK60.Circuit (gP GF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (Wins ChainEncF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF forestJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJT (JRootT KsT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBind (JBW8 JWin5)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBStW (JStW4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBSeg (sgJB)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Base (BlkInst4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WdJ (gBJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.HdisJ (wdB wdB_hdis gBJ_rg)
open ZK60.Lib.SegmentRun.JRunSoundClosure.GsOkJ (gSJc)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WdOkJ (wdBJ loJ hiJ hrgJ jBlksLen_mono)
open ZK60.Exec.Block.Join.W16U1.Look (SgIxU1 PrIxU1 TbIxU1)
open scoped ENNReal

/-! ## 1. Every span below the OUT-C start -/

section Top

variable {L : ℕ} {key : Option Dig} {domain : List UInt8} {E' Bytes InSeg OutSeg Blk WideClaims JointProof : Type}
  {Ee : (QB L → Dig) → Entry (jSig E' Bytes InSeg OutSeg Blk WideClaims JointProof)}
  {Re : (QB L → Dig) → RunSteps (jSig E' Bytes InSeg OutSeg Blk WideClaims JointProof)}
  {Ie : (QB L → Dig) → StageSteps (jSig E' Bytes InSeg OutSeg Blk WideClaims JointProof)}
  (Rt : JRt key domain L Ee Re Ie) (bl : ℕ → ℕ)

/-- **Every block's span ends at or before the last block's header length.** -/
theorem hiJ_le_top : ∀ k : Fin blocks, hiJ Rt bl k.1 ≤ Rt.hdrLen bl blocks := by
  intro k
  have := jBlksLen_mono bl (show k.1 + 1 ≤ blocks from k.2)
  unfold hiJ JRt.hdrLen
  omega

/-- **`htop`** at any OUT-C start `loT ≥ Rt.hdrLen bl blocks`. -/
theorem htopJ (loT : ℕ) (htop : Rt.hdrLen bl blocks ≤ loT) : ∀ k : Fin blocks, hiJ Rt bl k.1 ≤ loT :=
  fun k => (hiJ_le_top Rt bl k).trans htop

end Top

/-! ## 2. `hdis` at J -/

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
variable (tagS : MTag) {βI βO : Type} (ApS : OC (QB L) Dig α) (fI : α → βI) (opsI : βI → List Op) (fO : α → βO)
  (opsO : βO → List Op) (N : ℕ)
variable (Vi : IncV) (Epad : Fin Rp.inp.V → (Fin 12 → Bool) → GF)
  (xJ : List (QB L × Dig) → Option (List UInt8) → ℕ → K) (pos H : ℕ) (P0I : Block.BlockParams) (n0I rAI rHI SI : ℕ)
variable (O : OutcPub) (hdrO sHL sHD : ℕ) (P0O : Block.BlockParams) (Vo : OutcV) (n0O rAO rHO SO : ℕ)

/-- J's stage components on the run root (stage key `key`), as in `WdOkJ`. -/
local notation "gSc" => gSJc U hbij tagS h64 Rm (KsT key kO) key (Or.inl rfl) domain hs hL off Wf hW hW64 JRootT.run
  ApS fI opsI fO opsO N Rp Vi Epad xJ pos H P0I n0I rAI rHI SI O hdrO sHL sHD P0O Vo n0O rAO rHO SO

/-- **OUT-C's windows read only chains of at least `hdrO + 1` items.** -/
theorem hgO_J : ∀ (s : JStW4) (its : List (ItF Rm (KsT key kO) L)), (s = .outLk ∨ s = .outSd) →
    (gSc s).inW () its → hdrO + 1 ≤ its.length := by
  rintro s its (rfl | rfl) hin
  · exact hin
  · have h : hdrO + 8 ≤ its.length := hin
    omega

variable {E' Bytes InSeg OutSeg Blk WideClaims JointProof : Type}
  {Ee : (QB L → Dig) → Entry (jSig E' Bytes InSeg OutSeg Blk WideClaims JointProof)}
  {Re : (QB L → Dig) → RunSteps (jSig E' Bytes InSeg OutSeg Blk WideClaims JointProof)}
  {Ie : (QB L → Dig) → StageSteps (jSig E' Bytes InSeg OutSeg Blk WideClaims JointProof)}
  (Rt : JRt key domain L Ee Re Ie) (bl : ℕ → ℕ) (hhl : ∀ k, (b4 k).hdrLen = Rt.hdrLen bl k)

include hhl in
/-- **THE BUNDLE'S `hdis` AT J**: on the run root, two windows whose ranges meet a common chain lie in the same
segment, for J's bounded family at the spans `loJ`/`hiJ`. -/
theorem wdBJ_hdis (hei : ∀ k, eI k ≤ hiJ Rt bl k)
    (hgb : ∀ (k : Fin blocks) (its : List (ItF Rm (KsT key kO) L)), (gT k .bind).inW () its →
      loJ Rt bl k.1 ≤ its.length)
    (htop : Rt.hdrLen bl blocks ≤ hdrO + 1) :
    ∀ (τ : List (ItF Rm (KsT key kO) L × Dig)) w w' a b,
      (wdBJ U hbij hcard Rm h64 key kO domain hs hL off Wf hW hW64 b4 tag ioIn ioOut checkOpening Rp hP hdrSq h1 h2
        fK Ap Zh sH eI Alk T mlk sh dt Dof nG m h21 h22 aIn aOut bIn bOut gT tagS ApS fI opsI fO opsO N Vi Epad xJ
        pos H P0I n0I rAI rHI SI O hdrO sHL sHD P0O Vo n0O rAO rHO SO (hiJ Rt bl)).root w = JRootT.run →
      (wdBJ U hbij hcard Rm h64 key kO domain hs hL off Wf hW hW64 b4 tag ioIn ioOut checkOpening Rp hP hdrSq h1 h2
        fK Ap Zh sH eI Alk T mlk sh dt Dof nG m h21 h22 aIn aOut bIn bOut gT tagS ApS fI opsI fO opsO N Vi Epad xJ
        pos H P0I n0I rAI rHI SI O hdrO sHL sHD P0O Vo n0O rAO rHO SO (hiJ Rt bl)).root w' = JRootT.run →
      sgJB w = some a → sgJB w' = some b →
      (wdBJ U hbij hcard Rm h64 key kO domain hs hL off Wf hW hW64 b4 tag ioIn ioOut checkOpening Rp hP hdrSq h1 h2
        fK Ap Zh sH eI Alk T mlk sh dt Dof nG m h21 h22 aIn aOut bIn bOut gT tagS ApS fI opsI fO opsO N Vi Epad xJ
        pos H P0I n0I rAI rHI SI O hdrO sHL sHD P0O Vo n0O rAO rHO SO (hiJ Rt bl)).inW w (τ.map Prod.fst) →
      (wdBJ U hbij hcard Rm h64 key kO domain hs hL off Wf hW hW64 b4 tag ioIn ioOut checkOpening Rp hP hdrSq h1 h2
        fK Ap Zh sH eI Alk T mlk sh dt Dof nG m h21 h22 aIn aOut bIn bOut gT tagS ApS fI opsI fO opsO N Vi Epad xJ
        pos H P0I n0I rAI rHI SI O hdrO sHL sHD P0O Vo n0O rAO rHO SO (hiJ Rt bl)).inW w' (τ.map Prod.fst) →
      a = b := fun τ =>
  wdB_hdis (gSc)
    (gBJ U hbij hcard Rm h64 key kO domain hs hL off Wf hW hW64 b4 tag ioIn ioOut checkOpening Rp hP hdrSq h1 h2
      fK Ap Zh sH eI Alk T mlk sh dt Dof nG m h21 h22 aIn aOut bIn bOut gT)
    JRootT.run (loJ Rt bl) (hiJ Rt bl) (hdrO + 1)
    (gBJ_rg U hbij hcard Rm h64 key kO domain hs hL off Wf hW hW64 b4 tag ioIn ioOut checkOpening Rp hP hdrSq h1 h2
      fK Ap Zh sH eI Alk T mlk sh dt Dof nG m h21 h22 aIn aOut bIn bOut gT (loJ Rt bl) (hiJ Rt bl)
      (fun k => (hhl k).ge) hei)
    hgb
    (hgO_J U hbij Rm h64 key kO domain hs hL off Wf hW hW64 Rp tagS ApS fI opsI fO opsO N Vi Epad xJ pos H P0I n0I rAI
      rHI SI O hdrO sHL sHD P0O Vo n0O rAO rHO SO)
    (hrgJ Rt bl) (htopJ Rt bl (hdrO + 1) htop) τ

end Asm

/-! ## Non-vacuity -/

section NonVac

/-- **Fixture**: at block length `3` the span ends `jBlksLen 3 (k + 1)` stay at or below `jBlksLen 3 2`. -/
theorem fxTop : jBlksLen (fun _ => 3) 1 ≤ jBlksLen (fun _ => 3) 2 ∧ jBlksLen (fun _ => 3) 2 ≤ jBlksLen (fun _ => 3) 2 :=
  ⟨jBlksLen_mono _ (by decide), le_rfl⟩

/-- **Failure fixture**: a later block's span end is NOT below an earlier block's (`jBlksLen` grows strictly). -/
theorem fxTop_fail : ¬ (jBlksLen (fun _ => 3) 2 ≤ jBlksLen (fun _ => 3) 1) := by decide

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := jBlksLen (fun _ => 3) 1 ≤ jBlksLen (fun _ => 3) 2
  honestAccepts _ := ¬ (jBlksLen (fun _ => 3) 2 ≤ jBlksLen (fun _ => 3) 1)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), fxTop.1, fxTop_fail⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.WdHdisJ
