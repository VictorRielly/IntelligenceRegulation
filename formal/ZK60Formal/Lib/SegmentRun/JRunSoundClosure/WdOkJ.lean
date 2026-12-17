/-
Profile J (`w16b6j-dev-v1`), lane J7 instance (D108), the window family at J, part 11: **the whole bounded family
`HdisJ.wdB` at J's stage components (`GsOkJ.gSJc`) and block windows (`WdJ.gBJ`) is `WinOK`**, with the bundle's
`hroot`, `he`, `hround`, `hstab` from it.

* **`wdBJ`**: `HdisJ.wdB (gSJc …) (gBJ … gT) hi` on J's forest roots (`JRootT.run` for the stage components and the
  run-root block kinds, the tower root where `gT` puts the tower kinds);
* **`εTJ`**: the tower kinds' caps at `εJ` (the caps `TwOkJ.winOK_ctJ`, `winOK_bindV`, `winOK_ljV` prove);
* **`wdBJ_ok`**: every window of `wdBJ` is `WinOK` at `(εOfJ εSJ (εBJ … εTJ), nOfJ (nSJ N) (nBJ eI nT))`: the stage
  components by `GsOkJ.gSJc_ok` (every `Rbr`, `VwLoc` and position premise already discharged), the block kinds by
  `WdJ.wdJ_ok`, the bind windows' cut at `hi` by `HdisJ.wdB_ok`;
* **`nTB`**, **`nTB_bind_lt`**: the bind window's heads bound set to `hi k − 1`, so the cut premise
  `nT k .bind < hi k` holds whenever `0 < hi k`;
* **`loJ`**, **`hiJ`** (`lo k := Rt.hdrLen bl k`, `hi k := lo (k + 1)`): `hiJ_pos`, **`hrgJ`** (the bundle's `hrg`:
  `k₁ < k₂ → hi k₁ ≤ lo k₂`, from `jBlksLen_mono`);
* **`wdBJ_okJ`**: `wdBJ_ok` at `hi := hiJ`, `nT := nTB nT0 hiJ` (the cut premise discharged);
* **`wdBJ_root`**, **`wdBJ_he`**, **`wdBJ_round`**, **`wdBJ_stab`**: the bundle's `hroot` (at `cR := JRootT.run`,
  `cT := JRootT.tower`), `he` (at `εJ`, `|K| = p²`), `hround`, `hstab`.

Premises left (public instance facts, none carrying a conclusion): `GsOkJ.gSJc_ok`'s (`off key = 0`, the root before
the stage starts, the schedules' header bounds, `StgSame`, `lt ≤ ogStage.lc`, IN-C's `V ≤ 2^17`, the stage numbers,
`U² = 7`); `WdJ`'s pins (`hjpos`, `hhl`); the tower kinds' `WinOK` at `εTJ` (each is `TwOkJ.winOK_ctJ` /
`winOK_bindV` / `winOK_ljV` at the block's tower data, whose window-level position facts stay there); the tower
kinds' roots. The bind window's heads bound `hi k − 1` is the `hhb` premise `TwOkJ.winOK_bindV` takes at `n := hi k − 1`:
the bind window's heads stay inside block `k`'s span.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `nTB` meets the cut at `hi = 5` and the spans at two blocks are
ordered; failure fixture `fxCut_fail`: at `hi = 0` the cut premise fails (`0 < hi` is load-bearing). No new
probability bound.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.HdisJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.GsOkJ
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.WdOkJ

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
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBWd (WinOK wd_round wd_stab)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBind (JBW8 JWin5)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBStW (JStW4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBForest (rtJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJ (εJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Base (BlkInst4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WdAsmJ (εOfJ nOfJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WdJ (gBJ εBJ nBJ fJ wdJ_ok wdJ_he wdJ_root)
open ZK60.Lib.SegmentRun.JRunSoundClosure.HdisJ (wdB wdB_ok)
open ZK60.Lib.SegmentRun.JRunSoundClosure.GsJ (εSJ nSJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.GsOkJ (gSJc gSJc_ok gSJc_root gSJc_cap)
open ZK60.Exec.Block.Join.W16U1.Look (SgIxU1 PrIxU1 TbIxU1)
open scoped ENNReal

/-! ## 1. The bind cut and J's spans -/

/-- **The heads bounds with the bind window's at `hi k − 1`.** -/
def nTB (nT : Fin blocks → JBW8 → ℕ) (hi : ℕ → ℕ) (k : Fin blocks) : JBW8 → ℕ
  | .bind => hi k.1 - 1
  | j => nT k j

/-- **The cut premise** `nT k .bind < hi k` at `nTB`, whenever every span end is positive. -/
theorem nTB_bind_lt (nT : Fin blocks → JBW8 → ℕ) (hi : ℕ → ℕ) (hhi : ∀ k : Fin blocks, 0 < hi k.1) :
    ∀ k : Fin blocks, nTB nT hi k .bind < hi k.1 := by
  intro k
  show hi k.1 - 1 < hi k.1
  have := hhi k
  omega

theorem jBlksLen_mono (bl : ℕ → ℕ) {a b : ℕ} (h : a ≤ b) : jBlksLen bl a ≤ jBlksLen bl b := by
  induction b, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih =>
    show jBlksLen bl a ≤ jBlksLen bl n + (2 + bl n)
    omega

section Spans

variable {L : ℕ} {key : Option Dig} {domain : List UInt8} {E' Bytes InSeg OutSeg Blk WideClaims JointProof : Type}
  {Ee : (QB L → Dig) → Entry (jSig E' Bytes InSeg OutSeg Blk WideClaims JointProof)}
  {Re : (QB L → Dig) → RunSteps (jSig E' Bytes InSeg OutSeg Blk WideClaims JointProof)}
  {Ie : (QB L → Dig) → StageSteps (jSig E' Bytes InSeg OutSeg Blk WideClaims JointProof)}
  (Rt : JRt key domain L Ee Re Ie) (bl : ℕ → ℕ)

/-- Block `k`'s span start at J: its header length. -/
def loJ (k : ℕ) : ℕ := Rt.hdrLen bl k

/-- Block `k`'s span end at J: the next block's start. -/
def hiJ (k : ℕ) : ℕ := Rt.hdrLen bl (k + 1)

theorem hiJ_pos : ∀ k : Fin blocks, 0 < hiJ Rt bl k.1 := by
  intro k
  unfold hiJ JRt.hdrLen
  omega

/-- **The bundle's `hrg` at J's spans.** -/
theorem hrgJ : ∀ k₁ k₂, k₁ < k₂ → hiJ Rt bl k₁ ≤ loJ Rt bl k₂ := by
  intro k₁ k₂ h
  unfold hiJ loJ JRt.hdrLen
  have := jBlksLen_mono bl (show k₁ + 1 ≤ k₂ from h)
  omega

end Spans

/-! ## 2. The whole family at J -/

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
variable (hi : ℕ → ℕ)

/-- J's stage components on the run root (stage key `key`). -/
local notation "gSc" => gSJc U hbij tagS h64 Rm (KsT key kO) key (Or.inl rfl) domain hs hL off Wf hW hW64 JRootT.run
  ApS fI opsI fO opsO N Rp Vi Epad xJ pos H P0I n0I rAI rHI SI O hdrO sHL sHD P0O Vo n0O rAO rHO SO

/-- J's block windows. -/
local notation "gBc" => gBJ U hbij hcard Rm h64 key kO domain hs hL off Wf hW hW64 b4 tag ioIn ioOut checkOpening Rp hP
  hdrSq h1 h2 fK Ap Zh sH eI Alk T mlk sh dt Dof nG m h21 h22 aIn aOut bIn bOut gT

/-- **J's bounded window family** (the bundle's `Wd`): the stage components at the covers' parameters, the block
windows, the bind windows cut at `hi`. -/
noncomputable def wdBJ : Wins JWin5 JRootT (ItF Rm (KsT key kO) L) (QB L) Dig α := wdB (gSc) (gBc) hi

/-- **The tower kinds' caps** at `εJ`. -/
noncomputable def εTJ (k : Fin blocks) (j : JBW8) : ℝ≥0∞ := εJ (.inr (k, j))

variable (nT : Fin blocks → JBW8 → ℕ) (hkey : key ≠ some kO)
variable {E' Bytes InSeg OutSeg Blk WideClaims JointProof : Type}
  {Ee : (QB L → Dig) → Entry (jSig E' Bytes InSeg OutSeg Blk WideClaims JointProof)}
  {Re : (QB L → Dig) → RunSteps (jSig E' Bytes InSeg OutSeg Blk WideClaims JointProof)}
  {Ie : (QB L → Dig) → StageSteps (jSig E' Bytes InSeg OutSeg Blk WideClaims JointProof)}
  (Rt : JRt key domain L Ee Re Ie) (bl : ℕ → ℕ) (hjpos : ∀ k, (b4 k).jpos = Rt.hdr.length + 1)
  (hhl : ∀ k, (b4 k).hdrLen = Rt.hdrLen bl k)
variable (hU : U ^ 2 = algebraMap GF K 7) (hoff : off key = 0) (hpI : pos < H + 1) (hn0I : n0I ≤ H + 20)
  (hV : Rp.inp.V ≤ 2 ^ 17) (cx : IncCtx) (hPin : ∀ cx, StgSame P0I (Vi.bp cx)) (hlcI : Vi.pub.lt ≤ ogStage.lc)
  (hlw8 : clog2 Vi.pub.inEpWords = 8) (hti : Vi.pub.tiLog = 12) (hvoc : Vi.pub.vocLog = 17) (hltI : Vi.pub.lt = 12)
  (hPO : StgSame P0O Vo.bp) (hlcO : Vo.pub.lt ≤ ogStage.lc) (hdB : Vo.pub.dBits = 12) (hllo : Vo.pub.llo = 12)
  (hldo : Vo.pub.ldo = 12) (hltab : Vo.pub.ltab = 12) (hltO : Vo.pub.lt = 12) (hpO : pos < hdrO + 8)
  (hn0O : n0O ≤ hdrO + 8)
variable (hTf : ∀ k, WinOK (fJ Rm h64 key kO domain hs hL hkey) (stepsF Rm (KsT key kO) L off Wf hW hW64) (gT k .first)
    (εTJ k .first) (nT k .first) ())
  (hTb : ∀ k, WinOK (fJ Rm h64 key kO domain hs hL hkey) (stepsF Rm (KsT key kO) L off Wf hW hW64) (gT k .bind)
    (εTJ k .bind) (nT k .bind) ())
  (hTl : ∀ k, WinOK (fJ Rm h64 key kO domain hs hL hkey) (stepsF Rm (KsT key kO) L off Wf hW hW64) (gT k .later)
    (εTJ k .later) (nT k .later) ())

include hU hoff hpI hn0I hV cx hPin hlcI hlw8 hti hvoc hltI hPO hlcO hdB hllo hldo hltab hltO hpO hn0O in
/-- The stage components' `WinOK` at the covers' parameters, on the run root. -/
theorem gSc_ok : ∀ s, WinOK (fJ Rm h64 key kO domain hs hL hkey) (stepsF Rm (KsT key kO) L off Wf hW hW64) (gSc s)
    (εSJ s) (nSJ N s) () :=
  gSJc_ok U hbij tagS h64 Rm (KsT key kO) key (Or.inl rfl) domain hs hL off Wf hW hW64 JRootT.run ApS fI opsI fO opsO N
    Rp Vi Epad xJ pos H P0I n0I rAI rHI SI O hdrO sHL sHD P0O Vo n0O rAO rHO SO hU _ _ _ rfl hoff hpI hn0I hV cx hPin
    hlcI hlw8 hti hvoc hltI hPO hlcO hdB hllo hldo hltab hltO hpO hn0O

include hjpos hhl hU hoff hpI hn0I hV cx hPin hlcI hlw8 hti hvoc hltI hPO hlcO hdB hllo hldo hltab hltO hpO hn0O
  hTf hTb hTl in
/-- **EVERY WINDOW OF J'S BOUNDED FAMILY IS `WinOK`**, when each bind window's heads carry fewer than `hi k` items. -/
theorem wdBJ_ok (hnb : ∀ k : Fin blocks, nT k .bind < hi k.1) :
    ∀ w, WinOK (fJ Rm h64 key kO domain hs hL hkey) (stepsF Rm (KsT key kO) L off Wf hW hW64)
      (wdBJ U hbij hcard Rm h64 key kO domain hs hL off Wf hW hW64 b4 tag ioIn ioOut checkOpening Rp hP hdrSq h1 h2
        fK Ap Zh sH eI Alk T mlk sh dt Dof nG m h21 h22 aIn aOut bIn bOut gT tagS ApS fI opsI fO opsO N Vi Epad xJ
        pos H P0I n0I rAI rHI SI O hdrO sHL sHD P0O Vo n0O rAO rHO SO hi)
      (εOfJ εSJ (εBJ b4 tag ioIn ioOut checkOpening Rp hP hdrSq h1 h2 εTJ) w) (nOfJ (nSJ N) (nBJ eI nT) w) w :=
  wdB_ok (gSc) (gBc) hi (fJ Rm h64 key kO domain hs hL hkey) (stepsF Rm (KsT key kO) L off Wf hW hW64) _ _
    (wdJ_ok U hbij hcard Rm h64 key kO domain hs hL off Wf hW hW64 b4 tag ioIn ioOut checkOpening Rp hP hdrSq h1 h2
      fK Ap Zh sH eI Alk T mlk sh dt Dof nG m h21 h22 aIn aOut bIn bOut gT (gSc) εTJ nT εSJ (nSJ N) hkey Rt bl
      hjpos hhl
      (gSc_ok U hbij Rm h64 key kO domain hs hL off Wf hW hW64 Rp tagS ApS fI opsI fO opsO N Vi Epad xJ pos H P0I n0I
        rAI rHI SI O hdrO sHL sHD P0O Vo n0O rAO rHO SO hkey hU hoff hpI hn0I hV cx hPin hlcI hlw8 hti hvoc hltI hPO
        hlcO hdB hllo hldo hltab hltO hpO hn0O)
      hTf hTb hTl)
    hnb

include hjpos hhl hU hoff hpI hn0I hV cx hPin hlcI hlw8 hti hvoc hltI hPO hlcO hdB hllo hldo hltab hltO hpO hn0O
  hTf hTb hTl in
/-- **`hround`** in the bundle's form. -/
theorem wdBJ_round (hnb : ∀ k : Fin blocks, nT k .bind < hi k.1) :
    ∀ w P τ it, (wdBJ U hbij hcard Rm h64 key kO domain hs hL off Wf hW hW64 b4 tag ioIn ioOut checkOpening Rp hP hdrSq
      h1 h2 fK Ap Zh sH eI Alk T mlk sh dt Dof nG m h21 h22 aIn aOut bIn bOut gT tagS ApS fI opsI fO opsO N Vi Epad
      xJ pos H P0I n0I rAI rHI SI O hdrO sHL sHD P0O Vo n0O rAO rHO SO hi).inW w (τ.map Prod.fst) →
      (∃ hs' : List (ItF Rm (KsT key kO) L),
        τ.map Prod.fst = hs'.flatMap (stepsF Rm (KsT key kO) L off Wf hW hW64).items) →
      ¬ (wdBJ U hbij hcard Rm h64 key kO domain hs hL off Wf hW hW64 b4 tag ioIn ioOut checkOpening Rp hP hdrSq
        h1 h2 fK Ap Zh sH eI Alk T mlk sh dt Dof nG m h21 h22 aIn aOut bIn bOut gT tagS ApS fI opsI fO opsO N Vi Epad
        xJ pos H P0I n0I rAI rHI SI O hdrO sHL sHD P0O Vo n0O rAO rHO SO hi).St w P τ →
      (PMF.uniformOfFintype (Fin ((stepsF Rm (KsT key kO) L off Wf hW hW64).wd it) → Dig)).toOuterMeasure
        {b | (wdBJ U hbij hcard Rm h64 key kO domain hs hL off Wf hW hW64 b4 tag ioIn ioOut checkOpening Rp hP hdrSq
          h1 h2 fK Ap Zh sH eI Alk T mlk sh dt Dof nG m h21 h22 aIn aOut bIn bOut gT tagS ApS fI opsI fO opsO N Vi
          Epad xJ pos H P0I n0I rAI rHI SI O hdrO sHL sHD P0O Vo n0O rAO rHO SO hi).St w P
          (τ ++ (stepsF Rm (KsT key kO) L off Wf hW hW64).ents it (List.ofFn b))}
        ≤ (wdBJ U hbij hcard Rm h64 key kO domain hs hL off Wf hW hW64 b4 tag ioIn ioOut checkOpening Rp hP hdrSq
          h1 h2 fK Ap Zh sH eI Alk T mlk sh dt Dof nG m h21 h22 aIn aOut bIn bOut gT tagS ApS fI opsI fO opsO N Vi
          Epad xJ pos H P0I n0I rAI rHI SI O hdrO sHL sHD P0O Vo n0O rAO rHO SO hi).e w τ it :=
  wd_round (fJ Rm h64 key kO domain hs hL hkey) (stepsF Rm (KsT key kO) L off Wf hW hW64) _ _ _
    (wdBJ_ok U hbij hcard Rm h64 key kO domain hs hL off Wf hW hW64 b4 tag ioIn ioOut checkOpening Rp hP hdrSq h1 h2
      fK Ap Zh sH eI Alk T mlk sh dt Dof nG m h21 h22 aIn aOut bIn bOut gT tagS ApS fI opsI fO opsO N Vi Epad xJ pos
      H P0I n0I rAI rHI SI O hdrO sHL sHD P0O Vo n0O rAO rHO SO hi nT hkey Rt bl hjpos hhl hU hoff hpI hn0I hV cx
      hPin hlcI hlw8 hti hvoc hltI hPO hlcO hdB hllo hldo hltab hltO hpO hn0O hTf hTb hTl hnb)

include hjpos hhl hU hoff hpI hn0I hV cx hPin hlcI hlw8 hti hvoc hltI hPO hlcO hdB hllo hldo hltab hltO hpO hn0O
  hTf hTb hTl in
/-- **`hstab`** in the bundle's form. -/
theorem wdBJ_stab (hnb : ∀ k : Fin blocks, nT k .bind < hi k.1) :
    ∀ w (Hh : QB L → Dig) (P P' : List (QB L × Dig)) (τ : List (ItF Rm (KsT key kO) L × Dig)) (qs : List (QB L)),
      ((fJ Rm h64 key kO domain hs hL hkey).toEnc
        ((wdBJ U hbij hcard Rm h64 key kO domain hs hL off Wf hW hW64 b4 tag ioIn ioOut checkOpening Rp hP hdrSq
          h1 h2 fK Ap Zh sH eI Alk T mlk sh dt Dof nG m h21 h22 aIn aOut bIn bOut gT tagS ApS fI opsI fO opsO N Vi
          Epad xJ pos H P0I n0I rAI rHI SI O hdrO sHL sHD P0O Vo n0O rAO rHO SO hi).root w)).Chain Hh τ qs →
      (wdBJ U hbij hcard Rm h64 key kO domain hs hL off Wf hW hW64 b4 tag ioIn ioOut checkOpening Rp hP hdrSq
        h1 h2 fK Ap Zh sH eI Alk T mlk sh dt Dof nG m h21 h22 aIn aOut bIn bOut gT tagS ApS fI opsI fO opsO N Vi Epad
        xJ pos H P0I n0I rAI rHI SI O hdrO sHL sHD P0O Vo n0O rAO rHO SO hi).inW w (τ.map Prod.fst) →
      (∀ y ∈ qs, y ∈ P.map Prod.fst) → P <+: P' → (∀ e ∈ P', e.2 = Hh e.1) →
      ((wdBJ U hbij hcard Rm h64 key kO domain hs hL off Wf hW hW64 b4 tag ioIn ioOut checkOpening Rp hP hdrSq
        h1 h2 fK Ap Zh sH eI Alk T mlk sh dt Dof nG m h21 h22 aIn aOut bIn bOut gT tagS ApS fI opsI fO opsO N Vi Epad
        xJ pos H P0I n0I rAI rHI SI O hdrO sHL sHD P0O Vo n0O rAO rHO SO hi).St w P τ ↔
        (wdBJ U hbij hcard Rm h64 key kO domain hs hL off Wf hW hW64 b4 tag ioIn ioOut checkOpening Rp hP hdrSq
          h1 h2 fK Ap Zh sH eI Alk T mlk sh dt Dof nG m h21 h22 aIn aOut bIn bOut gT tagS ApS fI opsI fO opsO N Vi
          Epad xJ pos H P0I n0I rAI rHI SI O hdrO sHL sHD P0O Vo n0O rAO rHO SO hi).St w P' τ)
      ∧ ∀ (it : ItF Rm (KsT key kO) L) (ds : List Dig),
        ((wdBJ U hbij hcard Rm h64 key kO domain hs hL off Wf hW hW64 b4 tag ioIn ioOut checkOpening Rp hP hdrSq
          h1 h2 fK Ap Zh sH eI Alk T mlk sh dt Dof nG m h21 h22 aIn aOut bIn bOut gT tagS ApS fI opsI fO opsO N Vi
          Epad xJ pos H P0I n0I rAI rHI SI O hdrO sHL sHD P0O Vo n0O rAO rHO SO hi).St w P
          (τ ++ (stepsF Rm (KsT key kO) L off Wf hW hW64).ents it ds) ↔
        (wdBJ U hbij hcard Rm h64 key kO domain hs hL off Wf hW hW64 b4 tag ioIn ioOut checkOpening Rp hP hdrSq
          h1 h2 fK Ap Zh sH eI Alk T mlk sh dt Dof nG m h21 h22 aIn aOut bIn bOut gT tagS ApS fI opsI fO opsO N Vi
          Epad xJ pos H P0I n0I rAI rHI SI O hdrO sHL sHD P0O Vo n0O rAO rHO SO hi).St w P'
          (τ ++ (stepsF Rm (KsT key kO) L off Wf hW hW64).ents it ds)) :=
  wd_stab (fJ Rm h64 key kO domain hs hL hkey) (stepsF Rm (KsT key kO) L off Wf hW hW64) _ _ _
    (wdBJ_ok U hbij hcard Rm h64 key kO domain hs hL off Wf hW hW64 b4 tag ioIn ioOut checkOpening Rp hP hdrSq h1 h2
      fK Ap Zh sH eI Alk T mlk sh dt Dof nG m h21 h22 aIn aOut bIn bOut gT tagS ApS fI opsI fO opsO N Vi Epad xJ pos
      H P0I n0I rAI rHI SI O hdrO sHL sHD P0O Vo n0O rAO rHO SO hi nT hkey Rt bl hjpos hhl hU hoff hpI hn0I hV cx
      hPin hlcI hlw8 hti hvoc hltI hPO hlcO hdB hllo hldo hltab hltO hpO hn0O hTf hTb hTl hnb)

include hjpos hhl hU hoff hpI hn0I hV cx hPin hlcI hlw8 hti hvoc hltI hPO hlcO hdB hllo hldo hltab hltO hpO hn0O
  hTf hTb hTl in
/-- **`he` at `εJ`** (`|K| = p²`). -/
theorem wdBJ_he (hK : Fintype.card K = gP ^ 2) :
    ∀ w τ it, (wdBJ U hbij hcard Rm h64 key kO domain hs hL off Wf hW hW64 b4 tag ioIn ioOut checkOpening Rp hP
      hdrSq h1 h2 fK Ap Zh sH eI Alk T mlk sh dt Dof nG m h21 h22 aIn aOut bIn bOut gT tagS ApS fI opsI fO opsO N Vi
      Epad xJ pos H P0I n0I rAI rHI SI O hdrO sHL sHD P0O Vo n0O rAO rHO SO hi).e w τ it ≤ εJ w :=
  wdJ_he U hbij hcard Rm h64 key kO domain hs hL off Wf hW hW64 b4 tag ioIn ioOut checkOpening Rp hP hdrSq h1 h2
    fK Ap Zh sH eI Alk T mlk sh dt Dof nG m h21 h22 aIn aOut bIn bOut gT (gSc) εTJ nT εSJ (nSJ N) hkey Rt bl
    hjpos hhl
    (gSc_ok U hbij Rm h64 key kO domain hs hL off Wf hW hW64 Rp tagS ApS fI opsI fO opsO N Vi Epad xJ pos H P0I n0I
      rAI rHI SI O hdrO sHL sHD P0O Vo n0O rAO rHO SO hkey hU hoff hpI hn0I hV cx hPin hlcI hlw8 hti hvoc hltI hPO
      hlcO hdB hllo hldo hltab hltO hpO hn0O)
    hTf hTb hTl hK gSJc_cap (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => le_rfl)

/-- **`hroot`** at `cR := JRootT.run`, `cT := JRootT.tower`. -/
theorem wdBJ_root (hTfr : ∀ k, (gT k .first).root () = JRootT.tower) (hTbr : ∀ k, (gT k .bind).root () = JRootT.run)
    (hTlr : ∀ k, (gT k .later).root () = JRootT.tower) :
    ∀ w, (wdBJ U hbij hcard Rm h64 key kO domain hs hL off Wf hW hW64 b4 tag ioIn ioOut checkOpening Rp hP hdrSq h1
      h2 fK Ap Zh sH eI Alk T mlk sh dt Dof nG m h21 h22 aIn aOut bIn bOut gT tagS ApS fI opsI fO opsO N Vi Epad xJ
      pos H P0I n0I rAI rHI SI O hdrO sHL sHD P0O Vo n0O rAO rHO SO hi).root w = rtJ JRootT.run JRootT.tower w :=
  wdJ_root U hbij hcard Rm h64 key kO domain hs hL off Wf hW hW64 b4 tag ioIn ioOut checkOpening Rp hP hdrSq h1 h2
    fK Ap Zh sH eI Alk T mlk sh dt Dof nG m h21 h22 aIn aOut bIn bOut gT (gSc)
    (gSJc_root U hbij tagS h64 Rm (KsT key kO) key (Or.inl rfl) domain hs hL off Wf hW hW64 JRootT.run ApS fI opsI fO
      opsO N Rp Vi Epad xJ pos H P0I n0I rAI rHI SI O hdrO sHL sHD P0O Vo n0O rAO rHO SO)
    hTfr hTbr hTlr

end Asm

/-! ## Non-vacuity -/

/-- The cut holds at `hi = 5`, and two consecutive spans are ordered. -/
theorem fxCut : nTB (fun _ _ => 0) (fun _ => 5) ⟨0, by decide⟩ .bind < 5 ∧ jBlksLen (fun _ => 3) 1 ≤ jBlksLen (fun _ => 3) 2 :=
  ⟨by decide, jBlksLen_mono _ (by norm_num)⟩

/-- **Failure fixture**: at `hi = 0` the cut premise fails (`0 < hi` is load-bearing). -/
theorem fxCut_fail : ¬ (nTB (fun _ _ => 0) (fun _ => 0) ⟨0, by decide⟩ .bind < 0) := by decide

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := nTB (fun _ _ => 0) (fun _ => 5) ⟨0, by decide⟩ .bind < 5 ∧
    jBlksLen (fun _ => 3) 1 ≤ jBlksLen (fun _ => 3) 2
  honestAccepts _ := ¬ (nTB (fun _ _ => 0) (fun _ => 0) ⟨0, by decide⟩ .bind < 0)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), fxCut, fxCut_fail⟩

end ZK60.Lib.SegmentRun.JRunSoundClosure.WdOkJ
