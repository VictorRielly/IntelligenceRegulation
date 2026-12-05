/-
D102 step 7, lane J7 closure, session 15, item 1: **the installed four-cut instance of block `k` by construction**, and
`D4R.jcBlk4NH_R` at it with the instance equations and the installed parameter facts DISCHARGED (`D4R.lean`,
`D4RJ.lean` untouched).

`jcBlk4NH_R`'s instance premises `hxtE` (the planes are `xtU1` of `D4`), `hcs` (the claim semantics is `withIO4` of
`jcCsAHR`), `hF4` (the claimed sums are the masked slot polynomials over `Dof4`) and `D4RJ.jcRJ_hdef`'s `hpubs` (the
instance's public tables are the layer's) are equations on the extraction instance `bi`, whose fields the soundness
argument chooses. This file:
* **`jcBi4R`**: the four-cut instance whose `F4`, `csX4`, `xtE` are those three readings of the per-role family
  `jcDof4R` and whose public data and layout tables are the given ones; every other field is a plain argument.
* **`jcBi4R_hxtE`**, **`jcBi4R_hcs`**, **`jcBi4R_hF4`**: the three instance equations at `jcBi4R` (definitional);
  **`jcBi4R_hpubs`**: `hpubs` at `jcBi4R` with `Bp := shdP_w16Pub Ly Pb` (definitional).
* `jcJ4_hlc`: J's installed row log `14` at block `k` from `InstK4.JcPkAt` (the constructor's `hlc`).
* **`jcBlk4NH_RJ`**: block `k`'s `JcBlk4NH` at installed J for any instance `bi` that IS `jcBi4R` at J's installed
  parameters (`hbi`, an instance definition, discharged by `rfl` wherever `bi` is defined as `jcBi4R`), the layer `Ly`
  (`hLy : Ly ∈ export_u1`) and public data `Pb` (`hPk`), with role data `jcRJ` (`hkr : 7 ≤ kr`). DISCHARGED inside:
  `hjp`, `hjposE`, `hhlE`, `hxtE`, `hcs`, `hF4`, `hpubs`; `hlc`, `hdr`, `hsl`, `hdef`, `hprog`, `hls`, `hk3`, `hk19`,
  `hk20` (`D4RJ.jcRJ_*`); `hcn`, `hS`, `hnG`, `hLay` (`D4RJ.jcRJ_layer`); `hρA`, `hVA` (`D4R.jcRJ_hρA`, `jcRJ_hVA`).

Premises still taken (named; none carries a conclusion): `hdec` (`ReplayDec.jcDec_inst` at the oracle's rung, a
replay fact); `hcard` (`78 < |K|`, a field fact); the mask rows `Rm`, `Wd`, `hlin`, `hNs` (`msX`'s linearity in the
extracted mask rows; slot shapes); the cross-lane IO premises `hIO` (and its `ev`, `Xc4`), `h22s`, `n`, `h21`, `h22`,
`aIn`, `aOut`, `bIn4`, `bOut4`, `pos`, `hA`, `hB`, `hvIO` (ruling (i)); the tower's code data `dA dH pos kr rows encG e
Q` with `hkr`.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the layer premises `hLy`, `hPk` hold at every installed run at the LAST
block `k = 25` (`D4RJ.jcRJ_inst`); failure fixture `jcBi4J_fix`: there is no block `26` (`export_u1` has `26` layers),
so `jcRJ_inst`'s range is exact.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FourCut.D4RJ
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.BiJ4

open ZK60.Sound
open ZK60.Exec
open ZK60.Exec.Block
open ZK60.J.Blk
open ZK60.J
open ZK60.J.Run
open ZK60.B6b.TowerExec (FirstBlock Role)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Base
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Pfx
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.D4R
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.D4RJ
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.InstK4 (JcPkAt jcPkAt_logCols)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.PolyJ4 (JcIOAgree)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Run (jcJpH)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Blk4 (jcAt4H)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.End4 (JcBlk4NH)
open ZK60.Exec.Block.Join.W16U1
open ZK60.Exec.Block.Join.W16U1.Look (SgIxU1 PrIxU1 TbIxU1)
open ZK60.Exec.Block.Join.W16U1.Tab (pubsU1)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (ShieldLayer shieldShape shieldS0)
open ZK60.RunShape.ShieldU1 (famsLogUpW16U1 shieldExportU1 shieldExportU1_length ShieldU1Run)
open ZK60.ProtocolClassify (shdP_bitLay shdP_w16Pub)
open ZK60.Layout (W16Layout W16Pub)
open ZK60.Circuit (gP GF)

/-! ## 1. The instance by construction -/

section Inst

variable {K : Type} [Field K] [Algebra GF K] {L : ℕ} {SrcC FP : Type}
variable {kr : ℕ} {μ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype ι]

/-- **The four-cut instance read off the per-role family** (data only): `F4` the masked slot polynomials over
`jcDof4R`, `csX4` the claim semantics `withIO4 … (jcCsAHR U RD) Xc4`, `xtE` the planes `xtU1` of `jcDof4R` at the empty
fourth cut; the public data `Pb`, layout tables `Bp` and every other field as given. -/
noncomputable def jcBi4R {S : ZK60.Block.BlockShape} {Lay : W16Layout S CtU1 CwU1 CgU1 CjU1 CdU1 CfU1} (U : K)
    (jp : JParams SrcC FP) (hlc : jp.P.logCols = 14) (hdrLen jpos : ℕ) (A : OC (QB L) Dig JOut)
    (RD : JcRD L kr μ ι) (rE QE : Cm → ℕ)
    (XE4 : List (QB L × Dig) → Option (List UInt8) → Cuts3 L → RootsO → (cm : Cm) → Fin (rE cm)
      → Fin (2 ^ rowLog jp.P cm + QE cm) → K)
    (Rm : Cuts3 L → RootsO → ℕ → ℕ → K) (cnA cnM ioIn ioOut : ℕ) (ev : (ℕ → K) → ℕ → ℕ → List K → K) (k : ℕ)
    (Xc4 : Cuts3 L → List (QB L × Dig) → Option (List UInt8) → RootsO → ℕ → K)
    (msX : Cuts3 L → RootsO → List (ℕ × List Fp2) → K) (Pb : ZK60.Block.BlockPublic S) (Bp : W16Pub S Pb Lay)
    (W2Good : (QB L → Dig) → Prop) : BlkInst4 K L SrcC FP S Lay where
  jp := jp
  hdrLen := hdrLen
  jpos := jpos
  A := A
  F4 cu c4 jr rt := maskedF U (Rm cu rt) jp.P
    (polyS U jp.P (jcDof4R jp.P hlc RD rE QE XE4 cu c4 jr rt) (DefW16.progW16 (cfgU1 cnA cnM) ioIn ioOut)
      (pubsU1 Pb Lay Bp S.nG))
  csX4 := withIO4 U ev k (jcCsAHR U RD) Xc4
  msX := msX
  Pb := Pb
  Bp := Bp
  xtE cu rt := xtU1 U jp.P (jcDof4R jp.P hlc RD rE QE XE4 cu [] none rt)
  W2Good := W2Good

variable {S : ZK60.Block.BlockShape} {Lay : W16Layout S CtU1 CwU1 CgU1 CjU1 CdU1 CfU1} (U : K)
  (jp : JParams SrcC FP) (hlc : jp.P.logCols = 14) (hdrLen jpos : ℕ) (A : OC (QB L) Dig JOut)
  (RD : JcRD L kr μ ι) (rE QE : Cm → ℕ)
  (XE4 : List (QB L × Dig) → Option (List UInt8) → Cuts3 L → RootsO → (cm : Cm) → Fin (rE cm)
    → Fin (2 ^ rowLog jp.P cm + QE cm) → K)
  (Rm : Cuts3 L → RootsO → ℕ → ℕ → K) (cnA cnM ioIn ioOut : ℕ) (ev : (ℕ → K) → ℕ → ℕ → List K → K) (k : ℕ)
  (Xc4 : Cuts3 L → List (QB L × Dig) → Option (List UInt8) → RootsO → ℕ → K)
  (msX : Cuts3 L → RootsO → List (ℕ × List Fp2) → K) (Pb : ZK60.Block.BlockPublic S) (Bp : W16Pub S Pb Lay)
  (W2Good : (QB L → Dig) → Prop)

/-- **`hxtE` at `jcBi4R`**. -/
theorem jcBi4R_hxtE : ∀ cu rt,
    (jcBi4R U jp hlc hdrLen jpos A RD rE QE XE4 Rm cnA cnM ioIn ioOut ev k Xc4 msX Pb Bp W2Good).xtE cu rt
      = xtU1 U jp.P (jcDof4R jp.P hlc RD rE QE XE4 cu [] none rt) :=
  fun _ _ => rfl

/-- **`hcs` at `jcBi4R`**. -/
theorem jcBi4R_hcs :
    (jcBi4R U jp hlc hdrLen jpos A RD rE QE XE4 Rm cnA cnM ioIn ioOut ev k Xc4 msX Pb Bp W2Good).csX4
      = withIO4 U ev k (jcCsAHR U RD) Xc4 :=
  rfl

/-- **`hF4` at `jcBi4R`**. -/
theorem jcBi4R_hF4 : ∀ cu c4 jr rt,
    (jcBi4R U jp hlc hdrLen jpos A RD rE QE XE4 Rm cnA cnM ioIn ioOut ev k Xc4 msX Pb Bp W2Good).F4 cu c4 jr rt
      = maskedF U (Rm cu rt) jp.P (polyS U jp.P (jcDof4R jp.P hlc RD rE QE XE4 cu c4 jr rt)
        (DefW16.progW16 (cfgU1 cnA cnM) ioIn ioOut) (pubsU1 Pb Lay Bp S.nG)) :=
  fun _ _ _ _ => rfl

end Inst

/-- **`hpubs` at `jcBi4R`** (`D4RJ.jcRJ_hdef`'s premise) with the layer's tables `Bp := shdP_w16Pub Ly Pb`. -/
theorem jcBi4R_hpubs {K : Type} [Field K] [Algebra GF K] {L : ℕ} {SrcC FP : Type} {kr : ℕ} {μ ι : Type} [Fintype μ]
    [DecidableEq μ] [Fintype ι] (Ly : ShieldLayer) (Pb : ZK60.Block.BlockPublic (shieldShape Ly)) (U : K)
    (jp : JParams SrcC FP) (hlc : jp.P.logCols = 14) (hdrLen jpos : ℕ) (A : OC (QB L) Dig JOut)
    (RD : JcRD L kr μ ι) (rE QE : Cm → ℕ)
    (XE4 : List (QB L × Dig) → Option (List UInt8) → Cuts3 L → RootsO → (cm : Cm) → Fin (rE cm)
      → Fin (2 ^ rowLog jp.P cm + QE cm) → K)
    (Rm : Cuts3 L → RootsO → ℕ → ℕ → K) (cnA cnM ioIn ioOut : ℕ) (ev : (ℕ → K) → ℕ → ℕ → List K → K) (k : ℕ)
    (Xc4 : Cuts3 L → List (QB L × Dig) → Option (List UInt8) → RootsO → ℕ → K)
    (msX : Cuts3 L → RootsO → List (ℕ × List Fp2) → K) (W2Good : (QB L → Dig) → Prop) :
    pubsU1 (jcBi4R (Lay := shdP_bitLay Ly) U jp hlc hdrLen jpos A RD rE QE XE4 Rm cnA cnM ioIn ioOut ev k Xc4 msX Pb
        (shdP_w16Pub Ly Pb) W2Good).Pb (shdP_bitLay Ly)
        (jcBi4R (Lay := shdP_bitLay Ly) U jp hlc hdrLen jpos A RD rE QE XE4 Rm cnA cnM ioIn ioOut ev k Xc4 msX Pb
          (shdP_w16Pub Ly Pb) W2Good).Bp (shieldShape Ly).nG
      = pubsU1 Pb (shdP_bitLay Ly) (shdP_w16Pub Ly Pb) (shieldShape Ly).nG :=
  rfl

/-! ## 2. Block `k`'s `JcBlk4NH` at installed J -/

section Blk

variable {K : Type} [Field K] [Algebra GF K] [Fintype K] [DecidableEq K] {L : ℕ} {SrcC FP : Type}

/-- **J's installed row log** at block `k` (the constructor's `hlc`). -/
theorem jcJ4_hlc {tag : MTag} {ioIn ioOut : ℕ}
    {checkOpening : (HIn → Dig) → Cm → List Block.ZClaim → Tr → Except String Unit} {Rp : ClassifyRunPublicP shieldS0}
    {k : ℕ} {Ly : ShieldLayer} {Pb : ZK60.Block.BlockPublic (shieldShape Ly)}
    (hPk : JcPkAt tag ioIn ioOut checkOpening Rp k Ly Pb) (srcEval : ℕ → List Block.ZClaim → List Block.ZClaim
      → Block.ZClaim → Option SrcC) (tags : Role → MTag) (kOpen : Dig) (nttLog : ℕ) (first0 : SrcC → FirstBlock FP) :
    (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0 k).P.logCols = 14 :=
  jcPkAt_logCols hPk

/-- **Block `k`'s `JcBlk4NH` at installed J**, for an instance `bi` that is `jcBi4R` at J's installed parameters
(`hbi`), at layer `Ly ∈ export_u1` with public data `Pb` (`hPk`) and the role data `jcRJ` (`7 ≤ kr`). The instance
equations, the installed parameter facts and the role data's facts are discharged; the module header lists the
premises still taken. -/
noncomputable def jcBlk4NH_RJ (U : K) (hU : U ^ 2 = algebraMap GF K 7) (hK2 : Module.finrank GF K = 2)
    (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (hL20 : 2 ^ 20 ≤ L) (πr : K → GF) (ix : CtU1 × CwU1 → ℕ)
    (xJ : List (QB L × Dig) → Option (List UInt8) → ℕ → K) (k : ℕ) (fH : (HIn → Dig) → SrcC → FirstBlock FP)
    (tag : MTag) (ioIn ioOut : ℕ) (checkOpening : (HIn → Dig) → Cm → List Block.ZClaim → Tr → Except String Unit)
    (Rp : ClassifyRunPublicP shieldS0)
    (srcEval : ℕ → List Block.ZClaim → List Block.ZClaim → Block.ZClaim → Option SrcC) (tags : Role → MTag)
    (kOpen : Dig) (nttLog : ℕ) (first0 : SrcC → FirstBlock FP)
    -- the layer and its public data
    (Ly : ShieldLayer) (hLy : Ly ∈ shieldExportU1) (Pb : ZK60.Block.BlockPublic (shieldShape Ly))
    (hPk : JcPkAt tag ioIn ioOut checkOpening Rp k Ly Pb)
    -- the tower's code data (role data `jcRJ`)
    {ι : Type} [Fintype ι] (dA dH : ℕ) (posI : ι → ℕ) (kr rows : ℕ) (hkr : 7 ≤ kr)
    (encG : (Fin (2 ^ 20) → GF) →ₗ[GF] (ι → GF)) (e Q : ℕ)
    -- the remaining instance data
    (hdrN inLen : ℕ) (bl : ℕ → ℕ) (A : OC (QB L) Dig JOut) (rE QE : Cm → ℕ)
    (XE4 : List (QB L × Dig) → Option (List UInt8) → Cuts3 L → RootsO → (cm : Cm) → Fin (rE cm)
      → Fin (2 ^ rowLog (jPk tag ioIn ioOut checkOpening Rp k) cm + QE cm) → K)
    (Rm : Cuts3 L → RootsO → ℕ → ℕ → K) (ev : (ℕ → K) → ℕ → ℕ → List K → K)
    (Xc4 : Cuts3 L → List (QB L × Dig) → Option (List UInt8) → RootsO → ℕ → K)
    (msX : Cuts3 L → RootsO → List (ℕ × List Fp2) → K) (W2Good : (QB L → Dig) → Prop)
    -- the instance IS the construction (definition; `rfl` at the installed instance)
    (bi : BlkInst4 K L SrcC FP (shieldShape Ly) (shdP_bitLay Ly))
    (hbi : bi = jcBi4R U (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0 k)
      (jcJ4_hlc hPk srcEval tags kOpen nttLog first0) (hdrN + 2 + inLen + ZK60.J.Run.jBlksLen bl k + 2) (hdrN + 1) A
      (jcRJ tags L (Nat.le_trans (by norm_num) hL20) dA dH posI kr rows encG e Q) rE QE XE4 Rm Ly.cnA Ly.cnM ioIn
      ioOut ev k Xc4 msX Pb (shdP_w16Pub Ly Pb) W2Good)
    -- still taken: replay fact, field fact, mask rows
    (hdec : ∀ G : QB L → Dig, JBlockAcc key domain (jcJpH bi.jp fH G) k bi.hdrLen G (bi.A.run G) →
      CoreCanon (bi.A.run G).2 ∧ CoreShape bi.jp.P.geom (bi.A.run G).2)
    (hcard : 78 < Fintype.card K)
    (Wd : ℕ) (hlin : ∀ cu rt, MLin U (bi.msX cu rt) (Rm cu rt) Wd)
    (hNs : ∀ j, j < bi.jp.P.geom.slots.length → 0 < (slotShape bi.jp.P j).1 + (slotShape bi.jp.P j).2.1
      ∧ (slotShape bi.jp.P j).1 + (slotShape bi.jp.P j).2.1 < 64
      ∧ ((slotShape bi.jp.P j).1 + (slotShape bi.jp.P j).2.1) * (slotShape bi.jp.P j).2.2 + 2 ≤ Wd)
    -- OPEN (cross-lane, ruling (i)): the IO half and the IO slots
    (hIO : ∀ cu c4 jr rt, JcIOAgree U (jPk tag ioIn ioOut checkOpening Rp k) ev k (Xc4 cu c4 jr rt)
      (jcDof4R (jPk tag ioIn ioOut checkOpening Rp k) (jcPkAt_logCols hPk)
        (jcRJ tags L (Nat.le_trans (by norm_num) hL20) dA dH posI kr rows encG e Q) rE QE XE4 cu c4 jr rt))
    (h22s : 22 < bi.jp.P.geom.slots.length) (n : ℕ) (h21 : n ≤ bi.jp.P.draws 21) (h22 : n ≤ bi.jp.P.draws 22)
    (aIn aOut : Cuts3 L → RootsO → (Fin n → Bool) → K)
    (bIn4 bOut4 : Cuts3 L → List (QB L × Dig) → Option (List UInt8) → RootsO → (Fin n → Bool) → K)
    (pos : CtU1 × CwU1 → (Fin n → Bool))
    (hA : ∀ cu rt c, (bi.xtE cu rt).X c = πr (aIn cu rt (pos c)) ∧ (bi.xtE cu rt).X2 c = πr (aOut cu rt (pos c)))
    (hB : ∀ cu c4 jr rt c, bIn4 cu c4 jr rt (pos c) = xc4J xJ cu c4 jr rt (k * width + ix c)
      ∧ bOut4 cu c4 jr rt (pos c) = xc4J xJ cu c4 jr rt ((k + 1) * width + ix c))
    (hvIO : ∀ G bga rs acc, AccTJ4 U key domain hs hL k (jcAt4H bi fH G) G bga rs acc →
      SchedVan U bi.jp.P (ioDefSchedJ bi.jp.P n h21 h22 aIn aOut
          (fun cu rt => bIn4 cu (cut4 key domain hs hL bi.jpos bi.A G) (jr4 bi.jpos bi.A G) rt)
          (fun cu rt => bOut4 cu (cut4 key domain hs hL bi.jpos bi.A G) (jr4 bi.jpos bi.A G) rt))
        (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2) bga rs) :
    JcBlk4NH U key domain hs hL famsLogUpW16U1 πr ix SgIxU1 PrIxU1 TbIxU1 xJ k bi fH := by
  subst hbi
  have hjp : (jcBi4R (Lay := shdP_bitLay Ly) U (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog
      first0 k) (jcJ4_hlc hPk srcEval tags kOpen nttLog first0) (hdrN + 2 + inLen + ZK60.J.Run.jBlksLen bl k + 2)
      (hdrN + 1) A (jcRJ tags L (Nat.le_trans (by norm_num) hL20) dA dH posI kr rows encG e Q) rE QE XE4 Rm Ly.cnA
      Ly.cnM ioIn ioOut ev k Xc4 msX Pb (shdP_w16Pub Ly Pb) W2Good).jp
        = jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0 k := rfl
  obtain ⟨hcn, hS, hnG, hLay⟩ := jcRJ_layer Ly hLy
  exact jcBlk4NH_R U hU hK2 key domain hs hL hL20 πr ix xJ k _ fH tag ioIn ioOut checkOpening Rp srcEval tags kOpen
    nttLog first0 hjp hdrN inLen bl rfl rfl hdec Ly.cnA Ly.cnM hcn
    (jcRJ_hlc tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0 _ hjp hPk)
    (jcRJ_hdr tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0 _ hjp hPk)
    (jcRJ_hsl tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0 _ hjp hPk)
    (jcRJ_hdef tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0 _ hjp hPk rfl)
    (jcRJ_hprog tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0 _ hjp hPk)
    (jcRJ_hls tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0 _ hjp hPk)
    hS hnG hLay
    (jcRJ_hk tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0 _ hjp hPk).1
    (jcRJ_hk tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0 _ hjp hPk).2.1
    (jcRJ_hk tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0 _ hjp hPk).2.2
    hcard (jcRJ tags L (Nat.le_trans (by norm_num) hL20) dA dH posI kr rows encG e Q)
    (jcRJ_hρA tags L (Nat.le_trans (by norm_num) hL20) dA dH posI kr rows hkr encG e Q)
    (jcRJ_hVA tags L (Nat.le_trans (by norm_num) hL20) dA dH posI kr rows encG e Q) rE QE XE4
    (fun _ _ => rfl) Rm (fun _ _ _ _ => rfl) Wd hlin hNs ev Xc4 rfl hIO h22s n h21 h22 aIn aOut bIn4 bOut4 pos hA hB
    hvIO

end Blk

/-! ## Non-vacuity -/

section NonVac

/-- **Failure fixture**: `export_u1` has no block `26` (its `26` layers are blocks `0`–`25`). -/
theorem jcBi4J_fix : ¬ (26 < shieldExportU1.length) := by
  rw [shieldExportU1_length]
  exact lt_irrefl 26

/-- The component's non-vacuity (gate convention): `jcBlk4NH_RJ`'s layer premises `hLy`, `hPk` hold at the last
block `25` of every installed run; there is no block `26`. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := True
  honestAccepts _ := ¬ (26 < shieldExportU1.length)
    ∧ ∀ (tag : MTag) (ioIn ioOut : ℕ)
      (checkOpening : (HIn → Dig) → Cm → List Block.ZClaim → Tr → Except String Unit)
      (Rp : ClassifyRunPublicP shieldS0), ShieldU1Run Rp →
        ∃ (Ly : ShieldLayer) (Pb : ZK60.Block.BlockPublic (shieldShape Ly)),
          Ly ∈ shieldExportU1 ∧ JcPkAt tag ioIn ioOut checkOpening Rp 25 Ly Pb

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), trivial, jcBi4J_fix,
    fun tag ioIn ioOut checkOpening Rp hR => jcRJ_inst tag ioIn ioOut checkOpening Rp hR 25 (by norm_num)⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.BiJ4
