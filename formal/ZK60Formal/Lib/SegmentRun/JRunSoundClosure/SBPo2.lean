/-
Profile J v2 (D109), the J7 bundle at S, the per-outcome facts of the block covers, part 2: **`D4R.jcBlk4NH_R`'s
discharges of `hvR`, `hgdR`, `hvH`, `hgdH`, `hbr`, `hhr` over the per-role family `jcDof4R`, at any later chain**.

`D4R.jcBlk4NH_R` fills these fields of v1's `JcBlk4NH` from `AlgH4` / `SchedH4` at v1's acceptance and the
acceptance-free facts `D4R.jcHformR`, `jcHformHR` (the hosts' named identities), `jcD4R_hDA` (the A cut's reading),
`jcHcsHR` (LogUp's claim semantics), `jcD4R_base`, `jcD4R_sameAH`, `HbrJ4`'s cover. This file is the same assembly
at `SBPo`'s twins (`SBRc.AccTJG LC`), field by field, at any four-cut instance whose planes, slot polynomials and claim
semantics are those of the family (`hxtE`, `hF4`, `hcs`, as at `BiJ4.jcBi4R` by `rfl`):

* **`hvR_R`** (`nR := 4`, `DR := w16r2DR P (algSp …)` over `export_u1`'s algebra data on the instance's planes);
* **`hgdR_R`**, **`hvH_R`** (`nH := 1`, `DH := w16r2DH P (spHU1 …)`), **`hgdH_R`** (start claims `HGdU1 … D4 …`,
  literally `SBHg.HGdS4`);
* **`hbr_R`**, **`hhr_R`** (`Alk := AlkU1 … (jcDofAR …)`, `T := TU1`, `mlk := mlkU1 … (jcDofAR …)`).

Named premises: `D4R.jcBlk4NH_R`'s for these fields (installed parameter facts `hlc`, `hdr`, `hsl`, `hdef`, `hls`,
`hcn`, `hS`, `hnG`, `hLay`, `hk3`/`hk19`/`hk20`, `hcard`; the role data's `hρA`, `hVA`; the instance equations
`hxtE`, `hF4`, `hcs`; the mask rows `Rm`, `Wd`, `hlin`, `hNs`; the decoder's `hdec`, here at `JBlockAccG LC`); none
carries a conclusion. No probability bound; the constant is untouched.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `SBPo`'s (the slot-definition predicate at the empty record list;
failure control at a refusing `define`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBPo
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SBPo2

open ZK60.Sound
open ZK60.Sound.SlotW16 (SlotPoly)
open ZK60.Exec
open ZK60.Exec.Block
open ZK60.J.Blk
open ZK60.J
open ZK60.J.Run
open ZK60.Circuit (gP GF)
open ZK60.B6b.TowerExec (FirstBlock)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Base
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Pfx (withIO4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.D4R (JcRD jcDof4R jcDofAR jcCsAHR jcHformR jcHformHR jcD4R_hDA
  jcHcsHR jcD4R_base jcD4R_sameAH)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Run (jcJpH)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Blk4 (jcAt4H)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBVer (LaterCh JBlockAccG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBPo (AccTJ4G)
open ZK60.Exec.Block.Join.R13H (LayR PrecR)
open ZK60.Exec.Block.Join.W16U1
open ZK60.Exec.Block.Join.W16U1.Help (spHU1 HGdU1)
open ZK60.Exec.Block.Join.W16U1.Look (AlkU1 TU1 mlkU1 SgIxU1 PrIxU1 TbIxU1 hTtab_u1 cover_xtU1_query)
open ZK60.Exec.Block.Join.W16U1.Tab (pubsU1)
open ZK60.RunShape.ShieldU1 (famsLogUpW16U1)
open ZK60.Layout (W16Layout W16Pub W16Rels W16Lookups)

section Gen

variable {K : Type} [Field K] [Algebra GF K] [Fintype K] [DecidableEq K] {L : ℕ} (LC : (HIn → Dig) → LaterCh)
variable {S : ZK60.Block.BlockShape} {SrcC FP : Type} {Lay : W16Layout S CtU1 CwU1 CgU1 CjU1 CdU1 CfU1}
variable {kr : ℕ} {μ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype ι]

/-- The family's committed data at the empty fourth cut (`D4R.jcBlk4NH_R`'s `D4`). -/
noncomputable abbrev d4R (P : BlockParams) (hlc : P.logCols = 14) (RD : JcRD L kr μ ι) (rE QE : Cm → ℕ)
    (XE4 : List (QB L × Dig) → Option (List UInt8) → Cuts3 L → RootsO → (cm : Cm) → Fin (rE cm)
      → Fin (2 ^ rowLog P cm + QE cm) → K) : Cuts3 L → RootsO → CmData K P :=
  fun cu rt => jcDof4R P hlc RD rE QE XE4 cu [] none rt

/-- **`hvR` over the family at `LC`** (`D4R.jcBlk4NH_R`'s `hvR`: `AlgH4.jcHvR4H` with `hform := jcHformR`, at
`SBPo.jcHvR4HG`). -/
theorem hvR_R (U : K) (hU : U ^ 2 = algebraMap GF K 7) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (k : ℕ) (bi : BlkInst4 K L SrcC FP S Lay)
    (fH : (HIn → Dig) → SrcC → FirstBlock FP) (hlc : bi.jp.P.logCols = 14)
    (hdr : bi.jp.P.draws = ZK60.Exec.Block.W16R2.shieldDraws)
    (hsl : bi.jp.P.geom.slots = ZK60.Exec.Block.W16R2.shieldSlots)
    (cnA cnM ioIn ioOut : ℕ) (hcn : cnA < 2 ^ 63 ∧ cnM < 2 ^ 63)
    (hdef : bi.jp.P.define = defineS (DefW16.progW16 (cfgU1 cnA cnM) ioIn ioOut) (pubsU1 bi.Pb Lay bi.Bp S.nG))
    (hS : PrecR (cfgU1 cnA cnM) S) (hLay : LayR (c := c0) Lay) (hcard : 78 < Fintype.card K)
    (RD : JcRD L kr μ ι) (rE QE : Cm → ℕ)
    (XE4 : List (QB L × Dig) → Option (List UInt8) → Cuts3 L → RootsO → (cm : Cm) → Fin (rE cm)
      → Fin (2 ^ rowLog bi.jp.P cm + QE cm) → K)
    (hxtE : ∀ cu rt, bi.xtE cu rt = xtU1 U bi.jp.P (jcDof4R bi.jp.P hlc RD rE QE XE4 cu [] none rt))
    (Rm : Cuts3 L → RootsO → ℕ → ℕ → K)
    (hF4 : ∀ cu c4 jr rt, bi.F4 cu c4 jr rt = maskedF U (Rm cu rt) bi.jp.P
      (polyS U bi.jp.P (jcDof4R bi.jp.P hlc RD rE QE XE4 cu c4 jr rt) (DefW16.progW16 (cfgU1 cnA cnM) ioIn ioOut)
        (pubsU1 bi.Pb Lay bi.Bp S.nG)))
    (Wd : ℕ) (hlin : ∀ cu rt, MLin U (bi.msX cu rt) (Rm cu rt) Wd)
    (hNs : ∀ j, j < bi.jp.P.geom.slots.length → 0 < (slotShape bi.jp.P j).1 + (slotShape bi.jp.P j).2.1
      ∧ (slotShape bi.jp.P j).1 + (slotShape bi.jp.P j).2.1 < 64
      ∧ ((slotShape bi.jp.P j).1 + (slotShape bi.jp.P j).2.1) * (slotShape bi.jp.P j).2.2 + 2 ≤ Wd)
    (hdec : ∀ G : QB L → Dig, JBlockAccG LC key domain (jcJpH bi.jp fH G) k bi.hdrLen G (bi.A.run G) →
      CoreCanon (bi.A.run G).2 ∧ CoreShape bi.jp.P.geom (bi.A.run G).2) :
    ∀ G bga rs acc, AccTJ4G LC U key domain hs hL k (jcAt4H bi fH G) G bga rs acc → ∀ i, i < 4 →
      (∀ j, j < i → SchedGd (w16r2DR bi.jp.P (algSp U (algShapeU1 bi.jp.P hdr) (dtU1 bi.Pb Lay bi.Bp bi.jp.P hdr
          bi.xtE (xcU1 U bi.jp.P (d4R bi.jp.P hlc RD rE QE XE4) bi.Pb Lay bi.Bp)
          (pwcU1 U bi.jp.P (d4R bi.jp.P hlc RD rE QE XE4) bi.Pb Lay bi.Bp)) hcard) j)
        (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2) bga rs) →
      SchedVan U bi.jp.P (w16r2DR bi.jp.P (algSp U (algShapeU1 bi.jp.P hdr) (dtU1 bi.Pb Lay bi.Bp bi.jp.P hdr
          bi.xtE (xcU1 U bi.jp.P (d4R bi.jp.P hlc RD rE QE XE4) bi.Pb Lay bi.Bp)
          (pwcU1 U bi.jp.P (d4R bi.jp.P hlc RD rE QE XE4) bi.Pb Lay bi.Bp)) hcard) i)
        (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2) bga rs := by
  have hrl : 0 < rowLog bi.jp.P .a := by
    show 0 < bi.jp.P.logCols
    rw [hlc]
    norm_num
  exact SBPo.jcHvR4HG LC U hU hbij key domain hs hL k bi fH Rm Wd
    (fun cu c4 jr rt => polyS U bi.jp.P (jcDof4R bi.jp.P hlc RD rE QE XE4 cu c4 jr rt)
      (DefW16.progW16 (cfgU1 cnA cnM) ioIn ioOut) (pubsU1 bi.Pb Lay bi.Bp S.nG)) hF4 hlin hNs hdec
    (algShapeU1 bi.jp.P hdr) _ hcard
    (jcHformR U hU hcard bi.jp.P hdr hsl bi.Pb bi.Bp cnA cnM hcn ioIn ioOut hdef hrl hS hLay
      (d4R bi.jp.P hlc RD rE QE XE4) (fun cu rt => jcD4R_base bi.jp.P hlc RD rE QE (XE4 [] none) cu rt)
      (jcDof4R bi.jp.P hlc RD rE QE XE4)
      (fun cu c4 jr rt => jcD4R_sameAH bi.jp.P hlc RD rE QE (XE4 c4 jr) (XE4 [] none) cu rt) bi.xtE hxtE)

/-- **`hgdR` over the family at `LC`** (`SBPo.jcHgdR4HG` at `export_u1`'s algebra data on the family). -/
theorem hgdR_R (U : K) (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (k : ℕ) (bi : BlkInst4 K L SrcC FP S Lay)
    (fH : (HIn → Dig) → SrcC → FirstBlock FP) (hlc : bi.jp.P.logCols = 14)
    (hdr : bi.jp.P.draws = ZK60.Exec.Block.W16R2.shieldDraws) (hcard : 78 < Fintype.card K) (hLay : LayR (c := c0) Lay)
    (RD : JcRD L kr μ ι) (rE QE : Cm → ℕ)
    (XE4 : List (QB L × Dig) → Option (List UInt8) → Cuts3 L → RootsO → (cm : Cm) → Fin (rE cm)
      → Fin (2 ^ rowLog bi.jp.P cm + QE cm) → K) :
    ∀ G bga rs acc, AccTJ4G LC U key domain hs hL k (jcAt4H bi fH G) G bga rs acc →
      (∀ i, i < 4 → SchedGd (w16r2DR bi.jp.P (algSp U (algShapeU1 bi.jp.P hdr) (dtU1 bi.Pb Lay bi.Bp bi.jp.P hdr
          bi.xtE (xcU1 U bi.jp.P (d4R bi.jp.P hlc RD rE QE XE4) bi.Pb Lay bi.Bp)
          (pwcU1 U bi.jp.P (d4R bi.jp.P hlc RD rE QE XE4) bi.Pb Lay bi.Bp)) hcard) i)
        (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2) bga rs) →
      W16Rels S bi.Pb Lay bi.Bp (bi.xtE (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2)) :=
  SBPo.jcHgdR4HG LC U key domain hs hL k bi fH hdr _ _ hcard hLay

/-- **`hvH` over the family at `LC`** (`D4R.jcBlk4NH_R`'s `hvH`: `hformH := jcHformHR`, at `SBPo.jcHvH4HG`). -/
theorem hvH_R (U : K) (hU : U ^ 2 = algebraMap GF K 7) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (k : ℕ) (bi : BlkInst4 K L SrcC FP S Lay)
    (fH : (HIn → Dig) → SrcC → FirstBlock FP) (hlc : bi.jp.P.logCols = 14)
    (hdr : bi.jp.P.draws = ZK60.Exec.Block.W16R2.shieldDraws)
    (hsl : bi.jp.P.geom.slots = ZK60.Exec.Block.W16R2.shieldSlots)
    (cnA cnM ioIn ioOut : ℕ) (hcn : cnA < 2 ^ 63 ∧ cnM < 2 ^ 63)
    (hdef : bi.jp.P.define = defineS (DefW16.progW16 (cfgU1 cnA cnM) ioIn ioOut) (pubsU1 bi.Pb Lay bi.Bp S.nG))
    (hS : PrecR (cfgU1 cnA cnM) S) (hLay : LayR (c := c0) Lay) (hcard : 78 < Fintype.card K)
    (hk3 : bi.jp.P.kind 3 = SlotKind.standalone) (hk19 : bi.jp.P.kind 19 = SlotKind.standalone)
    (hk20 : bi.jp.P.kind 20 = SlotKind.standalone)
    (RD : JcRD L kr μ ι) (rE QE : Cm → ℕ)
    (XE4 : List (QB L × Dig) → Option (List UInt8) → Cuts3 L → RootsO → (cm : Cm) → Fin (rE cm)
      → Fin (2 ^ rowLog bi.jp.P cm + QE cm) → K)
    (hxtE : ∀ cu rt, bi.xtE cu rt = xtU1 U bi.jp.P (jcDof4R bi.jp.P hlc RD rE QE XE4 cu [] none rt))
    (Rm : Cuts3 L → RootsO → ℕ → ℕ → K)
    (hF4 : ∀ cu c4 jr rt, bi.F4 cu c4 jr rt = maskedF U (Rm cu rt) bi.jp.P
      (polyS U bi.jp.P (jcDof4R bi.jp.P hlc RD rE QE XE4 cu c4 jr rt) (DefW16.progW16 (cfgU1 cnA cnM) ioIn ioOut)
        (pubsU1 bi.Pb Lay bi.Bp S.nG)))
    (Wd : ℕ) (hlin : ∀ cu rt, MLin U (bi.msX cu rt) (Rm cu rt) Wd)
    (hNs : ∀ j, j < bi.jp.P.geom.slots.length → 0 < (slotShape bi.jp.P j).1 + (slotShape bi.jp.P j).2.1
      ∧ (slotShape bi.jp.P j).1 + (slotShape bi.jp.P j).2.1 < 64
      ∧ ((slotShape bi.jp.P j).1 + (slotShape bi.jp.P j).2.1) * (slotShape bi.jp.P j).2.2 + 2 ≤ Wd)
    (hdec : ∀ G : QB L → Dig, JBlockAccG LC key domain (jcJpH bi.jp fH G) k bi.hdrLen G (bi.A.run G) →
      CoreCanon (bi.A.run G).2 ∧ CoreShape bi.jp.P.geom (bi.A.run G).2) :
    ∀ G bga rs acc, AccTJ4G LC U key domain hs hL k (jcAt4H bi fH G) G bga rs acc → ∀ i, i < 1 →
      (∀ j, j < i → SchedGd (w16r2DH bi.jp.P (spHU1 U hcard bi.jp.P hdr (algShapeU1 bi.jp.P hdr)
          (dtU1 bi.Pb Lay bi.Bp bi.jp.P hdr bi.xtE (xcU1 U bi.jp.P (d4R bi.jp.P hlc RD rE QE XE4) bi.Pb Lay bi.Bp)
            (pwcU1 U bi.jp.P (d4R bi.jp.P hlc RD rE QE XE4) bi.Pb Lay bi.Bp))
          (d4R bi.jp.P hlc RD rE QE XE4) bi.Pb S.nG) j)
        (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2) bga rs) →
      SchedVan U bi.jp.P (w16r2DH bi.jp.P (spHU1 U hcard bi.jp.P hdr (algShapeU1 bi.jp.P hdr)
          (dtU1 bi.Pb Lay bi.Bp bi.jp.P hdr bi.xtE (xcU1 U bi.jp.P (d4R bi.jp.P hlc RD rE QE XE4) bi.Pb Lay bi.Bp)
            (pwcU1 U bi.jp.P (d4R bi.jp.P hlc RD rE QE XE4) bi.Pb Lay bi.Bp))
          (d4R bi.jp.P hlc RD rE QE XE4) bi.Pb S.nG) i)
        (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2) bga rs := by
  have hrl : 0 < rowLog bi.jp.P .a := by
    show 0 < bi.jp.P.logCols
    rw [hlc]
    norm_num
  exact SBPo.jcHvH4HG LC U hU hbij key domain hs hL k bi fH Rm Wd
    (fun cu c4 jr rt => polyS U bi.jp.P (jcDof4R bi.jp.P hlc RD rE QE XE4 cu c4 jr rt)
      (DefW16.progW16 (cfgU1 cnA cnM) ioIn ioOut) (pubsU1 bi.Pb Lay bi.Bp S.nG)) hF4 hlin hNs hdec _
    (jcHformHR U hU hcard bi.jp.P hdr hsl bi.Pb bi.Bp cnA cnM hcn ioIn ioOut hdef hrl hS hLay hk3 hk19 hk20
      (d4R bi.jp.P hlc RD rE QE XE4) (fun cu rt => jcD4R_base bi.jp.P hlc RD rE QE (XE4 [] none) cu rt)
      (jcDof4R bi.jp.P hlc RD rE QE XE4)
      (fun cu c4 jr rt => jcD4R_sameAH bi.jp.P hlc RD rE QE (XE4 c4 jr) (XE4 [] none) cu rt) bi.xtE hxtE)

/-- **`hgdH` over the family at `LC`** (`SBPo.jcHgdH4HG` at the family's helper layer; the start claims are
`SBHg.HGdS4`'s). -/
theorem hgdH_R (U : K) (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (k : ℕ) (bi : BlkInst4 K L SrcC FP S Lay)
    (fH : (HIn → Dig) → SrcC → FirstBlock FP) (hlc : bi.jp.P.logCols = 14)
    (hdr : bi.jp.P.draws = ZK60.Exec.Block.W16R2.shieldDraws) (hcard : 78 < Fintype.card K)
    (RD : JcRD L kr μ ι) (rE QE : Cm → ℕ)
    (XE4 : List (QB L × Dig) → Option (List UInt8) → Cuts3 L → RootsO → (cm : Cm) → Fin (rE cm)
      → Fin (2 ^ rowLog bi.jp.P cm + QE cm) → K) :
    ∀ G bga rs acc, AccTJ4G LC U key domain hs hL k (jcAt4H bi fH G) G bga rs acc →
      (∀ i, i < 1 → SchedGd (w16r2DH bi.jp.P (spHU1 U hcard bi.jp.P hdr (algShapeU1 bi.jp.P hdr)
          (dtU1 bi.Pb Lay bi.Bp bi.jp.P hdr bi.xtE (xcU1 U bi.jp.P (d4R bi.jp.P hlc RD rE QE XE4) bi.Pb Lay bi.Bp)
            (pwcU1 U bi.jp.P (d4R bi.jp.P hlc RD rE QE XE4) bi.Pb Lay bi.Bp))
          (d4R bi.jp.P hlc RD rE QE XE4) bi.Pb S.nG) i)
        (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2) bga rs) →
      HGdU1 U bi.jp.P (algShapeU1 bi.jp.P hdr)
        (dtU1 bi.Pb Lay bi.Bp bi.jp.P hdr bi.xtE (xcU1 U bi.jp.P (d4R bi.jp.P hlc RD rE QE XE4) bi.Pb Lay bi.Bp)
          (pwcU1 U bi.jp.P (d4R bi.jp.P hlc RD rE QE XE4) bi.Pb Lay bi.Bp))
        (d4R bi.jp.P hlc RD rE QE XE4) bi.Pb S.nG (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2) bga :=
  SBPo.jcHgdH4HG LC U key domain hs hL k bi fH hdr hcard _ _ _

/-- **`hbr` over the family at `LC`** (`D4R.jcHbrR`'s proof at `SBPo.jcHbr4HG`: the lookups read off the A-cut
reading `jcDofAR`, the code tables `TU1`). -/
theorem hbr_R (U : K) (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (k : ℕ) (bi : BlkInst4 K L SrcC FP S Lay)
    (fH : (HIn → Dig) → SrcC → FirstBlock FP) (hlc : bi.jp.P.logCols = 14)
    {cnA cnM : ℕ} (hS : PrecR (cfgU1 cnA cnM) S) (hnG : 0 < S.nG)
    (RD : JcRD L kr μ ι) (hρA : ∀ i s, RD.isA (RD.ρA i s).1 = true)
    (hVA : ∀ cu rt, RD.VA cu rt = RD.VA (cu.1, [], []) (rt.1, none, none)) (rE QE : Cm → ℕ)
    (XE4 : List (QB L × Dig) → Option (List UInt8) → Cuts3 L → RootsO → (cm : Cm) → Fin (rE cm)
      → Fin (2 ^ rowLog bi.jp.P cm + QE cm) → K)
    (hxtE : ∀ cu rt, bi.xtE cu rt = xtU1 U bi.jp.P (jcDof4R bi.jp.P hlc RD rE QE XE4 cu [] none rt)) :
    ∀ G bga rs acc, AccTJ4G LC U key domain hs hL k (jcAt4H bi fH G) G bga rs acc →
      ¬ W16Lookups S bi.Pb Lay bi.Bp (bi.xtE (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2))
        famsLogUpW16U1 →
      ∃ l, ∀ j, TU1 (K := K) bi.Pb S.nG j ≠ AlkU1 U bi.jp.P bi.Pb Lay bi.Bp
        (jcDofAR bi.jp.P hlc RD rE QE (XE4 [] none) (absOfC (chainEncB key domain hs L hL)) bi.A)
        (cutsOf key domain hs hL bi.A G).1 l :=
  SBPo.jcHbr4HG LC U key domain hs hL k bi fH famsLogUpW16U1
    (AlkU1 U bi.jp.P bi.Pb Lay bi.Bp
      (jcDofAR bi.jp.P hlc RD rE QE (XE4 [] none) (absOfC (chainEncB key domain hs L hL)) bi.A))
    (TU1 bi.Pb S.nG) (hTtab_u1 bi.Pb hnG)
    (fun G q hq => by
      rw [hxtE] at hq
      exact cover_xtU1_query U bi.jp.P bi.Pb Lay bi.Bp
        (jcDofAR bi.jp.P hlc RD rE QE (XE4 [] none) (absOfC (chainEncB key domain hs L hL)) bi.A)
        (cutsOf key domain hs hL bi.A G).1
        (d4R bi.jp.P hlc RD rE QE XE4 (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2))
        (jcD4R_hDA U key domain hs hL bi.A bi.jp.P hlc RD hρA hVA rE QE (XE4 [] none) G)
        (jcD4R_base bi.jp.P hlc RD rE QE (XE4 [] none) _ _) hS hlc q hq)

/-- **`hhr` over the family at `LC`** (`D4R.jcBlk4NH_R`'s `hhr`: `SchedH4.jcHhr4H` with `hcsH := jcHcsHR`, `hDA :=
jcD4R_hDA`, at `SBPo.jcHhr4HG`). -/
theorem hhr_R (U : K) (hU : U ^ 2 = algebraMap GF K 7) (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L) (k : ℕ)
    (bi : BlkInst4 K L SrcC FP S Lay) (fH : (HIn → Dig) → SrcC → FirstBlock FP) (hlc : bi.jp.P.logCols = 14)
    (hdr : bi.jp.P.draws = ZK60.Exec.Block.W16R2.shieldDraws)
    (hsl : bi.jp.P.geom.slots = ZK60.Exec.Block.W16R2.shieldSlots)
    (cnA cnM ioIn ioOut : ℕ)
    (hdef : bi.jp.P.define = defineS (DefW16.progW16 (cfgU1 cnA cnM) ioIn ioOut) (pubsU1 bi.Pb Lay bi.Bp S.nG))
    (hls : bi.jp.P.logupSumClaim = DefW16.logupSumW16 (cfgU1 cnA cnM))
    (RD : JcRD L kr μ ι) (hρA : ∀ i s, RD.isA (RD.ρA i s).1 = true)
    (hVA : ∀ cu rt, RD.VA cu rt = RD.VA (cu.1, [], []) (rt.1, none, none)) (rE QE : Cm → ℕ)
    (XE4 : List (QB L × Dig) → Option (List UInt8) → Cuts3 L → RootsO → (cm : Cm) → Fin (rE cm)
      → Fin (2 ^ rowLog bi.jp.P cm + QE cm) → K)
    (ev : (ℕ → K) → ℕ → ℕ → List K → K)
    (Xc4 : Cuts3 L → List (QB L × Dig) → Option (List UInt8) → RootsO → ℕ → K)
    (hcs : bi.csX4 = withIO4 U ev k (jcCsAHR U RD) Xc4)
    (hdec : ∀ G : QB L → Dig, JBlockAccG LC key domain (jcJpH bi.jp fH G) k bi.hdrLen G (bi.A.run G) →
      CoreCanon (bi.A.run G).2 ∧ CoreShape bi.jp.P.geom (bi.A.run G).2) :
    ∀ G bga rs acc, AccTJ4G LC U key domain hs hL k (jcAt4H bi fH G) G bga rs acc →
      HGdU1 U bi.jp.P (algShapeU1 bi.jp.P hdr)
        (dtU1 bi.Pb Lay bi.Bp bi.jp.P hdr bi.xtE (xcU1 U bi.jp.P (d4R bi.jp.P hlc RD rE QE XE4) bi.Pb Lay bi.Bp)
          (pwcU1 U bi.jp.P (d4R bi.jp.P hlc RD rE QE XE4) bi.Pb Lay bi.Bp))
        (d4R bi.jp.P hlc RD rE QE XE4) bi.Pb S.nG (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2) bga →
      ∃ Hh, HelperRel (fun l => fold (bga.1.toK U) (bga.2.1.toK U)
          (AlkU1 U bi.jp.P bi.Pb Lay bi.Bp
            (jcDofAR bi.jp.P hlc RD rE QE (XE4 [] none) (absOfC (chainEncB key domain hs L hL)) bi.A)
            (cutsOf key domain hs hL bi.A G).1 l))
        (fun j => fold (bga.1.toK U) (bga.2.1.toK U) (TU1 bi.Pb S.nG j))
        (mlkU1 U bi.jp.P (jcDofAR bi.jp.P hlc RD rE QE (XE4 [] none) (absOfC (chainEncB key domain hs L hL)) bi.A)
          (cutsOf key domain hs hL bi.A G).1) (bga.2.2.toK U) Hh :=
  SBPo.jcHhr4HG LC U hU key domain hs hL k bi fH hdr hsl (pubsU1 bi.Pb Lay bi.Bp S.nG) hdef hlc hls
    (d4R bi.jp.P hlc RD rE QE XE4)
    (jcDofAR bi.jp.P hlc RD rE QE (XE4 [] none) (absOfC (chainEncB key domain hs L hL)) bi.A)
    (fun cu c4 jr rt => jcHcsHR U ev k RD Xc4 bi hcs hlc rE QE (XE4 [] none) cu c4 jr rt _)
    (fun G off log b => jcD4R_hDA U key domain hs hL bi.A bi.jp.P hlc RD hρA hVA rE QE (XE4 [] none) G off log b)
    hdec

end Gen

/-! ## Non-vacuity -/

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := SBPo.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := SBPo.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.SBPo2
