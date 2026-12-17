/-
Profile J v2 (D109), lane J7, `hcFirst` at S (layer F, part 2): **the static conjuncts of `BatSF.FstBatS` at S's
objects** (`P := BatSI.jSegS ..`, `b4 := SBLs.b4SSw ..`), shown to HOLD, so the per-oracle data `FstBatS` keeps only
run-dependent conjuncts.

* **`jSegS_geo`**: S's first-rung geometry meets every geometry conjunct of `FstBatS` (`P.G.a.width =
  shieldA.width`, `76 ≤ 2^P.G.k`, `P.G.a.rows = 36`, `P.G.uWords ≤ P.G.a.width`, `1 + 2k ≤ uWords + pads`,
  `width < 2^64`, `width + pads + (1 + 2k) ≤ W2's rows · width`, the roles, `rows ≤ 2^k`), and `2502 ≤ 2502`,
  `2604 ≤ 2604` (the role data's `rA`, `rH`);
* **`jSegS_cfg`**: the block configuration `C := (b4SSw .. k).jp.cfg` meets `C.kOpen = P.kOpen`, `C.later = P.Gg`,
  `C.allowZero = P.zB` at `kO := (cfg.pubAt sJ).blockKey` (`rfl`);
* **`bat_len_shield`**: on every `JAccWG` acceptance of a block whose source map is `mapShieldClaims`, the values the
  bind absorbs have `111 + 45 = 156` entries, i.e. `P.wT = |o.va| + |o.vh|` at `o.va := acc.claims.a.map value`,
  `o.vh := acc.claims.h.map value ++ [0]` (`FstBatS`'s conjunct, from the code's count guards).

No premise carries a conclusion; no probability bound; the constant does not change.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `BatSI`'s, and the geometry facts at a concrete `jSegS`; failure
control: W2's capacity is below the padded words plus `2^20` more (`fxW2Cap_fail`), so the capacity conjunct is not
vacuous.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatSI
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.BatSG

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.Circuit (GF gP)
open ZK60.B6b.TowerExec (Role Shp FirstBlock FirstRungP BlockSrc FirstGeo LaterGeo BlockCfg)
open ZK60.Lib.SegmentRun.JTower (JSegP)
open ZK60.Lib.SegmentRun.JHonest.BlockSources (mapShieldClaims shieldA shieldH)
open ZK60.Lib.SegmentRun.JHonest.TowerBackend (blockFirstGeometry)
open ZK60.Lib.SegmentRun.JTowerSound.W2HandJ (w2Hand_tv)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatW2G (towerStepG_w2)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBVer (LaterCh JAccWG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatSI (jSegS mapBlockClaims_lenS)

/-! ## 1. The geometry -/

/-- S's first geometry, as a literal. -/
theorem blockFirstGeometry_lit (kO : Dig) (n : ℕ) : blockFirstGeometry kO n = ⟨shpAV2, shpHV2, laterV2.w2⟩ := rfl

/-- The geometry conjuncts at the literal geometry (closed, by `decide`). -/
theorem geoV2 :
    let G : FirstGeo := ⟨shpAV2, shpHV2, laterV2.w2⟩
    G.a.width = shieldA.width ∧ 76 ≤ 2 ^ G.k ∧ G.a.rows = 36 ∧ G.uWords ≤ G.a.width
      ∧ 1 + 2 * G.k ≤ G.uWords + G.a.pads ∧ G.a.width < 2 ^ 64
      ∧ G.a.width + G.a.pads + (1 + 2 * G.k) ≤ G.w2.rows * G.w2.width
      ∧ G.a.role = .a ∧ G.h.role = .h ∧ G.a.rows + G.h.rows ≤ 2 ^ G.k := by
  decide

/-- **`FstBatS`'s geometry conjuncts at `jSegS`** (module header). -/
theorem jSegS_geo (key : Option Dig) (kO : Dig) (n cnt m2 wB : ℕ) :
    (jSegS key kO n cnt m2 wB).G.a.width = shieldA.width ∧ 76 ≤ 2 ^ (jSegS key kO n cnt m2 wB).G.k
      ∧ (jSegS key kO n cnt m2 wB).G.a.rows = 36
      ∧ (jSegS key kO n cnt m2 wB).G.uWords ≤ (jSegS key kO n cnt m2 wB).G.a.width
      ∧ 1 + 2 * (jSegS key kO n cnt m2 wB).G.k
        ≤ (jSegS key kO n cnt m2 wB).G.uWords + (jSegS key kO n cnt m2 wB).G.a.pads
      ∧ (jSegS key kO n cnt m2 wB).G.a.width < 2 ^ 64
      ∧ (jSegS key kO n cnt m2 wB).G.a.width + (jSegS key kO n cnt m2 wB).G.a.pads
          + (1 + 2 * (jSegS key kO n cnt m2 wB).G.k)
        ≤ (jSegS key kO n cnt m2 wB).G.w2.rows * (jSegS key kO n cnt m2 wB).G.w2.width
      ∧ (jSegS key kO n cnt m2 wB).G.a.role = .a ∧ (jSegS key kO n cnt m2 wB).G.h.role = .h
      ∧ (jSegS key kO n cnt m2 wB).G.a.rows + (jSegS key kO n cnt m2 wB).G.h.rows
        ≤ 2 ^ (jSegS key kO n cnt m2 wB).G.k
      ∧ 2502 ≤ 2502 ∧ 2604 ≤ 2604 := by
  have hG : (jSegS key kO n cnt m2 wB).G = ⟨shpAV2, shpHV2, laterV2.w2⟩ := blockFirstGeometry_lit kO n
  rw [hG]
  exact ⟨geoV2.1, geoV2.2.1, geoV2.2.2.1, geoV2.2.2.2.1, geoV2.2.2.2.2.1, geoV2.2.2.2.2.2.1, geoV2.2.2.2.2.2.2.1,
    geoV2.2.2.2.2.2.2.2.1, geoV2.2.2.2.2.2.2.2.2.1, geoV2.2.2.2.2.2.2.2.2.2, le_refl _, le_refl _⟩

/-- **`FstBatS`'s configuration conjuncts** (module header): the installed configuration `jCfgV2 kO nttLog` against
`jSegS key kO nttLog ..`. -/
theorem jSegS_cfg (key : Option Dig) (kO : Dig) (n cnt m2 wB : ℕ) :
    (jCfgV2 kO n).kOpen = (jSegS key kO n cnt m2 wB).kOpen ∧ (jCfgV2 kO n).later = (jSegS key kO n cnt m2 wB).Gg
      ∧ (jCfgV2 kO n).allowZero = (jSegS key kO n cnt m2 wB).zB ∧ (jSegS key kO n cnt m2 wB).wT = 156 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ## 2. The bind's value count on every acceptance -/

variable {L : ℕ}

/-- **The bind absorbs `156` values on every acceptance** (module header). -/
theorem bat_len_shield {FP : Type} (LC : (HIn → Dig) → LaterCh) (key : Option Dig) (domain : List UInt8)
    (J : JParams BlockSrc FP) (hJ : J.srcEval = mapShieldClaims) (k hdrLen : ℕ) (G : QB L → Dig) (out : JOut)
    (bga : Fp2 × Fp2 × Fp2) (rs : List SlotRec) (acc : Acc)
    (h : JAccWG LC key domain J k hdrLen G out bga rs acc) :
    (acc.claims.a.map Block.ZClaim.value).length
      + (acc.claims.h.map Block.ZClaim.value ++ [Fp2.zero]).length = 156 := by
  obtain ⟨-, -, t4, t5, bytes, t', -, -, -, -, hts⟩ := h
  obtain ⟨b2, w2Root, tail, hw⟩ := towerStepG_w2 (liftH G) (LC (liftH G)) J _ _ _ _ bytes t5 t' hts
  obtain ⟨sc, hsc, -⟩ := w2Hand_tv (liftH G) J _ _ _ _ _ bytes t5 b2 w2Root tail hw
  rw [hJ] at hsc
  obtain ⟨ha, hh⟩ := mapBlockClaims_lenS shieldA shieldH _ _ _ sc hsc
  rw [List.length_append, List.length_map, List.length_map, ha, hh]
  rfl

/-! ## Non-vacuity -/

section NonVac

/-- **Failure control**: W2's capacity is below the padded words plus `2^20` more. -/
theorem fxW2Cap_fail : ¬ (shpAV2.width + shpAV2.pads + 2 ^ 20 ≤ laterV2.w2.rows * laterV2.w2.width) := by decide

/-- The component's non-vacuity (gate convention): `BatSI`'s, the geometry facts at the literal geometry, and the
failure control `fxW2Cap_fail`. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := BatSI.nonVacuitySpec.Fixture
  premises x := BatSI.nonVacuitySpec.premises x
  honestAccepts x := BatSI.nonVacuitySpec.honestAccepts x
    ∧ (shpAV2.width + shpAV2.pads + (1 + 2 * (FirstGeo.k ⟨shpAV2, shpHV2, laterV2.w2⟩))
      ≤ laterV2.w2.rows * laterV2.w2.width)
    ∧ ¬ (shpAV2.width + shpAV2.pads + 2 ^ 20 ≤ laterV2.w2.rows * laterV2.w2.width)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := by
  obtain ⟨x, h1, h2⟩ := BatSI.nonVacuity
  exact ⟨x, h1, h2, geoV2.2.2.2.2.2.2.1, fxW2Cap_fail⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.BatSG
