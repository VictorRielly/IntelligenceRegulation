/-
Profile J v2 (D109), lane J7, `hcFirst` at S (layer F, part 1): **S's first-rung window parameters and the
code-level premises of `BatSS.hcFirst_fldSGS` discharged at S's actual objects**.

* **`jSegS key kO n cnt m2 wB`**: S's `JSegP` (the first-rung window's fixed parameters): the block key, `K_open`
  `kO`, the bind's draw count `156` (`= 111 + 44 + 1`, the claims `mapShieldClaims` accepts), the counter `cnt`, the
  first rung's geometry `blockFirstGeometry kO n` (the one S's block verifier `blockVerifierR` installs), the later
  geometry `laterV2`, both zero policies `true` (`jCfgV2`, `blockVerifierR`), the positions' squeezes `m2` and the
  BAT's `wB`;
* **`mapBlockClaims_lenS`**, **`towerClaims_len_shield`**: on every `JAccWG` acceptance (any later chain) of a block
  whose source map is `mapShieldClaims`, the tower's claim list has EXACTLY `156` members: the code's
  `siteClaims` guards (`claims.len() == count`, `111` A sites and `44` H sites) plus the balance;
* **`hn'_S`**: `hcFirst_fldSGS`'s `hn'` at `b4 := SBLs.b4SSw ..` and `P := jSegS ..` (no premise);
* **`hcodeS`**: `hcode` at S's first rung: the first rung's encoder at `jSegS`'s A shape is J's padded
  code over `K` and `ExtCode` holds against `jcEncGJ` at every radius `e` with `2e < 2^21 − (2^20 + 274)`; at the
  installed radius `524150` by `hcodeS_radius` (the premise is a property of the installed code alone);
* **`b4SSw_srcEval`** (`rfl`); **`htieS`**: `htie` at `b4SSw` with `RD := BatRS.jcRJS (cfg.pubAt sJ).tags Lq h64 ..` (the reduction
  lane's instance choice (7)), from `BatRS.jcRJS_tie` and `SBInst.b4S_hcs`.

No premise carries a conclusion; no probability bound; the constant does not change.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `D4RX`'s (`ExtCode` holds at J's padded code at the installed radius;
failure fixture one past it), S's first-rung shape facts, and the failure control `mapShield_refuses_short`: a
`110`-claim A list is refused (the length guard behind `towerClaims_len_shield` is load-bearing).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatSS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatRS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBLs
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.BatSI

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.Circuit (GF gP)
open ZK60.B6b.TowerExec (Role Shp FirstBlock FirstRungP BlockSrc FirstGeo LaterGeo ptsK)
open ZK60.Lib.SegmentRun.JTower (JSegP CsTieR isAJ ExtCode)
open ZK60.Lib.SegmentRun.JHonest.BlockSources (SourceLayout siteClaims mapBlockClaims mapShieldClaims shieldA
  shieldH)
open ZK60.Lib.SegmentRun.JHonest.TowerBackend (blockFirstGeometry)
open ZK60.Lib.SegmentRun.JTowerSound.W2HandJ (w2Hand_tv)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatW2G (towerStepG_w2)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBVer (LaterCh JAccWG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.LayJ4 (jcLayA jcLayH)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.AHJ4 (jcCoefJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.D4RX (jcEncGJ jcEncKJ jcEncKJ_ptsK jcEncJ_ext jcHle)
open ZK60.Lib.SegmentRun.JTowerSound.FirstJ (layX)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatRX (cxSR VxAJG VxHJG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatRS (jcRJS jcRJS_tie)

/-! ## 1. S's first-rung window parameters -/

/-- **S's `JSegP`** (module header): the block verifier's first geometry `blockFirstGeometry kO n`, `wT = 156`, the
later geometry `laterV2`, both zero policies `true`. -/
def jSegS (key : Option Dig) (kO : Dig) (n cnt m2 wB : ℕ) : JSegP where
  key := key
  kOpen := kO
  wT := 156
  cnt := cnt
  G := blockFirstGeometry kO n
  Gg := laterV2
  zB := true
  z := true
  m2 := m2
  wB := wB

theorem jSegS_wT (key : Option Dig) (kO : Dig) (n cnt m2 wB : ℕ) : (jSegS key kO n cnt m2 wB).wT = 156 := rfl

theorem jSegS_G (key : Option Dig) (kO : Dig) (n cnt m2 wB : ℕ) :
    (jSegS key kO n cnt m2 wB).G = blockFirstGeometry kO n := rfl

/-- S's first-rung A and H shapes: `36` and `42` physical lanes, code log `21`, width `2^20`, `275` pads. -/
theorem jSegS_shape (key : Option Dig) (kO : Dig) (n cnt m2 wB : ℕ) :
    (jSegS key kO n cnt m2 wB).G.a.lanes = 36 ∧ (jSegS key kO n cnt m2 wB).G.h.lanes = 42
      ∧ (jSegS key kO n cnt m2 wB).G.a.codeLog = 21 ∧ (jSegS key kO n cnt m2 wB).G.h.codeLog = 21
      ∧ (jSegS key kO n cnt m2 wB).G.a.width = 2 ^ 20 ∧ (jSegS key kO n cnt m2 wB).G.a.pads = 275 := by
  refine ⟨?_, ?_, rfl, rfl, rfl, rfl⟩
  · show shpAV2.lanes = 36
    decide
  · show shpHV2.lanes = 42
    decide

/-! ## 2. The claim count on every acceptance (`hn'`) -/

/-- **`mapBlockClaims` checks both site counts** (`siteClaims`' guard `claims.len() == count`). -/
theorem mapBlockClaims_lenS (A H : SourceLayout) (ac hc : List Block.ZClaim) (bal : Block.ZClaim) (s : BlockSrc)
    (h : mapBlockClaims A H ac hc bal = some s) : ac.length = A.count ∧ hc.length = H.count := by
  unfold mapBlockClaims at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨a, ha, hh, hh', -⟩ := h
  unfold siteClaims at ha hh'
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, ZK60.B6b.TowerExec.guard_some_iff] at ha hh'
  obtain ⟨_, ha1, -⟩ := ha
  obtain ⟨_, hh1, -⟩ := hh'
  exact ⟨ha1, hh1⟩

variable {L : ℕ}

/-- **The tower's claim list has `156` members on every acceptance** of a block whose source map is
`mapShieldClaims`, at every later chain (module header). -/
theorem towerClaims_len_shield {FP : Type} (LC : (HIn → Dig) → LaterCh) (key : Option Dig) (domain : List UInt8)
    (J : JParams BlockSrc FP) (hJ : J.srcEval = mapShieldClaims) (k hdrLen : ℕ) (G : QB L → Dig) (out : JOut)
    (bga : Fp2 × Fp2 × Fp2) (rs : List SlotRec) (acc : Acc)
    (h : JAccWG LC key domain J k hdrLen G out bga rs acc) : (towerClaims J.P acc).length = 156 := by
  obtain ⟨-, -, t4, t5, bytes, t', -, -, -, -, hts⟩ := h
  obtain ⟨b2, w2Root, tail, hw⟩ := towerStepG_w2 (liftH G) (LC (liftH G)) J _ _ _ _ bytes t5 t' hts
  obtain ⟨sc, hsc, -⟩ := w2Hand_tv (liftH G) J _ _ _ _ _ bytes t5 b2 w2Root tail hw
  rw [hJ] at hsc
  obtain ⟨ha, hh⟩ := mapBlockClaims_lenS shieldA shieldH _ _ _ sc hsc
  unfold towerClaims
  rw [List.length_append, List.length_append, List.length_map, List.length_map, ha, hh]
  rfl

/-! ## 3. The code (`hcode`) -/

section Code

variable (K : Type) [Field K] [Algebra GF K]

/-- **`hcode` at S's first rung** (module header): the first rung's encoder at `jSegS`'s A shape (`FirstJ.jfJ`'s field
`enc`, hence `BatRJ.jfJLG`'s) is J's padded code over `K`, and `ExtCode` holds against `jcEncGJ`. -/
theorem hcodeS (key : Option Dig) (kO : Dig) (n cnt m2 wB : ℕ) (hn : 0 < (jSegS key kO n cnt m2 wB).G.a.width)
    {e : ℕ} (he : 2 * e < 2 ^ 21 - (2 ^ 20 + 275 - 1)) :
    ExtCode (encLin (Q := (jSegS key kO n cnt m2 wB).G.a.pads) (N := 2 ^ (jSegS key kO n cnt m2 wB).G.a.codeLog)
      (ptsK (K := K) (jSegS key kO n cnt m2 wB).G.a.codeLog) (coefForm hn)) jcEncGJ e := by
  have h := jcEncJ_ext K he
  rw [← jcEncKJ_ptsK K] at h
  exact h

/-- `hcodeS` at the installed first-rung radius `firstRungV2.radius = 524150`. -/
theorem hcodeS_radius (key : Option Dig) (kO : Dig) (n cnt m2 wB : ℕ)
    (hn : 0 < (jSegS key kO n cnt m2 wB).G.a.width) :
    ExtCode (encLin (Q := (jSegS key kO n cnt m2 wB).G.a.pads) (N := 2 ^ (jSegS key kO n cnt m2 wB).G.a.codeLog)
      (ptsK (K := K) (jSegS key kO n cnt m2 wB).G.a.codeLog) (coefForm hn)) jcEncGJ
      ZK60.B6b.firstRungV2.radius := by
  have hr : ZK60.B6b.firstRungV2.radius = 524150 := by decide
  rw [hr]
  exact hcodeS K key kO n cnt m2 wB hn (by norm_num)

end Code

/-! ## 4. At S's block instances (`hn'`, `htie`) -/

section AtS

open ZK60.ProtocolClassify (ClsStmt)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.InstalledReceiptLaw (JFrames)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0 shieldShape)
open ZK60.RunShape.ShieldU1 (ShieldU1Run)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.D4R (JcRD)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Pfx (withIO4 xc4J)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBInst (jpS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBLs (b4SSw)

variable {Hdr PB Θ : Type} (Lq : ℕ) {R : ClassifyRunPublicP shieldS0}
  (cfg : JDeployedConfigS Hdr PB Θ R) (sJ : ClsStmt Hdr)
  (decOut : ClsStmt Hdr → List UInt8 → Dig → Dig → OC (QB Lq) Dig (Option (ZK60.Exec.StageV.StageSeg × ZK60.Lib.SegmentRun.JHonest.OutWire.DecodedOutAttachment × Dig)))
  (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut) (Pr : OC (QB Lq) Dig (ClsStmt Hdr × JFrames))
  {K : Type} [Field K] [Algebra GF K] (U : K) (ev : (ℕ → K) → ℕ → ℕ → List K → K)
  (xJ : List (QB Lq × Dig) → Option (List UInt8) → ℕ → K)
  (hR : ShieldU1Run R) (rE QE : ℕ → Cm → ℕ)
  (XE4 : (k : ℕ) → List (QB Lq × Dig) → Option (List UInt8) → Cuts3 Lq → RootsO → (cm : Cm) → Fin (rE k cm)
    → Fin (2 ^ rowLog (jpS cfg sJ k).P cm + QE k cm) → K)
  (Rm : ℕ → Cuts3 Lq → RootsO → ℕ → ℕ → K) (ioIn ioOut : ℕ)
  (msX : ℕ → Cuts3 Lq → RootsO → List (ℕ × List Fp2) → K)
  (h64 : 64 ≤ Lq) (hL2 : 32 + 8 * laterV2.w2.lanes ≤ Lq) (e2 : ℕ)
  (key : Option Dig) (kO : Dig) (n cnt m2 wB : ℕ)

/-- S's `JSegP`. -/
local notation "PS" => jSegS key kO n cnt m2 wB

/-- **S's block source map is `mapShieldClaims`** (`blockVerifierR`'s `readClaims`; `rfl`). -/
theorem b4SSw_srcEval {kr : ℕ} {μ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype ι] (RD : JcRD Lq kr μ ι) (k : ℕ) :
    (b4SSw Lq cfg sJ decOut d0 o0 Pr U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2 k).jp.srcEval
      = mapShieldClaims :=
  rfl

/-- **`hn'` at S** (module header): `hcFirst_fldSGS`'s claims-count premise at `b4 := b4SSw ..` (any role data `RD`)
and `P := jSegS ..`, at every later chain, first rung and block. -/
theorem hn'_S {kr : ℕ} {μ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype ι] (RD : JcRD Lq kr μ ι)
    (LC : (HIn → Dig) → LaterCh) (domain : List UInt8) (k : ℕ)
    (fH : (HIn → Dig) → BlockSrc → FirstBlock FirstRungP) :
    ∀ G, ∀ bga rs acc, JAccWG LC (PS).key domain
      { (b4SSw Lq cfg sJ decOut d0 o0 Pr U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2 k).jp with
        first := fH (liftH G) } k
      (b4SSw Lq cfg sJ decOut d0 o0 Pr U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2 k).hdrLen G
      ((b4SSw Lq cfg sJ decOut d0 o0 Pr U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2 k).A.run G) bga rs acc →
      (towerClaims (b4SSw Lq cfg sJ decOut d0 o0 Pr U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2 k).jp.P
        acc).length ≤ (PS).wT :=
  fun G bga rs acc h => by
    have h1 := towerClaims_len_shield LC (PS).key domain
      { (b4SSw Lq cfg sJ decOut d0 o0 Pr U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2 k).jp with
        first := fH (liftH G) }
      (b4SSw_srcEval Lq cfg sJ decOut d0 o0 Pr U ev xJ hR rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2 RD k) k
      (b4SSw Lq cfg sJ decOut d0 o0 Pr U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2 k).hdrLen G
      ((b4SSw Lq cfg sJ decOut d0 o0 Pr U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2 k).A.run G) bga rs acc h
    exact h1.le

/-- **`htie` at S** (module header): at `b4SSw` with `RD := jcRJS (cfg.pubAt sJ).tags Lq h64 21 21 42 _ (PS).G.k
(rows) e Q`, the per-role tie in `hcFirst_fldSGS`'s exact form (S's extractor `cxSR`, the coefficient tables at
`rA = 2502`, `rH = 2604`, `encG := jcEncGJ`). -/
theorem htieS (hle : 2 ^ 20 ≤ (PS).G.a.width + (PS).G.a.pads) (e Q : ℕ) (k : ℕ) :
    ∀ c4 jr, CsTieR (jcCoefJ U 2502 2604 14 Q (layX hle (jcLayA (PS).G.k Q)) (layX hle (jcLayH (PS).G.k Q)))
      (isAJ (PS).G.k (PS).G.a.lanes) jcEncGJ e
      (VxAJG (cxSR (cfg.pubAt sJ).tags Lq h64) (PS).G.a.lanes (PS).G.a.codeLog
        (fun j : Fin (2 ^ (PS).G.a.codeLog) => (j : ℕ)) (PS).G.k ((PS).G.a.rows + (PS).G.h.rows))
      (VxHJG (cxSR (cfg.pubAt sJ).tags Lq h64) (PS).G.a.lanes (PS).G.h.lanes (PS).G.a.codeLog (PS).G.h.codeLog
        (fun j : Fin (2 ^ (PS).G.a.codeLog) => (j : ℕ)) (PS).G.k ((PS).G.a.rows + (PS).G.h.rows))
      (fun cu rt => (b4SSw Lq cfg sJ decOut d0 o0 Pr U ev xJ hR
        (jcRJS (cfg.pubAt sJ).tags Lq h64 21 21 42 (fun j => (j : ℕ)) (PS).G.k ((PS).G.a.rows + (PS).G.h.rows) e Q)
        rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2 k).csX4 cu c4 jr rt) := by
  intro c4 jr
  obtain ⟨hla, hhl, -⟩ := jSegS_shape key kO n cnt m2 wB
  rw [hla, hhl]
  exact jcRJS_tie (cfg.pubAt sJ).tags h64 21 21 42 (fun j => (j : ℕ)) (PS).G.k ((PS).G.a.rows + (PS).G.h.rows) e Q
    U ev k (xc4J xJ) _ rfl c4 jr

end AtS

/-! ## Non-vacuity -/

section NonVac

/-- **Failure control**: the A sites' map refuses `110` claims (the count guard behind `towerClaims_len_shield`). -/
theorem mapShield_refuses_short (z : Block.ZClaim) (hc : List Block.ZClaim) (bal : Block.ZClaim) :
    mapShieldClaims (List.replicate 110 z) hc bal = none := by
  cases h : mapShieldClaims (List.replicate 110 z) hc bal with
  | none => rfl
  | some s =>
    have h1 := (mapBlockClaims_lenS shieldA shieldH _ _ _ s h).1
    rw [List.length_replicate] at h1
    exact absurd h1 (by decide)

/-- The component's non-vacuity (gate convention): `D4RX`'s (`ExtCode` HOLDS at J's padded code at the installed
radius; failure fixture: one past it fails `he`), S's first-rung shape (`36` / `42` lanes, code log `21`), and the
failure control `mapShield_refuses_short` (a `110`-claim A list is refused). -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.D4RX.nonVacuitySpec.Fixture
  premises x := ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.D4RX.nonVacuitySpec.premises x
  honestAccepts x := ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.D4RX.nonVacuitySpec.honestAccepts x
    ∧ (∀ (key : Option Dig) (kO : Dig) (n cnt m2 wB : ℕ), (jSegS key kO n cnt m2 wB).G.a.lanes = 36
      ∧ (jSegS key kO n cnt m2 wB).G.h.lanes = 42 ∧ (jSegS key kO n cnt m2 wB).wT = 111 + 44 + 1)
    ∧ ∀ (z : Block.ZClaim) (hc : List Block.ZClaim) (bal : Block.ZClaim),
      mapShieldClaims (List.replicate 110 z) hc bal = none

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := by
  obtain ⟨x, h1, h2⟩ := ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.D4RX.nonVacuity
  refine ⟨x, h1, h2, fun key kO n cnt m2 wB => ?_, mapShield_refuses_short⟩
  obtain ⟨ha, hh, -⟩ := jSegS_shape key kO n cnt m2 wB
  exact ⟨ha, hh, rfl⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.BatSI
