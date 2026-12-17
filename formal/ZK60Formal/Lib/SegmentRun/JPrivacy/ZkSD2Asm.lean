/-
Route (b1), D110, piece [D]: **`D2` at the final instance** (`d2At`), at exactly `ZkSD2Pub.d2A`'s type, so
`ZkSAsm.DPartA.D2`'s: the 28 segments on `segPick` with `good := jAccepts .. (vJ B W v)`, the tower side
`S := towSideAt B ..`, the endpoint family `ep := ZkSD2TIn.epTot B ..` (`nativeEndpointsTotal`) and the host draws
`hdOfAt W v := ⟨νBlkOf cfg u, νOut2Of u, νOut4Of u⟩` read from the answers (`u := extend (vJ B W v)`).

* `pubOfV` (`ZkSD2Rd.pubOfAcc`: the public halves, from `jAccepts`);
* the input halves: **`incInp`** (segment `0`: `incFL1`, `incTv`, `inc_hterm`), **`blkInp k`** (segment `k + 1`:
  `blkFL1`, `blkTv`, `blk_hterm`), **`outInp`** (segment `27`: `outFL1`, `outTv`, `out_hterm`), with `hf`, `hstd`,
  `hsumH` from `incFL1_facts` / `blkFL1_facts` / `blkFL1_hsumH` / `outFL1_facts` / `outFL1_hsumH` under the code
  checks `jAccepts` gives (`inc_premises_of_jAccepts`, `blk_premises_of_jAccepts`, `out_premises_of_jAccepts`);
* `inpCast` (transport along an equation of segment indices), **`inpAt`** (segment `s` by its kind);
* **`d2At`**: `d2A B (towSideAt B ..) hdOfAt (epTot B ..) goodAt pubOfV (inpAt ..)`, with the Level-2 slot of the
  table randomness fixed to `l2Fix` (it feeds only the `M` fields, never the slot polynomials).

Premises of `d2At`: the run's public objects (`R`, `hR`, `hWeights`, `hIn`, `hOut`, `cfg`, `dBase`, the rungs),
`B : BPartA ..` (piece [B]), `hdom`, `hsh` (public length bounds), `hx0 : Nonempty (JAdmInput R)` and
`hPins : JConfigPinsS R cfg` (public pins). No law, no conclusion-carrying premise.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): segment `5` is the block segment of block `4`; failure control
(`nonVacuity_discriminates`): segment `0` is IN-C, not a block segment.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.ZkSD2TOu
import ZK60Formal.Lib.SegmentRun.JPrivacy.ZkSD2TBk
import ZK60Formal.Lib.SegmentRun.JPrivacy.ZkSD2Pub

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 1024

namespace ZK60.Lib.SegmentRun.JPrivacy.ZkSD2Asm

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Circuit ZK60.Sound ZK60.J
open ZK60.HonestShield ZK60.ProtocolClassify
open ZK60.RunShape ZK60.RunShape.Shield ZK60.RunShape.ShieldU1
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.SampleSJ (JConfigPinsS)
open ZK60.Lib.SegmentRun.JPrivacy.ShieldProtocolBridge (AdmissibleFor)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.Level1View (JJointFirstRung JJointTailChain JBlkFirstRung JBlkTailChain)
open ZK60.Lib.SegmentRun.JPrivacy.NativeSourceAndTrace (JNativeL1Coins JNativeL1View)
open ZK60.Lib.SegmentRun.JPrivacy.CompleteNativeCoinsBridge (jInstalledEpSpec)
open ZK60.Lib.SegmentRun.JPrivacy.AstParams (HostDraws astHostCoeffs astJointRung astJointTail astBlkRung
  astBlkTail astKs astQs)
open ZK60.Lib.SegmentRun.JPrivacy.B1RunProg (JAdmInput)
open ZK60.Lib.SegmentRun.JPrivacy.B1ShapeIndep (jAccepts)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSAInst (BPartA)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDTowAt (towSideAt vJ)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2Pub (SegPub SegInp d2A)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2Rd (pubOfAcc segBlk)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2IncF (incFL1 incFL1_facts incFL1_hsumH inc_premises_of_jAccepts)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2BlkG (blkSeg)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2BlkH (νBlkOf blkFL1 blkFL1_hsumH blk_premises_of_jAccepts)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2BlkS (blkFL1_facts)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2OutF (νOut2Of νOut4Of outFL1 outFL1_facts outFL1_hsumH
  out_premises_of_jAccepts)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2TIn (epTot epRdOf incTv inc_hterm)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2TOu (outTv out_hterm)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2TBk (blkTv blk_hterm)

/-! ## 1. Segment indices -/

/-- A segment other than `0` and `27` is block `s - 1`'s. -/
theorem blkSeg_segBlk (s : Fin 28) (h0 : s.val ≠ 0) (h27 : s.val ≠ 27) : blkSeg (segBlk s h0 h27) = s :=
  Fin.ext (by show s.val - 1 + 1 = s.val; omega)

/-- The Level-2 slot fixed in the table randomness (it feeds only the `M` fields). -/
noncomputable def l2Fix : ShdL2Coins GF shdP_K shdP_L2Spec := Classical.arbitrary _

section Asm

variable {Hdr PB Θ : Type} {Lq : ℕ} {hL20 : 2 ^ 20 ≤ Lq}
  {R : ClassifyRunPublicP shieldS0} {hR : ShieldU1Run R} {hWeights : ∀ b ∈ R.blks, b.pub.Valid}
  {hIn : R.inp.Valid} {hOut : R.out.Valid} {cfg : JDeployedConfigS Hdr PB Θ R}
  {dBase : ShieldSample.Draws}
  {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
  (B : BPartA (Hdr := Hdr) (PB := PB) (Θ := Θ) Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB)
  (hdom : (startMsg cfg.domain).length ≤ Lq)
  (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ Lq) (hx0 : Nonempty (JAdmInput R))
  (hPins : JConfigPinsS R cfg)

/-! ## 2. The public objects -/

/-- **The host draws read from the answers.** -/
noncomputable def hdOfAt (W : Unit) (v : Fin (B.FM W).k → Dig) : HostDraws :=
  ⟨νBlkOf cfg (extend (vJ B W v)), νOut2Of (extend (vJ B W v)), νOut4Of (extend (vJ B W v))⟩

/-- **The branch condition**: the deployed run accepts the answer vector. -/
def goodAt (W : Unit) (v : Fin (B.FM W).k → Dig) : Prop :=
  jAccepts Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase hx0 rJ tJ rB tB (vJ B W v)

/-- **The public halves** at an accepted answer vector. -/
noncomputable def pubOfV (W : Unit) (v : Fin (B.FM W).k → Dig) (h : goodAt B hdom hsh hx0 W v) (s : Fin 28) :
    SegPub s (astHostCoeffs (hdOfAt B W v)) :=
  pubOfAcc Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase hx0 (vJ B W v) h s _

/-! ## 3. The input halves -/

variable (W : Unit) (v : Fin (B.FM W).k → Dig) (h : goodAt B hdom hsh hx0 W v) (verdict : ℕ)

/-- **Segment `0`'s input half.** -/
noncomputable def incInp :
    SegInp ⟨0, by decide⟩ (astHostCoeffs (hdOfAt B W v)) (pubOfV B hdom hsh hx0 W v h ⟨0, by decide⟩).ρ
      (AdmissibleFor R verdict)
      (JNativeL1Coins jInstalledEpSpec (astJointRung ((towSideAt B hdom hsh hx0).jdOf W v))
        (astJointTail ((towSideAt B hdom hsh hx0).jdOf W v))
        (fun k => astBlkRung ((towSideAt B hdom hsh hx0).bdOf W v k))
        (fun k => astBlkTail ((towSideAt B hdom hsh hx0).bdOf W v k)))
      (JNativeL1View jInstalledEpSpec astKs (astJointRung ((towSideAt B hdom hsh hx0).jdOf W v))
        (fun k => astBlkRung ((towSideAt B hdom hsh hx0).bdOf W v k)))
      ((towSideAt B hdom hsh hx0).D1 (epTot B hdom hsh hPins) W v verdict).view where
  f e ω t := incFL1 hR hWeights hIn cfg hPins dBase (l2Fix ⟨0, by decide⟩) verdict (extend (vJ B W v)) e ω t
  hf e ω t := by
    obtain ⟨hbad, hdef⟩ := inc_premises_of_jAccepts Lq hL20 hR hWeights hIn hOut cfg hdom hsh dBase hx0
      rJ tJ rB tB (vJ B W v) h verdict e
    exact (incFL1_facts hR hWeights hIn cfg hPins dBase _ verdict _ hbad hdef e ω t).1
  hstd e ω t _ := by
    obtain ⟨hbad, hdef⟩ := inc_premises_of_jAccepts Lq hL20 hR hWeights hIn hOut cfg hdom hsh dBase hx0
      rJ tJ rB tB (vJ B W v) h verdict e
    exact (incFL1_facts hR hWeights hIn cfg hPins dBase _ verdict _ hbad hdef e ω t).2
  T t v₁ := incTv cfg verdict (extend (vJ B W v)) (epRdOf B hdom hsh hPins W v verdict v₁.1).1
    (v₁.2.1.2.1 ⟨0, by decide⟩) t
  hterm e ω t := inc_hterm B hdom hsh hx0 hPins W v verdict e ω h (l2Fix ⟨0, by decide⟩) t
  hsumH e ω t hk := incFL1_hsumH hR hWeights hIn cfg hPins dBase _ verdict _ _ e ω t hk

/-- **Block segment `k + 1`'s input half.** -/
noncomputable def blkInp (k : Fin blocks) :
    SegInp (blkSeg k) (astHostCoeffs (hdOfAt B W v)) (pubOfV B hdom hsh hx0 W v h (blkSeg k)).ρ
      (AdmissibleFor R verdict)
      (JNativeL1Coins jInstalledEpSpec (astJointRung ((towSideAt B hdom hsh hx0).jdOf W v))
        (astJointTail ((towSideAt B hdom hsh hx0).jdOf W v))
        (fun k => astBlkRung ((towSideAt B hdom hsh hx0).bdOf W v k))
        (fun k => astBlkTail ((towSideAt B hdom hsh hx0).bdOf W v k)))
      (JNativeL1View jInstalledEpSpec astKs (astJointRung ((towSideAt B hdom hsh hx0).jdOf W v))
        (fun k => astBlkRung ((towSideAt B hdom hsh hx0).bdOf W v k)))
      ((towSideAt B hdom hsh hx0).D1 (epTot B hdom hsh hPins) W v verdict).view where
  f e ω t := blkFL1 hR hWeights hIn cfg dBase l2Fix verdict (extend (vJ B W v)) e ω k t
  hf e ω t := by
    obtain ⟨hbad, hdef⟩ := blk_premises_of_jAccepts Lq hL20 hR hWeights hIn hOut cfg hdom hsh dBase hx0
      rJ tJ rB tB (vJ B W v) h verdict e k
    exact (blkFL1_facts hR hWeights hIn cfg dBase l2Fix verdict _ k hbad hdef e ω t).1
  hstd e ω t hk := by
    obtain ⟨hbad, hdef⟩ := blk_premises_of_jAccepts Lq hL20 hR hWeights hIn hOut cfg hdom hsh dBase hx0
      rJ tJ rB tB (vJ B W v) h verdict e k
    exact (blkFL1_facts hR hWeights hIn cfg dBase l2Fix verdict _ k hbad hdef e ω t).2 hk
  T t v₁ := blkTv cfg verdict (extend (vJ B W v)) (v₁.2.2 k).2.1
    (v₁.2.1.2.1 ⟨2 * k.val + 1, by have := ZkSD2BlkF.blk_lt k; unfold sites planes; omega⟩)
    (v₁.2.1.2.1 ⟨2 * (k.val + 1), by have := ZkSD2BlkF.blk_lt k; unfold sites planes; omega⟩) k t
  hterm e ω t := blk_hterm B hdom hsh hx0 (epTot B hdom hsh hPins) W v verdict e ω h l2Fix k t
  hsumH e ω t hk := by
    obtain ⟨hbad, hdef⟩ := blk_premises_of_jAccepts Lq hL20 hR hWeights hIn hOut cfg hdom hsh dBase hx0
      rJ tJ rB tB (vJ B W v) h verdict e k
    exact blkFL1_hsumH hR hWeights hIn cfg dBase l2Fix verdict _ k hbad hdef _ rfl e ω t hk

/-- **Segment `27`'s input half.** -/
noncomputable def outInp :
    SegInp ⟨27, by decide⟩ (astHostCoeffs (hdOfAt B W v)) (pubOfV B hdom hsh hx0 W v h ⟨27, by decide⟩).ρ
      (AdmissibleFor R verdict)
      (JNativeL1Coins jInstalledEpSpec (astJointRung ((towSideAt B hdom hsh hx0).jdOf W v))
        (astJointTail ((towSideAt B hdom hsh hx0).jdOf W v))
        (fun k => astBlkRung ((towSideAt B hdom hsh hx0).bdOf W v k))
        (fun k => astBlkTail ((towSideAt B hdom hsh hx0).bdOf W v k)))
      (JNativeL1View jInstalledEpSpec astKs (astJointRung ((towSideAt B hdom hsh hx0).jdOf W v))
        (fun k => astBlkRung ((towSideAt B hdom hsh hx0).bdOf W v k)))
      ((towSideAt B hdom hsh hx0).D1 (epTot B hdom hsh hPins) W v verdict).view where
  f e ω t := outFL1 hR hWeights hIn hOut cfg dBase l2Fix verdict (extend (vJ B W v)) e ω t
  hf e ω t := by
    obtain ⟨hbad, hdef⟩ := out_premises_of_jAccepts Lq hL20 hR hWeights hIn hOut cfg hdom hsh dBase hx0
      rJ tJ rB tB (vJ B W v) h verdict e
    exact (outFL1_facts hR hWeights hIn hOut cfg dBase l2Fix verdict _ hbad hdef e ω t).1
  hstd e ω t hk := by
    obtain ⟨hbad, hdef⟩ := out_premises_of_jAccepts Lq hL20 hR hWeights hIn hOut cfg hdom hsh dBase hx0
      rJ tJ rB tB (vJ B W v) h verdict e
    exact (outFL1_facts hR hWeights hIn hOut cfg dBase l2Fix verdict _ hbad hdef e ω t).2 hk
  T t v₁ := outTv cfg verdict (extend (vJ B W v)) (epRdOf B hdom hsh hPins W v verdict v₁.1).2
    (v₁.2.1.2.1 ⟨53, by decide⟩) t
  hterm e ω t := out_hterm B hdom hsh hx0 hPins W v verdict e ω h l2Fix t
  hsumH e ω t hk := by
    obtain ⟨hbad, hdef⟩ := out_premises_of_jAccepts Lq hL20 hR hWeights hIn hOut cfg hdom hsh dBase hx0
      rJ tJ rB tB (vJ B W v) h verdict e
    exact outFL1_hsumH hR hWeights hIn hOut cfg dBase l2Fix verdict _ hbad hdef _ rfl rfl e ω t hk

/-- Transport of an input half along an equation of segment indices. -/
noncomputable def inpCast {s s' : Fin 28} (hs : s = s')
    (x : SegInp s (astHostCoeffs (hdOfAt B W v)) (pubOfV B hdom hsh hx0 W v h s).ρ (AdmissibleFor R verdict)
      (JNativeL1Coins jInstalledEpSpec (astJointRung ((towSideAt B hdom hsh hx0).jdOf W v))
        (astJointTail ((towSideAt B hdom hsh hx0).jdOf W v))
        (fun k => astBlkRung ((towSideAt B hdom hsh hx0).bdOf W v k))
        (fun k => astBlkTail ((towSideAt B hdom hsh hx0).bdOf W v k)))
      (JNativeL1View jInstalledEpSpec astKs (astJointRung ((towSideAt B hdom hsh hx0).jdOf W v))
        (fun k => astBlkRung ((towSideAt B hdom hsh hx0).bdOf W v k)))
      ((towSideAt B hdom hsh hx0).D1 (epTot B hdom hsh hPins) W v verdict).view) :
    SegInp s' (astHostCoeffs (hdOfAt B W v)) (pubOfV B hdom hsh hx0 W v h s').ρ (AdmissibleFor R verdict)
      (JNativeL1Coins jInstalledEpSpec (astJointRung ((towSideAt B hdom hsh hx0).jdOf W v))
        (astJointTail ((towSideAt B hdom hsh hx0).jdOf W v))
        (fun k => astBlkRung ((towSideAt B hdom hsh hx0).bdOf W v k))
        (fun k => astBlkTail ((towSideAt B hdom hsh hx0).bdOf W v k)))
      (JNativeL1View jInstalledEpSpec astKs (astJointRung ((towSideAt B hdom hsh hx0).jdOf W v))
        (fun k => astBlkRung ((towSideAt B hdom hsh hx0).bdOf W v k)))
      ((towSideAt B hdom hsh hx0).D1 (epTot B hdom hsh hPins) W v verdict).view := by
  subst hs
  exact x

/-- **Segment `s`'s input half**, by its kind. -/
noncomputable def inpAt (s : Fin 28) :
    SegInp s (astHostCoeffs (hdOfAt B W v)) (pubOfV B hdom hsh hx0 W v h s).ρ (AdmissibleFor R verdict)
      (JNativeL1Coins jInstalledEpSpec (astJointRung ((towSideAt B hdom hsh hx0).jdOf W v))
        (astJointTail ((towSideAt B hdom hsh hx0).jdOf W v))
        (fun k => astBlkRung ((towSideAt B hdom hsh hx0).bdOf W v k))
        (fun k => astBlkTail ((towSideAt B hdom hsh hx0).bdOf W v k)))
      (JNativeL1View jInstalledEpSpec astKs (astJointRung ((towSideAt B hdom hsh hx0).jdOf W v))
        (fun k => astBlkRung ((towSideAt B hdom hsh hx0).bdOf W v k)))
      ((towSideAt B hdom hsh hx0).D1 (epTot B hdom hsh hPins) W v verdict).view :=
  if h0 : s.val = 0 then
    inpCast B hdom hsh hx0 hPins W v h verdict (Fin.ext h0.symm) (incInp B hdom hsh hx0 hPins W v h verdict)
  else if h27 : s.val = 27 then
    inpCast B hdom hsh hx0 hPins W v h verdict (Fin.ext h27.symm) (outInp B hdom hsh hx0 hPins W v h verdict)
  else
    inpCast B hdom hsh hx0 hPins W v h verdict (blkSeg_segBlk s h0 h27)
      (blkInp B hdom hsh hx0 hPins W v h verdict (segBlk s h0 h27))

end Asm

/-! ## 4. `D2` -/

section D2

variable {Hdr PB Θ : Type} {Lq : ℕ} {hL20 : 2 ^ 20 ≤ Lq}
  {R : ClassifyRunPublicP shieldS0} {hR : ShieldU1Run R} {hWeights : ∀ b ∈ R.blks, b.pub.Valid}
  {hIn : R.inp.Valid} {hOut : R.out.Valid} {cfg : JDeployedConfigS Hdr PB Θ R}
  {dBase : ShieldSample.Draws}
  {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}

/-- **`D2` at the final instance**, at exactly `ZkSAsm.DPartA.D2`'s type with `jdOf`, `bdOf`, `D1` the tower side
`towSideAt B ..`'s and `hdOf := hdOfAt B`. -/
noncomputable def d2At
    (B : BPartA (Hdr := Hdr) (PB := PB) (Θ := Θ) Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB)
    (hdom : (startMsg cfg.domain).length ≤ Lq)
    (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ Lq) (hx0 : Nonempty (JAdmInput R))
    (hPins : JConfigPinsS R cfg) :
    (W : Unit) → (v : Fin (B.FM W).k → Dig) → (verdict : ℕ) → (s : Fin 28) →
      ShdSegL2Data GF shdP_K (AdmissibleFor R verdict)
        (JNativeL1Coins jInstalledEpSpec (astJointRung ((towSideAt B hdom hsh hx0).jdOf W v))
          (astJointTail ((towSideAt B hdom hsh hx0).jdOf W v))
          (fun k => astBlkRung ((towSideAt B hdom hsh hx0).bdOf W v k))
          (fun k => astBlkTail ((towSideAt B hdom hsh hx0).bdOf W v k)))
        (JNativeL1View jInstalledEpSpec astKs (astJointRung ((towSideAt B hdom hsh hx0).jdOf W v))
          (fun k => astBlkRung ((towSideAt B hdom hsh hx0).bdOf W v k)))
        ((towSideAt B hdom hsh hx0).D1 (epTot B hdom hsh hPins) W v verdict).view (shdSegKind s)
        (shdSegHosts (astHostCoeffs (hdOfAt B W v)) s) shdP_U (7 : GF) (shdP_L2Spec s) (astQs s) :=
  d2A B (towSideAt B hdom hsh hx0) (hdOfAt B) (epTot B hdom hsh hPins) (goodAt B hdom hsh hx0)
    (pubOfV B hdom hsh hx0) (fun W v h verdict s => inpAt B hdom hsh hx0 hPins W v h verdict s)

/-- On an accepted answer vector `d2At` is the actual segment data. -/
theorem d2At_pos (B : BPartA (Hdr := Hdr) (PB := PB) (Θ := Θ) Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB)
    (hdom : (startMsg cfg.domain).length ≤ Lq)
    (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ Lq) (hx0 : Nonempty (JAdmInput R))
    (hPins : JConfigPinsS R cfg) (W : Unit) (v : Fin (B.FM W).k → Dig) (verdict : ℕ) (s : Fin 28)
    (h : goodAt B hdom hsh hx0 W v) :
    d2At B hdom hsh hx0 hPins W v verdict s =
      ZkSD2Pub.segL2 (pubOfV B hdom hsh hx0 W v h s) (inpAt B hdom hsh hx0 hPins W v h verdict s) :=
  ZkSD2Pub.segPick_pos _ h

end D2

/-! ## Non-vacuity -/

/-- Premise: segment `5` is neither IN-C nor OUT-C. Honest: it is block `4`'s segment. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Fin 28
  premises s := s.val ≠ 0 ∧ s.val ≠ 27
  honestAccepts s := ∀ (h0 : s.val ≠ 0) (h27 : s.val ≠ 27), blkSeg (segBlk s h0 h27) = s

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨⟨5, by decide⟩, ⟨by decide, by decide⟩, fun h0 h27 => blkSeg_segBlk _ h0 h27⟩

/-- **Failure control**: segment `0` is IN-C, not a block segment (every block segment has index at least `1`). -/
theorem nonVacuity_discriminates : ∀ k : Fin blocks, blkSeg k ≠ ⟨0, by decide⟩ := by
  intro k h
  have := congrArg Fin.val h
  simp [blkSeg] at this

end ZK60.Lib.SegmentRun.JPrivacy.ZkSD2Asm
