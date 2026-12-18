/-
Profile J v2 (D109), D113 (2) and (3): **the combined seal at every run meeting the class facts, at every header with a
production request's word lengths, and at the production-shaped run**. Every theorem here is an APPLICATION of the combined
seal `sealSUV15`; nothing is proved again. This is the only file of the group that imports the seal's module, and it names
the module once, in its `open` line.

* **`seal_of_pubSat`**: the seal at any configuration from `ProdShapeS.PubSatS`; the binders that do not occur in the
  conclusion (the field, the fixed values used inside the reductions) are filled in here;
* **`sealSUV15_atClass`**: the seal at `jDeployedConfigS R` for EVERY run with the installed calibrations, valid blocks,
  valid IN-C and OUT-C data and vocabulary `131072`. Left: the run, its class facts, the query bound
  `2^20 ≤ Lq < 2^64`, and the binders that do not constrain (the replaced draws, the tower rungs, the chunk geometry);
* **`sealSUV15_atShape`**: the same from `ProdShape` (any of the three policies, any `n` in its range), the block classes,
  an int16 embedding and the margin vector's range: what the external certificate has to supply for the production run;
* **`sealSUV15_atHdr`**: the seal at every header map into the production header family (`HdrFamS.InHdrFam`, a condition on
  word lengths only). That the real requests' words have these lengths is the config export's claim, not proved here;
* **`sealSUV15_atProd`**: the seal at `prodRunS`, the production-shaped run with SYNTHETIC weights, which has two
  different admissible inputs with one public view (`ProdWitS.prodTok_two`, `prodTok_sameView`).

Not shown: that the production weights meet the class facts (the external certificate
`scripts/zk60_check_j_prod_cert.py`); an honest run of the prover inside Lean at `prodRunS`; a second real request
encoding, or a run matching it (the two-header fixture's second header is zero bytes of a moderate-hate `n = 1` request's
lengths, paired with the same run).

No premise carries a conclusion. The targets are the seal's.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at `prodRunS` the sealed statement holds at the deployed configuration and
at both headers of the two-header one (the exported header and the synthetic, length-only one, each with `prodRunS`), with
two different admissible inputs of one published leak; failure control: the run with `g0 = 128` is outside the OUT-C
class, so the seal does not apply to it.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.SolB1DSeal
import ZK60Formal.Lib.SegmentRun.JPrivacy.ProdWitS
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 1024

namespace ZK60.Lib.SegmentRun.JPrivacy.ProdSealS

open ZK60 ZK60.Exec ZK60.ProtocolClassify
open ZK60.Block (i16)
open ZK60.RunShape (ClassifyRunPublicP classifyModelP classifyArithP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.RunShape.ShieldU1 (ShieldU1Run)
open ZK60.J (blocks)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinD111 (εJ_d111)
open ZK60.Lib.SegmentRun.JRunSoundClosure.HdrFamS (HdrPol InHdrFam fxTwoHdr)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2V (jDeployedShieldProtocolSUV)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2Inst (jDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.Leakage (JChunkGeom jPublishedLeak)
open ZK60.Lib.SegmentRun.JPrivacy.Level1View (JJointFirstRung JJointTailChain JBlkFirstRung JBlkTailChain)
open ZK60.Lib.SegmentRun.JPrivacy.ProdShapeS
open ZK60.Lib.SegmentRun.JPrivacy.ProdWitS (prodTokA prodTokB prodTok_two prodTok_sameView)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DSeal (sealSUV15)

section Seal

variable (dBase : ShieldSample.Draws) (rJ : JJointFirstRung) (tJ : JJointTailChain)
  (rB : Fin blocks → JBlkFirstRung) (tB : Fin blocks → JBlkTailChain) (geom : JChunkGeom)

/-- **The sealed statement** at a run, a configuration and the public premises `h`: `ProductionReadyL` of the deployed
protocol at the approved targets (the seal's own conclusion). -/
def SealedS {Hdr PB Θ : Type} {Lq : ℕ} {R : ClassifyRunPublicP shieldS0} {cfg : JDeployedConfigS Hdr PB Θ R}
    (h : PubSatS Lq R cfg) : Prop :=
  ProductionReadyL (classifyModelP R) (classifyArithP R)
    (jDeployedShieldProtocolSUV Lq h.hL20 R h.hR h.hWeights h.hIn h.hOut cfg dBase rJ tJ rB tB) (jPublishedLeak R geom)
    εcTarget εJ_d111 εsTarget εzkTarget

/-- **The seal from the bundled public premises**, at any configuration: `sealSUV15` with its field taken from
`PubSatS.hK` and the fixed values of its reductions filled in. -/
theorem seal_of_pubSat {Hdr PB Θ : Type} {Lq : ℕ} {R : ClassifyRunPublicP shieldS0} {cfg : JDeployedConfigS Hdr PB Θ R}
    (h : PubSatS Lq R cfg) : SealedS dBase rJ tJ rB tB geom h := by
  obtain ⟨K, iF, iT, iD, iA, U, hU, hbij, hK⟩ := h.hK
  exact sealSUV15 Lq h.hL20 R cfg h.hp h.hL64 h.h64 U hU hbij hK cfg.refusedStmt ⟨[], [], true⟩
    (([], none), ⟨zeroDig, zeroDig, zeroDig, [], ⟨[], [], []⟩, ⟨[], [], []⟩, ⟨[], [], []⟩⟩) cfg.refusedStmt 0 h.hR
    geom
    h.hdom h.hWeights h.hIn h.hOut dBase rJ tJ rB tB h.hPV h.hVV h.hEF h.hPv (Nat.zero_le _) rfl h.hio h.hRValid h.hPins

/-- **THE SEAL AT EVERY RUN MEETING THE CLASS FACTS** (`sealSUV15` at `jDeployedConfigS R`): no premise is about a
particular run, and none about the configuration. -/
theorem sealSUV15_atClass (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (hL64 : Lq < 2 ^ 64) (R : ClassifyRunPublicP shieldS0)
    (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid) (hIn : R.inp.Valid) (hOut : R.out.Valid)
    (hV : R.inp.V = 131072) :
    ProductionReadyL (classifyModelP R) (classifyArithP R)
      (jDeployedShieldProtocolSUV Lq hL20 R hR hWeights hIn hOut (jDeployedConfigS R) dBase rJ tJ rB tB)
      (jPublishedLeak R geom) εcTarget εJ_d111 εsTarget εzkTarget :=
  seal_of_pubSat dBase rJ tJ rB tB geom (pubSat_of_class Lq hL20 hL64 R hR hWeights hIn hOut hV)

/-- **THE SEAL AT EVERY RUN OF THE PRODUCTION SHAPE**: any of the three policies, any `n` in its range, the production
scalars and calibrations; the weights enter through their classes only (valid blocks, an int16 embedding, a margin vector
in `[-32767, 32767]`). -/
theorem sealSUV15_atShape (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (hL64 : Lq < 2 ^ 64) (R : ClassifyRunPublicP shieldS0)
    {p : HdrPol} {n : ℕ} (hS : ProdShape p n R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
    (hemb : ∀ v i, i16 (R.inp.emb v i)) (hw : ∀ i, |R.out.wΔ i| ≤ 32767) :
    ProductionReadyL (classifyModelP R) (classifyArithP R)
      (jDeployedShieldProtocolSUV Lq hL20 R hS.cal hWeights (hS.inValid hemb) (hS.outValid hw) (jDeployedConfigS R)
        dBase rJ tJ rB tB)
      (jPublishedLeak R geom) εcTarget εJ_d111 εsTarget εzkTarget :=
  sealSUV15_atClass dBase rJ tJ rB tB geom Lq hL20 hL64 R hS.cal hWeights (hS.inValid hemb) (hS.outValid hw) hS.V

/-- **THE SEAL AT EVERY HEADER WITH A PRODUCTION REQUEST'S WORD LENGTHS**: the class facts and any header map into the
production header family, which reads lengths only (the exported lengths of the three policies at every `n`); `hdr` is any
of its headers, not related to `R`. -/
theorem sealSUV15_atHdr (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (hL64 : Lq < 2 ^ 64) (R : ClassifyRunPublicP shieldS0)
    (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid) (hIn : R.inp.Valid) (hOut : R.out.Valid)
    (hV : R.inp.V = 131072) {Hdr : Type} (hw : Hdr → ClsHdrW) (hf : ∀ h, InHdrFam (hw h)) (hdr : Hdr) :
    ProductionReadyL (classifyModelP R) (classifyArithP R)
      (jDeployedShieldProtocolSUV Lq hL20 R hR hWeights hIn hOut (hdrConfigS hw hdr R) dBase rJ tJ rB tB)
      (jPublishedLeak R geom) εcTarget εJ_d111 εsTarget εzkTarget :=
  seal_of_pubSat dBase rJ tJ rB tB geom (pubSat_hdr Lq hL20 hL64 R hR hWeights hIn hOut hV hw hf hdr)

/-- **THE SEAL AT THE PRODUCTION-SHAPED RUN** `prodRunS` (`n = 55`, row `127`, the production OUT-C scalars; SYNTHETIC
weights, not the production ones). It has two different admissible inputs with one public view (`ProdWitS.prodTok_two`,
`ProdWitS.prodTok_sameView`), so its hiding statements separate a hidden input from its public view. -/
theorem sealSUV15_atProd (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (hL64 : Lq < 2 ^ 64) :
    ProductionReadyL (classifyModelP prodRunS) (classifyArithP prodRunS)
      (jDeployedShieldProtocolSUV Lq hL20 prodRunS prodRunS_shieldU1 prodRunS_weightsValid prodRunS_inValid
        prodRunS_outValid (jDeployedConfigS prodRunS) dBase rJ tJ rB tB)
      (jPublishedLeak prodRunS geom) εcTarget εJ_d111 εsTarget εzkTarget :=
  sealSUV15_atClass dBase rJ tJ rB tB geom Lq hL20 hL64 prodRunS prodRunS_shieldU1 prodRunS_weightsValid prodRunS_inValid
    prodRunS_outValid prodRunS_shape.V

end Seal

/-! ## Non-vacuity -/

/-- Premise: the run and inputs are `(prodRunS, prodTokA, prodTokB)`. Honest: the public premises hold at the deployed
configuration and at both headers of the two-header one (the second a synthetic, length-only header, with the same run),
the sealed statement holds there for all draws, rungs and chunk geometries, and the two inputs are admissible, different
and of one published leak; failure control: the run with `g0 = 128` is outside the OUT-C class. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ClassifyRunPublicP shieldS0 × (shieldS0.Tok → ℕ) × (shieldS0.Tok → ℕ)
  premises x := x = (prodRunS, prodTokA, prodTokB)
  honestAccepts x :=
    (∃ h : PubSatS (2 ^ 20) x.1 (jDeployedConfigS x.1),
      ∀ dBase rJ tJ rB tB geom, SealedS dBase rJ tJ rB tB geom h)
    ∧ (∀ b : Bool, ∃ h : PubSatS (2 ^ 20) x.1 (hdrConfigS fxTwoHdr b x.1),
      ∀ dBase rJ tJ rB tB geom, SealedS dBase rJ tJ rB tB geom h)
    ∧ fxTwoHdr true ≠ fxTwoHdr false
    ∧ (classifyModelP x.1).admissible x.2.1 ∧ (classifyModelP x.1).admissible x.2.2 ∧ x.2.1 ≠ x.2.2
    ∧ (∀ geom, jPublishedLeak x.1 geom x.2.1 = jPublishedLeak x.1 geom x.2.2)
    ∧ ¬ badG0RunS.out.Valid

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(prodRunS, prodTokA, prodTokB), rfl,
    ⟨prodRunS_pubSat _ le_rfl (by norm_num), fun dBase rJ tJ rB tB geom => seal_of_pubSat dBase rJ tJ rB tB geom _⟩,
    fun b => ⟨pubSat_twoHdr _ le_rfl (by norm_num) prodRunS prodRunS_shieldU1 prodRunS_weightsValid prodRunS_inValid
      prodRunS_outValid prodRunS_shape.V b, fun dBase rJ tJ rB tB geom => seal_of_pubSat dBase rJ tJ rB tB geom _⟩,
    twoHdr_ne, prodTok_two.1, prodTok_two.2.1, prodTok_two.2.2, fun geom => (prodTok_sameView geom).2,
    badG0RunS_outInvalid⟩

end ZK60.Lib.SegmentRun.JPrivacy.ProdSealS
