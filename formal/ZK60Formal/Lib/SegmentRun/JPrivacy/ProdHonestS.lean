/-
Profile J v2 (D109), D113 (3), D114: **an accepted honest receipt exists at the production-shaped run**.

The combined seal's completeness field speaks about EVERY admissible input, with probability at least `1 - 2^-40` over the
oracle and the prover's coins. At `ProdShapeS.prodRunS` (the moderate-sexual template, `n = 55`, verdict row `127`) that
probability is positive, so some oracle and some coins give an honest receipt that the verifier accepts.

* **`prod_honest_receipt`**: for every admissible input of `prodRunS`, some oracle and coins make the honest prover's
  receipt accepted, with the model's public output, and with both commitments open to the input and the hidden output;
* **`prod_honest_receipt_two`**: in particular for the two different inputs `prodTokA` and `prodTokB`.

Not shown: which oracle or coins; a computed receipt; anything at the PRODUCTION weights (`prodRunS` has synthetic
weights). Nothing here is about the BLAKE3 oracle of the running code.

No premise beyond the query bound `2^20 ≤ Lq < 2^64`, and none carries a conclusion.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): both inputs have an accepted honest receipt at `Lq = 2^20`; failure control:
the content with the control id `999` is refused by the model, so the theorem does not apply to it.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.ProdSealS
import ZK60Formal.Lib.SegmentRun.JPrivacy.ZkSNVAcc
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 4000
set_option synthInstance.maxSize 1024

namespace ZK60.Lib.SegmentRun.JPrivacy.ProdHonestS

open ZK60
open ZK60.J (blocks)
open ZK60.RunShape (classifyModelP classifySpecP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2V (jDeployedShieldProtocolSUV)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2Inst (jDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.Leakage (JChunkGeom)
open ZK60.Lib.SegmentRun.JPrivacy.Level1View (JJointFirstRung JJointTailChain JBlkFirstRung JBlkTailChain)
open ZK60.Lib.SegmentRun.JPrivacy.ProdShapeS
open ZK60.Lib.SegmentRun.JPrivacy.ProdWitS (prodTokA prodTokB prodTok_two prodTokS ctlContent_refused)

/-- **An accepted honest receipt for the input `x`** at the production-shaped run: some oracle and coins at which the
verifier accepts the honest prover's receipt, its statement carries the model's public output, and its two commitments open
to `x` and to the model's hidden output. -/
def HonestReceiptS (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (dBase : ShieldSample.Draws) (rJ : JJointFirstRung) (tJ : JJointTailChain)
    (rB : Fin blocks → JBlkFirstRung) (tB : Fin blocks → JBlkTailChain) (x : shieldS0.Tok → ℕ) : Prop :=
  let M := classifyModelP prodRunS
  let P := jDeployedShieldProtocolSUV Lq hL20 prodRunS prodRunS_shieldU1 prodRunS_weightsValid prodRunS_inValid
    prodRunS_outValid (jDeployedConfigS prodRunS) dBase rJ tJ rB tB
  ∃ G c, P.verify G () (P.prove G () x c).1 (P.prove G () x c).2 = true
    ∧ P.ypub (P.prove G () x c).1 = M.publicPart (M.forward () x)
    ∧ (∃ r, P.opensIn G (P.prove G () x c).1 x r)
    ∧ ∃ r, P.opensOut G (P.prove G () x c).1 (M.hiddenPart (M.forward () x)) r

/-- **EVERY ADMISSIBLE INPUT OF THE PRODUCTION-SHAPED RUN HAS AN ACCEPTED HONEST RECEIPT**, for all draws and tower
rungs: the seal's completeness at `prodRunS`, whose error `2^-40` is below `1`. -/
theorem prod_honest_receipt (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (hL64 : Lq < 2 ^ 64) (dBase : ShieldSample.Draws)
    (rJ : JJointFirstRung) (tJ : JJointTailChain) (rB : Fin blocks → JBlkFirstRung) (tB : Fin blocks → JBlkTailChain)
    (x : shieldS0.Tok → ℕ) (hx : (classifyModelP prodRunS).admissible x) :
    HonestReceiptS Lq hL20 dBase rJ tJ rB tB x :=
  ZkSNVAcc.exists_of_prHC _
    ((ProdSealS.sealSUV15_atProd dBase rJ tJ rB tB (⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ : JChunkGeom) Lq hL20 hL64).complete () x hx)
    InstalledRefusalBound.epsCTarget_lt_one

/-- The two different inputs of `ProdWitS.prodTok_two` each have an accepted honest receipt. -/
theorem prod_honest_receipt_two (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (hL64 : Lq < 2 ^ 64) (dBase : ShieldSample.Draws)
    (rJ : JJointFirstRung) (tJ : JJointTailChain) (rB : Fin blocks → JBlkFirstRung) (tB : Fin blocks → JBlkTailChain) :
    HonestReceiptS Lq hL20 dBase rJ tJ rB tB prodTokA ∧ HonestReceiptS Lq hL20 dBase rJ tJ rB tB prodTokB :=
  ⟨prod_honest_receipt Lq hL20 hL64 dBase rJ tJ rB tB _ prodTok_two.1,
    prod_honest_receipt Lq hL20 hL64 dBase rJ tJ rB tB _ prodTok_two.2.1⟩

/-! ## Non-vacuity -/

/-- Premise: the pair is `(prodTokA, prodTokB)`. Honest: the two are different and each has an accepted honest receipt at
`Lq = 2^20`, for all draws and rungs; failure control: the content with the control id `999` is refused by the model. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := (shieldS0.Tok → ℕ) × (shieldS0.Tok → ℕ)
  premises x := x = (prodTokA, prodTokB)
  honestAccepts x := x.1 ≠ x.2
    ∧ (∀ dBase rJ tJ rB tB, HonestReceiptS (2 ^ 20) le_rfl dBase rJ tJ rB tB x.1
        ∧ HonestReceiptS (2 ^ 20) le_rfl dBase rJ tJ rB tB x.2)
    ∧ classifySpecP prodRunS (prodTokS fun _ => 999) = none

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(prodTokA, prodTokB), rfl, prodTok_two.2.2,
    fun dBase rJ tJ rB tB => prod_honest_receipt_two _ le_rfl (by norm_num) dBase rJ tJ rB tB, ctlContent_refused⟩

end ZK60.Lib.SegmentRun.JPrivacy.ProdHonestS
