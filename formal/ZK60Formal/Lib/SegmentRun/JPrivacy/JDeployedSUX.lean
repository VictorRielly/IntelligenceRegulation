/-
Profile J v2 (D109): **the extraction obligation `hExt` at the v2 production instance `jDeployedShieldProtocolSU`
reduces to its far case**: with the log-reading extractor `extSU`, accepting with `Jrel` while `JRelX` fails implies
accepting while IN-C's input is NOT close at the prover's statement and own log. The close part costs nothing: no
collision term, no extraction-failure term.

* `jDeployedSU_verify_some`: the verifier accepts only a statement `some s`.
* **`extSU`** (THE EXTRACTOR at S): at `some s` and the prover's log, `CloseExtJ.extPl` at the decoded endpoint words
  `jEpW` and the built opening data `jEpR`, both at the checked SALTED extractor `jOpsS … log s` (`JEpLinkSU`), and the
  statement's verdict. It reads only the log and the statement.
* **`jRelX_extSU`** (pointwise): `Jrel`, `CloseInJS`, `ZeroInJS` and planes satisfying the classifier's relation at the
  decoded words give `JRelX` at `extSU` (`CloseExtJ.jRelX_extPl` with `JEpLinkSU.jEpOpensS_of_closeIn`).
* **`hExt_le_farSU`**: `Pr[verify ∧ Jrel ∧ ¬ JRelX (extSU)] ≤ Pr[verify ∧ ¬ CloseInJS (statement, own log)]`, given
  `hJ`: on the close case `Jrel` supplies `ZeroInJS` and planes. `hJ` is what `CloseExtJ.planesOk_of_jrelD` gives
  from `JRelD` at the reduction lane's stage relations `InSat := (jcsInRel … ∧ ZeroInJS) ∨ ¬ CloseInJS`,
  `OutSat := jcsOutRel … s.verdict`, with IN-C's token words `jEpW` at `jOpsS`.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at the empty log the salted extractor finds no opening, so `CloseInJS` fails there (`SaltEpxJ.fx_closeInJS_nil`):
the far case is a real event (failure control).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.JEpLinkSU
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.CloseExtJ
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JPrivacy.JDeployedSUX

open scoped ENNReal
open ZK60 ZK60.Exec ZK60.Sound ZK60.TokenRun ZK60.Assembly ZK60.StageX
open ZK60.ProtocolClassify ZK60.ProtocolClassify.RunShapeP
open ZK60.Circuit (GF gP)
open ZK60.D76 ZK60.HonestShield
open ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.RunShape ZK60.RunShape.Shield ZK60.RunShape.ShieldU1
open ZK60.Lib ZK60.Lib.SegmentRun ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JPrivacy
open ZK60.Lib.SegmentRun.JPrivacy.Level1View
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge (JFullSaltedCoins)
open ZK60.Lib.SegmentRun.JPrivacy.InstalledReceiptLaw (JFrames)
open ZK60.Lib.SegmentRun.JPrivacy.JExtractX (JRelX)
open ZK60.Lib.SegmentRun.JPrivacy.JEpLinkU (jEpW jEpR)
open ZK60.Lib.SegmentRun.JPrivacy.JDeployedSU (jDeployedShieldProtocolSU)
open ZK60.Lib.SegmentRun.JPrivacy.JEpLinkSU (jOpsS ZeroInJS jEpOpensS_of_closeIn)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SaltEpxJ (CloseInJS fx_closeInJS_nil)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CloseExtJ (PlanesOk extPl jRelX_extPl)

section AtS

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
  (R : ClassifyRunPublicP shieldS0)
  (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
  (hIn : R.inp.Valid) (hOut : R.out.Valid)
  (cfg : JDeployedConfigS Hdr PB Θ R)
  (dBase : ShieldSample.Draws)
  (rJ : JJointFirstRung) (tJ : JJointTailChain)
  (rB : Fin blocks → JBlkFirstRung) (tB : Fin blocks → JBlkTailChain)

/-- **The verifier accepts only a statement `some s`.** -/
theorem jDeployedSU_verify_some (G : QB Lq → Dig) (st : Option (ClsStmt Hdr)) (rc : Except Unit JFrames)
    (h : (jDeployedShieldProtocolSU Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).verify G () st rc = true) :
    ∃ s, st = some s := by
  cases st with
  | none =>
    have hf : (jDeployedShieldProtocolSU Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).verify G () none rc
        = false := by cases rc <;> rfl
    rw [hf] at h
    exact absurd h Bool.false_ne_true
  | some s => exact ⟨s, rfl⟩

/-- **THE EXTRACTOR AT S**: at `some s`, `extPl` at the decoded endpoint words and the built opening data of the
checked salted extractor on the prover's log, and the statement's verdict. -/
noncomputable def extSU (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ Lq) :
    List (QB Lq × Dig) → Option (ClsStmt Hdr) → Except Unit JFrames → RunExt shieldS0 (EpxSalt 6)
  | log, some s, _ =>
    extPl R (jEpW (Hdr := Hdr) cfg.P₀.stageTag (jOpsS Hdr cfg.P₀.stageTag Lq (le64_of_le20S hL20)
        (shdP_hrS (Hdr := Hdr) cfg.P₀.stageTag hL20) key domain hs hL log s)) s.verdict
      (jEpR (Hdr := Hdr) cfg.P₀.stageTag (jOpsS Hdr cfg.P₀.stageTag Lq (le64_of_le20S hL20)
        (shdP_hrS (Hdr := Hdr) cfg.P₀.stageTag hL20) key domain hs hL log s))
  | _, none, _ => extPl R (fun _ => 0) 0 (jEpR (Hdr := Hdr) cfg.P₀.stageTag (fun _ => none))

/-- **`JRelX` AT THE EXTRACTOR, POINTWISE**: on a log consistent with the oracle, `Jrel`, `CloseInJS`, `ZeroInJS` and
planes satisfying the classifier's relation at the decoded words and the statement's verdict give `JRelX`. -/
theorem jRelX_extSU (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ Lq) (Jrel : Prop) (hJ : Jrel) (G : QB Lq → Dig) (log : List (QB Lq × Dig))
    (hlog : ∀ x ∈ log, x.2 = G x.1) (s : ClsStmt Hdr) (rc : Except Unit JFrames)
    (hcl : CloseInJS Hdr cfg.P₀.stageTag Lq (le64_of_le20S hL20) (shdP_hrS (Hdr := Hdr) cfg.P₀.stageTag hL20) key
      domain hs hL s log)
    (hz : ZeroInJS Hdr cfg.P₀.stageTag Lq (le64_of_le20S hL20) (shdP_hrS (Hdr := Hdr) cfg.P₀.stageTag hL20) key
      domain hs hL s log)
    (hpl : ∃ pl xC, PlanesOk R (jEpW (Hdr := Hdr) cfg.P₀.stageTag (jOpsS Hdr cfg.P₀.stageTag Lq (le64_of_le20S hL20)
      (shdP_hrS (Hdr := Hdr) cfg.P₀.stageTag hL20) key domain hs hL log s)) s.verdict pl xC) :
    JRelX R (jDeployedShieldProtocolSU Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB) Jrel G (some s)
      (extSU Lq hL20 R cfg key domain hs hL log (some s) rc) :=
  jRelX_extPl R (jDeployedShieldProtocolSU Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB) Jrel G (some s) _ _ hJ
    hpl (jEpOpensS_of_closeIn Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB key domain hs hL G log hlog s hcl hz)

/-- **`hExt` IS ITS FAR CASE**: with the extractor `extSU`, accepting with `Jrel` while `JRelX` fails implies accepting
while IN-C's input is not close at the prover's statement and own log, given `hJ` (on the close case `Jrel` supplies
the zero condition and planes; `CloseExtJ.planesOk_of_jrelD`). -/
theorem hExt_le_farSU (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ Lq) (s0 : ClsStmt Hdr)
    (A : OC (QB Lq) Dig (Option (ClsStmt Hdr) × Except Unit JFrames))
    (Jrel : List (QB Lq × Dig) → Option (ClsStmt Hdr) → Except Unit JFrames → (QB Lq → Dig) → Prop)
    (hJ : ∀ G s, (A.runLog G).1.1 = some s → Jrel (A.runLog G).2 (some s) (A.runLog G).1.2 G →
      CloseInJS Hdr cfg.P₀.stageTag Lq (le64_of_le20S hL20) (shdP_hrS (Hdr := Hdr) cfg.P₀.stageTag hL20) key domain
        hs hL s (A.runLog G).2 →
      ZeroInJS Hdr cfg.P₀.stageTag Lq (le64_of_le20S hL20) (shdP_hrS (Hdr := Hdr) cfg.P₀.stageTag hL20) key domain
        hs hL s (A.runLog G).2
      ∧ ∃ pl xC, PlanesOk R (jEpW (Hdr := Hdr) cfg.P₀.stageTag (jOpsS Hdr cfg.P₀.stageTag Lq (le64_of_le20S hL20)
        (shdP_hrS (Hdr := Hdr) cfg.P₀.stageTag hL20) key domain hs hL (A.runLog G).2 s)) s.verdict pl xC) :
    prH (fun G =>
        (jDeployedShieldProtocolSU Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).verify G ()
          (A.runLog G).1.1 (A.runLog G).1.2 = true
        ∧ Jrel (A.runLog G).2 (A.runLog G).1.1 (A.runLog G).1.2 G
        ∧ ¬ JRelX R (jDeployedShieldProtocolSU Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB)
            (Jrel (A.runLog G).2 (A.runLog G).1.1 (A.runLog G).1.2 G) G (A.runLog G).1.1
            (extSU Lq hL20 R cfg key domain hs hL (A.runLog G).2 (A.runLog G).1.1 (A.runLog G).1.2))
      ≤ prH (fun G =>
        (jDeployedShieldProtocolSU Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).verify G ()
          (A.runLog G).1.1 (A.runLog G).1.2 = true
        ∧ ¬ CloseInJS Hdr cfg.P₀.stageTag Lq (le64_of_le20S hL20) (shdP_hrS (Hdr := Hdr) cfg.P₀.stageTag hL20) key
            domain hs hL (((A.runLog G).1.1).getD s0) (A.runLog G).2) := by
  refine prH_mono (fun G hG => ?_)
  obtain ⟨hv, hj, hx⟩ := hG
  obtain ⟨s, hst⟩ := jDeployedSU_verify_some Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB G _ _ hv
  refine ⟨hv, fun hc => hx ?_⟩
  rw [hst, Option.getD_some] at hc
  rw [hst] at hj ⊢
  obtain ⟨hz, hpl⟩ := hJ G s hst hj hc
  exact jRelX_extSU Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB key domain hs hL _ hj G (A.runLog G).2
    (OC.runLog_answer G A) s (A.runLog G).1.2 hc hz hpl

end AtS

/-! ## Non-vacuity -/

/-- Premise: a query bound of at least `2^20` bytes (the deployed `hL20`). Honest: at the empty log `CloseInJS` fails
for every configuration and statement (`fx_closeInJS_nil`), so the far event on the right of `hExt_le_farSU` has
members; control: the extractor's `chooseOr` returns the default when no planes exist (`CloseExtJ.chooseOr_none` at the
empty predicate, `7`, not `3`). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises L := 2 ^ 20 ≤ L
  honestAccepts L := (∀ (tag : MTag) (h64 : 64 ≤ L) (key : Option Dig) (domain : List UInt8)
      (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L) (hrS : 32 + 8 * 6 ≤ L)
      (s : ClsStmt Unit), ¬ CloseInJS Unit tag L h64 hrS key domain hs hL s [])
    ∧ ZK60.Lib.SegmentRun.JRunSoundClosure.CloseExtJ.chooseOr (fun _ : ℕ => False) 7 ≠ 3

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(2 ^ 20 : ℕ), (le_rfl : 2 ^ 20 ≤ 2 ^ 20),
    fun tag h64 key domain hs hL hrS s => fx_closeInJS_nil tag (2 ^ 20) h64 key domain hs hL Unit hrS s,
    by rw [ZK60.Lib.SegmentRun.JRunSoundClosure.CloseExtJ.chooseOr_none _ _ (fun ⟨_, h⟩ => h)]; norm_num⟩

end ZK60.Lib.SegmentRun.JPrivacy.JDeployedSUX
