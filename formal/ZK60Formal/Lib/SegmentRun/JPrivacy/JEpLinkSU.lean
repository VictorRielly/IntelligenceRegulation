/-
Profile J v2 (D109, the salted Merkle leaf): **the deterministic link of the extraction term at the v2 production
instance** `JDeployedSU.jDeployedShieldProtocolSU`: IN-C's input closeness on the prover's log at the salted extractor
(`SaltEpxJ.CloseInJS`) and the decoded data row vanishing off the token positions give the input opening at radius `768`
(D77 (1) / D77a) to the decoded words, with the built opening data. The twin of `JEpLinkU` at the salted leaf.

* **`epOkSU_link`** (generic in the commitment): extracted openings that open against the statement's root under the
  SALTED bounded encoding with canonical columns, `CloseIn` inside the columns that open, and the decoded data rows
  vanishing off the token positions give `OpensSU … e` to the decoded words (`JEpLinkU.epWOf`) with the built opening
  data (`JEpLinkU.epROf`); `JDeployedSU.opensSU_of_closeIn` with `posPlane_eq_of_zero`.
* At S: `jOpsS` (the checked salted extractor `epxOpsS` at the statement's input root, J's endpoint geometry),
  `closeInJS_iff` (`CloseInJS` IS `JEpLinkU.jClose` at `jOpsS`, `Iff.rfl`), **`ZeroInJS`** (the decoded data row
  vanishes off the token positions, at `jOpsS`; the salted twin of `ZeroClJ.ZeroInJ`), **`jEpOpensS_of_closeIn`**,
  **`jEpOkPS_of_closeIn`** (`JRelX`'s `EpOkP` at `jDeployedShieldProtocolSU` for every extraction whose `epW` and `r`
  are `jEpW` and `jEpR` at `jOpsS`), **`jEpOkPS_runLog`** (at a prover's own log). The word and opening-data builders
  `jEpW`, `jEpR` and the commitment's `SaltMk` `jMk` are `JEpLinkU`'s: they read the extracted openings only, not the
  leaf.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at the deployed input commitment's geometry the zero-padding condition
`ZeroInJS` is a real constraint: the token positions `shdP_epPos` do not cover the data row (`128` of `256` words), so
some position is off the tokens (`fx_off_token`); failure control: the token positions are injective
(`shdP_epPos_injective`), so not every position is off the tokens.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.JEpLinkU
import ZK60Formal.Lib.SegmentRun.JPrivacy.JDeployedSU
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SaltEpxJ
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JPrivacy.JEpLinkSU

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
open ZK60.Lib.SegmentRun.JPrivacy.JEpLinkU (epWOf epROf jMk jEpW jEpR jZero jClose)
open ZK60.Lib.SegmentRun.JPrivacy.JDeployedSU (OpensSU opensSU_of_closeIn jDeployedShieldProtocolSU)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SaltEpxJ (epxOpsS epxAtS_opens exS_hcan CloseInJS)

/-! ## 1. The link at the salted leaf, generic in the commitment -/

section Generic

variable {T St Salt : Type} (C : PlaneCommit (T → ℕ) St Salt)

/-- **THE DETERMINISTIC LINK AT THE SALTED LEAF** (generic in the commitment): extracted openings that open against the
statement's root under the salted encoding with canonical columns, the extracted matrix close inside the columns that
open, and the decoded data rows vanishing off the token positions give the salted opening at radius `e` to the decoded
words, read canonically, with the built opening data. -/
theorem epOkSU_link (mk : C.SaltMk) (L : ℕ) (h64 : 64 ≤ L) (hrS : 32 + 8 * C.R ≤ L) (e : ℕ) (G : QB L → Dig) (s : St)
    (pos : T → Fin C.dR × Fin C.n) (hplane : ∀ x, C.plane x = posPlane pos x)
    (hokC : ∀ x, (∀ t, x t < gP) → C.ok x)
    (ops : Fin C.N → Option (MerkleOpening Dig Dig (ColR C.R)))
    (hops : ∀ j o, ops j = some o → (saltedMerkleEncB C.tag L C.R h64 hrS).Opens G C.depth (C.root s) j.val o)
    (hcan : ∀ j o, ops j = some o → ∀ a ∈ o.col.1, a.Canon)
    (hcl : CloseIn (LinearMap.range (encLin (Q := C.Q) C.pts C.form)) e (exX ops) (exU ops))
    (hz : ∀ k i, (¬ ∃ t, pos t = (k, i)) → (C.decodeIn ops e).1 (C.place k) i = 0) :
    OpensSU C L h64 hrS e G s (fun t => canonWord (epWOf C pos ops e t)) (epROf C mk ops e) := by
  refine opensSU_of_closeIn C L h64 hrS mk e G s ops hops hcan _ (exX_spec _) _ (exU_spec _) hcl _
    (hokC _ (fun t => canonWord_lt _)) ?_
  intro k
  rw [hplane]
  exact congrFun (posPlane_eq_of_zero (fun k i => (C.decodeIn ops e).1 (C.place k) i) hz) k

end Generic

/-! ## 2. The extractor, the closeness and the zero condition at S -/

section Terms

variable (Hdr : Type) (tag : MTag) (L : ℕ) (h64 : 64 ≤ L) (hrS : 32 + 8 * 6 ≤ L) (key : Option Dig)
  (domain : List UInt8) (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)

/-- **J's extraction of the input endpoint's salted openings**: the checked salted extractor at the statement's input
root on a log (depth `11`, `6` rows, `2^11` columns, the root read under `abRdIn`). -/
noncomputable def jOpsS (log : List (QB L × Dig)) (s : ClsStmt Hdr) :
    Fin (2 ^ 11) → Option (MerkleOpening Dig Dig (ColR 6)) :=
  epxOpsS tag L h64 key domain hs hL abRdIn 11 6 hrS (N := 2 ^ 11) log s

/-- **`CloseInJS` is `jClose` at the salted extractor.** -/
theorem closeInJS_iff (s : ClsStmt Hdr) (log : List (QB L × Dig)) :
    CloseInJS Hdr tag L h64 hrS key domain hs hL s log
      ↔ jClose (Hdr := Hdr) tag (jOpsS Hdr tag L h64 hrS key domain hs hL log s) :=
  Iff.rfl

/-- **THE ZERO CONDITION AT S**: the decoded input data row vanishes off the token positions, read at the salted
extractor on a log at the statement's input root (`ZeroClJ.ZeroInJ` at `jOpsS`). -/
def ZeroInJS (s : ClsStmt Hdr) (lg : List (QB L × Dig)) : Prop :=
  jZero (Hdr := Hdr) tag (jOpsS Hdr tag L h64 hrS key domain hs hL lg s)

end Terms

/-! ## 3. The link at the v2 production instance -/

section AtS

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
  (R : ClassifyRunPublicP shieldS0)
  (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
  (hIn : R.inp.Valid) (hOut : R.out.Valid)
  (cfg : JDeployedConfigS Hdr PB Θ R)
  (dBase : ShieldSample.Draws)
  (rJ : JJointFirstRung) (tJ : JJointTailChain)
  (rB : Fin blocks → JBlkFirstRung) (tB : Fin blocks → JBlkTailChain)

/-- **THE LINK AT THE v2 PRODUCTION INSTANCE**: on a log consistent with the oracle, `CloseInJS` and `ZeroInJS` at the
statement give the input opening of `jDeployedShieldProtocolSU` (radius `768`) at `some s` to the decoded words with
the built opening data. -/
theorem jEpOpensS_of_closeIn (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ Lq)
    (G : QB Lq → Dig) (log : List (QB Lq × Dig)) (hlog : ∀ x ∈ log, x.2 = G x.1) (s : ClsStmt Hdr)
    (hcl : CloseInJS Hdr cfg.P₀.stageTag Lq (le64_of_le20S hL20) (shdP_hrS (Hdr := Hdr) cfg.P₀.stageTag hL20) key
      domain hs hL s log)
    (hz : ZeroInJS Hdr cfg.P₀.stageTag Lq (le64_of_le20S hL20) (shdP_hrS (Hdr := Hdr) cfg.P₀.stageTag hL20) key
      domain hs hL s log) :
    (jDeployedShieldProtocolSU Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).opensIn G (some s)
      (fun t => canonWord (jEpW (Hdr := Hdr) cfg.P₀.stageTag (jOpsS Hdr cfg.P₀.stageTag Lq (le64_of_le20S hL20)
        (shdP_hrS (Hdr := Hdr) cfg.P₀.stageTag hL20) key domain hs hL log s) t))
      (jEpR (Hdr := Hdr) cfg.P₀.stageTag (jOpsS Hdr cfg.P₀.stageTag Lq (le64_of_le20S hL20)
        (shdP_hrS (Hdr := Hdr) cfg.P₀.stageTag hL20) key domain hs hL log s)) := by
  have hops : ∀ (j : Fin (2 ^ 11)) (o : MerkleOpening Dig Dig (ColR 6)),
      jOpsS Hdr cfg.P₀.stageTag Lq (le64_of_le20S hL20) (shdP_hrS (Hdr := Hdr) cfg.P₀.stageTag hL20) key domain hs hL
        log s j = some o →
        (saltedMerkleEncB cfg.P₀.stageTag Lq 6 (le64_of_le20S hL20) (shdP_hrS (Hdr := Hdr) cfg.P₀.stageTag hL20)).Opens
          G 11 s.inRoot j.val o :=
    fun j o h => epxAtS_opens cfg.P₀.stageTag Lq (le64_of_le20S hL20) key domain hs hL abRdIn 11 6
      (shdP_hrS (Hdr := Hdr) cfg.P₀.stageTag hL20) G s.inRoot log hlog j.val o h
  have hcan : ∀ (j : Fin (2 ^ 11)) (o : MerkleOpening Dig Dig (ColR 6)),
      jOpsS Hdr cfg.P₀.stageTag Lq (le64_of_le20S hL20) (shdP_hrS (Hdr := Hdr) cfg.P₀.stageTag hL20) key domain hs hL
        log s j = some o → ∀ a ∈ o.col.1, a.Canon :=
    fun j o h => exS_hcan cfg.P₀.stageTag Lq (le64_of_le20S hL20) key domain hs hL abRdIn 11 6
      (shdP_hrS (Hdr := Hdr) cfg.P₀.stageTag hL20) log s j o h
  exact epOkSU_link (shdP_cin Hdr cfg.P₀.stageTag) (jMk cfg.P₀.stageTag) Lq (le64_of_le20S hL20)
    (shdP_hrS (Hdr := Hdr) cfg.P₀.stageTag hL20) 768 G s shdP_epPos (fun _ => rfl) (fun _ hx => hx)
    (jOpsS Hdr cfg.P₀.stageTag Lq (le64_of_le20S hL20) (shdP_hrS (Hdr := Hdr) cfg.P₀.stageTag hL20) key domain hs hL
      log s) hops hcan hcl hz

/-- **`JRelX`'s last conjunct `EpOkP` at the v2 production instance**, for every extraction whose endpoint words and
opening data are `jEpW` and `jEpR` at `ops := jOpsS … log s`. -/
theorem jEpOkPS_of_closeIn (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ Lq)
    (G : QB Lq → Dig) (log : List (QB Lq × Dig)) (hlog : ∀ x ∈ log, x.2 = G x.1) (s : ClsStmt Hdr)
    (e : RunExt shieldS0 (EpxSalt 6))
    (hW : e.epW = jEpW (Hdr := Hdr) cfg.P₀.stageTag (jOpsS Hdr cfg.P₀.stageTag Lq (le64_of_le20S hL20)
      (shdP_hrS (Hdr := Hdr) cfg.P₀.stageTag hL20) key domain hs hL log s))
    (hRr : e.r = jEpR (Hdr := Hdr) cfg.P₀.stageTag (jOpsS Hdr cfg.P₀.stageTag Lq (le64_of_le20S hL20)
      (shdP_hrS (Hdr := Hdr) cfg.P₀.stageTag hL20) key domain hs hL log s))
    (hcl : CloseInJS Hdr cfg.P₀.stageTag Lq (le64_of_le20S hL20) (shdP_hrS (Hdr := Hdr) cfg.P₀.stageTag hL20) key
      domain hs hL s log)
    (hz : ZeroInJS Hdr cfg.P₀.stageTag Lq (le64_of_le20S hL20) (shdP_hrS (Hdr := Hdr) cfg.P₀.stageTag hL20) key
      domain hs hL s log) :
    EpOkP (jDeployedShieldProtocolSU Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB) G (some s) e := by
  show (jDeployedShieldProtocolSU Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).opensIn G (some s)
    (fun t => canonWord (e.epW t)) e.r
  rw [hW, hRr]
  exact jEpOpensS_of_closeIn Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB key domain hs hL G log hlog s hcl hz

/-- **At a prover's own log** (consistent with the oracle by `OC.runLog_answer`). -/
theorem jEpOkPS_runLog (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ Lq) {α : Type}
    (A : OC (QB Lq) Dig α) (G : QB Lq → Dig) (s : ClsStmt Hdr) (e : RunExt shieldS0 (EpxSalt 6))
    (hW : e.epW = jEpW (Hdr := Hdr) cfg.P₀.stageTag (jOpsS Hdr cfg.P₀.stageTag Lq (le64_of_le20S hL20)
      (shdP_hrS (Hdr := Hdr) cfg.P₀.stageTag hL20) key domain hs hL (A.runLog G).2 s))
    (hRr : e.r = jEpR (Hdr := Hdr) cfg.P₀.stageTag (jOpsS Hdr cfg.P₀.stageTag Lq (le64_of_le20S hL20)
      (shdP_hrS (Hdr := Hdr) cfg.P₀.stageTag hL20) key domain hs hL (A.runLog G).2 s))
    (hcl : CloseInJS Hdr cfg.P₀.stageTag Lq (le64_of_le20S hL20) (shdP_hrS (Hdr := Hdr) cfg.P₀.stageTag hL20) key
      domain hs hL s (A.runLog G).2)
    (hz : ZeroInJS Hdr cfg.P₀.stageTag Lq (le64_of_le20S hL20) (shdP_hrS (Hdr := Hdr) cfg.P₀.stageTag hL20) key
      domain hs hL s (A.runLog G).2) :
    EpOkP (jDeployedShieldProtocolSU Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB) G (some s) e :=
  jEpOkPS_of_closeIn Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB key domain hs hL G (A.runLog G).2
    (OC.runLog_answer G A) s e hW hRr hcl hz

end AtS

/-! ## Non-vacuity -/

/-- **The zero condition constrains the decoded row**: at the deployed endpoint geometry some data position is off the
token positions (`128` tokens, `256` words). -/
theorem fx_off_token : ∃ i : Fin (2 ^ 8), ¬ ∃ t, shdP_epPos t = ((0 : Fin 1), i) := by
  by_contra h
  push Not at h
  choose f hf using h
  have hinj : Function.Injective f := fun a b hab => by
    have := (hf a).symm.trans (hab ▸ hf b)
    exact (Prod.mk.inj this).2
  have h := Fintype.card_le_of_injective f hinj
  change Fintype.card (Fin (2 ^ 8)) ≤ Fintype.card (Fin 128) at h
  simp at h

/-- Premise: the token positions are injective (the commitment's layout). Honest: some data position is off the
tokens, so `ZeroInJS` asks a real vanishing; control: not every position is off the tokens (token `0` sits at one). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := shieldS0.Tok → Fin 1 × Fin (2 ^ 8)
  premises f := Function.Injective f ∧ ¬ (∀ i : Fin (2 ^ 8), ¬ ∃ t, f t = ((0 : Fin 1), i))
  honestAccepts f := ∃ i : Fin (2 ^ 8), ¬ ∃ t, f t = ((0 : Fin 1), i)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := by
  refine ⟨shdP_epPos, ⟨shdP_epPos_injective, fun h => ?_⟩, fx_off_token⟩
  let t0 : shieldS0.Tok := ⟨0, by show 0 < 128; norm_num⟩
  have h0 := h (shdP_epPos t0).2
  apply h0
  refine ⟨t0, ?_⟩
  exact Prod.ext (Subsingleton.elim _ _) rfl

end ZK60.Lib.SegmentRun.JPrivacy.JEpLinkSU
