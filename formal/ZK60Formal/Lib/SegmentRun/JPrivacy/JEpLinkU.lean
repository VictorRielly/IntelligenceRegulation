/-
Profile J (`w16b6j-dev-v1`): **the deterministic link of the extraction term at the production instance**: the input
commitment's closeness on the prover's log gives the input opening at radius `768` (D77 (1) / D77a) of
`JDeployedU.jDeployedShieldProtocolU`, for the extractor that reads the endpoint words and the opening data from the
checked extractor `epxOps` on that log.

* **`epOkU_link`** (generic in the commitment, so in its Merkle leaf encoding): for ANY plane commitment whose plane is a
  token-words plane (`posPlane pos`) with canonical words admissible, and ANY extraction `ops` whose openings verify
  against the statement's root with canonical columns: if the extracted matrix is close inside the columns that open
  (`CloseIn`) and the decoded data rows vanish off the token positions (`hz`), the commitment opens at radius `e` to the
  decoded words, read canonically, with the opening data built from the decoded rows and the extracted salts and paths
  (`BindingUDecode.opensU_of_closeIn` with `posPlane_eq_of_zero`).
* At J: `jOps` (the checked extractor at the statement's input root on a log, J's endpoint geometry: depth `11`, `6`
  rows, `2^11` columns, root read under `abRdIn`), `jMk` (`RunEpXMk.epxMk` at J's commitment `shdP_cin`), `jEpW` (the
  decoded data row at the token positions), `jEpR` (the built opening data), `jZero` (the decoded data row vanishes off
  the token positions); **`jEpOpens_of_closeIn`**: on a log consistent with the oracle, `CloseIn` and `jZero` give
  `opensIn` of `jDeployedShieldProtocolU` at `some s` to `canonWord ∘ jEpW` with `jEpR`;
  **`jEpOkP_of_closeIn`**: the same as `JRelX`'s last conjunct `EpOkP`, for every extraction whose `epW` and `r` are
  `jEpW` and `jEpR`; `jEpOkP_runLog`: at a prover's own log (consistent by `OC.runLog_answer`).

So, on an accepted run, `EpOkP` fails at such an extraction only where `CloseIn` fails (the far case, the extraction
term's first part) or `jZero` fails. `jZero` is NOT supplied by J's IN-C relation `Stages.jcsInRel` (`InSat` on the
`128` token words only); the endpoint's data row has `256` words (`shdP_stgInLay`), and W16R2 bounds its vanishing past
the tokens by a stage doom cover (`RunStgShieldInZero`, `shdU1_inst_hdzero`). See the lane record.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the closeness premise is inhabited (every matrix is close inside the full
column set to the whole space, at radius `0`), and failure fixture: no matrix is close inside the empty column set at
radius `0` over a nonempty column type, so `CloseIn` constrains the link.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.JDeployedU
import ZK60Formal.RunEpXMk
import ZK60Formal.BindingUDecode
import ZK60Formal.BindingUTest
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JPrivacy.JEpLinkU

open scoped ENNReal
open ZK60 ZK60.Exec ZK60.Sound ZK60.TokenRun ZK60.Assembly ZK60.StageX
open ZK60.ProtocolClassify ZK60.ProtocolClassify.RunShapeP
open ZK60.Circuit (GF gP)
open ZK60.D76 ZK60.HonestShield
open ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.RunShape ZK60.RunShape.Shield ZK60.RunShape.ShieldU1
open ZK60.Lib ZK60.Lib.SegmentRun ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JPrivacy.Level1View
open ZK60.Lib.SegmentRun.JPrivacy.InstalledReceiptLaw
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge
open ZK60.Lib.SegmentRun.JPrivacy.JProductionReadyBridge
open ZK60.Lib.SegmentRun.JPrivacy.WireVerifyHEndpointBridge (JDeployedConfig)
open ZK60.Lib.SegmentRun.JPrivacy.JDeployedU (jDeployedShieldProtocolU jDeployedU_opensIn_some)

/-! ## 1. The link, generic in the commitment -/

section Generic

variable {T St Salt : Type} (C : PlaneCommit (T → ℕ) St Salt)

/-- **The decoded words at the token positions** (generic). -/
noncomputable def epWOf (pos : T → Fin C.dR × Fin C.n) (ops : Fin C.N → Option (MerkleOpening Dig Dig (ColR C.R)))
    (e : ℕ) : T → GF :=
  fun t => (C.decodeIn ops e).1 (C.place (pos t).1) (pos t).2

/-- **The built opening data** (generic). -/
noncomputable def epROf (mk : C.SaltMk) (ops : Fin C.N → Option (MerkleOpening Dig Dig (ColR C.R))) (e : ℕ) : Salt :=
  mk.bld (C.decodeIn ops e).1 (C.decodeIn ops e).2 (C.exSalt ops) (C.exPath ops)

/-- **THE DETERMINISTIC LINK** (generic in the commitment and its leaf encoding): extracted openings that verify against
the statement's root with canonical columns, the extracted matrix close inside the columns that open, and the decoded
data rows vanishing off the token positions give the opening at radius `e` to the decoded words, read canonically,
with the built opening data. -/
theorem epOkU_link (mk : C.SaltMk) (L : ℕ) (h64 : 64 ≤ L) (hr : 8 * C.R ≤ L) (e : ℕ) (G : QB L → Dig) (s : St)
    (pos : T → Fin C.dR × Fin C.n) (hplane : ∀ x, C.plane x = posPlane pos x)
    (hokC : ∀ x, (∀ t, x t < gP) → C.ok x)
    (ops : Fin C.N → Option (MerkleOpening Dig Dig (ColR C.R)))
    (hops : ∀ j o, ops j = some o → (merkleEncB C.tag L C.R h64 hr).Opens G C.depth (C.root s) j.val o)
    (hcan : ∀ j o, ops j = some o → ∀ a ∈ o.col.1, a.Canon)
    (hcl : CloseIn (LinearMap.range (encLin (Q := C.Q) C.pts C.form)) e (exX ops) (exU ops))
    (hz : ∀ k i, (¬ ∃ t, pos t = (k, i)) → (C.decodeIn ops e).1 (C.place k) i = 0) :
    C.OpensU L h64 hr e G s (fun t => canonWord (epWOf C pos ops e t)) (epROf C mk ops e) := by
  refine C.opensU_of_closeIn mk L h64 hr e G s ops hops hcan _ (exX_spec _) _ (exU_spec _) hcl _
    (hokC _ (fun t => canonWord_lt _)) ?_
  intro k
  rw [hplane]
  exact congrFun (posPlane_eq_of_zero (fun k i => (C.decodeIn ops e).1 (C.place k) i) hz) k

end Generic

/-! ## 2. At J's production instance -/

section AtJ

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
  (R : ClassifyRunPublicP shieldS0)
  (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
  (hIn : R.inp.Valid) (hOut : R.out.Valid)
  (cfg : JDeployedConfig Hdr PB Θ R)
  (dBase : ShieldSample.Draws)
  (rJ : JJointFirstRung) (tJ : JJointTailChain)
  (rB : Fin blocks → JBlkFirstRung) (tB : Fin blocks → JBlkTailChain)

/-- **J's extraction of the input endpoint's openings**: the checked extractor at the statement's input root on a log
(depth `11`, `6` rows, `2^11` columns, the root read under `abRdIn`), at the stage tag `tag`. -/
noncomputable def jOps (tag : MTag) (h64 : 64 ≤ Lq) (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ Lq)
    (log : List (QB Lq × Dig)) (s : ClsStmt Hdr) :
    Fin (2 ^ 11) → Option (MerkleOpening Dig Dig (ColR 6)) :=
  epxOps tag Lq h64 key domain hs hL abRdIn 11 6 (N := 2 ^ 11) log s

/-- **J's opening-data builder** (`epxMk` at J's input commitment `shdP_cin`). -/
noncomputable def jMk (tag : MTag) : (shdP_cin Hdr tag).SaltMk :=
  epxMk 6 1 shdP_epPlace shdP_epPos_injective shdP_epPlace_injective ClsStmt.inRoot tag

/-- **The extracted endpoint words**: the decoded data row at the token positions. -/
noncomputable def jEpW (tag : MTag) (ops : Fin (2 ^ 11) → Option (MerkleOpening Dig Dig (ColR 6))) :
    shieldS0.Tok → GF :=
  epWOf (shdP_cin Hdr tag) shdP_epPos ops 768

/-- **The extracted opening data**: built from the decoded rows and the extracted salts and paths. -/
noncomputable def jEpR (tag : MTag) (ops : Fin (2 ^ 11) → Option (MerkleOpening Dig Dig (ColR 6))) : EpxSalt 6 :=
  epROf (shdP_cin Hdr tag) (jMk (Hdr := Hdr) tag) ops 768

/-- **The decoded data row vanishes off the token positions.** -/
def jZero (tag : MTag) (ops : Fin (2 ^ 11) → Option (MerkleOpening Dig Dig (ColR 6))) : Prop :=
  ∀ k i, (¬ ∃ t, shdP_epPos t = (k, i)) → ((shdP_cin Hdr tag).decodeIn ops 768).1 ((shdP_cin Hdr tag).place k) i = 0

/-- **J's endpoint closeness** (the J7 stage covers' `CloseIn` term, at `ops`). -/
def jClose (tag : MTag) (ops : Fin (2 ^ 11) → Option (MerkleOpening Dig Dig (ColR 6))) : Prop :=
  CloseIn (LinearMap.range (encLin (Q := (shdP_cin Hdr tag).Q) (shdP_cin Hdr tag).pts (shdP_cin Hdr tag).form)) 768
    (exX ops) (exU ops)

/-- **THE LINK AT J'S PRODUCTION INSTANCE**: on a log consistent with the oracle, closeness of the endpoint at the
statement's input root and the decoded data row vanishing off the token positions give the input opening of
`jDeployedShieldProtocolU` (radius `768`) at `some s` to the decoded words with the built opening data. -/
theorem jEpOpens_of_closeIn (h64 : 64 ≤ Lq) (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ Lq)
    (G : QB Lq → Dig) (log : List (QB Lq × Dig)) (hlog : ∀ x ∈ log, x.2 = G x.1) (s : ClsStmt Hdr)
    (hcl : jClose (Hdr := Hdr) cfg.P₀.stageTag (jOps Lq cfg.P₀.stageTag h64 key domain hs hL log s))
    (hz : jZero (Hdr := Hdr) cfg.P₀.stageTag (jOps Lq cfg.P₀.stageTag h64 key domain hs hL log s)) :
    (jDeployedShieldProtocolU Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).opensIn G (some s)
      (fun t => canonWord (jEpW (Hdr := Hdr) cfg.P₀.stageTag (jOps Lq cfg.P₀.stageTag h64 key domain hs hL log s) t))
      (jEpR (Hdr := Hdr) cfg.P₀.stageTag (jOps Lq cfg.P₀.stageTag h64 key domain hs hL log s)) := by
  have hops : ∀ (j : Fin (2 ^ 11)) (o : MerkleOpening Dig Dig (ColR 6)),
      jOps Lq cfg.P₀.stageTag h64 key domain hs hL log s j = some o →
        (merkleEncB cfg.P₀.stageTag Lq 6 h64 (shdP_hr (Hdr := Hdr) cfg.P₀.stageTag hL20)).Opens G 11 s.inRoot j.val o :=
    fun j o h => epxAt_opens cfg.P₀.stageTag Lq h64 key domain hs hL abRdIn 11 6 (shdP_hr (Hdr := Hdr) cfg.P₀.stageTag hL20) G
      s.inRoot log hlog j.val o h
  have hcan : ∀ (j : Fin (2 ^ 11)) (o : MerkleOpening Dig Dig (ColR 6)),
      jOps Lq cfg.P₀.stageTag h64 key domain hs hL log s j = some o → ∀ a ∈ o.col.1, a.Canon :=
    fun j o h => ex_hcan cfg.P₀.stageTag Lq h64 key domain hs hL abRdIn 11 6 log s j o h
  have h1 := epOkU_link (shdP_cin Hdr cfg.P₀.stageTag) (jMk cfg.P₀.stageTag) Lq h64
    (shdP_hr (Hdr := Hdr) cfg.P₀.stageTag hL20) 768 G s shdP_epPos (fun _ => rfl) (fun _ hx => hx)
    (jOps Lq cfg.P₀.stageTag h64 key domain hs hL log s) hops hcan hcl hz
  exact h1

/-- **`JRelX`'s last conjunct `EpOkP` at J's production instance**, for every extraction whose endpoint words and
opening data are `jEpW` and `jEpR` at `ops := jOps … log s`. -/
theorem jEpOkP_of_closeIn (h64 : 64 ≤ Lq) (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ Lq)
    (G : QB Lq → Dig) (log : List (QB Lq × Dig)) (hlog : ∀ x ∈ log, x.2 = G x.1) (s : ClsStmt Hdr)
    (e : RunExt shieldS0 (EpxSalt 6))
    (hW : e.epW = jEpW (Hdr := Hdr) cfg.P₀.stageTag (jOps Lq cfg.P₀.stageTag h64 key domain hs hL log s))
    (hRr : e.r = jEpR (Hdr := Hdr) cfg.P₀.stageTag (jOps Lq cfg.P₀.stageTag h64 key domain hs hL log s))
    (hcl : jClose (Hdr := Hdr) cfg.P₀.stageTag (jOps Lq cfg.P₀.stageTag h64 key domain hs hL log s))
    (hz : jZero (Hdr := Hdr) cfg.P₀.stageTag (jOps Lq cfg.P₀.stageTag h64 key domain hs hL log s)) :
    EpOkP (jDeployedShieldProtocolU Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB) G (some s) e := by
  show (jDeployedShieldProtocolU Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).opensIn G (some s)
    (fun t => canonWord (e.epW t)) e.r
  rw [hW, hRr]
  exact jEpOpens_of_closeIn Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB h64 key domain hs hL G log hlog s
    hcl hz

/-- **At a prover's own log** (consistent with the oracle by `OC.runLog_answer`). -/
theorem jEpOkP_runLog (h64 : 64 ≤ Lq) (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ Lq) {α : Type}
    (A : OC (QB Lq) Dig α) (G : QB Lq → Dig) (s : ClsStmt Hdr) (e : RunExt shieldS0 (EpxSalt 6))
    (hW : e.epW = jEpW (Hdr := Hdr) cfg.P₀.stageTag (jOps Lq cfg.P₀.stageTag h64 key domain hs hL (A.runLog G).2 s))
    (hRr : e.r = jEpR (Hdr := Hdr) cfg.P₀.stageTag (jOps Lq cfg.P₀.stageTag h64 key domain hs hL (A.runLog G).2 s))
    (hcl : jClose (Hdr := Hdr) cfg.P₀.stageTag (jOps Lq cfg.P₀.stageTag h64 key domain hs hL (A.runLog G).2 s))
    (hz : jZero (Hdr := Hdr) cfg.P₀.stageTag (jOps Lq cfg.P₀.stageTag h64 key domain hs hL (A.runLog G).2 s)) :
    EpOkP (jDeployedShieldProtocolU Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB) G (some s) e :=
  jEpOkP_of_closeIn Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB h64 key domain hs hL G (A.runLog G).2
    (OC.runLog_answer G A) s e hW hRr hcl hz

end AtJ

/-! ## Non-vacuity -/

/-- The closeness premise is inhabited (every matrix is close inside the full column set to the whole space, at radius
`0`); failure fixture: over one column, no matrix is close inside the empty column set at radius `0`. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Fin 1 → Fin 1 → ℚ
  premises f := ¬ CloseIn (⊤ : Submodule ℚ (Fin 1 → ℚ)) 0 (∅ : Finset (Fin 1)) f
  honestAccepts f := CloseIn (⊤ : Submodule ℚ (Fin 1 → ℚ)) 0 Finset.univ f

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := by
  refine ⟨fun _ _ => 0, ?_, ?_⟩
  · rintro ⟨S, hS, hcard, -⟩
    have h0 : S = ∅ := Finset.subset_empty.mp hS
    rw [h0] at hcard
    simp at hcard
  · refine ⟨Finset.univ, le_rfl, by simp, fun a => ?_⟩
    exact Code.mem_agreeOn.mpr ⟨_, Submodule.mem_top, fun _ _ => rfl⟩

end ZK60.Lib.SegmentRun.JPrivacy.JEpLinkU
