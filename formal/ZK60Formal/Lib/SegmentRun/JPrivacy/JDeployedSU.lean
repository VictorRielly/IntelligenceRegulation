/-
Profile J v2 (D109): **the deployed v2 protocol with D77's input opening at the salted leaf**, the soundness target.

`DeployedV2.jDeployedShieldProtocolS` takes `opensIn` to be the ALL-columns salted opening `PlaneCommit.OpensS` of the
input commitment `shdP_cin`. As at v1 (D75 (1), L24-1), the knowledge statement is false at such an instance: the
verifier checks `256` of the `2,048` columns, so a prover that corrupts one column is accepted with constant
probability while no opening of every column exists. D77 (1) fixed the input opening at the unique-decoding radius
(`e = 768`, D77a / L48), and `JDeployedU.jDeployedShieldProtocolU` is that instance at v1. This module is its salted twin:

* **`OpensSU`**: `v` admissible and all but at most `e` columns open under the salted bounded encoding (the encoding of
  `OpensS`); `opensSU_of_opensS`: a full salted opening is one at every radius;
* **`opensSU_of_decoded`**, **`opensSU_of_closeIn`**: `BindingUDecode`'s decoding link with the salted encoding in
  `hops` and in the conclusion (the decoding itself, `decodeIn`, `agree_of_closeIn`, `column_mk`, is leaf-free and is
  reused);
* **`jDeployedShieldProtocolSU`**: `jDeployedShieldProtocolS` with ONE field changed, `opensIn` is `OpensSU … 768` at
  `some s` (`False` at `none`, as before); `jDeployedSU_verify`, `jDeployedSU_ypub`,
  `jDeployedSU_opensOut`, `jDeployedSU_leak` (`rfl`); `jDeployedSU_opensIn_some`; **`jDeployedSU_opensIn_of`**: every
  opening of S is one of the new instance, so the honest prover's still is one.

No new premise. Non-vacuity (`nonVacuitySpec`, `nonVacuity`), at the radius `768` (which meets `2e + n + Q ≤ N` at
`shdP_cin`): every full salted opening of the deployed input commitment is one at the radius (`opensSU_of_opensS`);
failure fixtures: the radius `769` breaks unique decoding, and an inadmissible value opens at no radius
(`not_opensSU_of_not_ok`). `opensSU_full_radius` shows the radius is load-bearing.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.DeployedV2
import ZK60Formal.BindingUDecode
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000

namespace ZK60.Lib.SegmentRun.JPrivacy.JDeployedSU

open scoped ENNReal
open ZK60 ZK60.Exec ZK60.Sound ZK60.Circuit ZK60.HonestShield
open ZK60.J ZK60.ProtocolClassify ZK60.ProtocolClassify.RunShapeP
open ZK60.RunShape ZK60.RunShape.Shield ZK60.RunShape.ShieldU1
open ZK60.Lib ZK60.Lib.SegmentRun ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JPrivacy
open ZK60.Lib.SegmentRun.JPrivacy.TowerView
open ZK60.Lib.SegmentRun.JPrivacy.Level1View
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge (JFullSaltedCoins)

/-! ## 1. The salted opening at a radius, and the decoding link -/

section Plane

variable {V' St' Salt : Type} (C : PlaneCommit V' St' Salt) (L : ℕ) (h64 : 64 ≤ L) (hrS : 32 + 8 * C.R ≤ L)

/-- **The salted opening at the unique-decoding radius `e`**: `v` is admissible and all but at most `e` of the `N`
columns open against the statement's root under the salted bounded encoding. -/
def OpensSU (e : ℕ) (G : QB L → Dig) (s : St') (v : V') (r : Salt) : Prop :=
  C.ok v ∧ ∃ J : Finset (Fin C.N), C.N ≤ J.card + e ∧ ∀ j ∈ J,
    (saltedMerkleEncB C.tag L C.R h64 hrS).Opens G C.depth (C.root s) j.val ⟨C.column v r j, C.salt r j, C.path r j⟩

/-- A full salted opening is one at every radius (the honest prover's, for completeness). -/
theorem opensSU_of_opensS (e : ℕ) (G : QB L → Dig) (s : St') (v : V') (r : Salt)
    (h : PlaneCommit.OpensS C L h64 hrS G s v r) : OpensSU C L h64 hrS e G s v r :=
  ⟨h.1, Finset.univ, by rw [Finset.card_univ, Fintype.card_fin]; omega, fun j _ => h.2 j⟩

/-- **The salted decoding link**: if, on a set `S` of all but at most `e` columns, the extractor's opening `ops j` opens
at `j` under the salted encoding and its column is the encoding of the decoded rows `(Mg, Pd)`, the decoded data rows
being `v`'s plane, then the commitment opens to `v` at radius `e` with the built opening data. -/
theorem opensSU_of_decoded (mk : C.SaltMk) (e : ℕ) (G : QB L → Dig) (s : St')
    (ops : Fin C.N → Option (MerkleOpening Dig Dig (ColR C.R)))
    (hops : ∀ j o, ops j = some o → (saltedMerkleEncB C.tag L C.R h64 hrS).Opens G C.depth (C.root s) j.val o)
    (v : V') (hv : C.ok v) (Mg : Fin C.R → Fin C.n → GF) (Pd : Fin C.R → Fin C.Q → GF)
    (hdata : ∀ k, Mg (C.place k) = C.plane v k) (S : Finset (Fin C.N)) (hS : C.N ≤ S.card + e)
    (hagree : ∀ j ∈ S, ∃ o, ops j = some o ∧ o.col = C.colOf Mg Pd j) :
    OpensSU C L h64 hrS e G s v (mk.bld Mg Pd (C.exSalt ops) (C.exPath ops)) := by
  refine ⟨hv, S, hS, fun j hj => ?_⟩
  obtain ⟨⟨oc, osalt, opath⟩, ho, hcol⟩ := hagree j hj
  have hcol' : oc = C.colOf Mg Pd j := hcol
  have hsalt : C.salt (mk.bld Mg Pd (C.exSalt ops) (C.exPath ops)) j = osalt := by
    rw [mk.salt_mk]
    simp [PlaneCommit.exSalt, ho]
  have hpath : C.path (mk.bld Mg Pd (C.exSalt ops) (C.exPath ops)) j = opath := by
    rw [mk.path_mk]
    simp [PlaneCommit.exPath, ho]
  rw [C.column_mk mk v Mg Pd _ _ hdata j, hsalt, hpath, ← hcol']
  exact hops j _ ho

/-- **The salted decoding link in one step**: the extracted matrix close inside the set of columns that open, the
extracted openings opening under the salted encoding with canonical columns, and the decoded data rows `v`'s plane:
the commitment opens to `v` at radius `e` with the built opening data. -/
theorem opensSU_of_closeIn (mk : C.SaltMk) (e : ℕ) (G : QB L → Dig) (s : St')
    (ops : Fin C.N → Option (MerkleOpening Dig Dig (ColR C.R)))
    (hops : ∀ j o, ops j = some o → (saltedMerkleEncB C.tag L C.R h64 hrS).Opens G C.depth (C.root s) j.val o)
    (hcan : ∀ j o, ops j = some o → ∀ a ∈ o.col.1, a.Canon) (X : Finset (Fin C.N))
    (hX : ∀ j ∈ X, ∃ o, ops j = some o) (U : Fin C.R → Fin C.N → GF)
    (hU : ∀ j o, ops j = some o → ∀ i, U i j = colGF o.col i)
    (hcl : CloseIn (LinearMap.range (encLin (Q := C.Q) C.pts C.form)) e X U) (v : V') (hv : C.ok v)
    (hdata : ∀ k, (C.decodeIn ops e).1 (C.place k) = C.plane v k) :
    OpensSU C L h64 hrS e G s v (mk.bld (C.decodeIn ops e).1 (C.decodeIn ops e).2 (C.exSalt ops) (C.exPath ops)) := by
  obtain ⟨S, hS, hag⟩ := C.decodeIn_spec ops e (C.agree_of_closeIn ops hcan X hX U hU e hcl)
  exact opensSU_of_decoded C L h64 hrS mk e G s ops hops v hv _ _ hdata S hS hag

/-- **At the radius `N` every admissible value opens** (with no column): the radius is load-bearing. -/
theorem opensSU_full_radius (G : QB L → Dig) (s : St') (v : V') (r : Salt) (hv : C.ok v) :
    OpensSU C L h64 hrS C.N G s v r :=
  ⟨hv, ∅, by simp, fun j hj => by simp at hj⟩

/-- **Failure fixture**: an inadmissible value opens at no radius. -/
theorem not_opensSU_of_not_ok (e : ℕ) (G : QB L → Dig) (s : St') (v : V') (r : Salt) (hv : ¬ C.ok v) :
    ¬ OpensSU C L h64 hrS e G s v r :=
  fun h => hv h.1

end Plane

/-! ## 2. The v2 protocol at the radius -/

section Inst

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
  (R : ClassifyRunPublicP shieldS0)
  (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
  (hIn : R.inp.Valid) (hOut : R.out.Valid)
  (cfg : JDeployedConfigS Hdr PB Θ R)
  (dBase : ShieldSample.Draws)
  (rJ : JJointFirstRung) (tJ : JJointTailChain)
  (rB : Fin blocks → JBlkFirstRung) (tB : Fin blocks → JBlkTailChain)

/-- **THE DEPLOYED PROFILE J v2 PROTOCOL WITH D77'S INPUT OPENING**: `jDeployedShieldProtocolS` with `opensIn` the
salted opening of the input commitment `shdP_cin` at the unique-decoding radius `768`. Every other field is S's. -/
noncomputable def jDeployedShieldProtocolSU : Protocol (QB Lq) Dig (JFullSaltedCoins rJ tJ rB tB) (classifyModelP R) :=
  { jDeployedShieldProtocolS Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB with
    opensIn := fun G st x r => match st with
      | some s => OpensSU (shdP_cin Hdr cfg.P₀.stageTag) Lq (le64_of_le20S hL20) (shdP_hrS cfg.P₀.stageTag hL20) 768
          G s x r
      | none => False }

/-- The verifier is S's. -/
theorem jDeployedSU_verify :
    (jDeployedShieldProtocolSU Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).verify
      = (jDeployedShieldProtocolS Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).verify :=
  rfl

/-- The public output is S's. -/
theorem jDeployedSU_ypub :
    (jDeployedShieldProtocolSU Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).ypub
      = (jDeployedShieldProtocolS Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).ypub :=
  rfl

/-- The output opening is S's. -/
theorem jDeployedSU_opensOut :
    (jDeployedShieldProtocolSU Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).opensOut
      = (jDeployedShieldProtocolS Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).opensOut :=
  rfl

/-- The leakage is S's. -/
theorem jDeployedSU_leak :
    (jDeployedShieldProtocolSU Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).leak
      = (jDeployedShieldProtocolS Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).leak :=
  rfl

/-- **The input opening at `some s` is `OpensSU` at radius `768`.** -/
theorem jDeployedSU_opensIn_some (G : QB Lq → Dig) (s : ClsStmt Hdr) (x : shieldS0.Tok → ℕ) (r : EpxSalt 6) :
    (jDeployedShieldProtocolSU Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).opensIn G (some s) x r
      ↔ OpensSU (shdP_cin Hdr cfg.P₀.stageTag) Lq (le64_of_le20S hL20) (shdP_hrS cfg.P₀.stageTag hL20) 768 G s x r :=
  Iff.rfl

/-- **A full salted opening is an opening of the new instance** (`opensSU_of_opensS`): the honest prover's still is
one. -/
theorem jDeployedSU_opensIn_of (G : QB Lq → Dig) (st : Option (ClsStmt Hdr)) (x : shieldS0.Tok → ℕ)
    (r : EpxSalt 6)
    (h : (jDeployedShieldProtocolS Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).opensIn G st x r) :
    (jDeployedShieldProtocolSU Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).opensIn G st x r := by
  cases st with
  | none => exact h
  | some s =>
    exact opensSU_of_opensS (shdP_cin Hdr cfg.P₀.stageTag) Lq (le64_of_le20S hL20) (shdP_hrS cfg.P₀.stageTag hL20)
      768 G s x r h

end Inst

/-! ## 3. Non-vacuity -/

/-- Premises: the radius `e` decodes uniquely at the input commitment's numbers (`2e + n + Q ≤ N`, `n = Q = 256`,
`N = 2^11`). Honest: at the deployed input commitment `shdP_cin`, every full salted opening is one at radius `e`
(`opensSU_of_opensS`, the honest prover's); controls: `e + 1` breaks unique decoding (so `768` is the largest radius),
and an inadmissible value opens at no radius. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises e := 2 * e + (256 + 256) ≤ 2 ^ 11
  honestAccepts e := (∀ (tag : MTag) (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (G : QB Lq → Dig) (s : ClsStmt Unit)
      (x : shieldS0.Tok → ℕ) (r : EpxSalt 6),
      PlaneCommit.OpensS (shdP_cin Unit tag) Lq (le64_of_le20S hL20) (shdP_hrS tag hL20) G s x r →
        OpensSU (shdP_cin Unit tag) Lq (le64_of_le20S hL20) (shdP_hrS tag hL20) e G s x r)
    ∧ ¬ (2 * (e + 1) + (256 + 256) ≤ 2 ^ 11)
    ∧ ∀ (tag : MTag) (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (G : QB Lq → Dig) (s : ClsStmt Unit) (x : shieldS0.Tok → ℕ)
      (r : EpxSalt 6), ¬ (shdP_cin Unit tag).ok x →
        ¬ OpensSU (shdP_cin Unit tag) Lq (le64_of_le20S hL20) (shdP_hrS tag hL20) e G s x r

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(768 : ℕ), (by norm_num : 2 * 768 + (256 + 256) ≤ 2 ^ 11),
    fun tag Lq hL20 G s x r h => opensSU_of_opensS _ Lq _ _ 768 G s x r h,
    (by norm_num : ¬ (2 * (768 + 1) + (256 + 256) ≤ 2 ^ 11)),
    fun tag Lq hL20 G s x r hv => not_opensSU_of_not_ok _ Lq _ _ 768 G s x r hv⟩

end ZK60.Lib.SegmentRun.JPrivacy.JDeployedSU
