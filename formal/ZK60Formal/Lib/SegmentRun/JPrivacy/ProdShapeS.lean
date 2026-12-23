/-
Profile J v2 (D109), D113 (3) and D112's check 1: **the production shape of a run, and the seal's public premises from
the run's class facts alone**.

The combined seal's public premises were shown jointly satisfiable only at `AdmTokSJ.admRunS` (content length `0`, row
`0`, OUT-C scalars `1, 1, 1, 0`), through `FinSl10.pubSatAdm`. Every lemma there that is about the configuration holds
for every run; the ones about `admRunS` are five class facts. Here they are hypotheses.

* `polQ` (the query ids of a registered policy `HdrFamS.HdrPol`), `polQ_three`;
* `verdictRowS p n` (the public verdict row `P0 + n + S - 1` of a request of `n` content ids), `verdictRowS_max` (it is
  `127` at each policy's largest `n`), `verdictRowS_exported` (the generated row at the exported request);
* **`ProdShape p n R`**: `n` in the policy's range, stage IN-C's data is `shieldIn` at the policy's template and `n`, the
  verdict row, the production threshold, final norm and limbs, and the calibrations `shieldExportU1`; every value with a
  generated twin in `JDeployedConstsJ` is stated at that twin (`prodScalars`: their numerals);
* `ProdShape.V`, `ProdShape.inValid` (from an int16 embedding), `ProdShape.outValid` (from a margin vector in
  `[-32767, 32767]`);
* **`PubSatS Lq R cfg`**: the seal's public premises at `cfg`, one field each (`FinSl10.pubSatAdm`'s list);
* `hdrConfigS hw hdr R`: the deployed configuration at any header map `hw` (`jDeployedConfigS R` has the exported header
  only), `pinsS` / `pins_hdrS` (the configuration pins);
* **`jDeployedStmtDigestInput` / `jDeployedStatementDigest`**: the executable BLAKE3 model of `joint_boundary.rs::statement_digest`
  over `JDeployedConstsJ`'s deployed geometry (`2,361` bytes, proved in the kernel). `decide +kernel` on `ExecBlake3`
  over this 2,361-byte input does not finish within 200 s, so byte-for-byte agreement of `jDeployedStatementDigest` with
  `jP0StmtDigestAtZeroBindingBytes`, `jP0StmtDigestAtSampleBindingBytes`, and
  `results/zk60_claude_d113_prof_20261217/j_v2prod_config.json` is checked outside the kernel via `lean --run` by the
  committed script `scripts/zk60_check_j_prod_stmt_digest.py` (no kernel theorem proves that `jDeployedStatementDigest`
  itself is non-identity or separating);
* **`withStatementDigest sd cfg` / `jDeployedConfigSWith sd R` / `jDeployedConfigS_deployed R` / `hdrConfigSWith sd hw hdr R` / `hdrConfigS_deployed hw hdr R`**:
  parameterizing the deployed configuration over any statement-digest map `sd : Dig → Dig` and instantiating it at
  `jDeployedStatementDigest`, together with `pins_withStatementDigest` and `pubSat_withStatementDigest` (note:
  `ZkDecSeal.jDeployedSUV_productionReadyL15` already held for any `statementDigest` because `JConfigPinsS` and
  `PubSatS` do not constrain `statementDigest`; every `*_deployed` theorem is an instance of the corresponding universal
  `*_withDigest` theorem `∀ sd : Dig → Dig`, which typechecks identically for any `sd`, including a constant map);
* **`pubSat_of_class`**: at `jDeployedConfigS R`, for EVERY run meeting the class facts and every `2^20 ≤ Lq < 2^64`;
  **`pubSat_hdr`**: the same at `hdrConfigS hw hdr R` for every header map into the production header family, which is a
  condition on word LENGTHS only (`HdrFamS.InHdrFam`), as the pin is;
  `pubSat_of_shape` (the class facts read off `ProdShape`: what is left to certify about a production run is its shape,
  its block classes, an int16 embedding and the margin vector's range);
* **`pubSat_twoHdr`**: at the two-header map `HdrFamS.fxTwoHdr`, whose headers differ (`twoHdr_ne`): `true` is the exported
  moderate-sexual `n = 55` header; `false` is `HdrFamS.hateN1W`, a SYNTHETIC header of zero bytes that has only the word
  lengths of a moderate-hate `n = 1` request and is not the encoding of any request. Both are paired with the same run `R`;
  no run matching the second is exhibited. `pubSat_allHdr`: at the map whose headers are all the words with a member's
  lengths;
* **`prodRunS`**: a run of the production shape at `(moderate-sexual, n = 55)` with row `127`, the production OUT-C
  scalars and SYNTHETIC weights (zero weights, unit exp table, zero embedding, zero margin vector), NOT the production
  weights; `prodRunS_shape`, its class facts; `badG0RunS` (the same with `g0 = 128`).

No premise carries a conclusion. No probability bound; the targets are untouched.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `prodRunS` has the production shape and meets every public premise at the
deployed configuration and at both headers of the two-header one (the exported header and the synthetic, length-only one,
each with this same run); failure control: the run with `g0 = 128`, one above the class, is refused by
`OutCPublic.Valid`, by the shape and by the premises.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FinSl10
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.HdrFamS
import ZK60Formal.Lib.SegmentRun.JPrivacy.JConstsLinkJ
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

namespace ZK60.Lib.SegmentRun.JPrivacy.ProdShapeS

open ZK60 ZK60.Exec ZK60.ProtocolClassify
open ZK60.Circuit (GF gP)
open ZK60.Block (i16)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.RunShape.ShieldU1 (ShieldU1Run shieldU1Run_valid)
open ZK60.StageX.Valid (qSexual qViolence qHate prefixOf suffixIds shieldIn shield_in_valid)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.AdmTokSJ (admBlocksS oneExpPubS_valid)
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (JHdrPinS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.HdrFamS (HdrPol InHdrFam InHdrFamAt fxTwoHdr pinS_of_fam exported_inFam
  hateN1W hateN1_inFam)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2Inst
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2Keys
open ZK60.Lib.SegmentRun.JPrivacy.JDeployedConstsJ
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRun (planStepR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRunC (shieldPlanRC)

/-! ## 1. The production shape -/

/-- The query ids of a registered policy's template. -/
def polQ : HdrPol → List ℕ
  | .sexual => qSexual
  | .violence => qViolence
  | .hate => qHate

theorem polQ_three (p : HdrPol) : polQ p = qSexual ∨ polQ p = qViolence ∨ polQ p = qHate := by
  cases p
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

/-- **The public verdict row of a request of `n` content ids**: the suffix's last position, `P0 + n + S - 1`
(`ClassifierProfile::verdict_row`). -/
def verdictRowS (p : HdrPol) (n : ℕ) : ℕ := (prefixOf (polQ p)).length + n + suffixIds.length - 1

/-- At its policy's largest `n` the verdict row is `127`, the last of the `128` positions (shorter requests have their
row earlier, and public pads after it). -/
theorem verdictRowS_max (p : HdrPol) : verdictRowS p p.nMax = 127 := by
  cases p <;> decide

/-- The exported request's verdict row is the generated one. -/
theorem verdictRowS_exported : verdictRowS .sexual jClsN = jClsVerdictRow := by decide

/-- **The run statement `R` has the production shape at policy `p` and content length `n`**: `n` is in the policy's
range, stage IN-C's public data is the policy's template around `n` content positions (over `R`'s own embedding), the
verdict row is the request's, the threshold, final norm and limbs are the generated production constants, and the block
calibrations are `shieldExportU1`. It says nothing about the weights. -/
structure ProdShape (p : HdrPol) (n : ℕ) (R : ClassifyRunPublicP shieldS0) : Prop where
  nMin : p.nMin ≤ n
  nMax : n ≤ p.nMax
  inp : R.inp = shieldIn shieldS0 (polQ p) n R.inp.emb
  row : (R.row : ℕ) = verdictRowS p n
  c : R.out.c = jClsC
  g0 : R.out.g0 = jClsFinalNormG0
  cn : R.out.cn = jClsFinalNormCn
  ceps : R.out.ceps = jClsFinalNormCeps
  tn : R.out.tn = jClsFinalNormTn
  limbs : R.out.limbs = jClsLimbs
  cal : ShieldU1Run R

/-- The generated scalars of `ProdShape`, as numerals, and the policies' content ranges. -/
theorem prodScalars :
    (jClsC = 0 ∧ jClsFinalNormG0 = 127 ∧ jClsFinalNormCn = 1024 ∧ jClsFinalNormCeps = 2439 ∧ jClsFinalNormTn = 10
      ∧ jClsLimbs = 5)
    ∧ (HdrPol.sexual.nMin = 1 ∧ HdrPol.violence.nMin = 1 ∧ HdrPol.hate.nMin = 1)
    ∧ (HdrPol.sexual.nMax = 55 ∧ HdrPol.violence.nMax = 55 ∧ HdrPol.hate.nMax = 49)
    ∧ (jClsN = 55 ∧ jClsVerdictRow = 127) := by
  decide

section Shape

variable {p : HdrPol} {n : ℕ} {R : ClassifyRunPublicP shieldS0}

/-- A run of the production shape has the `131072`-token vocabulary. -/
theorem ProdShape.V (h : ProdShape p n R) : R.inp.V = 131072 :=
  (congrArg ZK60.TokenRun.InPublic.V h.inp).trans rfl

/-- A run of the production shape has valid IN-C data as soon as its embedding is int16. -/
theorem ProdShape.inValid (h : ProdShape p n R) (hemb : ∀ v i, i16 (R.inp.emb v i)) : R.inp.Valid :=
  h.inp.symm ▸ shield_in_valid shieldS0 (polQ p) (polQ_three p) n R.inp.emb hemb

/-- A run of the production shape has valid OUT-C data as soon as its margin vector is in `[-32767, 32767]`. -/
theorem ProdShape.outValid (h : ProdShape p n R) (hw : ∀ i, |R.out.wΔ i| ≤ 32767) : R.out.Valid := by
  have e : R.out = ⟨R.out.wΔ, jClsC, jClsFinalNormG0, jClsFinalNormCn, jClsFinalNormCeps, jClsFinalNormTn,
      jClsLimbs⟩ := by
    rw [← h.c, ← h.g0, ← h.cn, ← h.ceps, ← h.tn, ← h.limbs]
  rw [e]
  exact JConstsLinkJ.lnk_outcValid R.out.wΔ hw

end Shape

/-! ## 2. The seal's public premises, and configurations at any header map -/

/-- **Every public premise of the combined seal at one run and one configuration** (the list of `FinSl10.pubSatAdm`
without its two entries about values used only inside the reductions, which `ProdSealS.seal_of_pubSat` fills in): the
query bound, the run's class facts, the configuration pins, the header pin, the domain, the
configuration's own copies of the class facts, the mask rows, and the field. -/
structure PubSatS {Hdr PB Θ : Type} (Lq : ℕ) (R : ClassifyRunPublicP shieldS0) (cfg : JDeployedConfigS Hdr PB Θ R) :
    Prop where
  hL20 : 2 ^ 20 ≤ Lq
  hL64 : Lq < 2 ^ 64
  h64 : 64 ≤ Lq
  hR : ShieldU1Run R
  hRValid : R.Valid
  hWeights : ∀ b ∈ R.blks, b.pub.Valid
  hIn : R.inp.Valid
  hOut : R.out.Valid
  hPins : SampleSJ.JConfigPinsS R cfg
  hp : JHdrPinS cfg.hw
  hdom : cfg.domain = jRunDomainBytes
  hPV : cfg.P₀.statement.inp.Valid
  hVV : cfg.P₀.statement.inp.V = 131072
  hEF : cfg.P₀.embeddingFold = embFoldL cfg.P₀.statement.inp
  hPv : cfg.P₀.statement.out.Valid
  hio : 32 ≤ cfg.P₀.ioIn ∧ 32 ≤ cfg.P₀.ioOut
  hK : ∃ (K : Type) (_ : Field K) (_ : Fintype K) (_ : DecidableEq K) (_ : Algebra GF K) (U : K),
    U ^ 2 = algebraMap GF K 7 ∧ Function.Bijective (ZK60.Hiding.fp2 (F := GF) U) ∧ Fintype.card K = gP ^ 2

/-- **The deployed configuration at any header map** `hw` and header `hdr`: every other field is
`jDeployedConfigS R`'s (which has the exported header only). -/
def hdrConfigS {Hdr : Type} (hw : Hdr → ClsHdrW) (hdr : Hdr) (R : ClassifyRunPublicP shieldS0) :
    JDeployedConfigS Hdr Dig Unit R where
  P₀ := jShieldInstance R
  R₀ := jPublicRunData
  hStmt₀ := rfl
  baseEntry := jBaseEntry
  domain := jRunDomainBytes
  key := some jV2StageTranscript
  hw := hw
  hdr := hdr
  refusedStmt := ⟨hdr, zeroDig, 0⟩
  localReadyAt H s c := jLocalReadyAt R H ⟨(), s.inRoot, s.verdict⟩ c
  hkeys := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **The configuration pins at the deployed configuration**, for every run of vocabulary `131072`. -/
theorem pinsS (R : ClassifyRunPublicP shieldS0) (hV : R.inp.V = 131072) :
    SampleSJ.JConfigPinsS R (jDeployedConfigS R) where
  entryFlags := jDeployedConfigS_entryFlags R
  keySome := (jDeployedConfigS_runDataPins R).1
  inLayout := (jDeployedConfigS_runDataPins R).2.1
  outLayout := (jDeployedConfigS_runDataPins R).2.2.1
  load := (jDeployedConfigS_runDataPins R).2.2.2.1
  layout := (jDeployedConfigS_runDataPins R).2.2.2.2
  hV := hV
  hInRow := ⟨(jDeployedConfigS_rowPins R).1, (jDeployedConfigS_rowPins R).2.1⟩
  hIoOut := ⟨(jDeployedConfigS_rowPins R).2.2.1, (jDeployedConfigS_rowPins R).2.1⟩
  hOutRow := ⟨(jDeployedConfigS_rowPins R).2.2.1, (jDeployedConfigS_rowPins R).2.2.2.1⟩
  hEmbFold := jDeployedConfigS_embFold R

/-- The configuration pins at any header map: they do not read the header. -/
theorem pins_hdrS {Hdr : Type} (hw : Hdr → ClsHdrW) (hdr : Hdr) (R : ClassifyRunPublicP shieldS0)
    (hV : R.inp.V = 131072) : SampleSJ.JConfigPinsS R (hdrConfigS hw hdr R) where
  entryFlags := (pinsS R hV).entryFlags
  keySome := (pinsS R hV).keySome
  inLayout := (pinsS R hV).inLayout
  outLayout := (pinsS R hV).outLayout
  load := (pinsS R hV).load
  layout := (pinsS R hV).layout
  hV := hV
  hInRow := (pinsS R hV).hInRow
  hIoOut := (pinsS R hV).hIoOut
  hOutRow := (pinsS R hV).hOutRow
  hEmbFold := (pinsS R hV).hEmbFold

/-! ## 2a. Deployed joint-boundary statement digest and statement-digest parameterization -/

/-- Little-endian 4-byte encoding of a natural number (`u32::to_le_bytes`). -/
def stmtU32Le (n : ℕ) : List UInt8 :=
  [UInt8.ofNat (n % 256), UInt8.ofNat ((n / 256) % 256),
   UInt8.ofNat ((n / 65536) % 256), UInt8.ofNat ((n / 16777216) % 256)]

/-- Little-endian 8-byte encoding of a natural number (`u64::to_le_bytes`). -/
def stmtU64Le (n : ℕ) : List UInt8 :=
  stmtU32Le (n % 4294967296) ++ stmtU32Le (n / 4294967296)

/-- Fixed suffix of `joint_boundary.rs::statement_digest` after `domain ‖ binding`: scale `0` (4 LE bytes), the 9
geometry words (`u64` LE), the 3 × 4 destination geometry words (`u32` LE), and the 54 site tuples
`[ord, ord / 2, ord % 2, 2 * ord, 2 * ord + 1]` (`u64` LE). -/
def jDeployedStmtDigestTail : List UInt8 :=
  jP0StmtDigestScaleLeBytes
    ++ (jP0StmtDigestGeometry.map stmtU64Le).flatten
    ++ (jP0StmtDigestDestinationsFlat.map stmtU32Le).flatten
    ++ ((List.range jP0StmtDigestSitesCount).map fun ord =>
          ([ord, ord / 2, ord % 2, 2 * ord, 2 * ord + 1].map stmtU64Le).flatten).flatten

/-- Exact byte framing hashed by `joint_boundary.rs::statement_digest(JointConfig::SHIELD_3B, binding, 0)`:
`45 + 32 + 4 + 72 + 48 + 2160 = 2361` bytes. -/
def jDeployedStmtDigestInput (binding : Dig) : List UInt8 :=
  jP0StmtDigestDomainBytes ++ binding.toList ++ jDeployedStmtDigestTail

theorem jDeployedStmtDigestInput_length (binding : Dig) :
    (jDeployedStmtDigestInput binding).length = 2361 := by
  have hdom : jP0StmtDigestDomainBytes.length = 45 := by decide
  have htail : jDeployedStmtDigestTail.length = 2284 := by decide
  unfold jDeployedStmtDigestInput
  simp [List.length_append, hdom, htail, binding.toList_length]

/-- One concrete pair of framed inputs (`zeroDig` vs `digOfBytes jP0SampleBindingBytes`) differs at byte 45
(`0x00` vs `0x2b`). This separates that single pair of framed inputs (not arbitrary bindings, and not the BLAKE3
digest output `jDeployedStatementDigest`). -/
theorem jDeployedStmtDigestInput_zero_ne_sample :
    jDeployedStmtDigestInput zeroDig ≠ jDeployedStmtDigestInput (digOfBytes jP0SampleBindingBytes) := by
  intro h
  have h45 := congrArg (fun l : List UInt8 => l[45]?) h
  have hdom : jP0StmtDigestDomainBytes.length = 45 := by decide
  have hz : (jDeployedStmtDigestInput zeroDig)[45]? = some 0 := by
    unfold jDeployedStmtDigestInput
    rw [List.append_assoc, List.getElem?_append_right (by omega), hdom, Nat.sub_self,
      List.getElem?_append_left (by simp [List.Vector.toList_length])]
    decide
  have hs : (jDeployedStmtDigestInput (digOfBytes jP0SampleBindingBytes))[45]? = some 0x2b := by
    unfold jDeployedStmtDigestInput
    rw [List.append_assoc, List.getElem?_append_right (by omega), hdom, Nat.sub_self,
      List.getElem?_append_left (by simp [List.Vector.toList_length])]
    decide
  rw [hz, hs] at h45
  exact absurd h45 (by decide)

/-- Constant-byte inequality on the exported Rust constant `jP0StmtDigestAtZeroBindingBytes`: it differs from
`zeroDig`. This is a fact about the exported constant bytes in `JDeployedConstsJ`, NOT a kernel proof about
`jDeployedStatementDigest`. -/
theorem exportedZeroBindingStmtDigest_ne_zero :
    digOfBytes jP0StmtDigestAtZeroBindingBytes ≠ zeroDig := by decide

/-- Constant-byte inequality on the exported Rust constant `jP0StmtDigestAtSampleBindingBytes`: it differs from
`digOfBytes jP0SampleBindingBytes`. This is a fact about the exported constant bytes in `JDeployedConstsJ`, NOT a
kernel proof about `jDeployedStatementDigest`. -/
theorem exportedSampleBindingStmtDigest_ne_sample :
    digOfBytes jP0StmtDigestAtSampleBindingBytes ≠ digOfBytes jP0SampleBindingBytes := by decide

/-- Constant-byte inequality on the exported Rust constants: `jP0StmtDigestAtZeroBindingBytes` differs from
`jP0StmtDigestAtSampleBindingBytes`. This is a fact about the exported constant bytes in `JDeployedConstsJ`, NOT a
kernel proof about `jDeployedStatementDigest`. -/
theorem exportedZeroBindingStmtDigest_ne_sampleDigest :
    digOfBytes jP0StmtDigestAtZeroBindingBytes ≠ digOfBytes jP0StmtDigestAtSampleBindingBytes := by decide

/-- Conditional lemma: any function `sd : Dig → Dig` whose value at `zeroDig` equals the exported constant
`digOfBytes jP0StmtDigestAtZeroBindingBytes` is not `id`. The hypothesis `h` is NOT discharged in Lean's kernel for
`jDeployedStatementDigest`; it is checked outside the kernel via `lean --run` by
`scripts/zk60_check_j_prod_stmt_digest.py`. -/
theorem stmtDigest_ne_id_of_zero_eq {sd : Dig → Dig}
    (h : sd zeroDig = digOfBytes jP0StmtDigestAtZeroBindingBytes) : sd ≠ id := by
  intro hid
  rw [hid] at h
  exact exportedZeroBindingStmtDigest_ne_zero h.symm

/-- **The deployed joint-boundary statement digest** (`joint_boundary.rs::statement_digest` at `JointConfig::SHIELD_3B`,
`scale = 0`), computed by `ZK60.Exec.blake3H` on `jDeployedStmtDigestInput`. Because `decide +kernel` on
`ZK60.Exec.blake3H` over the 2,361-byte input does not finish within 200 s, byte-for-byte agreement with
`jP0StmtDigestAtZeroBindingBytes`, `jP0StmtDigestAtSampleBindingBytes`, and
`results/zk60_claude_d113_prof_20261217/j_v2prod_config.json` is verified outside Lean's kernel via `lean --run` by the
committed script `scripts/zk60_check_j_prod_stmt_digest.py`. No kernel theorem here proves that
`jDeployedStatementDigest` itself is non-identity or separating. -/
def jDeployedStatementDigest (binding : Dig) : Dig :=
  blake3H ⟨none, jDeployedStmtDigestInput binding⟩

/-- Replace `P₀.statementDigest` in any deployed configuration `cfg` with an arbitrary `sd : Dig → Dig`, rebuilding the
trivial `ready := True` local readiness cover on the updated instance. -/
def withStatementDigest {Hdr PB : Type} {R : ClassifyRunPublicP shieldS0}
    (sd : Dig → Dig) (cfg : JDeployedConfigS Hdr PB Unit R) :
    JDeployedConfigS Hdr PB Unit R where
  P₀ := { cfg.P₀ with statementDigest := sd }
  R₀ := cfg.R₀
  hStmt₀ := cfg.hStmt₀
  baseEntry := cfg.baseEntry
  domain := cfg.domain
  key := cfg.key
  hw := cfg.hw
  hdr := cfg.hdr
  refusedStmt := cfg.refusedStmt
  localReadyAt H s c :=
    { ready := fun _ _ => True
      events :=
        [⟨fun ω => ∃ st, planStepR lrV2
            (shieldPlanRC lrV2
              { cfg.P₀ with statementDigest := sd, H := H, verdict := s.verdict, tokenRoot := s.inRoot }) c ω st
            = .error (),
          ⟨"planStepR refused", fun _ => 1⟩⟩]
      cover := fun _ st _ herr => ⟨_, List.mem_singleton_self _, st, herr⟩ }
  hkeys := ⟨cfg.hkeys.stageTag, cfg.hkeys.towerTags, cfg.hkeys.blockKey, cfg.hkeys.jointKey, cfg.hkeys.key⟩

/-- The deployed configuration at any statement-digest map `sd : Dig → Dig`. -/
def jDeployedConfigSWith (sd : Dig → Dig) (R : ClassifyRunPublicP shieldS0) :
    JDeployedConfigS Unit Dig Unit R :=
  withStatementDigest sd (jDeployedConfigS R)

/-- The deployed configuration instantiated at the deployed BLAKE3 statement digest `jDeployedStatementDigest`. -/
def jDeployedConfigS_deployed (R : ClassifyRunPublicP shieldS0) :
    JDeployedConfigS Unit Dig Unit R :=
  jDeployedConfigSWith jDeployedStatementDigest R

/-- The deployed configuration at any header map `hw` and any statement-digest map `sd : Dig → Dig`. -/
def hdrConfigSWith {Hdr : Type} (sd : Dig → Dig) (hw : Hdr → ClsHdrW) (hdr : Hdr) (R : ClassifyRunPublicP shieldS0) :
    JDeployedConfigS Hdr Dig Unit R :=
  withStatementDigest sd (hdrConfigS hw hdr R)

/-- The deployed configuration at any header map `hw`, instantiated at `jDeployedStatementDigest`. -/
def hdrConfigS_deployed {Hdr : Type} (hw : Hdr → ClsHdrW) (hdr : Hdr) (R : ClassifyRunPublicP shieldS0) :
    JDeployedConfigS Hdr Dig Unit R :=
  hdrConfigSWith jDeployedStatementDigest hw hdr R

/-- `JConfigPinsS` does not depend on `statementDigest`: replacing it with any `sd` preserves every pin. -/
theorem pins_withStatementDigest {Hdr PB : Type} {R : ClassifyRunPublicP shieldS0}
    (sd : Dig → Dig) {cfg : JDeployedConfigS Hdr PB Unit R}
    (h : SampleSJ.JConfigPinsS R cfg) : SampleSJ.JConfigPinsS R (withStatementDigest sd cfg) where
  entryFlags := h.entryFlags
  keySome := h.keySome
  inLayout := h.inLayout
  outLayout := h.outLayout
  load := h.load
  layout := h.layout
  hV := h.hV
  hInRow := h.hInRow
  hIoOut := h.hIoOut
  hOutRow := h.hOutRow
  hEmbFold := h.hEmbFold

/-- `PubSatS` does not depend on `statementDigest`: replacing it with any `sd` preserves every public premise. -/
theorem pubSat_withStatementDigest {Hdr PB : Type} {Lq : ℕ} {R : ClassifyRunPublicP shieldS0}
    (sd : Dig → Dig) {cfg : JDeployedConfigS Hdr PB Unit R}
    (h : PubSatS Lq R cfg) : PubSatS Lq R (withStatementDigest sd cfg) where
  hL20 := h.hL20
  hL64 := h.hL64
  h64 := h.h64
  hR := h.hR
  hRValid := h.hRValid
  hWeights := h.hWeights
  hIn := h.hIn
  hOut := h.hOut
  hPins := pins_withStatementDigest sd h.hPins
  hp := h.hp
  hdom := h.hdom
  hPV := h.hPV
  hVV := h.hVV
  hEF := h.hEF
  hPv := h.hPv
  hio := h.hio
  hK := h.hK

section Sat

variable (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (hL64 : Lq < 2 ^ 64) (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R)
  (hWeights : ∀ b ∈ R.blks, b.pub.Valid) (hIn : R.inp.Valid) (hOut : R.out.Valid) (hV : R.inp.V = 131072)

include hL20 hL64 hR hWeights hIn hOut hV in
/-- **EVERY PUBLIC PREMISE OF THE SEAL FROM THE RUN'S CLASS FACTS**: at the deployed configuration of ANY run that has
the installed calibrations, valid blocks, valid IN-C and OUT-C data and vocabulary `131072`, for every query bound
`2^20 ≤ Lq < 2^64`. `FinSl10.pubSatAdm` is the case `R = admRunS`, `Lq = 2^20`. -/
theorem pubSat_of_class : PubSatS Lq R (jDeployedConfigS R) where
  hL20 := hL20
  hL64 := hL64
  h64 := by omega
  hR := hR
  hRValid := shieldU1Run_valid R hR hIn hOut hWeights
  hWeights := hWeights
  hIn := hIn
  hOut := hOut
  hPins := pinsS R hV
  hp := (SWSdP.hpS_deployed R Lq hL20).1
  hdom := (jDeployedConfigS_dom R).1
  hPV := hIn
  hVV := hV
  hEF := jDeployedConfigS_embFold R
  hPv := hOut
  hio := SBIc.ioSatS R
  hK := RedFx.kSatS

include hL20 hL64 hR hWeights hIn hOut hV in
/-- **The same at every header map into the production header family**: each header of `hw` has the word lengths of a
member (some policy and some `n` in its range; the family reads lengths only), and `hdr` is any of them. `hw` and `R` are
not related: the seal has no premise tying the header to the run. -/
theorem pubSat_hdr {Hdr : Type} (hw : Hdr → ClsHdrW) (hf : ∀ h, InHdrFam (hw h)) (hdr : Hdr) :
    PubSatS Lq R (hdrConfigS hw hdr R) where
  hL20 := hL20
  hL64 := hL64
  h64 := by omega
  hR := hR
  hRValid := shieldU1Run_valid R hR hIn hOut hWeights
  hWeights := hWeights
  hIn := hIn
  hOut := hOut
  hPins := pins_hdrS hw hdr R hV
  hp := pinS_of_fam hw hf
  hdom := rfl
  hPV := hIn
  hVV := hV
  hEF := rfl
  hPv := hOut
  hio := SBIc.ioSatS R
  hK := RedFx.kSatS

include hL20 hL64 hWeights in
/-- **What is left to certify about a production run**: its shape, its block classes, an int16 embedding and the margin
vector's range give every public premise of the seal. -/
theorem pubSat_of_shape {p : HdrPol} {n : ℕ} (hS : ProdShape p n R) (hemb : ∀ v i, i16 (R.inp.emb v i))
    (hw : ∀ i, |R.out.wΔ i| ≤ 32767) : PubSatS Lq R (jDeployedConfigS R) :=
  pubSat_of_class Lq hL20 hL64 R hS.cal hWeights (hS.inValid hemb) (hS.outValid hw) hS.V

/-- Both headers of the two-header map are family members, by their word lengths (the second is zero bytes). -/
theorem twoHdr_inFam : ∀ b, InHdrFam (fxTwoHdr b)
  | true => ⟨_, _, exported_inFam⟩
  | false => ⟨_, _, hateN1_inFam⟩

/-- The two headers are different (parameter lines of `2,469` and `2,465` bytes). -/
theorem twoHdr_ne : fxTwoHdr true ≠ fxTwoHdr false := by
  intro h
  have hl : jHdrParamsBytes.length = (List.replicate 2465 (0 : UInt8)).length :=
    congrArg (fun w : ClsHdrW => w.params.length) h
  rw [FarDepSJ.hdrLensS.2.1, List.length_replicate] at hl
  exact absurd hl (by decide)

include hL20 hL64 hR hWeights hIn hOut hV in
/-- **The public premises, `JHdrPinS` included, at a configuration with two different headers** (`twoHdr_ne`), with either
as the configuration's header and the SAME run `R` for both. The second header is a synthetic, length-only representative
(zero bytes of a moderate-hate `n = 1` request's lengths), not a serialized request. -/
theorem pubSat_twoHdr (b : Bool) : PubSatS Lq R (hdrConfigS fxTwoHdr b R) :=
  pubSat_hdr Lq hL20 hL64 R hR hWeights hIn hOut hV fxTwoHdr twoHdr_inFam b

include hL20 hL64 hR hWeights hIn hOut hV in
/-- **The public premises at the configuration whose headers are all the words with a family member's lengths**. -/
theorem pubSat_allHdr (w : {w : ClsHdrW // InHdrFam w}) :
    PubSatS Lq R (hdrConfigS (fun h : {w : ClsHdrW // InHdrFam w} => h.1) w R) :=
  pubSat_hdr Lq hL20 hL64 R hR hWeights hIn hOut hV _ (fun h => h.2) w

include hL20 hL64 hR hWeights hIn hOut hV in
/-- `pubSat_of_class` at any statement-digest map `sd : Dig → Dig`. -/
theorem pubSat_of_class_withDigest (sd : Dig → Dig) : PubSatS Lq R (jDeployedConfigSWith sd R) :=
  pubSat_withStatementDigest sd (pubSat_of_class Lq hL20 hL64 R hR hWeights hIn hOut hV)

include hL20 hL64 hR hWeights hIn hOut hV in
/-- `pubSat_of_class` at the deployed BLAKE3 statement digest `jDeployedStatementDigest`. -/
theorem pubSat_of_class_deployed : PubSatS Lq R (jDeployedConfigS_deployed R) :=
  pubSat_of_class_withDigest Lq hL20 hL64 R hR hWeights hIn hOut hV jDeployedStatementDigest

include hL20 hL64 hR hWeights hIn hOut hV in
/-- `pubSat_hdr` at any statement-digest map `sd : Dig → Dig`. -/
theorem pubSat_hdr_withDigest (sd : Dig → Dig) {Hdr : Type} (hw : Hdr → ClsHdrW) (hf : ∀ h, InHdrFam (hw h))
    (hdr : Hdr) : PubSatS Lq R (hdrConfigSWith sd hw hdr R) :=
  pubSat_withStatementDigest sd (pubSat_hdr Lq hL20 hL64 R hR hWeights hIn hOut hV hw hf hdr)

include hL20 hL64 hR hWeights hIn hOut hV in
/-- `pubSat_hdr` at the deployed BLAKE3 statement digest `jDeployedStatementDigest`. -/
theorem pubSat_hdr_deployed {Hdr : Type} (hw : Hdr → ClsHdrW) (hf : ∀ h, InHdrFam (hw h)) (hdr : Hdr) :
    PubSatS Lq R (hdrConfigS_deployed hw hdr R) :=
  pubSat_hdr_withDigest Lq hL20 hL64 R hR hWeights hIn hOut hV jDeployedStatementDigest hw hf hdr

include hL20 hL64 hWeights in
/-- `pubSat_of_shape` at any statement-digest map `sd : Dig → Dig`. -/
theorem pubSat_of_shape_withDigest (sd : Dig → Dig) {p : HdrPol} {n : ℕ} (hS : ProdShape p n R)
    (hemb : ∀ v i, i16 (R.inp.emb v i)) (hw : ∀ i, |R.out.wΔ i| ≤ 32767) :
    PubSatS Lq R (jDeployedConfigSWith sd R) :=
  pubSat_withStatementDigest sd (pubSat_of_shape Lq hL20 hL64 R hWeights hS hemb hw)

include hL20 hL64 hWeights in
/-- `pubSat_of_shape` at the deployed BLAKE3 statement digest `jDeployedStatementDigest`. -/
theorem pubSat_of_shape_deployed {p : HdrPol} {n : ℕ} (hS : ProdShape p n R) (hemb : ∀ v i, i16 (R.inp.emb v i))
    (hw : ∀ i, |R.out.wΔ i| ≤ 32767) : PubSatS Lq R (jDeployedConfigS_deployed R) :=
  pubSat_of_shape_withDigest Lq hL20 hL64 R hWeights jDeployedStatementDigest hS hemb hw

include hL20 hL64 hR hWeights hIn hOut hV in
/-- `pubSat_twoHdr` at any statement-digest map `sd : Dig → Dig`. -/
theorem pubSat_twoHdr_withDigest (sd : Dig → Dig) (b : Bool) : PubSatS Lq R (hdrConfigSWith sd fxTwoHdr b R) :=
  pubSat_withStatementDigest sd (pubSat_twoHdr Lq hL20 hL64 R hR hWeights hIn hOut hV b)

include hL20 hL64 hR hWeights hIn hOut hV in
/-- `pubSat_twoHdr` at the deployed BLAKE3 statement digest `jDeployedStatementDigest`. -/
theorem pubSat_twoHdr_deployed (b : Bool) : PubSatS Lq R (hdrConfigS_deployed fxTwoHdr b R) :=
  pubSat_twoHdr_withDigest Lq hL20 hL64 R hR hWeights hIn hOut hV jDeployedStatementDigest b

end Sat

/-! ## 3. A concrete run of the production shape, with synthetic weights -/

/-- **A run statement of the PRODUCTION SHAPE with SYNTHETIC WEIGHTS**: the moderate-sexual template around `55` content
positions, verdict row `127`, the production threshold, final norm and limbs, and the 26 `export_u1` calibrations; the
block weights are zero with a unit exp table, the embedding and the margin vector are zero. These are NOT the production
weights, whose class facts are the external certificate's (`scripts/zk60_check_j_prod_cert.py`). -/
def prodRunS : ClassifyRunPublicP shieldS0 :=
  ⟨shieldIn shieldS0 qSexual jClsN (fun _ _ => 0), admBlocksS,
    ⟨fun _ => 0, jClsC, jClsFinalNormG0, jClsFinalNormCn, jClsFinalNormCeps, jClsFinalNormTn, jClsLimbs⟩,
    ⟨jClsVerdictRow, by decide⟩⟩

theorem prodRunS_shieldU1 : ShieldU1Run prodRunS := AdmTokSJ.admRunS_shieldU1

/-- **`prodRunS` has the production shape** at moderate-sexual, `n = 55`. -/
theorem prodRunS_shape : ProdShape .sexual jClsN prodRunS where
  nMin := by decide
  nMax := by decide
  inp := rfl
  row := verdictRowS_exported.symm
  c := rfl
  g0 := rfl
  cn := rfl
  ceps := rfl
  tn := rfl
  limbs := rfl
  cal := prodRunS_shieldU1

theorem prodRunS_weightsValid : ∀ b ∈ prodRunS.blks, b.pub.Valid := AdmTokSJ.admRunS_weightsValid

theorem prodRunS_inValid : prodRunS.inp.Valid :=
  prodRunS_shape.inValid fun _ _ => by
    show i16 0
    exact ⟨by norm_num, by norm_num⟩

theorem prodRunS_outValid : prodRunS.out.Valid :=
  prodRunS_shape.outValid fun i => by show |(0 : ℤ)| ≤ 32767; norm_num

/-- **Every public premise of the seal at the production-shaped run**, for every `2^20 ≤ Lq < 2^64`. -/
theorem prodRunS_pubSat (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (hL64 : Lq < 2 ^ 64) :
    PubSatS Lq prodRunS (jDeployedConfigS prodRunS) :=
  pubSat_of_class Lq hL20 hL64 prodRunS prodRunS_shieldU1 prodRunS_weightsValid prodRunS_inValid prodRunS_outValid
    prodRunS_shape.V

/-- Every public premise of the seal at `prodRunS` and any statement-digest map `sd : Dig → Dig`. -/
theorem prodRunS_pubSat_withDigest (sd : Dig → Dig) (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (hL64 : Lq < 2 ^ 64) :
    PubSatS Lq prodRunS (jDeployedConfigSWith sd prodRunS) :=
  pubSat_withStatementDigest sd (prodRunS_pubSat Lq hL20 hL64)

/-- Every public premise of the seal at `prodRunS` and the deployed BLAKE3 statement digest `jDeployedStatementDigest`. -/
theorem prodRunS_pubSat_deployed (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (hL64 : Lq < 2 ^ 64) :
    PubSatS Lq prodRunS (jDeployedConfigS_deployed prodRunS) :=
  prodRunS_pubSat_withDigest jDeployedStatementDigest Lq hL20 hL64

/-- The failure control: `prodRunS` with the final norm's gain `g0 = 128`, one above its class. -/
def badG0RunS : ClassifyRunPublicP shieldS0 := { prodRunS with out := { prodRunS.out with g0 := 128 } }

/-- **Failure control**: the OUT-C class refuses `g0 = 128`. -/
theorem badG0RunS_outInvalid : ¬ badG0RunS.out.Valid := fun h => by
  have h1 : (128 : ℤ) ≤ 127 := h.g0b
  exact absurd h1 (by decide)

/-- **Failure control**: the run with `g0 = 128` has the production shape at no policy and no `n`. -/
theorem badG0RunS_noShape (p : HdrPol) (n : ℕ) : ¬ ProdShape p n badG0RunS := fun h => by
  have h1 : (128 : ℤ) = jClsFinalNormG0 := h.g0
  exact absurd h1 (by decide)

/-! ## Non-vacuity -/

/-- Premise: the run is `prodRunS`. Honest: it has the production shape at `(moderate-sexual, 55)`, it meets every public
premise of the seal for every statement-digest map `sd : Dig → Dig` (including the instance `jDeployedStatementDigest`
and the legacy `jDeployedConfigS`) and at both headers of the two-header configuration (the exported one and the
synthetic, length-only one, with this same run), the two headers differ, the framed input `jDeployedStmtDigestInput`
has length `2,361` and differs on the concrete pair `(zeroDig, digOfBytes jP0SampleBindingBytes)`, and the exported
constant `jP0StmtDigestAtZeroBindingBytes` is non-zero; failure control: with `g0 = 128` the OUT-C class, the shape and
the premises refuse it (under both `jDeployedConfigS` and `jDeployedConfigS_deployed`). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ClassifyRunPublicP shieldS0
  premises R := R = prodRunS
  honestAccepts R := ProdShape .sexual 55 R ∧ (R.row : ℕ) = 127 ∧ PubSatS (2 ^ 20) R (jDeployedConfigS R)
    ∧ (∀ sd : Dig → Dig, PubSatS (2 ^ 20) R (jDeployedConfigSWith sd R)
        ∧ ∀ b : Bool, PubSatS (2 ^ 20) R (hdrConfigSWith sd fxTwoHdr b R))
    ∧ PubSatS (2 ^ 20) R (jDeployedConfigS_deployed R)
    ∧ (∀ b : Bool, PubSatS (2 ^ 20) R (hdrConfigS fxTwoHdr b R)) ∧ fxTwoHdr true ≠ fxTwoHdr false
    ∧ (jDeployedStmtDigestInput zeroDig).length = 2361
    ∧ jDeployedStmtDigestInput zeroDig ≠ jDeployedStmtDigestInput (digOfBytes jP0SampleBindingBytes)
    ∧ digOfBytes jP0StmtDigestAtZeroBindingBytes ≠ zeroDig
    ∧ ¬ badG0RunS.out.Valid ∧ ¬ ProdShape .sexual 55 badG0RunS
    ∧ ¬ PubSatS (2 ^ 20) badG0RunS (jDeployedConfigS badG0RunS)
    ∧ ¬ PubSatS (2 ^ 20) badG0RunS (jDeployedConfigS_deployed badG0RunS)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨prodRunS, rfl, prodRunS_shape, rfl, prodRunS_pubSat _ le_rfl (by norm_num),
    fun sd => ⟨prodRunS_pubSat_withDigest sd _ le_rfl (by norm_num),
      pubSat_twoHdr_withDigest _ le_rfl (by norm_num) prodRunS prodRunS_shieldU1 prodRunS_weightsValid prodRunS_inValid
        prodRunS_outValid prodRunS_shape.V sd⟩,
    prodRunS_pubSat_deployed _ le_rfl (by norm_num),
    pubSat_twoHdr _ le_rfl (by norm_num) prodRunS prodRunS_shieldU1 prodRunS_weightsValid prodRunS_inValid
      prodRunS_outValid prodRunS_shape.V,
    twoHdr_ne, jDeployedStmtDigestInput_length zeroDig, jDeployedStmtDigestInput_zero_ne_sample,
    exportedZeroBindingStmtDigest_ne_zero,
    badG0RunS_outInvalid, badG0RunS_noShape _ _, fun h => badG0RunS_outInvalid h.hOut,
    fun h => badG0RunS_outInvalid h.hOut⟩

end ZK60.Lib.SegmentRun.JPrivacy.ProdShapeS
