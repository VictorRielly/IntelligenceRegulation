/-
Profile J v2 (D109): **the verdict-checked deployed v2 protocols `jDeployedShieldProtocolSV` and
`jDeployedShieldProtocolSUV`** (closing the model-fidelity gap where `DeployedV2.jDeployedShieldProtocolS.verify`
omitted the Rust verifier's one-bit verdict check).

In the deployed Rust (`ops/zkp-mvp/gpu-metal/hashline/src/private_block/token_io/classify.rs:1473`, in
`ClassifyRunStatement::new_chunk`, and `:1551` in `new_chunk_prover`), statement construction refuses any verdict above
`1` (`if verdict > 1 { return Err("classifier run: the verdict is one bit".into()); }`) before `st.transcript()` is
ever built. Without that refusal, `s.verdict` enters `DeployedV2.jDeployedShieldProtocolS.verify` only through
`UInt8.ofNat s.verdict` (`clsHdrOps`), `if s.verdict = 1` (`StageCheckDefs.gTab`), and `Fp.fromI64 s.verdict`
(`UInt64.ofNat s.verdict` in `StageCheckDefs.kI`), so replacing `verdict := 0` with `verdict := 2 ^ 64` can leave
`jDeployedShieldProtocolS.verify` unchanged while changing `ypub` to `2 ^ 64` (an argument, not formalized here).
The model carries the code's check: `SV` / `SUV` refuse every statement with `s.verdict > 1` before the transcript
(the ruling's items (i)-(iv)).

* **`entryAtV`**: twin of `WireVerifyH.entryAt` whose `transcript` is `some (clsStart domain key hw H s)` when
  `s.verdict ≤ 1` and `none` otherwise (`entryAtV_eq_entryAt`, `entryAtV_transcript_none`, `verifyReceiptHR_entryAtV_none`,
  `verifyReceiptHR_entryAtV_some_iff`);
* **`jDeployedShieldProtocolSV`**: `jDeployedShieldProtocolS` with `entryAt` replaced by `entryAtV` in `verify`;
* **`jDeployedShieldProtocolSUV`**: `jDeployedShieldProtocolSV` with D77's radius-768 salted input opening (`opensIn`
  definitionally equal to `JDeployedSU.OpensSU … 768`);
* **Prover and field equalities**: `jDeployedSV_prove` (`rfl`), `jDeployedSUV_prove` (`rfl`), `jDeployedSV_ypub`,
  `jDeployedSV_opensIn`, `jDeployedSV_opensOut`, `jDeployedSV_leak`, `jDeployedSUV_verify`, `jDeployedSUV_opensIn_of`,
  `jDeployedSV_leaksAtMost`, `jDeployedSUV_leaksAtMost`;
* **Soundness and agreement**: `jDeployedSV_verify_sound` / `jDeployedSV_verify_some_sound`
  (`SV.verify = true → s.verdict ≤ 1 ∧ S.verify = true`), `jDeployedSV_verify_eq_of_le`
  (`s.verdict ≤ 1 → SV.verify = S.verify`), `jDeployedSV_verify_false_of_gt`, and their `jDeployedSUV_*` twins;
* **Honest acceptance**: `jDeployedSV_prove_ok_verifies` / `jDeployedSUV_prove_ok_verifies` (every published receipt
  verifies under `SV`/`SUV`, since `classifySpecP` outputs `v ≤ 1`).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`), on the deployed configuration `DeployedV2Inst.jDeployedConfigS jZeroRun`
and the statement `fxStmt0` (verdict `0`): the verdict gate OPENS at verdict `0` (`entryAtV` builds the start
transcript at every oracle, and `SV.verify` is `S.verify` there at every oracle and frame list) and CLOSES at the same
fixture with verdict `2` (`entryAtV` gives no transcript; `SV.verify` and `SUV.verify` refuse at every oracle and frame
list): the gate is load-bearing exactly at the verdict.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.DeployedV2Complete
import ZK60Formal.Lib.SegmentRun.JPrivacy.DeployedV2Inst

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

namespace ZK60.Lib.SegmentRun.JPrivacy.DeployedV2V

open scoped ENNReal
open ZK60 ZK60.Exec ZK60.Sound ZK60.D76 ZK60.Circuit ZK60.HonestShield
open ZK60.J ZK60.J.Run ZK60.ProtocolClassify ZK60.ProtocolClassify.RunShapeP
open ZK60.RunShape ZK60.RunShape.Shield ZK60.RunShape.ShieldU1
open ZK60.Lib ZK60.Lib.SegmentRun ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.WireVerify (Layout PublicInstance)
open private stageSteps from ZK60Formal.Lib.SegmentRun.JHonest.WireVerify
open ZK60.Lib.SegmentRun.JRunSoundClosure.WireVerifyH (withEntry entryAt)
open ZK60.Lib.SegmentRun.JPrivacy
open ZK60.Lib.SegmentRun.JPrivacy.Level1View
open ZK60.Lib.SegmentRun.JPrivacy.InstalledReceiptLaw (JFrames)
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge (JFullSaltedCoins)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule lrV2)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRun (verifyReceiptR verifyReceiptHR)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2Complete (stmtS jDeployedS_prove_ok_verifies)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2Inst

/-! ## 1. Verdict-checked run entry (`entryAtV`) -/

section EntryV

variable {PB Hdr : Type}

/-- **The verdict-checked deployed `st.transcript()`**: matches `ClassifyRunStatement::new_chunk`
(`ops/zkp-mvp/gpu-metal/hashline/src/private_block/token_io/classify.rs:1473`, and `new_chunk_prover` at
`:1551`, `"classifier run: the verdict is one bit"`): returns `some (clsStart domain key hw H s)` when
`s.verdict ≤ 1`, and `none` otherwise. -/
def entryAtV (base : Entry (Layout PB)) (domain : List UInt8) (key : Option Dig) (hw : Hdr → ClsHdrW)
    (s : ClsStmt Hdr) (H : HIn → Dig) : Entry (Layout PB) :=
  { base with transcript := if s.verdict ≤ 1 then some (clsStart domain key hw H s) else none }

/-- On any one-bit verdict (`s.verdict ≤ 1`), `entryAtV` is identically `entryAt`. -/
theorem entryAtV_eq_entryAt (base : Entry (Layout PB)) (domain : List UInt8) (key : Option Dig) (hw : Hdr → ClsHdrW)
    (s : ClsStmt Hdr) (hv : s.verdict ≤ 1) :
    entryAtV base domain key hw s = entryAt base domain key hw s := by
  funext H
  simp [entryAtV, entryAt, hv]

/-- Above `1`, `entryAtV` produces `transcript = none`. -/
theorem entryAtV_transcript_none (base : Entry (Layout PB)) (domain : List UInt8) (key : Option Dig)
    (hw : Hdr → ClsHdrW) (s : ClsStmt Hdr) (hv : ¬ s.verdict ≤ 1) (H : HIn → Dig) :
    (entryAtV base domain key hw s H).transcript = none := by
  simp [entryAtV, hv]

/-- `entryAtV` produces a start transcript if and only if `s.verdict ≤ 1`. -/
theorem entryAtV_transcript_some_iff (base : Entry (Layout PB)) (domain : List UInt8) (key : Option Dig)
    (hw : Hdr → ClsHdrW) (s : ClsStmt Hdr) (H : HIn → Dig) :
    (entryAtV base domain key hw s H).transcript.isSome = true ↔ s.verdict ≤ 1 := by
  by_cases hv : s.verdict ≤ 1 <;> simp [entryAtV, hv]

/-- Any `verifyReceiptHR` whose entry has `transcript = none` refuses with `none`. -/
theorem verifyReceiptHR_eq_none_of_transcript_none (lr : LeafRule) (H : HIn → Dig) (V : PublicInstance PB)
    (eH : (HIn → Dig) → Entry (Layout PB)) (frames : List (List UInt8)) (ht : (eH H).transcript = none) :
    verifyReceiptHR lr H V eH frames = none := by
  cases ha : verifyReceiptHR lr H V eH frames with
  | none => rfl
  | some u =>
    cases u
    unfold verifyReceiptHR verifyReceiptR at ha
    obtain ⟨T⟩ := ZK60.J.accept_trace _ _ _ _ _ _ _ _ ha
    have htr : (withEntry V (eH H)).entry.transcript = some T.tr0 := T.htr0
    change (eH H).transcript = some T.tr0 at htr
    rw [ht] at htr
    cases htr

/-- Above `1`, `verifyReceiptHR` at `entryAtV` unconditionally returns `none`. -/
theorem verifyReceiptHR_entryAtV_none (lr : LeafRule) (H : HIn → Dig) (V : PublicInstance PB)
    (base : Entry (Layout PB)) (domain : List UInt8) (key : Option Dig) (hw : Hdr → ClsHdrW)
    (s : ClsStmt Hdr) (hv : ¬ s.verdict ≤ 1) (frames : List (List UInt8)) :
    verifyReceiptHR lr H V (entryAtV base domain key hw s) frames = none :=
  verifyReceiptHR_eq_none_of_transcript_none lr H V (entryAtV base domain key hw s) frames
    (entryAtV_transcript_none base domain key hw s hv H)

/-- On `s.verdict ≤ 1`, `verifyReceiptHR` at `entryAtV` equals `verifyReceiptHR` at `entryAt`. -/
theorem verifyReceiptHR_entryAtV_eq (lr : LeafRule) (H : HIn → Dig) (V : PublicInstance PB)
    (base : Entry (Layout PB)) (domain : List UInt8) (key : Option Dig) (hw : Hdr → ClsHdrW)
    (s : ClsStmt Hdr) (hv : s.verdict ≤ 1) (frames : List (List UInt8)) :
    verifyReceiptHR lr H V (entryAtV base domain key hw s) frames
      = verifyReceiptHR lr H V (entryAt base domain key hw s) frames := by
  rw [entryAtV_eq_entryAt base domain key hw s hv]

/-- `verifyReceiptHR` at `entryAtV` accepts if and only if `s.verdict ≤ 1` and `verifyReceiptHR` at `entryAt` accepts. -/
theorem verifyReceiptHR_entryAtV_some_iff (lr : LeafRule) (H : HIn → Dig) (V : PublicInstance PB)
    (base : Entry (Layout PB)) (domain : List UInt8) (key : Option Dig) (hw : Hdr → ClsHdrW)
    (s : ClsStmt Hdr) (frames : List (List UInt8)) :
    verifyReceiptHR lr H V (entryAtV base domain key hw s) frames = some ()
      ↔ s.verdict ≤ 1 ∧ verifyReceiptHR lr H V (entryAt base domain key hw s) frames = some () := by
  by_cases hv : s.verdict ≤ 1
  · rw [verifyReceiptHR_entryAtV_eq lr H V base domain key hw s hv frames]
    exact ⟨fun h => ⟨hv, h⟩, fun h => h.2⟩
  · rw [verifyReceiptHR_entryAtV_none lr H V base domain key hw s hv frames]
    exact ⟨fun h => (by cases h), fun h => absurd h.1 hv⟩

end EntryV

/-! ## 2. Verdict-checked deployed protocols `SV` and `SUV` -/

section Protocols

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
  (R : ClassifyRunPublicP shieldS0)
  (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
  (hIn : R.inp.Valid) (hOut : R.out.Valid)
  (cfg : JDeployedConfigS Hdr PB Θ R)
  (dBase : ShieldSample.Draws)
  (rJ : JJointFirstRung) (tJ : JJointTailChain)
  (rB : Fin blocks → JBlkFirstRung) (tB : Fin blocks → JBlkTailChain)

/-- **The verdict-checked deployed Profile J v2 protocol (`SV`)**: identical to `jDeployedShieldProtocolS` except that
`verify` uses `entryAtV`, refusing any statement with `s.verdict > 1` (matching `classify.rs:1473`). -/
noncomputable def jDeployedShieldProtocolSV :
    Protocol (QB Lq) Dig (JFullSaltedCoins rJ tJ rB tB) (classifyModelP R) :=
  { jDeployedShieldProtocolS Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB with
    verify := fun G _ st rc =>
      match st, rc with
      | some s, .ok fs =>
        (verifyReceiptHR lrV2 (liftH G) (cfg.pubAt s)
          (entryAtV cfg.baseEntry cfg.domain cfg.key cfg.hw s) fs).isSome
      | _, _ => false }

/-- **The verdict-checked deployed Profile J v2 protocol with D77's radius-768 input opening (`SUV`)**:
`jDeployedShieldProtocolSV` with `opensIn` at unique-decoding radius `768` (definitionally equal to
`JDeployedSU.OpensSU (shdP_cin Hdr cfg.P₀.stageTag) Lq (le64_of_le20S hL20) (shdP_hrS cfg.P₀.stageTag hL20) 768`). -/
noncomputable def jDeployedShieldProtocolSUV :
    Protocol (QB Lq) Dig (JFullSaltedCoins rJ tJ rB tB) (classifyModelP R) :=
  { jDeployedShieldProtocolSV Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB with
    opensIn := fun G st x r => match st with
      | some s =>
        let C := shdP_cin Hdr cfg.P₀.stageTag
        C.ok x ∧ ∃ J : Finset (Fin C.N), C.N ≤ J.card + 768 ∧ ∀ j ∈ J,
          (saltedMerkleEncB C.tag Lq C.R (le64_of_le20S hL20) (shdP_hrS cfg.P₀.stageTag hL20)).Opens G C.depth
            (C.root s) j.val ⟨C.column x r j, C.salt r j, C.path r j⟩
      | none => False }

/-! ### (i) Prover and structural field equalities (`rfl`) -/

/-- **(i) The prover of `SV` is the prover of `S`** (definitional: the structure update keeps the field; closed by
unfolding, since elaborating a bare `rfl` here times out at `whnf`). -/
theorem jDeployedSV_prove :
    (jDeployedShieldProtocolSV Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).prove
      = (jDeployedShieldProtocolS Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).prove := by
  dsimp only [jDeployedShieldProtocolSV]

/-- **(i) The prover of `SUV` is the prover of `S`** (definitional, as `jDeployedSV_prove`). -/
theorem jDeployedSUV_prove :
    (jDeployedShieldProtocolSUV Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).prove
      = (jDeployedShieldProtocolS Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).prove := by
  dsimp only [jDeployedShieldProtocolSUV, jDeployedShieldProtocolSV]

theorem jDeployedSV_ypub :
    (jDeployedShieldProtocolSV Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).ypub
      = (jDeployedShieldProtocolS Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).ypub := rfl

theorem jDeployedSV_opensIn :
    (jDeployedShieldProtocolSV Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).opensIn
      = (jDeployedShieldProtocolS Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).opensIn := rfl

theorem jDeployedSV_opensOut :
    (jDeployedShieldProtocolSV Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).opensOut
      = (jDeployedShieldProtocolS Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).opensOut := rfl

theorem jDeployedSV_leak :
    (jDeployedShieldProtocolSV Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).leak
      = (jDeployedShieldProtocolS Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).leak := rfl

theorem jDeployedSUV_verify :
    (jDeployedShieldProtocolSUV Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).verify
      = (jDeployedShieldProtocolSV Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).verify := rfl

theorem jDeployedSUV_ypub :
    (jDeployedShieldProtocolSUV Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).ypub
      = (jDeployedShieldProtocolS Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).ypub := rfl

theorem jDeployedSUV_opensOut :
    (jDeployedShieldProtocolSUV Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).opensOut
      = (jDeployedShieldProtocolS Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).opensOut := rfl

theorem jDeployedSUV_leak :
    (jDeployedShieldProtocolSUV Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).leak
      = (jDeployedShieldProtocolS Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).leak := rfl

theorem jDeployedSV_leaksAtMost :
    LeaksAtMost (jDeployedShieldProtocolSV Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB)
      (classifyLeakP R) := ⟨id, rfl⟩

theorem jDeployedSUV_leaksAtMost :
    LeaksAtMost (jDeployedShieldProtocolSUV Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB)
      (classifyLeakP R) := ⟨id, rfl⟩

/-- Every full salted opening of `SV` (equivalently `S`) is a radius-768 salted opening of `SUV`. -/
theorem jDeployedSUV_opensIn_of (G : QB Lq → Dig) (st : Option (ClsStmt Hdr)) (x : shieldS0.Tok → ℕ)
    (r : EpxSalt 6)
    (h : (jDeployedShieldProtocolSV Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).opensIn G st x r) :
    (jDeployedShieldProtocolSUV Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).opensIn G st x r := by
  cases st with
  | none => exact h
  | some s =>
    exact ⟨h.1, Finset.univ, by rw [Finset.card_univ, Fintype.card_fin]; omega, fun j _ => h.2 j⟩

/-! ### (ii) & (iii) Verifier soundness and agreement on `s.verdict ≤ 1` -/

/-- On `some s`, `SV.verify` accepts iff `s.verdict ≤ 1` and `S.verify` accepts. -/
theorem jDeployedSV_verify_true_iff (G : QB Lq → Dig) (s : ClsStmt Hdr) (rc : Except Unit JFrames) :
    (jDeployedShieldProtocolSV Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).verify G () (some s) rc = true
      ↔ s.verdict ≤ 1
        ∧ (jDeployedShieldProtocolS Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).verify G () (some s) rc
          = true := by
  cases rc with
  | error _ =>
    show false = true ↔ s.verdict ≤ 1 ∧ false = true
    simp
  | ok fs =>
    show (verifyReceiptHR lrV2 (liftH G) (cfg.pubAt s)
        (entryAtV cfg.baseEntry cfg.domain cfg.key cfg.hw s) fs).isSome = true
      ↔ s.verdict ≤ 1 ∧ (verifyReceiptHR lrV2 (liftH G) (cfg.pubAt s)
        (entryAt cfg.baseEntry cfg.domain cfg.key cfg.hw s) fs).isSome = true
    rw [Option.isSome_iff_exists, Option.isSome_iff_exists]
    constructor
    · rintro ⟨⟨⟩, h⟩
      obtain ⟨hv, hs⟩ := (verifyReceiptHR_entryAtV_some_iff lrV2 (liftH G) (cfg.pubAt s)
        cfg.baseEntry cfg.domain cfg.key cfg.hw s fs).mp h
      exact ⟨hv, ⟨(), hs⟩⟩
    · rintro ⟨hv, ⟨⟨⟩, hs⟩⟩
      exact ⟨(), (verifyReceiptHR_entryAtV_some_iff lrV2 (liftH G) (cfg.pubAt s)
        cfg.baseEntry cfg.domain cfg.key cfg.hw s fs).mpr ⟨hv, hs⟩⟩

/-- **(ii) Soundness of `SV.verify`**: acceptance implies `st = some s` with `s.verdict ≤ 1` and `S.verify = true`. -/
theorem jDeployedSV_verify_sound (G : QB Lq → Dig) (st : Option (ClsStmt Hdr)) (rc : Except Unit JFrames)
    (h : (jDeployedShieldProtocolSV Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).verify G () st rc = true) :
    ∃ s : ClsStmt Hdr, st = some s ∧ s.verdict ≤ 1
      ∧ (jDeployedShieldProtocolS Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).verify G () st rc = true := by
  cases st with
  | none =>
    cases rc <;> simp [jDeployedShieldProtocolSV] at h
  | some s =>
    obtain ⟨hv, hs⟩ := (jDeployedSV_verify_true_iff Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB G s rc).mp h
    exact ⟨s, rfl, hv, hs⟩

/-- **(ii) Soundness of `SV.verify` at `some s`**: `SV.verify = true → s.verdict ≤ 1 ∧ S.verify = true`. -/
theorem jDeployedSV_verify_some_sound (G : QB Lq → Dig) (s : ClsStmt Hdr) (rc : Except Unit JFrames)
    (h : (jDeployedShieldProtocolSV Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).verify G () (some s) rc
      = true) :
    s.verdict ≤ 1
      ∧ (jDeployedShieldProtocolS Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).verify G () (some s) rc
        = true :=
  (jDeployedSV_verify_true_iff Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB G s rc).mp h

/-- **(iii) Agreement on `s.verdict ≤ 1`**: `SV.verify` equals `S.verify` identically on every one-bit verdict. -/
theorem jDeployedSV_verify_eq_of_le (G : QB Lq → Dig) (s : ClsStmt Hdr) (rc : Except Unit JFrames)
    (hv : s.verdict ≤ 1) :
    (jDeployedShieldProtocolSV Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).verify G () (some s) rc
      = (jDeployedShieldProtocolS Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).verify G () (some s) rc := by
  cases rc with
  | error _ => rfl
  | ok fs =>
    dsimp only [jDeployedShieldProtocolSV, jDeployedShieldProtocolS]
    rw [verifyReceiptHR_entryAtV_eq lrV2 (liftH G) (cfg.pubAt s) cfg.baseEntry cfg.domain cfg.key cfg.hw s hv fs]

/-- Above `1`, `SV.verify` unconditionally returns `false`. -/
theorem jDeployedSV_verify_false_of_gt (G : QB Lq → Dig) (s : ClsStmt Hdr) (rc : Except Unit JFrames)
    (hv : 1 < s.verdict) :
    (jDeployedShieldProtocolSV Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).verify G () (some s) rc
      = false := by
  cases rc with
  | error _ => rfl
  | ok fs =>
    dsimp only [jDeployedShieldProtocolSV]
    rw [verifyReceiptHR_entryAtV_none lrV2 (liftH G) (cfg.pubAt s) cfg.baseEntry cfg.domain cfg.key cfg.hw s
      (by omega) fs]
    rfl

/-- `SUV` twin of `jDeployedSV_verify_true_iff`. -/
theorem jDeployedSUV_verify_true_iff (G : QB Lq → Dig) (s : ClsStmt Hdr) (rc : Except Unit JFrames) :
    (jDeployedShieldProtocolSUV Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).verify G () (some s) rc = true
      ↔ s.verdict ≤ 1
        ∧ (jDeployedShieldProtocolS Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).verify G () (some s) rc
          = true :=
  jDeployedSV_verify_true_iff Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB G s rc

/-- `SUV` twin of `jDeployedSV_verify_sound`. -/
theorem jDeployedSUV_verify_sound (G : QB Lq → Dig) (st : Option (ClsStmt Hdr)) (rc : Except Unit JFrames)
    (h : (jDeployedShieldProtocolSUV Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).verify G () st rc = true) :
    ∃ s : ClsStmt Hdr, st = some s ∧ s.verdict ≤ 1
      ∧ (jDeployedShieldProtocolS Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).verify G () st rc = true :=
  jDeployedSV_verify_sound Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB G st rc h

/-- `SUV` twin of `jDeployedSV_verify_some_sound`. -/
theorem jDeployedSUV_verify_some_sound (G : QB Lq → Dig) (s : ClsStmt Hdr) (rc : Except Unit JFrames)
    (h : (jDeployedShieldProtocolSUV Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).verify G () (some s) rc
      = true) :
    s.verdict ≤ 1
      ∧ (jDeployedShieldProtocolS Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).verify G () (some s) rc
        = true :=
  jDeployedSV_verify_some_sound Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB G s rc h

/-- `SUV` twin of `jDeployedSV_verify_eq_of_le`. -/
theorem jDeployedSUV_verify_eq_of_le (G : QB Lq → Dig) (s : ClsStmt Hdr) (rc : Except Unit JFrames)
    (hv : s.verdict ≤ 1) :
    (jDeployedShieldProtocolSUV Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).verify G () (some s) rc
      = (jDeployedShieldProtocolS Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).verify G () (some s) rc :=
  jDeployedSV_verify_eq_of_le Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB G s rc hv

/-- `SUV` twin of `jDeployedSV_verify_false_of_gt`. -/
theorem jDeployedSUV_verify_false_of_gt (G : QB Lq → Dig) (s : ClsStmt Hdr) (rc : Except Unit JFrames)
    (hv : 1 < s.verdict) :
    (jDeployedShieldProtocolSUV Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).verify G () (some s) rc
      = false :=
  jDeployedSV_verify_false_of_gt Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB G s rc hv

/-! ### Honest published receipt verifies under `SV` and `SUV` -/

/-- **Twin of `jDeployedS_prove_ok_verifies` at `SV`**: any published honest receipt verifies under `SV` because
`classifySpecP` outputs a one-bit verdict `v ≤ 1` (`RunShape.classifySpecP_lt`). -/
theorem jDeployedSV_prove_ok_verifies (hRValid : R.Valid) (G : QB Lq → Dig) (tok : shieldS0.Tok → ℕ)
    (cs : JFullSaltedCoins rJ tJ rB tB) (v : ℕ) (hv : classifySpecP R tok = some v) (fs : JFrames)
    (hrc : (jDeployedShieldProtocolSV Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).prove G () tok cs =
      (some (stmtS Lq hL20 R cfg rJ tJ rB tB G tok cs v), .ok fs)) :
    let P := jDeployedShieldProtocolSV Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB
    let stmt := stmtS Lq hL20 R cfg rJ tJ rB tB G tok cs v
    P.verify G () (some stmt) (.ok fs) = true
      ∧ P.ypub (some stmt) = (classifyModelP R).publicPart ((classifyModelP R).forward () tok)
      ∧ fs.length = segments
      ∧ (∃ r, P.opensIn G (some stmt) tok r)
      ∧ (∃ r, P.opensOut G (some stmt) () r) := by
  have hS := jDeployedS_prove_ok_verifies Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB
    hRValid G tok cs v hv fs hrc
  have hv1 : v ≤ 1 := (RunShape.classifySpecP_lt R hRValid hv).2
  refine ⟨?_, hS.2.1, hS.2.2.1, hS.2.2.2.1, hS.2.2.2.2⟩
  rw [jDeployedSV_verify_eq_of_le Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB G _ (.ok fs) hv1]
  exact hS.1

/-- **Twin of `jDeployedS_prove_ok_verifies` at `SUV`**: any published honest receipt verifies under `SUV` and opens
at radius `768`. -/
theorem jDeployedSUV_prove_ok_verifies (hRValid : R.Valid) (G : QB Lq → Dig) (tok : shieldS0.Tok → ℕ)
    (cs : JFullSaltedCoins rJ tJ rB tB) (v : ℕ) (hv : classifySpecP R tok = some v) (fs : JFrames)
    (hrc : (jDeployedShieldProtocolSUV Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).prove G () tok cs =
      (some (stmtS Lq hL20 R cfg rJ tJ rB tB G tok cs v), .ok fs)) :
    let P := jDeployedShieldProtocolSUV Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB
    let stmt := stmtS Lq hL20 R cfg rJ tJ rB tB G tok cs v
    P.verify G () (some stmt) (.ok fs) = true
      ∧ P.ypub (some stmt) = (classifyModelP R).publicPart ((classifyModelP R).forward () tok)
      ∧ fs.length = segments
      ∧ (∃ r, P.opensIn G (some stmt) tok r)
      ∧ (∃ r, P.opensOut G (some stmt) () r) := by
  have hSV := jDeployedSV_prove_ok_verifies Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB
    hRValid G tok cs v hv fs hrc
  obtain ⟨r, hr⟩ := hSV.2.2.2.1
  exact ⟨hSV.1, hSV.2.1, hSV.2.2.1,
    ⟨r, jDeployedSUV_opensIn_of Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB G _ tok r hr⟩,
    hSV.2.2.2.2⟩

end Protocols
/-! ## 3. Non-vacuity: the gate opens at verdict `0` and closes at verdict `2` -/

section NonVac

/-- Fixture statement at verdict `0` (header `()`, input root `zeroDig`). -/
def fxStmt0 : ClsStmt Unit := ⟨(), zeroDig, 0⟩

/-- The same fixture statement with verdict `2`. -/
def fxStmt2 : ClsStmt Unit := ⟨(), zeroDig, 2⟩

/-- Non-vacuity spec on the deployed configuration `jDeployedConfigS jZeroRun`:
1. `entryAtV` builds the start transcript at verdict `0` and none at verdict `2`, at every oracle;
2. at every oracle and frame list, `SV.verify` and `SUV.verify` at verdict `0` are `S.verify` (the gate passes), and
   at verdict `2` they refuse (the failure control: same fixture, verdict `2`). -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := JDeployedConfigS Unit Dig Unit jZeroRun
  premises cfg := cfg = jDeployedConfigS jZeroRun
  honestAccepts cfg :=
    (∀ H : HIn → Dig,
      (entryAtV cfg.baseEntry cfg.domain cfg.key cfg.hw fxStmt0 H).transcript.isSome = true
      ∧ (entryAtV cfg.baseEntry cfg.domain cfg.key cfg.hw fxStmt2 H).transcript = none)
    ∧ (∀ (dBase : ShieldSample.Draws) (rJ : JJointFirstRung) (tJ : JJointTailChain)
        (rB : Fin blocks → JBlkFirstRung) (tB : Fin blocks → JBlkTailChain)
        (G : QB (2 ^ 20) → Dig) (fs : JFrames),
        (jDeployedShieldProtocolSV (2 ^ 20) le_rfl jZeroRun jZeroRun_shieldU1 jZeroRun_weightsValid
            jZeroRun_inValid jZeroRun_outValid cfg dBase rJ tJ rB tB).verify G () (some fxStmt0) (.ok fs)
          = (jDeployedShieldProtocolS (2 ^ 20) le_rfl jZeroRun jZeroRun_shieldU1 jZeroRun_weightsValid
            jZeroRun_inValid jZeroRun_outValid cfg dBase rJ tJ rB tB).verify G () (some fxStmt0) (.ok fs)
        ∧ (jDeployedShieldProtocolSUV (2 ^ 20) le_rfl jZeroRun jZeroRun_shieldU1 jZeroRun_weightsValid
            jZeroRun_inValid jZeroRun_outValid cfg dBase rJ tJ rB tB).verify G () (some fxStmt0) (.ok fs)
          = (jDeployedShieldProtocolS (2 ^ 20) le_rfl jZeroRun jZeroRun_shieldU1 jZeroRun_weightsValid
            jZeroRun_inValid jZeroRun_outValid cfg dBase rJ tJ rB tB).verify G () (some fxStmt0) (.ok fs)
        ∧ (jDeployedShieldProtocolSV (2 ^ 20) le_rfl jZeroRun jZeroRun_shieldU1 jZeroRun_weightsValid
            jZeroRun_inValid jZeroRun_outValid cfg dBase rJ tJ rB tB).verify G () (some fxStmt2) (.ok fs) = false
        ∧ (jDeployedShieldProtocolSUV (2 ^ 20) le_rfl jZeroRun jZeroRun_shieldU1 jZeroRun_weightsValid
            jZeroRun_inValid jZeroRun_outValid cfg dBase rJ tJ rB tB).verify G () (some fxStmt2) (.ok fs) = false)

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  refine ⟨jDeployedConfigS jZeroRun, rfl, ?_, ?_⟩
  · intro H
    exact ⟨(entryAtV_transcript_some_iff _ _ _ _ fxStmt0 H).mpr (by decide),
      entryAtV_transcript_none _ _ _ _ fxStmt2 (by decide) H⟩
  · intro dBase rJ tJ rB tB G fs
    exact ⟨jDeployedSV_verify_eq_of_le (2 ^ 20) le_rfl jZeroRun jZeroRun_shieldU1 jZeroRun_weightsValid
        jZeroRun_inValid jZeroRun_outValid (jDeployedConfigS jZeroRun) dBase rJ tJ rB tB G fxStmt0 (.ok fs) (by decide),
      jDeployedSUV_verify_eq_of_le (2 ^ 20) le_rfl jZeroRun jZeroRun_shieldU1 jZeroRun_weightsValid
        jZeroRun_inValid jZeroRun_outValid (jDeployedConfigS jZeroRun) dBase rJ tJ rB tB G fxStmt0 (.ok fs) (by decide),
      jDeployedSV_verify_false_of_gt (2 ^ 20) le_rfl jZeroRun jZeroRun_shieldU1 jZeroRun_weightsValid
        jZeroRun_inValid jZeroRun_outValid (jDeployedConfigS jZeroRun) dBase rJ tJ rB tB G fxStmt2 (.ok fs) (by decide),
      jDeployedSUV_verify_false_of_gt (2 ^ 20) le_rfl jZeroRun jZeroRun_shieldU1 jZeroRun_weightsValid
        jZeroRun_inValid jZeroRun_outValid (jDeployedConfigS jZeroRun) dBase rJ tJ rB tB G fxStmt2 (.ok fs) (by decide)⟩

end NonVac

end ZK60.Lib.SegmentRun.JPrivacy.DeployedV2V
