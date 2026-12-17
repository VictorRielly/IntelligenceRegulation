/-
Profile J (`w16b6j-dev-v1`) deployed configuration, the part the tree can pin now: **`JEntryPinned` and
`JConfigPinned`**.

`WireVerifyHEndpointBridge.JDeployedConfig` leaves every field free. Pinned here:

* **`JEntryPinned mb E`**: the public entry flags of `ZK60.J.accept` at J's values: rulings built, tier check
  passed, `floorBits = 97` (`classify_joint::account`), `minBits = mb` (the verifier's runtime policy, `--min-bits`,
  a parameter), `blockCount = blocks` (`26`), the NTT-table fit and the table check passed, `isJoint`.
  `entryFlags_of_pinned`: with `mb ≤ 97` this is `EmittedRunTrace.EntryFlags` (the honest producer's premise).
  `entryAt_transcript_irrel`: the base entry's own transcript is never read (`entryAt` overwrites it).
* **`JConfigPinned mb cfg`**: the run transcript key is `some KeySepJ.litRunJ` (the block profile's transcript key,
  computed in Lean by BLAKE3), the stage tag is `KeySepJ.jMaskTagJ`, and the base entry is `JEntryPinned mb`.
  `jConfigPinned_keySep`: at every statement the verifier's mask tag is `jMaskTagJ` and the run key is key-separated
  from it (`KeySepJ.keySep_J`).
* **`localReadyAt`**: `jDeployed_prove_irrel_ready` (the honest prover's output does not depend on it,
  `InstalledCover28Base.shieldReceipt_irrel_ready`) and `jDeployed_verify_irrel_ready` (the verifier never reads it),
  so it is analysis data and needs no pin.

Not pinned (they need a committed export of the deployed statement; see the lane record): `domain`, `hw`, `hdr`,
`refusedStmt`, `P₀`'s digests, folds, tower tags, block and joint keys, `R₀`, `legacyStack`, and the binding of
`tablesOk` to the trained statement (`tablesOk` is a bare flag; the relation never reads the tables).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): a concrete entry with J's values and `mb = 95` (the runtime default)
is `JEntryPinned 95` and meets `EntryFlags`. Failure fixture `fx_mb98_fails`: at `mb = 98 > 97` the pinned entry
fails `EntryFlags` (the verifier refuses), so `mb ≤ 97` is load-bearing.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.JExtractX
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.KeySepJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure
import ZK60Formal.Lib.SegmentRun.JHonest.InstalledCover28Base
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JPrivacy.JConfigPin

open ZK60 ZK60.Exec ZK60.J
open ZK60.HonestShield (KeySep)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.EmittedRunTrace (EntryFlags)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WireVerifyH (entryAt)
open ZK60.Lib.SegmentRun.JRunSoundClosure.KeySepJ (litRunJ jMaskTagJ jKsJ keySep_J litRunJ_lit)

/-! ## 1. The entry flags -/

/-- **J's public entry flags** (the checks `ZK60.J.accept` makes first), with the verifier's policy minimum `mb`. -/
def JEntryPinned {S : Sig} (mb : ℕ) (E : Entry S) : Prop :=
  E.rulingsBuilt = true ∧ E.tierOk = true ∧ E.floorBits = 97 ∧ E.minBits = mb ∧ E.blockCount = blocks
    ∧ E.fitsNtt = true ∧ E.tablesOk = true ∧ E.isJoint = true

/-- **A pinned entry meets the honest producer's `EntryFlags`** when the policy minimum is at most `97`. -/
theorem entryFlags_of_pinned {S : Sig} {mb : ℕ} {E : Entry S} (h : JEntryPinned mb E) (hmb : mb ≤ 97) :
    EntryFlags E := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  exact ⟨h1, h2, by rw [h3, h4]; exact hmb, h5, h6, h7, h8⟩

/-- **The base entry's own transcript is never read**: `entryAt` overwrites it. -/
theorem entryAt_transcript_irrel {PB Hdr : Type} (base : Entry (WireVerify.Layout PB))
    (t : Option (WireVerify.Layout PB).TS) (domain : List UInt8) (key : Option Dig) (hw : Hdr → ZK60.ProtocolClassify.ClsHdrW)
    (s : ZK60.ProtocolClassify.ClsStmt Hdr) (H : HIn → Dig) :
    entryAt { base with transcript := t } domain key hw s H = entryAt base domain key hw s H := rfl

/-! ## 2. The partly pinned configuration -/

section Cfg

open ZK60.ProtocolClassify (ClsStmt ClsHdrW)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.Lib.SegmentRun.JPrivacy.WireVerifyHEndpointBridge (JDeployedConfig)

/-- **The pinnable part of J's deployed configuration**: run transcript key, stage tag, entry flags. -/
def JConfigPinned {Hdr PB Θ : Type} {R : ClassifyRunPublicP shieldS0} (mb : ℕ) (cfg : JDeployedConfig Hdr PB Θ R) :
    Prop :=
  cfg.key = some litRunJ ∧ cfg.P₀.stageTag = jMaskTagJ ∧ JEntryPinned mb cfg.baseEntry

/-- **At a pinned configuration**, the verifier's mask tag is J's at every statement and the run key is
key-separated from it. -/
theorem jConfigPinned_keySep {Hdr PB Θ : Type} {R : ClassifyRunPublicP shieldS0} {mb : ℕ}
    {cfg : JDeployedConfig Hdr PB Θ R} (h : JConfigPinned mb cfg) :
    (∀ s : ClsStmt Hdr, (cfg.pubAt s).maskTag = jMaskTagJ) ∧ KeySep jMaskTagJ cfg.key := by
  refine ⟨fun _ => h.2.1, ?_⟩
  rw [h.1]
  refine keySep_J _ ?_
  rw [← litRunJ_lit]
  simp [jKsJ]

end Cfg

/-! ## 3. `localReadyAt` is analysis data -/

section Ready

open ZK60.RunShape ZK60.RunShape.Shield ZK60.RunShape.ShieldU1
open ZK60.ProtocolClassify ZK60.ProtocolClassify.RunShapeP
open ZK60.Lib.SegmentRun.JPrivacy.Level1View
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge
open ZK60.Lib.SegmentRun.JPrivacy.JProductionReadyBridge
open ZK60.Lib.SegmentRun.JPrivacy.WireVerifyHEndpointBridge (JDeployedConfig jDeployedShieldProtocol)

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
  (R : ClassifyRunPublicP shieldS0)
  (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
  (hIn : R.inp.Valid) (hOut : R.out.Valid)
  (cfg : JDeployedConfig Hdr PB Θ R)
  (dBase : ShieldSample.Draws)
  (rJ : JJointFirstRung) (tJ : JJointTailChain)
  (rB : Fin blocks → JBlkFirstRung) (tB : Fin blocks → JBlkTailChain)

/-- **The honest prover does not depend on `localReadyAt`.** -/
theorem jDeployed_prove_irrel_ready
    (L' : (H : HIn → Dig) → (s : ClsStmt Hdr) →
      ∀ c, WireRun.LocalReady Θ
        (NativeWiring.shieldPlan { cfg.P₀ with H := H, verdict := s.verdict, tokenRoot := s.inRoot }) c)
    (G : QB Lq → Dig) (W : (classifyModelP R).Weights) (tok : shieldS0.Tok → ℕ) (cs : JFullSaltedCoins rJ tJ rB tB) :
    (jDeployedShieldProtocol Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).prove G W tok cs
      = (jDeployedShieldProtocol Lq hL20 R hR hWeights hIn hOut { cfg with localReadyAt := L' } dBase rJ tJ rB tB).prove
          G W tok cs := by
  dsimp only [jDeployedShieldProtocol]
  split
  · rfl
  · unfold ShieldSample.receiptFromAdmissible
    exact congrArg (Prod.mk _) (InstalledCover28Base.shieldReceipt_irrel_ready _ _ _ _ _)

/-- **The verifier does not read `localReadyAt`.** -/
theorem jDeployed_verify_irrel_ready
    (L' : (H : HIn → Dig) → (s : ClsStmt Hdr) →
      ∀ c, WireRun.LocalReady Θ
        (NativeWiring.shieldPlan { cfg.P₀ with H := H, verdict := s.verdict, tokenRoot := s.inRoot }) c) :
    (jDeployedShieldProtocol Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).verify
      = (jDeployedShieldProtocol Lq hL20 R hR hWeights hIn hOut { cfg with localReadyAt := L' } dBase rJ tJ rB tB).verify :=
  rfl

end Ready

/-! ## Non-vacuity -/

open ZK60.Lib.SegmentRun.JRunSoundClosure (ncSig ncE)

/-- A concrete entry with J's values and the runtime default policy minimum `95`. -/
def fxE : Entry ncSig := { ncE with minBits := 95 }

/-- **Failure fixture**: at `mb = 98` the pinned entry fails `EntryFlags` (`98 > 97`, the verifier refuses). -/
theorem fx_mb98_fails : ¬ EntryFlags ({ ncE with minBits := 98 } : Entry ncSig) := by
  intro h
  have h3 := h.2.2.1
  simp only [ncE] at h3
  omega

/-- The component's non-vacuity: `fxE` is `JEntryPinned 95` and meets `EntryFlags` by `entryFlags_of_pinned`. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Entry ncSig
  premises E := E = fxE
  honestAccepts E := JEntryPinned 95 E ∧ EntryFlags E

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := by
  have hp : JEntryPinned 95 fxE := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact ⟨fxE, rfl, hp, entryFlags_of_pinned hp (by norm_num)⟩

end ZK60.Lib.SegmentRun.JPrivacy.JConfigPin
