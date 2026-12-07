/-
The deployed Profile J v2 protocol `jDeployedShieldProtocolS` (part 4 of 4 of the leaf-generic spine).

Profile J v2 (D109) differs from v1 only in the Merkle leaf of every committed column (one keyed query
`H(tag.leaf; salt ‖ column bytes)`) and, for the tower roles, in the hash keys (the v2 opening profile). This file
assembles the v2 protocol from the leaf-generic spine (`LeafRuleExec`, `LeafRuleProver`, `LeafRuleRun`) at `lrV2`:
* the block prover refuses when the block LogUp `α` hits a table value, as the deployed prover does
  (`LeafRuleRunC`: `shieldPlanRC`, `receiptFromAdmissibleRC`, refusal predicate `shieldBad`);
* the statement's input root is the salted plane commitment (`honestRootS`: the D109 `saltedMerkleEncB` leaves under the
  unchanged `merkleEncB` nodes), and `opensIn` is its opening (`PlaneCommit.OpensS`);
* the configuration is `JDeployedConfigS`: the stage tag, the tower role tags, the tower transcript keys and the run
  transcript key are pinned to the v2 keys (`DeployedV2Keys.JV2KeysPinned`);
* **the source RS pads are coins** (`jInstallSourcePads`): the joint source pads and every block's A/H source pads are
  the first rung's row pads of the Level-1 coins, read row by row (the A rows first, then H's), instead of the fixed
  `dBase` words that `jInstallFullSaltedDraws` leaves in place (the privacy lane's source-pad finding; the Rust draws
  them per proof, `wide/row_fold/native.rs:898`, `:951`). Each pad word is the base coordinate of the coin's `ofK`
  pair (the Rust pads are base-field words; the coin is uniform on `shdP_K`, so the base coordinate is uniform);
* the mask words, the slots and every other part of the run are the original definitions, reused unchanged.

Everything else is as `WireVerifyHEndpointBridge.jDeployedShieldProtocol`: same statement type, leakage, coin space and
verifier endpoint shape (`verifyReceiptHR lrV2`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.LeafRuleRun
import ZK60Formal.Lib.SegmentRun.JPrivacy.LeafRuleRunC
import ZK60Formal.Lib.SegmentRun.JPrivacy.WireVerifyHEndpointBridge
import ZK60Formal.Lib.SegmentRun.JPrivacy.DeployedV2Keys

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 1024

namespace ZK60.Lib.SegmentRun.JPrivacy.DeployedV2

open scoped ENNReal BigOperators
open ZK60 ZK60.Circuit ZK60.D76 ZK60.Exec ZK60.HonestShield
open ZK60.J ZK60.ProtocolClassify ZK60.ProtocolClassify.RunShapeP
open ZK60.RunShape ZK60.RunShape.Shield ZK60.RunShape.ShieldU1
open ZK60.Lib ZK60.Lib.SegmentRun ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JRunSoundClosure.WireVerifyH (entryAt)
open ZK60.Lib.SegmentRun.JPrivacy
open ZK60.Lib.SegmentRun.JPrivacy.TowerView
open ZK60.Lib.SegmentRun.JPrivacy.Level1View
open ZK60.Lib.SegmentRun.JPrivacy.NativeSourceAndTrace (JNativeL1Coins)
open ZK60.Lib.SegmentRun.JPrivacy.InstalledReceiptLaw (JFrames)
open ZK60.Lib.SegmentRun.JPrivacy.CompleteNativeCoinsBridge (jTeCoinsToEpx jInstalledEpSpec)
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge (JFullSaltedCoins jInstallFullSaltedDraws)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRun hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRunC hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2Keys (JV2KeysPinned)

/-! ## 1. Source pads from the coins -/

/-- The base coordinates of a row-pad coin array, row by row (`pads[r * pads_per_row + j]`, `native.rs:97-101`). -/
noncomputable def idealBaseWords {r Q : ℕ} (p : Fin r → Fin Q → shdP_K) : List Fp :=
  (List.ofFn fun i : Fin r => List.ofFn fun j : Fin Q =>
    (ZK60.HonestClassify.ofK shdP_U shdP_hbij (p i j)).c0).flatten

/-- **Install the source RS pads from the Level-1 coins**: the joint source pads are the joint first rung's row pads,
and block `k`'s A pads are its first rung's first `shpAV2.rows * shpAV2.pads` row-pad words, its H pads the rest. -/
noncomputable def jInstallSourcePads {E : JEndpointPcsSpec}
    {rJ : JJointFirstRung} {tJ : JJointTailChain}
    {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
    (d : ShieldSample.Draws) (z : JNativeL1Coins E rJ tJ rB tB) : ShieldSample.Draws :=
  { d with
    joint := { d.joint with sourcePads := idealBaseWords z.2.1.2.2.1.1.1 }
    compact := fun k =>
      let w := idealBaseWords (z.2.2 k).2.2.1.1.1
      { d.compact k with
        aPads := w.take (ZK60.J.Blk.shpAV2.rows * ZK60.J.Blk.shpAV2.pads)
        hPads := w.drop (ZK60.J.Blk.shpAV2.rows * ZK60.J.Blk.shpAV2.pads) } }

/-- **The v2 coin installer**: `jInstallFullSaltedDraws`, then the source pads from the same coins. -/
noncomputable def jInstallFullSaltedDrawsS (d : ShieldSample.Draws)
    {rJ : JJointFirstRung} {tJ : JJointTailChain}
    {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
    (cs : JFullSaltedCoins rJ tJ rB tB) : ShieldSample.Draws :=
  jInstallSourcePads (jInstallFullSaltedDraws d cs) cs.1.1

/-- The joint source pads of the v2 draws are the coins' (no `dBase` word survives). -/
theorem jInstallFullSaltedDrawsS_jointPads (d : ShieldSample.Draws)
    {rJ : JJointFirstRung} {tJ : JJointTailChain}
    {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
    (cs : JFullSaltedCoins rJ tJ rB tB) :
    (jInstallFullSaltedDrawsS d cs).joint.sourcePads = idealBaseWords cs.1.1.2.1.2.2.1.1.1 := rfl

/-! ## 2. The salted plane commitment of the statement's input -/

section Plane

variable {V' St' Salt : Type} (C : PlaneCommit V' St' Salt) (L : ℕ) (h64 : 64 ≤ L) (hr : 8 * C.R ≤ L)
  (hrS : 32 + 8 * C.R ≤ L)

/-- The salted leaves of a plane commitment (the D109 `saltedMerkleEncB`). -/
noncomputable def planeLeavesS (G : QB L → Dig) (v : V') (r : Salt) : ℕ → Dig :=
  fun i => if hi : i < C.N then (saltedMerkleEncB C.tag L C.R h64 hrS).leafDigest G (C.salt r ⟨i, hi⟩)
    (C.column v r ⟨i, hi⟩) else zeroDig

/-- **The v2 honest root** of a plane commitment: the salted leaves under the unchanged node encoding. -/
noncomputable def honestRootS (G : QB L → Dig) (v : V') (r : Salt) : Dig :=
  Complete.treeRoot (merkleEncB C.tag L C.R h64 hr) G C.depth (planeLeavesS C L h64 hrS G v r)

/-- **The v2 opening of a plane commitment**: `v` admissible and every column's salted opening verifies. -/
def PlaneCommit.OpensS (G : QB L → Dig) (s : St') (v : V') (r : Salt) : Prop :=
  C.ok v ∧ ∀ j : Fin C.N, (saltedMerkleEncB C.tag L C.R h64 hrS).Opens G C.depth (C.root s) j.val
    ⟨C.column v r j, C.salt r j, C.path r j⟩

end Plane

/-- The input plane commitment's salted leaf fits the bounded query (`32 + 8 · 6 ≤ Lq`). -/
theorem shdP_hrS {Hdr : Type} (tag : MTag) {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) :
    32 + 8 * (shdP_cin Hdr tag).R ≤ Lq := by
  change 32 + 8 * 6 ≤ Lq
  omega

theorem le64_of_le20S {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) : 64 ≤ Lq := by omega

/-! ## 3. The deployed configuration at a leaf rule -/

/-- **Twin of `JDeployedConfig` at leaf rule `lr`**: the local readiness covers of the rule-`lr` plan. -/
structure JDeployedConfigR (lr : LeafRule) (Hdr PB Θ : Type) (R : ClassifyRunPublicP shieldS0) where
  P₀ : NativeWiring.ShieldInstance
  R₀ : WireVerify.PublicRunData PB
  hStmt₀ : P₀.statement = R
  baseEntry : Entry (WireVerify.Layout PB)
  domain : List UInt8
  key : Option Dig
  hw : Hdr → ClsHdrW
  hdr : Hdr
  refusedStmt : ClsStmt Hdr
  localReadyAt : (H : HIn → Dig) → (s : ClsStmt Hdr) →
    ∀ c, LocalReadyR lr Θ (shieldPlanRC lr { P₀ with H := H, verdict := s.verdict, tokenRoot := s.inRoot }) c

namespace JDeployedConfigR

variable {lr : LeafRule} {Hdr PB Θ : Type} {R : ClassifyRunPublicP shieldS0} (cfg : JDeployedConfigR lr Hdr PB Θ R)

/-- The concrete `ShieldInstance` at oracle `H` and statement `s`. -/
def instAt (H : HIn → Dig) (s : ClsStmt Hdr) : NativeWiring.ShieldInstance :=
  { cfg.P₀ with H := H, verdict := s.verdict, tokenRoot := s.inRoot }

/-- The oracle-independent public instance at statement `s`, at rule `lr`. -/
noncomputable def pubAt (s : ClsStmt Hdr) : WireVerify.PublicInstance PB :=
  shieldPublicR lr { cfg.P₀ with verdict := s.verdict, tokenRoot := s.inRoot } cfg.R₀

/-- The concrete `PublicRunData` at oracle `H` and statement `s`. -/
def runDataAt (H : HIn → Dig) (s : ClsStmt Hdr) : WireVerify.PublicRunData PB :=
  { cfg.R₀ with entry := entryAt cfg.baseEntry cfg.domain cfg.key cfg.hw s H }

theorem pubAt_tokenRoot (s : ClsStmt Hdr) : (cfg.pubAt s).tokenRoot = s.inRoot := rfl

end JDeployedConfigR

/-- **The deployed v2 configuration**: a rule-`lrV2` configuration whose stage tag, tower role tags, tower transcript
keys and run transcript key are the pinned v2 keys (`DeployedV2Keys`; every tag keyed, leaf key different from node key,
which the Rust requires of the salted-column leaf). -/
structure JDeployedConfigS (Hdr PB Θ : Type) (R : ClassifyRunPublicP shieldS0)
    extends JDeployedConfigR lrV2 Hdr PB Θ R where
  hkeys : JV2KeysPinned P₀ key

/-! ## 4. The v2 protocol -/

/-- **The deployed Profile J v2 protocol** (D109) over `JFullSaltedCoins`, `Stmt := Option (ClsStmt Hdr)`: the
leaf-generic spine at `lrV2`, the salted input plane root, the pinned v2 keys (`JDeployedConfigS`), and the source pads from
the coins (`jInstallFullSaltedDrawsS`). -/
noncomputable def jDeployedShieldProtocolS {Hdr PB Θ : Type}
    (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (R : ClassifyRunPublicP shieldS0)
    (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid)
    (cfg : JDeployedConfigS Hdr PB Θ R)
    (dBase : ShieldSample.Draws)
    (rJ : JJointFirstRung) (tJ : JJointTailChain)
    (rB : Fin blocks → JBlkFirstRung) (tB : Fin blocks → JBlkTailChain) :
    Protocol (QB Lq) Dig (JFullSaltedCoins rJ tJ rB tB) (classifyModelP R) where
  Stmt := Option (ClsStmt Hdr)
  Receipt := Except Unit JFrames
  Salt := EpxSalt 6
  Leak := ℕ × ℕ × ℕ × Bool
  leak := classifyLeakP R
  ypub st := match st with | some s => s.verdict | none => (0 : ℕ)
  opensIn G st x r := match st with
    | some s => PlaneCommit.OpensS (shdP_cin Hdr cfg.P₀.stageTag) Lq (le64_of_le20S hL20)
        (shdP_hrS cfg.P₀.stageTag hL20) G s x r
    | none => False
  opensOut G st y r := match st with
    | some s => ZK60.Exec.opensUnit G s y r
    | none => False
  prove G _ tok cs :=
    let h := liftH G
    match hv : classifySpecP R tok with
    | none => (none, .error ())
    | some v =>
      let rIn := honestRootS (shdP_cin Hdr cfg.P₀.stageTag) Lq (le64_of_le20S hL20)
        (shdP_hr cfg.P₀.stageTag hL20) (shdP_hrS cfg.P₀.stageTag hL20) G tok (jTeCoinsToEpx cs.1.1.1.1)
      let stmt : ClsStmt Hdr := ⟨cfg.hdr, rIn, v⟩
      let P := cfg.instAt h stmt
      have hStmt : P.statement = R := cfg.hStmt₀
      have hR' : ShieldU1Run P.statement := hStmt.symm ▸ hR
      have hW' : ∀ b ∈ P.statement.blks, b.pub.Valid := hStmt.symm ▸ hWeights
      have hIn' : P.statement.inp.Valid := hStmt.symm ▸ hIn
      have hOut' : P.statement.out.Valid := hStmt.symm ▸ hOut
      have hv' : classifySpecP P.statement tok = some P.verdict := by
        rw [hStmt]
        exact hv
      (some stmt, receiptFromAdmissibleRC lrV2 P (cfg.runDataAt h stmt) (cfg.localReadyAt h stmt)
        hR' hW' hIn' hOut' tok hv' (jInstallFullSaltedDrawsS dBase cs))
  verify G _ st rc :=
    match st, rc with
    | some s, .ok fs =>
      (verifyReceiptHR lrV2 (liftH G) (cfg.pubAt s)
        (entryAt cfg.baseEntry cfg.domain cfg.key cfg.hw s) fs).isSome
    | _, _ => false

section Props

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
  (R : ClassifyRunPublicP shieldS0)
  (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
  (hIn : R.inp.Valid) (hOut : R.out.Valid)
  (cfg : JDeployedConfigS Hdr PB Θ R)
  (dBase : ShieldSample.Draws)
  (rJ : JJointFirstRung) (tJ : JJointTailChain)
  (rB : Fin blocks → JBlkFirstRung) (tB : Fin blocks → JBlkTailChain)

/-- The v2 protocol leaks exactly `classifyLeakP R` (zero premises). -/
theorem jDeployedS_leaksAtMost :
    LeaksAtMost (jDeployedShieldProtocolS Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB)
      (classifyLeakP R) :=
  ⟨id, rfl⟩

/-- On an inadmissible input the v2 prover emits `(none, .error ())`, and the verifier rejects it. -/
theorem jDeployedS_inadmissible_refuses (G : QB Lq → Dig) (tok : shieldS0.Tok → ℕ)
    (cs : JFullSaltedCoins rJ tJ rB tB) (hnone : classifySpecP R tok = none) :
    let P := jDeployedShieldProtocolS Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB
    P.prove G () tok cs = (none, .error ()) ∧ P.verify G () none (.error ()) = false := by
  dsimp only [jDeployedShieldProtocolS]
  refine ⟨?_, rfl⟩
  split
  · rfl
  · rename_i v hv
    rw [hnone] at hv
    exact absurd hv (by simp)

end Props

/-! ## 5. Non-vacuity -/

/-- **Fixture.** A `2 × 3` pad array gives `6` base words (every coin is installed, none dropped). -/
theorem idealBaseWords_length_fixture (p : Fin 2 → Fin 3 → shdP_K) : (idealBaseWords p).length = 6 := by
  simp [idealBaseWords, List.ofFn_succ]

def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Fin 2 → Fin 3 → shdP_K
  premises p := p = fun _ _ => 0
  honestAccepts p := (idealBaseWords p).length = 6 ∧ (idealBaseWords p).length ≠ 5

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨fun _ _ => 0, rfl, idealBaseWords_length_fixture _, by rw [idealBaseWords_length_fixture]; decide⟩

end ZK60.Lib.SegmentRun.JPrivacy.DeployedV2
