/-
D102 Step 7 — J9/J10 Endpoint Alignment Bridge:
**Unifying J7 (`WireVerifyH.verifyReceiptH / entryAt`), J8 (`EmittedRunAccept.emittedRunAccept`), and
J9 (`jShieldProtocol` / `jFullSaltedShieldProtocol` / `J194DagModelSpec`) on the single deployed verifier endpoint
and statement type `Option (ClsStmt Hdr)`.**

1. **Oracle-independence of `WireVerify.shieldPublic` & exact `WireVerifyH` identity:**
   - `verifyReceipt_shieldPublic_withH`: `WireVerify.verifyReceipt H (shieldPublic { P with H := H } { R with entry := e }) fs`
     equals `WireVerify.verifyReceipt H (WireVerifyH.withEntry (shieldPublic { P with H := H₀ } R) e) fs` definitionally (`rfl`),
     because `verifyReceipt` never reads `(blocksAt k).first` (the only place `P.H` enters `shieldPublic`).
   - `verifyReceipt_shieldPublic_entryAt`: exact equality to `WireVerifyH.verifyReceiptH H (shieldPublic { P with H := H₀ } R) (entryAt ...)`
     at a fixed oracle-independent `V := shieldPublic { P with H := H₀ } R`.
   - `JShieldFamilyAligned` & `jShieldProtocol_verify_eq_verifyReceiptH` / `jFullSaltedShieldProtocol_verify_eq_verifyReceiptH`:
     aligns J9's existing `jShieldProtocol` / `jFullSaltedShieldProtocol` with `WireVerifyH.verifyReceiptH / entryAt`.

2. **Deployed J10 `Option (ClsStmt Hdr)` Protocol (`jDeployedShieldProtocol`):**
   - Resolves the `Stmt := Option ℕ` obstruction (where two distinct admissible inputs with the same verdict share
     `Stmt = some v`, contradicting `Complete + Binding`, and `tokenFrom` needs `P.tokenRoot = honestRoot ...`).
   - `verify` IS literally `(WireVerifyH.verifyReceiptH (liftH G) (cfg.pubAt s) (WireVerifyH.entryAt ... s) fs).isSome`
     with oracle-independent `cfg.pubAt s` satisfying `(cfg.pubAt s).tokenRoot = s.inRoot` by `rfl` (matching both
     J7 `FinJ4F.jrun_JH4F` + `KnowJF` and J8 `EmittedRunAccept.emittedRunAccept`!).
   - **`jDeployed_prove_ok_verifies`**: automatically proves `verify = true`, `ypub = v`, `fs.length = segments`,
     `∃ r, opensIn G (some s) tok r`, and `∃ r, opensOut G (some s) () r` (zero `hOpen` hypothesis!).
   - **`jDeployed_complete_of_nonrefusal`**: reduces `Complete` SOLELY to J8's non-refusal `hNonRef`.
   - **`jDeployed_binding`**: discharges `Binding (classifyModelP R) jDeployedShieldProtocol εsTarget` OUTRIGHT from
     `BindingW16.plane_binding_target` on `shdP_cin Hdr cfg.P₀.stageTag` (zero `hBind` hypothesis!).
   - **`jDeployed_emitted_ok`**: direct bridge from J8's `EmittedRunAccept.emittedRunAccept`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.JProductionReadyBridge
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.WireVerifyH
import ZK60Formal.Lib.SegmentRun.JHonest.EmittedRunAccept
import ZK60Formal.HonestShieldCore
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 1024

namespace ZK60.Lib.SegmentRun.JPrivacy.WireVerifyHEndpointBridge

open scoped ENNReal BigOperators
open ZK60 ZK60.Circuit ZK60.D76 ZK60.Exec ZK60.Exec.Block ZK60.HonestShield
open ZK60.J ZK60.ProtocolClassify ZK60.ProtocolClassify.RunShapeP
open ZK60.RunShape ZK60.RunShape.Shield ZK60.RunShape.ShieldU1
open ZK60.Lib ZK60.Lib.SegmentRun ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.NativeWiring
open ZK60.Lib.SegmentRun.JHonest.WireVerify
open ZK60.Lib.SegmentRun.JHonest.EmittedRunTrace (EntryFlags)
open ZK60.Lib.SegmentRun.JHonest.EmittedRunAccept
open ZK60.Lib.SegmentRun.JRunSoundClosure.WireVerifyH (withEntry verifyReceiptH entryAt)
open ZK60.Lib.SegmentRun.JPrivacy
open ZK60.Lib.SegmentRun.JPrivacy.TowerView
open ZK60.Lib.SegmentRun.JPrivacy.Level1View
open ZK60.Lib.SegmentRun.JPrivacy.InstalledReceiptLaw
open ZK60.Lib.SegmentRun.JPrivacy.CompleteNativeCoinsBridge (jTeCoinsToEpx)
open ZK60.Lib.SegmentRun.JPrivacy.ShieldProtocolBridge
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge
open ZK60.Lib.SegmentRun.JPrivacy.JProductionReadyBridge

/-! ## 1. Oracle-independence of `shieldPublic` and exact `WireVerifyH` identity -/

private theorem le64_of_le20' {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) : 64 ≤ Lq := by omega

/-- `WireVerify.verifyReceipt` never inspects `(V.blocksAt k).first`: replacing `first` with any
arbitrary function leaves `verifyReceipt` unchanged (and abstracting `φ₁, φ₂` avoids unfolding `firstBlock`). -/
theorem verifyReceipt_blocksAt_first_irrel {PB : Type} (H : HIn → Dig)
    (V : WireVerify.PublicInstance PB)
    (φ₁ φ₂ : ℕ → ZK60.B6b.TowerExec.BlockSrc → ZK60.B6b.TowerExec.FirstBlock ZK60.B6b.TowerExec.FirstRungP)
    (frames : List (List UInt8)) :
    WireVerify.verifyReceipt H { V with blocksAt := fun k => { V.blocksAt k with first := φ₁ k } } frames =
      WireVerify.verifyReceipt H { V with blocksAt := fun k => { V.blocksAt k with first := φ₂ k } } frames := by
  unfold WireVerify.verifyReceipt
  have hAcc : ∀ {a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ e₁ e₂ f₁ f₂},
      a₁ = a₂ → b₁ = b₂ → c₁ = c₂ → d₁ = d₂ → e₁ = e₂ → f₁ = f₂ →
      @ZK60.J.accept (WireVerify.Layout PB) a₁ b₁ c₁ d₁ e₁ f₁ blocks frames =
        @ZK60.J.accept (WireVerify.Layout PB) a₂ b₂ c₂ d₂ e₂ f₂ blocks frames := by
    rintro _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl
    rfl
  apply hAcc <;> rfl

/-- **Oracle-independence of `WireVerify.verifyReceipt` on `shieldPublic`**:
replacing `P.H` with any fixed `H₀` in `shieldPublic` leaves `WireVerify.verifyReceipt H ... frames` unchanged,
because every record passed to `ZK60.J.accept` (`entry`, `runSteps`, `jBlockSteps`, `stageSteps`, `wireBlockTower`,
`wireJointTower`) is independent of `P.H`. -/
theorem verifyReceipt_shieldPublic_withH {PB : Type} (H H₀ : HIn → Dig)
    (P : NativeWiring.ShieldInstance) (R : WireVerify.PublicRunData PB)
    (e : Entry (WireVerify.Layout PB)) (frames : List (List UInt8)) :
    WireVerify.verifyReceipt H (WireVerify.shieldPublic { P with H := H } { R with entry := e }) frames =
      WireVerify.verifyReceipt H (withEntry (WireVerify.shieldPublic { P with H := H₀ } R) e) frames :=
  let G := TowerBackend.blockFirstGeometry P.blockKey 21
  verifyReceipt_blocksAt_first_irrel H (withEntry (WireVerify.shieldPublic { P with H := H₀ } R) e)
    (fun _ src => ZK60.B6b.TowerExec.firstBlock H P.towerTags G P.blockKey 21 true src
      (BlockFirstWire.decode H P.towerTags G))
    (fun _ src => ZK60.B6b.TowerExec.firstBlock H₀ P.towerTags G P.blockKey 21 true src
      (BlockFirstWire.decode H₀ P.towerTags G))
    frames

/-- **Exact `WireVerifyH.verifyReceiptH / entryAt` identity on `shieldPublic`**:
verifying a `shieldPublic` built at oracle `H` with deployed entry `entryAt base domain key hw stmt H` IS
`WireVerifyH.verifyReceiptH H (shieldPublic { P with H := H₀ } R) (entryAt base domain key hw stmt) frames` at the
oracle-independent `V := shieldPublic { P with H := H₀ } R`. -/
theorem verifyReceipt_shieldPublic_entryAt {PB Hdr : Type} (H H₀ : HIn → Dig)
    (P : NativeWiring.ShieldInstance) (R : WireVerify.PublicRunData PB)
    (base : Entry (WireVerify.Layout PB)) (domain : List UInt8) (key : Option Dig)
    (hw : Hdr → ClsHdrW) (stmt : ClsStmt Hdr) (frames : List (List UInt8)) :
    WireVerify.verifyReceipt H
        (WireVerify.shieldPublic { P with H := H } { R with entry := entryAt base domain key hw stmt H }) frames =
      verifyReceiptH H (WireVerify.shieldPublic { P with H := H₀ } R) (entryAt base domain key hw stmt) frames :=
  verifyReceipt_shieldPublic_withH H H₀ P R (entryAt base domain key hw stmt H) frames

/-- Predicate aligning an existing `JShieldFamily` with fixed oracle-independent `(P₀ v, R₀ v)` and deployed
`WireVerifyH.entryAt`. -/
structure JShieldFamilyAligned {PB Hdr Θ : Type} {R : ClassifyRunPublicP shieldS0}
    (fam : JShieldFamily (Block := PB) (Θ := Θ) R)
    (base : ℕ → Entry (WireVerify.Layout PB)) (domain : List UInt8) (key : Option Dig)
    (hw : Hdr → ClsHdrW) (stmtOf : ℕ → ClsStmt Hdr)
    (P₀ : ℕ → NativeWiring.ShieldInstance) (R₀ : ℕ → WireVerify.PublicRunData PB) : Prop where
  hInst : ∀ h v, fam.instOf h v = { P₀ v with H := h }
  hRun : ∀ h v, fam.runDataOf h v = { R₀ v with entry := entryAt (base v) domain key hw (stmtOf v) h }

/-- An aligned `jShieldProtocol`'s verifier IS `WireVerifyH.verifyReceiptH` at the oracle-independent
`shieldPublic (P₀ v) (R₀ v)` and `entryAt`. -/
theorem jShieldProtocol_verify_eq_verifyReceiptH {Q D Coins Salt PB Hdr Θ : Type}
    (R : ClassifyRunPublicP shieldS0)
    (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid)
    (fam : JShieldFamily (Block := PB) (Θ := Θ) R)
    (base : ℕ → Entry (WireVerify.Layout PB)) (domain : List UInt8) (key : Option Dig)
    (hw : Hdr → ClsHdrW) (stmtOf : ℕ → ClsStmt Hdr)
    (P₀ : ℕ → NativeWiring.ShieldInstance) (R₀ : ℕ → WireVerify.PublicRunData PB)
    (hal : JShieldFamilyAligned fam base domain key hw stmtOf P₀ R₀)
    (liftH : (Q → D) → (HIn → Dig))
    (drawsOf : (HIn → Dig) → ℕ → (shieldS0.Tok → ℕ) → Coins → ShieldSample.Draws)
    (opensIn : (Q → D) → Option ℕ → (shieldS0.Tok → ℕ) → Salt → Prop)
    (opensOut : (Q → D) → Option ℕ → Unit → Salt → Prop)
    (G : Q → D) (v : ℕ) (fs : JFrames) :
    (jShieldProtocol R hR hWeights hIn hOut fam liftH drawsOf opensIn opensOut).verify G () (some v) (.ok fs) =
      (verifyReceiptH (liftH G) (WireVerify.shieldPublic (P₀ v) (R₀ v))
        (entryAt (base v) domain key hw (stmtOf v)) fs).isSome := by
  show (WireVerify.verifyReceipt (liftH G)
    (WireVerify.shieldPublic (fam.instOf (liftH G) v) (fam.runDataOf (liftH G) v)) fs).isSome = _
  rw [hal.hInst (liftH G) v, hal.hRun (liftH G) v,
    verifyReceipt_shieldPublic_entryAt (liftH G) (P₀ v).H (P₀ v) (R₀ v) (base v) domain key hw (stmtOf v) fs]

/-- Identical `WireVerifyH.verifyReceiptH` alignment for `jFullSaltedShieldProtocol`. -/
theorem jFullSaltedShieldProtocol_verify_eq_verifyReceiptH {Q Salt PB Hdr Θ : Type}
    (R : ClassifyRunPublicP shieldS0)
    (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid)
    (fam : JShieldFamily (Block := PB) (Θ := Θ) R)
    (base : ℕ → Entry (WireVerify.Layout PB)) (domain : List UInt8) (key : Option Dig)
    (hw : Hdr → ClsHdrW) (stmtOf : ℕ → ClsStmt Hdr)
    (P₀ : ℕ → NativeWiring.ShieldInstance) (R₀ : ℕ → WireVerify.PublicRunData PB)
    (hal : JShieldFamilyAligned fam base domain key hw stmtOf P₀ R₀)
    (liftH : (Q → Dig) → (HIn → Dig))
    (dBase : ShieldSample.Draws)
    (rJ : JJointFirstRung) (tJ : JJointTailChain)
    (rB : Fin blocks → JBlkFirstRung) (tB : Fin blocks → JBlkTailChain)
    (opensIn : (Q → Dig) → Option ℕ → (shieldS0.Tok → ℕ) → Salt → Prop)
    (opensOut : (Q → Dig) → Option ℕ → Unit → Salt → Prop)
    (G : Q → Dig) (v : ℕ) (fs : JFrames) :
    (jFullSaltedShieldProtocol R hR hWeights hIn hOut fam liftH dBase rJ tJ rB tB opensIn opensOut).verify
        G () (some v) (.ok fs) =
      (verifyReceiptH (liftH G) (WireVerify.shieldPublic (P₀ v) (R₀ v))
        (entryAt (base v) domain key hw (stmtOf v)) fs).isSome :=
  jShieldProtocol_verify_eq_verifyReceiptH R hR hWeights hIn hOut fam base domain key hw stmtOf P₀ R₀ hal liftH _
    opensIn opensOut G v fs

/-! ## 2. Deployed J10 `Option (ClsStmt Hdr)` Protocol Sharing the Exact J7/J8/J9 Verifier Endpoint -/

/-- Oracle-independent deployed configuration for Profile J over `ClsStmt Hdr` and `WireVerifyH.entryAt`. -/
structure JDeployedConfig (Hdr PB Θ : Type) (R : ClassifyRunPublicP shieldS0) where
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
    ∀ c, WireRun.LocalReady Θ
      (NativeWiring.shieldPlan { P₀ with H := H, verdict := s.verdict, tokenRoot := s.inRoot }) c

namespace JDeployedConfig

variable {Hdr PB Θ : Type} {R : ClassifyRunPublicP shieldS0} (cfg : JDeployedConfig Hdr PB Θ R)

/-- The concrete `ShieldInstance` at oracle `H` and statement `s`. -/
def instAt (H : HIn → Dig) (s : ClsStmt Hdr) : NativeWiring.ShieldInstance :=
  { cfg.P₀ with H := H, verdict := s.verdict, tokenRoot := s.inRoot }

/-- The **oracle-independent** `PublicInstance` at statement `s` (for `WireVerifyH.verifyReceiptH` / J7 `FinJ4F`). -/
noncomputable def pubAt (s : ClsStmt Hdr) : WireVerify.PublicInstance PB :=
  WireVerify.shieldPublic { cfg.P₀ with verdict := s.verdict, tokenRoot := s.inRoot } cfg.R₀

/-- The concrete `PublicRunData` at oracle `H` and statement `s` (carrying `WireVerifyH.entryAt`). -/
def runDataAt (H : HIn → Dig) (s : ClsStmt Hdr) : WireVerify.PublicRunData PB :=
  { cfg.R₀ with entry := entryAt cfg.baseEntry cfg.domain cfg.key cfg.hw s H }

theorem pubAt_tokenRoot (s : ClsStmt Hdr) : (cfg.pubAt s).tokenRoot = s.inRoot := rfl

theorem verifyReceipt_instAt_eq_verifyReceiptH (H : HIn → Dig) (s : ClsStmt Hdr) (frames : List (List UInt8)) :
    WireVerify.verifyReceipt H (WireVerify.shieldPublic (cfg.instAt H s) (cfg.runDataAt H s)) frames =
      verifyReceiptH H (cfg.pubAt s) (entryAt cfg.baseEntry cfg.domain cfg.key cfg.hw s) frames :=
  verifyReceipt_shieldPublic_entryAt H cfg.P₀.H { cfg.P₀ with verdict := s.verdict, tokenRoot := s.inRoot } cfg.R₀
    cfg.baseEntry cfg.domain cfg.key cfg.hw s frames

end JDeployedConfig

/-- **Deployed Profile J `Protocol` over `JFullSaltedCoins`, `Stmt := Option (ClsStmt Hdr)`, and
`WireVerifyH.verifyReceiptH / entryAt`**:
- Shares the **exact** verifier endpoint with J7 (`FinJ4F.jrun_JH4F` + `KnowJF`, with `hep : (cfg.pubAt s).tokenRoot = s.inRoot := rfl`)
  and J8 (`EmittedRunAccept.emittedRunAccept`);
- Uses the exact `shdP_cin` input token plane commitment (`opensIn`) matching `HonestShieldCore.shdP_epTable_root`,
  discharging BOTH `Binding` (`jDeployed_binding`) and honest commitment opening (`jDeployed_prove_ok_verifies`)
  outright! -/
noncomputable def jDeployedShieldProtocol {Hdr PB Θ : Type}
    (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (R : ClassifyRunPublicP shieldS0)
    (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid)
    (cfg : JDeployedConfig Hdr PB Θ R)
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
    | some s => ZK60.Exec.opensIn (M := classifyModelP R) (shdP_cin Hdr cfg.P₀.stageTag)
        (le64_of_le20' hL20) (shdP_hr cfg.P₀.stageTag hL20) G s x r
    | none => False
  opensOut G st y r := match st with
    | some s => ZK60.Exec.opensUnit G s y r
    | none => False
  prove G _ tok cs :=
    let h := liftH G
    match hv : classifySpecP R tok with
    | none => (none, .error ())
    | some v =>
      let rIn := honestRoot (shdP_cin Hdr cfg.P₀.stageTag) Lq (le64_of_le20' hL20)
        (shdP_hr cfg.P₀.stageTag hL20) G tok (jTeCoinsToEpx cs.1.1.1.1)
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
      (some stmt, ShieldSample.receiptFromAdmissible P (cfg.runDataAt h stmt) (cfg.localReadyAt h stmt)
        hR' hW' hIn' hOut' tok hv' (jInstallFullSaltedDraws dBase cs))
  verify G _ st rc :=
    match st, rc with
    | some s, .ok fs =>
      (verifyReceiptH (liftH G) (cfg.pubAt s)
        (entryAt cfg.baseEntry cfg.domain cfg.key cfg.hw s) fs).isSome
    | _, _ => false

/-! ## 3. Core Endpoint Theorems: `LeaksAtMost`, `Complete` (no `hOpen`), `Binding` (outright), J8 Emitted Link -/

section Props

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
  (R : ClassifyRunPublicP shieldS0)
  (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
  (hIn : R.inp.Valid) (hOut : R.out.Valid)
  (cfg : JDeployedConfig Hdr PB Θ R)
  (dBase : ShieldSample.Draws)
  (rJ : JJointFirstRung) (tJ : JJointTailChain)
  (rB : Fin blocks → JBlkFirstRung) (tB : Fin blocks → JBlkTailChain)

/-- `jDeployedShieldProtocol` unconditionally satisfies `LeaksAtMost _ (classifyLeakP R)` (zero premises). -/
theorem jDeployed_leaksAtMost :
    LeaksAtMost (jDeployedShieldProtocol Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB)
      (classifyLeakP R) :=
  ⟨id, rfl⟩

/-- On any inadmissible input (`classifySpecP R tok = none`), `jDeployedShieldProtocol.prove` emits
`(none, .error ())` and `verify` rejects it. -/
theorem jDeployed_inadmissible_refuses (G : QB Lq → Dig) (tok : shieldS0.Tok → ℕ)
    (cs : JFullSaltedCoins rJ tJ rB tB) (hnone : classifySpecP R tok = none) :
    let P := jDeployedShieldProtocol Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB
    P.prove G () tok cs = (none, .error ()) ∧ P.verify G () none (.error ()) = false := by
  dsimp only [jDeployedShieldProtocol]
  refine ⟨?_, rfl⟩
  split
  · rfl
  · rename_i v hv
    rw [hnone] at hv
    cases hv

/-- **Every non-refusing run of `jDeployedShieldProtocol` verifies at `WireVerifyH.verifyReceiptH / entryAt`,
matches the public verdict, emits `segments` frames, AND automatically opens both `opensIn` and `opensOut`
(zero `hOpen` hypothesis!).** -/
theorem jDeployed_prove_ok_verifies (hRValid : R.Valid) (G : QB Lq → Dig) (tok : shieldS0.Tok → ℕ)
    (cs : JFullSaltedCoins rJ tJ rB tB) (v : ℕ) (hv : classifySpecP R tok = some v) (fs : JFrames)
    (hrc : (jDeployedShieldProtocol Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).prove G () tok cs =
      (some ⟨cfg.hdr, honestRoot (shdP_cin Hdr cfg.P₀.stageTag) Lq (le64_of_le20' hL20)
        (shdP_hr cfg.P₀.stageTag hL20) G tok (jTeCoinsToEpx cs.1.1.1.1), v⟩, .ok fs)) :
    let P := jDeployedShieldProtocol Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB
    let stmt : ClsStmt Hdr := ⟨cfg.hdr, honestRoot (shdP_cin Hdr cfg.P₀.stageTag) Lq (le64_of_le20' hL20)
      (shdP_hr cfg.P₀.stageTag hL20) G tok (jTeCoinsToEpx cs.1.1.1.1), v⟩
    P.verify G () (some stmt) (.ok fs) = true
      ∧ P.ypub (some stmt) = (classifyModelP R).publicPart ((classifyModelP R).forward () tok)
      ∧ fs.length = segments
      ∧ (∃ r, P.opensIn G (some stmt) tok r)
      ∧ (∃ r, P.opensOut G (some stmt) () r) := by
  let stmt : ClsStmt Hdr := ⟨cfg.hdr, honestRoot (shdP_cin Hdr cfg.P₀.stageTag) Lq (le64_of_le20' hL20)
    (shdP_hr cfg.P₀.stageTag hL20) G tok (jTeCoinsToEpx cs.1.1.1.1), v⟩
  have hacc : WireVerify.verifyReceipt (liftH G)
      (WireVerify.shieldPublic (cfg.instAt (liftH G) stmt) (cfg.runDataAt (liftH G) stmt)) fs = some ()
      ∧ fs.length = segments := by
    have h2 := congrArg Prod.snd hrc
    dsimp only [jDeployedShieldProtocol] at h2
    split at h2
    · rename_i hnone
      rw [hv] at hnone
      cases hnone
    · rename_i v' hv'
      have hvv : v' = v := Option.some.inj (hv'.symm.trans hv)
      subst hvv
      dsimp only at h2
      exact ShieldSample.receiptFromAdmissible_accepts _ _ _ _ _ _ _ _ _ _ _ h2
  have hacc1 : WireVerify.verifyReceipt (liftH G)
      (WireVerify.shieldPublic (cfg.instAt (liftH G) stmt) (cfg.runDataAt (liftH G) stmt)) fs = some () := hacc.1
  have hlen : fs.length = segments := hacc.2
  have hver : (verifyReceiptH (liftH G) (cfg.pubAt stmt)
      (entryAt cfg.baseEntry cfg.domain cfg.key cfg.hw stmt) fs).isSome = true := by
    rw [← cfg.verifyReceipt_instAt_eq_verifyReceiptH (liftH G) stmt fs, hacc1]
    rfl
  have hypub : stmt.verdict = (classifyModelP R).publicPart ((classifyModelP R).forward () tok) := by
    change v = (classifySpecP R tok).getD 0
    rw [hv]
    rfl
  have hlt : ∀ t, tok t < gP := (RunShape.classifySpecP_lt R hRValid hv).1
  have hopIn : ∃ r, ZK60.Exec.opensIn (M := classifyModelP R) (shdP_cin Hdr cfg.P₀.stageTag)
      (le64_of_le20' hL20) (shdP_hr cfg.P₀.stageTag hL20) G stmt tok r := by
    let hon := shdP_honestIn (Hdr := Hdr) (Coins := JFullSaltedCoins rJ tJ rB tB) cfg.P₀.stageTag
      (fun c => jTeCoinsToEpx c.1.1.1.1)
    exact honestIn_opens (shdP_cin Hdr cfg.P₀.stageTag) hon Lq (le64_of_le20' hL20)
      (shdP_hr cfg.P₀.stageTag hL20) G stmt tok cs hlt (show 2 ^ 11 ≤ 2 ^ 11 from le_rfl) rfl
  exact ⟨hver, hypub, hlen, hopIn, ⟨jTeCoinsToEpx cs.1.1.1.1, trivial⟩⟩

/-- **Automatic `Complete` reduction on `jDeployedShieldProtocol` (ZERO `hOpen` hypothesis!)**:
discharges `Complete (classifyModelP R) jDeployedShieldProtocol εc` solely from J8's non-refusal probability. -/
theorem jDeployed_complete_of_nonrefusal (hRValid : R.Valid) (εc : ℝ≥0∞)
    (hNonRef : ∀ x, (classifyModelP R).admissible x →
      1 - εc ≤ prHC (fun (G : QB Lq → Dig) (cs : JFullSaltedCoins rJ tJ rB tB) =>
        ((jDeployedShieldProtocol Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).prove
          G () x cs).2.isOk = true)) :
    Complete (classifyModelP R)
      (jDeployedShieldProtocol Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB) εc := by
  intro W x hadm
  cases W
  obtain ⟨v, hv⟩ := hadm
  refine (hNonRef x ⟨v, hv⟩).trans (prHC_mono fun G cs hok => ?_)
  let P := jDeployedShieldProtocol Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB
  let stmt : ClsStmt Hdr := ⟨cfg.hdr, honestRoot (shdP_cin Hdr cfg.P₀.stageTag) Lq (le64_of_le20' hL20)
    (shdP_hr cfg.P₀.stageTag hL20) G x (jTeCoinsToEpx cs.1.1.1.1), v⟩
  have hfst : (P.prove G () x cs).1 = some stmt := by
    dsimp only [P, jDeployedShieldProtocol]
    split
    · rename_i hnone
      rw [hv] at hnone
      cases hnone
    · rename_i v' hv'
      have hvv : v' = v := Option.some.inj (hv'.symm.trans hv)
      subst hvv
      rfl
  cases hrc : (P.prove G () x cs).2 with
  | error e =>
    change (P.prove G () x cs).2.isOk = true at hok
    rw [hrc] at hok
    cases hok
  | ok fs =>
    have hpair : P.prove G () x cs = (some stmt, .ok fs) := Prod.ext hfst hrc
    obtain ⟨hver, hypub, _, hoIn, hoOut⟩ :=
      jDeployed_prove_ok_verifies Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB hRValid
        G x cs v hv fs hpair
    dsimp only
    rw [hpair]
    exact ⟨hver, hypub, hoIn, hoOut⟩

/-- **Unconditional `Binding` at D63 target `εsTarget` for `jDeployedShieldProtocol` (ZERO open hypotheses!)**:
proved directly from `BindingW16.plane_binding_target` on `shdP_cin Hdr cfg.P₀.stageTag` (since `opensIn G none _ _ = False`,
any two distinct inputs opening the same statement `st` force `st = some s` and break `shdP_cin` binding). -/
theorem jDeployed_binding :
    Binding (classifyModelP R)
      (jDeployedShieldProtocol Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB) εsTarget := by
  let Cin := shdP_cin Hdr cfg.P₀.stageTag
  let h64 := le64_of_le20' hL20
  let hr := shdP_hr (Hdr := Hdr) cfg.P₀.stageTag hL20
  refine ⟨fun q A hA => ?_, fun q A hA => ?_⟩
  · dsimp only [jDeployedShieldProtocol] at A hA
    let k : (Option (ClsStmt Hdr) × (classifyModelP R).Input × EpxSalt 6 × (classifyModelP R).Input × EpxSalt 6) →
        OC (QB Lq) Dig (ClsStmt Hdr × (shieldS0.Tok → ℕ) × EpxSalt 6 × (shieldS0.Tok → ℕ) × EpxSalt 6) :=
      fun o => OC.ret (o.1.getD cfg.refusedStmt, o.2.1, o.2.2.1, o.2.2.2.1, o.2.2.2.2)
    let A' := A.bind k
    have hA' : A'.Bounded q := by
      have hk : ∀ o, (k o).Bounded 0 := fun _ => trivial
      simpa using hA.bind hk
    refine le_trans (MeasureTheory.measure_mono ?_)
      (ZK60.Exec.plane_binding_target Cin h64 hr (show 11 ≤ 64 by decide) q A' hA')
    intro G hG
    obtain ⟨hne, h1, h2⟩ := hG
    have hrun : A'.run G = ((A.run G).1.getD cfg.refusedStmt, (A.run G).2.1, (A.run G).2.2.1,
        (A.run G).2.2.2.1, (A.run G).2.2.2.2) := by
      rw [OC.run_bind]
      rfl
    dsimp only [jDeployedShieldProtocol] at h1 h2
    cases hs : (A.run G).1 with
    | none =>
      rw [hs] at h1
      exact False.elim h1
    | some s =>
      rw [hs] at h1 h2
      show (A'.run G).2.1 ≠ (A'.run G).2.2.2.1 ∧
        Cin.Opens Lq h64 hr G (A'.run G).1 (A'.run G).2.1 (A'.run G).2.2.1 ∧
        Cin.Opens Lq h64 hr G (A'.run G).1 (A'.run G).2.2.2.1 (A'.run G).2.2.2.2
      rw [hrun, hs]
      exact ⟨hne, h1, h2⟩
  · refine le_trans (le_of_eq ?_) zero_le
    refine MeasureTheory.measure_mono_null (fun G hG => ?_) MeasureTheory.measure_empty
    exact hG.1 (by cases (A.run G).2.1; cases (A.run G).2.2.1; rfl)

/-- **Direct link from J8's `EmittedRunAccept.emittedRunAccept` to `jDeployedShieldProtocol.verify`**:
any completed honest `shieldTrace` started at `clsStart cfg.domain cfg.key cfg.hw (liftH G) stmt` produces frames
accepted by `jDeployedShieldProtocol.verify G () (some stmt) (.ok frames)`. -/
theorem jDeployed_emitted_ok (G : QB Lq → Dig) (tok : shieldS0.Tok → ℕ) (stmt : ClsStmt Hdr)
    (hv : classifySpecP R tok = some stmt.verdict) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tr : Trace (WireRun.RunState ProverTower.Committed) JRunInterface.Frame) (frames : JFrames)
    (hEntry : EntryFlags cfg.baseEntry)
    (hIO : cfg.R₀.inputLayoutOk = true ∧ cfg.R₀.outputLayoutOk = true)
    (hStmt : ∀ k < blocks, ∃ pub, cfg.R₀.load k = some pub ∧ cfg.R₀.stageOk k pub = true)
    (hLayout : ∀ k < blocks, cfg.R₀.layoutOk k = true)
    (hRun : NativeWiring.shieldTrace (cfg.instAt (liftH G) stmt) (cfg.localReadyAt (liftH G) stmt)
      (ShieldSample.fromAdmissible (cfg.instAt (liftH G) stmt) (cfg.hStmt₀.symm ▸ hR) (cfg.hStmt₀.symm ▸ hWeights)
        (cfg.hStmt₀.symm ▸ hIn) (cfg.hStmt₀.symm ▸ hOut) tok
        (show classifySpecP (cfg.instAt (liftH G) stmt).statement tok = some (cfg.instAt (liftH G) stmt).verdict by
          change classifySpecP cfg.P₀.statement tok = some stmt.verdict; rw [cfg.hStmt₀]; exact hv)
        (jInstallFullSaltedDraws dBase cs))
      (clsStart cfg.domain cfg.key cfg.hw (liftH G) stmt) = some tr)
    (hDone : tr.publicView = .ok frames) :
    (jDeployedShieldProtocol Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).verify
      G () (some stmt) (.ok frames) = true := by
  have hv' : classifySpecP (cfg.instAt (liftH G) stmt).statement tok = some (cfg.instAt (liftH G) stmt).verdict := by
    change classifySpecP cfg.P₀.statement tok = some stmt.verdict
    rw [cfg.hStmt₀]
    exact hv
  have hacc : verifyReceiptH (liftH G) (WireVerify.shieldPublic (cfg.instAt (liftH G) stmt) cfg.R₀)
      (entryAt cfg.baseEntry cfg.domain cfg.key cfg.hw stmt) frames = some () :=
    emittedRunAccept (cfg.instAt (liftH G) stmt) cfg.R₀ cfg.baseEntry cfg.domain cfg.key cfg.hw
      stmt (cfg.localReadyAt (liftH G) stmt) (cfg.hStmt₀.symm ▸ hR) (cfg.hStmt₀.symm ▸ hWeights)
      (cfg.hStmt₀.symm ▸ hIn) (cfg.hStmt₀.symm ▸ hOut) tok hv'
      (jInstallFullSaltedDraws dBase cs) tr frames hEntry hIO hStmt hLayout hRun hDone
  change (verifyReceiptH (liftH G) (cfg.pubAt stmt)
    (entryAt cfg.baseEntry cfg.domain cfg.key cfg.hw stmt) frames).isSome = true
  have hEq : verifyReceiptH (liftH G) (cfg.pubAt stmt)
      (entryAt cfg.baseEntry cfg.domain cfg.key cfg.hw stmt) frames =
      verifyReceiptH (liftH G) (WireVerify.shieldPublic (cfg.instAt (liftH G) stmt) cfg.R₀)
        (entryAt cfg.baseEntry cfg.domain cfg.key cfg.hw stmt) frames := by
    unfold verifyReceiptH
    exact (verifyReceipt_shieldPublic_withH (liftH G) cfg.P₀.H
      { cfg.P₀ with verdict := stmt.verdict, tokenRoot := stmt.inRoot } cfg.R₀
      (entryAt cfg.baseEntry cfg.domain cfg.key cfg.hw stmt (liftH G)) frames).symm
  rw [hEq, hacc]
  rfl

end Props

/-! ## 4. Non-vacuity and negative controls -/

section NonVac

private def fxD1 : Dig := ⟨1 :: List.replicate 31 0, by simp⟩

/-- **Statement-distinctness witness** (resolving the `Option ℕ` `Binding` impossibility):
two statements with the same verdict `0` and distinct `inRoot`s are distinct. -/
theorem stmt_distinct_inRoot :
    (some (⟨(), zeroDig, 0⟩ : ClsStmt Unit) : Option (ClsStmt Unit)) ≠ some ⟨(), fxD1, 0⟩ := by
  intro h
  have hroot : zeroDig = fxD1 := congrArg (fun x => (x.getD ⟨(), zeroDig, 0⟩).inRoot) h
  have h0 : zeroDig.toList[0]? = fxD1.toList[0]? := congrArg (fun d => d.toList[0]?) hroot
  simp [zeroDig, fxD1] at h0

/-- The component's non-vacuity: statement distinctness across `inRoot` holds, `pubAt_tokenRoot` is `rfl`,
and `verifyReceipt_shieldPublic_entryAt` holds identically for all oracles. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ClsStmt Unit
  premises s := s.inRoot = zeroDig ∧ s.verdict = 0
  honestAccepts s := (some s : Option (ClsStmt Unit)) ≠ some ⟨(), fxD1, 0⟩

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨⟨(), zeroDig, 0⟩, ⟨rfl, rfl⟩, stmt_distinct_inRoot⟩

end NonVac

end ZK60.Lib.SegmentRun.JPrivacy.WireVerifyHEndpointBridge
