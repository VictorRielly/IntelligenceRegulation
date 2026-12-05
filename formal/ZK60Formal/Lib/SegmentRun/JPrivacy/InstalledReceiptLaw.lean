/-
D102 Step 7 — J9 Milestone 7: Exact Distributional Interface on `jInstalledReceipt`
(Incorporating Astra's `J9InstalledReceiptLaw`, `dc8525d8...`, with attribution).

Closes the exact distributional equivalence between:
  1. the public receipt `jInstalledReceipt stmt refused ... : ClsStmt Hdr × List Frame`, and
  2. the optional 28-frame completion outcome `jFrameOutcome (produceTrace ...) : Option (List Frame)`
     (`none` on entry commitment refusal OR any mid-run refusal, `some frames` with
     `frames.length = 28` on completion).

Because every completed installed trace has `frames.length = 28 ≠ 0` while every refusal
emits `[]`, `jRecoverOutcome` strictly left-inverts `jPublicReceiptForm stmt refused` on
every reachable installed output — EVEN WHEN `stmt = refused`. Consequently:

- `jInstalledReceipt_laws_iff`: at fixed public `(stmt, refused)`, equality of public
  receipt distributions is EQUIVALENT to equality of optional completed-frame distributions
  (including exact equality of total refusal probability `Pr[none]`).
- `jInstalledReceipt_hHV_of_twoLevel`: any installed producer whose optional completed-frame
  outcome `jFrameOutcome` factors deterministically through Profile J's native Level-1 × Level-2
  view `(D1, D2)` under a uniform coin projection `π` immediately satisfies exact `hHV`
  public-receipt law equality (and therefore plugs directly into `JNativeFSWitness` → D63
  `ZeroKnowledgeL` + `SemanticHidingL` + explicit native seeded transfer `CoinExpanderIndist`).
- Discriminating negative control: even when `stmt = refused`, `jPublicReceiptForm stmt stmt none = (stmt, [])`
  and `jPublicReceiptForm stmt stmt (some [frame]) = (stmt, [frame])` remain strictly separated by
  `jRecoverOutcome` (and have distinct `PMF.pure` laws).
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.InstalledProducerBridge

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 1024

namespace ZK60.Lib.SegmentRun.JPrivacy.InstalledReceiptLaw

open scoped ENNReal BigOperators
open ZK60 ZK60.Circuit ZK60.Exec ZK60.HonestShield ZK60.J ZK60.ProtocolClassify
open ZK60.Lib ZK60.Lib.SegmentRun ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JPrivacy
open ZK60.Lib.SegmentRun.JPrivacy.Leakage
open ZK60.Lib.SegmentRun.JPrivacy.TowerView
open ZK60.Lib.SegmentRun.JPrivacy.Level1View
open ZK60.Lib.SegmentRun.JPrivacy.NativeSourceAndTrace
open ZK60.Lib.SegmentRun.JPrivacy.NativeScheduleBridge
open ZK60.Lib.SegmentRun.JPrivacy.InstalledProducerBridge

abbrev JFrames := List JRunInterface.Frame

/-- Optional completed-frame outcome of an `InstalledProducer.produceTrace` execution:
`none` on entry commitment failure OR any mid-run refusal, `some frames` on complete
28-frame success. -/
def jFrameOutcome {Source : Type}
    (r : Option (Trace (WireRun.RunState Source) JRunInterface.Frame)) : Option JFrames :=
  r.bind fun tr => (JRunInterface.completedFrames tr).toOption

/-- Deterministic public receipt encoder from an optional completed-frame outcome. -/
def jPublicReceiptForm {S : Type} (stmt refused : S) : Option JFrames → S × JFrames
  | none => (refused, [])
  | some fs => (stmt, fs)

/-- Observer recovery map reading the public frame list (`[] ↦ none`, `f :: fs ↦ some (f :: fs)`). -/
def jRecoverOutcome {S : Type} (r : S × JFrames) : Option JFrames :=
  match r.2 with
  | [] => none
  | first :: rest => some (first :: rest)

/-- **Pointwise projection & inversion on every `InstalledProducer` run** (credited to Astra,
`J9InstalledReceiptLaw.installed_projection`): `jInstalledReceipt` equals `jPublicReceiptForm`
of `jFrameOutcome`, and `jRecoverOutcome` recovers `jFrameOutcome` identically (because every
successful installed run emits `28 ≠ 0` frames, even when `stmt = refused`). -/
theorem jInstalled_receipt_projection {Hdr Ω Source SrcC FP Θ : Type}
    (stmt refused : ClsStmt Hdr)
    (A : InstalledProducer.WitnessAlgorithms Ω Source SrcC FP)
    (H : HIn → Dig) (maskTag : MTag) (tags : B6b.TowerExec.Role → MTag)
    (stmtD : Dig → Dig) (bdig : ℕ → Dig) (tokenRoot key : Dig) (nttLog : ℕ)
    (L : ∀ c, WireRun.LocalReady Θ
      (InstalledProducer.makePlan A H maskTag tags stmtD bdig tokenRoot key nttLog) c)
    (ω : Ω) (binding : Dig) (t : Tr)
    (p : PreparedPairSource) (filler : Fin pairFillerCount → Fp) :
    let run := InstalledProducer.produceTrace A H maskTag tags stmtD bdig tokenRoot key nttLog L
      ω binding t p filler
    let rcpt := jInstalledReceipt stmt refused A H maskTag tags stmtD bdig tokenRoot key nttLog L
      ω binding t p filler
    rcpt = jPublicReceiptForm stmt refused (jFrameOutcome run) ∧
      jRecoverOutcome rcpt = jFrameOutcome run := by
  dsimp only
  cases h : InstalledProducer.produceTrace A H maskTag tags stmtD bdig tokenRoot key nttLog L
      ω binding t p filler with
  | none =>
    simp [jInstalledReceipt, jFrameOutcome, h, jPublicReceiptForm, jRecoverOutcome]
  | some tr =>
    cases hf : JRunInterface.completedFrames tr with
    | error e =>
      cases e
      simp [jInstalledReceipt, jFrameOutcome, h, jCompletedReceipt, hf, Except.toOption,
        jPublicReceiptForm, jRecoverOutcome]
    | ok fs =>
      obtain ⟨_, ⟨bs, hbs, hlen, _⟩, _⟩ := jInstalledReceipt_of_ok stmt refused A H maskTag tags
        stmtD bdig tokenRoot key nttLog L ω binding t p filler tr fs h hf
      rw [hf] at hbs
      cases hbs
      cases fs with
      | nil => contradiction
      | cons a as =>
        simp [jInstalledReceipt, jFrameOutcome, h, jCompletedReceipt, hf, Except.toOption,
          jPublicReceiptForm, jRecoverOutcome]

/-- **Exact distributional equivalence between public receipt laws and optional completed-frame
laws** (credited to Astra, `J9InstalledReceiptLaw.receipt_laws_iff`): at fixed public
`(stmt, refused)` (including `stmt = refused`), public receipt distributions agree if and
only if optional completed-frame distributions agree (capturing both total refusal probability
and completed-frame content). -/
theorem jReceipt_laws_iff {S X Y : Type} (stmt refused : S) (μ : PMF X) (ν : PMF Y)
    (r : X → S × JFrames) (s : Y → S × JFrames)
    (f : X → Option JFrames) (g : Y → Option JFrames)
    (hr : ∀ x, r x = jPublicReceiptForm stmt refused (f x) ∧ jRecoverOutcome (r x) = f x)
    (hs : ∀ y, s y = jPublicReceiptForm stmt refused (g y) ∧ jRecoverOutcome (s y) = g y) :
    μ.map r = ν.map s ↔ μ.map f = ν.map g := by
  constructor
  · intro h
    have h' := congrArg (fun q : PMF (S × JFrames) => q.map jRecoverOutcome) h
    rw [PMF.map_comp, PMF.map_comp,
      (show jRecoverOutcome ∘ r = f from funext fun x => (hr x).2),
      (show jRecoverOutcome ∘ s = g from funext fun y => (hs y).2)] at h'
    exact h'
  · intro h
    have h' := congrArg (fun q : PMF (Option JFrames) => q.map (jPublicReceiptForm stmt refused)) h
    rw [PMF.map_comp, PMF.map_comp,
      (show jPublicReceiptForm stmt refused ∘ f = r from funext fun x => (hr x).1.symm),
      (show jPublicReceiptForm stmt refused ∘ g = s from funext fun y => (hs y).1.symm)] at h'
    exact h'

/-- **Exact refusal-probability equality corollary**: equality of public receipt laws implies
exact equality of refusal probability `Pr[none]` under `jRecoverOutcome` (even when `stmt = refused`). -/
theorem jRefusal_prob_eq_of_receipt_laws {S X Y : Type} (stmt refused : S) (μ : PMF X) (ν : PMF Y)
    (r : X → S × JFrames) (s : Y → S × JFrames)
    (f : X → Option JFrames) (g : Y → Option JFrames)
    (hr : ∀ x, r x = jPublicReceiptForm stmt refused (f x) ∧ jRecoverOutcome (r x) = f x)
    (hs : ∀ y, s y = jPublicReceiptForm stmt refused (g y) ∧ jRecoverOutcome (s y) = g y)
    (heq : μ.map r = ν.map s) :
    (μ.map f) none = (ν.map g) none :=
  congrArg (fun q : PMF (Option JFrames) => q none)
    ((jReceipt_laws_iff stmt refused μ ν r s f g hr hs).mp heq)

/-- **Direct two-level `hHV` theorem for `jInstalledReceipt`**:
when an installed producer's optional completed-frame outcome `jFrameOutcome` factors through
Profile J's native Level-1 × Level-2 view `(D1, D2)` under a uniform coin projection `π`,
the public receipt `jInstalledReceipt` has IDENTICAL distribution on any pair of private
inputs `(x, x')` sharing public statement `(stmt, refused)` — feeding straight into
`JNativeFSWitness` and D63 `ZeroKnowledgeL` + `SemanticHidingL`. -/
theorem jInstalledReceipt_hHV_of_twoLevel {X Coins Hdr : Type}
    [Fintype Coins] [Nonempty Coins]
    (stmt refused : ClsStmt Hdr)
    (E : JEndpointPcsSpec) (L2 : ShdL2Spec)
    (rJ : JJointFirstRung) (restJ : JJointTailChain)
    (rB : Fin blocks → JBlkFirstRung) (restB : Fin blocks → JBlkTailChain)
    (π : Coins → JNativeL1Coins E rJ restJ rB restB × ShdL2Coins GF shdP_K L2)
    (hπ : (PMF.uniformOfFintype Coins).map π =
      PMF.uniformOfFintype (JNativeL1Coins E rJ restJ rB restB × ShdL2Coins GF shdP_K L2))
    (ks : JEndpointPcsOpenK) (qs : Fin 28 → ℕ)
    (hc : ShdHostCoeffs shdP_K)
    (D1 : JNativeL1Data X E ks rJ restJ rB restB)
    (D2 : (s : Fin 28) → ShdSegL2Data GF shdP_K X
      (JNativeL1Coins E rJ restJ rB restB) (JNativeL1View E ks rJ rB)
      D1.view (shdSegKind s) (shdSegHosts hc s) shdP_U (7 : GF) (L2 s) (qs s))
    (frameBuild : JNativeL1View E ks rJ rB × ((s : Fin 28) → SegL2View GF shdP_K (L2 s) (qs s)) →
      Option JFrames)
    (rcptOf : X → Coins → ClsStmt Hdr × JFrames)
    (outcomeOf : X → Coins → Option JFrames)
    (hproj : ∀ y c,
      rcptOf y c = jPublicReceiptForm stmt refused (outcomeOf y c) ∧
      jRecoverOutcome (rcptOf y c) = outcomeOf y c)
    (hdecomp : ∀ y c,
      outcomeOf y c = frameBuild (D1.view y (π c).1, fun s => (D2 s).view y (π c).1 ((π c).2 s)))
    (x x' : X) :
    (PMF.uniformOfFintype Coins).map (rcptOf x) =
      (PMF.uniformOfFintype Coins).map (rcptOf x') := by
  rw [jReceipt_laws_iff stmt refused (PMF.uniformOfFintype Coins) (PMF.uniformOfFintype Coins)
    (rcptOf x) (rcptOf x') (outcomeOf x) (outcomeOf x') (hproj x) (hproj x')]
  exact jNativeTwoLevel_hHV E L2 rJ restJ rB restB π hπ ks qs hc D1 D2 frameBuild
    outcomeOf hdecomp x x'

/-! ## Owned D103 Non-Vacuity Witness & `stmt = refused` Discriminating Control -/

private def sampleFrame28 : JFrames := (List.range 28).map fun i => [UInt8.ofNat i]

/-- **Discriminating negative control (`stmt = refused`)**:
even when the success and refusal statements coincide (`stmt = refused = ()`),
`jRecoverOutcome` strictly separates `none` (refusal `[]`) from `some sampleFrame28`
(28-frame completion), so `PMF.pure` receipt distributions differ. -/
theorem same_stmt_refusal_vs_complete_distinct :
    jRecoverOutcome (jPublicReceiptForm () () none) = none ∧
      jRecoverOutcome (jPublicReceiptForm () () (some sampleFrame28)) = some sampleFrame28 ∧
      (PMF.pure ()).map (fun _ => jPublicReceiptForm () () none) ≠
        (PMF.pure ()).map (fun _ => jPublicReceiptForm () () (some sampleFrame28)) := by
  refine ⟨rfl, rfl, ?_⟩
  intro heq
  have h0 := congrArg (fun q : PMF (Unit × JFrames) => q ((), [])) heq
  simp [jPublicReceiptForm, sampleFrame28] at h0

noncomputable def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := sampleFrame28.length = segments
  honestAccepts _ :=
    jRecoverOutcome (jPublicReceiptForm () () none) = none ∧
      jRecoverOutcome (jPublicReceiptForm () () (some sampleFrame28)) = some sampleFrame28 ∧
      (PMF.pure ()).map (fun _ => jPublicReceiptForm () () none) ≠
        (PMF.pure ()).map (fun _ => jPublicReceiptForm () () (some sampleFrame28))

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨(), rfl, same_stmt_refusal_vs_complete_distinct⟩

end ZK60.Lib.SegmentRun.JPrivacy.InstalledReceiptLaw
