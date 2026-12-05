/-
D102 Step 7 — J9 Milestone 17: End-to-End Profile J `ProductionReadyL` Assembly Bridge
(Ideal `jFullSaltedShieldProtocol` & Seeded Native `protocolMapCoins`).

Connects all four D102 Step-7 pillars into the canonical `ZK60.ProductionReadyL` statement over
`(classifyModelP R, classifyArithP R, jPublishedLeak R geom)`:

1. **Lossless `protocolMapCoins` Transfer Theorems:**
   - `protocolMapCoins_knowledgeSound`: `KnowledgeSound M P εs → KnowledgeSound M (protocolMapCoins P expand) εs`
     (exact, zero loss — verifier, extractor, and opening predicates are coin-independent).
   - `protocolMapCoins_binding`: `Binding M P εb → Binding M (protocolMapCoins P expand) εb` (exact, zero loss).
   - `protocolMapCoins_leaksAtMost`: `LeaksAtMost P Λ → LeaksAtMost (protocolMapCoins P expand) Λ` (exact).
   - `prHC_mono`: event monotonicity for `Statements.prHC`.

2. **Automatic `Complete` Reduction on `jShieldProtocol` & `jFullSaltedShieldProtocol`:**
   - `jShieldProtocol_prove_ok_full`: on any admissible input (`classifySpecP R tok = some v`),
     whenever `(P.prove H () tok c).2 = .ok fs`, `P.prove H () tok c = (some v, .ok fs)`,
     `P.verify H () (some v) (.ok fs) = true`, `P.ypub (some v) = (classifyModelP R).publicPart ((classifyModelP R).forward () tok)`,
     and `fs.length = 28` (directly from `ShieldSample.receiptFromAdmissible_accepts`).
   - `jShieldProtocol_complete_of_nonrefusal` & `jFullSalted_complete_of_nonrefusal`:
     discharges `Complete (classifyModelP R) P εc` SOLELY from J8's non-refusal probability
     `1 - εc ≤ prHC (fun H c => (P.prove H () x c).2.isOk)` and honest commitment opening on `.ok`!

3. **Conditional Profile J `ProductionReadyL` Assembly (Ideal + Seeded Native):**
   - `jFullSalted_productionReadyL`: assembles ALL SIX fields of
     `ProductionReadyL (classifyModelP R) (classifyArithP R) jFullSaltedShieldProtocol (jPublishedLeak R geom) εcTarget εsTarget εsTarget εzkTarget`:
     - `circuit`: discharged outright via `shieldU1_circuitIff`,
     - `complete`: reduced via `jFullSalted_complete_of_nonrefusal` to caller-supplied J8 non-refusal `hNonRef` + opening `hOpen`,
     - `sound`, `binding`: caller-supplied J7 `KnowledgeSound` & `Binding` hypotheses (`hSound`, `hBind`) at `εsTarget`,
     - `zk`, `semantic`: derived via `jFullSalted_zkL_of_causal` from a caller-supplied `W : JCausalFSWitness`
       (not yet instantiated for Profile J; free protocol parameters `opensIn`/`opensOut`/`Salt`/`fam`/`liftH`/`dBase`
       also remain parameters until wired to J's concrete instances).
   - `jFullSalted_ideal_and_seeded_productionReadyL`: simultaneously derives `ProductionReadyL` for ideal
     `jFullSaltedShieldProtocol` (at D63 targets) and for ANY seeded native prover
     `protocolMapCoins jFullSaltedShieldProtocol expand` at `(εcSeeded, εsTarget, εsTarget, jPrivacyBudget ++ Bsamp)`
     from caller-supplied `hNonRefSeeded` and `hSamp : CoinExpanderIndist`.
   - `jFullSalted_seeded_productionReadyL_d63`: upgrades the seeded native `ProductionReadyL` to exact D63 targets
     `(εcTarget, εsTarget, εsTarget, εzkTarget)` given explicit arithmetic bounds `εcSeeded ≤ εcTarget` and
     `∀ q ≤ 2^64, R' ≤ 2^64, Budget.total (jPrivacyBudget ++ Bsamp) ⟨q, R'⟩ ≤ εzkTarget q R'`.
   NOTE: This module provides the conditional assembly combinator; it does NOT yet establish unconditional D63
   `ProductionReadyL` for Profile J while `hSound`, `hBind`, `hNonRef`, `hOpen`, `W`, `hSamp`, and target bounds
   for the deployed seeded expander remain open hypotheses.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.CausalFSCollisionBridge

set_option autoImplicit false
set_option linter.constructorNameAsVariable false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 1024

namespace ZK60.Lib.SegmentRun.JPrivacy.JProductionReadyBridge

open scoped ENNReal BigOperators
open ZK60 ZK60.Circuit ZK60.D76 ZK60.Exec ZK60.HonestShield
open ZK60.J ZK60.ProtocolClassify ZK60.ProtocolClassify.RunShapeP
open ZK60.RunShape ZK60.RunShape.Shield ZK60.RunShape.ShieldU1
open ZK60.Lib ZK60.Lib.SegmentRun ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.NativeWiring
open ZK60.Lib.SegmentRun.JPrivacy
open ZK60.Lib.SegmentRun.Privacy
open ZK60.Lib.SegmentRun.JPrivacy.Leakage
open ZK60.Lib.SegmentRun.JPrivacy.Schedule
open ZK60.Lib.SegmentRun.JPrivacy.TowerView
open ZK60.Lib.SegmentRun.JPrivacy.Level1View
open ZK60.Lib.SegmentRun.JPrivacy.InstalledReceiptLaw
open ZK60.Lib.SegmentRun.JPrivacy.ShieldProtocolBridge
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge
open ZK60.Lib.SegmentRun.JPrivacy.JPointCountingBridge
open ZK60.Lib.SegmentRun.JPrivacy.CausalFSCollisionBridge

/-! ## 1. Lossless `protocolMapCoins` Transfer & `prHC` Monotonicity -/

/-- `KnowledgeSound` depends only on `verify`, `ypub`, `opensIn`, `opensOut` (all coin-independent),
so it transfers across ANY coin expander `expand : Seed → Coins` with ZERO soundness loss. -/
theorem protocolMapCoins_knowledgeSound {Q D Coins Seed : Type}
    [Fintype Q] [DecidableEq Q] [Fintype D] [Nonempty D]
    {M : IntModel} (P : Protocol Q D Coins M) (expand : Seed → Coins) (εs : ℕ → ℝ≥0∞)
    (h : KnowledgeSound M P εs) :
    KnowledgeSound M (protocolMapCoins P expand) εs :=
  h

/-- `Binding` depends only on `opensIn` and `opensOut` (coin-independent), so it transfers across
ANY coin expander `expand : Seed → Coins` with ZERO binding loss. -/
theorem protocolMapCoins_binding {Q D Coins Seed : Type}
    [Fintype Q] [DecidableEq Q] [Fintype D] [Nonempty D]
    {M : IntModel} (P : Protocol Q D Coins M) (expand : Seed → Coins) (εb : ℕ → ℝ≥0∞)
    (h : Binding M P εb) :
    Binding M (protocolMapCoins P expand) εb :=
  h

/-- `LeaksAtMost` depends only on `P.leak` (coin-independent), so it transfers across ANY coin
expander `expand : Seed → Coins` identically. -/
theorem protocolMapCoins_leaksAtMost {Q D Coins Seed L : Type}
    {M : IntModel} (P : Protocol Q D Coins M) (expand : Seed → Coins) {Λ : M.Input → L}
    (h : LeaksAtMost P Λ) :
    LeaksAtMost (protocolMapCoins P expand) Λ :=
  h

/-- Event monotonicity for `Statements.prHC`. -/
theorem prHC_mono {Q D Coins : Type}
    [Fintype Q] [DecidableEq Q] [Fintype D] [Nonempty D]
    [Fintype Coins] [Nonempty Coins] [Inhabited Coins]
    {E₁ E₂ : (Q → D) → Coins → Prop}
    (h : ∀ H c, E₁ H c → E₂ H c) :
    prHC E₁ ≤ prHC E₂ :=
  (PMF.uniformOfFintype ((Q → D) × Coins)).toOuterMeasure.mono (fun p hp => h p.1 p.2 hp)

/-! ## 2. Automatic `Complete` Reduction on `jShieldProtocol` & `jFullSaltedShieldProtocol` -/

/-- **Full successful-release characterization on `jShieldProtocol`**:
for ANY admissible input (`classifySpecP R tok = some v`), if `(P.prove H () tok c).2 = .ok fs`,
then `P.prove H () tok c = (some v, .ok fs)`, `verify` accepts (`= true`), `ypub` equals the
exact public classification output `(classifyModelP R).publicPart ((classifyModelP R).forward () tok)`,
and `fs.length = 28`. -/
theorem jShieldProtocol_prove_snd_ok {Q D Coins Salt Block Θ : Type}
    (R : ClassifyRunPublicP shieldS0)
    (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid)
    (fam : JShieldFamily (Block := Block) (Θ := Θ) R)
    (liftH : (Q → D) → (HIn → Dig))
    (drawsOf : (HIn → Dig) → ℕ → (shieldS0.Tok → ℕ) → Coins → ShieldSample.Draws)
    (opensIn : (Q → D) → Option ℕ → (shieldS0.Tok → ℕ) → Salt → Prop)
    (opensOut : (Q → D) → Option ℕ → Unit → Salt → Prop)
    (H : Q → D) (tok : shieldS0.Tok → ℕ) (c : Coins)
    (v : ℕ) (hv : classifySpecP R tok = some v) (fs : JFrames)
    (hrc : ((jShieldProtocol R hR hWeights hIn hOut fam liftH drawsOf opensIn opensOut).prove
      H () tok c).2 = .ok fs) :
    let P := jShieldProtocol R hR hWeights hIn hOut fam liftH drawsOf opensIn opensOut
    P.prove H () tok c = (some v, .ok fs) ∧
      P.verify H () (some v) (.ok fs) = true ∧
      P.ypub (some v) = (classifyModelP R).publicPart ((classifyModelP R).forward () tok) ∧
      fs.length = segments := by
  have hfst : (jShieldProtocol R hR hWeights hIn hOut fam liftH drawsOf opensIn opensOut).prove H () tok c
      = (some v, .ok fs) := by
    have h1 : ((jShieldProtocol R hR hWeights hIn hOut fam liftH drawsOf opensIn opensOut).prove
        H () tok c).1 = some v := by
      dsimp only [jShieldProtocol]
      split
      · rename_i hnone
        rw [hv] at hnone
        cases hnone
      · rename_i v' hv'
        rw [hv] at hv'
        exact congrArg some (Option.some.inj hv'.symm)
    exact Prod.ext h1 hrc
  obtain ⟨hver, hlen, _⟩ :=
    jShieldProtocol_prove_ok_verifies R hR hWeights hIn hOut fam liftH drawsOf opensIn opensOut
      H tok c v fs hfst
  have hypub :
      (jShieldProtocol R hR hWeights hIn hOut fam liftH drawsOf opensIn opensOut).ypub (some v) =
        (classifyModelP R).publicPart ((classifyModelP R).forward () tok) := by
    change (some v).getD 0 = (classifySpecP R tok).getD 0
    rw [hv]
  exact ⟨hfst, hver, hypub, hlen⟩

/-- **Automatic `Complete` reduction on `jShieldProtocol`**:
discharges `Complete (classifyModelP R) (jShieldProtocol ...) εc` directly from:
1. J8 non-refusal probability `1 - εc ≤ prHC (fun H c => (P.prove H () x c).2.isOk)`, and
2. Honest commitment openings whenever `prove` succeeds (`.2.isOk = true`).
Verification (`verify = true`) and public verdict equality (`ypub = publicPart (forward () x)`)
are discharged automatically by `jShieldProtocol_prove_snd_ok`! -/
theorem jShieldProtocol_complete_of_nonrefusal {Q D Coins Salt Block Θ : Type}
    [Fintype Q] [DecidableEq Q] [Fintype D] [Nonempty D]
    [Fintype Coins] [Nonempty Coins] [Inhabited Coins]
    (R : ClassifyRunPublicP shieldS0)
    (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid)
    (fam : JShieldFamily (Block := Block) (Θ := Θ) R)
    (liftH : (Q → D) → (HIn → Dig))
    (drawsOf : (HIn → Dig) → ℕ → (shieldS0.Tok → ℕ) → Coins → ShieldSample.Draws)
    (opensIn : (Q → D) → Option ℕ → (shieldS0.Tok → ℕ) → Salt → Prop)
    (opensOut : (Q → D) → Option ℕ → Unit → Salt → Prop)
    (εc : ℝ≥0∞)
    (hNonRef : ∀ x, (classifyModelP R).admissible x →
      1 - εc ≤ prHC (fun (H : Q → D) (c : Coins) =>
        ((jShieldProtocol R hR hWeights hIn hOut fam liftH drawsOf opensIn opensOut).prove
          H () x c).2.isOk = true))
    (hOpen : ∀ x, (classifyModelP R).admissible x → ∀ (H : Q → D) (c : Coins),
      let sr := (jShieldProtocol R hR hWeights hIn hOut fam liftH drawsOf opensIn opensOut).prove H () x c
      sr.2.isOk = true →
        (∃ r, opensIn H sr.1 x r) ∧ (∃ r, opensOut H sr.1 () r)) :
    Complete (classifyModelP R)
      (jShieldProtocol R hR hWeights hIn hOut fam liftH drawsOf opensIn opensOut) εc := by
  intro W x hadm
  cases W
  have ⟨v, hv⟩ := hadm
  refine (hNonRef x hadm).trans (prHC_mono fun H c hok => ?_)
  let P := jShieldProtocol R hR hWeights hIn hOut fam liftH drawsOf opensIn opensOut
  cases hrc : (P.prove H () x c).2 with
  | error e =>
    change (P.prove H () x c).2.isOk = true at hok
    rw [hrc] at hok
    cases hok
  | ok fs =>
    obtain ⟨hpair, hver, hypub, _⟩ :=
      jShieldProtocol_prove_snd_ok R hR hWeights hIn hOut fam liftH drawsOf opensIn opensOut
        H x c v hv fs hrc
    obtain ⟨hoIn, hoOut⟩ := hOpen x hadm H c hok
    dsimp only
    rw [hpair] at hoIn hoOut ⊢
    exact ⟨hver, hypub, hoIn, hoOut⟩

/-- Specialization of `jShieldProtocol_complete_of_nonrefusal` to `jFullSaltedShieldProtocol`. -/
theorem jFullSalted_complete_of_nonrefusal {Q D Salt Block Θ : Type}
    [Fintype Q] [DecidableEq Q] [Fintype D] [Nonempty D]
    (R : ClassifyRunPublicP shieldS0)
    (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid)
    (fam : JShieldFamily (Block := Block) (Θ := Θ) R)
    (liftH : (Q → D) → (HIn → Dig))
    (dBase : ShieldSample.Draws)
    (rJ : JJointFirstRung) (tJ : JJointTailChain)
    (rB : Fin blocks → JBlkFirstRung) (tB : Fin blocks → JBlkTailChain)
    (opensIn : (Q → D) → Option ℕ → (shieldS0.Tok → ℕ) → Salt → Prop)
    (opensOut : (Q → D) → Option ℕ → Unit → Salt → Prop)
    (εc : ℝ≥0∞)
    (hNonRef : ∀ x, (classifyModelP R).admissible x →
      1 - εc ≤ prHC (fun (H : Q → D) (cs : JFullSaltedCoins rJ tJ rB tB) =>
        ((jFullSaltedShieldProtocol R hR hWeights hIn hOut fam liftH dBase rJ tJ rB tB
          opensIn opensOut).prove H () x cs).2.isOk = true))
    (hOpen : ∀ x, (classifyModelP R).admissible x →
      ∀ (H : Q → D) (cs : JFullSaltedCoins rJ tJ rB tB),
      let sr := (jFullSaltedShieldProtocol R hR hWeights hIn hOut fam liftH dBase rJ tJ rB tB
        opensIn opensOut).prove H () x cs
      sr.2.isOk = true →
        (∃ r, opensIn H sr.1 x r) ∧ (∃ r, opensOut H sr.1 () r)) :
    Complete (classifyModelP R)
      (jFullSaltedShieldProtocol R hR hWeights hIn hOut fam liftH dBase rJ tJ rB tB opensIn opensOut) εc :=
  jShieldProtocol_complete_of_nonrefusal R hR hWeights hIn hOut fam liftH
    (fun _ _ _ cs => jInstallFullSaltedDraws dBase cs) opensIn opensOut εc hNonRef hOpen

/-- Specialization of `Complete` reduction to ANY seeded native prover
`protocolMapCoins jFullSaltedShieldProtocol expand`. -/
theorem jFullSalted_seeded_complete_of_nonrefusal {Q D NativeCoins Salt Block Θ : Type}
    [Fintype Q] [DecidableEq Q] [Fintype D] [Nonempty D]
    [Fintype NativeCoins] [Nonempty NativeCoins] [Inhabited NativeCoins]
    (R : ClassifyRunPublicP shieldS0)
    (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid)
    (fam : JShieldFamily (Block := Block) (Θ := Θ) R)
    (liftH : (Q → D) → (HIn → Dig))
    (dBase : ShieldSample.Draws)
    (rJ : JJointFirstRung) (tJ : JJointTailChain)
    (rB : Fin blocks → JBlkFirstRung) (tB : Fin blocks → JBlkTailChain)
    (opensIn : (Q → D) → Option ℕ → (shieldS0.Tok → ℕ) → Salt → Prop)
    (opensOut : (Q → D) → Option ℕ → Unit → Salt → Prop)
    (expand : NativeCoins → JFullSaltedCoins rJ tJ rB tB)
    (εc : ℝ≥0∞)
    (hNonRef : ∀ x, (classifyModelP R).admissible x →
      1 - εc ≤ prHC (fun (H : Q → D) (s : NativeCoins) =>
        ((protocolMapCoins
          (jFullSaltedShieldProtocol R hR hWeights hIn hOut fam liftH dBase rJ tJ rB tB opensIn opensOut)
          expand).prove H () x s).2.isOk = true))
    (hOpen : ∀ x, (classifyModelP R).admissible x →
      ∀ (H : Q → D) (s : NativeCoins),
      let sr := (protocolMapCoins
        (jFullSaltedShieldProtocol R hR hWeights hIn hOut fam liftH dBase rJ tJ rB tB opensIn opensOut)
        expand).prove H () x s
      sr.2.isOk = true →
        (∃ r, opensIn H sr.1 x r) ∧ (∃ r, opensOut H sr.1 () r)) :
    Complete (classifyModelP R)
      (protocolMapCoins
        (jFullSaltedShieldProtocol R hR hWeights hIn hOut fam liftH dBase rJ tJ rB tB opensIn opensOut)
        expand) εc :=
  jShieldProtocol_complete_of_nonrefusal R hR hWeights hIn hOut fam liftH
    (fun _ _ _ s => jInstallFullSaltedDraws dBase (expand s)) opensIn opensOut εc hNonRef hOpen

/-! ## 3. Canonical End-to-End Profile J `ProductionReadyL` Assembly (Ideal & Seeded) -/

/-- **Conditional Ideal Profile J `ProductionReadyL` Assembly Theorem**:
assembles ALL SIX fields of `ProductionReadyL` for `jFullSaltedShieldProtocol` at D63 targets
`(εcTarget, εsTarget, εsTarget, εzkTarget)` over `jPublishedLeak R geom`:
- `circuit`: discharged outright via `shieldU1_circuitIff`,
- `complete`: reduced via `jFullSalted_complete_of_nonrefusal` to caller-supplied `hNonRef` + `hOpen`,
- `sound` & `binding`: caller-supplied J7 `KnowledgeSound` & `Binding` at `εsTarget`,
- `zk` & `semantic`: derived from caller-supplied `W : JCausalFSWitness` (still open for Profile J;
  free parameters `opensIn`/`opensOut`/`Salt`/`fam`/`liftH`/`dBase` are explicit inputs). -/
theorem jFullSalted_productionReadyL {Q Salt Block Θ : Type}
    [DecidableEq Q] [Fintype Q]
    (R : ClassifyRunPublicP shieldS0) (geom : JChunkGeom)
    (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid)
    (fam : JShieldFamily (Block := Block) (Θ := Θ) R)
    (liftH : (Q → Dig) → (HIn → Dig))
    (dBase : ShieldSample.Draws)
    (rJ : JJointFirstRung) (tJ : JJointTailChain)
    (rB : Fin blocks → JBlkFirstRung) (tB : Fin blocks → JBlkTailChain)
    (opensIn : (Q → Dig) → Option ℕ → (shieldS0.Tok → ℕ) → Salt → Prop)
    (opensOut : (Q → Dig) → Option ℕ → Unit → Salt → Prop)
    (hNonRef : ∀ x, (classifyModelP R).admissible x →
      1 - εcTarget ≤ prHC (fun (H : Q → Dig) (cs : JFullSaltedCoins rJ tJ rB tB) =>
        ((jFullSaltedShieldProtocol R hR hWeights hIn hOut fam liftH dBase rJ tJ rB tB
          opensIn opensOut).prove H () x cs).2.isOk = true))
    (hOpen : ∀ x, (classifyModelP R).admissible x →
      ∀ (H : Q → Dig) (cs : JFullSaltedCoins rJ tJ rB tB),
      let sr := (jFullSaltedShieldProtocol R hR hWeights hIn hOut fam liftH dBase rJ tJ rB tB
        opensIn opensOut).prove H () x cs
      sr.2.isOk = true →
        (∃ r, opensIn H sr.1 x r) ∧ (∃ r, opensOut H sr.1 () r))
    (hSound : KnowledgeSound (classifyModelP R)
      (jFullSaltedShieldProtocol R hR hWeights hIn hOut fam liftH dBase rJ tJ rB tB opensIn opensOut)
      εsTarget)
    (hBind : Binding (classifyModelP R)
      (jFullSaltedShieldProtocol R hR hWeights hIn hOut fam liftH dBase rJ tJ rB tB opensIn opensOut)
      εsTarget)
    (W : JCausalFSWitness R hR hWeights hIn hOut fam liftH dBase rJ tJ rB tB opensIn opensOut) :
    ProductionReadyL (classifyModelP R) (classifyArithP R)
      (jFullSaltedShieldProtocol R hR hWeights hIn hOut fam liftH dBase rJ tJ rB tB opensIn opensOut)
      (jPublishedLeak R geom) εcTarget εsTarget εsTarget εzkTarget := by
  have hpriv :=
    jVerdictNativeFS_zkL_and_sem_d63 R geom
      (jFullSaltedShieldProtocol R hR hWeights hIn hOut fam liftH dBase rJ tJ rB tB opensIn opensOut)
      (jFullSaltedShieldProtocol_leaksAtMost R hR hWeights hIn hOut fam liftH dBase rJ tJ rB tB opensIn opensOut)
      (jVerdictWitness_of_classified R hR hWeights hIn hOut fam liftH dBase rJ tJ rB tB opensIn opensOut
        (jClassifiedWitness_of_causal R hR hWeights hIn hOut fam liftH dBase rJ tJ rB tB opensIn opensOut W))
  exact
    { circuit := shieldU1_circuitIff R hR hIn hOut hWeights
      complete := jFullSalted_complete_of_nonrefusal R hR hWeights hIn hOut fam liftH dBase
        rJ tJ rB tB opensIn opensOut εcTarget hNonRef hOpen
      sound := hSound
      binding := hBind
      zk := hpriv.1
      semantic := hpriv.2 }

/-- **End-to-end Ideal + Seeded Native Profile J `ProductionReadyL` Assembly Theorem**:
simultaneously constructs `ProductionReadyL` for:
1. Ideal `jFullSaltedShieldProtocol` at `(εcTarget, εsTarget, εsTarget, εzkTarget)`, AND
2. Any seeded native prover `protocolMapCoins jFullSaltedShieldProtocol expand` at
   `(εcSeeded, εsTarget, εsTarget, fun q R' => Budget.total (jPrivacyBudget ++ Bsamp) ⟨q, R'⟩)`
   with lossless transfer of J7 `KnowledgeSound` & `Binding` and explicit `CoinExpanderIndist`
   privacy transfer! -/
theorem jFullSalted_ideal_and_seeded_productionReadyL {Q NativeCoins Salt Block Θ : Type}
    [DecidableEq Q] [Fintype Q]
    [Fintype NativeCoins] [Nonempty NativeCoins] [Inhabited NativeCoins]
    (R : ClassifyRunPublicP shieldS0) (geom : JChunkGeom)
    (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid)
    (fam : JShieldFamily (Block := Block) (Θ := Θ) R)
    (liftH : (Q → Dig) → (HIn → Dig))
    (dBase : ShieldSample.Draws)
    (rJ : JJointFirstRung) (tJ : JJointTailChain)
    (rB : Fin blocks → JBlkFirstRung) (tB : Fin blocks → JBlkTailChain)
    (opensIn : (Q → Dig) → Option ℕ → (shieldS0.Tok → ℕ) → Salt → Prop)
    (opensOut : (Q → Dig) → Option ℕ → Unit → Salt → Prop)
    (expand : NativeCoins → JFullSaltedCoins rJ tJ rB tB)
    (εcSeeded : ℝ≥0∞) (Bsamp : PrivacyBudget)
    (hNonRefIdeal : ∀ x, (classifyModelP R).admissible x →
      1 - εcTarget ≤ prHC (fun (H : Q → Dig) (cs : JFullSaltedCoins rJ tJ rB tB) =>
        ((jFullSaltedShieldProtocol R hR hWeights hIn hOut fam liftH dBase rJ tJ rB tB
          opensIn opensOut).prove H () x cs).2.isOk = true))
    (hNonRefSeeded : ∀ x, (classifyModelP R).admissible x →
      1 - εcSeeded ≤ prHC (fun (H : Q → Dig) (s : NativeCoins) =>
        ((protocolMapCoins
          (jFullSaltedShieldProtocol R hR hWeights hIn hOut fam liftH dBase rJ tJ rB tB opensIn opensOut)
          expand).prove H () x s).2.isOk = true))
    (hOpen : ∀ x, (classifyModelP R).admissible x →
      ∀ (H : Q → Dig) (cs : JFullSaltedCoins rJ tJ rB tB),
      let sr := (jFullSaltedShieldProtocol R hR hWeights hIn hOut fam liftH dBase rJ tJ rB tB
        opensIn opensOut).prove H () x cs
      sr.2.isOk = true →
        (∃ r, opensIn H sr.1 x r) ∧ (∃ r, opensOut H sr.1 () r))
    (hSound : KnowledgeSound (classifyModelP R)
      (jFullSaltedShieldProtocol R hR hWeights hIn hOut fam liftH dBase rJ tJ rB tB opensIn opensOut)
      εsTarget)
    (hBind : Binding (classifyModelP R)
      (jFullSaltedShieldProtocol R hR hWeights hIn hOut fam liftH dBase rJ tJ rB tB opensIn opensOut)
      εsTarget)
    (W : JCausalFSWitness R hR hWeights hIn hOut fam liftH dBase rJ tJ rB tB opensIn opensOut)
    (hSamp : CoinExpanderIndist
      (jFullSaltedShieldProtocol R hR hWeights hIn hOut fam liftH dBase rJ tJ rB tB opensIn opensOut)
      expand (fun q R' => Budget.total Bsamp ⟨q, R'⟩)) :
    let P := jFullSaltedShieldProtocol R hR hWeights hIn hOut fam liftH dBase rJ tJ rB tB opensIn opensOut
    ProductionReadyL (classifyModelP R) (classifyArithP R) P
        (jPublishedLeak R geom) εcTarget εsTarget εsTarget εzkTarget ∧
      ProductionReadyL (classifyModelP R) (classifyArithP R) (protocolMapCoins P expand)
        (jPublishedLeak R geom) εcSeeded εsTarget εsTarget
        (fun q R' => Budget.total (jPrivacyBudget ++ Bsamp) ⟨q, R'⟩) := by
  have hboth :=
    jFullSalted_zkL_of_causal R geom hR hWeights hIn hOut fam liftH dBase rJ tJ rB tB
      opensIn opensOut W expand Bsamp hSamp
  refine ⟨?_, ?_⟩
  · exact
      { circuit := shieldU1_circuitIff R hR hIn hOut hWeights
        complete := jFullSalted_complete_of_nonrefusal R hR hWeights hIn hOut fam liftH dBase
          rJ tJ rB tB opensIn opensOut εcTarget hNonRefIdeal hOpen
        sound := hSound
        binding := hBind
        zk := hboth.1.1
        semantic := hboth.1.2 }
  · exact
      { circuit := shieldU1_circuitIff R hR hIn hOut hWeights
        complete := jFullSalted_seeded_complete_of_nonrefusal R hR hWeights hIn hOut fam liftH dBase
          rJ tJ rB tB opensIn opensOut expand εcSeeded hNonRefSeeded
          (fun x hadm H s hok => hOpen x hadm H (expand s) hok)
        sound := protocolMapCoins_knowledgeSound _ expand εsTarget hSound
        binding := protocolMapCoins_binding _ expand εsTarget hBind
        zk := hboth.2.1
        semantic := hboth.2.2 }

/-- **Seeded Native `ProductionReadyL` Target-Bound Upgrade**:
upgrades `protocolMapCoins jFullSaltedShieldProtocol expand` from `(εcSeeded, jPrivacyBudget ++ Bsamp)`
to the exact D63 targets `(εcTarget, εsTarget, εsTarget, εzkTarget)` given explicit arithmetic bounds
`hεc : εcSeeded ≤ εcTarget` and `hεzk : ∀ q ≤ 2^64, R' ≤ 2^64, Budget.total (jPrivacyBudget ++ Bsamp) ⟨q, R'⟩ ≤ εzkTarget q R'`. -/
theorem jFullSalted_seeded_productionReadyL_d63 {Q NativeCoins Salt Block Θ : Type}
    [DecidableEq Q] [Fintype Q]
    [Fintype NativeCoins] [Nonempty NativeCoins] [Inhabited NativeCoins]
    (R : ClassifyRunPublicP shieldS0) (geom : JChunkGeom)
    (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid)
    (fam : JShieldFamily (Block := Block) (Θ := Θ) R)
    (liftH : (Q → Dig) → (HIn → Dig))
    (dBase : ShieldSample.Draws)
    (rJ : JJointFirstRung) (tJ : JJointTailChain)
    (rB : Fin blocks → JBlkFirstRung) (tB : Fin blocks → JBlkTailChain)
    (opensIn : (Q → Dig) → Option ℕ → (shieldS0.Tok → ℕ) → Salt → Prop)
    (opensOut : (Q → Dig) → Option ℕ → Unit → Salt → Prop)
    (expand : NativeCoins → JFullSaltedCoins rJ tJ rB tB)
    (εcSeeded : ℝ≥0∞) (Bsamp : PrivacyBudget)
    (hNonRefSeeded : ∀ x, (classifyModelP R).admissible x →
      1 - εcSeeded ≤ prHC (fun (H : Q → Dig) (s : NativeCoins) =>
        ((protocolMapCoins
          (jFullSaltedShieldProtocol R hR hWeights hIn hOut fam liftH dBase rJ tJ rB tB opensIn opensOut)
          expand).prove H () x s).2.isOk = true))
    (hOpen : ∀ x, (classifyModelP R).admissible x →
      ∀ (H : Q → Dig) (cs : JFullSaltedCoins rJ tJ rB tB),
      let sr := (jFullSaltedShieldProtocol R hR hWeights hIn hOut fam liftH dBase rJ tJ rB tB
        opensIn opensOut).prove H () x cs
      sr.2.isOk = true →
        (∃ r, opensIn H sr.1 x r) ∧ (∃ r, opensOut H sr.1 () r))
    (hSound : KnowledgeSound (classifyModelP R)
      (jFullSaltedShieldProtocol R hR hWeights hIn hOut fam liftH dBase rJ tJ rB tB opensIn opensOut)
      εsTarget)
    (hBind : Binding (classifyModelP R)
      (jFullSaltedShieldProtocol R hR hWeights hIn hOut fam liftH dBase rJ tJ rB tB opensIn opensOut)
      εsTarget)
    (W : JCausalFSWitness R hR hWeights hIn hOut fam liftH dBase rJ tJ rB tB opensIn opensOut)
    (hSamp : CoinExpanderIndist
      (jFullSaltedShieldProtocol R hR hWeights hIn hOut fam liftH dBase rJ tJ rB tB opensIn opensOut)
      expand (fun q R' => Budget.total Bsamp ⟨q, R'⟩))
    (hεc : εcSeeded ≤ εcTarget)
    (hεzk : ∀ q R', q ≤ 2 ^ 64 → R' ≤ 2 ^ 64 →
      Budget.total (jPrivacyBudget ++ Bsamp) ⟨q, R'⟩ ≤ εzkTarget q R') :
    let P := jFullSaltedShieldProtocol R hR hWeights hIn hOut fam liftH dBase rJ tJ rB tB opensIn opensOut
    ProductionReadyL (classifyModelP R) (classifyArithP R) (protocolMapCoins P expand)
      (jPublishedLeak R geom) εcTarget εsTarget εsTarget εzkTarget := by
  have hboth :=
    jFullSalted_zkL_of_causal R geom hR hWeights hIn hOut fam liftH dBase rJ tJ rB tB
      opensIn opensOut W expand Bsamp hSamp
  have hzk : ZeroKnowledgeL (classifyModelP R)
      (protocolMapCoins
        (jFullSaltedShieldProtocol R hR hWeights hIn hOut fam liftH dBase rJ tJ rB tB opensIn opensOut)
        expand) (jPublishedLeak R geom) εzkTarget := by
    obtain ⟨S, hS⟩ := hboth.2.1
    refine ⟨S, fun W' q R' Dist hq hR' hW => ?_⟩
    obtain ⟨h1, h2⟩ := hS W' q R' Dist hq hR' hW
    exact ⟨h1.trans (add_le_add le_rfl (hεzk q R' hq hR')),
           h2.trans (add_le_add le_rfl (hεzk q R' hq hR'))⟩
  have hsem : SemanticHidingL (classifyModelP R)
      (protocolMapCoins
        (jFullSaltedShieldProtocol R hR hWeights hIn hOut fam liftH dBase rJ tJ rB tB opensIn opensOut)
        expand) (jPublishedLeak R geom) (fun q => εzkTarget q 1) := by
    intro W' μ β g q A hq hA
    exact (hboth.2.2 W' μ β g q A hq hA).trans
      (add_le_add le_rfl (hεzk q 1 hq (by decide)))
  exact
    { circuit := shieldU1_circuitIff R hR hIn hOut hWeights
      complete := jFullSalted_seeded_complete_of_nonrefusal R hR hWeights hIn hOut fam liftH dBase
        rJ tJ rB tB opensIn opensOut expand εcTarget
        (fun x hadm => (tsub_le_tsub_left hεc 1).trans (hNonRefSeeded x hadm))
        (fun x hadm H s hok => hOpen x hadm H (expand s) hok)
      sound := protocolMapCoins_knowledgeSound _ expand εsTarget hSound
      binding := protocolMapCoins_binding _ expand εsTarget hBind
      zk := hzk
      semantic := hsem }

/-! ## 4. Discriminating Negative Control & Owned D103 Non-Vacuity Witness -/

/-- **Discriminating negative control**: on any inadmissible input (`classifySpecP R tok = none`),
`jFullSaltedShieldProtocol.prove` refuses with `(none, .error ())` and `verify` returns `false`,
whereas successful release on admissible inputs returns `.ok fs` with `verify = true`. -/
theorem jFullSalted_inadmissible_refuses {Q D Salt Block Θ : Type}
    (R : ClassifyRunPublicP shieldS0)
    (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid)
    (fam : JShieldFamily (Block := Block) (Θ := Θ) R)
    (liftH : (Q → D) → (HIn → Dig))
    (dBase : ShieldSample.Draws)
    (rJ : JJointFirstRung) (tJ : JJointTailChain)
    (rB : Fin blocks → JBlkFirstRung) (tB : Fin blocks → JBlkTailChain)
    (opensIn : (Q → D) → Option ℕ → (shieldS0.Tok → ℕ) → Salt → Prop)
    (opensOut : (Q → D) → Option ℕ → Unit → Salt → Prop)
    (H : Q → D) (tok : shieldS0.Tok → ℕ) (cs : JFullSaltedCoins rJ tJ rB tB)
    (hnone : classifySpecP R tok = none) :
    let P := jFullSaltedShieldProtocol R hR hWeights hIn hOut fam liftH dBase rJ tJ rB tB opensIn opensOut
    P.prove H () tok cs = (none, .error ()) ∧
      P.verify H () (P.prove H () tok cs).1 (P.prove H () tok cs).2 = false :=
  jShieldProtocol_prove_inadmissible R hR hWeights hIn hOut fam liftH
    (fun _ _ _ cs => jInstallFullSaltedDraws dBase cs) opensIn opensOut H tok cs hnone

private def toyModel : IntModel where
  Weights := Unit
  Input := Unit
  Output := Unit
  PubOut := Unit
  HidOut := Unit
  admissible _ := True
  forward _ _ := ()
  publicPart _ := ()
  hiddenPart _ := ()

private def toyProto : Protocol (Fin 1) (Fin 1) (Fin 2) toyModel where
  Stmt := Bool
  Receipt := Bool
  Salt := Unit
  Leak := Unit
  leak _ := ()
  ypub _ := ()
  opensIn _ _ _ _ := True
  opensOut _ _ _ _ := True
  prove _ _ _ c := (c.val = 0, c.val = 0)
  verify _ _ st rc := st && rc

private theorem toyProto_sound : KnowledgeSound toyModel toyProto (fun _ => 0) := by
  refine ⟨fun _ _ _ => ((), (), ()), ?_⟩
  intro _ _ _ _
  simp [prH, toyModel, toyProto]

private theorem toyProto_bind : Binding toyModel toyProto (fun _ => 0) := by
  constructor
  · intro _ A _
    have h0 : {H : Fin 1 → Fin 1 |
        let o := A.run H
        o.2.1 ≠ o.2.2.2.1 ∧ toyProto.opensIn H o.1 o.2.1 o.2.2.1 ∧ toyProto.opensIn H o.1 o.2.2.2.1 o.2.2.2.2} = ∅ := by
      ext H
      simp [toyModel]
    simp only [prH, h0]
    simp
  · intro _ A _
    have h0 : {H : Fin 1 → Fin 1 |
        let o := A.run H
        o.2.1 ≠ o.2.2.2.1 ∧ toyProto.opensOut H o.1 o.2.1 o.2.2.1 ∧ toyProto.opensOut H o.1 o.2.2.2.1 o.2.2.2.2} = ∅ := by
      ext H
      simp [toyModel]
    simp only [prH, h0]
    simp

/-- Sanity check: for an empty sampler overhead `Bsamp = []` (exact ideal distribution),
`Budget.total (jPrivacyBudget ++ [])` is strictly within `εzkTarget` on the full D63 query/run
domain `q ≤ 2^64, R ≤ 2^64`, confirming `jFullSalted_seeded_productionReadyL_d63`'s `hεzk`
hypothesis is non-vacuous. -/
theorem jPrivacyBudget_nil_le_epszkTarget (q R : ℕ) (_hq : q ≤ 2 ^ 64) (hR : R ≤ 2 ^ 64) :
    Budget.total (jPrivacyBudget ++ []) ⟨q, R⟩ ≤ εzkTarget q R := by
  simpa [d63Budget_total_eq] using jPrivacyBudget_le_d63 q R hR

noncomputable def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Bool
  premises accepted := accepted = true
  honestAccepts accepted :=
    KnowledgeSound toyModel (protocolMapCoins toyProto (fun _ : Fin 1 => (⟨0, by decide⟩ : Fin 2))) (fun _ => 0) ∧
    Binding toyModel (protocolMapCoins toyProto (fun _ : Fin 1 => (⟨0, by decide⟩ : Fin 2))) (fun _ => 0) ∧
    (toyProto.verify (fun _ => ⟨0, by decide⟩) () accepted accepted = true) ∧
    (toyProto.verify (fun _ => ⟨0, by decide⟩) () false false = false)

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨true, rfl,
    ⟨protocolMapCoins_knowledgeSound toyProto _ (fun _ => 0) toyProto_sound,
     protocolMapCoins_binding toyProto _ (fun _ => 0) toyProto_bind,
     rfl, rfl⟩⟩

end ZK60.Lib.SegmentRun.JPrivacy.JProductionReadyBridge
