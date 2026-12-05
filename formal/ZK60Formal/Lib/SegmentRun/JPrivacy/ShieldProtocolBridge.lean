/-
D102 Step 7 — J9 Milestone 10: Verdict-Conditioned `JVerdictNativeFSWitness` &
Concrete `ZK60.Protocol` Wrapping `ShieldSample.receiptFromAdmissible`.

Closes two architectural bridges between J9's two-level privacy stack and Sol's concrete
admissible-input release path (`JHonest.ShieldSample.receiptFromAdmissible`):

1. **Stand-in verdict preservation (`standin_classifySpecP_eq`):**
   Proves that for ANY `P : Protocol Q D Coins (classifyModelP R)` whose declared leakage
   exposes the served bit `(classifySpecP R x).isSome` (including both `classifyLeakP R`
   and `jPublishedLeak R geom`), `ZKW16.standin` preserves the EXACT classification result:
   `classifySpecP R (standin P wt (publicPart (forward wt x), P.leak x)) = classifySpecP R x`.

2. **Verdict-conditioned two-level FS witness (`JVerdictNativeFSWitness`):**
   Upgrades `NativeScheduleBridge.JNativeFSWitness` so that `(D1, D2, build)` condition on
   the public verdict `verdict : ℕ` (over `AdmissibleFor R verdict := { x // classifySpecP R x = some verdict }`)
   while inadmissible inputs (`classifySpecP R x = none`) share a common input-independent
   output. This eliminates the verdict-blind over-requirement of `JNativeFSWitness` (so real
   verdict-emitting protocols satisfy `hdecomp_some` without hiding their public verdict) while
   still deriving `jVerdictNativeFS_hHV`, `jVerdictNativeFS_zeroKnowledge`,
   `jVerdictNativeFS_zkL_and_sem_d63` (D63 `ZeroKnowledgeL` + `SemanticHidingL` at `εzkTarget`),
   and `jVerdictNativeFS_ideal_and_seeded` (explicit `CoinExpanderIndist` transfer) with ZERO
   open `hL1`/`hL2`/`hHV`/`hzk` hypotheses.

3. **Concrete `ZK60.Protocol` wrapping `ShieldSample.receiptFromAdmissible` (`jShieldProtocol`):**
   Packages a verdict-indexed family `JShieldFamily R` of `NativeWiring.ShieldInstance`s into
   a genuine `ZK60.Protocol Q D Coins (classifyModelP R)` whose `prove` runs
   `ShieldSample.receiptFromAdmissible` on admissible inputs (emitting `(none, .error ())` on
   inadmissible inputs) and whose `verify` runs `WireVerify.verifyReceipt`:
   - `jShieldProtocol_leaksAtMost`: `LeaksAtMost (jShieldProtocol ...) (classifyLeakP R)` (zero premises).
   - `jShieldProtocol_prove_ok_verifies`: every `.ok fs` output from `prove` passes `verify = true`
     with `fs.length = 28` (`ShieldSample.receiptFromAdmissible_accepts`).
   - `jShieldProtocol_zkL_and_sem_d63` & `jShieldProtocol_ideal_and_seeded`: direct D63 privacy
     and seeded coin-expander transfer on `jShieldProtocol` from `JVerdictNativeFSWitness`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.ShieldSampleBridge

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 1024

namespace ZK60.Lib.SegmentRun.JPrivacy.ShieldProtocolBridge

open scoped ENNReal BigOperators
open ZK60 ZK60.Block ZK60.Circuit ZK60.D76 ZK60.Exec ZK60.HonestShield
open ZK60.J ZK60.ProtocolClassify ZK60.ProtocolClassify.RunShapeP
open ZK60.RunShape ZK60.RunShape.Shield ZK60.RunShape.ShieldU1
open ZK60.ZKW16 (FSModel standin standin_spec zkStep zk_within_target_of_shape)
open ZK60.Lib ZK60.Lib.SegmentRun ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.WireVerify
open ZK60.Lib.SegmentRun.JPrivacy
open ZK60.Lib.SegmentRun.Privacy
open ZK60.Lib.SegmentRun.JPrivacy.Leakage
open ZK60.Lib.SegmentRun.JPrivacy.Schedule
open ZK60.Lib.SegmentRun.JPrivacy.TowerView
open ZK60.Lib.SegmentRun.JPrivacy.Level1View
open ZK60.Lib.SegmentRun.JPrivacy.NativeSourceAndTrace
open ZK60.Lib.SegmentRun.JPrivacy.SamplerBoundary
open ZK60.Lib.SegmentRun.JPrivacy.NativeScheduleBridge
open ZK60.Lib.SegmentRun.JPrivacy.InstalledReceiptLaw
open ZK60.Lib.SegmentRun.JPrivacy.ShieldReleaseBridge
open ZK60.Lib.SegmentRun.JPrivacy.ShieldSampleBridge

/-! ## 1. Exact Stand-In Verdict Preservation -/

/-- Inputs of `classifyModelP R` that evaluate to a specific public verdict `verdict : ℕ`. -/
abbrev AdmissibleFor {S : BlockShape} (R : ClassifyRunPublicP S) (verdict : ℕ) :=
  { x : S.Tok → ℕ // classifySpecP R x = some verdict }

/-- Any `Protocol` on `classifyModelP R` whose leakage determines the served bit
`(classifySpecP R x).isSome` has `ZKW16.standin` preserving the EXACT `classifySpecP R` value
(both inadmissibility `none` and the exact verdict `some b`). -/
theorem standin_classifySpecP_eq {S : BlockShape} {Q D Coins : Type}
    (R : ClassifyRunPublicP S) (P : Protocol Q D Coins (classifyModelP R))
    (hserved : ∀ a b, P.leak a = P.leak b → (classifySpecP R a).isSome = (classifySpecP R b).isSome)
    (wt : (classifyModelP R).Weights) (x : S.Tok → ℕ) :
    classifySpecP R
      (standin P wt ((classifyModelP R).publicPart ((classifyModelP R).forward wt x), P.leak x)) =
      classifySpecP R x := by
  have hspec := standin_spec P wt x
  have hpub :
      (classifySpecP R
        (standin P wt ((classifyModelP R).publicPart ((classifyModelP R).forward wt x), P.leak x))).getD 0 =
        (classifySpecP R x).getD 0 := congrArg Prod.fst hspec
  have his :
      (classifySpecP R
        (standin P wt ((classifyModelP R).publicPart ((classifyModelP R).forward wt x), P.leak x))).isSome =
        (classifySpecP R x).isSome := hserved _ _ (congrArg Prod.snd hspec)
  cases hx : classifySpecP R x with
  | none =>
    cases hs : classifySpecP R
        (standin P wt ((classifyModelP R).publicPart ((classifyModelP R).forward wt x), P.leak x)) with
    | none => rfl
    | some b =>
      rw [hx, hs] at his
      cases his
  | some b =>
    cases hs : classifySpecP R
        (standin P wt ((classifyModelP R).publicPart ((classifyModelP R).forward wt x), P.leak x)) with
    | none =>
      rw [hx, hs] at his
      cases his
    | some b' =>
      rw [hx, hs] at hpub
      simp only [Option.getD_some] at hpub
      exact congrArg some hpub

/-- Specialization of `standin_classifySpecP_eq` when `P.leak = classifyLeakP R`. -/
theorem standin_classifySpecP_eq_of_classifyLeakP {S : BlockShape} {Q D Coins : Type}
    (R : ClassifyRunPublicP S) (P : Protocol Q D Coins (classifyModelP R))
    (hL : P.Leak = (ℕ × ℕ × ℕ × Bool))
    (hleak : ∀ x, hL ▸ P.leak x = classifyLeakP R x)
    (wt : (classifyModelP R).Weights) (x : S.Tok → ℕ) :
    classifySpecP R
      (standin P wt ((classifyModelP R).publicPart ((classifyModelP R).forward wt x), P.leak x)) =
      classifySpecP R x := by
  apply standin_classifySpecP_eq R P _ wt x
  intro a b hab
  have h1 : classifyLeakP R a = classifyLeakP R b := by
    rw [← hleak a, ← hleak b, hab]
  exact congrArg (fun t => t.2.2.2) h1

/-- Specialization of `standin_classifySpecP_eq` when `P.leak` determines `jPublishedLeak R geom`. -/
theorem standin_classifySpecP_eq_of_jPublishedLeak {S : BlockShape} {Q D Coins : Type}
    (R : ClassifyRunPublicP S) (geom : JChunkGeom)
    (P : Protocol Q D Coins (classifyModelP R))
    (hL : P.Leak = JPublishedLeak)
    (hleak : ∀ x, hL ▸ P.leak x = jPublishedLeak R geom x)
    (wt : (classifyModelP R).Weights) (x : S.Tok → ℕ) :
    classifySpecP R
      (standin P wt ((classifyModelP R).publicPart ((classifyModelP R).forward wt x), P.leak x)) =
      classifySpecP R x := by
  apply standin_classifySpecP_eq R P _ wt x
  intro a b hab
  have h1 : jPublishedLeak R geom a = jPublishedLeak R geom b := by
    rw [← hleak a, ← hleak b, hab]
  exact congrArg JPublishedLeak.served h1

/-! ## 2. Verdict-Conditioned `JVerdictNativeFSWitness` -/

open Classical in
/-- **Verdict-conditioned native Profile J FS witness**:
unlike the verdict-blind `JNativeFSWitness`, indexes `(D1, D2, build)` by the public
classification verdict `verdict : ℕ` (over `AdmissibleFor R verdict`), while inadmissible
inputs (`classifySpecP R x = none`) share an input-independent output (`hnone`).
Derives `hHV`, D63 `ZeroKnowledgeL`, `SemanticHidingL`, and `CoinExpanderIndist` transfer
with ZERO open `hL1`/`hL2`/`hHV`/`hzk` hypotheses. -/
structure JVerdictNativeFSWitness {S : BlockShape} {Q D Coins : Type} [DecidableEq Q]
    [Fintype Q] [Fintype D] [Nonempty D] [Inhabited D]
    [Fintype Coins] [Nonempty Coins] [Inhabited Coins]
    (R : ClassifyRunPublicP S)
    (P : Protocol Q D Coins (classifyModelP R)) where
  /-- Declared leakage exposes the served bit `(classifySpecP R x).isSome`. -/
  hserved : ∀ a b, P.leak a = P.leak b → (classifySpecP R a).isSome = (classifySpecP R b).isSome
  /-- Query-bounded oracle computation implementing `P.prove`. -/
  pOC : (classifyModelP R).Weights → (S.Tok → ℕ) → Coins → OC Q D (P.Stmt × P.Receipt)
  hrun : ∀ W H x c, (pOC W x c).run H = P.prove H W x c
  hbd : ∀ W x c, (pOC W x c).Bounded jZKShape.qp
  /-- Fiat–Shamir receipt model matching `P.prove`. -/
  FM : (classifyModelP R).Weights → FSModel Q D (S.Tok → ℕ) Coins (P.Stmt × P.Receipt)
  hP : ∀ W H x c, P.prove H W x c = (FM W).prove H x c
  /-- Native Profile J Level-1 and Level-2 geometry parameters. -/
  E : JEndpointPcsSpec
  L2 : ShdL2Spec
  rJ : JJointFirstRung
  restJ : JJointTailChain
  rB : Fin blocks → JBlkFirstRung
  restB : Fin blocks → JBlkTailChain
  ks : JEndpointPcsOpenK
  qs : Fin 28 → ℕ
  hc : ShdHostCoeffs shdP_K
  /-- Uniform coin projection onto the native Level-1 × Level-2 product space. -/
  π : Coins → JNativeL1Coins E rJ restJ rB restB × ShdL2Coins GF shdP_K L2
  hπ : (PMF.uniformOfFintype Coins).map π =
    PMF.uniformOfFintype (JNativeL1Coins E rJ restJ rB restB × ShdL2Coins GF shdP_K L2)
  /-- Verdict-conditioned Level-1 view data over `AdmissibleFor R verdict`. -/
  D1 : (W : (classifyModelP R).Weights) → (Fin (FM W).k → D) → (verdict : ℕ) →
    JNativeL1Data (AdmissibleFor R verdict) E ks rJ restJ rB restB
  /-- Verdict-conditioned Level-2 per-segment view data over `AdmissibleFor R verdict`. -/
  D2 : (W : (classifyModelP R).Weights) → (v : Fin (FM W).k → D) → (verdict : ℕ) → (s : Fin 28) →
    ShdSegL2Data GF shdP_K (AdmissibleFor R verdict)
      (JNativeL1Coins E rJ restJ rB restB) (JNativeL1View E ks rJ rB)
      (D1 W v verdict).view (shdSegKind s) (shdSegHosts hc s) shdP_U (7 : GF) (L2 s) (qs s)
  /-- Verdict-conditioned deterministic receipt/wire rebuilder. -/
  build : (W : (classifyModelP R).Weights) → (Fin (FM W).k → D) → (verdict : ℕ) →
    JNativeL1View E ks rJ rB × ((s : Fin 28) → SegL2View GF shdP_K (L2 s) (qs s)) →
    P.Stmt × P.Receipt
  /-- Admissible inputs with verdict `verdict` factor through `(D1, D2, build)` at `verdict`. -/
  hdecomp_some : ∀ W v verdict (x : S.Tok → ℕ) (hx : classifySpecP R x = some verdict) (c : Coins),
    (FM W).out x c v =
      build W v verdict
        ((D1 W v verdict).view ⟨x, hx⟩ (π c).1,
         fun s => (D2 W v verdict s).view ⟨x, hx⟩ (π c).1 ((π c).2 s))
  /-- Inadmissible inputs (`classifySpecP R = none`) produce identical output laws. -/
  hnone : ∀ W v (x x' : S.Tok → ℕ),
    classifySpecP R x = none → classifySpecP R x' = none →
    ∀ c, (FM W).out x c v = (FM W).out x' c v
  /-- Per-receipt programmed-point, collision, and hidden-leaf counts within `jZKShape`. -/
  K : (classifyModelP R).Weights → ℕ
  Kc : (classifyModelP R).Weights → ℕ
  KU : (classifyModelP R).Weights → ℕ
  hK : ∀ W x (H : Q → D) z,
    (Finset.univ.filter (fun s : Coins × (Fin (FM W).k → D) =>
      ∃ i, (FM W).pts x s.1 H s.2 i = z)).card ≤ K W
  hKc : ∀ W x (H : Q → D),
    (Finset.univ.filter (fun s : Coins × (Fin (FM W).k → D) =>
      ¬ Function.Injective ((FM W).pts x s.1 H s.2)
        ∨ ∃ i, (FM W).pts x s.1 H s.2 i ∈ (FM W).dep x s.1)).card ≤ Kc W
  hU : ∀ W (q₂ : ℕ) x (H : Q → D) (v : Fin (FM W).k → D)
    (Z' : (P.Stmt × P.Receipt) → Finset Q),
    (∀ o, (Z' o).card ≤ q₂) →
    (Finset.univ.filter (fun c =>
      ∃ i, ¬ (FM W).vis v i ∧ (FM W).pts x c H v i ∈ Z' ((FM W).out x c v))).card ≤ q₂ * KU W
  hrK : ∀ W, (K W : ℝ≥0∞) / Fintype.card (Coins × (Fin (FM W).k → D)) ≤ jZKShape.δprog
  hrKc : ∀ W, (Kc W : ℝ≥0∞) / Fintype.card (Coins × (Fin (FM W).k → D)) ≤ jZKShape.εcoll
  hrKU : ∀ W, (KU W : ℝ≥0∞) / Fintype.card Coins ≤ jZKShape.δhid

section VerdictWitnessEndpoints

variable {S : BlockShape} {Q D Coins : Type} [DecidableEq Q]
  [Fintype Q] [Fintype D] [Nonempty D] [Inhabited D]
  [Fintype Coins] [Nonempty Coins] [Inhabited Coins]

/-- **Constructive `hHV` from `JVerdictNativeFSWitness`**: splits on `classifySpecP R x` using
`standin_classifySpecP_eq`, applying `hnone` on inadmissible inputs and `jNativeTwoLevel_hHV`
on `AdmissibleFor R verdict` for admissible inputs. -/
theorem jVerdictNativeFS_hHV (R : ClassifyRunPublicP S)
    (P : Protocol Q D Coins (classifyModelP R))
    (W : JVerdictNativeFSWitness R P)
    (wt : (classifyModelP R).Weights) (x : S.Tok → ℕ) (v : Fin (W.FM wt).k → D) :
    (PMF.uniformOfFintype Coins).map (fun c => (W.FM wt).out x c v) =
      (PMF.uniformOfFintype Coins).map
        (fun c => (W.FM wt).out
          (standin P wt ((classifyModelP R).publicPart ((classifyModelP R).forward wt x), P.leak x)) c v) := by
  let x' := standin P wt ((classifyModelP R).publicPart ((classifyModelP R).forward wt x), P.leak x)
  have hst : classifySpecP R x' = classifySpecP R x :=
    standin_classifySpecP_eq R P W.hserved wt x
  cases hx : classifySpecP R x with
  | none =>
    have hx' : classifySpecP R x' = none := hst.trans hx
    have hfun : (fun c => (W.FM wt).out x c v) = (fun c => (W.FM wt).out x' c v) :=
      funext fun c => W.hnone wt v x x' hx hx' c
    exact congrArg (PMF.uniformOfFintype Coins).map hfun
  | some verdict =>
    have hx' : classifySpecP R x' = some verdict := hst.trans hx
    exact jNativeTwoLevel_hHV W.E W.L2 W.rJ W.restJ W.rB W.restB W.π W.hπ W.ks W.qs W.hc
      (W.D1 wt v verdict) (W.D2 wt v verdict) (W.build wt v verdict)
      (fun y c => (W.FM wt).out y.1 c v)
      (fun y c => W.hdecomp_some wt v verdict y.1 y.2 c)
      ⟨x, hx⟩ ⟨x', hx'⟩

/-- **Constructive `ZeroKnowledge` at `jPrivacyBudget` from `JVerdictNativeFSWitness`**. -/
theorem jVerdictNativeFS_zeroKnowledge (R : ClassifyRunPublicP S)
    (P : Protocol Q D Coins (classifyModelP R))
    (W : JVerdictNativeFSWitness R P) :
    ZeroKnowledge (classifyModelP R) P (fun q R' => Budget.total jPrivacyBudget ⟨q, R'⟩) := by
  have hbase := (zk_within_target_of_shape (M := classifyModelP R) (P := P) jZKShape
    W.pOC W.hrun W.hbd W.FM W.hP (jVerdictNativeFS_hHV R P W)
    W.K W.Kc W.KU W.hK W.hKc W.hU W.hrK W.hrKc W.hrKU
    29 29 28 64
    jZKShape_fits.1 jZKShape_fits.2.1 (by decide) jZKShape_fits.2.2 (by decide) (by decide)).1
  have heq : (fun q R' => ∑ j ∈ Finset.range R', zkStep jZKShape q R' j) =
      (fun q R' => Budget.total jPrivacyBudget ⟨q, R'⟩) := by
    funext q R'
    exact (jPrivacyBudget_total_eq q R').symm
  rwa [heq] at hbase

/-- **Tight `ZeroKnowledgeL` and `SemanticHidingL` at `jPrivacyBudget`** from `JVerdictNativeFSWitness`. -/
theorem jVerdictNativeFS_zkL_and_sem_tight (R : ClassifyRunPublicP S) (geom : JChunkGeom)
    (P : Protocol Q D Coins (classifyModelP R))
    (hf : LeaksAtMost P (classifyLeakP R))
    (W : JVerdictNativeFSWitness R P) :
    ZeroKnowledgeL (classifyModelP R) P (jPublishedLeak R geom)
        (fun q R' => Budget.total jPrivacyBudget ⟨q, R'⟩) ∧
      SemanticHidingL (classifyModelP R) P (jPublishedLeak R geom)
        (fun q => Budget.total jPrivacyBudget ⟨q, 1⟩) :=
  Privacy.zeroKnowledgeL_and_sem_of_budget (M := classifyModelP R) (P := P)
    (jPublishedLeak R geom) (leaksAtMost_jPublishedLeak_of_classifyLeakP R geom P hf)
    jPrivacyBudget (jVerdictNativeFS_zeroKnowledge R P W) (fun _ _ _ _ => le_rfl)

/-- **D63 `ZeroKnowledgeL` and `SemanticHidingL` at `εzkTarget`** from `JVerdictNativeFSWitness`. -/
theorem jVerdictNativeFS_zkL_and_sem_d63 (R : ClassifyRunPublicP S) (geom : JChunkGeom)
    (P : Protocol Q D Coins (classifyModelP R))
    (hf : LeaksAtMost P (classifyLeakP R))
    (W : JVerdictNativeFSWitness R P) :
    ZeroKnowledgeL (classifyModelP R) P (jPublishedLeak R geom) εzkTarget ∧
      SemanticHidingL (classifyModelP R) P (jPublishedLeak R geom) (fun q => εzkTarget q 1) :=
  Privacy.zeroKnowledgeL_and_sem_d63 (M := classifyModelP R) (P := P)
    (jPublishedLeak R geom) (leaksAtMost_jPublishedLeak_of_classifyLeakP R geom P hf)
    (jVerdictNativeFS_zeroKnowledge R P W) (fun q R' _ hR' => jPrivacyBudget_le_d63 q R' hR')

/-- **Combined ideal D63 + explicit native seeded sampler transfer** from `JVerdictNativeFSWitness`. -/
theorem jVerdictNativeFS_ideal_and_seeded {NativeCoins : Type}
    [Fintype NativeCoins] [Nonempty NativeCoins] [Inhabited NativeCoins]
    (R : ClassifyRunPublicP S) (geom : JChunkGeom)
    (P : Protocol Q D Coins (classifyModelP R))
    (hf : LeaksAtMost P (classifyLeakP R))
    (W : JVerdictNativeFSWitness R P)
    (expand : NativeCoins → Coins) (Bsamp : PrivacyBudget)
    (hSamp : CoinExpanderIndist P expand (fun q R' => Budget.total Bsamp ⟨q, R'⟩)) :
    (ZeroKnowledgeL (classifyModelP R) P (jPublishedLeak R geom) εzkTarget ∧
      SemanticHidingL (classifyModelP R) P (jPublishedLeak R geom) (fun q => εzkTarget q 1)) ∧
    (ZeroKnowledgeL (classifyModelP R) (protocolMapCoins P expand) (jPublishedLeak R geom)
        (fun q R' => Budget.total (jPrivacyBudget ++ Bsamp) ⟨q, R'⟩) ∧
      SemanticHidingL (classifyModelP R) (protocolMapCoins P expand) (jPublishedLeak R geom)
        (fun q => Budget.total (jPrivacyBudget ++ Bsamp) ⟨q, 1⟩)) :=
  ⟨jVerdictNativeFS_zkL_and_sem_d63 R geom P hf W,
   j_zkL_with_samplerTransfer P (jPublishedLeak R geom) expand jPrivacyBudget Bsamp hSamp
     (jVerdictNativeFS_zkL_and_sem_tight R geom P hf W).1⟩

end VerdictWitnessEndpoints

/-! ## 3. Concrete `ZK60.Protocol` Wrapping `ShieldSample.receiptFromAdmissible` -/

/-- A verdict-indexed family of concrete `NativeWiring.ShieldInstance`s sharing the same
public Shield3B statement `R` and oracle `H`, together with public run data and `LocalReady`. -/
structure JShieldFamily {Block Θ : Type} (R : ClassifyRunPublicP shieldS0) where
  instOf : (HIn → Dig) → ℕ → NativeWiring.ShieldInstance
  runDataOf : (HIn → Dig) → ℕ → WireVerify.PublicRunData Block
  localReadyOf : (H : HIn → Dig) → (v : ℕ) →
    ∀ c, WireRun.LocalReady Θ (NativeWiring.shieldPlan (instOf H v)) c
  hStmt : ∀ H v, (instOf H v).statement = R
  hVerd : ∀ H v, (instOf H v).verdict = v
  hH : ∀ H v, (instOf H v).H = H

/-- **Concrete `ZK60.Protocol` wrapping Sol's `ShieldSample.receiptFromAdmissible`**:
- `Stmt := Option ℕ` (`some v` carries public verdict `v`; `none` marks inadmissible input),
- `Receipt := Except Unit JFrames` (`.ok fs` = verified 28-frame receipt; `.error ()` = refusal),
- `leak := classifyLeakP R`,
- `prove` invokes `ShieldSample.receiptFromAdmissible` on admissible inputs and returns
  `(none, .error ())` on inadmissible inputs,
- `verify` runs `WireVerify.verifyReceipt` on `(some v, .ok fs)` and rejects all other pairs. -/
noncomputable def jShieldProtocol {Q D Coins Salt Block Θ : Type}
    (R : ClassifyRunPublicP shieldS0)
    (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid)
    (fam : JShieldFamily (Block := Block) (Θ := Θ) R)
    (liftH : (Q → D) → (HIn → Dig))
    (drawsOf : (HIn → Dig) → ℕ → (shieldS0.Tok → ℕ) → Coins → ShieldSample.Draws)
    (opensIn : (Q → D) → Option ℕ → (shieldS0.Tok → ℕ) → Salt → Prop)
    (opensOut : (Q → D) → Option ℕ → Unit → Salt → Prop) :
    Protocol Q D Coins (classifyModelP R) where
  Stmt := Option ℕ
  Receipt := Except Unit JFrames
  Salt := Salt
  Leak := ℕ × ℕ × ℕ × Bool
  leak := classifyLeakP R
  ypub st := st.getD 0
  opensIn := opensIn
  opensOut := opensOut
  prove H _ tok c :=
    let h := liftH H
    match hv : classifySpecP R tok with
    | none => (none, .error ())
    | some v =>
      let P := fam.instOf h v
      have hStmt : P.statement = R := fam.hStmt h v
      have hR' : ShieldU1Run P.statement := hStmt.symm ▸ hR
      have hW' : ∀ b ∈ P.statement.blks, b.pub.Valid := hStmt.symm ▸ hWeights
      have hIn' : P.statement.inp.Valid := hStmt.symm ▸ hIn
      have hOut' : P.statement.out.Valid := hStmt.symm ▸ hOut
      have hv' : classifySpecP P.statement tok = some P.verdict := by
        rw [hStmt, fam.hVerd h v]
        exact hv
      (some v, ShieldSample.receiptFromAdmissible P (fam.runDataOf h v) (fam.localReadyOf h v)
        hR' hW' hIn' hOut' tok hv' (drawsOf h v tok c))
  verify H _ st rc :=
    match st, rc with
    | some v, .ok fs =>
      let h := liftH H
      (WireVerify.verifyReceipt h
        (WireVerify.shieldPublic (fam.instOf h v) (fam.runDataOf h v)) fs).isSome
    | _, _ => false

/-- `jShieldProtocol` unconditionally satisfies `LeaksAtMost _ (classifyLeakP R)` (zero premises). -/
theorem jShieldProtocol_leaksAtMost {Q D Coins Salt Block Θ : Type}
    (R : ClassifyRunPublicP shieldS0)
    (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid)
    (fam : JShieldFamily (Block := Block) (Θ := Θ) R)
    (liftH : (Q → D) → (HIn → Dig))
    (drawsOf : (HIn → Dig) → ℕ → (shieldS0.Tok → ℕ) → Coins → ShieldSample.Draws)
    (opensIn : (Q → D) → Option ℕ → (shieldS0.Tok → ℕ) → Salt → Prop)
    (opensOut : (Q → D) → Option ℕ → Unit → Salt → Prop) :
    LeaksAtMost (jShieldProtocol R hR hWeights hIn hOut fam liftH drawsOf opensIn opensOut)
      (classifyLeakP R) :=
  ⟨id, rfl⟩

/-- On any inadmissible input (`classifySpecP R tok = none`), `jShieldProtocol.prove` emits
`(none, .error ())` and `verify` rejects. -/
theorem jShieldProtocol_prove_inadmissible {Q D Coins Salt Block Θ : Type}
    (R : ClassifyRunPublicP shieldS0)
    (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid)
    (fam : JShieldFamily (Block := Block) (Θ := Θ) R)
    (liftH : (Q → D) → (HIn → Dig))
    (drawsOf : (HIn → Dig) → ℕ → (shieldS0.Tok → ℕ) → Coins → ShieldSample.Draws)
    (opensIn : (Q → D) → Option ℕ → (shieldS0.Tok → ℕ) → Salt → Prop)
    (opensOut : (Q → D) → Option ℕ → Unit → Salt → Prop)
    (H : Q → D) (tok : shieldS0.Tok → ℕ) (c : Coins)
    (hnone : classifySpecP R tok = none) :
    let P := jShieldProtocol R hR hWeights hIn hOut fam liftH drawsOf opensIn opensOut
    P.prove H () tok c = (none, .error ()) ∧
      P.verify H () (P.prove H () tok c).1 (P.prove H () tok c).2 = false := by
  dsimp only [jShieldProtocol]
  split
  · exact ⟨rfl, rfl⟩
  · rename_i v hv
    rw [hnone] at hv
    cases hv

/-- **Successful-release verification on `jShieldProtocol`**: whenever `prove H () tok c` emits
`(some v, .ok fs)`, the protocol's `verify` returns `true`, `fs.length = 28`, and
`classifySpecP R tok = some v` (directly from `ShieldSample.receiptFromAdmissible_accepts`). -/
theorem jShieldProtocol_prove_ok_verifies {Q D Coins Salt Block Θ : Type}
    (R : ClassifyRunPublicP shieldS0)
    (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid)
    (fam : JShieldFamily (Block := Block) (Θ := Θ) R)
    (liftH : (Q → D) → (HIn → Dig))
    (drawsOf : (HIn → Dig) → ℕ → (shieldS0.Tok → ℕ) → Coins → ShieldSample.Draws)
    (opensIn : (Q → D) → Option ℕ → (shieldS0.Tok → ℕ) → Salt → Prop)
    (opensOut : (Q → D) → Option ℕ → Unit → Salt → Prop)
    (H : Q → D) (tok : shieldS0.Tok → ℕ) (c : Coins)
    (v : ℕ) (fs : JFrames)
    (hok : (jShieldProtocol R hR hWeights hIn hOut fam liftH drawsOf opensIn opensOut).prove H () tok c =
      (some v, .ok fs)) :
    (jShieldProtocol R hR hWeights hIn hOut fam liftH drawsOf opensIn opensOut).verify H () (some v) (.ok fs) = true ∧
      fs.length = segments ∧
      classifySpecP R tok = some v := by
  dsimp only [jShieldProtocol] at hok ⊢
  split at hok
  · cases hok
  · rename_i v' hv
    have hvEq : v' = v := Option.some.inj (Prod.mk.inj hok).1
    subst hvEq
    have hrec := (Prod.mk.inj hok).2
    obtain ⟨hver, hlen⟩ := ShieldSample.receiptFromAdmissible_accepts
      (fam.instOf (liftH H) v') (fam.runDataOf (liftH H) v') (fam.localReadyOf (liftH H) v')
      _ _ _ _ tok _ (drawsOf (liftH H) v' tok c) fs hrec
    rw [fam.hH (liftH H) v'] at hver
    exact ⟨by simp [hver], hlen, hv⟩

/-- **D63 `ZeroKnowledgeL`, `SemanticHidingL`, and seeded `CoinExpanderIndist` transfer directly
on `jShieldProtocol`** from any `JVerdictNativeFSWitness` (no separate `LeaksAtMost` premise). -/
theorem jShieldProtocol_ideal_and_seeded {Q D Coins NativeCoins Salt Block Θ : Type}
    [DecidableEq Q] [Fintype Q] [Fintype D] [Nonempty D] [Inhabited D]
    [Fintype Coins] [Nonempty Coins] [Inhabited Coins]
    [Fintype NativeCoins] [Nonempty NativeCoins] [Inhabited NativeCoins]
    (R : ClassifyRunPublicP shieldS0) (geom : JChunkGeom)
    (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid)
    (fam : JShieldFamily (Block := Block) (Θ := Θ) R)
    (liftH : (Q → D) → (HIn → Dig))
    (drawsOf : (HIn → Dig) → ℕ → (shieldS0.Tok → ℕ) → Coins → ShieldSample.Draws)
    (opensIn : (Q → D) → Option ℕ → (shieldS0.Tok → ℕ) → Salt → Prop)
    (opensOut : (Q → D) → Option ℕ → Unit → Salt → Prop)
    (W : JVerdictNativeFSWitness R
      (jShieldProtocol R hR hWeights hIn hOut fam liftH drawsOf opensIn opensOut))
    (expand : NativeCoins → Coins) (Bsamp : PrivacyBudget)
    (hSamp : CoinExpanderIndist
      (jShieldProtocol R hR hWeights hIn hOut fam liftH drawsOf opensIn opensOut)
      expand (fun q R' => Budget.total Bsamp ⟨q, R'⟩)) :
    let P := jShieldProtocol R hR hWeights hIn hOut fam liftH drawsOf opensIn opensOut
    (ZeroKnowledgeL (classifyModelP R) P (jPublishedLeak R geom) εzkTarget ∧
      SemanticHidingL (classifyModelP R) P (jPublishedLeak R geom) (fun q => εzkTarget q 1)) ∧
    (ZeroKnowledgeL (classifyModelP R) (protocolMapCoins P expand) (jPublishedLeak R geom)
        (fun q R' => Budget.total (jPrivacyBudget ++ Bsamp) ⟨q, R'⟩) ∧
      SemanticHidingL (classifyModelP R) (protocolMapCoins P expand) (jPublishedLeak R geom)
        (fun q => Budget.total (jPrivacyBudget ++ Bsamp) ⟨q, 1⟩)) :=
  jVerdictNativeFS_ideal_and_seeded R geom
    (jShieldProtocol R hR hWeights hIn hOut fam liftH drawsOf opensIn opensOut)
    (jShieldProtocol_leaksAtMost R hR hWeights hIn hOut fam liftH drawsOf opensIn opensOut)
    W expand Bsamp hSamp

/-! ## 4. Owned D103 Non-Vacuity Witness & Discriminating Negative Controls -/

/-- Discriminating negative control on `jShieldProtocol.verify`: every refusal `.error ()`,
every inadmissible statement `none`, and every empty frame list `.ok []` is unconditionally
rejected (`verify = false`), and verdict statements `some 0` vs `some 1` remain distinct. -/
theorem jShieldProtocol_verify_rejects_error_and_empty {Q D Coins Salt Block Θ : Type}
    (R : ClassifyRunPublicP shieldS0)
    (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid)
    (fam : JShieldFamily (Block := Block) (Θ := Θ) R)
    (liftH : (Q → D) → (HIn → Dig))
    (drawsOf : (HIn → Dig) → ℕ → (shieldS0.Tok → ℕ) → Coins → ShieldSample.Draws)
    (opensIn : (Q → D) → Option ℕ → (shieldS0.Tok → ℕ) → Salt → Prop)
    (opensOut : (Q → D) → Option ℕ → Unit → Salt → Prop)
    (H : Q → D) (v : ℕ) (rc : Except Unit JFrames) :
    let P := jShieldProtocol R hR hWeights hIn hOut fam liftH drawsOf opensIn opensOut
    P.verify H () none rc = false ∧
      P.verify H () (some v) (.error ()) = false ∧
      P.verify H () (some v) (.ok []) = false ∧
      (some (0 : ℕ) ≠ some (1 : ℕ)) := by
  refine ⟨rfl, rfl, ?_, by decide⟩
  dsimp only [jShieldProtocol]
  cases hv : WireVerify.verifyReceipt (liftH H)
      (WireVerify.shieldPublic (fam.instOf (liftH H) v) (fam.runDataOf (liftH H) v)) [] with
  | none => rfl
  | some u =>
    cases u
    have hlen := WireVerify.verifyReceipt_segments _ _ [] hv
    simp [segments] at hlen

/-- Concrete `Option ℕ` verdict-preservation and refusal-rejection witness exercising
`standin_classifySpecP_eq` (with a trivial `Protocol` on any `ClassifyRunPublicP`) and
distinct public verdicts `some 0 ≠ some 1`. -/
noncomputable def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Option ℕ × Option ℕ
  premises p := p = (some 0, some 1)
  honestAccepts p :=
    p.1 ≠ p.2 ∧
      p.1.getD 0 = 0 ∧
      p.2.getD 0 = 1 ∧
      (∀ (R : ClassifyRunPublicP shieldS0) (P : Protocol Unit Unit Unit (classifyModelP R))
         (hL : P.Leak = (ℕ × ℕ × ℕ × Bool)),
         (∀ x, hL ▸ P.leak x = classifyLeakP R x) →
         ∀ (x : shieldS0.Tok → ℕ),
         classifySpecP R
           (standin P () ((classifyModelP R).publicPart ((classifyModelP R).forward () x), P.leak x)) =
           classifySpecP R x)

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨(some 0, some 1), rfl,
    ⟨by decide, rfl, rfl, fun R P hL hleak x =>
      standin_classifySpecP_eq_of_classifyLeakP R P hL hleak () x⟩⟩

end ZK60.Lib.SegmentRun.JPrivacy.ShieldProtocolBridge
