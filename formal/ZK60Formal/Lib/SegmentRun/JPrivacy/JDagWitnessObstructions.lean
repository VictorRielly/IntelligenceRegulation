/-
Obstructions to the zero-knowledge premise `JDeployedInterleavedDagData` (`JDeployedSeal.lean`) and its parent
`JDeployedDagFSWitness` (`JDeployedProductionReady.lean`) at the deployed Profile J prover.

The premise asks for an `FSModel` of the deployed prover (`hP`), a causal point classification of that model
(`J194DagModelSpec`, upgraded to `JCausalFSSpec`), and a decomposition of the receipt into Level-1/Level-2 views
that read only the coins `cs.1` (`hdecomp_some`). This file proves, in general form, three facts that make those
fields conflict with the deployed prover's shape:

1. **Oracle dependence is forced and must be small.** `FSModel.sep` puts every oracle input a point reads into the
   value-independent set `FSModel.dep x c` (`fsModel_mem_dep_of_sensitive`); `JCausalFSSpec.hdepCard` bounds that
   set by `jZKShape.pts / 2`. A family of more forced inputs empties `JCausalFSSpec`
   (`jCausalFSSpec_dep_card_obstruction`). Fixture: `toyDep_forced` (one point that hashes a column whose content
   is a previous value forces every `(2, t)`, `t : Dig`, into `dep`).
2. **Chain exposure must be fresh.** If a later point's input is a function of one value `v p` and an earlier point
   is sensitive to `v p`, the later point has no fresh exposure (`no_fresh_exposure_of_fork`), so `JCausalFSSpec`
   is empty (`jCausalFSSpec_fork_obstruction`). Fixture: `toyFork_noFreshExposure`; control: the fork-free
   `toyFree_freshExposure`.
3. **The decomposition is salt-blind at constant oracles.** With `hP` and `hdecomp_some`, the deployed receipt at
   every constant oracle is the same for any two coin draws that agree on `cs.1`, i.e. it never depends on the tower
   salts `cs.2` (`jDeployedDagFSWitness_constOracle_saltBlind`). `JDeployedConstOracleSaltExposed` names the
   opposite fact; it refutes the premise (`jDeployedDag_empty_of_saltExposed`). Fixture: `toySalt_noFactor`.

Each step is a theorem about arbitrary models; whether the deployed prover has the shape (challenge-dependent column
hashes, a transcript state read twice, opened tower salts in the receipt) is argued from the cited prover code in
`results/zk60_claude_seal_priv_20261207/RECORD.md`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.JDeployedSeal

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false

namespace ZK60.Lib.SegmentRun.JPrivacy.JDagWitnessObstructions

open scoped ENNReal BigOperators
open ZK60 ZK60.Circuit ZK60.D76 ZK60.Exec ZK60.Hiding ZK60.HonestShield ZK60.ZKW16
open ZK60.J ZK60.ProtocolClassify ZK60.ProtocolClassify.RunShapeP
open ZK60.RunShape ZK60.RunShape.Shield ZK60.RunShape.ShieldU1
open ZK60.Lib ZK60.Lib.SegmentRun ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JPrivacy
open ZK60.Lib.SegmentRun.JPrivacy.Schedule hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.Level1View
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.CausalFSCollisionBridge hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.J194TreeMerkleGraphBridge hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.WireVerifyHEndpointBridge hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.JDeployedProductionReady hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.JDeployedSeal

/-- A second digest, distinct from `zeroDig`. -/
def obsOneDig : Dig := List.Vector.replicate 32 1

theorem obsOneDig_ne_zeroDig : obsOneDig ≠ zeroDig := by decide

/-! ## 1. Oracle dependence is forced -/

/-- If a function of the oracle satisfies separation on `dep` and changes when the oracle changes at `q` alone,
then `q ∈ dep`. -/
theorem mem_dep_of_sep_sensitive {Q D Y : Type} (pt : (Q → D) → Y) (dep : Set Q)
    (hsep : ∀ H H' : Q → D, (∀ z ∈ dep, H z = H' z) → pt H = pt H') (q : Q) (H H' : Q → D)
    (hagree : ∀ z, z ≠ q → H z = H' z) (hne : pt H ≠ pt H') : q ∈ dep := by
  by_contra hq
  refine hne (hsep H H' fun z hz => hagree z ?_)
  rintro rfl
  exact hq hz

/-- **`FSModel.sep` forces every read oracle input into `dep`.** -/
theorem fsModel_mem_dep_of_sensitive {Q D X C Out : Type} (M : FSModel Q D X C Out) (x : X) (c : C) (q : Q)
    (H H' : Q → D) (v : Fin M.k → D) (hagree : ∀ z, z ≠ q → H z = H' z)
    (hne : M.pts x c H v ≠ M.pts x c H' v) : q ∈ M.dep x c :=
  mem_dep_of_sep_sensitive (fun G => M.pts x c G v) (M.dep x c)
    (fun G G' hG => M.sep x c G G' v hG) q H H' hagree hne

/-- **Dependence-cardinality obstruction.** More than `jZKShape.pts / 2` distinct inputs in `FM.dep x cs` leave no
`JCausalFSSpec`. -/
theorem jCausalFSSpec_dep_card_obstruction {Q Out : Type} [DecidableEq Q]
    {rJ : JJointFirstRung} {tJ : JJointTailChain}
    {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
    {FM : FSModel Q Dig (shieldS0.Tok → ℕ) (JFullSaltedCoins rJ tJ rB tB) Out}
    {x : shieldS0.Tok → ℕ} {H : Q → Dig}
    (cs : JFullSaltedCoins rJ tJ rB tB) {T : Type} [Fintype T] (f : T → Q) (hf : Function.Injective f)
    (hmem : ∀ t, f t ∈ FM.dep x cs) (hbig : jZKShape.pts < 2 * Fintype.card T) :
    IsEmpty (JCausalFSSpec FM x H) := by
  refine ⟨fun S => ?_⟩
  have hsub : Finset.univ.image f ⊆ S.depFin cs := by
    intro q hq
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hq
    exact S.hdepSub cs _ (hmem t)
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hf, Finset.card_univ] at h1
  have h2 := S.hdepCard cs
  have h3 := S.hmDep
  omega

/-- Toy point: hash a column whose content is the previous value `v` (`(2, v)`), then expose the digest. -/
def toyDepPt (H : Fin 3 × Dig → Dig) (v : Dig) : Fin 3 × Dig := (1, H (2, v))

/-- **Fixture for 1.** Any `dep` that separates the toy point contains every `(2, t)`: `2^256` forced inputs. -/
theorem toyDep_forced (dep : Set (Fin 3 × Dig))
    (hsep : ∀ (H H' : Fin 3 × Dig → Dig) (v : Dig), (∀ z ∈ dep, H z = H' z) → toyDepPt H v = toyDepPt H' v)
    (t : Dig) : ((2 : Fin 3), t) ∈ dep := by
  refine mem_dep_of_sep_sensitive (fun G => toyDepPt G t) dep (fun G G' hG => hsep G G' t hG) (2, t)
    (fun _ => zeroDig) (Function.update (fun _ => zeroDig) (2, t) obsOneDig) ?_ ?_
  · intro z hz
    rw [Function.update_of_ne hz]
  · intro h
    have h2 := congrArg Prod.snd h
    dsimp only [toyDepPt] at h2
    rw [Function.update_self] at h2
    exact obsOneDig_ne_zeroDig h2.symm

/-! ## 2. Chain exposure must be fresh -/

/-- If `g` reads `v r` off a point whose input is a function of `v p` alone, then `r = p`. -/
theorem exposed_index_eq {Cn Q : Type} [Nonempty Cn] {k : ℕ} (pt : Cn × (Fin k → Dig) → Q)
    (p r : Fin k) (g : Q → Dig)
    (hfun : ∀ s s' : Cn × (Fin k → Dig), s.2 p = s'.2 p → pt s = pt s')
    (hg : ∀ s, g (pt s) = s.2 r) : r = p := by
  by_contra hrp
  let c0 : Cn := Classical.arbitrary Cn
  have hupd : (Function.update (fun _ : Fin k => zeroDig) r obsOneDig) p = zeroDig :=
    Function.update_of_ne (Ne.symm hrp) _ _
  have hpt := hfun (c0, fun _ => zeroDig) (c0, Function.update (fun _ : Fin k => zeroDig) r obsOneDig) hupd.symm
  have e1 : g (pt (c0, fun _ => zeroDig)) = zeroDig := hg (c0, fun _ => zeroDig)
  have e2 : g (pt (c0, Function.update (fun _ : Fin k => zeroDig) r obsOneDig)) = obsOneDig := by
    rw [hg]
    show Function.update (fun _ : Fin k => zeroDig) r obsOneDig r = obsOneDig
    rw [Function.update_self]
  rw [← hpt, e1] at e2
  exact obsOneDig_ne_zeroDig e2.symm

/-- **Fork obstruction, general form.** A later point whose input is a function of `v p`, after an earlier point
sensitive to `v p`, has no fresh exposure. -/
theorem no_fresh_exposure_of_fork {Cn Q : Type} [Nonempty Cn] {k : ℕ}
    (pti ptj : Cn × (Fin k → Dig) → Q) (p : Fin k)
    (hfj : ∀ s s' : Cn × (Fin k → Dig), s.2 p = s'.2 p → ptj s = ptj s')
    (hsens : ∃ (s : Cn × (Fin k → Dig)) (d : Dig), pti (s.1, Function.update s.2 p d) ≠ pti s) :
    ¬ ∃ (r : Fin k) (g : Q → Dig), (∀ s, g (ptj s) = s.2 r) ∧
      ∀ (s : Cn × (Fin k → Dig)) (d : Dig), pti (s.1, Function.update s.2 r d) = pti s := by
  rintro ⟨r, g, hg, hind⟩
  obtain ⟨s, d, hne⟩ := hsens
  have hr : r = p := exposed_index_eq ptj p r g hfj hg
  subst hr
  exact hne (hind s d)

/-- **Fork obstruction for `JCausalFSSpec`.** Points `i < j`: `j`'s input is a function of `v p`; `i` is sensitive
to `v p`. Then `j` is neither a chain point, a node nor a leaf, so `JCausalFSSpec` is empty. -/
theorem jCausalFSSpec_fork_obstruction {Q Out : Type} [DecidableEq Q]
    {rJ : JJointFirstRung} {tJ : JJointTailChain}
    {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
    {FM : FSModel Q Dig (shieldS0.Tok → ℕ) (JFullSaltedCoins rJ tJ rB tB) Out}
    {x : shieldS0.Tok → ℕ} {H : Q → Dig}
    (p i j : Fin FM.k) (hij : i.val < j.val)
    (hfj : ∀ s s' : JFullSaltedCoins rJ tJ rB tB × (Fin FM.k → Dig), s.2 p = s'.2 p →
      FM.pts x s.1 H s.2 j = FM.pts x s'.1 H s'.2 j)
    (hsens : ∃ (s : JFullSaltedCoins rJ tJ rB tB × (Fin FM.k → Dig)) (d : Dig),
      FM.pts x s.1 H (Function.update s.2 p d) i ≠ FM.pts x s.1 H s.2 i) :
    IsEmpty (JCausalFSSpec FM x H) := by
  refine ⟨fun S => ?_⟩
  let ptj : JFullSaltedCoins rJ tJ rB tB × (Fin FM.k → Dig) → Q := fun s => FM.pts x s.1 H s.2 j
  cases hk : S.kind j with
  | chain =>
    obtain ⟨r, g, hg, hind⟩ := S.hchain j hk
    exact no_fresh_exposure_of_fork (fun s => FM.pts x s.1 H s.2 i) ptj p hfj hsens
      ⟨r, g, hg, fun s d => hind i hij s d⟩
  | node =>
    obtain ⟨r₁, r₂, hr12, g₁, g₂, hg₁, hg₂, _⟩ := S.hnode j hk
    exact hr12 ((exposed_index_eq ptj p r₁ g₁ hfj hg₁).trans (exposed_index_eq ptj p r₂ g₂ hfj hg₂).symm)
  | leaf =>
    obtain ⟨ℓ, g, hg, _, _⟩ := S.hleaf j hk
    obtain ⟨s, _, _⟩ := hsens
    have hset : ∀ (cs : JFullSaltedCoins rJ tJ rB tB) (d : Dig), jLeafSalt (jCoinsSetLeaf cs ℓ d) ℓ = d :=
      fun cs d => (jFullSaltedSaltLens rJ tJ rB tB).get_set_self cs ℓ d
    have h0 := hg (jCoinsSetLeaf s.1 ℓ zeroDig, s.2)
    have h1 := hg (jCoinsSetLeaf s.1 ℓ obsOneDig, s.2)
    have hpt : ptj (jCoinsSetLeaf s.1 ℓ obsOneDig, s.2) = ptj (jCoinsSetLeaf s.1 ℓ zeroDig, s.2) :=
      hfj _ _ rfl
    change g (ptj (jCoinsSetLeaf s.1 ℓ obsOneDig, s.2)) = _ at h1
    change g (ptj (jCoinsSetLeaf s.1 ℓ zeroDig, s.2)) = _ at h0
    rw [hpt, h0, hset, hset] at h1
    exact obsOneDig_ne_zeroDig h1.symm

/-- Every `J194DagModelSpec` upgrades to `JCausalFSSpec`, so each obstruction empties it too. -/
theorem j194DagModelSpec_empty_of_causal {Q Out : Type} [DecidableEq Q]
    {rJ : JJointFirstRung} {tJ : JJointTailChain}
    {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
    {FM : FSModel Q Dig (shieldS0.Tok → ℕ) (JFullSaltedCoins rJ tJ rB tB) Out}
    {hk : FM.k = jZKShape.pts} {ord : JScheduleOrder} {x : shieldS0.Tok → ℕ} {H : Q → Dig}
    (h : IsEmpty (JCausalFSSpec FM x H)) : IsEmpty (J194DagModelSpec FM hk ord x H) :=
  ⟨fun D => h.false D.toCausalFSSpec⟩

/-- Toy fork: point `0` is a constant, points `1` (a squeeze of a clone) and `2` (an absorb) both read `v 0`. -/
def toyForkPts (s : Bool × (Fin 3 → Dig)) (i : Fin 3) : Fin 3 × Dig :=
  if i.val = 0 then (i, zeroDig) else (i, s.2 0)

/-- Fork-free control: point `2` reads `v 1`, which no earlier point reads. -/
def toyFreePts (s : Bool × (Fin 3 → Dig)) (i : Fin 3) : Fin 3 × Dig :=
  if i.val = 0 then (i, zeroDig) else if i.val = 1 then (i, s.2 0) else (i, s.2 1)

/-- The toy fork meets both hypotheses of `no_fresh_exposure_of_fork` at `p = 0`, `i = 1`, `j = 2`. -/
theorem toyFork_hyps :
    (∀ s s' : Bool × (Fin 3 → Dig), s.2 0 = s'.2 0 → toyForkPts s 2 = toyForkPts s' 2) ∧
    ∃ (s : Bool × (Fin 3 → Dig)) (d : Dig),
      toyForkPts (s.1, Function.update s.2 0 d) 1 ≠ toyForkPts s 1 := by
  refine ⟨fun s s' h => ?_, ⟨(true, fun _ => zeroDig), obsOneDig, fun h => ?_⟩⟩
  · simp only [toyForkPts, h]
  · have h2 := congrArg Prod.snd h
    simp only [toyForkPts, Fin.isValue, Fin.val_one, one_ne_zero, ↓reduceIte, Function.update_self] at h2
    exact obsOneDig_ne_zeroDig h2

/-- **Fixture for 2.** The toy fork's point `2` has no fresh exposure. -/
theorem toyFork_noFreshExposure :
    ¬ ∃ (r : Fin 3) (g : Fin 3 × Dig → Dig), (∀ s, g (toyForkPts s 2) = s.2 r) ∧
      ∀ (s : Bool × (Fin 3 → Dig)) (d : Dig), toyForkPts (s.1, Function.update s.2 r d) 1 = toyForkPts s 1 :=
  no_fresh_exposure_of_fork (fun s => toyForkPts s 1) (fun s => toyForkPts s 2) 0 toyFork_hyps.1 toyFork_hyps.2

/-- **Control for 2.** Without the fork, point `2` exposes `v 1` freshly. -/
theorem toyFree_freshExposure :
    ∃ (r : Fin 3) (g : Fin 3 × Dig → Dig), (∀ s, g (toyFreePts s 2) = s.2 r) ∧
      ∀ (s : Bool × (Fin 3 → Dig)) (d : Dig), toyFreePts (s.1, Function.update s.2 r d) 1 = toyFreePts s 1 := by
  refine ⟨1, Prod.snd, fun s => ?_, fun s d => ?_⟩
  · simp only [toyFreePts, Fin.isValue]
    rfl
  · have h01 : (0 : Fin 3) ≠ 1 := by decide
    simp only [toyFreePts, Fin.isValue, Fin.val_one, one_ne_zero, ↓reduceIte, Function.update_of_ne h01]

/-! ## 3. The decomposition is salt-blind at constant oracles -/

/-- At a constant oracle the honest chain is constant, so `prove` is `out` at the constant values. -/
theorem fsModel_prove_const {Q D X C Out : Type} [DecidableEq Q] [Inhabited D] (M : FSModel Q D X C Out)
    (x : X) (c : C) (d₀ : D) : M.prove (fun _ => d₀) x c = M.out x c (fun _ => d₀) := by
  unfold FSModel.prove
  rw [← chainVals_unique (M.causal x c (fun _ => d₀)) (fun _ => d₀) (fun _ => d₀) (fun _ => rfl)]

/-- **General form.** If `out` reads the coins only through `c.1`, then at every constant oracle `prove` ignores
`c.2`. -/
theorem fsModel_saltBlind_of_factor {Q D X A S Out : Type} [DecidableEq Q] [Inhabited D]
    (M : FSModel Q D X (A × S) Out) (F : X → A → (Fin M.k → D) → Out)
    (hF : ∀ x c v, M.out x c v = F x c.1 v) (d₀ : D) (x : X) (c c' : A × S) (h1 : c.1 = c'.1) :
    M.prove (fun _ => d₀) x c = M.prove (fun _ => d₀) x c' := by
  rw [fsModel_prove_const, fsModel_prove_const, hF, hF, h1]

/-- **Fixture for 3.** A prover that outputs its salt coin has no salt-blind receipt model. -/
theorem toySalt_noFactor :
    ¬ ∃ (M : FSModel (Fin 1 × Dig) Dig Unit (Bool × Bool) Bool) (F : Unit → Bool → (Fin M.k → Dig) → Bool),
      (∀ H x c, M.prove H x c = c.2) ∧ ∀ x c v, M.out x c v = F x c.1 v := by
  rintro ⟨M, F, hP, hF⟩
  have h := fsModel_saltBlind_of_factor M F hF zeroDig () (true, true) (true, false) rfl
  rw [hP, hP] at h
  exact Bool.noConfusion h

section Deployed

variable {Hdr PB Θ : Type} {Lq : ℕ} {hL20 : 2 ^ 20 ≤ Lq}
  {R : ClassifyRunPublicP shieldS0}
  {hR : ShieldU1Run R} {hWeights : ∀ b ∈ R.blks, b.pub.Valid}
  {hIn : R.inp.Valid} {hOut : R.out.Valid}
  {cfg : JDeployedConfig Hdr PB Θ R}
  {dBase : ShieldSample.Draws}
  {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}

/-- **Deployed consequence of `hP` + `hdecomp_some`.** Under `JDeployedDagFSWitness`, the deployed receipt at
every constant oracle is the same for any two admissible-input coin draws that agree on `cs.1`. -/
theorem jDeployedDagFSWitness_constOracle_saltBlind
    (W : JDeployedDagFSWitness Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB)
    (d₀ : Dig) (x : shieldS0.Tok → ℕ) (verdict : ℕ) (hx : classifySpecP R x = some verdict)
    (cs cs' : JFullSaltedCoins rJ tJ rB tB) (h1 : cs.1 = cs'.1) :
    (jDeployedShieldProtocol Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).prove
        (fun _ => d₀) () x cs =
      (jDeployedShieldProtocol Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).prove
        (fun _ => d₀) () x cs' := by
  rw [W.hP () (fun _ => d₀) x cs, W.hP () (fun _ => d₀) x cs', fsModel_prove_const, fsModel_prove_const,
    W.hdecomp_some () _ verdict x hx cs, W.hdecomp_some () _ verdict x hx cs', h1]

/-- The same for `JDeployedInterleavedDagData` (through `toDagFSWitness`). -/
theorem jDeployedDag_constOracle_saltBlind
    (W : JDeployedInterleavedDagData Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB)
    (d₀ : Dig) (x : shieldS0.Tok → ℕ) (verdict : ℕ) (hx : classifySpecP R x = some verdict)
    (cs cs' : JFullSaltedCoins rJ tJ rB tB) (h1 : cs.1 = cs'.1) :
    (jDeployedShieldProtocol Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).prove
        (fun _ => d₀) () x cs =
      (jDeployedShieldProtocol Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).prove
        (fun _ => d₀) () x cs' :=
  jDeployedDagFSWitness_constOracle_saltBlind W.toDagFSWitness d₀ x verdict hx cs cs' h1

/-- **The deployed receipt reveals tower salts at some constant oracle**: two coin draws that agree on `cs.1`
(all Level-1/Level-2 coins) but differ in the tower salts `cs.2` give different receipts. Not proved here; the
record cites the prover code that emits opened tower salts. -/
def JDeployedConstOracleSaltExposed
    (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (R : ClassifyRunPublicP shieldS0)
    (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfig Hdr PB Θ R)
    (dBase : ShieldSample.Draws) (rJ : JJointFirstRung) (tJ : JJointTailChain)
    (rB : Fin blocks → JBlkFirstRung) (tB : Fin blocks → JBlkTailChain) : Prop :=
  ∃ (d₀ : Dig) (x : shieldS0.Tok → ℕ) (verdict : ℕ) (_ : classifySpecP R x = some verdict)
    (cs cs' : JFullSaltedCoins rJ tJ rB tB), cs.1 = cs'.1 ∧
    (jDeployedShieldProtocol Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).prove
        (fun _ => d₀) () x cs ≠
      (jDeployedShieldProtocol Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).prove
        (fun _ => d₀) () x cs'

/-- **Salt exposure refutes both premises.** -/
theorem jDeployedDag_empty_of_saltExposed
    (h : JDeployedConstOracleSaltExposed Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB) :
    IsEmpty (JDeployedDagFSWitness Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB) ∧
      IsEmpty (JDeployedInterleavedDagData Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB) := by
  obtain ⟨d₀, x, v, hx, cs, cs', h1, hne⟩ := h
  exact ⟨⟨fun W => hne (jDeployedDagFSWitness_constOracle_saltBlind W d₀ x v hx cs cs' h1)⟩,
    ⟨fun W => hne (jDeployedDag_constOracle_saltBlind W d₀ x v hx cs cs' h1)⟩⟩

end Deployed

/-! ## 4. Non-vacuity -/

/-- The fork fixture meets the hypotheses of `no_fresh_exposure_of_fork`, its later point then has no fresh
exposure, and the fork-free control has one (the conclusion discriminates). -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Bool
  premises fork := fork = true ∧
    (∀ s s' : Bool × (Fin 3 → Dig), s.2 0 = s'.2 0 → toyForkPts s 2 = toyForkPts s' 2) ∧
    ∃ (s : Bool × (Fin 3 → Dig)) (d : Dig), toyForkPts (s.1, Function.update s.2 0 d) 1 ≠ toyForkPts s 1
  honestAccepts _ :=
    (¬ ∃ (r : Fin 3) (g : Fin 3 × Dig → Dig), (∀ s, g (toyForkPts s 2) = s.2 r) ∧
      ∀ (s : Bool × (Fin 3 → Dig)) (d : Dig), toyForkPts (s.1, Function.update s.2 r d) 1 = toyForkPts s 1) ∧
    (∃ (r : Fin 3) (g : Fin 3 × Dig → Dig), (∀ s, g (toyFreePts s 2) = s.2 r) ∧
      ∀ (s : Bool × (Fin 3 → Dig)) (d : Dig), toyFreePts (s.1, Function.update s.2 r d) 1 = toyFreePts s 1)

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨true, ⟨rfl, toyFork_hyps⟩, toyFork_noFreshExposure, toyFree_freshExposure⟩

end ZK60.Lib.SegmentRun.JPrivacy.JDagWitnessObstructions
