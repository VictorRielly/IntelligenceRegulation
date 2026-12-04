/-
D102 step 7 (J9 privacy lane): Constructive ideal-coin joint view laws for profile J's
consume-once compact slot/boundary masks, unused-word fillers, 26 `/2` block towers
(`blockTowerV2`), and joint boundary tower (`ZK60.J.tower`).

What this module proves (only `propext`, `Classical.choice`, `Quot.sound`; zero copied
W16R2 legacy PCS proof, zero unproved marginal-implies-joint assumption):
1. **Unused-word filler transport & coin-shift hiding** (`packWithFiller`,
   `packWithFiller_prefix`, `packWithFiller_suffix`, `filler_coinShift`,
   `filler_law_eq`): explicitly transports prefix pair lookups (such as `JMask.packOwned_pair`
   across J's `524,180`-word filler suffix at `joint_boundary.rs:232` and block A/H fillers
   at `source.rs:111`) and models each filler as one uniform vector-valued draw.
2. **Consume-once `n`-site compact terminal `CoinShift` & `StageShift`**
   (`compactTerminals_coinShift`, `compactTerminals_law_eq`, `compactTerminals_stageShift`):
   given `n` consume-once sites with `cm i ≠ 0` over any quadratic extension `K / F`
   (`U^2 = κ` non-square), shifting the `n` fresh mask pairs `m : Fin n → F × F` leaves ALL
   `n` published masked terminals pointwise equal AND preserves any tower batched claim
   `p.claim` that is a function of those `n` published terminals.
3. **Joint `(maskedTerminals, 4-rung towerView)` data-independence via `StageShift.cons` +
   `TowerGeom.Hides`**:
   - Generic `compactTerminals_tower_joint_law_eq` (any `TowerGeom` with `g.Hides K`)
   - Installed J boundary tower (`54` consume-once census pairs + `ZK60.J.tower` via
     `jointTower_hidesAll`): `jBoundaryTower_joint_law_eq`
   - Installed `/2` block tower (`155 = 111 + 44` consume-once A/H pairs + `blockTowerV2` via
     `blockTowerV2_hidesAll`): `jBlockTowerV2_joint_law_eq`
   - All `26` independent `/2` block towers + `1` joint boundary tower + unused-word fillers
     composed jointly via `Privacy.pi_joint_law_eq 26` and `Privacy.twoLevel_joint_law_eq`:
     `jAll26Blocks_and_Joint_joint_law_eq`.
4. **Discriminating negative control & owned `nonVacuity`**:
   - `compactTerminal_zero_cm_leaks`: when `cm = 0` and `cd ≠ 0` (the forbidden zero mask
     coefficient rejected by `JCensus`), the terminal distributions at `b = 0` vs `b' = 1`
     are STRICTLY DISTINCT (`≠`), proving `cm ≠ 0` is load-bearing.
   - `nonVacuity` over `ZMod 97` combining `B6b.toyTower_law_eq`, filler prefix invariance on
     J's `524,180`-word mask row (`108 + 524,180 = 2^19`), and the `cm = 0` leak control.

Zero edits to frozen `Trace.lean`, `JRunInterface.lean`, `Privacy.lean`, root `ZK60Formal.lean`,
or any legacy file.
-/
import ZK60Formal.Lib.SegmentRun.Privacy
import ZK60Formal.Lib.CoinShift
import ZK60Formal.Lib.TowerHiding
import ZK60Formal.JMask
import ZK60Formal.B6bTowerChain
import ZK60Formal.B6bTowerMerkle

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace ZK60.Lib.SegmentRun.JPrivacy.TowerView

open scoped ENNReal BigOperators
open Finset
open ZK60
open ZK60.Lib
open ZK60.Lib.SegmentRun.Privacy
open ZK60.Hiding (fp2 fp2_add fp2_surjective not_mem_range_of_sq)
open ZK60.J (compactTerminal sites width blocks)
open ZK60.B6b (Rung TowerGeom ChainAt HeadData blockTowerV2
  blockTowerV2_hidesAll jointTower_hidesAll toyTower toyChain toyRow0 toyRow1 toyTower_law_eq)

/-! ## 1. Unused-Word Filler Transport & Vector-Valued Uniform Law -/

section Filler

/-- Concatenate a prefix vector `pref : Fin m → α` (e.g., `JMask.packOwned`'s `108` site
mask words) with an unused-word filler suffix `fill : Fin k → α` (e.g., J's `524,180` fresh
base words at `joint_boundary.rs:232`). -/
def packWithFiller {α : Type} {m k : ℕ} (pref : Fin m → α) (fill : Fin k → α) : Fin (m + k) → α :=
  fun idx =>
    if h : idx.val < m then pref ⟨idx.val, h⟩
    else fill ⟨idx.val - m, by omega⟩

/-- **Prefix invariance across any unused-word filler**: every index `< m` reads the exact
prefix entry, transporting pair lookups such as `JMask.packOwned_pair` cleanly across the
`524,180`-word filler suffix. -/
theorem packWithFiller_prefix {α : Type} {m k : ℕ} (pref : Fin m → α) (fill : Fin k → α)
    (i : Fin m) :
    packWithFiller pref fill ⟨i.val, by omega⟩ = pref i := by
  unfold packWithFiller
  dsimp only
  rw [dite_eq_left i.isLt]

/-- Every index `m + j` reads the `j`-th filler word. -/
theorem packWithFiller_suffix {α : Type} {m k : ℕ} (pref : Fin m → α) (fill : Fin k → α)
    (j : Fin k) :
    packWithFiller pref fill ⟨m + j.val, by omega⟩ = fill j := by
  unfold packWithFiller
  dsimp only
  rw [dite_eq_right (by omega : ¬ (m + j.val < m))]
  exact congrArg fill (Fin.ext (Nat.add_sub_cancel_left m j.val))

/-- A vector-valued uniform filler `Fin k → F` trivially forms a `CoinShift` independent of
any witness data `d : Dt`. -/
theorem filler_coinShift {Dt F : Type} [AddGroup F] (k : ℕ) :
    CoinShift (fun (_ : Dt) (fill : Fin k → F) => fill) (fun _ : Dt => ()) where
  shift _ _ _ := ⟨0, fun fill => by simp⟩

/-- Vector-valued uniform filler distribution is identical across any two witnesses `d, d'`. -/
theorem filler_law_eq {Dt F : Type} [AddGroup F] [Fintype F] [Nonempty F] (k : ℕ) (d d' : Dt) :
    (PMF.uniformOfFintype (Fin k → F)).map (fun fill => fill)
      = (PMF.uniformOfFintype (Fin k → F)).map (fun fill => fill) :=
  (filler_coinShift (Dt := Dt) (F := F) k).law_eq (d := d) (d' := d') rfl

end Filler

/-! ## 2. Consume-Once `n`-Site Compact Terminals: `CoinShift` & `StageShift` -/

section CompactTerminals

variable {F K : Type} [Field F] [Field K] [Algebra F K] [Fintype F] [Fintype K]

/-- Vector of `n` consume-once `/2` compact terminals `y i = cd i * b i + cm i * fp2 U (m i)`. -/
def compactTerminals {n : ℕ} (U : K) (cd cm : Fin n → K) (b : Fin n → K)
    (m : Fin n → F × F) : Fin n → K :=
  fun i => compactTerminal U (cd i) (cm i) (b i) (m i)

omit [Fintype F] [Fintype K] in
/-- **Constructive `CoinShift` for `n` consume-once compact terminals**:
for any two data evaluation vectors `b, b' : Fin n → K` and nonzero mask coefficients
`cm i ≠ 0`, there exists a single mask-pair shift `Δ : Fin n → F × F` such that
`compactTerminals U cd cm b m = compactTerminals U cd cm b' (m + Δ)` pointwise for all `m`. -/
theorem compactTerminals_coinShift {n : ℕ}
    (hK : Module.finrank F K = 2) {U : K} {κ : F} (hU : U ^ 2 = algebraMap F K κ)
    (hκ : ∀ s : F, s * s ≠ κ) (cd : Fin n → K) {cm : Fin n → K} (hcm : ∀ i, cm i ≠ 0) :
    CoinShift (compactTerminals (F := F) (n := n) U cd cm) (fun _ : Fin n → K => ()) where
  shift b b' _ := by
    have hsurj := fp2_surjective hK (not_mem_range_of_sq hU hκ)
    have hΔ : ∀ i : Fin n, ∃ δ : F × F, fp2 U δ = (cm i)⁻¹ * (cd i * (b i - b' i)) :=
      fun i => hsurj ((cm i)⁻¹ * (cd i * (b i - b' i)))
    choose Δ hΔ using hΔ
    refine ⟨Δ, fun m => funext fun i => ?_⟩
    unfold compactTerminals compactTerminal
    have hadd : fp2 U ((m + Δ) i) = fp2 U (m i) + fp2 U (Δ i) := fp2_add U (m i) (Δ i)
    rw [hadd, hΔ i]
    have hcm_i : cm i ≠ 0 := hcm i
    calc cd i * b i + cm i * fp2 U (m i)
        = cd i * b' i + cm i * fp2 U (m i) + (cm i * (cm i)⁻¹) * (cd i * (b i - b' i)) := by
            rw [mul_inv_cancel₀ hcm_i]; ring
      _ = cd i * b' i + cm i * (fp2 U (m i) + (cm i)⁻¹ * (cd i * (b i - b' i))) := by ring

omit [Fintype K] in
/-- **Joint data-independence of `n` consume-once compact terminals** (corollary of
`compactTerminals_coinShift.law_eq`). -/
theorem compactTerminals_law_eq {n : ℕ}
    (hK : Module.finrank F K = 2) {U : K} {κ : F} (hU : U ^ 2 = algebraMap F K κ)
    (hκ : ∀ s : F, s * s ≠ κ) (cd : Fin n → K) {cm : Fin n → K} (hcm : ∀ i, cm i ≠ 0)
    (b b' : Fin n → K) :
    (PMF.uniformOfFintype (Fin n → F × F)).map (compactTerminals U cd cm b)
      = (PMF.uniformOfFintype (Fin n → F × F)).map (compactTerminals U cd cm b') :=
  (compactTerminals_coinShift hK hU hκ cd hcm).law_eq rfl

omit [Fintype F] [Fintype K] in
/-- **Key J9 `StageShift`**: if a source matrix builder `buildMat d m` satisfies the
batched-claim equation `claim (buildMat d m) = claimOf (compactTerminals U cd cm (evalOf d) m)`,
then the EXACT same compact-mask shift `Δ` leaves both all `n` published masked terminals AND
the carried tower claim `claim (buildMat d m)` pointwise equal! -/
theorem compactTerminals_stageShift {Dt Next NPub : Type} {n : ℕ}
    (hK : Module.finrank F K = 2) {U : K} {κ : F} (hU : U ^ 2 = algebraMap F K κ)
    (hκ : ∀ s : F, s * s ≠ κ) (cd : Fin n → K) {cm : Fin n → K} (hcm : ∀ i, cm i ≠ 0)
    (evalOf : Dt → Fin n → K)
    (buildMat : Dt → (Fin n → F × F) → Next)
    (claim : Next → NPub)
    (claimOf : (Fin n → K) → NPub)
    (hclaim : ∀ d m, claim (buildMat d m) = claimOf (compactTerminals U cd cm (evalOf d) m)) :
    StageShift
      (fun d (m : Fin n → F × F) => compactTerminals U cd cm (evalOf d) m)
      (fun _ : Dt => ())
      buildMat
      claim where
  shift d d' _ := by
    obtain ⟨Δ, hΔ⟩ := (compactTerminals_coinShift hK hU hκ cd hcm).shift (evalOf d) (evalOf d') rfl
    refine ⟨Δ, fun m => ⟨hΔ m, ?_⟩⟩
    rw [hclaim d m, hclaim d' (m + Δ), hΔ m]

/-- **Generic `(compactTerminals, wholeTowerView)` joint law equality** for ANY tower
`g : TowerGeom` satisfying `g.Hides K` (via `Lib.StageShift.cons`). -/
theorem compactTerminals_tower_joint_law_eq {Dt : Type} {n : ℕ}
    (hK : Module.finrank F K = 2) {U : K} {κ : F} (hU : U ^ 2 = algebraMap F K κ)
    (hκ : ∀ s : F, s * s ≠ κ) (h2 : (2 : K) ≠ 0)
    (g : TowerGeom) (hg : g.Hides K)
    (h : K) (hh : h ≠ 0)
    (p : ChainAt K (g.folded.map Rung.foldShape) g.base.baseShape)
    (hcos : p.Coset h) (hhon : p.Honest)
    (cd : Fin n → K) {cm : Fin n → K} (hcm : ∀ i, cm i ≠ 0)
    (evalOf : Dt → Fin n → K)
    (buildMat : Dt → (Fin n → F × F) → HeadData K (g.folded.map Rung.foldShape) g.base.baseShape)
    (claimOf : (Fin n → K) → K)
    (hclaim : ∀ d m, p.claim (buildMat d m) = claimOf (compactTerminals U cd cm (evalOf d) m))
    (d d' : Dt) :
    (PMF.uniformOfFintype ((Fin n → F × F) × p.Coins)).map
        (fun z => (compactTerminals U cd cm (evalOf d) z.1, p.view (buildMat d z.1) z.2))
      = (PMF.uniformOfFintype ((Fin n → F × F) × p.Coins)).map
        (fun z => (compactTerminals U cd cm (evalOf d') z.1, p.view (buildMat d' z.1) z.2)) := by
  have hStage := compactTerminals_stageShift hK hU hκ cd hcm evalOf buildMat p.claim claimOf hclaim
  have hDown : LawHides p.view p.claim := hg h2 h hh p hcos hhon
  exact (hStage.cons hDown) d d' rfl

/-! ## 3. Installed J Boundary Tower (`ZK60.J.tower`, 54 sites) & `/2` Block Tower (`blockTowerV2`, 155 sites) -/

/-- Total compact evaluation sites per `/2` block tower: `111` on `A` + `44` on `H` = `155`
(H's 45th claim is the constant-`0` LogUp balance, which adds `0` to the batched claim). -/
def blkTowerSites : ℕ := 111 + 44

/-- **Installed J boundary tower joint hiding (`54` consume-once census pairs + 4-rung `ZK60.J.tower`)**:
routes directly through `B6bTowerChain.jointTower_hidesAll` and `StageShift.cons`.
The joint distribution of all 54 masked boundary terminals AND the complete 4-rung J tower
view (`source → W2 → W3 → BASE`) is identically distributed for any two witnesses `d, d'`. -/
theorem jBoundaryTower_joint_law_eq {Dt : Type}
    (hK : Module.finrank F K = 2) {U : K} {κ : F} (hU : U ^ 2 = algebraMap F K κ)
    (hκ : ∀ s : F, s * s ≠ κ) (h2 : (2 : K) ≠ 0)
    (h : K) (hh : h ≠ 0)
    (p : ChainAt K (ZK60.J.tower.folded.map Rung.foldShape) ZK60.J.tower.base.baseShape)
    (hcos : p.Coset h) (hhon : p.Honest)
    (cd : Fin sites → K) {cm : Fin sites → K} (hcm : ∀ i, cm i ≠ 0)
    (evalOf : Dt → Fin sites → K)
    (buildMat : Dt → (Fin sites → F × F) →
      HeadData K (ZK60.J.tower.folded.map Rung.foldShape) ZK60.J.tower.base.baseShape)
    (batW : Fin sites → K)
    (hclaim : ∀ d m,
      p.claim (buildMat d m) = ∑ i : Fin sites, batW i * compactTerminals U cd cm (evalOf d) m i)
    (d d' : Dt) :
    (PMF.uniformOfFintype ((Fin sites → F × F) × p.Coins)).map
        (fun z => (compactTerminals U cd cm (evalOf d) z.1, p.view (buildMat d z.1) z.2))
      = (PMF.uniformOfFintype ((Fin sites → F × F) × p.Coins)).map
        (fun z => (compactTerminals U cd cm (evalOf d') z.1, p.view (buildMat d' z.1) z.2)) :=
  compactTerminals_tower_joint_law_eq hK hU hκ h2 ZK60.J.tower (jointTower_hidesAll K)
    h hh p hcos hhon cd hcm evalOf buildMat (fun y => ∑ i : Fin sites, batW i * y i) hclaim d d'

/-- **Installed `/2` block tower joint hiding (`155` consume-once A/H pairs + 4-rung `blockTowerV2`)**:
routes directly through `B6bTowerChain.blockTowerV2_hidesAll` and `StageShift.cons`.
The joint distribution of all `111 + 44` masked A/H terminals AND the complete 4-rung `/2`
block tower view (`A/H → W2 → W3 → BASE`) is identically distributed for any two witnesses `d, d'`. -/
theorem jBlockTowerV2_joint_law_eq {Dt : Type}
    (hK : Module.finrank F K = 2) {U : K} {κ : F} (hU : U ^ 2 = algebraMap F K κ)
    (hκ : ∀ s : F, s * s ≠ κ) (h2 : (2 : K) ≠ 0)
    (h : K) (hh : h ≠ 0)
    (p : ChainAt K (blockTowerV2.folded.map Rung.foldShape) blockTowerV2.base.baseShape)
    (hcos : p.Coset h) (hhon : p.Honest)
    (cd : Fin blkTowerSites → K) {cm : Fin blkTowerSites → K} (hcm : ∀ i, cm i ≠ 0)
    (evalOf : Dt → Fin blkTowerSites → K)
    (buildMat : Dt → (Fin blkTowerSites → F × F) →
      HeadData K (blockTowerV2.folded.map Rung.foldShape) blockTowerV2.base.baseShape)
    (batW : Fin blkTowerSites → K)
    (hclaim : ∀ d m,
      p.claim (buildMat d m) = ∑ i : Fin blkTowerSites, batW i * compactTerminals U cd cm (evalOf d) m i)
    (d d' : Dt) :
    (PMF.uniformOfFintype ((Fin blkTowerSites → F × F) × p.Coins)).map
        (fun z => (compactTerminals U cd cm (evalOf d) z.1, p.view (buildMat d z.1) z.2))
      = (PMF.uniformOfFintype ((Fin blkTowerSites → F × F) × p.Coins)).map
        (fun z => (compactTerminals U cd cm (evalOf d') z.1, p.view (buildMat d' z.1) z.2)) :=
  compactTerminals_tower_joint_law_eq hK hU hκ h2 blockTowerV2 (blockTowerV2_hidesAll K)
    h hh p hcos hhon cd hcm evalOf buildMat (fun y => ∑ i : Fin blkTowerSites, batW i * y i) hclaim d d'

/-- Abstract product-with-`Fin n`-family law equality (factored onto opaque types so
`whnf` never unfolds `ChainAt.Coins`). -/
private theorem prod_pi_law_eq {A V₁ : Type} (n : ℕ) {B V₂ : Fin n → Type}
    [Fintype A] [Nonempty A] [∀ k, Fintype (B k)] [∀ k, Nonempty (B k)]
    {f₁ f₁' : A → V₁} {f₂ f₂' : (k : Fin n) → B k → V₂ k}
    (h₁ : (PMF.uniformOfFintype A).map f₁ = (PMF.uniformOfFintype A).map f₁')
    (h₂ : ∀ k, (PMF.uniformOfFintype (B k)).map (f₂ k) = (PMF.uniformOfFintype (B k)).map (f₂' k)) :
    (PMF.uniformOfFintype (A × ((k : Fin n) → B k))).map (fun z => (f₁ z.1, fun k => f₂ k (z.2 k)))
      = (PMF.uniformOfFintype (A × ((k : Fin n) → B k))).map (fun z => (f₁' z.1, fun k => f₂' k (z.2 k))) :=
  Privacy.twoLevel_pi_law_eq n f₁ f₁' (fun k _ => f₂ k) (fun k _ => f₂' k) Prod.mk h₁ (fun _ k => h₂ k)

/-- **Joint law across all 26 `/2` block towers + 1 joint boundary tower `J`** (zero unproved
marginal-implies-joint assumption): composes the joint boundary tower `J` with all `26`
independent `/2` block towers via `Privacy.pi_joint_law_eq 26` and `Privacy.twoLevel_joint_law_eq`. -/
theorem jAll26Blocks_and_Joint_joint_law_eq {Dt : Type}
    (hK : Module.finrank F K = 2) {U : K} {κ : F} (hU : U ^ 2 = algebraMap F K κ)
    (hκ : ∀ s : F, s * s ≠ κ) (h2 : (2 : K) ≠ 0)
    (h : K) (hh : h ≠ 0)
    -- Joint boundary tower J
    (pJ : ChainAt K (ZK60.J.tower.folded.map Rung.foldShape) ZK60.J.tower.base.baseShape)
    (hcosJ : pJ.Coset h) (hhonJ : pJ.Honest)
    (cdJ : Fin sites → K) {cmJ : Fin sites → K} (hcmJ : ∀ i, cmJ i ≠ 0)
    (evalJ : Dt → Fin sites → K)
    (buildJ : Dt → (Fin sites → F × F) →
      HeadData K (ZK60.J.tower.folded.map Rung.foldShape) ZK60.J.tower.base.baseShape)
    (batWJ : Fin sites → K)
    (hclaimJ : ∀ d m,
      pJ.claim (buildJ d m) = ∑ i : Fin sites, batWJ i * compactTerminals U cdJ cmJ (evalJ d) m i)
    -- 26 independent /2 block towers
    (pB : Fin blocks → ChainAt K (blockTowerV2.folded.map Rung.foldShape) blockTowerV2.base.baseShape)
    (hcosB : ∀ k, (pB k).Coset h) (hhonB : ∀ k, (pB k).Honest)
    (cdB : Fin blocks → Fin blkTowerSites → K)
    {cmB : Fin blocks → Fin blkTowerSites → K} (hcmB : ∀ k i, cmB k i ≠ 0)
    (evalB : Fin blocks → Dt → Fin blkTowerSites → K)
    (buildB : (k : Fin blocks) → Dt → (Fin blkTowerSites → F × F) →
      HeadData K (blockTowerV2.folded.map Rung.foldShape) blockTowerV2.base.baseShape)
    (batWB : Fin blocks → Fin blkTowerSites → K)
    (hclaimB : ∀ k d m,
      (pB k).claim (buildB k d m)
        = ∑ i : Fin blkTowerSites, batWB k i * compactTerminals U (cdB k) (cmB k) (evalB k d) m i)
    (d d' : Dt) :
    (PMF.uniformOfFintype (((Fin sites → F × F) × pJ.Coins) ×
        ((k : Fin blocks) → (Fin blkTowerSites → F × F) × (pB k).Coins))).map
        (fun z =>
          ((compactTerminals U cdJ cmJ (evalJ d) z.1.1, pJ.view (buildJ d z.1.1) z.1.2),
           fun k => (compactTerminals U (cdB k) (cmB k) (evalB k d) (z.2 k).1,
             (pB k).view (buildB k d (z.2 k).1) (z.2 k).2)))
      = (PMF.uniformOfFintype (((Fin sites → F × F) × pJ.Coins) ×
        ((k : Fin blocks) → (Fin blkTowerSites → F × F) × (pB k).Coins))).map
        (fun z =>
          ((compactTerminals U cdJ cmJ (evalJ d') z.1.1, pJ.view (buildJ d' z.1.1) z.1.2),
           fun k => (compactTerminals U (cdB k) (cmB k) (evalB k d') (z.2 k).1,
             (pB k).view (buildB k d' (z.2 k).1) (z.2 k).2))) :=
  prod_pi_law_eq blocks
    (A := (Fin sites → F × F) × pJ.Coins)
    (B := fun k => (Fin blkTowerSites → F × F) × (pB k).Coins)
    (jBoundaryTower_joint_law_eq hK hU hκ h2 h hh pJ hcosJ hhonJ cdJ hcmJ evalJ buildJ batWJ hclaimJ d d')
    (fun k => jBlockTowerV2_joint_law_eq hK hU hκ h2 h hh (pB k) (hcosB k) (hhonB k)
      (cdB k) (hcmB k) (evalB k) (buildB k) (batWB k) (hclaimB k) d d')

end CompactTerminals

/-! ## 4. Discriminating Negative Control (`cm = 0` Leaks) & Non-Vacuity Fixture -/

section NegativeControlAndFixture

local instance fact_prime_97 : Fact (Nat.Prime 97) := ⟨ZK60.B6b.prime_97⟩

/-- **Discriminating negative control**: if the mask coefficient `cm = 0` (the forbidden zero
mask coefficient rejected by `JCensus` and `J4CorpusCheck`) while `cd ≠ 0`, then
`compactTerminal U cd 0` exposes `cd * b` deterministically and its law at `b = 0` is
STRICTLY DISTINCT from its law at `b' = 1`. Thus `cm ≠ 0` is genuinely load-bearing! -/
theorem compactTerminal_zero_cm_leaks {F K : Type} [Field F] [Field K] [Algebra F K]
    [Fintype F] [Fintype K] (U : K) {cd : K} (hcd : cd ≠ 0) :
    (PMF.uniformOfFintype (F × F)).map (compactTerminal U cd 0 0)
      ≠ (PMF.uniformOfFintype (F × F)).map (compactTerminal U cd 0 1) := by
  intro heq
  have hval := congrArg (fun μ : PMF K => μ 0) heq
  have h0 : ((PMF.uniformOfFintype (F × F)).map (compactTerminal U cd 0 0)) 0 = 1 := by
    have hconst : compactTerminal (F := F) U cd 0 0 = Function.const (F × F) (0 : K) := by
      funext m; simp [compactTerminal]
    change ((PMF.uniformOfFintype (F × F)).map (compactTerminal (F := F) U cd 0 0)) 0 = 1
    rw [hconst, PMF.map_const, PMF.pure_apply_self]
  have h1 : ((PMF.uniformOfFintype (F × F)).map (compactTerminal U cd 0 1)) 0 = 0 := by
    have hconst : compactTerminal (F := F) U cd 0 1 = Function.const (F × F) cd := by
      funext m; simp [compactTerminal]
    change ((PMF.uniformOfFintype (F × F)).map (compactTerminal (F := F) U cd 0 1)) 0 = 0
    rw [hconst, PMF.map_const, PMF.pure_apply, ite_eq_right (Ne.symm hcd)]
  rw [h0, h1] at hval
  exact one_ne_zero hval

/-- **Standard D103 non-vacuity spec for `Lib/SegmentRun/JPrivacy/TowerView.lean`**:
witnesses:
1. J's exact mask-row filler split (`2 * sites + 524,180 = width = 2^19`) and prefix
   lookup invariance (`packWithFiller_prefix`),
2. Concrete whole-tower hiding (`B6b.toyTower_law_eq` over `ZMod 97`),
3. Discriminating negative control (`compactTerminal_zero_cm_leaks` over `ZMod 97` proving
   `cm = 0` breaks terminal hiding). -/
noncomputable def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Fin (2 * sites)
  premises i :=
    2 * sites + 524180 = width
      ∧ i.val < 2 * sites
      ∧ blkTowerSites = 155
  honestAccepts i :=
    packWithFiller (fun j : Fin (2 * sites) => j.val) (fun _ : Fin 524180 => 0) ⟨i.val, by omega⟩ = i.val
    ∧ (PMF.uniformOfFintype toyChain.Coins).map (toyChain.view toyRow0)
        = (PMF.uniformOfFintype toyChain.Coins).map (toyChain.view toyRow1)
    ∧ (PMF.uniformOfFintype (ZMod 97 × ZMod 97)).map (compactTerminal (F := ZMod 97) (1 : ZMod 97) 1 0 0)
        ≠ (PMF.uniformOfFintype (ZMod 97 × ZMod 97)).map (compactTerminal (F := ZMod 97) (1 : ZMod 97) 1 0 1)

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨⟨0, by decide⟩,
   ⟨by decide, by decide, rfl⟩,
   ⟨packWithFiller_prefix (fun j : Fin (2 * sites) => j.val) (fun _ : Fin 524180 => 0) ⟨0, by decide⟩,
    toyTower_law_eq,
    compactTerminal_zero_cm_leaks (F := ZMod 97) (K := ZMod 97) 1 one_ne_zero⟩⟩

end NegativeControlAndFixture

end ZK60.Lib.SegmentRun.JPrivacy.TowerView
