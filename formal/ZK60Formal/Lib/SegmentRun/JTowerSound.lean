/-
D102 step 7, lane J7 tower soundness, bridge B1 (D63, profile J `w16b6j-dev-v1`): **J's block event `evFirst`
(`JRunSound.lean`) reduced to the first rung's source statement on the extracted table.**

`jrun_knowledge_m5` (`JRunProf.lean`) asks `hFirst : ∀ k < 26, prH (evFirst U key domain hs hL k (bi k)) ≤ εfirst k`.
`evFirst` is J's block verifier's acceptance (`JAccW`) with the W2 event `bi.W2Good` and `¬ TowerTrue` of the block's
claim semantics `bi.csX`. `TowerTrue` reads `csX` only on the A and H commitments (`towerTrue_congr`), so a hypothesis
on `csX` at `.a` and `.h` alone is enough; `.inp` and `.out` stay free for the run's IO semantics (`hcsIO`).

**What is proved.**
* `towerTrue_congr`: `TowerTrue` depends only on the claim semantics at `.a` and `.h`.
* `CsTie`: the hypothesis that `bi.csX`, on `.a` and `.h`, is the claims' coefficient tables `coef` dotted with the
  DECODING of an extracted table `Vx cuts roots` (`firstCsX`, `B6bFirstExtract.lean`). `tieCsX`, `tieCsX_tie`,
  `tieCsX_io`: it is inhabited for every `coef`, `enc`, `e`, `Vx` and EVERY IO semantics `io` (the IO part is kept).
* `not_src_of_not_tower`, **`evFirst_sub_src`**, **`hFirst_of_src`**: under `CsTie`, `evFirst` implies `evFirstSrc`
  (the same acceptance and W2 event, with the bind's statement `FirstSrcGood` FALSE of the extracted table for the
  tower's claims `towerC`/`towerV`), so any bound on `prH evFirstSrc` is a bound on `prH evFirst` (`hFirst`).
* Fixture `src_fixture`: for every block parameters `P` and any `U` with `U² = 7`, one A claim of value `U` and zero
  coefficient tables make `TowerTrue` false and, through `not_src_of_not_tower`, the reduced event's statement false:
  the reduced event's third conjunct has a member.
* Ruling-flag fixtures (R1 in the lane record): `evLater_empty_of_true` (with `W2Good := True`, `prH evLater = 0`) and
  `evFirst_empty_of_false` (with `W2Good := False`, `prH evFirst = 0`): the split of the tower's term between `hFirst`
  and `hLater` is entirely the choice of the free field `W2Good`, so neither premise is meaningful until `W2Good` is
  fixed to the W2 rung's `Good` (bridge B6).

No new probability bound here: B1 is a pointwise inclusion and its probability transfer. The Fiat–Shamir bound on
`prH evFirstSrc` is bridge B5.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.JRunSound
import ZK60Formal.B6bFirstExtract
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false

namespace ZK60.Lib.SegmentRun.JTower

open ZK60.Sound
open ZK60.Exec
open ZK60.Exec.Block
open ZK60.J.Blk
open ZK60.J.Run
open ZK60.Circuit (GF)
open scoped ENNReal

/-! ## 1. `TowerTrue` reads only A and H -/

section Congr

variable {K : Type} [Field K] [Algebra GF K]

/-- `TowerTrue` depends on the claim semantics only at the A and H commitments. -/
theorem towerTrue_congr (U : K) (P : BlockParams) (cs cs' : Cm → Block.ZClaim → K) (acc : Acc)
    (ha : ∀ c, cs .a c = cs' .a c) (hh : ∀ c, cs .h c = cs' .h c) :
    TowerTrue U P cs acc ↔ TowerTrue U P cs' acc := by
  unfold TowerTrue
  simp only [ha, hh]

end Congr

/-! ## 2. The tie of `csX` to the extracted table, and its witness -/

section Tie

variable {K : Type} [Field K] [Algebra GF K] {L : ℕ} {μ ι : Type} [Fintype μ] [Fintype ι] {kr : ℕ}

/-- **The tie**: on `.a` and `.h`, the claim semantics `csX` is the claims' coefficient tables dotted with the decoding
of the extracted table `Vx cuts roots`. -/
def CsTie (coef : Cm → Block.ZClaim → (Fin kr → Bool) → μ → K) (enc : (μ → K) →ₗ[K] (ι → K)) (e : ℕ)
    (Vx : Cuts3 L → RootsO → (Fin kr → Bool) → ι → K) (csX : Cuts3 L → RootsO → Cm → Block.ZClaim → K) : Prop :=
  ∀ cu rt c, csX cu rt .a c = firstCsX coef (decodeRows enc e (Vx cu rt)) .a c
    ∧ csX cu rt .h c = firstCsX coef (decodeRows enc e (Vx cu rt)) .h c

/-- The claim semantics built from the extracted table on A and H, and from any IO semantics `io` on IN and OUT. -/
noncomputable def tieCsX (coef : Cm → Block.ZClaim → (Fin kr → Bool) → μ → K) (enc : (μ → K) →ₗ[K] (ι → K)) (e : ℕ)
    (Vx : Cuts3 L → RootsO → (Fin kr → Bool) → ι → K) (io : Cuts3 L → RootsO → Cm → Block.ZClaim → K) :
    Cuts3 L → RootsO → Cm → Block.ZClaim → K :=
  fun cu rt cm c => match cm with
    | .a => firstCsX coef (decodeRows enc e (Vx cu rt)) .a c
    | .h => firstCsX coef (decodeRows enc e (Vx cu rt)) .h c
    | .inp => io cu rt .inp c
    | .out => io cu rt .out c

omit [Algebra GF K] in
/-- **`CsTie` is inhabited**: `tieCsX` meets it, for every `coef`, `enc`, `e`, `Vx` and `io`. -/
theorem tieCsX_tie (coef : Cm → Block.ZClaim → (Fin kr → Bool) → μ → K) (enc : (μ → K) →ₗ[K] (ι → K)) (e : ℕ)
    (Vx : Cuts3 L → RootsO → (Fin kr → Bool) → ι → K) (io : Cuts3 L → RootsO → Cm → Block.ZClaim → K) :
    CsTie coef enc e Vx (tieCsX coef enc e Vx io) :=
  fun _ _ _ => ⟨rfl, rfl⟩

omit [Algebra GF K] in
/-- `tieCsX` keeps the IO semantics: the run's `hcsIO` form is not constrained by the tie. -/
theorem tieCsX_io (coef : Cm → Block.ZClaim → (Fin kr → Bool) → μ → K) (enc : (μ → K) →ₗ[K] (ι → K)) (e : ℕ)
    (Vx : Cuts3 L → RootsO → (Fin kr → Bool) → ι → K) (io : Cuts3 L → RootsO → Cm → Block.ZClaim → K)
    (cu : Cuts3 L) (rt : RootsO) (c : Block.ZClaim) :
    tieCsX coef enc e Vx io cu rt .inp c = io cu rt .inp c ∧ tieCsX coef enc e Vx io cu rt .out c = io cu rt .out c :=
  ⟨rfl, rfl⟩

/-- **Pointwise**: under the tie, a false tower claim makes the bind's statement false of the extracted table. -/
theorem not_src_of_not_tower (U : K) (coef : Cm → Block.ZClaim → (Fin kr → Bool) → μ → K)
    (enc : (μ → K) →ₗ[K] (ι → K)) (e : ℕ) (Vx : Cuts3 L → RootsO → (Fin kr → Bool) → ι → K)
    (csX : Cuts3 L → RootsO → Cm → Block.ZClaim → K) (htie : CsTie coef enc e Vx csX) (P : BlockParams) (acc : Acc)
    (cu : Cuts3 L) (rt : RootsO) (h : ¬ TowerTrue U P (csX cu rt) acc) :
    ¬ ZK60.B6b.FirstSrcGood enc e (towerC coef P acc) (towerV U P acc) (Vx cu rt) := by
  apply not_firstSrcGood_of_not_towerTrue U coef P acc enc e (Vx cu rt)
  rwa [← towerTrue_congr U P (csX cu rt) _ acc (fun c => (htie cu rt c).1) (fun c => (htie cu rt c).2)]

end Tie

/-! ## 3. `evFirst` inside the first rung's source event -/

section Event

variable {K : Type} [Field K] [Algebra GF K] {L : ℕ}
variable {S : ZK60.Block.BlockShape} {Ct Cw Cg Cj Cd Cf : Type}
variable {SrcC FP : Type} {Lay : ZK60.Layout.W16Layout S Ct Cw Cg Cj Cd Cf}
variable {μ ι : Type} [Fintype μ] [Fintype ι] {kr : ℕ}
variable (U : K) (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
  (hL : (startMsg domain).length ≤ L)

/-- **The first rung's source event of block `k`**: J's block verifier accepts with its W2 event, and the bind's
statement (`FirstSrcGood`: the extracted table close to the code and every claim the tower is handed true of its
decoding) is FALSE. -/
def evFirstSrc (coef : Cm → Block.ZClaim → (Fin kr → Bool) → μ → K) (enc : (μ → K) →ₗ[K] (ι → K)) (e : ℕ)
    (Vx : Cuts3 L → RootsO → (Fin kr → Bool) → ι → K) (k : ℕ) (bi : BlkInst K L SrcC FP S Lay) (G : QB L → Dig) :
    Prop :=
  ∃ bga rs acc, JAccW key domain bi.jp k bi.hdrLen G (bi.A.run G) bga rs acc ∧ bi.W2Good G
    ∧ ¬ ZK60.B6b.FirstSrcGood enc e (towerC coef bi.jp.P acc) (towerV U bi.jp.P acc)
      (Vx (bcu key domain hs hL bi G) (brt bi G))

/-- **`evFirst` ⊆ the source event**, under the tie of `bi.csX` to the extracted table. -/
theorem evFirst_sub_src (coef : Cm → Block.ZClaim → (Fin kr → Bool) → μ → K) (enc : (μ → K) →ₗ[K] (ι → K))
    (e : ℕ) (Vx : Cuts3 L → RootsO → (Fin kr → Bool) → ι → K) (k : ℕ) (bi : BlkInst K L SrcC FP S Lay)
    (htie : CsTie coef enc e Vx bi.csX) (G : QB L → Dig) (h : evFirst U key domain hs hL k bi G) :
    evFirstSrc U key domain hs hL coef enc e Vx k bi G := by
  obtain ⟨bga, rs, acc, hw, hg, ht⟩ := h
  exact ⟨bga, rs, acc, hw, hg, not_src_of_not_tower U coef enc e Vx bi.csX htie bi.jp.P acc _ _ ht⟩

/-- **`hFirst` from a bound on the source event** (the probability transfer of `evFirst_sub_src`). -/
theorem hFirst_of_src (coef : Cm → Block.ZClaim → (Fin kr → Bool) → μ → K) (enc : (μ → K) →ₗ[K] (ι → K))
    (e : ℕ) (Vx : Cuts3 L → RootsO → (Fin kr → Bool) → ι → K) (k : ℕ) (bi : BlkInst K L SrcC FP S Lay)
    (htie : CsTie coef enc e Vx bi.csX) (ε : ℝ≥0∞)
    (hsrc : prH (evFirstSrc U key domain hs hL coef enc e Vx k bi) ≤ ε) :
    prH (evFirst U key domain hs hL k bi) ≤ ε :=
  le_trans (jprH_mono (evFirst_sub_src U key domain hs hL coef enc e Vx k bi htie)) hsrc

/-- **`hFirst` for all 26 blocks** from the per-block source bounds. -/
theorem hFirst_all_of_src (coef : ℕ → Cm → Block.ZClaim → (Fin kr → Bool) → μ → K) (enc : (μ → K) →ₗ[K] (ι → K))
    (e : ℕ) (Vx : ℕ → Cuts3 L → RootsO → (Fin kr → Bool) → ι → K) (bi : ℕ → BlkInst K L SrcC FP S Lay)
    (htie : ∀ k < ZK60.J.blocks, CsTie (coef k) enc e (Vx k) (bi k).csX) (εfirst : ℕ → ℝ≥0∞)
    (hsrc : ∀ k < ZK60.J.blocks, prH (evFirstSrc U key domain hs hL (coef k) enc e (Vx k) k (bi k)) ≤ εfirst k) :
    ∀ k < ZK60.J.blocks, prH (evFirst U key domain hs hL k (bi k)) ≤ εfirst k :=
  fun k hk => hFirst_of_src U key domain hs hL (coef k) enc e (Vx k) k (bi k) (htie k hk) (εfirst k) (hsrc k hk)

end Event

/-! ## 4. Fixtures -/

section Fixture

variable {K : Type} [Field K] [Algebra GF K]

/-- `U ≠ 0` when `U² = 7`. -/
theorem u_ne_zero_of_sq (U : K) (hU : U ^ 2 = algebraMap GF K 7) : U ≠ 0 := by
  intro h0
  rw [h0, zero_pow two_ne_zero] at hU
  have h7 : algebraMap GF K 7 = algebraMap GF K 0 := by rw [← hU, map_zero]
  exact seven_ne_zero_GF ((algebraMap GF K).injective h7)

/-- The fixture's accumulator: one A claim of value `U` (`fp2U`) and nothing else. -/
def fixAcc : Acc := { claims := { a := [⟨[], fp2U⟩] } }

/-- **Failure fixture**, for any `U ≠ 0` (member of the reduced event's statement part): for EVERY block parameters
`P` (so at J's installed ones), with zero coefficient tables (every claim's semantics `0`) and one A claim of value
`U` (`fp2U`), `TowerTrue` fails, and through `not_src_of_not_tower` the bind's statement is false of the extracted
table. -/
theorem src_fixture_ne {L : ℕ} {μ ι : Type} [Fintype μ] [Fintype ι] {kr : ℕ} (U : K) (hU0 : U ≠ 0)
    (enc : (μ → K) →ₗ[K] (ι → K)) (e : ℕ)
    (Vx : Cuts3 L → RootsO → (Fin kr → Bool) → ι → K) (io : Cuts3 L → RootsO → Cm → Block.ZClaim → K)
    (P : BlockParams) (cu : Cuts3 L) (rt : RootsO) :
    ¬ TowerTrue U P (tieCsX (fun _ _ _ _ => 0) enc e Vx io cu rt) fixAcc
      ∧ ¬ ZK60.B6b.FirstSrcGood enc e (towerC (fun _ _ _ _ => 0) P fixAcc) (towerV U P fixAcc) (Vx cu rt) := by
  have hnt : ¬ TowerTrue U P (tieCsX (fun _ _ _ _ => 0) enc e Vx io cu rt) fixAcc := by
    intro ht
    have h1 := ht.1 ⟨[], fp2U⟩ (List.mem_singleton_self _)
    have h0 : tieCsX (fun _ _ _ _ => (0 : K)) enc e Vx io cu rt .a ⟨[], fp2U⟩ = 0 := by
      simp [tieCsX, firstCsX, ZK60.B6b.firstDot]
    rw [h0, toK_fp2U] at h1
    exact hU0 h1.symm
  exact ⟨hnt, not_src_of_not_tower U (fun _ _ _ _ => 0) enc e Vx _ (tieCsX_tie _ enc e Vx io) P fixAcc cu rt hnt⟩

/-- **Failure fixture** at J's field (`U² = 7`). -/
theorem src_fixture {L : ℕ} {μ ι : Type} [Fintype μ] [Fintype ι] {kr : ℕ} (U : K)
    (hU : U ^ 2 = algebraMap GF K 7) (enc : (μ → K) →ₗ[K] (ι → K)) (e : ℕ)
    (Vx : Cuts3 L → RootsO → (Fin kr → Bool) → ι → K) (io : Cuts3 L → RootsO → Cm → Block.ZClaim → K)
    (P : BlockParams) (cu : Cuts3 L) (rt : RootsO) :
    ¬ TowerTrue U P (tieCsX (fun _ _ _ _ => 0) enc e Vx io cu rt) fixAcc
      ∧ ¬ ZK60.B6b.FirstSrcGood enc e (towerC (fun _ _ _ _ => 0) P fixAcc) (towerV U P fixAcc) (Vx cu rt) :=
  src_fixture_ne U (u_ne_zero_of_sq U hU) enc e Vx io P cu rt

end Fixture

/-! ## 5. Ruling flag R1: the split between `hFirst` and `hLater` is the free field `W2Good` -/

section Split

variable {K : Type} [Field K] [Algebra GF K] {L : ℕ}
variable {S : ZK60.Block.BlockShape} {Ct Cw Cg Cj Cd Cf : Type}
variable {SrcC FP : Type} {Lay : ZK60.Layout.W16Layout S Ct Cw Cg Cj Cd Cf}

theorem prH_false_zero {Q D : Type} [Fintype Q] [DecidableEq Q] [Fintype D] [Nonempty D] :
    prH (fun _ : Q → D => False) = 0 := by
  unfold prH
  simp

/-- With `W2Good := True`, `evLater` is empty: `hLater` holds at `0` whatever the tower. -/
theorem evLater_empty_of_true (key : Option Dig) (domain : List UInt8) (k : ℕ)
    (bi : BlkInst K L SrcC FP S Lay) (hW : ∀ G, bi.W2Good G) :
    prH (evLater (K := K) key domain k bi) = 0 := by
  refine le_antisymm (le_trans (jprH_mono fun G h => ?_) (le_of_eq prH_false_zero)) bot_le
  obtain ⟨_, _, _, _, hn⟩ := h
  exact hn (hW G)

/-- With `W2Good := False`, `evFirst` is empty: `hFirst` holds at `0` whatever the tower. -/
theorem evFirst_empty_of_false (U : K) (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L) (k : ℕ)
    (bi : BlkInst K L SrcC FP S Lay) (hW : ∀ G, ¬ bi.W2Good G) :
    prH (evFirst U key domain hs hL k bi) = 0 := by
  refine le_antisymm (le_trans (jprH_mono fun G h => ?_) (le_of_eq prH_false_zero)) bot_le
  obtain ⟨_, _, _, _, hg, _⟩ := h
  exact hW G hg

end Split

end ZK60.Lib.SegmentRun.JTower

namespace ZK60.Lib.SegmentRun.JTowerSound

open ZK60.Exec ZK60.Exec.Block ZK60.J.Blk ZK60.J.Run ZK60.Lib.SegmentRun.JTower
open ZK60.Circuit (GF)

/-- The fixture's zero coefficient tables (`kr = 0`, `μ = Fin 1`). -/
abbrev nvCoef : Cm → Block.ZClaim → (Fin 0 → Bool) → Fin 1 → GF := fun _ _ _ _ => 0
/-- The fixture's code: the identity on `Fin 1 → GF`. -/
abbrev nvEnc : (Fin 1 → GF) →ₗ[GF] (Fin 1 → GF) := LinearMap.id
/-- The fixture's extracted table: zero. -/
abbrev nvVx : Cuts3 0 → RootsO → (Fin 0 → Bool) → Fin 1 → GF := fun _ _ _ _ => 0
/-- The fixture's IO semantics: zero. -/
abbrev nvIo : Cuts3 0 → RootsO → Cm → Block.ZClaim → GF := fun _ _ _ _ => 0

/-- The component's non-vacuity (gate convention): one concrete instance over the Goldilocks field (`μ = ι = Fin 1`,
`enc = id`, the zero table, zero coefficient tables, `U = 1`) whose tie `CsTie` HOLDS (premise) and on which, for
every block parameters `P`, a false tower claim makes the bind's statement false (`src_fixture_ne`, the reduced
event's third conjunct inhabited). -/
noncomputable def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := CsTie nvCoef nvEnc 0 nvVx (tieCsX nvCoef nvEnc 0 nvVx nvIo)
  honestAccepts _ := ∀ P : BlockParams,
    ¬ TowerTrue (1 : GF) P (tieCsX nvCoef nvEnc 0 nvVx nvIo ([], [], []) (none, none, none)) fixAcc
      ∧ ¬ ZK60.B6b.FirstSrcGood nvEnc 0 (towerC nvCoef P fixAcc) (towerV (1 : GF) P fixAcc)
        (nvVx ([], [], []) (none, none, none))

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨(), tieCsX_tie nvCoef nvEnc 0 nvVx nvIo,
    fun P => src_fixture_ne (1 : GF) one_ne_zero nvEnc 0 nvVx nvIo P ([], [], []) (none, none, none)⟩

end ZK60.Lib.SegmentRun.JTowerSound
