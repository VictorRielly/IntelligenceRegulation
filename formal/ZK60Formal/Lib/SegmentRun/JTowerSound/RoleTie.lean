/-
D102 step 7, lane J7 tower soundness, the tie decoded PER ROLE over `GF` (Neon ruling 2026-12-05T05:05:00Z, option
(a) of the J7 closure lane's tie finding, log 2026-12-05T04:54:04Z).

`CsTie` (`JTowerSound.lean`) reads a claim on `.a`/`.h` through `decodeRows enc e (Vx cu rt)`: ONE `K`-decoding of the
JOINT extracted table (A's rows, then H's). `closeTable` is joint (one column set for every row, else `0`), so A's
decoded rows depend on H's rows (finding F1), and over `K` the decoding of a base table need not be base (F2). This
file adds the per-role tie the closure lane's `bi` constructor reads instead (the old `CsTie`, `tieCsX` are kept
unchanged for the files that still read them):

* `roleDec isA encG e VA VH`: the rows `isA` marks are the `GF`-decoding of the A table `VA` (embedded in `K`), the
  others the `GF`-decoding of the H table `VH`. **`CsTieR`**, **`tieCsXR`** (the constructor), `tieCsXR_tie`,
  `tieCsXR_io`: the tie with this decoding.
* `ExtCode encK encG e` (the `K`-code is the `GF`-code with its scalars extended, injective, of minimum distance
  `d > 2e`: properties of the installed code alone, e.g. `BlockJoinGF.lean`'s `encLin_map_base`), `RoleSplit isA VG
  VA VH` (`VA` is `VG`'s `isA` rows, zero elsewhere; `VH` the other rows).
* **`decodeRows_role`** (the restriction/uniqueness lemma): when the embedded joint table is close over `K`, its
  `K`-decoding IS `roleDec` (A's rows decoded from A's table alone, H's from H's, each over `GF`). Proof: the
  `GF`-projection of the closest `K`-codewords (`form_comp_mem` with a retraction of `algebraMap`) is a `GF`-codeword
  table agreeing on the same columns; each role table is close over `GF` with its masked table, and `K`-uniqueness
  (`Close.unique`) identifies every closest table.
* **`not_src_of_not_towerR`**, **`evFirst_sub_srcR`**, **`hFirst_of_srcR`**, `hFirst_all_of_srcR`: the B1 reduction
  with the per-role tie: `evFirst ⊆ evFirstSrc` (the joint `K` event `first_fs` bounds is unchanged).
* J's instance: `isAJ kr nA` (rows below `nA`), **`VxAJ`** (the A table: `VxJ` over `GF` at `(cu.1, [], [])`,
  `(rt.1, none, none)`, a function of the A cut and root BY DEFINITION), **`VxHJ`** (the H rows of `VxJ` over `GF`),
  **`vxJ_lift`** (`VxJ` over `K` is the embedding of `VxJ` over `GF`), **`vxJ_roleSplit`**, **`hFirst_of_srcJ`**.

No new probability bound (inclusion and transfer). Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JTowerSound.Vx

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JTower

open ZK60.Sound Code
open ZK60.Exec
open ZK60.Exec.Block
open ZK60.J.Blk
open ZK60.J.Run
open ZK60.B6b.TowerExec (Role srcTab)
open ZK60.Circuit (GF)
open scoped ENNReal

/-! ## 1. The code: `K` extends `GF` -/

section Code

variable {K : Type} [Field K] [Algebra GF K] {μ ι κ : Type} [Fintype μ] [DecidableEq μ] [Fintype ι]

/-- A `GF`-linear retraction of `algebraMap GF K`. -/
theorem exists_retractGF : ∃ π : K →ₗ[GF] GF, ∀ a : GF, π (algebraMap GF K a) = a := by
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero GF (one_ne_zero : (1 : K) ≠ 0)
  refine ⟨(φ 1)⁻¹ • φ, fun a => ?_⟩
  rw [LinearMap.smul_apply, Algebra.algebraMap_eq_smul_one, map_smul, smul_eq_mul, smul_eq_mul, mul_comm a,
    ← mul_assoc, inv_mul_cancel₀ hφ, one_mul]

/-- **The `K`-code is the `GF`-code with its scalars extended**: the encoder over `K` maps an embedded `GF` message to
the embedded `GF` codeword (`hext`), is injective, and has minimum distance `d > 2e`. Properties of the installed code
alone (no adversary, no event). -/
def ExtCode (encK : (μ → K) →ₗ[K] (ι → K)) (encG : (μ → GF) →ₗ[GF] (ι → GF)) (e : ℕ) : Prop :=
  (∀ x, encK (liftWord K x) = liftWord K (encG x)) ∧ Function.Injective encK
    ∧ ∃ d, MinDist (LinearMap.range encK) d ∧ 2 * e < d

/-- The `K`-code lies in the extension of the `GF`-code. -/
theorem range_le_extendCode (encK : (μ → K) →ₗ[K] (ι → K)) (encG : (μ → GF) →ₗ[GF] (ι → GF))
    (hext : ∀ x, encK (liftWord K x) = liftWord K (encG x)) :
    LinearMap.range encK ≤ extendCode K (LinearMap.range encG) := by
  rintro _ ⟨y, rfl⟩
  have hy : y = ∑ t, y t • liftWord K (Pi.single t (1 : GF)) := by
    funext s
    simp [liftWord, Finset.sum_apply, Pi.single_apply, apply_ite (algebraMap GF K)]
  rw [hy, map_sum]
  refine Submodule.sum_mem _ fun t _ => ?_
  rw [map_smul, hext]
  exact Submodule.smul_mem _ _ (liftWord_mem_extendCode ⟨_, rfl⟩)

/-- **A masked role table decodes as the joint table on its rows.** If the embedded joint table `VG` is close to the
`K`-code, and `W` is `VG` on the rows `m` marks (zero elsewhere), then on those rows the `K`-decoding of the joint
table is the embedded `GF`-decoding of `W`. -/
theorem decodeRows_mask (encK : (μ → K) →ₗ[K] (ι → K)) (encG : (μ → GF) →ₗ[GF] (ι → GF)) (e : ℕ)
    (hcode : ExtCode encK encG e) (m : κ → Bool) (VG W : κ → ι → GF)
    (hW : ∀ b, W b = if m b then VG b else 0)
    (hc : Close (LinearMap.range encK) e (fun b => liftWord K (VG b))) (b : κ) (hb : m b = true) :
    decodeRows encK e (fun b => liftWord K (VG b)) b = liftWord K (decodeRows encG e W b) := by
  classical
  obtain ⟨hext, hinj, d, hd, h2⟩ := hcode
  obtain ⟨π, hπ⟩ := exists_retractGF (K := K)
  have hlift_mem : ∀ {u : ι → GF}, u ∈ LinearMap.range encG → liftWord K u ∈ LinearMap.range encK := by
    rintro _ ⟨z, rfl⟩
    exact ⟨liftWord K z, hext z⟩
  have hlinj : ∀ {u v : ι → GF}, liftWord K u = liftWord K v → u = v :=
    fun h => funext fun j => (algebraMap GF K).injective (congrFun h j)
  unfold decodeRows
  obtain ⟨hcm, S, hS, hag⟩ := closeTable_spec hc
  set c := closeTable (LinearMap.range encK) e (fun b => liftWord K (VG b)) with hcdef
  let g : κ → ι → GF := fun b j => π (c b j)
  have hg : ∀ b, g b ∈ LinearMap.range encG :=
    fun b => form_comp_mem (range_le_extendCode encK encG hext (hcm b)) π
  have hgS : ∀ j ∈ S, ∀ b, VG b j = g b j := fun j hj b => by
    have h1 := hag j hj b
    simp only [liftWord] at h1
    show VG b j = π (c b j)
    rw [← h1, hπ]
  have hcg : c = fun b => liftWord K (g b) :=
    Close.unique hd h2 hcm (fun b => hlift_mem (hg b)) hS hS (fun j hj b => hag j hj b)
      (fun j hj b => by simp only [liftWord]; rw [hgS j hj b])
  let gW : κ → ι → GF := fun b => if m b then g b else 0
  have hgW : ∀ b, gW b ∈ LinearMap.range encG := fun b => by
    by_cases h : m b = true
    · simp only [gW, h, ↓reduceIte]
      exact hg b
    · simp only [gW, h]
      exact Submodule.zero_mem _
  have hWS : ∀ j ∈ S, ∀ b, W b j = gW b j := fun j hj b => by
    rw [hW b]
    by_cases h : m b = true
    · simp only [gW, h, ↓reduceIte]
      exact hgS j hj b
    · simp only [gW, h]
      rfl
  have hcW : Close (LinearMap.range encG) e W :=
    ⟨S, hS, fun b => mem_agreeOn.mpr ⟨gW b, hgW b, fun j hj => hWS j hj b⟩⟩
  obtain ⟨hcWm, T, hT, hagW⟩ := closeTable_spec hcW
  have hWeq : closeTable (LinearMap.range encG) e W = gW := by
    have h1 := Close.unique hd h2 (f := fun b => liftWord K (W b))
      (g := fun b => liftWord K (closeTable (LinearMap.range encG) e W b)) (g' := fun b => liftWord K (gW b))
      (fun b => hlift_mem (hcWm b)) (fun b => hlift_mem (hgW b)) hT hS
      (fun j hj b => by simp only [liftWord]; rw [hagW j hj b])
      (fun j hj b => by simp only [liftWord]; rw [hWS j hj b])
    funext b
    exact hlinj (congrFun h1 b)
  have hgWb : gW b = g b := by simp only [gW, hb, ↓reduceIte]
  have hz := enc_decodeWord encG (hg b)
  have hcb : c b = encK (liftWord K (decodeWord encG (g b))) := by
    rw [hext, hz, hcg]
  rw [hWeq, hgWb, hcb, decodeWord_enc encK hinj]

/-- **The per-role decoding**: the rows `isA` marks are the embedded `GF`-decoding of the A table `VA`, the others
the embedded `GF`-decoding of the H table `VH`. -/
noncomputable def roleDec (isA : κ → Bool) (encG : (μ → GF) →ₗ[GF] (ι → GF)) (e : ℕ) (VA VH : κ → ι → GF) :
    κ → μ → K :=
  fun b => if isA b then liftWord K (decodeRows encG e VA b) else liftWord K (decodeRows encG e VH b)

/-- **The role split**: `VA` is `VG` on the rows `isA` marks and zero elsewhere, `VH` the other rows. -/
def RoleSplit (isA : κ → Bool) (VG VA VH : κ → ι → GF) : Prop :=
  (∀ b, VA b = if isA b then VG b else 0) ∧ ∀ b, VH b = if isA b then 0 else VG b

/-- **Restriction and uniqueness**: when the embedded joint table is close to the `K`-code, its `K`-decoding is the
per-role `GF`-decoding (A's rows from A's table alone, H's from H's). -/
theorem decodeRows_role (encK : (μ → K) →ₗ[K] (ι → K)) (encG : (μ → GF) →ₗ[GF] (ι → GF)) (e : ℕ)
    (hcode : ExtCode encK encG e) (isA : κ → Bool) (VG VA VH : κ → ι → GF) (hsp : RoleSplit isA VG VA VH)
    (hc : Close (LinearMap.range encK) e (fun b => liftWord K (VG b))) :
    decodeRows encK e (fun b => liftWord K (VG b)) = roleDec isA encG e VA VH := by
  funext b
  unfold roleDec
  by_cases hb : isA b = true
  · simp only [hb, ↓reduceIte]
    exact decodeRows_mask encK encG e hcode isA VG VA hsp.1 hc b hb
  · simp only [hb]
    refine decodeRows_mask encK encG e hcode (fun b => !isA b) VG VH (fun b' => ?_) hc b (by simpa using hb)
    rw [hsp.2 b']
    by_cases h : isA b' = true <;> simp [h]

end Code

/-! ## 2. The per-role tie -/

section Tie

variable {K : Type} [Field K] [Algebra GF K] {L : ℕ} {μ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype ι] {kr : ℕ}

/-- **The per-role tie**: on `.a` and `.h`, the claim semantics `csX` is the claims' coefficient tables dotted with the
per-role `GF`-decoding of the A table `VA cu rt` and the H table `VH cu rt`. -/
def CsTieR (coef : Cm → Block.ZClaim → (Fin kr → Bool) → μ → K) (isA : (Fin kr → Bool) → Bool)
    (encG : (μ → GF) →ₗ[GF] (ι → GF)) (e : ℕ) (VA VH : Cuts3 L → RootsO → (Fin kr → Bool) → ι → GF)
    (csX : Cuts3 L → RootsO → Cm → Block.ZClaim → K) : Prop :=
  ∀ cu rt c, csX cu rt .a c = firstCsX coef (roleDec isA encG e (VA cu rt) (VH cu rt)) .a c
    ∧ csX cu rt .h c = firstCsX coef (roleDec isA encG e (VA cu rt) (VH cu rt)) .h c

/-- The claim semantics built from the per-role decoding on A and H, and from any IO semantics `io` on IN and OUT
(the constructor for the closure lane's `bi.csX`). -/
noncomputable def tieCsXR (coef : Cm → Block.ZClaim → (Fin kr → Bool) → μ → K) (isA : (Fin kr → Bool) → Bool)
    (encG : (μ → GF) →ₗ[GF] (ι → GF)) (e : ℕ) (VA VH : Cuts3 L → RootsO → (Fin kr → Bool) → ι → GF)
    (io : Cuts3 L → RootsO → Cm → Block.ZClaim → K) : Cuts3 L → RootsO → Cm → Block.ZClaim → K :=
  fun cu rt cm c => match cm with
    | .a => firstCsX coef (roleDec isA encG e (VA cu rt) (VH cu rt)) .a c
    | .h => firstCsX coef (roleDec isA encG e (VA cu rt) (VH cu rt)) .h c
    | .inp => io cu rt .inp c
    | .out => io cu rt .out c

/-- **`CsTieR` is inhabited**: `tieCsXR` meets it, for every `coef`, `isA`, `encG`, `e`, `VA`, `VH`, `io`. -/
theorem tieCsXR_tie (coef : Cm → Block.ZClaim → (Fin kr → Bool) → μ → K) (isA : (Fin kr → Bool) → Bool)
    (encG : (μ → GF) →ₗ[GF] (ι → GF)) (e : ℕ) (VA VH : Cuts3 L → RootsO → (Fin kr → Bool) → ι → GF)
    (io : Cuts3 L → RootsO → Cm → Block.ZClaim → K) :
    CsTieR coef isA encG e VA VH (tieCsXR coef isA encG e VA VH io) :=
  fun _ _ _ => ⟨rfl, rfl⟩

/-- `tieCsXR` keeps the IO semantics. -/
theorem tieCsXR_io (coef : Cm → Block.ZClaim → (Fin kr → Bool) → μ → K) (isA : (Fin kr → Bool) → Bool)
    (encG : (μ → GF) →ₗ[GF] (ι → GF)) (e : ℕ) (VA VH : Cuts3 L → RootsO → (Fin kr → Bool) → ι → GF)
    (io : Cuts3 L → RootsO → Cm → Block.ZClaim → K) (cu : Cuts3 L) (rt : RootsO) (c : Block.ZClaim) :
    tieCsXR coef isA encG e VA VH io cu rt .inp c = io cu rt .inp c
      ∧ tieCsXR coef isA encG e VA VH io cu rt .out c = io cu rt .out c :=
  ⟨rfl, rfl⟩

/-- **Pointwise**: under the per-role tie, with the joint `K` table the embedding of a `GF` table that splits into
`VA`, `VH`, a false tower claim makes the bind's statement (joint, over `K`) false. -/
theorem not_src_of_not_towerR (U : K) (coef : Cm → Block.ZClaim → (Fin kr → Bool) → μ → K)
    (encK : (μ → K) →ₗ[K] (ι → K)) (encG : (μ → GF) →ₗ[GF] (ι → GF)) (e : ℕ) (hcode : ExtCode encK encG e)
    (isA : (Fin kr → Bool) → Bool) (VG VA VH : Cuts3 L → RootsO → (Fin kr → Bool) → ι → GF)
    (Vx : Cuts3 L → RootsO → (Fin kr → Bool) → ι → K) (hemb : ∀ cu rt b, Vx cu rt b = liftWord K (VG cu rt b))
    (hsp : ∀ cu rt, RoleSplit isA (VG cu rt) (VA cu rt) (VH cu rt))
    (csX : Cuts3 L → RootsO → Cm → Block.ZClaim → K) (htie : CsTieR coef isA encG e VA VH csX) (P : BlockParams)
    (acc : Acc) (cu : Cuts3 L) (rt : RootsO) (h : ¬ TowerTrue U P (csX cu rt) acc) :
    ¬ ZK60.B6b.FirstSrcGood encK e (towerC coef P acc) (towerV U P acc) (Vx cu rt) := by
  intro hg
  have hV : Vx cu rt = fun b => liftWord K (VG cu rt b) := funext (hemb cu rt)
  rw [hV] at hg
  have hdec := decodeRows_role encK encG e hcode isA (VG cu rt) (VA cu rt) (VH cu rt) (hsp cu rt) hg.1
  have ht := towerTrue_of_claims U coef P acc _ hg.2
  rw [hdec] at ht
  exact h ((towerTrue_congr U P _ _ acc (fun c => (htie cu rt c).1) (fun c => (htie cu rt c).2)).mpr ht)

end Tie

/-! ## 3. `evFirst` inside the source event, with the per-role tie -/

section Event

variable {K : Type} [Field K] [Algebra GF K] {L : ℕ}
variable {S : ZK60.Block.BlockShape} {Ct Cw Cg Cj Cd Cf : Type}
variable {SrcC FP : Type} {Lay : ZK60.Layout.W16Layout S Ct Cw Cg Cj Cd Cf}
variable {μ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype ι] {kr : ℕ}
variable (U : K) (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
  (hL : (startMsg domain).length ≤ L)

/-- **`evFirst` ⊆ the source event**, under the per-role tie (B1 with option (a)). -/
theorem evFirst_sub_srcR (coef : Cm → Block.ZClaim → (Fin kr → Bool) → μ → K) (encK : (μ → K) →ₗ[K] (ι → K))
    (encG : (μ → GF) →ₗ[GF] (ι → GF)) (e : ℕ) (hcode : ExtCode encK encG e) (isA : (Fin kr → Bool) → Bool)
    (VG VA VH : Cuts3 L → RootsO → (Fin kr → Bool) → ι → GF) (Vx : Cuts3 L → RootsO → (Fin kr → Bool) → ι → K)
    (hemb : ∀ cu rt b, Vx cu rt b = liftWord K (VG cu rt b))
    (hsp : ∀ cu rt, RoleSplit isA (VG cu rt) (VA cu rt) (VH cu rt)) (k : ℕ) (bi : BlkInst K L SrcC FP S Lay)
    (htie : CsTieR coef isA encG e VA VH bi.csX) (G : QB L → Dig) (h : evFirst U key domain hs hL k bi G) :
    evFirstSrc U key domain hs hL coef encK e Vx k bi G := by
  obtain ⟨bga, rs, acc, hw, hg, ht⟩ := h
  exact ⟨bga, rs, acc, hw, hg,
    not_src_of_not_towerR U coef encK encG e hcode isA VG VA VH Vx hemb hsp bi.csX htie bi.jp.P acc _ _ ht⟩

/-- **`hFirst` from a bound on the source event**, under the per-role tie. -/
theorem hFirst_of_srcR (coef : Cm → Block.ZClaim → (Fin kr → Bool) → μ → K) (encK : (μ → K) →ₗ[K] (ι → K))
    (encG : (μ → GF) →ₗ[GF] (ι → GF)) (e : ℕ) (hcode : ExtCode encK encG e) (isA : (Fin kr → Bool) → Bool)
    (VG VA VH : Cuts3 L → RootsO → (Fin kr → Bool) → ι → GF) (Vx : Cuts3 L → RootsO → (Fin kr → Bool) → ι → K)
    (hemb : ∀ cu rt b, Vx cu rt b = liftWord K (VG cu rt b))
    (hsp : ∀ cu rt, RoleSplit isA (VG cu rt) (VA cu rt) (VH cu rt)) (k : ℕ) (bi : BlkInst K L SrcC FP S Lay)
    (htie : CsTieR coef isA encG e VA VH bi.csX) (ε : ℝ≥0∞)
    (hsrc : prH (evFirstSrc U key domain hs hL coef encK e Vx k bi) ≤ ε) :
    prH (evFirst U key domain hs hL k bi) ≤ ε :=
  le_trans (jprH_mono (evFirst_sub_srcR U key domain hs hL coef encK encG e hcode isA VG VA VH Vx hemb hsp k bi
    htie)) hsrc

/-- **`hFirst` for all 26 blocks**, under the per-role tie. -/
theorem hFirst_all_of_srcR (coef : ℕ → Cm → Block.ZClaim → (Fin kr → Bool) → μ → K)
    (encK : (μ → K) →ₗ[K] (ι → K)) (encG : (μ → GF) →ₗ[GF] (ι → GF)) (e : ℕ) (hcode : ExtCode encK encG e)
    (isA : (Fin kr → Bool) → Bool) (VG VA VH : ℕ → Cuts3 L → RootsO → (Fin kr → Bool) → ι → GF)
    (Vx : ℕ → Cuts3 L → RootsO → (Fin kr → Bool) → ι → K)
    (hemb : ∀ k cu rt b, Vx k cu rt b = liftWord K (VG k cu rt b))
    (hsp : ∀ k cu rt, RoleSplit isA (VG k cu rt) (VA k cu rt) (VH k cu rt)) (bi : ℕ → BlkInst K L SrcC FP S Lay)
    (htie : ∀ k < ZK60.J.blocks, CsTieR (coef k) isA encG e (VA k) (VH k) (bi k).csX) (εfirst : ℕ → ℝ≥0∞)
    (hsrc : ∀ k < ZK60.J.blocks, prH (evFirstSrc U key domain hs hL (coef k) encK e (Vx k) k (bi k)) ≤ εfirst k) :
    ∀ k < ZK60.J.blocks, prH (evFirst U key domain hs hL k (bi k)) ≤ εfirst k :=
  fun k hk => hFirst_of_srcR U key domain hs hL (coef k) encK encG e hcode isA (VG k) (VA k) (VH k) (Vx k)
    (hemb k) (hsp k) k (bi k) (htie k hk) (εfirst k) (hsrc k hk)

end Event

/-! ## 4. J's instance: the A table and the H table of `VxJ` -/

section JInst

variable (tags : Role → MTag) (L : ℕ) (h64 : 64 ≤ L) {ι : Type}

/-- J's A rows: the rows below A's lane count `nA` (A's words come first in `wAH`). -/
def isAJ (kr nA : ℕ) (b : Fin kr → Bool) : Bool := decide (ZK60.B6b.TowerExec.rowIdx kr b < nA)

/-- **J's A table** over `GF`: `VxJ` at the A cut and root alone (`(cu.1, [], [])`, `(rt.1, none, none)`); a function
of the A cut and root by definition. -/
noncomputable def VxAJ (nA dA dH : ℕ) (pos : ι → ℕ) (kr rows : ℕ) :
    Cuts3 L → RootsO → (Fin kr → Bool) → ι → GF :=
  fun cu rt => VxJ tags L h64 (K := GF) nA dA dH pos kr rows (cu.1, [], []) (rt.1, none, none)

/-- **J's H table** over `GF`: the rows of `VxJ` at or above `nA`, zero below. -/
noncomputable def VxHJ (nA dA dH : ℕ) (pos : ι → ℕ) (kr rows : ℕ) :
    Cuts3 L → RootsO → (Fin kr → Bool) → ι → GF :=
  fun cu rt b => if isAJ kr nA b then 0 else VxJ tags L h64 (K := GF) nA dA dH pos kr rows cu rt b

/-- The zero word reads as `0`. -/
theorem ptK_zero_GF : ZK60.B6b.TowerExec.ptK (K := GF) Fp.zero = 0 := by
  simp [ZK60.B6b.TowerExec.ptK, Fp.toGF, Fp.zero]

/-- **`VxJ` over `K` is the embedding of `VxJ` over `GF`.** -/
theorem vxJ_lift {K : Type} [Field K] [Algebra GF K] (nA dA dH : ℕ) (pos : ι → ℕ) (kr rows : ℕ) (cu : Cuts3 L)
    (rt : RootsO) (b : Fin kr → Bool) :
    VxJ tags L h64 (K := K) nA dA dH pos kr rows cu rt b
      = liftWord K (VxJ tags L h64 (K := GF) nA dA dH pos kr rows cu rt b) := by
  funext j
  simp only [VxJ, srcTab, ZK60.B6b.TowerExec.colRow, liftWord]
  split_ifs
  · simp [ZK60.B6b.TowerExec.ptK]
  · simp

/-- A's words padded to `nA` lanes keep their first `nA` entries, also with H's words appended. -/
theorem wAH_getD_lt (nA : ℕ) (a : Link.ColV L) (oh : Option (Link.ColV L)) (r : ℕ) (hr : r < nA) :
    (wAH L nA (some a) oh).getD r Fp.zero = (wAH L nA (some a) none).getD r Fp.zero := by
  have hlen : ((a.1 ++ List.replicate nA Fp.zero).take nA).length = nA := by simp
  cases oh with
  | none => rfl
  | some h =>
    simp only [wAH]
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (show r < _ by rw [hlen]; exact hr)]

/-- A's padded words have nothing at or past `nA`. -/
theorem wAH_getD_ge (nA : ℕ) (a : Link.ColV L) (r : ℕ) (hr : nA ≤ r) :
    (wAH L nA (some a) none).getD r Fp.zero = Fp.zero := by
  simp only [wAH]
  have hl : ((a.1 ++ List.replicate nA Fp.zero).take nA).length ≤ r := by simp; omega
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hl]

/-- **J's tables split by role**: `VxAJ` is `VxJ`'s rows below `nA` (zero elsewhere), `VxHJ` the other rows. -/
theorem vxJ_roleSplit (nA dA dH : ℕ) (pos : ι → ℕ) (kr rows : ℕ) (cu : Cuts3 L) (rt : RootsO) :
    RoleSplit (isAJ kr nA) (VxJ tags L h64 (K := GF) nA dA dH pos kr rows cu rt)
      (VxAJ tags L h64 nA dA dH pos kr rows cu rt) (VxHJ tags L h64 nA dA dH pos kr rows cu rt) := by
  refine ⟨fun b => ?_, fun b => rfl⟩
  by_cases hb : isAJ kr nA b = true
  · simp only [hb, ↓reduceIte]
    funext j
    have hH : colXR tags L h64 .h dH [] none (pos j) = none := rfl
    simp only [VxAJ, VxJ, srcTab, wX, hH]
    generalize colXR tags L h64 .a dA cu.1 rt.1 (pos j) = oa
    generalize colXR tags L h64 .h dH cu.2.2 rt.2.2 (pos j) = oh
    have hr : ZK60.B6b.TowerExec.rowIdx kr b < nA := by simpa [isAJ] using hb
    cases oa with
    | none => rfl
    | some a =>
      simp only [ZK60.B6b.TowerExec.colRow]
      rw [wAH_getD_lt L nA a oh _ hr]
  · simp only [hb]
    funext j
    have hH : colXR tags L h64 .h dH [] none (pos j) = none := rfl
    simp only [VxAJ, VxJ, srcTab, wX, hH]
    generalize colXR tags L h64 .a dA cu.1 rt.1 (pos j) = oa
    have hr : nA ≤ ZK60.B6b.TowerExec.rowIdx kr b := by
      simp only [isAJ, decide_eq_true_eq] at hb
      omega
    cases oa with
    | none =>
      simp [ZK60.B6b.TowerExec.colRow, wAH, ptK_zero_GF]
    | some a =>
      simp only [ZK60.B6b.TowerExec.colRow]
      rw [wAH_getD_ge L nA a _ hr, ptK_zero_GF]
      simp

variable (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
  (hL : (startMsg domain).length ≤ L)
variable {K : Type} [Field K] [Algebra GF K]
variable {S : ZK60.Block.BlockShape} {Ct Cw Cg Cj Cd Cf : Type}
variable {SrcC FP : Type} {Lay : ZK60.Layout.W16Layout S Ct Cw Cg Cj Cd Cf}
variable {μ : Type} [Fintype μ] [DecidableEq μ] [Fintype ι]

/-- **`hFirst` at J's tables under the per-role tie** (the closure lane's `bi.csX := tieCsXR coef (isAJ kr nA) encG
e (VxAJ ..) (VxHJ ..) io`): a bound on `evFirstSrc` at the joint table `VxJ` over `K` bounds `evFirst`. Premise on
the code only (`ExtCode`). -/
theorem hFirst_of_srcJ (U : K) (nA dA dH : ℕ) (pos : ι → ℕ) (kr rows : ℕ)
    (coef : Cm → Block.ZClaim → (Fin kr → Bool) → μ → K)
    (encK : (μ → K) →ₗ[K] (ι → K)) (encG : (μ → GF) →ₗ[GF] (ι → GF)) (e : ℕ) (hcode : ExtCode encK encG e) (k : ℕ) (bi : BlkInst K L SrcC FP S Lay)
    (htie : CsTieR coef (isAJ kr nA) encG e (VxAJ tags L h64 nA dA dH pos kr rows)
      (VxHJ tags L h64 nA dA dH pos kr rows) bi.csX) (ε : ℝ≥0∞)
    (hsrc : prH (evFirstSrc U key domain hs hL coef encK e (VxJ tags L h64 (K := K) nA dA dH pos kr rows) k bi) ≤ ε) :
    prH (evFirst U key domain hs hL k bi) ≤ ε :=
  hFirst_of_srcR U key domain hs hL coef encK encG e hcode (isAJ kr nA)
    (VxJ tags L h64 (K := GF) nA dA dH pos kr rows) (VxAJ tags L h64 nA dA dH pos kr rows)
    (VxHJ tags L h64 nA dA dH pos kr rows) (VxJ tags L h64 (K := K) nA dA dH pos kr rows)
    (vxJ_lift tags L h64 nA dA dH pos kr rows) (vxJ_roleSplit tags L h64 nA dA dH pos kr rows) k bi htie ε hsrc

end JInst

end ZK60.Lib.SegmentRun.JTower

namespace ZK60.Lib.SegmentRun.JTowerSound.RoleTie

open ZK60.Sound Code ZK60.Exec ZK60.Exec.Block ZK60.J.Blk ZK60.J.Run ZK60.Lib.SegmentRun.JTower
open ZK60.Circuit (GF)

/-- The fixture's code: the identity on `Fin 1 → GF`, read over `GF` itself. -/
abbrev nvEncR : (Fin 1 → GF) →ₗ[GF] (Fin 1 → GF) := LinearMap.id

/-- The identity code has minimum distance `1`. -/
theorem nvEncR_minDist : MinDist (LinearMap.range nvEncR) 1 := by
  intro u _ hu
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hu
  have : Nonempty {j // u j ≠ 0} := ⟨⟨i, hi⟩⟩
  exact Nat.card_pos

/-- The identity code over `GF` extends itself (`ExtCode` holds at `K = GF`, `e = 0`, `d = 1`). -/
theorem nvEncR_ext : ExtCode (K := GF) nvEncR nvEncR 0 :=
  ⟨fun _ => rfl, fun _ _ h => h, 1, nvEncR_minDist, by norm_num⟩

/-- The fixture's zero tables. -/
abbrev nvVG : Cuts3 0 → RootsO → (Fin 0 → Bool) → Fin 1 → GF := fun _ _ _ _ => 0
/-- The fixture's embedded zero table. -/
abbrev nvVK : Cuts3 0 → RootsO → (Fin 0 → Bool) → Fin 1 → GF := fun cu rt b => liftWord GF (nvVG cu rt b)
/-- The fixture's zero coefficient tables. -/
abbrev nvCoefR : Cm → Block.ZClaim → (Fin 0 → Bool) → Fin 1 → GF := fun _ _ _ _ => 0
/-- The fixture's IO semantics. -/
abbrev nvIoR : Cuts3 0 → RootsO → Cm → Block.ZClaim → GF := fun _ _ _ _ => 0

theorem nvSplit (cu : Cuts3 0) (rt : RootsO) : RoleSplit (fun _ => true) (nvVG cu rt) (nvVG cu rt) (nvVG cu rt) :=
  ⟨fun _ => by simp, fun _ => by simp; rfl⟩

/-- **Failure fixture**: for every block parameters `P`, with the per-role tie (zero tables, zero coefficient tables,
one A claim of value `1`), the tower claim is false, and through `not_src_of_not_towerR` (all its premises met:
`ExtCode` at the identity code, the role split, the tie) the bind's joint statement is false. -/
theorem nv_src_fixture (P : BlockParams) (cu : Cuts3 0) (rt : RootsO) :
    ¬ TowerTrue (1 : GF) P (tieCsXR nvCoefR (fun _ => true) nvEncR 0 nvVG nvVG nvIoR cu rt) fixAcc
      ∧ ¬ ZK60.B6b.FirstSrcGood nvEncR 0 (towerC nvCoefR P fixAcc) (towerV (1 : GF) P fixAcc) (nvVK cu rt) := by
  have hnt : ¬ TowerTrue (1 : GF) P (tieCsXR nvCoefR (fun _ => true) nvEncR 0 nvVG nvVG nvIoR cu rt) fixAcc := by
    intro ht
    have h1 := ht.1 ⟨[], fp2U⟩ (List.mem_singleton_self _)
    have h0 : tieCsXR nvCoefR (fun _ => true) nvEncR 0 nvVG nvVG nvIoR cu rt .a ⟨[], fp2U⟩ = 0 := by
      simp [tieCsXR, firstCsX, ZK60.B6b.firstDot]
    rw [h0, toK_fp2U] at h1
    exact one_ne_zero h1.symm
  exact ⟨hnt, not_src_of_not_towerR (1 : GF) nvCoefR nvEncR nvEncR 0 nvEncR_ext (fun _ => true) nvVG nvVG nvVG
    nvVK (fun _ _ _ => rfl) nvSplit _ (tieCsXR_tie _ _ _ _ _ _ nvIoR) P fixAcc cu rt hnt⟩

/-- The component's non-vacuity (gate convention): the code premise `ExtCode` and the role split HOLD at the identity
code over `GF` with zero tables; the per-role tie is met by `tieCsXR`; for every `P` the tower claim is false and the
joint statement is false (`nv_src_fixture`, through `not_src_of_not_towerR` and so `decodeRows_role`). -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := ExtCode (K := GF) nvEncR nvEncR 0
    ∧ (∀ cu rt, RoleSplit (fun _ => true) (nvVG cu rt) (nvVG cu rt) (nvVG cu rt))
    ∧ CsTieR nvCoefR (fun _ => true) nvEncR 0 nvVG nvVG (tieCsXR nvCoefR (fun _ => true) nvEncR 0 nvVG nvVG nvIoR)
  honestAccepts _ := ∀ P : BlockParams,
    ¬ TowerTrue (1 : GF) P (tieCsXR nvCoefR (fun _ => true) nvEncR 0 nvVG nvVG nvIoR ([], [], []) (none, none, none))
        fixAcc
      ∧ ¬ ZK60.B6b.FirstSrcGood nvEncR 0 (towerC nvCoefR P fixAcc) (towerV (1 : GF) P fixAcc)
        (nvVK ([], [], []) (none, none, none))

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨(), ⟨nvEncR_ext, nvSplit, tieCsXR_tie _ _ _ _ _ _ nvIoR⟩, fun P => nv_src_fixture P _ _⟩

end ZK60.Lib.SegmentRun.JTowerSound.RoleTie
