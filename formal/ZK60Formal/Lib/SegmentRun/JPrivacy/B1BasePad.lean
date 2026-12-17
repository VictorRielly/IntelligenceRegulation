/-
Option (B') of the `σ`-shear finding: the deployed first rung hides directly, with base-field pad shifts.

`B1Shear` showed that no shear of the tail coins relates the deployed view (first-rung pads read through their base
coordinate) to the Level-1 model view. (B') instead proves the hiding of the deployed view itself: the first rung's
data `D` and domain `X` are base-field, so the column shift that absorbs `D − D'` can be taken base-valued
(`exists_pad_absorb` over the base field), and a base-valued shift `g` commutes with the base projection `π`
(`π (z + g) = π z + g`). The rest of the transition's shift (U words, U pads) is `laterView_shift`'s, and the next
claim reads the pads only through the opened columns (`rungEval_rowFold`, any weights `L`). No division by a challenge
occurs: the shift exists for every challenge value (BAT scalar, `u`, `ε`, `λ` zero included).

**What is proved** (generic in a field extension `F → K` and any `π : K → K` with `π (z + ι d) = π z + ι d`):
* `padsVia`, `padsVia_add`: the coins with their pads read through `π`; a base-valued pad shift passes through.
* `carry_claim_congr`: the next claim depends on the pads only through the opened columns.
* **`laterView_shift_base`**: for base data with the same claimed value there is one coin shift with base-valued pads
  making the transition's view equal and keeping the next claim, for every fill.
* **`basePadStage_shift`**: the deployed transition (pads through `π`, data in the base field) is a `StageShift`.
* **`basePadChain_lawHides`**: a first rung read through `π` in front of any hiding chain hides its base data up to the
  claimed value (`StageShift.cons`, the tail's `ChainAt.lawHides` through the layout).
* At the deployed field: `basePad_add_lift` (`π = basePad`), and the passing fixture `toy_basePad_law_eq`: at the
  two-row toy chain of `B1Shear` the deployed view (pads through `basePad`) has the same law at two different base rows
  with the same claimed value.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.B1Shear

set_option autoImplicit false

namespace ZK60.Lib.SegmentRun.JPrivacy.B1BasePad

open ZK60 ZK60.B6b ZK60.Hiding ZK60.Lib ZK60.ProtocolClassify ZK60.Circuit
open ZK60.Lib.SegmentRun.JPrivacy.B1Shear (basePad tPub tRung tBaseAt tChain tChain_ok tIota)

/-! ## 1. Generic: base data, pads through a base projection -/

section Generic

variable {F K : Type} [Field F] [Field K] [Algebra F K]

/-- The source rung's coins with their row pads read through `π` (the deployed run installs `π` of each pad coin). -/
def padsVia (π : K → K) {r Q k : ℕ} (c : LaterCoins K r Q k) : LaterCoins K r Q k :=
  (fun j l => π (c.1 j l), c.2)

/-- A base-valued pad shift passes through `π`. -/
theorem padsVia_add (π : K → K) (hπ : ∀ z d, π (z + algebraMap F K d) = π z + algebraMap F K d) {r Q k : ℕ}
    (c : LaterCoins K r Q k) (g : Fin r → Fin Q → F) (Δ : (Fin (2 * k + 1) → K) × (Fin Q → K)) :
    padsVia π (c + ((fun j l => algebraMap F K (g j l)), Δ)) = padsVia π c + ((fun j l => algebraMap F K (g j l)), Δ) := by
  simp only [padsVia, Prod.fst_add, Prod.snd_add, Pi.add_apply, hπ]
  rfl

/-- **The next claim reads the pads only through the opened columns.** -/
theorem carry_claim_congr {r n q N Q k fl : ℕ} (hmn : 2 * k + 1 ≤ n) (P : LaterPub K r n q N)
    (D : Fin r → Fin n → K) (a a' : Fin r → Fin Q → K) (U : Fin (2 * k + 1) → K) (UP : Fin Q → K) (f : Fin fl → K)
    (h : rungColumns P.X D P.s a = rungColumns P.X D P.s a') :
    ∑ x, batWeight P x * carryCells P D (a, U, UP) f x = ∑ x, batWeight P x * carryCells P D (a', U, UP) f x := by
  have ht : ∀ t, rungEval (rowFold P.L D) (rowFold P.L a) (P.X (P.s t))
      = rungEval (rowFold P.L D) (rowFold P.L a') (P.X (P.s t)) := by
    intro t
    rw [rungEval_rowFold, rungEval_rowFold]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := congrFun (congrFun h j) t
    simp only [rungColumns] at this
    rw [this]
  rw [batClaim_eq hmn, batClaim_eq hmn]
  dsimp only
  simp only [ht]

/-- The value of a row with base message and base pads at a base point is the base value, mapped. -/
theorem map_absorb {n Q N q : ℕ} (Xb : Fin N → F) (s : Fin q → Fin N) (E : Fin n → F) (g : Fin Q → F)
    (h : ∀ t, ∑ i : Fin n, E i * Xb (s t) ^ (i : ℕ) = (Xb (s t) ^ n - 1) * ∑ l : Fin Q, g l * Xb (s t) ^ (l : ℕ))
    (t : Fin q) :
    ∑ i : Fin n, algebraMap F K (E i) * algebraMap F K (Xb (s t)) ^ (i : ℕ)
      = (algebraMap F K (Xb (s t)) ^ n - 1) * ∑ l : Fin Q, algebraMap F K (g l) * algebraMap F K (Xb (s t)) ^ (l : ℕ) := by
  have := congrArg (algebraMap F K) (h t)
  simpa only [map_sum, map_mul, map_pow, map_sub, map_one] using this

/-- **One transition at base data: a coin shift with base-valued pads.** For base data with the same claimed value there
is one shift `Δ` of the source rung's coins, its pads `ι ∘ g` base-valued, with the view equal and the next claim kept
for every fill. -/
theorem laterView_shift_base {r n q N Q k fl : ℕ} (P : LaterPub K r n q N) (G : (Fin r → Fin n → K) → ℕ → K × K × K)
    (hq : q ≤ Q) (hX : Function.Injective P.X) (hz : ∀ j, P.X j ^ n - 1 ≠ 0) (hmn : 2 * k + 1 ≤ n)
    (h2 : (2 : K) ≠ 0) (hk : 1 ≤ k)
    (hG : ∀ D, FoldChain k P.rho (G D) (rowClaim P.w D) (∑ j, P.cf j * rowFold P.L D j))
    (Xb : Fin N → F) (hXb : ∀ j, P.X j = algebraMap F K (Xb j)) (Db Db' : Fin r → Fin n → F)
    (hD : rowClaim P.w (fun j i => algebraMap F K (Db j i)) = rowClaim P.w (fun j i => algebraMap F K (Db' j i))) :
    ∃ (g : Fin r → Fin Q → F) (Δ : (Fin (2 * k + 1) → K) × (Fin Q → K)), ∀ c : LaterCoins K r Q k,
      laterView P G (fun j i => algebraMap F K (Db j i)) c
          = laterView P G (fun j i => algebraMap F K (Db' j i)) (c + ((fun j l => algebraMap F K (g j l)), Δ))
        ∧ ∀ f : Fin fl → K,
          ∑ x, batWeight P x * carryCells P (fun j i => algebraMap F K (Db j i)) c f x
            = ∑ x, batWeight P x * carryCells P (fun j i => algebraMap F K (Db' j i))
                (c + ((fun j l => algebraMap F K (g j l)), Δ)) f x := by
  set D : Fin r → Fin n → K := fun j i => algebraMap F K (Db j i)
  set D' : Fin r → Fin n → K := fun j i => algebraMap F K (Db' j i)
  obtain ⟨Δ0, hΔ0⟩ := laterView_shift (fl := fl) P G hq hX hz hmn h2 hk hG D D' hD
  have hXbi : Function.Injective Xb := fun a b hab => hX (by rw [hXb, hXb, hab])
  have hzb : ∀ j, Xb j ^ n - 1 ≠ 0 := fun j h0 => hz j (by
    rw [hXb, ← map_pow, ← map_one (algebraMap F K), ← map_sub, h0, map_zero])
  choose g hg using fun j => exists_pad_absorb hq Xb hXbi hzb P.s (Db j - Db' j)
  set gK : Fin r → Fin Q → K := fun j l => algebraMap F K (g j l)
  have hcol : ∀ a, rungColumns P.X D P.s a = rungColumns P.X D' P.s (a + gK) := by
    intro a
    funext j t
    simp only [rungColumns]
    refine rungEval_shift_of (D j) (D' j) (gK j) (P.X (P.s t)) ?_ (a j)
    have hm := map_absorb (K := K) Xb P.s (Db j - Db' j) (g j) (hg j) t
    simp only [hXb, Pi.sub_apply, map_sub] at hm ⊢
    simp only [D, D', gK]
    convert hm using 3
  have hcol0 : ∀ a, rungColumns P.X D P.s a = rungColumns P.X D' P.s (a + Δ0.1) := by
    intro a
    have := congrArg (fun v => v.2.2.1) (hΔ0 (a, 0, 0)).1
    simpa only [laterView, Prod.fst_add] using this
  refine ⟨g, Δ0.2, fun c => ⟨?_, fun f => ?_⟩⟩
  · rw [(hΔ0 c).1]
    simp only [laterView, Prod.fst_add, Prod.snd_add, Prod.mk.injEq]
    refine ⟨trivial, trivial, ?_, trivial⟩
    rw [← hcol0, ← hcol]
  · rw [(hΔ0 c).2 f]
    obtain ⟨a, U, UP⟩ := c
    obtain ⟨d1, d2, d3⟩ := Δ0
    exact carry_claim_congr hmn P D' _ _ _ _ f ((hcol0 a).symm.trans (hcol a))

/-- **The deployed transition is a stage shift** on base data: pads read through `π`, data mapped from the base field. -/
theorem basePadStage_shift (π : K → K) (hπ : ∀ z d, π (z + algebraMap F K d) = π z + algebraMap F K d)
    {r n q N Q k fl : ℕ} (P : LaterPub K r n q N) (G : (Fin r → Fin n → K) → ℕ → K × K × K)
    (hq : q ≤ Q) (hX : Function.Injective P.X) (hz : ∀ j, P.X j ^ n - 1 ≠ 0) (hmn : 2 * k + 1 ≤ n)
    (h2 : (2 : K) ≠ 0) (hk : 1 ≤ k)
    (hG : ∀ D, FoldChain k P.rho (G D) (rowClaim P.w D) (∑ j, P.cf j * rowFold P.L D j))
    (Xb : Fin N → F) (hXb : ∀ j, P.X j = algebraMap F K (Xb j)) :
    StageShift
      (fun (Db : Fin r → Fin n → F) (a : LaterCoins K r Q k × (Fin fl → K)) =>
        laterView P G (fun j i => algebraMap F K (Db j i)) (padsVia π a.1))
      (fun Db => rowClaim P.w (fun j i => algebraMap F K (Db j i)))
      (fun Db a => carryCells P (fun j i => algebraMap F K (Db j i)) (padsVia π a.1) a.2)
      (fun x => ∑ y, batWeight P y * x y) where
  shift Db Db' hD := by
    obtain ⟨g, Δ, hΔ⟩ := laterView_shift_base (fl := fl) P G hq hX hz hmn h2 hk hG Xb hXb Db Db' hD
    refine ⟨(((fun j l => algebraMap F K (g j l)), Δ), 0), fun a => ?_⟩
    have e : padsVia π (a + (((fun j l => algebraMap F K (g j l)), Δ), (0 : Fin fl → K))).1
        = padsVia π a.1 + ((fun j l => algebraMap F K (g j l)), Δ) := by
      rw [Prod.fst_add]
      exact padsVia_add π hπ a.1 g Δ
    simp only [e, Prod.snd_add, add_zero]
    exact ⟨(hΔ _).1, (hΔ _).2 a.2⟩

/-- **A first rung read through `π` in front of a hiding chain hides its base data up to the claimed value.** -/
theorem basePadChain_lawHides [Fintype K] (π : K → K) (hπ : ∀ z d, π (z + algebraMap F K d) = π z + algebraMap F K d)
    (h2 : (2 : K) ≠ 0) {a : FoldShape} {l : List FoldShape} {c : BaseShape} (r : RungAt K a (NextIdx l c))
    (rest : ChainAt K l c) (hp : (ChainAt.cons r rest).Ok) (Xb : Fin a.N → F) (hXb : ∀ j, r.P.X j = algebraMap F K (Xb j)) :
    LawHides
      (fun (Db : Fin a.r → Fin a.n → F) (z : (LaterCoins K a.r a.Q a.k × (Fin r.fl → K)) × rest.Coins) =>
        (laterView r.P r.G (fun j i => algebraMap F K (Db j i)) (padsVia π z.1.1),
          rest.view (toHead l c (fun i =>
            carryCells r.P (fun j i => algebraMap F K (Db j i)) (padsVia π z.1.1) z.1.2 (r.e i))) z.2))
      (fun Db => rowClaim r.P.w (fun j i => algebraMap F K (Db j i))) := by
  obtain ⟨hq, hX, hz, hmn, hk, hG, hn, hok⟩ := hp
  have ht := (rest.lawHides h2 hok).comap (fun x : Cells a.n a.Q a.k r.fl → K => toHead l c (fun i => x (r.e i)))
  exact (basePadStage_shift (fl := r.fl) π hπ r.P r.G hq hX hz hmn h2 hk hG Xb hXb).cons
    (ht.congr (fun x => claim_toHead_layout rest r.P r.e hn x))

end Generic

/-! ## 2. At the deployed field: `basePad`, and the toy -/

section Toy

/-- **`basePad` passes base shifts**: `basePad (z + ι d) = basePad z + ι d`. -/
theorem basePad_add_lift (z : shdP_K) (d : GF) : basePad (z + algebraMap GF shdP_K d) = basePad z + algebraMap GF shdP_K d := by
  set e := Equiv.ofBijective _ shdP_hbij
  have he : ∀ p : GF × GF, e (p + (d, 0)) = e p + algebraMap GF shdP_K d := by
    intro p
    simp only [e, Equiv.ofBijective_apply, fp2_add]
    simp only [fp2, map_zero, mul_zero, add_zero]
  have hs : e.symm (z + algebraMap GF shdP_K d) = e.symm z + (d, 0) := by
    rw [Equiv.symm_apply_eq, he, Equiv.apply_symm_apply]
  show algebraMap GF shdP_K (e.symm (z + algebraMap GF shdP_K d)).1 = algebraMap GF shdP_K (e.symm z).1 + _
  rw [hs, Prod.fst_add, map_add]

theorem shdP_two_ne_zero_b1 : (2 : shdP_K) ≠ 0 := by
  have h2gf : (2 : GF) ≠ 0 := Ring.two_ne_zero (by rw [ZMod.ringChar_zmod_n gP]; norm_num [gP])
  intro h
  have h1 : algebraMap GF shdP_K (2 : GF) = 0 := by rw [map_ofNat]; exact h
  exact h2gf ((RingHom.injective (algebraMap GF shdP_K)) (h1.trans (map_zero _).symm))

/-- Two different base rows of the toy (row 0 `(1, 0, 0)` or `(0, 1, 0)`, row 1 zero) with the claimed value `1`. -/
def bRow0 : Fin 2 → Fin 3 → GF := fun j => if j = 0 then ![1, 0, 0] else 0

def bRow1 : Fin 2 → Fin 3 → GF := fun j => if j = 0 then ![0, 1, 0] else 0

theorem bRow_claim : rowClaim tPub.w (fun j i => algebraMap GF shdP_K (bRow0 j i))
    = rowClaim tPub.w (fun j i => algebraMap GF shdP_K (bRow1 j i)) := by
  simp [rowClaim, tPub, bRow0, bRow1, Fin.sum_univ_two, Fin.sum_univ_three]

theorem bRow_ne : bRow0 ≠ bRow1 := by
  intro h
  have := congrFun (congrFun h 0) 0
  simp [bRow0, bRow1] at this

/-- **The passing (B') fixture.** At the two-row toy chain of `B1Shear` (over `shdP_K`, meeting `ChainAt.Ok`), the
deployed view (pads through `basePad`) has the same law at two different base rows with the same claimed value. -/
theorem toy_basePad_law_eq :
    (PMF.uniformOfFintype ((LaterCoins shdP_K 2 1 1 × (Fin 0 → shdP_K)) × BaseCoins shdP_K 8 1)).map
        (fun z => (laterView tPub tRung.G (fun j i => algebraMap GF shdP_K (bRow0 j i)) (padsVia basePad z.1.1),
          (ChainAt.base tBaseAt).view (toHead [] wBase (fun i =>
            carryCells tPub (fun j i => algebraMap GF shdP_K (bRow0 j i)) (padsVia basePad z.1.1) z.1.2
              (wLayout i))) z.2))
      = (PMF.uniformOfFintype ((LaterCoins shdP_K 2 1 1 × (Fin 0 → shdP_K)) × BaseCoins shdP_K 8 1)).map
        (fun z => (laterView tPub tRung.G (fun j i => algebraMap GF shdP_K (bRow1 j i)) (padsVia basePad z.1.1),
          (ChainAt.base tBaseAt).view (toHead [] wBase (fun i =>
            carryCells tPub (fun j i => algebraMap GF shdP_K (bRow1 j i)) (padsVia basePad z.1.1) z.1.2
              (wLayout i))) z.2)) :=
  basePadChain_lawHides (F := GF) basePad basePad_add_lift shdP_two_ne_zero_b1 tRung (ChainAt.base tBaseAt)
    tChain_ok (fun _ => 0) (fun _ => by simp [tRung, tPub]) bRow0 bRow1 bRow_claim

end Toy

/-! ## 3. Non-vacuity -/

/-- **Non-vacuity**: the toy chain meets `ChainAt.Ok`, `basePad` passes base shifts, `2 ≠ 0`, and the two base rows
differ with equal claims (premises of `basePadChain_lawHides`); the deployed view's laws agree at them. The failure
side is `B1Shear.toy_shear_fails` (the tail-only shear) and `ZK60.Lib.TowerHiding.padTower_law_ne`. -/
noncomputable def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := tChain.Ok ∧ (∀ z d, basePad (z + algebraMap GF shdP_K d) = basePad z + algebraMap GF shdP_K d) ∧
    (2 : shdP_K) ≠ 0 ∧ bRow0 ≠ bRow1 ∧
    rowClaim tPub.w (fun j i => algebraMap GF shdP_K (bRow0 j i))
      = rowClaim tPub.w (fun j i => algebraMap GF shdP_K (bRow1 j i))
  honestAccepts _ :=
    (PMF.uniformOfFintype ((LaterCoins shdP_K 2 1 1 × (Fin 0 → shdP_K)) × BaseCoins shdP_K 8 1)).map
        (fun z => (laterView tPub tRung.G (fun j i => algebraMap GF shdP_K (bRow0 j i)) (padsVia basePad z.1.1),
          (ChainAt.base tBaseAt).view (toHead [] wBase (fun i =>
            carryCells tPub (fun j i => algebraMap GF shdP_K (bRow0 j i)) (padsVia basePad z.1.1) z.1.2
              (wLayout i))) z.2))
      = (PMF.uniformOfFintype ((LaterCoins shdP_K 2 1 1 × (Fin 0 → shdP_K)) × BaseCoins shdP_K 8 1)).map
        (fun z => (laterView tPub tRung.G (fun j i => algebraMap GF shdP_K (bRow1 j i)) (padsVia basePad z.1.1),
          (ChainAt.base tBaseAt).view (toHead [] wBase (fun i =>
            carryCells tPub (fun j i => algebraMap GF shdP_K (bRow1 j i)) (padsVia basePad z.1.1) z.1.2
              (wLayout i))) z.2))

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨(), ⟨tChain_ok, basePad_add_lift, shdP_two_ne_zero_b1, bRow_ne, bRow_claim⟩, toy_basePad_law_eq⟩

end ZK60.Lib.SegmentRun.JPrivacy.B1BasePad
