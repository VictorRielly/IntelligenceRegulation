/-
D63 Item (7), Wave 1B (`HonestShieldU1BlockWitness.lean`):
Part 1 of the W16R2 Shieldstral-1.0-3B T128 (`export_u1`, `W16R2_SHIELD_T128_H24`) honest block
witness pipeline (`HonestShieldU1BlockWitness.lean` → tables → arithmetic):

What this file proves (complete proofs; standard Lean foundations only; zero `sorry`):
1. **26-Layer `export_u1` Accessors & State Trajectory Extraction:**
   - `shdU1_layer`, `shdU1_layer_mem`, `shdU1_blkPub`, `shdU1_blkPub_valid`.
   - `shdU1_blkState`: exact 27-state trajectory `Fin 27 → (shieldS0.Pos → ℤ)` with
     `shdU1_blkState_prefix_some`, `shdU1_blkState_zero`, `shdU1_blkState_i16`,
     `shdU1_blkState_step`, and `shdU1_blkState_last` (exact bridge to
     `(outcWitness_of_adm Rp hOut x hx).y25`).
2. **16-Bit W16U1 Remainder & `Word24` Helpers:**
   - `gfLo16`, `gfHi16`, `mkRemU1`, `remVal_mkRemU1`, `inRange_mkRemU1_lo`, `inRange_mkRemU1_hi`,
     `remLk_mkRemU1_codeTable` (over `famsLogUpW16U1`), plus direct `Word24` top-limb extraction.
3. **Zero-Padding Predicates (`BlkU1PadD`, `BlkU1PadF`, `BlkPadL`), `BlkU1Witness`, & `blkU1Witness_of_spec`:**
   - Extracts `W16Data`, `W16Rels`, `W16Lookups` (over `famsLogUpW16U1`), zero-padding on all 19
     `Dom::D` planes, all `Dom::F` planes, and both `Dom::L` limb planes, and boundary IO directly
     from `CircuitBlock.blockSat_iff` + `shieldU1_shapes_valid` + `shieldU1_shapes_w16Widths`.
4. **Cube-Wide W16U1 Lookup Evaluator, Canonical Active Target into `TbIxU1`, Multiplicities (`< gP`),
   & Fiberwise LogUp Sums:**
   - `BlkU1LkIx`, `blkU1DomPlane`, `blkU1LkValGF`, `blkU1LkAtGF`, `blkU1ExpTupGF`, `blkU1ActTupGF`,
     `blkU1SgTupGF`, `blkU1LkTup`, and `blkU1LkTup_eq_AlkU1` (exact bridge to `AlkU1`).
   - `blkU1TabActiveLen`, `sum_blkU1TabActiveLen_le` (`≤ 127,736` active table entries when `nG ≤ 4`),
     `tabActiveU1`, `rangeTargetU1`, `rangeTargetU1_spec`, `blkU1LkTarget`, `blkU1LkTarget_spec`,
     `blkU1LkTarget_active`, `blkU1LkTup_eq_tabTupU1`, `blkU1LkTup_eq_TU1`.
   - `blkU1Mult`, `blkU1MultTab`, `blkU1Mult_eq_zero_of_not_active`, `blkU1MultTab_pad`,
     `blkU1Mult_lt_gP` (via `hN_u1`), `blkU1MultTab_lt_gP`, `blkU1Lk_denom_ne_zero`,
     `blkU1Mult_sum_fiber_all`, `blkU1Mult_sum_fiber`, `blkU1Mult_logup_sum`, and
     `blkU1Mult_logup_sum_16`.
-/
import ZK60Formal.CircuitBlockFirst
import ZK60Formal.HonestShieldBlockWitness
import ZK60Formal.BlockW16U1LookBase
import ZK60Formal.BlockW16U1LookRel
import ZK60Formal.RunBlkU1Spec

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace ZK60.HonestShieldU1

open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound ZK60.TokenRun ZK60.Layout
open ZK60.HonestShield
open ZK60.ProtocolClassify
open ZK60.ProtocolClassify.RunShapeP
open ZK60.RunShape
open ZK60.RunShape.Shield (ShieldLayer shieldGrp shieldCal shieldS0 shieldShape)
open ZK60.RunShape.ShieldU1 (shieldExportU1 shieldExportU1_length shieldExportU1_uniform
  shieldU1_shapes_valid famsLogUpW16U1 famsOK_shieldU1 shieldU1_shapes_w16Widths ShieldU1Run)
open ZK60.Circuit (gP GF InRange Word16 WordS8 Word24 RemW16 CodeTable ExpTable ActTable
  IsqrtRel NormDivRel HostRel RopeRel ProdRel ResidualRel SoftmaxRowRel SoftmaxDivRel
  maskF ropeSgn tagW tagExp tagAct rangeQuery expQuery actQuery
  word16_iff word24_iff remW16_iff expQuery_iff actQuery_iff
  codeTable_range_iff codeTable_exp_iff codeTable_act_iff obind_eq_some)
open ZK60.Block (BlockShape BlockPublic BlockWit BlockSat blockSpec blockSat_iff blockSpec_class
  i16 flipQ flipK SelFirst blockSat_first)
open ZK60.Layout.R13 (val_lt_of_inRange)
open ZK60.Exec.Block (BlockParams Cm CmData tupK)
open ZK60.Exec.Block.Join.W16 (aPl)
open ZK60.Exec.Block.Join.W16.Tab (tabSubS supW)
open ZK60.Exec.Block.Join.R13H (splitD splitQ splitK splitS splitF splitHt splitHt_append)
open ZK60.Exec.Block.Join.W16U1
open ZK60.Exec.Block.Join.W16U1.Tab
open ZK60.Exec.Block.Join.W16U1.Look
open ZK60.Exec.Slot.Build.Lay (LkW)

/-! ## 1. 26-Layer `export_u1` Accessors & State Trajectory Extraction -/

section StateTrajectory

/-- Shieldstral `export_u1` layer `k < 26` from `shieldExportU1`. -/
def shdU1_layer (k : ℕ) (hk : k < 26) : ShieldLayer :=
  shieldExportU1[k]'(by rw [shieldExportU1_length]; exact hk)

theorem shdU1_layer_mem (k : ℕ) (hk : k < 26) : shdU1_layer k hk ∈ shieldExportU1 :=
  List.getElem_mem (by rw [shieldExportU1_length]; exact hk)

/-- Block `k < 26`'s public data cast to `BlockPublic (shieldShape (shdU1_layer k hk))`,
matching `shdU1_Pk0_eq_blkParams` definitionally. -/
def shdU1_blkPub (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp) (k : ℕ) (hk : k < 26) :
    BlockPublic (shieldShape (shdU1_layer k hk)) :=
  let b := Rp.blks[k]'(by rw [shdU1_blks_length hR]; exact hk)
  cast (congrArg (fun cal => BlockPublic (cal.over shieldS0)) (shdU1_blk_cal_eq hR k hk)) b.pub

private theorem blockPublic_valid_cast {c₁ c₂ : BlockCal} (h : c₁ = c₂)
    (p : BlockPublic (c₁.over shieldS0)) (hp : p.Valid) :
    (cast (congrArg (fun cal => BlockPublic (cal.over shieldS0)) h) p).Valid := by
  subst h; exact hp

private theorem blockSpec_cast {c₁ c₂ : BlockCal} (h : c₁ = c₂)
    (p : BlockPublic (c₁.over shieldS0)) (x : shieldS0.Pos → ℤ) :
    blockSpec (cast (congrArg (fun cal => BlockPublic (cal.over shieldS0)) h) p) x = blockSpec p x := by
  subst h; rfl

theorem shdU1_blkPub_valid (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp)
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid) (k : ℕ) (hk : k < 26) :
    (shdU1_blkPub Rp hR k hk).Valid :=
  blockPublic_valid_cast (shdU1_blk_cal_eq hR k hk) _ (hweights _ (List.getElem_mem _))

private theorem list_take_succ_eq_append {α : Type} :
    ∀ (l : List α) (k : ℕ) (hk : k < l.length),
      l.take (k + 1) = l.take k ++ [l[k]'hk]
  | [], k, hk => by have hf : False := Nat.not_lt_zero k hk; cases hf
  | _ :: _, 0, _ => rfl
  | a :: l, k + 1, hk => by
    have hk' : k < l.length := by simpa using hk
    simpa only [List.take_succ_cons, List.cons_append, List.getElem_cons_succ] using
      congrArg (a :: ·) (list_take_succ_eq_append l k hk')

private theorem runSpecP_adm_eq {Rp : ClassifyRunPublicP shieldS0} {x : shieldS0.Tok → ℕ}
    (hx : (classifyModelP Rp).admissible x) :
    ∃ y25, runSpecP Rp.blks (fun p => Rp.inp.emb (x p.1) p.2) = some y25 := by
  obtain ⟨v, hv⟩ := hx
  change classifySpecP Rp x = some v at hv
  unfold classifySpecP at hv
  obtain ⟨x0, hin, hv⟩ := obind_eq_some.mp hv
  obtain ⟨y25, hrun, -⟩ := obind_eq_some.mp hv
  rw [(inSpec_some hin).2] at hrun
  exact ⟨y25, hrun⟩

/-- Exact 27-state trajectory `x_0, x_1, ..., x_26` across the 26 W16R2 Shieldstral (`export_u1`) blocks. -/
noncomputable def shdU1_blkState (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp)
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid) (hinPub : Rp.inp.Valid)
    (x : shieldS0.Tok → ℕ) (hx : (classifyModelP Rp).admissible x) :
    Fin 27 → (shieldS0.Pos → ℤ) := by
  have _ := hR; have _ := hweights; have _ := hinPub; have _ := hx
  exact fun k => (runSpecP (Rp.blks.take k.val) (fun p => Rp.inp.emb (x p.1) p.2)).getD (fun _ => 0)

theorem shdU1_blkState_prefix_some (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp)
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid) (hinPub : Rp.inp.Valid)
    (x : shieldS0.Tok → ℕ) (hx : (classifyModelP Rp).admissible x) (k : Fin 27) :
    runSpecP (Rp.blks.take k.val) (fun p => Rp.inp.emb (x p.1) p.2)
      = some (shdU1_blkState Rp hR hweights hinPub x hx k) := by
  obtain ⟨y25, hrun⟩ := runSpecP_adm_eq hx
  rw [← List.take_append_drop k.val Rp.blks, runSpecP_append] at hrun
  obtain ⟨sk, hsk, -⟩ := obind_eq_some.mp hrun
  have hget : shdU1_blkState Rp hR hweights hinPub x hx k = sk := by
    change (runSpecP (Rp.blks.take k.val) _).getD (fun _ => 0) = sk
    rw [hsk]; rfl
  rw [hget]; exact hsk

theorem shdU1_blkState_zero (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp)
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid) (hinPub : Rp.inp.Valid)
    (x : shieldS0.Tok → ℕ) (hx : (classifyModelP Rp).admissible x)
    (t : shieldS0.Tok) (c : shieldS0.Wid) :
    shdU1_blkState Rp hR hweights hinPub x hx 0 (t, c) = Rp.inp.emb (x t) c := rfl

theorem shdU1_blkState_i16 (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp)
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid) (hinPub : Rp.inp.Valid)
    (x : shieldS0.Tok → ℕ) (hx : (classifyModelP Rp).admissible x) :
    ∀ (k : Fin 27) (p : shieldS0.Pos), i16 (shdU1_blkState Rp hR hweights hinPub x hx k p) := fun k =>
  runSpecP_class (Rp.blks.take k.val) (fun p => Rp.inp.emb (x p.1) p.2)
    (shdU1_blkState Rp hR hweights hinPub x hx k)
    (fun p => hinPub.emb (x p.1) p.2)
    (shdU1_blkState_prefix_some Rp hR hweights hinPub x hx k)

theorem shdU1_blkState_step (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp)
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid) (hinPub : Rp.inp.Valid)
    (x : shieldS0.Tok → ℕ) (hx : (classifyModelP Rp).admissible x)
    (k : ℕ) (hk : k < 26) :
    blockSpec (shdU1_blkPub Rp hR k hk) (shdU1_blkState Rp hR hweights hinPub x hx ⟨k, by omega⟩)
      = some (shdU1_blkState Rp hR hweights hinPub x hx ⟨k + 1, by omega⟩) := by
  have hk_len : k < Rp.blks.length := by rw [shdU1_blks_length hR]; exact hk
  have h1 := shdU1_blkState_prefix_some Rp hR hweights hinPub x hx ⟨k, by omega⟩
  have h2 := shdU1_blkState_prefix_some Rp hR hweights hinPub x hx ⟨k + 1, by omega⟩
  rw [list_take_succ_eq_append Rp.blks k hk_len, runSpecP_append, h1] at h2
  have hsingle : ∀ (b : RunBlock shieldS0) (y : shieldS0.Pos → ℤ),
      runSpecP [b] y = blockSpec b.pub y := fun b y => by unfold runSpecP; cases blockSpec b.pub y <;> rfl
  change runSpecP [Rp.blks[k]'hk_len] _ = _ at h2
  rw [hsingle] at h2
  exact (blockSpec_cast (shdU1_blk_cal_eq hR k hk) (Rp.blks[k]'hk_len).pub _).trans h2

theorem shdU1_blkState_last (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp)
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid) (hinPub : Rp.inp.Valid) (hOut : Rp.out.Valid)
    (x : shieldS0.Tok → ℕ) (hx : (classifyModelP Rp).admissible x) :
    shdU1_blkState Rp hR hweights hinPub x hx ⟨26, by omega⟩ = (outcWitness_of_adm Rp hOut x hx).y25 := by
  set w := outcWitness_of_adm Rp hOut x hx
  have hrun : runSpecP Rp.blks (fun p => Rp.inp.emb (x p.1) p.2) = some w.y25 := by
    rw [← (inSpec_some w.hin).2]; exact w.hrun
  have htake : Rp.blks.take 26 = Rp.blks := List.take_of_length_le (by rw [shdU1_blks_length hR])
  change (runSpecP (Rp.blks.take 26) _).getD (fun _ => 0) = w.y25
  rw [htake, hrun]; rfl

end StateTrajectory

/-! ## 2. 16-Bit W16U1 Remainder & `Word24` Helpers -/

section Rem16Helpers

/-- Low 16-bit limb of a `GF` element's canonical representative (`0..65535`). -/
def gfLo16 (x : GF) : GF := ((x.val % 2 ^ 16 : ℕ) : GF)

/-- High 16-bit-shifted limb of a `GF` element's canonical representative (`x.val / 2^16`). -/
def gfHi16 (x : GF) : GF := ((x.val / 2 ^ 16 : ℕ) : GF)

theorem gfLo16_zero : gfLo16 0 = 0 := by simp [gfLo16]
theorem gfHi16_zero : gfHi16 0 = 0 := by simp [gfHi16]

theorem gfLo16_add_gfHi16 (x : GF) : gfLo16 x + 2 ^ 16 * gfHi16 x = x := by
  unfold gfLo16 gfHi16
  have h : ((x.val % 2 ^ 16 : ℕ) : GF) + 2 ^ 16 * ((x.val / 2 ^ 16 : ℕ) : GF)
      = (((x.val % 2 ^ 16 + 2 ^ 16 * (x.val / 2 ^ 16) : ℕ)) : GF) := by
    push_cast; ring
  rw [h, Nat.mod_add_div, ZMod.natCast_zmod_val]

theorem gfLo16_inRange16 (x : GF) : InRange 16 (gfLo16 x) :=
  ⟨((x.val % 2 ^ 16 : ℕ) : ℤ), by positivity,
    by exact_mod_cast Nat.mod_lt x.val (show 0 < 2 ^ 16 by norm_num),
    by simp only [gfLo16, Int.cast_natCast]⟩

theorem gfHi16_inRange {bits : ℕ} (hb1 : 16 < bits) (hb2 : bits ≤ 63) (x : GF) (hx : InRange bits x) :
    InRange (bits - 16) (gfHi16 x) := by
  have hv : x.val < 2 ^ (bits - 16) * 2 ^ 16 := by
    rw [← pow_add, show bits - 16 + 16 = bits by omega]
    exact val_lt_of_inRange hb2 hx
  have hq : x.val / 2 ^ 16 < 2 ^ (bits - 16) :=
    Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hv)
  exact ⟨((x.val / 2 ^ 16 : ℕ) : ℤ), by positivity, by exact_mod_cast hq,
    by simp only [gfHi16, Int.cast_natCast]⟩

/-- Construct a `RemP` 16-bit limb pair from a remainder function `f : C → GF` of bit width `bits`:
single-limb `(f, 0)` for `bits ≤ 16`, and `(gfLo16 ∘ f, gfHi16 ∘ f)` for `16 < bits`. -/
def mkRemU1 {C : Type} (bits : ℕ) (f : C → GF) : RemP C :=
  ⟨if bits ≤ 16 then f else fun x => gfLo16 (f x),
   if bits ≤ 16 then fun _ => 0 else fun x => gfHi16 (f x)⟩

theorem mkRemU1_lo_zero {C : Type} (bits : ℕ) (f : C → GF) (x : C) (hx : f x = 0) :
    (mkRemU1 bits f).lo x = 0 := by
  unfold mkRemU1; dsimp only
  by_cases hb : bits ≤ 16
  · rw [ite_eq_left hb]; exact hx
  · rw [ite_eq_right hb, hx, gfLo16_zero]

theorem mkRemU1_hi_zero {C : Type} (bits : ℕ) (f : C → GF) (x : C) (hx : f x = 0) :
    (mkRemU1 bits f).hi x = 0 := by
  unfold mkRemU1; dsimp only
  by_cases hb : bits ≤ 16
  · rw [ite_eq_left hb]
  · rw [ite_eq_right hb, hx, gfHi16_zero]

theorem remVal_mkRemU1 {C : Type} (bits : ℕ) (f : C → GF) (x : C) :
    remVal bits ((mkRemU1 bits f).lo x) ((mkRemU1 bits f).hi x) = f x := by
  unfold remVal mkRemU1; dsimp only
  by_cases hb : bits ≤ 16
  · rw [ite_eq_left hb, ite_eq_left hb]
  · rw [ite_eq_right hb, ite_eq_right hb, ite_eq_right hb]
    exact gfLo16_add_gfHi16 (f x)

theorem inRange_zero (w : ℕ) : InRange w (0 : GF) :=
  ⟨0, le_rfl, by positivity, by simp⟩

theorem word16_zero : Word16 (0 : GF) :=
  ⟨32768, by norm_num, by norm_num, by simp⟩

theorem inRange_mkRemU1_lo {C : Type} {bits : ℕ} (f : C → GF) (x : C) (hx : InRange bits (f x)) :
    InRange (min bits 16) ((mkRemU1 bits f).lo x) := by
  unfold mkRemU1; dsimp only
  by_cases hb : bits ≤ 16
  · rw [ite_eq_left hb, Nat.min_eq_left hb]; exact hx
  · rw [ite_eq_right hb, Nat.min_eq_right (by omega)]; exact gfLo16_inRange16 (f x)

theorem inRange_mkRemU1_hi {C : Type} {bits : ℕ} (hb : bits ≤ 63) (f : C → GF) (x : C) (hx : InRange bits (f x)) :
    InRange (bits - 16) ((mkRemU1 bits f).hi x) := by
  unfold mkRemU1; dsimp only
  by_cases hle : bits ≤ 16
  · rw [ite_eq_left hle]; exact inRange_zero _
  · rw [ite_eq_right hle]; exact gfHi16_inRange (by omega) hb (f x) hx

private theorem mem_famsU1_3 : (tagW 3, 3) ∈ famsLogUpW16U1 := by decide
private theorem mem_famsU1_4 : (tagW 4, 4) ∈ famsLogUpW16U1 := by decide
private theorem mem_famsU1_5 : (tagW 5, 5) ∈ famsLogUpW16U1 := by decide
private theorem mem_famsU1_6 : (tagW 6, 6) ∈ famsLogUpW16U1 := by decide
private theorem mem_famsU1_7 : (tagW 7, 7) ∈ famsLogUpW16U1 := by decide
private theorem mem_famsU1_8 : (tagW 8, 8) ∈ famsLogUpW16U1 := by decide
private theorem mem_famsU1_12 : (tagW 12, 12) ∈ famsLogUpW16U1 := by decide
private theorem mem_famsU1_13 : (tagW 13, 13) ∈ famsLogUpW16U1 := by decide
private theorem mem_famsU1_15 : (tagW 15, 15) ∈ famsLogUpW16U1 := by decide
private theorem mem_famsU1_16 : (tagW 16, 16) ∈ famsLogUpW16U1 := by decide

theorem remLk_mkRemU1_codeTable {C : Type} (exp : ℤ → ℤ) (act : ℕ → ℤ → ℤ) (nG : ℕ)
    {bits : ℕ} (hb : bits ≤ 63)
    (hw : (tagW bits, bits) ∈ famsLogUpW16U1 ∨ 16 < bits)
    (hhi : 16 < bits → (tagW (bits - 16), bits - 16) ∈ famsLogUpW16U1)
    (f : C → GF) (x : C) (hx : InRange bits (f x)) :
    ∀ q ∈ remLk bits ((mkRemU1 bits f).lo x) ((mkRemU1 bits f).hi x),
      CodeTable famsLogUpW16U1 exp act nG q := by
  unfold remLk mkRemU1; dsimp only
  by_cases hle : bits ≤ 16
  · rw [ite_eq_left hle, ite_eq_left hle]
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rw [hq]
    exact (codeTable_range_iff famsOK_shieldU1 exp act nG (hw.resolve_right (by omega)) _).mpr hx
  · rw [ite_eq_right hle, ite_eq_right hle, ite_eq_right hle]
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact (codeTable_range_iff famsOK_shieldU1 exp act nG mem_famsU1_16 _).mpr (gfLo16_inRange16 (f x))
    · exact (codeTable_range_iff famsOK_shieldU1 exp act nG (hhi (by omega)) _).mpr
        (gfHi16_inRange (by omega) hb (f x) hx)

theorem gfByte_codeTable_u1 (exp : ℤ → ℤ) (act : ℕ → ℤ → ℤ) (nG n : ℕ) (x : GF) (k : Fin n) :
    CodeTable famsLogUpW16U1 exp act nG (rangeQuery (tagW 8) (gfByte n x k)) :=
  (codeTable_range_iff famsOK_shieldU1 exp act nG mem_famsU1_8 _).mpr (gfByte_inRange8 n x k)

end Rem16Helpers

/-! ## 3. Zero-Padding Predicates, `BlkU1Witness`, & `blkU1Witness_of_spec` -/

section BlockWitness

private abbrev Bt (Ly : ShieldLayer) : Type := Exec.Block.Join.R13H.CtR (Exec.Block.DefR13.cfgShieldR13 Ly)
private abbrev Bw (Ly : ShieldLayer) : Type := Exec.Block.Join.R13H.CwR (Exec.Block.DefR13.cfgShieldR13 Ly)
private abbrev Bg (Ly : ShieldLayer) : Type := Exec.Block.Join.R13H.CgR (Exec.Block.DefR13.cfgShieldR13 Ly)
private abbrev Bj (Ly : ShieldLayer) : Type := Exec.Block.Join.R13H.CjR (Exec.Block.DefR13.cfgShieldR13 Ly)
private abbrev Bd (Ly : ShieldLayer) : Type := Exec.Block.Join.R13H.CdR (Exec.Block.DefR13.cfgShieldR13 Ly)
private abbrev Bf (Ly : ShieldLayer) : Type := Exec.Block.Join.R13H.CfR (Exec.Block.DefR13.cfgShieldR13 Ly)

private def u1Pick3 {α : Type} (x0 x1 x2 : α) (i : Fin 3) : α :=
  match i.val with | 0 => x0 | 1 => x1 | _ => x2

private theorem u1Pick3_0 {α : Type} (x0 x1 x2 : α) : u1Pick3 x0 x1 x2 0 = x0 := rfl
private theorem u1Pick3_1 {α : Type} (x0 x1 x2 : α) : u1Pick3 x0 x1 x2 1 = x1 := rfl
private theorem u1Pick3_2 {α : Type} (x0 x1 x2 : α) : u1Pick3 x0 x1 x2 2 = x2 := rfl

private def onD {Ly : ShieldLayer} (f : shieldS0.Pos → GF) (x : Bt Ly × Bw Ly) : GF :=
  if h : Exec.msbIndex 12 x.2 < 3072 then f (blkTokInv x.1, ⟨Exec.msbIndex 12 x.2, h⟩) else 0

private def onF (Ly : ShieldLayer) (f : (shieldShape Ly).Tok × (shieldShape Ly).Hid → GF)
    (x : Bt Ly × Bf Ly) : GF :=
  if h : Exec.msbIndex 14 x.2 < 9216 then f (blkTokInv x.1, ⟨Exec.msbIndex 14 x.2, h⟩) else 0

private def qPt (Ly : ShieldLayer) (x : Bt Ly × ((Bg Ly × Bj Ly) × Bd Ly)) :
    (shieldShape Ly).Tok × (shieldShape Ly).QC :=
  (blkTokInv x.1, (blkSlotInv x.2.1, blkHdInv x.2.2))

private def kPt (Ly : ShieldLayer) (x : Bt Ly × (Bg Ly × Bd Ly)) :
    (shieldShape Ly).Tok × (shieldShape Ly).KC :=
  (blkTokInv x.1, (blkGrpInv x.2.1, blkHdInv x.2.2))

private def sPt (Ly : ShieldLayer) (x : (Bg Ly × Bj Ly) × Bt Ly × Bt Ly) :
    Fin (shieldShape Ly).H × (shieldShape Ly).Tok × (shieldShape Ly).Tok :=
  (blkSlotInv x.1, blkTokInv x.2.1, blkTokInv x.2.2)

private def htPt (Ly : ShieldLayer) (r : (Bg Ly × Bj Ly) × Bt Ly) :
    Fin (shieldShape Ly).H × (shieldShape Ly).Tok :=
  (blkSlotInv r.1, blkTokInv r.2)

private theorem onD_eq_p {Ly : ShieldLayer} (f : shieldS0.Pos → GF) (x : Bt Ly × Bw Ly) (h : Exec.msbIndex 12 x.2 < 3072) :
    onD f x = f (blkTokInv x.1, ⟨Exec.msbIndex 12 x.2, h⟩) := dite_eq_left h

private theorem onD_eq {Ly : ShieldLayer} (f : shieldS0.Pos → GF) (ct : Bt Ly) (cw : Bw Ly) (h : Exec.msbIndex 12 cw < 3072) :
    onD f (ct, cw) = f (blkTokInv ct, ⟨Exec.msbIndex 12 cw, h⟩) := onD_eq_p f (ct, cw) h

private theorem onD_pad {Ly : ShieldLayer} (f : shieldS0.Pos → GF) (ct : Bt Ly) (cw : Bw Ly) (h : ¬ Exec.msbIndex 12 cw < 3072) :
    onD f (ct, cw) = 0 := dite_eq_right h

private theorem onF_eq_p (Ly : ShieldLayer) (f : (shieldShape Ly).Tok × (shieldShape Ly).Hid → GF)
    (x : Bt Ly × Bf Ly) (h : Exec.msbIndex 14 x.2 < 9216) :
    onF Ly f x = f (blkTokInv x.1, ⟨Exec.msbIndex 14 x.2, h⟩) := dite_eq_left h

private theorem onF_eq (Ly : ShieldLayer) (f : (shieldShape Ly).Tok × (shieldShape Ly).Hid → GF)
    (ct : Bt Ly) (cf : Bf Ly) (h : Exec.msbIndex 14 cf < 9216) :
    onF Ly f (ct, cf) = f (blkTokInv ct, ⟨Exec.msbIndex 14 cf, h⟩) := onF_eq_p Ly f (ct, cf) h

private theorem onF_pad (Ly : ShieldLayer) (f : (shieldShape Ly).Tok × (shieldShape Ly).Hid → GF)
    (ct : Bt Ly) (cf : Bf Ly) (h : ¬ Exec.msbIndex 14 cf < 9216) :
    onF Ly f (ct, cf) = 0 := dite_eq_right h

private theorem onD_dPos (Ly : ShieldLayer) (f : shieldS0.Pos → GF) (p : shieldS0.Pos) :
    onD f ((shdP_bitLay Ly).dPos p) = f p := by
  have hp2 : p.2.val < 3072 := p.2.isLt
  have hidx : Exec.msbIndex 12 ((shdP_bitLay Ly).dPos p).2 = p.2.val :=
    Exec.msbIndex_msbBits 12 p.2.val (by omega)
  exact (onD_eq_p f ((shdP_bitLay Ly).dPos p) (lt_of_eq_of_lt hidx hp2)).trans
    (congrArg f (Prod.ext (blkTokInv_emb Ly p.1) (Fin.ext hidx)))

private theorem onF_fPos (Ly : ShieldLayer) (f : (shieldShape Ly).Tok × (shieldShape Ly).Hid → GF)
    (p : (shieldShape Ly).Tok × (shieldShape Ly).Hid) : onF Ly f ((shdP_bitLay Ly).fPos p) = f p := by
  have hp2 : p.2.val < 9216 := p.2.isLt
  have hidx : Exec.msbIndex 14 ((shdP_bitLay Ly).fPos p).2 = p.2.val :=
    Exec.msbIndex_msbBits 14 p.2.val (by omega)
  exact (onF_eq_p Ly f ((shdP_bitLay Ly).fPos p) (lt_of_eq_of_lt hidx hp2)).trans
    (congrArg f (Prod.ext (blkTokInv_emb Ly p.1) (Fin.ext hidx)))

private theorem onD_wid (Ly : ShieldLayer) (f : shieldS0.Pos → GF) (ct : Bt Ly) (i : (shieldShape Ly).Wid) :
    onD f (ct, (shdP_bitLay Ly).wid.emb i) = f (blkTokInv ct, i) :=
  (congrArg (onD f) (Prod.ext (emb_blkTokInv Ly ct).symm rfl :
    (ct, (shdP_bitLay Ly).wid.emb i) = (shdP_bitLay Ly).dPos (blkTokInv ct, i))).trans
    (onD_dPos Ly f (blkTokInv ct, i))

private theorem onF_hid (Ly : ShieldLayer) (f : (shieldShape Ly).Tok × (shieldShape Ly).Hid → GF)
    (ct : Bt Ly) (k : (shieldShape Ly).Hid) :
    onF Ly f (ct, (shdP_bitLay Ly).hid.emb k) = f (blkTokInv ct, k) :=
  (congrArg (onF Ly f) (Prod.ext (emb_blkTokInv Ly ct).symm rfl :
    (ct, (shdP_bitLay Ly).hid.emb k) = (shdP_bitLay Ly).fPos (blkTokInv ct, k))).trans
    (onF_fPos Ly f (blkTokInv ct, k))

private theorem qPos_qPt (Ly : ShieldLayer) (x : Bt Ly × ((Bg Ly × Bj Ly) × Bd Ly)) :
    (shdP_bitLay Ly).qPos (qPt Ly x) = x :=
  Prod.ext (emb_blkTokInv Ly x.1) (Prod.ext (slot_blkSlotInv Ly x.2.1) (emb_blkHdInv Ly x.2.2))

private theorem kPos_kPt (Ly : ShieldLayer) (x : Bt Ly × (Bg Ly × Bd Ly)) :
    (shdP_bitLay Ly).kPos (kPt Ly x) = x :=
  Prod.ext (emb_blkTokInv Ly x.1) (Prod.ext (emb_blkGrpInv Ly x.2.1) (emb_blkHdInv Ly x.2.2))

private theorem sPos_sPt (Ly : ShieldLayer) (x : (Bg Ly × Bj Ly) × Bt Ly × Bt Ly) :
    (shdP_bitLay Ly).sPos (sPt Ly x) = x :=
  Prod.ext (slot_blkSlotInv Ly x.1) (Prod.ext (emb_blkTokInv Ly x.2.1) (emb_blkTokInv Ly x.2.2))

private theorem qPt_qPos (Ly : ShieldLayer) (p : (shieldShape Ly).Tok × (shieldShape Ly).QC) :
    qPt Ly ((shdP_bitLay Ly).qPos p) = p := by
  unfold qPt; dsimp only
  exact Prod.ext (blkTokInv_emb Ly p.1) (Prod.ext (blkSlotInv_slot Ly p.2.1) (blkHdInv_emb Ly p.2.2))

private theorem kPt_kPos (Ly : ShieldLayer) (p : (shieldShape Ly).Tok × (shieldShape Ly).KC) :
    kPt Ly ((shdP_bitLay Ly).kPos p) = p := by
  unfold kPt; dsimp only
  exact Prod.ext (blkTokInv_emb Ly p.1) (Prod.ext (blkGrpInv_emb Ly p.2.1) (blkHdInv_emb Ly p.2.2))

private theorem sPt_sPos (Ly : ShieldLayer) (p : Fin (shieldShape Ly).H × (shieldShape Ly).Tok × (shieldShape Ly).Tok) :
    sPt Ly ((shdP_bitLay Ly).sPos p) = p := by
  unfold sPt; dsimp only
  exact Prod.ext (blkSlotInv_slot Ly p.1) (Prod.ext (blkTokInv_emb Ly p.2.1) (blkTokInv_emb Ly p.2.2))

private theorem qPt_flip (Ly : ShieldLayer) (x : Bt Ly × ((Bg Ly × Bj Ly) × Bd Ly)) :
    qPt Ly (x.1, (x.2.1, (shdP_bitLay Ly).flip x.2.2)) = flipQ (qPt Ly x) := by
  unfold qPt flipQ; dsimp only
  exact congrArg (fun d : Bool × Fin 64 => (blkTokInv x.1, (blkSlotInv x.2.1, d))) (blkHdInv_flip Ly x.2.2)

private theorem kPt_flip (Ly : ShieldLayer) (x : Bt Ly × (Bg Ly × Bd Ly)) :
    kPt Ly (x.1, (x.2.1, (shdP_bitLay Ly).flip x.2.2)) = flipK (kPt Ly x) := by
  unfold kPt flipK; dsimp only
  exact congrArg (fun d : Bool × Fin 64 => (blkTokInv x.1, (blkGrpInv x.2.1, d))) (blkHdInv_flip Ly x.2.2)

private theorem qPt_snd_emb (Ly : ShieldLayer) (x : Bt Ly × ((Bg Ly × Bj Ly) × Bd Ly)) :
    x.2 = ((shdP_bitLay Ly).slot (qPt Ly x).2.1, (shdP_bitLay Ly).hd.emb (qPt Ly x).2.2) := by
  unfold qPt; dsimp only
  exact Prod.ext (slot_blkSlotInv Ly x.2.1).symm (emb_blkHdInv Ly x.2.2).symm

private theorem kPt_snd_emb (Ly : ShieldLayer) (x : Bt Ly × (Bg Ly × Bd Ly)) :
    x.2 = ((shdP_bitLay Ly).grp.emb (kPt Ly x).2.1, (shdP_bitLay Ly).hd.emb (kPt Ly x).2.2) := by
  unfold kPt; dsimp only
  exact Prod.ext (emb_blkGrpInv Ly x.2.1).symm (emb_blkHdInv Ly x.2.2).symm

private structure ValBox (α : Type) where
  val : α

private theorem valBox_val_mk {α : Type} (x : α) : ValBox.val (ValBox.mk x) = x := rfl

private theorem w16Pub_gD_pos (Ly : ShieldLayer) (Pb : BlockPublic (shieldShape Ly))
    (ct : Bt Ly) (cw : Bw Ly) (h : Exec.msbIndex 12 cw < 3072) :
    (shdP_w16Pub Ly Pb).gD (ct, cw) = 1 :=
  (congrArg (shdP_w16Pub Ly Pb).gD (Prod.ext (emb_blkTokInv Ly ct).symm (Exec.msbBits_msbIndex 12 cw).symm :
    (ct, cw) = (shdP_bitLay Ly).dPos (blkTokInv ct, ⟨Exec.msbIndex 12 cw, h⟩))).trans
    ((shdP_w16Pub Ly Pb).gD_one _)

private theorem w16Pub_gD_neg (Ly : ShieldLayer) (Pb : BlockPublic (shieldShape Ly))
    (ct : Bt Ly) (cw : Bw Ly) (h : ¬ Exec.msbIndex 12 cw < 3072) :
    (shdP_w16Pub Ly Pb).gD (ct, cw) = 0 :=
  (shdP_w16Pub Ly Pb).gD_pad ct cw fun i hi =>
    have hi3 : i.val < 3072 := i.isLt
    h (lt_of_eq_of_lt ((congrArg (Exec.msbIndex 12) hi.symm).trans
      (Exec.msbIndex_msbBits 12 i.val (by omega))) hi3)

private def gFBox (Ly : ShieldLayer) : ValBox (Bt Ly × Bf Ly → GF) :=
  ⟨fun p => if Exec.msbIndex 14 p.2 < 9216 then (1 : GF) else 0⟩

private theorem w16Pub_gF_eq_box (Ly : ShieldLayer) (Pb : BlockPublic (shieldShape Ly)) :
    (shdP_w16Pub Ly Pb).gF = (gFBox Ly).val := rfl

private theorem gFBox_eq (Ly : ShieldLayer) :
    gFBox Ly = ⟨fun p => if Exec.msbIndex 14 p.2 < 9216 then (1 : GF) else 0⟩ := rfl

private theorem w16Pub_gF_pos (Ly : ShieldLayer) (Pb : BlockPublic (shieldShape Ly))
    (ct : Bt Ly) (cf : Bf Ly) (h : Exec.msbIndex 14 cf < 9216) :
    (shdP_w16Pub Ly Pb).gF (ct, cf) = 1 :=
  (congrArg (shdP_w16Pub Ly Pb).gF (Prod.ext (emb_blkTokInv Ly ct).symm (Exec.msbBits_msbIndex 14 cf).symm :
    (ct, cf) = (shdP_bitLay Ly).fPos (blkTokInv ct, ⟨Exec.msbIndex 14 cf, h⟩))).trans
    ((shdP_w16Pub Ly Pb).gF_one _)

private theorem w16Pub_gF_neg (Ly : ShieldLayer) (Pb : BlockPublic (shieldShape Ly))
    (ct : Bt Ly) (cf : Bf Ly) (h : ¬ Exec.msbIndex 14 cf < 9216) :
    (shdP_w16Pub Ly Pb).gF (ct, cf) = 0 := by
  have hdef : (shdP_w16Pub Ly Pb).gF =
      fun p : Bt Ly × Bf Ly => if Exec.msbIndex 14 p.2 < 9216 then (1 : GF) else 0 :=
    (w16Pub_gF_eq_box Ly Pb).trans ((congrArg ValBox.val (gFBox_eq Ly)).trans (valBox_val_mk _))
  exact (congrFun hdef (ct, cf)).trans (ite_eq_right h)

private theorem w16Pub_gamA (Ly : ShieldLayer) (Pb : BlockPublic (shieldShape Ly))
    (ct : Bt Ly) (cw : Bw Ly) (h : Exec.msbIndex 12 cw < 3072) :
    (shdP_w16Pub Ly Pb).gamA (ct, cw) = (Pb.gA ⟨Exec.msbIndex 12 cw, h⟩ : GF) :=
  (congrArg (shdP_w16Pub Ly Pb).gamA (Prod.ext (emb_blkTokInv Ly ct).symm (Exec.msbBits_msbIndex 12 cw).symm :
    (ct, cw) = (shdP_bitLay Ly).dPos (blkTokInv ct, ⟨Exec.msbIndex 12 cw, h⟩))).trans
    ((shdP_w16Pub Ly Pb).gamA_emb _)

private theorem w16Pub_gamM (Ly : ShieldLayer) (Pb : BlockPublic (shieldShape Ly))
    (ct : Bt Ly) (cw : Bw Ly) (h : Exec.msbIndex 12 cw < 3072) :
    (shdP_w16Pub Ly Pb).gamM (ct, cw) = (Pb.gM ⟨Exec.msbIndex 12 cw, h⟩ : GF) :=
  (congrArg (shdP_w16Pub Ly Pb).gamM (Prod.ext (emb_blkTokInv Ly ct).symm (Exec.msbBits_msbIndex 12 cw).symm :
    (ct, cw) = (shdP_bitLay Ly).dPos (blkTokInv ct, ⟨Exec.msbIndex 12 cw, h⟩))).trans
    ((shdP_w16Pub Ly Pb).gamM_emb _)

private theorem w16Pub_cosT (Ly : ShieldLayer) (Pb : BlockPublic (shieldShape Ly)) (x) :
    (shdP_w16Pub Ly Pb).cosT x = (Pb.cos (qPt Ly x).1 (qPt Ly x).2.2.2 : GF) := by
  conv_lhs => rw [← qPos_qPt Ly x]
  exact (shdP_w16Pub Ly Pb).cosT_emb (qPt Ly x)

private theorem w16Pub_sinT (Ly : ShieldLayer) (Pb : BlockPublic (shieldShape Ly)) (x) :
    (shdP_w16Pub Ly Pb).sinT x = ((ropeSgn (qPt Ly x).2.2.1 * Pb.sin (qPt Ly x).1 (qPt Ly x).2.2.2 : ℤ) : GF) := by
  conv_lhs => rw [← qPos_qPt Ly x]
  exact (shdP_w16Pub Ly Pb).sinT_emb (qPt Ly x)

private theorem w16Pub_cosK (Ly : ShieldLayer) (Pb : BlockPublic (shieldShape Ly)) (x) :
    (shdP_w16Pub Ly Pb).cosK x = (Pb.cos (kPt Ly x).1 (kPt Ly x).2.2.2 : GF) := by
  conv_lhs => rw [← kPos_kPt Ly x]
  exact (shdP_w16Pub Ly Pb).cosK_emb (kPt Ly x)

private theorem w16Pub_sinK (Ly : ShieldLayer) (Pb : BlockPublic (shieldShape Ly)) (x) :
    (shdP_w16Pub Ly Pb).sinK x = ((ropeSgn (kPt Ly x).2.2.1 * Pb.sin (kPt Ly x).1 (kPt Ly x).2.2.2 : ℤ) : GF) := by
  conv_lhs => rw [← kPos_kPt Ly x]
  exact (shdP_w16Pub Ly Pb).sinK_emb (kPt Ly x)

private theorem w16Pub_mask (Ly : ShieldLayer) (Pb : BlockPublic (shieldShape Ly)) (x) :
    (shdP_w16Pub Ly Pb).mask x = maskF (sPt Ly x).2.1 (sPt Ly x).2.2 := by
  conv_lhs => rw [← sPos_sPt Ly x]
  exact (shdP_w16Pub Ly Pb).mask_emb (sPt Ly x)

private theorem w16Pub_Wo_pad_cw (Ly : ShieldLayer) (Pb : BlockPublic (shieldShape Ly))
    (qc : (Bg Ly × Bj Ly) × Bd Ly) (cw : Bw Ly) (h : ¬ Exec.msbIndex 12 cw < 3072) :
    (shdP_w16Pub Ly Pb).Wo qc cw = 0 := dite_eq_right h

private def wgBox (Ly : ShieldLayer) (Pb : BlockPublic (shieldShape Ly)) :
    ValBox (Bw Ly → Bf Ly → GF) :=
  ⟨fun cw cf =>
    if hw : Exec.msbIndex 12 cw < 3072 then
      if hf : Exec.msbIndex 14 cf < 9216 then
        let f : (shieldShape Ly).Hid := ⟨Exec.msbIndex 14 cf, hf⟩
        ((Pb.wg ⟨Exec.msbIndex 12 cw, hw⟩ f * (Pb.mg f : ℤ) : ℤ) : GF)
      else 0
    else 0⟩

private theorem w16Pub_Wg_eq_box (Ly : ShieldLayer) (Pb : BlockPublic (shieldShape Ly)) :
    ((shdP_w16Pub Ly Pb).Wg : Bw Ly → Bf Ly → GF) = (wgBox Ly Pb).val := rfl

private theorem wgBox_eq (Ly : ShieldLayer) (Pb : BlockPublic (shieldShape Ly)) :
    wgBox Ly Pb =
      ⟨fun cw cf =>
        if hw : Exec.msbIndex 12 cw < 3072 then
          if hf : Exec.msbIndex 14 cf < 9216 then
            let f : (shieldShape Ly).Hid := ⟨Exec.msbIndex 14 cf, hf⟩
            ((Pb.wg ⟨Exec.msbIndex 12 cw, hw⟩ f * (Pb.mg f : ℤ) : ℤ) : GF)
          else 0
        else 0⟩ := rfl

private theorem w16Pub_Wg_pad_cf (Ly : ShieldLayer) (Pb : BlockPublic (shieldShape Ly))
    (cw : Bw Ly) (cf : Bf Ly) (h : ¬ Exec.msbIndex 14 cf < 9216) : (shdP_w16Pub Ly Pb).Wg cw cf = 0 := by
  have hdef := (w16Pub_Wg_eq_box Ly Pb).trans ((congrArg ValBox.val (wgBox_eq Ly Pb)).trans (valBox_val_mk _))
  refine (congrFun (congrFun hdef cw) cf).trans ?_
  dsimp only
  by_cases hw : Exec.msbIndex 12 cw < 3072
  · rw [dite_eq_left hw]; exact dite_eq_right h
  · exact dite_eq_right hw

private def wuBox (Ly : ShieldLayer) (Pb : BlockPublic (shieldShape Ly)) :
    ValBox (Bw Ly → Bf Ly → GF) :=
  ⟨fun cw cf =>
    if hw : Exec.msbIndex 12 cw < 3072 then
      if hf : Exec.msbIndex 14 cf < 9216 then
        let f : (shieldShape Ly).Hid := ⟨Exec.msbIndex 14 cf, hf⟩
        ((Pb.wu ⟨Exec.msbIndex 12 cw, hw⟩ f * (Pb.mu f : ℤ) : ℤ) : GF)
      else 0
    else 0⟩

private theorem w16Pub_Wu_eq_box (Ly : ShieldLayer) (Pb : BlockPublic (shieldShape Ly)) :
    ((shdP_w16Pub Ly Pb).Wu : Bw Ly → Bf Ly → GF) = (wuBox Ly Pb).val := rfl

private theorem wuBox_eq (Ly : ShieldLayer) (Pb : BlockPublic (shieldShape Ly)) :
    wuBox Ly Pb =
      ⟨fun cw cf =>
        if hw : Exec.msbIndex 12 cw < 3072 then
          if hf : Exec.msbIndex 14 cf < 9216 then
            let f : (shieldShape Ly).Hid := ⟨Exec.msbIndex 14 cf, hf⟩
            ((Pb.wu ⟨Exec.msbIndex 12 cw, hw⟩ f * (Pb.mu f : ℤ) : ℤ) : GF)
          else 0
        else 0⟩ := rfl

private theorem w16Pub_Wu_pad_cf (Ly : ShieldLayer) (Pb : BlockPublic (shieldShape Ly))
    (cw : Bw Ly) (cf : Bf Ly) (h : ¬ Exec.msbIndex 14 cf < 9216) : (shdP_w16Pub Ly Pb).Wu cw cf = 0 := by
  have hdef := (w16Pub_Wu_eq_box Ly Pb).trans ((congrArg ValBox.val (wuBox_eq Ly Pb)).trans (valBox_val_mk _))
  refine (congrFun (congrFun hdef cw) cf).trans ?_
  dsimp only
  by_cases hw : Exec.msbIndex 12 cw < 3072
  · rw [dite_eq_left hw]; exact dite_eq_right h
  · exact dite_eq_right hw

private def wdBox (Ly : ShieldLayer) (Pb : BlockPublic (shieldShape Ly)) :
    ValBox (Bf Ly → Bw Ly → GF) :=
  ⟨fun cf cw =>
    if hf : Exec.msbIndex 14 cf < 9216 then
      if hw : Exec.msbIndex 12 cw < 3072 then
        let j : (shieldShape Ly).Wid := ⟨Exec.msbIndex 12 cw, hw⟩
        ((Pb.wd ⟨Exec.msbIndex 14 cf, hf⟩ j * (Pb.md j : ℤ) : ℤ) : GF)
      else 0
    else 0⟩

private theorem w16Pub_Wd_eq_box (Ly : ShieldLayer) (Pb : BlockPublic (shieldShape Ly)) :
    ((shdP_w16Pub Ly Pb).Wd : Bf Ly → Bw Ly → GF) = (wdBox Ly Pb).val := rfl

private theorem wdBox_eq (Ly : ShieldLayer) (Pb : BlockPublic (shieldShape Ly)) :
    wdBox Ly Pb =
      ⟨fun cf cw =>
        if hf : Exec.msbIndex 14 cf < 9216 then
          if hw : Exec.msbIndex 12 cw < 3072 then
            let j : (shieldShape Ly).Wid := ⟨Exec.msbIndex 12 cw, hw⟩
            ((Pb.wd ⟨Exec.msbIndex 14 cf, hf⟩ j * (Pb.md j : ℤ) : ℤ) : GF)
          else 0
        else 0⟩ := rfl

private theorem w16Pub_Wd_pad_cw (Ly : ShieldLayer) (Pb : BlockPublic (shieldShape Ly))
    (cf : Bf Ly) (cw : Bw Ly) (h : ¬ Exec.msbIndex 12 cw < 3072) : (shdP_w16Pub Ly Pb).Wd cf cw = 0 := by
  have hdef := (w16Pub_Wd_eq_box Ly Pb).trans ((congrArg ValBox.val (wdBox_eq Ly Pb)).trans (valBox_val_mk _))
  refine (congrFun (congrFun hdef cf) cw).trans ?_
  dsimp only
  by_cases hf : Exec.msbIndex 14 cf < 9216
  · rw [dite_eq_left hf]; exact dite_eq_right h
  · exact dite_eq_right hf

private theorem sum_cw_eq (Ly : ShieldLayer) (f : Bw Ly → GF)
    (hpad : ∀ c, ¬ Exec.msbIndex 12 c < 3072 → f c = 0) :
    ∑ c, f c = ∑ i : (shieldShape Ly).Wid, f ((shdP_bitLay Ly).wid.emb i) :=
  sum_emb (shdP_bitLay Ly).wid f
    (fun c hc => hpad c (fun hlt => hc ⟨Exec.msbIndex 12 c, hlt⟩ (Exec.msbBits_msbIndex 12 c)))

private theorem sum_cf_eq (Ly : ShieldLayer) (f : Bf Ly → GF)
    (hpad : ∀ c, ¬ Exec.msbIndex 14 c < 9216 → f c = 0) :
    ∑ c, f c = ∑ k : (shieldShape Ly).Hid, f ((shdP_bitLay Ly).hid.emb k) :=
  sum_emb (shdP_bitLay Ly).hid f
    (fun c hc => hpad c (fun hlt => hc ⟨Exec.msbIndex 14 c, hlt⟩ (Exec.msbBits_msbIndex 14 c)))

private theorem sum_ct_eq (Ly : ShieldLayer) (f : Bt Ly → GF) :
    ∑ c, f c = ∑ t : (shieldShape Ly).Tok, f ((shdP_bitLay Ly).tok.emb t) :=
  sum_emb (shdP_bitLay Ly).tok f (fun c hc => by have hf : False := hc (blkTokInv c) (emb_blkTokInv Ly c); cases hf)

private theorem sum_cd_eq (Ly : ShieldLayer) (f : Bd Ly → GF) :
    ∑ c, f c = ∑ d : (shieldShape Ly).HD, f ((shdP_bitLay Ly).hd.emb d) :=
  sum_emb (shdP_bitLay Ly).hd f (fun c hc => by have hf : False := hc (blkHdInv c) (emb_blkHdInv Ly c); cases hf)

private theorem sum_qc_eq (Ly : ShieldLayer) (f : (Bg Ly × Bj Ly) × Bd Ly → GF) :
    ∑ c, f c = ∑ qc : (shieldShape Ly).QC, f ((shdP_bitLay Ly).slot qc.1, (shdP_bitLay Ly).hd.emb qc.2) :=
  (Equiv.sum_comp
    { toFun := fun qc : (shieldShape Ly).QC => ((shdP_bitLay Ly).slot qc.1, (shdP_bitLay Ly).hd.emb qc.2)
      invFun := fun c => (blkSlotInv c.1, blkHdInv c.2)
      left_inv := fun qc => Prod.ext (blkSlotInv_slot Ly qc.1) (blkHdInv_emb Ly qc.2)
      right_inv := fun c => Prod.ext (slot_blkSlotInv Ly c.1) (emb_blkHdInv Ly c.2) } f).symm

private def u1LimbPlaneOfIdx (l : Fin 3 → Fin 3 → (Fin 7 → Bool) → GF) (idx : ℕ) : GF :=
  if h : idx / 128 < 9 then
    l ⟨(idx / 128) / 3, by omega⟩ ⟨(idx / 128) % 3, by omega⟩ (Exec.msbBits 7 (idx % 128))
  else 0

private def u1LimbPlaneOf (l : Fin 3 → Fin 3 → (Fin 7 → Bool) → GF) (b : Fin 14 → Bool) : GF :=
  u1LimbPlaneOfIdx l (Exec.msbIndex 14 b)

private theorem u1LimbPlaneOf_active (l : Fin 3 → Fin 3 → (Fin 7 → Bool) → GF) (i k : Fin 3) (t : Fin 7 → Bool) :
    u1LimbPlaneOf l (Exec.msbBits 14 ((3 * i.val + k.val) * 128 + Exec.msbIndex 7 t)) = l i k t := by
  have ht := Exec.msbIndex_lt 7 t; have hi := i.isLt; have hk := k.isLt
  unfold u1LimbPlaneOf u1LimbPlaneOfIdx
  rw [Exec.msbIndex_msbBits 14 _ (by omega), dite_eq_left (by omega)]
  have hi' : (⟨(((3 * i.val + k.val) * 128 + Exec.msbIndex 7 t) / 128) / 3, by omega⟩ : Fin 3) = i :=
    Fin.ext (by dsimp only; omega)
  have hk' : (⟨(((3 * i.val + k.val) * 128 + Exec.msbIndex 7 t) / 128) % 3, by omega⟩ : Fin 3) = k :=
    Fin.ext (by dsimp only; omega)
  rw [hi', hk', show ((3 * i.val + k.val) * 128 + Exec.msbIndex 7 t) % 128 = Exec.msbIndex 7 t by omega,
    Exec.msbBits_msbIndex 7 t]

private theorem u1LimbPlaneOf_byte (l : Fin 3 → Fin 3 → (Fin 7 → Bool) → GF)
    (hl : ∀ i k t, InRange 8 (l i k t)) (b : Fin 14 → Bool) : InRange 8 (u1LimbPlaneOf l b) := by
  unfold u1LimbPlaneOf u1LimbPlaneOfIdx
  by_cases h : Exec.msbIndex 14 b / 128 < 9
  · rw [dite_eq_left h]; exact hl _ _ _
  · rw [dite_eq_right h]; exact inRange8_zero

private theorem u1LimbPlaneOf_pad (l : Fin 3 → Fin 3 → (Fin 7 → Bool) → GF)
    (b : Fin 14 → Bool) (h : ¬ Exec.msbIndex 14 b / 128 < 9) : u1LimbPlaneOf l b = 0 :=
  dite_eq_right h

/-! ### Zero-padding predicates, `BlkU1Witness`, and `blkU1Witness_of_spec` -/

/-- All 19 `Dom::D` witness planes (`X, Y, AO, X1, YM, Z, X2` and `.lo`/`.hi` of `nr, ns, mr, ms, rao, rd`)
vanish on padded width positions (`msbIndex 12 cw ≥ 3072`). -/
structure BlkU1PadD (E : W16Data CtU1 CwU1 CgU1 CjU1 CdU1 CfU1) : Prop where
  X : ∀ ct cw, ¬ Exec.msbIndex 12 cw < 3072 → E.X (ct, cw) = 0
  Y : ∀ ct cw, ¬ Exec.msbIndex 12 cw < 3072 → E.Y (ct, cw) = 0
  AO : ∀ ct cw, ¬ Exec.msbIndex 12 cw < 3072 → E.AO (ct, cw) = 0
  X1 : ∀ ct cw, ¬ Exec.msbIndex 12 cw < 3072 → E.X1 (ct, cw) = 0
  YM : ∀ ct cw, ¬ Exec.msbIndex 12 cw < 3072 → E.YM (ct, cw) = 0
  Z : ∀ ct cw, ¬ Exec.msbIndex 12 cw < 3072 → E.Z (ct, cw) = 0
  X2 : ∀ ct cw, ¬ Exec.msbIndex 12 cw < 3072 → E.X2 (ct, cw) = 0
  nr_lo : ∀ ct cw, ¬ Exec.msbIndex 12 cw < 3072 → E.nr.lo (ct, cw) = 0
  nr_hi : ∀ ct cw, ¬ Exec.msbIndex 12 cw < 3072 → E.nr.hi (ct, cw) = 0
  ns_lo : ∀ ct cw, ¬ Exec.msbIndex 12 cw < 3072 → E.ns.lo (ct, cw) = 0
  ns_hi : ∀ ct cw, ¬ Exec.msbIndex 12 cw < 3072 → E.ns.hi (ct, cw) = 0
  mr_lo : ∀ ct cw, ¬ Exec.msbIndex 12 cw < 3072 → E.mr.lo (ct, cw) = 0
  mr_hi : ∀ ct cw, ¬ Exec.msbIndex 12 cw < 3072 → E.mr.hi (ct, cw) = 0
  ms_lo : ∀ ct cw, ¬ Exec.msbIndex 12 cw < 3072 → E.ms.lo (ct, cw) = 0
  ms_hi : ∀ ct cw, ¬ Exec.msbIndex 12 cw < 3072 → E.ms.hi (ct, cw) = 0
  rao_lo : ∀ ct cw, ¬ Exec.msbIndex 12 cw < 3072 → E.rao.lo (ct, cw) = 0
  rao_hi : ∀ ct cw, ¬ Exec.msbIndex 12 cw < 3072 → E.rao.hi (ct, cw) = 0
  rd_lo : ∀ ct cw, ¬ Exec.msbIndex 12 cw < 3072 → E.rd.lo (ct, cw) = 0
  rd_hi : ∀ ct cw, ¬ Exec.msbIndex 12 cw < 3072 → E.rd.hi (ct, cw) = 0

/-- All `Dom::F` witness planes (`G, A, U, H, Htop`, `rg.lo/hi`, `ru.lo/hi`, `rh.lo/hi`)
vanish on padded hidden positions (`msbIndex 14 cf ≥ 9216`). -/
structure BlkU1PadF (E : W16Data CtU1 CwU1 CgU1 CjU1 CdU1 CfU1) : Prop where
  G : ∀ ct cf, ¬ Exec.msbIndex 14 cf < 9216 → E.G (ct, cf) = 0
  A : ∀ ct cf, ¬ Exec.msbIndex 14 cf < 9216 → E.A (ct, cf) = 0
  U : ∀ ct cf, ¬ Exec.msbIndex 14 cf < 9216 → E.U (ct, cf) = 0
  H : ∀ ct cf, ¬ Exec.msbIndex 14 cf < 9216 → E.H (ct, cf) = 0
  Htop : ∀ ct cf, ¬ Exec.msbIndex 14 cf < 9216 → E.Htop (ct, cf) = 0
  rg_lo : ∀ ct cf, ¬ Exec.msbIndex 14 cf < 9216 → E.rg.lo (ct, cf) = 0
  rg_hi : ∀ ct cf, ¬ Exec.msbIndex 14 cf < 9216 → E.rg.hi (ct, cf) = 0
  ru_lo : ∀ ct cf, ¬ Exec.msbIndex 14 cf < 9216 → E.ru.lo (ct, cf) = 0
  ru_hi : ∀ ct cf, ¬ Exec.msbIndex 14 cf < 9216 → E.ru.hi (ct, cf) = 0
  rh_lo : ∀ ct cf, ¬ Exec.msbIndex 14 cf < 9216 → E.rh.lo (ct, cf) = 0
  rh_hi : ∀ ct cf, ¬ Exec.msbIndex 14 cf < 9216 → E.rh.hi (ct, cf) = 0

/-- Complete W16R2 (`export_u1`) witness bundle for one Shieldstral layer `(Ly, Pb)` mapping `xIn` to `xOut`. -/
structure BlkU1Witness (Ly : ShieldLayer) (Pb : BlockPublic (shieldShape Ly))
    (xIn xOut : shieldS0.Pos → ℤ) where
  E : W16Data CtU1 CwU1 CgU1 CjU1 CdU1 CfU1
  limbA : (Fin 14 → Bool) → GF
  limbM : (Fin 14 → Bool) → GF
  hLimbA : ∀ (i k : Fin 3) (t : Fin 7 → Bool),
    limbA (Exec.msbBits 14 ((3 * i.val + k.val) * 128 + Exec.msbIndex 7 t)) = E.la i k t
  hLimbM : ∀ (i k : Fin 3) (t : Fin 7 → Bool),
    limbM (Exec.msbBits 14 ((3 * i.val + k.val) * 128 + Exec.msbIndex 7 t)) = E.lm i k t
  hLimbA_byte : ∀ b : Fin 14 → Bool, InRange 8 (limbA b)
  hLimbM_byte : ∀ b : Fin 14 → Bool, InRange 8 (limbM b)
  hRels : W16Rels (shieldShape Ly) Pb (shdP_bitLay Ly) (shdP_w16Pub Ly Pb) E
  hLook : W16Lookups (shieldShape Ly) Pb (shdP_bitLay Ly) (shdP_w16Pub Ly Pb) E famsLogUpW16U1
  hPadD : BlkU1PadD E
  hPadF : BlkU1PadF E
  hPadL : BlkPadL limbA limbM
  hIO : (∀ p, E.X (shieldDPos0 p) = (xIn p : GF)) ∧ (∀ p, E.X2 (shieldDPos0 p) = (xOut p : GF))
  hAct0 : Pb.act 0 2048 = 0
  hLy : Ly ∈ shieldExportU1
  hPb : Pb.Valid

theorem BlkU1Witness.X_eq {Ly : ShieldLayer} {Pb : BlockPublic (shieldShape Ly)}
    {xIn xOut : shieldS0.Pos → ℤ} (w : BlkU1Witness Ly Pb xIn xOut) (ct : Fin 7 → Bool) (cw : Fin 12 → Bool) :
    w.E.X (ct, cw) = if h : Exec.msbIndex 12 cw < 3072 then (xIn (blkTokInv ct, ⟨Exec.msbIndex 12 cw, h⟩) : GF) else 0 := by
  by_cases h : Exec.msbIndex 12 cw < 3072
  · rw [dite_eq_left h]
    have hp : (ct, cw) = shieldDPos0 (blkTokInv ct, ⟨Exec.msbIndex 12 cw, h⟩) :=
      (Prod.ext (Exec.msbBits_msbIndex 7 ct) (Exec.msbBits_msbIndex 12 cw)).symm
    exact (congrArg w.E.X hp).trans (w.hIO.1 _)
  · rw [dite_eq_right h]; exact w.hPadD.X ct cw h

theorem BlkU1Witness.X2_eq {Ly : ShieldLayer} {Pb : BlockPublic (shieldShape Ly)}
    {xIn xOut : shieldS0.Pos → ℤ} (w : BlkU1Witness Ly Pb xIn xOut) (ct : Fin 7 → Bool) (cw : Fin 12 → Bool) :
    w.E.X2 (ct, cw) = if h : Exec.msbIndex 12 cw < 3072 then (xOut (blkTokInv ct, ⟨Exec.msbIndex 12 cw, h⟩) : GF) else 0 := by
  by_cases h : Exec.msbIndex 12 cw < 3072
  · rw [dite_eq_left h]
    have hp : (ct, cw) = shieldDPos0 (blkTokInv ct, ⟨Exec.msbIndex 12 cw, h⟩) :=
      (Prod.ext (Exec.msbBits_msbIndex 7 ct) (Exec.msbBits_msbIndex 12 cw)).symm
    exact (congrArg w.E.X2 hp).trans (w.hIO.2 _)
  · rw [dite_eq_right h]; exact w.hPadD.X2 ct cw h

private structure BlkU1SatExt (Ly : ShieldLayer) (Pb : BlockPublic (shieldShape Ly))
    (xIn xOut : shieldS0.Pos → ℤ) where
  hLy : Ly ∈ shieldExportU1
  hPb : Pb.Valid
  hAct0 : Pb.act 0 2048 = 0
  hS : (shieldShape Ly).Valid
  hW : W16Widths (shieldShape Ly) famsLogUpW16U1
  w : BlockWit (shieldShape Ly)
  hw : BlockSat Pb (fun p => (xIn p : GF)) (fun p => (xOut p : GF)) w
  dsqAw : (shieldShape Ly).Tok → GF
  a1Aw : (shieldShape Ly).Tok → GF
  a2Aw : (shieldShape Ly).Tok → GF
  hNA_isq : ∀ t, IsqrtRel (((shieldShape Ly).ceps : GF) + ∑ i, (xIn (t, i) : GF) * (xIn (t, i) : GF))
    (w.dA t) (dsqAw t) (a1Aw t) (a2Aw t)
  hdA24 : ∀ t, InRange 24 (w.dA t)
  ha1A24 : ∀ t, InRange 24 (a1Aw t)
  ha2A24 : ∀ t, InRange 24 (a2Aw t)
  nrw : shieldS0.Pos → GF
  nsw : shieldS0.Pos → GF
  hNA_div : ∀ p, NormDivRel (shieldShape Ly).tn ((shieldShape Ly).cnA : GF) (Pb.gA p.2 : GF)
    (xIn p : GF) (w.dA p.1) (w.Y p) (nrw p) (nsw p)
  hnr24 : ∀ p, InRange 24 (nrw p)
  hns24 : ∀ p, InRange 24 (nsw p)
  hYw : ∀ p, Word16 (w.Y p)
  dsqMw : (shieldShape Ly).Tok → GF
  a1Mw : (shieldShape Ly).Tok → GF
  a2Mw : (shieldShape Ly).Tok → GF
  hNM_isq : ∀ t, IsqrtRel (((shieldShape Ly).ceps : GF) + ∑ i, w.X1 (t, i) * w.X1 (t, i))
    (w.dM t) (dsqMw t) (a1Mw t) (a2Mw t)
  hdM24 : ∀ t, InRange 24 (w.dM t)
  ha1M24 : ∀ t, InRange 24 (a1Mw t)
  ha2M24 : ∀ t, InRange 24 (a2Mw t)
  mrw : shieldS0.Pos → GF
  msw : shieldS0.Pos → GF
  hNM_div : ∀ p, NormDivRel (shieldShape Ly).tn ((shieldShape Ly).cnM : GF) (Pb.gM p.2 : GF)
    (w.X1 p) (w.dM p.1) (w.YM p) (mrw p) (msw p)
  hmr24 : ∀ p, InRange 24 (mrw p)
  hms24 : ∀ p, InRange 24 (msw p)
  hYMw : ∀ p, Word16 (w.YM p)
  rqw : (shieldShape Ly).Tok × (shieldShape Ly).QC → GF
  hQrel : ∀ p, HostRel (shieldShape Ly).sq
    (∑ i, w.Y (p.1, i) * ((Pb.wq i p.2 * (Pb.mq p.2 : ℤ) : ℤ) : GF)) (w.Q p) (rqw p)
  hQw : ∀ p, Word16 (w.Q p)
  hQrem : ∀ p, InRange (shieldShape Ly).sq (rqw p)
  rkw : (shieldShape Ly).Tok × (shieldShape Ly).KC → GF
  hKrel : ∀ p, HostRel (shieldShape Ly).sk
    (∑ i, w.Y (p.1, i) * ((Pb.wk i p.2 * (Pb.mK p.2 : ℤ) : ℤ) : GF)) (w.K p) (rkw p)
  hKw : ∀ p, Word16 (w.K p)
  hKrem : ∀ p, InRange (shieldShape Ly).sk (rkw p)
  rvw : (shieldShape Ly).Tok × (shieldShape Ly).KC → GF
  hVrel : ∀ p, HostRel (shieldShape Ly).sv
    (∑ i, w.Y (p.1, i) * ((Pb.wv i p.2 * (Pb.mv p.2 : ℤ) : ℤ) : GF)) (w.V p) (rvw p)
  hVw : ∀ p, Word16 (w.V p)
  hVrem : ∀ p, InRange (shieldShape Ly).sv (rvw p)
  rqrw : (shieldShape Ly).Tok × (shieldShape Ly).QC → GF
  hQRrel : ∀ p, RopeRel (Pb.cos p.1 p.2.2.2 : GF) ((ropeSgn p.2.2.1 * Pb.sin p.1 p.2.2.2 : ℤ) : GF)
    (w.Q p) (w.Q (flipQ p)) (w.QR p) (rqrw p)
  hQRw : ∀ p, Word16 (w.QR p)
  hQRrem : ∀ p, InRange 7 (rqrw p)
  rkrw : (shieldShape Ly).Tok × (shieldShape Ly).KC → GF
  hKRrel : ∀ p, RopeRel (Pb.cos p.1 p.2.2.2 : GF) ((ropeSgn p.2.2.1 * Pb.sin p.1 p.2.2.2 : ℤ) : GF)
    (w.K p) (w.K (flipK p)) (w.KR p) (rkrw p)
  hKRw : ∀ p, Word16 (w.KR p)
  hKRrem : ∀ p, InRange 7 (rkrw p)
  rsw : Fin (shieldShape Ly).H × (shieldShape Ly).Tok × (shieldShape Ly).Tok → GF
  hSrel : ∀ p, HostRel (shieldShape Ly).ss
    (∑ c : (shieldShape Ly).HD, w.QR (p.2.1, (p.1, c)) * w.KR (p.2.2, ((shieldShape Ly).grp p.1, c))) (w.S8 p) (rsw p)
  hSw : ∀ p, WordS8 (w.S8 p)
  hSrem : ∀ p, InRange (shieldShape Ly).ss (rsw p)
  row : (shieldShape Ly).Tok × (shieldShape Ly).QC → GF
  hOrel : ∀ p, HostRel (shieldShape Ly).spv
    (∑ j : (shieldShape Ly).Tok, w.PP (p.2.1, p.1, j) * w.V (j, ((shieldShape Ly).grp p.2.1, p.2.2))) (w.O p) (row p)
  hOw : ∀ p, Word16 (w.O p)
  hOrem : ∀ p, InRange (shieldShape Ly).spv (row p)
  raow : shieldS0.Pos → GF
  hAOrel : ∀ p, HostRel (shieldShape Ly).sao
    (∑ c : (shieldShape Ly).QC, w.O (p.1, c) * ((Pb.wo c p.2 * (Pb.mo p.2 : ℤ) : ℤ) : GF)) (w.AO p) (raow p)
  hAOw : ∀ p, Word16 (w.AO p)
  hAOrem : ∀ p, InRange (shieldShape Ly).sao (raow p)
  rgw : (shieldShape Ly).Tok × (shieldShape Ly).Hid → GF
  hGrel : ∀ p, HostRel (shieldShape Ly).sgate
    (∑ i, w.YM (p.1, i) * ((Pb.wg i p.2 * (Pb.mg p.2 : ℤ) : ℤ) : GF)) (w.Gt p) (rgw p)
  hGrem : ∀ p, InRange (shieldShape Ly).sgate (rgw p)
  hGact : ∀ p, ActTable Pb.act (shieldShape Ly).nG (actQuery (w.Gt p) (w.Ac p) (Pb.grpF p.2))
  ruw : (shieldShape Ly).Tok × (shieldShape Ly).Hid → GF
  hUrel : ∀ p, HostRel (shieldShape Ly).sup
    (∑ i, w.YM (p.1, i) * ((Pb.wu i p.2 * (Pb.mu p.2 : ℤ) : ℤ) : GF)) (w.U p) (ruw p)
  hUw : ∀ p, Word16 (w.U p)
  hUrem : ∀ p, InRange (shieldShape Ly).sup (ruw p)
  rhw : (shieldShape Ly).Tok × (shieldShape Ly).Hid → GF
  htopw : (shieldShape Ly).Tok × (shieldShape Ly).Hid → GF
  hHrel : ∀ p, ProdRel (shieldShape Ly).sprod (w.Ac p) (w.U p) (w.Hh p) (rhw p)
  hHlo : ∀ p, InRange 16 (w.Hh p - 2 ^ 16 * htopw p)
  hHtop : ∀ p, InRange 8 (htopw p + 128)
  hHrem : ∀ p, InRange (shieldShape Ly).sprod (rhw p)
  rdw : shieldS0.Pos → GF
  hZrel : ∀ p, HostRel (shieldShape Ly).sdown
    (∑ k : (shieldShape Ly).Hid, w.Hh (p.1, k) * ((Pb.wd k p.2 * (Pb.md p.2 : ℤ) : ℤ) : GF)) (w.Z p) (rdw p)
  hZw : ∀ p, Word16 (w.Z p)
  hZrem : ∀ p, InRange (shieldShape Ly).sdown (rdw p)
  srw : Fin (shieldShape Ly).H × (shieldShape Ly).Tok × (shieldShape Ly).Tok → GF
  sgw : Fin (shieldShape Ly).H × (shieldShape Ly).Tok × (shieldShape Ly).Tok → GF
  hSM_div : ∀ p, SoftmaxDivRel (maskF p.2.1 p.2.2 * w.E p * 2 ^ (shieldShape Ly).fp) (w.PP p)
    (w.SUM (p.1, p.2.1)) (srw p) (sgw p)
  hsr16 : ∀ p, InRange (shieldShape Ly).wrho (srw p)
  hsg16 : ∀ p, InRange (shieldShape Ly).wrho (sgw p)
  hP13 : ∀ p, InRange ((shieldShape Ly).fp + 1) (w.PP p)

private theorem blkU1SatExt_exists (Ly : ShieldLayer) (hLy : Ly ∈ shieldExportU1)
    (Pb : BlockPublic (shieldShape Ly)) (hPb : Pb.Valid) (hAct0 : Pb.act 0 2048 = 0)
    (xIn xOut : shieldS0.Pos → ℤ) (hxIn : ∀ p, i16 (xIn p)) (hspec : blockSpec Pb xIn = some xOut) :
    ∃ ext : BlkU1SatExt Ly Pb xIn xOut, SelFirst ext.w := by
  have hS : (shieldShape Ly).Valid := shieldU1_shapes_valid Ly hLy
  have hW : W16Widths (shieldShape Ly) famsLogUpW16U1 := shieldU1_shapes_w16Widths Ly hLy
  have hxOut : ∀ p, i16 (xOut p) := blockSpec_class Pb xIn xOut hspec
  obtain ⟨w₀, hw₀⟩ :=
    (blockSat_iff hS Pb hPb xIn hxIn (fun p => (xOut p : GF))).mpr ⟨xOut, hspec, hxOut, fun _ => rfl⟩
  obtain ⟨w, hw, hfirst⟩ := blockSat_first Pb _ _ w₀ hw₀
  choose dsqAw a1Aw a2Aw hNA_isq hdA24 ha1A24 ha2A24 using fun t => (hw.normA t).1
  choose nrw nsw hNA_div hnrW hnsW using fun p : shieldS0.Pos => ((hw.normA p.1).2 p.2).1
  choose dsqMw a1Mw a2Mw hNM_isq hdM24 ha1M24 ha2M24 using fun t => (hw.normM t).1
  choose mrw msw hNM_div hmrW hmsW using fun p : shieldS0.Pos => ((hw.normM p.1).2 p.2).1
  choose rqw hQrel hQw hQrem using hw.q
  choose rkw hKrel hKw hKrem using hw.k
  choose rvw hVrel hVw hVrem using hw.v
  choose rqrw hQRrel hQRw hQRrem using hw.qr
  choose rkrw hKRrel hKRw hKRrem using hw.kr
  choose rsw hSrel hSw hSrem using hw.score
  choose row hOrel hOw hOrem using hw.pv
  choose raow hAOrel hAOw hAOrem using hw.ao
  choose rgw hGrel hGrem hGact using hw.gate
  choose ruw hUrel hUw hUrem using hw.up
  choose rhw hHrel hHw hHrem using hw.prod
  choose htopw hHlo hHtop using fun p => (hHw p : Word24 (w.Hh p))
  choose rdw hZrel hZw hZrem using hw.down
  choose srw sgw hSM_div hsrW hsgW using fun p : Fin (shieldShape Ly).H × (shieldShape Ly).Tok × (shieldShape Ly).Tok =>
    ((hw.softmax (p.1, p.2.1)).2.2.2.2.2 p.2.2).1
  exact ⟨{
    hLy := hLy, hPb := hPb, hAct0 := hAct0, hS := hS, hW := hW, w := w, hw := hw,
    dsqAw := dsqAw, a1Aw := a1Aw, a2Aw := a2Aw, hNA_isq := hNA_isq,
    hdA24 := hdA24, ha1A24 := ha1A24, ha2A24 := ha2A24,
    nrw := nrw, nsw := nsw, hNA_div := hNA_div,
    hnr24 := fun p => (remW16_iff 24 (nrw p)).mp (hnrW p),
    hns24 := fun p => (remW16_iff 24 (nsw p)).mp (hnsW p),
    hYw := fun p => ((hw.normA p.1).2 p.2).2,
    dsqMw := dsqMw, a1Mw := a1Mw, a2Mw := a2Mw, hNM_isq := hNM_isq,
    hdM24 := hdM24, ha1M24 := ha1M24, ha2M24 := ha2M24,
    mrw := mrw, msw := msw, hNM_div := hNM_div,
    hmr24 := fun p => (remW16_iff 24 (mrw p)).mp (hmrW p),
    hms24 := fun p => (remW16_iff 24 (msw p)).mp (hmsW p),
    hYMw := fun p => ((hw.normM p.1).2 p.2).2,
    rqw := rqw, hQrel := hQrel, hQw := hQw, hQrem := fun p => (remW16_iff _ _).mp (hQrem p),
    rkw := rkw, hKrel := hKrel, hKw := hKw, hKrem := fun p => (remW16_iff _ _).mp (hKrem p),
    rvw := rvw, hVrel := hVrel, hVw := hVw, hVrem := fun p => (remW16_iff _ _).mp (hVrem p),
    rqrw := rqrw, hQRrel := hQRrel, hQRw := hQRw, hQRrem := fun p => (remW16_iff 7 _).mp (hQRrem p),
    rkrw := rkrw, hKRrel := hKRrel, hKRw := hKRw, hKRrem := fun p => (remW16_iff 7 _).mp (hKRrem p),
    rsw := rsw, hSrel := hSrel, hSw := hSw, hSrem := fun p => (remW16_iff _ _).mp (hSrem p),
    row := row, hOrel := hOrel, hOw := hOw, hOrem := fun p => (remW16_iff _ _).mp (hOrem p),
    raow := raow, hAOrel := hAOrel, hAOw := hAOw, hAOrem := fun p => (remW16_iff _ _).mp (hAOrem p),
    rgw := rgw, hGrel := hGrel, hGrem := fun p => (remW16_iff _ _).mp (hGrem p), hGact := hGact,
    ruw := ruw, hUrel := hUrel, hUw := hUw, hUrem := fun p => (remW16_iff _ _).mp (hUrem p),
    rhw := rhw, htopw := htopw, hHrel := hHrel, hHlo := hHlo, hHtop := hHtop,
    hHrem := fun p => (remW16_iff _ _).mp (hHrem p),
    rdw := rdw, hZrel := hZrel, hZw := hZw, hZrem := fun p => (remW16_iff _ _).mp (hZrem p),
    srw := srw, sgw := sgw, hSM_div := hSM_div,
    hsr16 := fun p => (remW16_iff _ (srw p)).mp (hsrW p),
    hsg16 := fun p => (remW16_iff _ (sgw p)).mp (hsgW p),
    hP13 := fun p => ((hw.softmax (p.1, p.2.1)).2.2.2.2.2 p.2.2).2 }, hfirst⟩

private def blkU1WitnessData {Ly : ShieldLayer} {Pb : BlockPublic (shieldShape Ly)}
    {xIn xOut : shieldS0.Pos → ℤ} (ext : BlkU1SatExt Ly Pb xIn xOut) :
    W16Data (Bt Ly) (Bw Ly) (Bg Ly) (Bj Ly) (Bd Ly) (Bf Ly) where
  dA := fun ct => ext.w.dA (blkTokInv ct)
  dsqA := fun ct => ext.dsqAw (blkTokInv ct)
  dM := fun ct => ext.w.dM (blkTokInv ct)
  dsqM := fun ct => ext.dsqMw (blkTokInv ct)
  la := fun i k ct => gfByte 3
    (u1Pick3 (ext.w.dA (blkTokInv ct)) (ext.a1Aw (blkTokInv ct)) (ext.a2Aw (blkTokInv ct)) i) k
  lm := fun i k ct => gfByte 3
    (u1Pick3 (ext.w.dM (blkTokInv ct)) (ext.a1Mw (blkTokInv ct)) (ext.a2Mw (blkTokInv ct)) i) k
  X := onD (fun p => (xIn p : GF))
  Y := onD ext.w.Y
  AO := onD ext.w.AO
  X1 := onD ext.w.X1
  YM := onD ext.w.YM
  Z := onD ext.w.Z
  X2 := onD (fun p => (xOut p : GF))
  nr := mkRemU1 24 (onD ext.nrw)
  ns := mkRemU1 24 (onD ext.nsw)
  mr := mkRemU1 24 (onD ext.mrw)
  ms := mkRemU1 24 (onD ext.msw)
  rao := mkRemU1 (shieldShape Ly).sao (onD ext.raow)
  rd := mkRemU1 (shieldShape Ly).sdown (onD ext.rdw)
  Q := fun x => ext.w.Q (qPt Ly x)
  QR := fun x => ext.w.QR (qPt Ly x)
  O := fun x => ext.w.O (qPt Ly x)
  rq := mkRemU1 (shieldShape Ly).sq (fun x => ext.rqw (qPt Ly x))
  rqr := mkRemU1 7 (fun x => ext.rqrw (qPt Ly x))
  ro := mkRemU1 (shieldShape Ly).spv (fun x => ext.row (qPt Ly x))
  K := fun x => ext.w.K (kPt Ly x)
  KR := fun x => ext.w.KR (kPt Ly x)
  V := fun x => ext.w.V (kPt Ly x)
  rk := mkRemU1 (shieldShape Ly).sk (fun x => ext.rkw (kPt Ly x))
  rkr := mkRemU1 7 (fun x => ext.rkrw (kPt Ly x))
  rv := mkRemU1 (shieldShape Ly).sv (fun x => ext.rvw (kPt Ly x))
  S8 := fun x => ext.w.S8 (sPt Ly x)
  ZSEL := fun x => ext.w.ZSEL (sPt Ly x)
  E := fun x => ext.w.E (sPt Ly x)
  PP := fun x => ext.w.PP (sPt Ly x)
  rs := mkRemU1 (shieldShape Ly).ss (fun x => ext.rsw (sPt Ly x))
  sr := mkRemU1 (shieldShape Ly).wrho (fun x => ext.srw (sPt Ly x))
  sg := mkRemU1 (shieldShape Ly).wrho (fun x => ext.sgw (sPt Ly x))
  MX := fun r => ext.w.MX (htPt Ly r)
  SUM := fun r => ext.w.SUM (htPt Ly r)
  G := onF Ly ext.w.Gt
  A := onF Ly ext.w.Ac
  U := onF Ly ext.w.U
  H := onF Ly ext.w.Hh
  Htop := onF Ly ext.htopw
  rg := mkRemU1 (shieldShape Ly).sgate (onF Ly ext.rgw)
  ru := mkRemU1 (shieldShape Ly).sup (onF Ly ext.ruw)
  rh := mkRemU1 (shieldShape Ly).sprod (onF Ly ext.rhw)

private theorem blkU1Witness_hSS {Ly : ShieldLayer} (Pb : BlockPublic (shieldShape Ly))
    (f : shieldS0.Pos → GF) (dsq a1 : (shieldShape Ly).Tok → GF)
    (hisq : ∀ t, dsq t + a1 t = ((shieldShape Ly).ceps : GF) + ∑ i, f (t, i) * f (t, i))
    (ct : Bt Ly) :
    (shdP_w16Pub Ly Pb).gT ct * (dsq (blkTokInv ct) + a1 (blkTokInv ct) - ((shieldShape Ly).ceps : GF))
      = ∑ cw, (shdP_w16Pub Ly Pb).gD (ct, cw) * onD f (ct, cw) * onD f (ct, cw) := by
  rw [show (shdP_w16Pub Ly Pb).gT ct = 1 from rfl, one_mul,
    sum_cw_eq Ly _ (fun cw hpad => by rw [w16Pub_gD_neg Ly Pb ct cw hpad, zero_mul, zero_mul])]
  have hsum : (∑ i : (shieldShape Ly).Wid,
      (shdP_w16Pub Ly Pb).gD (ct, (shdP_bitLay Ly).wid.emb i)
        * onD f (ct, (shdP_bitLay Ly).wid.emb i) * onD f (ct, (shdP_bitLay Ly).wid.emb i))
      = ∑ i : (shieldShape Ly).Wid, f (blkTokInv ct, i) * f (blkTokInv ct, i) :=
    Finset.sum_congr rfl (fun i _ => by
      rw [onD_wid Ly, show (ct, (shdP_bitLay Ly).wid.emb i) = (shdP_bitLay Ly).dPos (blkTokInv ct, i) from
        Prod.ext (emb_blkTokInv Ly ct).symm rfl, (shdP_w16Pub Ly Pb).gD_one, one_mul])
  rw [hsum]; linear_combination hisq (blkTokInv ct)

private theorem blkU1Witness_rels_T {Ly : ShieldLayer} {Pb : BlockPublic (shieldShape Ly)}
    {xIn xOut : shieldS0.Pos → ℤ} (ext : BlkU1SatExt Ly Pb xIn xOut) :
    let E := blkU1WitnessData ext
    (∀ ct, E.dsqA ct - E.dA ct * E.dA ct = 0) ∧
    (∀ ct, E.dA ct - (E.la 0 0 ct + 2 ^ 8 * E.la 0 1 ct + 2 ^ 16 * E.la 0 2 ct) = 0) ∧
    (∀ ct, 2 * E.dA ct - (E.la 1 0 ct + 2 ^ 8 * E.la 1 1 ct + 2 ^ 16 * E.la 1 2 ct)
      - (E.la 2 0 ct + 2 ^ 8 * E.la 2 1 ct + 2 ^ 16 * E.la 2 2 ct) = 0) ∧
    (∀ ct, E.dsqM ct - E.dM ct * E.dM ct = 0) ∧
    (∀ ct, E.dM ct - (E.lm 0 0 ct + 2 ^ 8 * E.lm 0 1 ct + 2 ^ 16 * E.lm 0 2 ct) = 0) ∧
    (∀ ct, 2 * E.dM ct - (E.lm 1 0 ct + 2 ^ 8 * E.lm 1 1 ct + 2 ^ 16 * E.lm 1 2 ct)
      - (E.lm 2 0 ct + 2 ^ 8 * E.lm 2 1 ct + 2 ^ 16 * E.lm 2 2 ct) = 0) ∧
    (∀ ct, (shdP_w16Pub Ly Pb).gT ct * (E.dsqA ct + (E.la 1 0 ct + 2 ^ 8 * E.la 1 1 ct + 2 ^ 16 * E.la 1 2 ct)
      - ((shieldShape Ly).ceps : GF)) = ∑ c, (shdP_w16Pub Ly Pb).gD (ct, c) * E.X (ct, c) * E.X (ct, c)) ∧
    (∀ ct, (shdP_w16Pub Ly Pb).gT ct * (E.dsqM ct + (E.lm 1 0 ct + 2 ^ 8 * E.lm 1 1 ct + 2 ^ 16 * E.lm 1 2 ct)
      - ((shieldShape Ly).ceps : GF)) = ∑ c, (shdP_w16Pub Ly Pb).gD (ct, c) * E.X1 (ct, c) * E.X1 (ct, c)) := by
  dsimp only [blkU1WitnessData]
  exact ⟨
    fun ct => (ext.hNA_isq (blkTokInv ct)).1,
    fun ct => by rw [u1Pick3_0, gfByte_three_sum _ (ext.hdA24 (blkTokInv ct)), sub_self],
    fun ct => by
      rw [u1Pick3_1, u1Pick3_2, gfByte_three_sum _ (ext.ha1A24 (blkTokInv ct)),
        gfByte_three_sum _ (ext.ha2A24 (blkTokInv ct))]
      exact (ext.hNA_isq (blkTokInv ct)).2.1,
    fun ct => (ext.hNM_isq (blkTokInv ct)).1,
    fun ct => by rw [u1Pick3_0, gfByte_three_sum _ (ext.hdM24 (blkTokInv ct)), sub_self],
    fun ct => by
      rw [u1Pick3_1, u1Pick3_2, gfByte_three_sum _ (ext.ha1M24 (blkTokInv ct)),
        gfByte_three_sum _ (ext.ha2M24 (blkTokInv ct))]
      exact (ext.hNM_isq (blkTokInv ct)).2.1,
    fun ct => by
      rw [u1Pick3_1, gfByte_three_sum _ (ext.ha1A24 (blkTokInv ct))]
      exact blkU1Witness_hSS Pb (fun p => (xIn p : GF)) ext.dsqAw ext.a1Aw (fun t => (ext.hNA_isq t).2.2) ct,
    fun ct => by
      rw [u1Pick3_1, gfByte_three_sum _ (ext.ha1M24 (blkTokInv ct))]
      exact blkU1Witness_hSS Pb ext.w.X1 ext.dsqMw ext.a1Mw (fun t => (ext.hNM_isq t).2.2) ct⟩

private theorem blkU1Witness_rels_D0 {Ly : ShieldLayer} {Pb : BlockPublic (shieldShape Ly)}
    {xIn xOut : shieldS0.Pos → ℤ} (ext : BlkU1SatExt Ly Pb xIn xOut) :
    let E := blkU1WitnessData ext
    (∀ x, (shdP_w16Pub Ly Pb).gD x * ((shdP_w16Pub Ly Pb).gamA x * E.X x * (2 * ((shieldShape Ly).cnA : GF))
      + E.dA x.1 * 2 ^ (shieldShape Ly).tn - 2 ^ ((shieldShape Ly).tn + 1) * E.dA x.1 * E.Y x
      - remVal 24 (E.nr.lo x) (E.nr.hi x)) = 0) ∧
    (∀ x, (shdP_w16Pub Ly Pb).gD x * (remVal 24 (E.nr.lo x) (E.nr.hi x) + remVal 24 (E.ns.lo x) (E.ns.hi x) + 1
      - 2 ^ ((shieldShape Ly).tn + 1) * E.dA x.1) = 0) ∧
    (∀ x, (shdP_w16Pub Ly Pb).gD x * (E.X1 x - E.X x - E.AO x) = 0) ∧
    (∀ x, (shdP_w16Pub Ly Pb).gD x * ((shdP_w16Pub Ly Pb).gamM x * E.X1 x * (2 * ((shieldShape Ly).cnM : GF))
      + E.dM x.1 * 2 ^ (shieldShape Ly).tn - 2 ^ ((shieldShape Ly).tn + 1) * E.dM x.1 * E.YM x
      - remVal 24 (E.mr.lo x) (E.mr.hi x)) = 0) ∧
    (∀ x, (shdP_w16Pub Ly Pb).gD x * (remVal 24 (E.mr.lo x) (E.mr.hi x) + remVal 24 (E.ms.lo x) (E.ms.hi x) + 1
      - 2 ^ ((shieldShape Ly).tn + 1) * E.dM x.1) = 0) ∧
    (∀ x, (shdP_w16Pub Ly Pb).gD x * (E.X2 x - E.X1 x - E.Z x) = 0) := by
  dsimp only [blkU1WitnessData]
  refine ⟨fun ⟨ct, cw⟩ => ?_, fun ⟨ct, cw⟩ => ?_, fun ⟨ct, cw⟩ => ?_,
          fun ⟨ct, cw⟩ => ?_, fun ⟨ct, cw⟩ => ?_, fun ⟨ct, cw⟩ => ?_⟩
  · rw [remVal_mkRemU1]
    by_cases h : Exec.msbIndex 12 cw < 3072
    · rw [w16Pub_gD_pos Ly Pb ct cw h, w16Pub_gamA Ly Pb ct cw h, one_mul,
        onD_eq _ ct cw h, onD_eq _ ct cw h, onD_eq _ ct cw h]
      exact (ext.hNA_div (blkTokInv ct, ⟨Exec.msbIndex 12 cw, h⟩)).1
    · rw [w16Pub_gD_neg Ly Pb ct cw h, zero_mul]
  · rw [remVal_mkRemU1, remVal_mkRemU1]
    by_cases h : Exec.msbIndex 12 cw < 3072
    · rw [onD_eq _ ct cw h, onD_eq _ ct cw h, (ext.hNA_div _).2, mul_zero]
    · rw [w16Pub_gD_neg Ly Pb ct cw h, zero_mul]
  · by_cases h : Exec.msbIndex 12 cw < 3072
    · rw [onD_eq _ ct cw h, onD_eq _ ct cw h, onD_eq _ ct cw h, (ext.hw.res1 _).1, mul_zero]
    · rw [w16Pub_gD_neg Ly Pb ct cw h, zero_mul]
  · rw [remVal_mkRemU1]
    by_cases h : Exec.msbIndex 12 cw < 3072
    · rw [w16Pub_gD_pos Ly Pb ct cw h, w16Pub_gamM Ly Pb ct cw h, one_mul,
        onD_eq _ ct cw h, onD_eq _ ct cw h, onD_eq _ ct cw h]
      exact (ext.hNM_div (blkTokInv ct, ⟨Exec.msbIndex 12 cw, h⟩)).1
    · rw [w16Pub_gD_neg Ly Pb ct cw h, zero_mul]
  · rw [remVal_mkRemU1, remVal_mkRemU1]
    by_cases h : Exec.msbIndex 12 cw < 3072
    · rw [onD_eq _ ct cw h, onD_eq _ ct cw h, (ext.hNM_div _).2, mul_zero]
    · rw [w16Pub_gD_neg Ly Pb ct cw h, zero_mul]
  · by_cases h : Exec.msbIndex 12 cw < 3072
    · rw [onD_eq _ ct cw h, onD_eq _ ct cw h, onD_eq _ ct cw h, (ext.hw.res2 _).1, mul_zero]
    · rw [w16Pub_gD_neg Ly Pb ct cw h, zero_mul]

private theorem blkU1Witness_rels_wo_dmm {Ly : ShieldLayer} {Pb : BlockPublic (shieldShape Ly)}
    {xIn xOut : shieldS0.Pos → ℤ} (ext : BlkU1SatExt Ly Pb xIn xOut) :
    let E := blkU1WitnessData ext
    (∀ x, (shdP_w16Pub Ly Pb).gD x * (2 ^ (shieldShape Ly).sao * E.AO x + remVal (shieldShape Ly).sao (E.rao.lo x) (E.rao.hi x)
      - 2 ^ ((shieldShape Ly).sao - 1)) = ∑ c, E.O (x.1, c) * (shdP_w16Pub Ly Pb).Wo c x.2) ∧
    (∀ x, (shdP_w16Pub Ly Pb).gD x * (2 ^ (shieldShape Ly).sdown * E.Z x + remVal (shieldShape Ly).sdown (E.rd.lo x) (E.rd.hi x)
      - 2 ^ ((shieldShape Ly).sdown - 1)) = ∑ c, E.H (x.1, c) * (shdP_w16Pub Ly Pb).Wd c x.2) := by
  dsimp only [blkU1WitnessData]
  refine ⟨fun ⟨ct, cw⟩ => ?_, fun ⟨ct, cw⟩ => ?_⟩
  · rw [remVal_mkRemU1]
    by_cases h : Exec.msbIndex 12 cw < 3072
    · let p : shieldS0.Pos := (blkTokInv ct, ⟨Exec.msbIndex 12 cw, h⟩)
      rw [w16Pub_gD_pos Ly Pb ct cw h, one_mul, onD_eq _ ct cw h, onD_eq _ ct cw h, sum_qc_eq Ly]
      rw [Finset.sum_congr rfl (fun qc _ => by
        have hq : qPt Ly (ct, ((shdP_bitLay Ly).slot qc.1, (shdP_bitLay Ly).hd.emb qc.2)) = (p.1, qc) := by
          unfold qPt; dsimp only
          exact congrArg (p.1, ·) (Prod.ext (blkSlotInv_slot Ly qc.1) (blkHdInv_emb Ly qc.2))
        have hcw : cw = (shdP_bitLay Ly).wid.emb p.2 := (Exec.msbBits_msbIndex 12 cw).symm
        rw [hq, hcw, (shdP_w16Pub Ly Pb).Wo_emb qc p.2])]
      exact ext.hAOrel p
    · rw [w16Pub_gD_neg Ly Pb ct cw h, zero_mul]
      exact (Finset.sum_eq_zero (fun c _ => by rw [w16Pub_Wo_pad_cw Ly Pb c cw h, mul_zero])).symm
  · rw [remVal_mkRemU1]
    by_cases h : Exec.msbIndex 12 cw < 3072
    · let p : shieldS0.Pos := (blkTokInv ct, ⟨Exec.msbIndex 12 cw, h⟩)
      rw [w16Pub_gD_pos Ly Pb ct cw h, one_mul, onD_eq _ ct cw h, onD_eq _ ct cw h,
        sum_cf_eq Ly _ (fun cf hpad => by rw [onF_pad Ly ext.w.Hh ct cf hpad, zero_mul])]
      rw [Finset.sum_congr rfl (fun k _ => by
        rw [onF_hid Ly, show cw = (shdP_bitLay Ly).wid.emb p.2 from (Exec.msbBits_msbIndex 12 cw).symm,
          (shdP_w16Pub Ly Pb).Wd_emb k p.2])]
      exact ext.hZrel p
    · rw [w16Pub_gD_neg Ly Pb ct cw h, zero_mul]
      exact (Finset.sum_eq_zero (fun c _ => by rw [w16Pub_Wd_pad_cw Ly Pb c cw h, mul_zero])).symm

private theorem blkU1Witness_rels_Q {Ly : ShieldLayer} {Pb : BlockPublic (shieldShape Ly)}
    {xIn xOut : shieldS0.Pos → ℤ} (ext : BlkU1SatExt Ly Pb xIn xOut) :
    let E := blkU1WitnessData ext
    (∀ x, (shdP_w16Pub Ly Pb).gQ x * ((shdP_w16Pub Ly Pb).cosT x * E.Q x
      + (shdP_w16Pub Ly Pb).sinT x * E.Q (x.1, (x.2.1, (shdP_bitLay Ly).flip x.2.2))
      - 2 ^ 7 * E.QR x - remVal 7 (E.rqr.lo x) (E.rqr.hi x) + 2 ^ 6) = 0) ∧
    (∀ x, (shdP_w16Pub Ly Pb).gQ x * (2 ^ (shieldShape Ly).sq * E.Q x + remVal (shieldShape Ly).sq (E.rq.lo x) (E.rq.hi x)
      - 2 ^ ((shieldShape Ly).sq - 1)) = ∑ c, E.Y (x.1, c) * (shdP_w16Pub Ly Pb).Wq c x.2) ∧
    (∀ x, (shdP_w16Pub Ly Pb).gQ x * (2 ^ (shieldShape Ly).spv * E.O x + remVal (shieldShape Ly).spv (E.ro.lo x) (E.ro.hi x)
      - 2 ^ ((shieldShape Ly).spv - 1)) = ∑ j, E.PP (x.2.1, x.1, j) * E.V (j, (x.2.1.1, x.2.2))) := by
  dsimp only [blkU1WitnessData]
  refine ⟨fun x => ?_, fun x => ?_, fun x => ?_⟩
  · rw [remVal_mkRemU1, show (shdP_w16Pub Ly Pb).gQ x = 1 from rfl, one_mul,
      w16Pub_cosT, w16Pub_sinT, qPt_flip Ly x]
    exact ext.hQRrel (qPt Ly x)
  · rw [remVal_mkRemU1, show (shdP_w16Pub Ly Pb).gQ x = 1 from rfl, one_mul,
      sum_cw_eq Ly _ (fun cw hpad => by rw [onD_pad ext.w.Y x.1 cw hpad, zero_mul])]
    rw [Finset.sum_congr rfl (fun i _ => by
      rw [onD_wid Ly, qPt_snd_emb Ly x, (shdP_w16Pub Ly Pb).Wq_emb i (qPt Ly x).2])]
    exact ext.hQrel (qPt Ly x)
  · rw [remVal_mkRemU1, show (shdP_w16Pub Ly Pb).gQ x = 1 from rfl, one_mul, sum_ct_eq Ly]
    rw [Finset.sum_congr rfl (fun j _ => by
      have hs : sPt Ly (x.2.1, x.1, (shdP_bitLay Ly).tok.emb j) = ((qPt Ly x).2.1, (qPt Ly x).1, j) := by
        unfold sPt qPt; dsimp only
        exact congrArg (fun t => (blkSlotInv x.2.1, blkTokInv x.1, t)) (blkTokInv_emb Ly j)
      have hk : kPt Ly ((shdP_bitLay Ly).tok.emb j, (x.2.1.1, x.2.2)) =
          (j, ((shieldShape Ly).grp (qPt Ly x).2.1, (qPt Ly x).2.2)) := by
        unfold kPt qPt; dsimp only
        exact Prod.ext (blkTokInv_emb Ly j)
          (congrArg (fun g : Fin 8 => (g, blkHdInv x.2.2)) (shieldGrp_blkSlotInv x.2.1).symm)
      rw [hs, hk])]
    exact ext.hOrel (qPt Ly x)

private theorem blkU1Witness_rels_K {Ly : ShieldLayer} {Pb : BlockPublic (shieldShape Ly)}
    {xIn xOut : shieldS0.Pos → ℤ} (ext : BlkU1SatExt Ly Pb xIn xOut) :
    let E := blkU1WitnessData ext
    (∀ x, (shdP_w16Pub Ly Pb).gK x * ((shdP_w16Pub Ly Pb).cosK x * E.K x
      + (shdP_w16Pub Ly Pb).sinK x * E.K (x.1, (x.2.1, (shdP_bitLay Ly).flip x.2.2))
      - 2 ^ 7 * E.KR x - remVal 7 (E.rkr.lo x) (E.rkr.hi x) + 2 ^ 6) = 0) ∧
    (∀ x, (shdP_w16Pub Ly Pb).gK x * (2 ^ (shieldShape Ly).sk * E.K x + remVal (shieldShape Ly).sk (E.rk.lo x) (E.rk.hi x)
      - 2 ^ ((shieldShape Ly).sk - 1)) = ∑ c, E.Y (x.1, c) * (shdP_w16Pub Ly Pb).Wk c x.2) ∧
    (∀ x, (shdP_w16Pub Ly Pb).gK x * (2 ^ (shieldShape Ly).sv * E.V x + remVal (shieldShape Ly).sv (E.rv.lo x) (E.rv.hi x)
      - 2 ^ ((shieldShape Ly).sv - 1)) = ∑ c, E.Y (x.1, c) * (shdP_w16Pub Ly Pb).Wv c x.2) := by
  dsimp only [blkU1WitnessData]
  refine ⟨fun x => ?_, fun x => ?_, fun x => ?_⟩
  · rw [remVal_mkRemU1, show (shdP_w16Pub Ly Pb).gK x = 1 from rfl, one_mul,
      w16Pub_cosK, w16Pub_sinK, kPt_flip Ly x]
    exact ext.hKRrel (kPt Ly x)
  · rw [remVal_mkRemU1, show (shdP_w16Pub Ly Pb).gK x = 1 from rfl, one_mul,
      sum_cw_eq Ly _ (fun cw hpad => by rw [onD_pad ext.w.Y x.1 cw hpad, zero_mul])]
    rw [Finset.sum_congr rfl (fun i _ => by
      rw [onD_wid Ly, kPt_snd_emb Ly x, (shdP_w16Pub Ly Pb).Wk_emb i (kPt Ly x).2])]
    exact ext.hKrel (kPt Ly x)
  · rw [remVal_mkRemU1, show (shdP_w16Pub Ly Pb).gK x = 1 from rfl, one_mul,
      sum_cw_eq Ly _ (fun cw hpad => by rw [onD_pad ext.w.Y x.1 cw hpad, zero_mul])]
    rw [Finset.sum_congr rfl (fun i _ => by
      rw [onD_wid Ly, kPt_snd_emb Ly x, (shdP_w16Pub Ly Pb).Wv_emb i (kPt Ly x).2])]
    exact ext.hVrel (kPt Ly x)

private theorem blkU1Witness_rels_S {Ly : ShieldLayer} {Pb : BlockPublic (shieldShape Ly)}
    {xIn xOut : shieldS0.Pos → ℤ} (ext : BlkU1SatExt Ly Pb xIn xOut) :
    let E := blkU1WitnessData ext
    (∀ x, (shdP_w16Pub Ly Pb).gS x * (E.ZSEL x * E.ZSEL x - E.ZSEL x) = 0) ∧
    (∀ x, (shdP_w16Pub Ly Pb).gS x * (E.ZSEL x * (E.MX (x.1, x.2.1) - (shdP_w16Pub Ly Pb).mask x * (E.S8 x + 127) + 127)) = 0) ∧
    (∀ x, (shdP_w16Pub Ly Pb).gS x * ((shdP_w16Pub Ly Pb).mask x * E.E x * 2 ^ (shieldShape Ly).fp
      - E.PP x * E.SUM (x.1, x.2.1) - remVal (shieldShape Ly).wrho (E.sr.lo x) (E.sr.hi x)) = 0) ∧
    (∀ x, (shdP_w16Pub Ly Pb).gS x * (remVal (shieldShape Ly).wrho (E.sg.lo x) (E.sg.hi x)
      + remVal (shieldShape Ly).wrho (E.sr.lo x) (E.sr.hi x) + 1 - E.SUM (x.1, x.2.1)) = 0) ∧
    (∀ r, (shdP_w16Pub Ly Pb).gHt r * E.SUM r
      = ∑ j, (shdP_w16Pub Ly Pb).gS (r.1, r.2, j) * ((shdP_w16Pub Ly Pb).mask (r.1, r.2, j) * E.E (r.1, r.2, j))) ∧
    (∀ r, (shdP_w16Pub Ly Pb).gHt r = ∑ j, (shdP_w16Pub Ly Pb).gS (r.1, r.2, j) * E.ZSEL (r.1, r.2, j)) ∧
    (∀ x, (shdP_w16Pub Ly Pb).gS x * (2 ^ (shieldShape Ly).ss * E.S8 x + remVal (shieldShape Ly).ss (E.rs.lo x) (E.rs.hi x)
      - 2 ^ ((shieldShape Ly).ss - 1)) = ∑ c, E.QR (x.2.1, (x.1, c)) * E.KR (x.2.2, (x.1.1, c))) := by
  dsimp only [blkU1WitnessData]
  refine ⟨fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_, fun r => ?_, fun r => ?_, fun x => ?_⟩
  · have hz : ext.w.ZSEL (sPt Ly x) * ext.w.ZSEL (sPt Ly x) - ext.w.ZSEL (sPt Ly x) = 0 :=
      (ext.hw.softmax ((sPt Ly x).1, (sPt Ly x).2.1)).2.1 (sPt Ly x).2.2
    rw [hz, mul_zero]
  · rw [w16Pub_mask]
    have hm : ext.w.ZSEL (sPt Ly x) * (ext.w.MX (htPt Ly (x.1, x.2.1))
        - maskF (sPt Ly x).2.1 (sPt Ly x).2.2 * (ext.w.S8 (sPt Ly x) + 127) + 127) = 0 :=
      (ext.hw.softmax ((sPt Ly x).1, (sPt Ly x).2.1)).2.2.1 (sPt Ly x).2.2
    rw [hm, mul_zero]
  · rw [w16Pub_mask, remVal_mkRemU1]
    have hd : maskF (sPt Ly x).2.1 (sPt Ly x).2.2 * ext.w.E (sPt Ly x) * 2 ^ (shieldShape Ly).fp
        - ext.w.PP (sPt Ly x) * ext.w.SUM (htPt Ly (x.1, x.2.1)) - ext.srw (sPt Ly x) = 0 :=
      (ext.hSM_div (sPt Ly x)).1
    rw [hd, mul_zero]
  · rw [remVal_mkRemU1, remVal_mkRemU1]
    have hd : ext.sgw (sPt Ly x) + ext.srw (sPt Ly x) + 1 - ext.w.SUM (htPt Ly (x.1, x.2.1)) = 0 :=
      (ext.hSM_div (sPt Ly x)).2
    rw [hd, mul_zero]
  · rw [show (shdP_w16Pub Ly Pb).gHt r = 1 from rfl, one_mul, sum_ct_eq Ly]
    rw [Finset.sum_congr rfl (fun j _ => by
      have hs : sPt Ly (r.1, r.2, (shdP_bitLay Ly).tok.emb j) = ((htPt Ly r).1, (htPt Ly r).2, j) := by
        unfold sPt htPt; dsimp only
        exact congrArg (fun t => (blkSlotInv r.1, blkTokInv r.2, t)) (blkTokInv_emb Ly j)
      rw [show (shdP_w16Pub Ly Pb).gS (r.1, r.2, (shdP_bitLay Ly).tok.emb j) = 1 from rfl, one_mul, w16Pub_mask, hs])]
    exact ((ext.hw.softmax (htPt Ly r)).2.2.2.1).symm
  · rw [show (shdP_w16Pub Ly Pb).gHt r = 1 from rfl, sum_ct_eq Ly]
    rw [Finset.sum_congr rfl (fun j _ => by
      have hs : sPt Ly (r.1, r.2, (shdP_bitLay Ly).tok.emb j) = ((htPt Ly r).1, (htPt Ly r).2, j) := by
        unfold sPt htPt; dsimp only
        exact congrArg (fun t => (blkSlotInv r.1, blkTokInv r.2, t)) (blkTokInv_emb Ly j)
      rw [show (shdP_w16Pub Ly Pb).gS (r.1, r.2, (shdP_bitLay Ly).tok.emb j) = 1 from rfl, one_mul, hs])]
    exact ((ext.hw.softmax (htPt Ly r)).2.2.2.2.1).symm
  · rw [remVal_mkRemU1, show (shdP_w16Pub Ly Pb).gS x = 1 from rfl, one_mul, sum_cd_eq Ly]
    rw [Finset.sum_congr rfl (fun c _ => by
      have hq : qPt Ly (x.2.1, (x.1, (shdP_bitLay Ly).hd.emb c)) = ((sPt Ly x).2.1, ((sPt Ly x).1, c)) := by
        unfold qPt sPt; dsimp only
        exact congrArg (fun d : Bool × Fin 64 => (blkTokInv x.2.1, (blkSlotInv x.1, d))) (blkHdInv_emb Ly c)
      have hk : kPt Ly (x.2.2, (x.1.1, (shdP_bitLay Ly).hd.emb c)) =
          ((sPt Ly x).2.2, ((shieldShape Ly).grp (sPt Ly x).1, c)) := by
        unfold kPt sPt; dsimp only
        exact congrArg (fun p : Fin 8 × (Bool × Fin 64) => (blkTokInv x.2.2, p))
          (Prod.ext (shieldGrp_blkSlotInv x.1).symm (blkHdInv_emb Ly c))
      rw [hq, hk])]
    exact ext.hSrel (sPt Ly x)

private theorem blkU1Witness_rels_F {Ly : ShieldLayer} {Pb : BlockPublic (shieldShape Ly)}
    {xIn xOut : shieldS0.Pos → ℤ} (ext : BlkU1SatExt Ly Pb xIn xOut) :
    let E := blkU1WitnessData ext
    (∀ x, (shdP_w16Pub Ly Pb).gF x * (E.A x * E.U x - 2 ^ (shieldShape Ly).sprod * E.H x
      - remVal (shieldShape Ly).sprod (E.rh.lo x) (E.rh.hi x) + 2 ^ ((shieldShape Ly).sprod - 1)) = 0) ∧
    (∀ x, (shdP_w16Pub Ly Pb).gF x * (2 ^ (shieldShape Ly).sgate * E.G x + remVal (shieldShape Ly).sgate (E.rg.lo x) (E.rg.hi x)
      - 2 ^ ((shieldShape Ly).sgate - 1)) = ∑ c, E.YM (x.1, c) * (shdP_w16Pub Ly Pb).Wg c x.2) ∧
    (∀ x, (shdP_w16Pub Ly Pb).gF x * (2 ^ (shieldShape Ly).sup * E.U x + remVal (shieldShape Ly).sup (E.ru.lo x) (E.ru.hi x)
      - 2 ^ ((shieldShape Ly).sup - 1)) = ∑ c, E.YM (x.1, c) * (shdP_w16Pub Ly Pb).Wu c x.2) := by
  dsimp only [blkU1WitnessData]
  refine ⟨fun ⟨ct, cf⟩ => ?_, fun ⟨ct, cf⟩ => ?_, fun ⟨ct, cf⟩ => ?_⟩
  · rw [remVal_mkRemU1]
    by_cases h : Exec.msbIndex 14 cf < 9216
    · rw [onF_eq Ly _ ct cf h, onF_eq Ly _ ct cf h, onF_eq Ly _ ct cf h, onF_eq Ly _ ct cf h,
        ext.hHrel _, mul_zero]
    · rw [w16Pub_gF_neg Ly Pb ct cf h, zero_mul]
  · rw [remVal_mkRemU1]
    by_cases h : Exec.msbIndex 14 cf < 9216
    · let p : (shieldShape Ly).Tok × (shieldShape Ly).Hid := (blkTokInv ct, ⟨Exec.msbIndex 14 cf, h⟩)
      rw [w16Pub_gF_pos Ly Pb ct cf h, one_mul, onF_eq Ly _ ct cf h, onF_eq Ly _ ct cf h,
        sum_cw_eq Ly _ (fun cw hpad => by rw [onD_pad ext.w.YM ct cw hpad, zero_mul])]
      rw [Finset.sum_congr rfl (fun i _ => by
        rw [onD_wid Ly, show cf = (shdP_bitLay Ly).hid.emb p.2 from (Exec.msbBits_msbIndex 14 cf).symm,
          (shdP_w16Pub Ly Pb).Wg_emb i p.2])]
      exact ext.hGrel p
    · rw [w16Pub_gF_neg Ly Pb ct cf h, zero_mul]
      exact (Finset.sum_eq_zero (fun c _ => by rw [w16Pub_Wg_pad_cf Ly Pb c cf h, mul_zero])).symm
  · rw [remVal_mkRemU1]
    by_cases h : Exec.msbIndex 14 cf < 9216
    · let p : (shieldShape Ly).Tok × (shieldShape Ly).Hid := (blkTokInv ct, ⟨Exec.msbIndex 14 cf, h⟩)
      rw [w16Pub_gF_pos Ly Pb ct cf h, one_mul, onF_eq Ly _ ct cf h, onF_eq Ly _ ct cf h,
        sum_cw_eq Ly _ (fun cw hpad => by rw [onD_pad ext.w.YM ct cw hpad, zero_mul])]
      rw [Finset.sum_congr rfl (fun i _ => by
        rw [onD_wid Ly, show cf = (shdP_bitLay Ly).hid.emb p.2 from (Exec.msbBits_msbIndex 14 cf).symm,
          (shdP_w16Pub Ly Pb).Wu_emb i p.2])]
      exact ext.hUrel p
    · rw [w16Pub_gF_neg Ly Pb ct cf h, zero_mul]
      exact (Finset.sum_eq_zero (fun c _ => by rw [w16Pub_Wu_pad_cf Ly Pb c cf h, mul_zero])).symm

private theorem blkU1Witness_hRels {Ly : ShieldLayer} {Pb : BlockPublic (shieldShape Ly)}
    {xIn xOut : shieldS0.Pos → ℤ} (ext : BlkU1SatExt Ly Pb xIn xOut) :
    W16Rels (shieldShape Ly) Pb (shdP_bitLay Ly) (shdP_w16Pub Ly Pb) (blkU1WitnessData ext) := by
  obtain ⟨ht0, ht1, ht2, ht3, ht4, ht5, hss, hssm⟩ := blkU1Witness_rels_T ext
  obtain ⟨hd0, hd1, hd2, hd3, hd4, hd5⟩ := blkU1Witness_rels_D0 ext
  obtain ⟨hwo, hdmm⟩ := blkU1Witness_rels_wo_dmm ext
  obtain ⟨hqrope, hqmm, hpv⟩ := blkU1Witness_rels_Q ext
  obtain ⟨hkrope, hkmm, hvmm⟩ := blkU1Witness_rels_K ext
  obtain ⟨hs0, hs1, hs2, hs3, hrsE, hrsZ, hscore⟩ := blkU1Witness_rels_S ext
  obtain ⟨hf0, hgmm, humm⟩ := blkU1Witness_rels_F ext
  exact {
    tzc_sq := ht0, tzc_d := ht1, tzc_a := ht2, tzc_sqm := ht3, tzc_dm := ht4, tzc_am := ht5,
    ss := hss, ssm := hssm,
    d0 := hd0, d1 := hd1, d2 := hd2, d3 := hd3, d4 := hd4, d5 := hd5,
    wo := hwo, dmm := hdmm, qrope := hqrope, qmm := hqmm, pv := hpv,
    krope := hkrope, kmm := hkmm, vmm := hvmm,
    s0 := hs0, s1 := hs1, s2 := hs2, s3 := hs3, rsE := hrsE, rsZ := hrsZ, score := hscore,
    f0 := hf0, gmm := hgmm, umm := humm,
    pp_pad := fun _ _ j h => (by have hf : False := h (blkTokInv j) (emb_blkTokInv Ly j); cases hf),
    kr_pad := fun _ _ c h => (by have hf : False := h (blkHdInv c) (emb_blkHdInv Ly c); cases hf) }

private theorem blkU1Witness_hLook {Ly : ShieldLayer} {Pb : BlockPublic (shieldShape Ly)}
    {xIn xOut : shieldS0.Pos → ℤ} (ext : BlkU1SatExt Ly Pb xIn xOut) :
    W16Lookups (shieldShape Ly) Pb (shdP_bitLay Ly) (shdP_w16Pub Ly Pb) (blkU1WitnessData ext) famsLogUpW16U1 := by
  have hr24 := ext.hW.rem 24 (by simp)
  have hrsao := ext.hW.rem (shieldShape Ly).sao (by simp)
  have hrsdown := ext.hW.rem (shieldShape Ly).sdown (by simp)
  have hrsq := ext.hW.rem (shieldShape Ly).sq (by simp)
  have hrspv := ext.hW.rem (shieldShape Ly).spv (by simp)
  have hrsk := ext.hW.rem (shieldShape Ly).sk (by simp)
  have hrsv := ext.hW.rem (shieldShape Ly).sv (by simp)
  have hrss := ext.hW.rem (shieldShape Ly).ss (by simp)
  have hrwrho := ext.hW.rem (shieldShape Ly).wrho (by simp)
  have hrsgate := ext.hW.rem (shieldShape Ly).sgate (by simp)
  have hrsup := ext.hW.rem (shieldShape Ly).sup (by simp)
  have hrsprod := ext.hW.rem (shieldShape Ly).sprod (by simp)
  exact {
    la := fun _ _ _ => gfByte_codeTable_u1 Pb.exp Pb.act (shieldShape Ly).nG 3 _ _
    lm := fun _ _ _ => gfByte_codeTable_u1 Pb.exp Pb.act (shieldShape Ly).nG 3 _ _
    dW := fun p w hw => by
      dsimp only [blkU1WitnessData] at hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [onD_dPos Ly]; exact (codeTable_range_iff famsOK_shieldU1 _ _ _ ext.hW.w16 _).mpr (ext.hw.inX p)
      · rw [onD_dPos Ly]; exact (codeTable_range_iff famsOK_shieldU1 _ _ _ ext.hW.w16 _).mpr (ext.hYw p)
      · rw [onD_dPos Ly]; exact (codeTable_range_iff famsOK_shieldU1 _ _ _ ext.hW.w16 _).mpr (ext.hAOw p)
      · rw [onD_dPos Ly]; exact (codeTable_range_iff famsOK_shieldU1 _ _ _ ext.hW.w16 _).mpr (ext.hw.res1 p).2
      · rw [onD_dPos Ly]; exact (codeTable_range_iff famsOK_shieldU1 _ _ _ ext.hW.w16 _).mpr (ext.hYMw p)
      · rw [onD_dPos Ly]; exact (codeTable_range_iff famsOK_shieldU1 _ _ _ ext.hW.w16 _).mpr (ext.hZw p)
      · rw [onD_dPos Ly]; exact (codeTable_range_iff famsOK_shieldU1 _ _ _ ext.hW.w16 _).mpr (ext.hw.res2 p).2
    dR := fun p =>
      ⟨remLk_mkRemU1_codeTable Pb.exp Pb.act (shieldShape Ly).nG (bits := 24) (by norm_num) hr24.1 hr24.2
          (onD ext.nrw) ((shdP_bitLay Ly).dPos p) (by rw [onD_dPos Ly]; exact ext.hnr24 p),
       remLk_mkRemU1_codeTable Pb.exp Pb.act (shieldShape Ly).nG (bits := 24) (by norm_num) hr24.1 hr24.2
          (onD ext.nsw) ((shdP_bitLay Ly).dPos p) (by rw [onD_dPos Ly]; exact ext.hns24 p),
       remLk_mkRemU1_codeTable Pb.exp Pb.act (shieldShape Ly).nG (bits := 24) (by norm_num) hr24.1 hr24.2
          (onD ext.mrw) ((shdP_bitLay Ly).dPos p) (by rw [onD_dPos Ly]; exact ext.hmr24 p),
       remLk_mkRemU1_codeTable Pb.exp Pb.act (shieldShape Ly).nG (bits := 24) (by norm_num) hr24.1 hr24.2
          (onD ext.msw) ((shdP_bitLay Ly).dPos p) (by rw [onD_dPos Ly]; exact ext.hms24 p),
       remLk_mkRemU1_codeTable Pb.exp Pb.act (shieldShape Ly).nG (bits := (shieldShape Ly).sao)
          (by have := ext.hS.sao_le; omega) hrsao.1 hrsao.2
          (onD ext.raow) ((shdP_bitLay Ly).dPos p) (by rw [onD_dPos Ly]; exact ext.hAOrem p),
       remLk_mkRemU1_codeTable Pb.exp Pb.act (shieldShape Ly).nG (bits := (shieldShape Ly).sdown)
          (by have := ext.hS.sdown_le; omega) hrsdown.1 hrsdown.2
          (onD ext.rdw) ((shdP_bitLay Ly).dPos p) (by rw [onD_dPos Ly]; exact ext.hZrem p)⟩
    qW := fun p w hw => by
      dsimp only [blkU1WitnessData] at hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl
      · dsimp only; rw [qPt_qPos Ly]; exact (codeTable_range_iff famsOK_shieldU1 _ _ _ ext.hW.w16 _).mpr (ext.hQw p)
      · dsimp only; rw [qPt_qPos Ly]; exact (codeTable_range_iff famsOK_shieldU1 _ _ _ ext.hW.w16 _).mpr (ext.hQRw p)
      · dsimp only; rw [qPt_qPos Ly]; exact (codeTable_range_iff famsOK_shieldU1 _ _ _ ext.hW.w16 _).mpr (ext.hOw p)
    qR := fun p =>
      ⟨remLk_mkRemU1_codeTable Pb.exp Pb.act (shieldShape Ly).nG (bits := (shieldShape Ly).sq)
          (by have := ext.hS.sq_le; omega) hrsq.1 hrsq.2
          (fun x => ext.rqw (qPt Ly x)) ((shdP_bitLay Ly).qPos p) (by dsimp only; rw [qPt_qPos Ly]; exact ext.hQrem p),
       remLk_mkRemU1_codeTable Pb.exp Pb.act (shieldShape Ly).nG (bits := 7) (by norm_num)
          (Or.inl ext.hW.w7) (fun h => by omega)
          (fun x => ext.rqrw (qPt Ly x)) ((shdP_bitLay Ly).qPos p) (by rw [qPt_qPos Ly]; exact ext.hQRrem p),
       remLk_mkRemU1_codeTable Pb.exp Pb.act (shieldShape Ly).nG (bits := (shieldShape Ly).spv)
          (by have := ext.hS.spv_le; omega) hrspv.1 hrspv.2
          (fun x => ext.row (qPt Ly x)) ((shdP_bitLay Ly).qPos p) (by dsimp only; rw [qPt_qPos Ly]; exact ext.hOrem p)⟩
    kW := fun p w hw => by
      dsimp only [blkU1WitnessData] at hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl
      · dsimp only; rw [kPt_kPos Ly]; exact (codeTable_range_iff famsOK_shieldU1 _ _ _ ext.hW.w16 _).mpr (ext.hKw p)
      · dsimp only; rw [kPt_kPos Ly]; exact (codeTable_range_iff famsOK_shieldU1 _ _ _ ext.hW.w16 _).mpr (ext.hVw p)
      · dsimp only; rw [kPt_kPos Ly]; exact (codeTable_range_iff famsOK_shieldU1 _ _ _ ext.hW.w16 _).mpr (ext.hKRw p)
    kR := fun p =>
      ⟨remLk_mkRemU1_codeTable Pb.exp Pb.act (shieldShape Ly).nG (bits := (shieldShape Ly).sk)
          (by have := ext.hS.sk_le; omega) hrsk.1 hrsk.2
          (fun x => ext.rkw (kPt Ly x)) ((shdP_bitLay Ly).kPos p) (by dsimp only; rw [kPt_kPos Ly]; exact ext.hKrem p),
       remLk_mkRemU1_codeTable Pb.exp Pb.act (shieldShape Ly).nG (bits := (shieldShape Ly).sv)
          (by have := ext.hS.sv_le; omega) hrsv.1 hrsv.2
          (fun x => ext.rvw (kPt Ly x)) ((shdP_bitLay Ly).kPos p) (by dsimp only; rw [kPt_kPos Ly]; exact ext.hVrem p),
       remLk_mkRemU1_codeTable Pb.exp Pb.act (shieldShape Ly).nG (bits := 7) (by norm_num)
          (Or.inl ext.hW.w7) (fun h => by omega)
          (fun x => ext.rkrw (kPt Ly x)) ((shdP_bitLay Ly).kPos p) (by rw [kPt_kPos Ly]; exact ext.hKRrem p)⟩
    sB := fun p => by
      dsimp only [blkU1WitnessData]; rw [sPt_sPos Ly]
      exact ⟨(codeTable_range_iff famsOK_shieldU1 _ _ _ ext.hW.w8 _).mpr (ext.hSw p).1,
        (codeTable_range_iff famsOK_shieldU1 _ _ _ ext.hW.w8 _).mpr (ext.hSw p).2⟩
    sR := fun p =>
      ⟨remLk_mkRemU1_codeTable Pb.exp Pb.act (shieldShape Ly).nG (bits := (shieldShape Ly).ss)
          (by have := ext.hS.ss_le; omega) hrss.1 hrss.2
          (fun x => ext.rsw (sPt Ly x)) ((shdP_bitLay Ly).sPos p) (by dsimp only; rw [sPt_sPos Ly]; exact ext.hSrem p),
       by dsimp only [blkU1WitnessData]; rw [sPt_sPos Ly]
          exact (codeTable_range_iff famsOK_shieldU1 _ _ _ ext.hW.wP _).mpr (ext.hP13 p),
       remLk_mkRemU1_codeTable Pb.exp Pb.act (shieldShape Ly).nG (bits := (shieldShape Ly).wrho)
          (by have := ext.hS.wrho_le; omega) hrwrho.1 hrwrho.2
          (fun x => ext.srw (sPt Ly x)) ((shdP_bitLay Ly).sPos p) (by dsimp only; rw [sPt_sPos Ly]; exact ext.hsr16 p),
       remLk_mkRemU1_codeTable Pb.exp Pb.act (shieldShape Ly).nG (bits := (shieldShape Ly).wrho)
          (by have := ext.hS.wrho_le; omega) hrwrho.1 hrwrho.2
          (fun x => ext.sgw (sPt Ly x)) ((shdP_bitLay Ly).sPos p) (by dsimp only; rw [sPt_sPos Ly]; exact ext.hsg16 p)⟩
    sExp := fun p => by
      dsimp only [blkU1WitnessData]
      have hht : htPt Ly ((shdP_bitLay Ly).slot p.1, (shdP_bitLay Ly).tok.emb p.2.1) = (p.1, p.2.1) := by
        unfold htPt; dsimp only; exact Prod.ext (blkSlotInv_slot Ly p.1) (blkTokInv_emb Ly p.2.1)
      rw [(shdP_w16Pub Ly Pb).mask_emb, sPt_sPos Ly, hht]
      exact (codeTable_exp_iff famsOK_shieldU1 _ _ _ _ _).mpr ((ext.hw.softmax (p.1, p.2.1)).1 p.2.2)
    fR := fun p =>
      ⟨remLk_mkRemU1_codeTable Pb.exp Pb.act (shieldShape Ly).nG (bits := (shieldShape Ly).sgate)
          (by have := ext.hS.sgate_le; omega) hrsgate.1 hrsgate.2
          (onF Ly ext.rgw) ((shdP_bitLay Ly).fPos p) (by rw [onF_fPos Ly]; exact ext.hGrem p),
       by dsimp only [blkU1WitnessData]; rw [onF_fPos Ly]
          exact (codeTable_range_iff famsOK_shieldU1 _ _ _ ext.hW.w16 _).mpr (ext.hUw p),
       remLk_mkRemU1_codeTable Pb.exp Pb.act (shieldShape Ly).nG (bits := (shieldShape Ly).sup)
          (by have := ext.hS.sup_le; omega) hrsup.1 hrsup.2
          (onF Ly ext.ruw) ((shdP_bitLay Ly).fPos p) (by rw [onF_fPos Ly]; exact ext.hUrem p),
       by dsimp only [blkU1WitnessData]; rw [onF_fPos Ly, onF_fPos Ly]
          exact (codeTable_range_iff famsOK_shieldU1 _ _ _ ext.hW.w16 _).mpr (ext.hHlo p),
       by dsimp only [blkU1WitnessData]; rw [onF_fPos Ly]
          exact (codeTable_range_iff famsOK_shieldU1 _ _ _ ext.hW.w8 _).mpr (ext.hHtop p),
       remLk_mkRemU1_codeTable Pb.exp Pb.act (shieldShape Ly).nG (bits := (shieldShape Ly).sprod)
          (by have := ext.hS.sprod_le; omega) hrsprod.1 hrsprod.2
          (onF Ly ext.rhw) ((shdP_bitLay Ly).fPos p) (by rw [onF_fPos Ly]; exact ext.hHrem p)⟩
    fAct := fun p => by
      dsimp only [blkU1WitnessData]; rw [onF_fPos Ly, onF_fPos Ly]
      exact (codeTable_act_iff famsOK_shieldU1 _ _ _ _ _ _).mpr (ext.hGact p) }

private theorem blkU1Witness_hPadD {Ly : ShieldLayer} {Pb : BlockPublic (shieldShape Ly)}
    {xIn xOut : shieldS0.Pos → ℤ} (ext : BlkU1SatExt Ly Pb xIn xOut) : BlkU1PadD (blkU1WitnessData ext) := by
  refine
    { X := fun ct cw h => by dsimp only [blkU1WitnessData]; exact onD_pad _ ct cw h
      Y := fun ct cw h => by dsimp only [blkU1WitnessData]; exact onD_pad _ ct cw h
      AO := fun ct cw h => by dsimp only [blkU1WitnessData]; exact onD_pad _ ct cw h
      X1 := fun ct cw h => by dsimp only [blkU1WitnessData]; exact onD_pad _ ct cw h
      YM := fun ct cw h => by dsimp only [blkU1WitnessData]; exact onD_pad _ ct cw h
      Z := fun ct cw h => by dsimp only [blkU1WitnessData]; exact onD_pad _ ct cw h
      X2 := fun ct cw h => by dsimp only [blkU1WitnessData]; exact onD_pad _ ct cw h
      nr_lo := fun ct cw h => by dsimp only [blkU1WitnessData]; exact mkRemU1_lo_zero _ _ (ct, cw) (onD_pad _ ct cw h)
      nr_hi := fun ct cw h => by dsimp only [blkU1WitnessData]; exact mkRemU1_hi_zero _ _ (ct, cw) (onD_pad _ ct cw h)
      ns_lo := fun ct cw h => by dsimp only [blkU1WitnessData]; exact mkRemU1_lo_zero _ _ (ct, cw) (onD_pad _ ct cw h)
      ns_hi := fun ct cw h => by dsimp only [blkU1WitnessData]; exact mkRemU1_hi_zero _ _ (ct, cw) (onD_pad _ ct cw h)
      mr_lo := fun ct cw h => by dsimp only [blkU1WitnessData]; exact mkRemU1_lo_zero _ _ (ct, cw) (onD_pad _ ct cw h)
      mr_hi := fun ct cw h => by dsimp only [blkU1WitnessData]; exact mkRemU1_hi_zero _ _ (ct, cw) (onD_pad _ ct cw h)
      ms_lo := fun ct cw h => by dsimp only [blkU1WitnessData]; exact mkRemU1_lo_zero _ _ (ct, cw) (onD_pad _ ct cw h)
      ms_hi := fun ct cw h => by dsimp only [blkU1WitnessData]; exact mkRemU1_hi_zero _ _ (ct, cw) (onD_pad _ ct cw h)
      rao_lo := fun ct cw h => by dsimp only [blkU1WitnessData]; exact mkRemU1_lo_zero _ _ (ct, cw) (onD_pad _ ct cw h)
      rao_hi := fun ct cw h => by dsimp only [blkU1WitnessData]; exact mkRemU1_hi_zero _ _ (ct, cw) (onD_pad _ ct cw h)
      rd_lo := fun ct cw h => by dsimp only [blkU1WitnessData]; exact mkRemU1_lo_zero _ _ (ct, cw) (onD_pad _ ct cw h)
      rd_hi := fun ct cw h => by dsimp only [blkU1WitnessData]; exact mkRemU1_hi_zero _ _ (ct, cw) (onD_pad _ ct cw h) }

private theorem blkU1Witness_hPadF {Ly : ShieldLayer} {Pb : BlockPublic (shieldShape Ly)}
    {xIn xOut : shieldS0.Pos → ℤ} (ext : BlkU1SatExt Ly Pb xIn xOut) : BlkU1PadF (blkU1WitnessData ext) := by
  refine
    { G := fun ct cf h => by dsimp only [blkU1WitnessData]; exact onF_pad Ly _ ct cf h
      A := fun ct cf h => by dsimp only [blkU1WitnessData]; exact onF_pad Ly _ ct cf h
      U := fun ct cf h => by dsimp only [blkU1WitnessData]; exact onF_pad Ly _ ct cf h
      H := fun ct cf h => by dsimp only [blkU1WitnessData]; exact onF_pad Ly _ ct cf h
      Htop := fun ct cf h => by dsimp only [blkU1WitnessData]; exact onF_pad Ly _ ct cf h
      rg_lo := fun ct cf h => by dsimp only [blkU1WitnessData]; exact mkRemU1_lo_zero _ _ (ct, cf) (onF_pad Ly _ ct cf h)
      rg_hi := fun ct cf h => by dsimp only [blkU1WitnessData]; exact mkRemU1_hi_zero _ _ (ct, cf) (onF_pad Ly _ ct cf h)
      ru_lo := fun ct cf h => by dsimp only [blkU1WitnessData]; exact mkRemU1_lo_zero _ _ (ct, cf) (onF_pad Ly _ ct cf h)
      ru_hi := fun ct cf h => by dsimp only [blkU1WitnessData]; exact mkRemU1_hi_zero _ _ (ct, cf) (onF_pad Ly _ ct cf h)
      rh_lo := fun ct cf h => by dsimp only [blkU1WitnessData]; exact mkRemU1_lo_zero _ _ (ct, cf) (onF_pad Ly _ ct cf h)
      rh_hi := fun ct cf h => by dsimp only [blkU1WitnessData]; exact mkRemU1_hi_zero _ _ (ct, cf) (onF_pad Ly _ ct cf h) }

private theorem blkU1Witness_hIO {Ly : ShieldLayer} {Pb : BlockPublic (shieldShape Ly)}
    {xIn xOut : shieldS0.Pos → ℤ} (ext : BlkU1SatExt Ly Pb xIn xOut) :
    (∀ p, (blkU1WitnessData ext).X (shieldDPos0 p) = (xIn p : GF)) ∧
      (∀ p, (blkU1WitnessData ext).X2 (shieldDPos0 p) = (xOut p : GF)) := by
  dsimp only [blkU1WitnessData]
  rw [← shdP_bitLay_dPos Ly]
  exact ⟨fun p => onD_dPos Ly (fun q => (xIn q : GF)) p,
         fun p => onD_dPos Ly (fun q => (xOut q : GF)) p⟩

/-- **Extract a full `BlkU1Witness` from `blockSpec Pb xIn = some xOut`**
(reusing `CircuitBlock.blockSat_iff`, `shieldU1_shapes_valid`, and `shieldU1_shapes_w16Widths`). Its softmax selector marks
the first live maximum of every row, as the code's does (`blkU1Witness_of_spec_first`; D114, limit 6). -/
noncomputable def blkU1Witness_of_spec (Ly : ShieldLayer) (hLy : Ly ∈ shieldExportU1)
    (Pb : BlockPublic (shieldShape Ly)) (hPb : Pb.Valid) (hAct0 : Pb.act 0 2048 = 0)
    (xIn xOut : shieldS0.Pos → ℤ) (hxIn : ∀ p, i16 (xIn p)) (hspec : blockSpec Pb xIn = some xOut) :
    BlkU1Witness Ly Pb xIn xOut :=
  let ext := Classical.choose (blkU1SatExt_exists Ly hLy Pb hPb hAct0 xIn xOut hxIn hspec)
  let E := blkU1WitnessData ext
  ⟨E, u1LimbPlaneOf E.la, u1LimbPlaneOf E.lm, u1LimbPlaneOf_active E.la, u1LimbPlaneOf_active E.lm,
    u1LimbPlaneOf_byte E.la (fun _ _ _ => gfByte_inRange8 _ _ _),
    u1LimbPlaneOf_byte E.lm (fun _ _ _ => gfByte_inRange8 _ _ _),
    blkU1Witness_hRels ext, blkU1Witness_hLook ext, blkU1Witness_hPadD ext, blkU1Witness_hPadF ext,
    ⟨u1LimbPlaneOf_pad E.la, u1LimbPlaneOf_pad E.lm⟩,
    blkU1Witness_hIO ext, hAct0, hLy, hPb⟩

/-- **The selector plane of a block witness marks the first live maximum**: its score and selector planes are, at the
logical points, those of a block solution with `SelFirst`. -/
def BlkU1First (Ly : ShieldLayer) (E : W16Data CtU1 CwU1 CgU1 CjU1 CdU1 CfU1) : Prop :=
  ∃ w : BlockWit (shieldShape Ly), SelFirst w
    ∧ (∀ x, E.S8 x = w.S8 (blkSlotInv x.1, blkTokInv x.2.1, blkTokInv x.2.2))
    ∧ ∀ x, E.ZSEL x = w.ZSEL (blkSlotInv x.1, blkTokInv x.2.1, blkTokInv x.2.2)

/-- **The chosen block witness marks the first live maximum in every softmax row** (D114, limit 6). -/
theorem blkU1Witness_of_spec_first (Ly : ShieldLayer) (hLy : Ly ∈ shieldExportU1)
    (Pb : BlockPublic (shieldShape Ly)) (hPb : Pb.Valid) (hAct0 : Pb.act 0 2048 = 0)
    (xIn xOut : shieldS0.Pos → ℤ) (hxIn : ∀ p, i16 (xIn p)) (hspec : blockSpec Pb xIn = some xOut) :
    BlkU1First Ly (blkU1Witness_of_spec Ly hLy Pb hPb hAct0 xIn xOut hxIn hspec).E :=
  ⟨_, Classical.choose_spec (blkU1SatExt_exists Ly hLy Pb hPb hAct0 xIn xOut hxIn hspec), fun _ => rfl, fun _ => rfl⟩

end BlockWitness

/-! ## 4. Cube-Wide W16U1 Lookup Evaluator, Active Targets, Multiplicities, & Fiberwise LogUp Sums -/

section BlockLogUp

/-- Complete W16U1 lookup index set matching `AlkU1`: singles ⊕ (pair-left ⊕ pair-right). -/
abbrev BlkU1LkIx : Type := SgIxU1 ⊕ (PrIxU1 ⊕ PrIxU1)

private def blkU1PlaneD0 (E : W16Data CtU1 CwU1 CgU1 CjU1 CdU1 CfU1) (x : CtU1 × CwU1) : ℕ → GF
  | 0 => E.X x | 1 => E.Y x | 2 => E.nr.lo x | 3 => E.nr.hi x
  | 4 => E.ns.lo x | 5 => E.ns.hi x | 6 => E.AO x | 7 => E.rao.lo x
  | 8 => E.rao.hi x | 9 => E.X1 x | 10 => E.YM x | 11 => E.mr.lo x
  | 12 => E.mr.hi x | 13 => E.ms.lo x | 14 => E.ms.hi x | 15 => E.Z x
  | 16 => E.rd.lo x | 17 => E.rd.hi x | 18 => E.X2 x | _ => 0

private def blkU1PlaneQ0 (E : W16Data CtU1 CwU1 CgU1 CjU1 CdU1 CfU1) (x : CtU1 × ((CgU1 × CjU1) × CdU1)) : ℕ → GF
  | 0 => E.Q x | 1 => E.rq.lo x | 2 => E.QR x | 3 => E.rqr.lo x | 4 => E.O x | 5 => E.ro.lo x | _ => 0

private def blkU1PlaneK0 (E : W16Data CtU1 CwU1 CgU1 CjU1 CdU1 CfU1) (x : CtU1 × (CgU1 × CdU1)) : ℕ → GF
  | 0 => E.K x | 1 => E.rk.lo x | 2 => E.V x | 3 => E.rv.lo x | 4 => E.KR x | 5 => E.rkr.lo x | _ => 0

private def blkU1PlaneS0 (E : W16Data CtU1 CwU1 CgU1 CjU1 CdU1 CfU1) (x : (CgU1 × CjU1) × CtU1 × CtU1) : ℕ → GF
  | 0 => E.S8 x | 1 => E.rs.lo x | 2 => E.rs.hi x | 3 => E.ZSEL x
  | 4 => E.E x | 5 => E.PP x | 6 => E.sr.lo x | 7 => E.sg.lo x | _ => 0

private def blkU1PlaneF0 (E : W16Data CtU1 CwU1 CgU1 CjU1 CdU1 CfU1) (x : CtU1 × CfU1) : ℕ → GF
  | 0 => E.G x | 1 => E.rg.lo x | 2 => E.rg.hi x | 3 => E.A x
  | 4 => E.U x | 5 => E.ru.lo x | 6 => E.H x | 7 => E.Htop x | 8 => E.rh.lo x | _ => 0

/-- Evaluate committed witness plane `q < 56` of `w` on domain `d : LkDomU1` at cube point `b`,
matching `xtU1` and `offU1`. -/
def blkU1DomPlane {Ly : ShieldLayer} {Pb : BlockPublic (shieldShape Ly)} {xIn xOut : shieldS0.Pos → ℤ}
    (w : BlkU1Witness Ly Pb xIn xOut) (q : ℕ) : (d : LkDomU1) → (Fin d.log → Bool) → GF
  | .L, b => if q = 6 then w.limbA b else if q = 7 then w.limbM b else 0
  | .D, b => if q < 8 then 0 else blkU1PlaneD0 w.E (splitD c0 b) (q - 8)
  | .Q, b => if q < 27 then 0 else blkU1PlaneQ0 w.E (splitQ c0 b) (q - 27)
  | .Kv, b => if q < 33 then 0 else blkU1PlaneK0 w.E (splitK c0 b) (q - 33)
  | .S, b => if q < 39 then 0 else blkU1PlaneS0 w.E (splitS c0 b) (q - 39)
  | .F, b => if q < 47 then 0 else blkU1PlaneF0 w.E (splitF c0 b) (q - 47)

private theorem blkU1PlaneD0_pad {E : W16Data CtU1 CwU1 CgU1 CjU1 CdU1 CfU1} (hPad : BlkU1PadD E)
    (ct : CtU1) (cw : CwU1) (h : ¬ Exec.msbIndex 12 cw < 3072) : ∀ m, blkU1PlaneD0 E (ct, cw) m = 0
  | 0 => hPad.X ct cw h | 1 => hPad.Y ct cw h | 2 => hPad.nr_lo ct cw h | 3 => hPad.nr_hi ct cw h
  | 4 => hPad.ns_lo ct cw h | 5 => hPad.ns_hi ct cw h | 6 => hPad.AO ct cw h | 7 => hPad.rao_lo ct cw h
  | 8 => hPad.rao_hi ct cw h | 9 => hPad.X1 ct cw h | 10 => hPad.YM ct cw h | 11 => hPad.mr_lo ct cw h
  | 12 => hPad.mr_hi ct cw h | 13 => hPad.ms_lo ct cw h | 14 => hPad.ms_hi ct cw h | 15 => hPad.Z ct cw h
  | 16 => hPad.rd_lo ct cw h | 17 => hPad.rd_hi ct cw h | 18 => hPad.X2 ct cw h | _ + 19 => rfl

private theorem blkU1PlaneF0_pad {E : W16Data CtU1 CwU1 CgU1 CjU1 CdU1 CfU1} (hPad : BlkU1PadF E)
    (ct : CtU1) (cf : CfU1) (h : ¬ Exec.msbIndex 14 cf < 9216) : ∀ m, blkU1PlaneF0 E (ct, cf) m = 0
  | 0 => hPad.G ct cf h | 1 => hPad.rg_lo ct cf h | 2 => hPad.rg_hi ct cf h | 3 => hPad.A ct cf h
  | 4 => hPad.U ct cf h | 5 => hPad.ru_lo ct cf h | 6 => hPad.H ct cf h | 7 => hPad.Htop ct cf h
  | 8 => hPad.rh_lo ct cf h | _ + 9 => rfl

/-- Every `Dom::D` witness plane vanishes on padded `Dom::D` positions (`msbIndex 12 cw ≥ 3072`). -/
theorem blkU1DomPlane_pad_D {Ly : ShieldLayer} {Pb : BlockPublic (shieldShape Ly)} {xIn xOut : shieldS0.Pos → ℤ}
    (w : BlkU1Witness Ly Pb xIn xOut) (q : ℕ) (b : Fin 19 → Bool)
    (h : ¬ Exec.msbIndex 12 (splitD c0 b).2 < 3072) :
    blkU1DomPlane w q .D b = 0 := by
  show (if q < 8 then 0 else blkU1PlaneD0 w.E (splitD c0 b) (q - 8)) = 0
  by_cases hq : q < 8
  · exact ite_eq_left hq
  · rw [ite_eq_right hq]; exact blkU1PlaneD0_pad w.hPadD _ _ h (q - 8)

/-- Every `Dom::F` witness plane vanishes on padded `Dom::F` positions (`msbIndex 14 cf ≥ 9216`). -/
theorem blkU1DomPlane_pad_F {Ly : ShieldLayer} {Pb : BlockPublic (shieldShape Ly)} {xIn xOut : shieldS0.Pos → ℤ}
    (w : BlkU1Witness Ly Pb xIn xOut) (q : ℕ) (b : Fin 21 → Bool)
    (h : ¬ Exec.msbIndex 14 (splitF c0 b).2 < 9216) :
    blkU1DomPlane w q .F b = 0 := by
  show (if q < 47 then 0 else blkU1PlaneF0 w.E (splitF c0 b) (q - 47)) = 0
  by_cases hq : q < 47
  · exact ite_eq_left hq
  · rw [ite_eq_right hq]; exact blkU1PlaneF0_pad w.hPadF _ _ h (q - 47)

/-- Evaluate a single `LkW` linear expression on `w` over `GF`. -/
def blkU1LkValGF {Ly : ShieldLayer} {Pb : BlockPublic (shieldShape Ly)} {xIn xOut : shieldS0.Pos → ℤ}
    (w : BlkU1Witness Ly Pb xIn xOut) (d : LkDomU1) (l : LkW) (b : Fin d.log → Bool) : GF :=
  (l.terms.map fun t => (t.2 : GF) * blkU1DomPlane w t.1 d b).sum + (l.cst : GF)

/-- Lookup `i` of domain `d` on `w` as a `Tup GF` (matching `lkAtU1`). -/
def blkU1LkAtGF {Ly : ShieldLayer} {Pb : BlockPublic (shieldShape Ly)} {xIn xOut : shieldS0.Pos → ℤ}
    (w : BlkU1Witness Ly Pb xIn xOut) (d : LkDomU1) (i : ℕ) (b : Fin d.log → Bool) : Tup GF :=
  let l := (Exec.Block.DefW16.lookupsN c0 d.dom).getD i ⟨[], 0, 0⟩
  ⟨blkU1LkValGF w d l b, ((tagW l.tag : ℕ) : GF), 0, 0⟩

/-- Exp tuple at a `Dom::S` cube point (matching `expTupU1`). -/
def blkU1ExpTupGF {Ly : ShieldLayer} {Pb : BlockPublic (shieldShape Ly)} {xIn xOut : shieldS0.Pos → ℤ}
    (w : BlkU1Witness Ly Pb xIn xOut) (b : Fin 19 → Bool) : Tup GF :=
  expQuery
    (w.E.MX ((splitS c0 b).1, (splitS c0 b).2.1)
      - (shdP_w16Pub Ly Pb).mask (splitS c0 b) * (w.E.S8 (splitS c0 b) + 127) + 127)
    (w.E.E (splitS c0 b))

/-- ACT tuple at a `Dom::F` cube point (matching `actTupU1`). -/
def blkU1ActTupGF {Ly : ShieldLayer} {Pb : BlockPublic (shieldShape Ly)} {xIn xOut : shieldS0.Pos → ℤ}
    (w : BlkU1Witness Ly Pb xIn xOut) (b : Fin 21 → Bool) : Tup GF :=
  ⟨w.E.G (splitF c0 b) + 2048, ((tagAct : ℕ) : GF),
    w.E.A (splitF c0 b), (shdP_w16Pub Ly Pb).grpCol (splitF c0 b)⟩

/-- Single lookup tuple on `w` (matching `sgTupU1`). -/
def blkU1SgTupGF {Ly : ShieldLayer} {Pb : BlockPublic (shieldShape Ly)} {xIn xOut : shieldS0.Pos → ℤ}
    (w : BlkU1Witness Ly Pb xIn xOut) : (s : SgKindU1) → (Fin s.log → Bool) → Tup GF
  | .D, b => blkU1LkAtGF w .D 18 b
  | .S, b => blkU1LkAtGF w .S 6 b
  | .F, b => blkU1LkAtGF w .F 6 b
  | .Exp, b => blkU1ExpTupGF w b
  | .Act, b => blkU1ActTupGF w b

/-- Complete W16U1 lookup tuple vector over `BlkU1LkIx` (matching `AlkU1`). -/
def blkU1LkTup {Ly : ShieldLayer} {Pb : BlockPublic (shieldShape Ly)} {xIn xOut : shieldS0.Pos → ℤ}
    (w : BlkU1Witness Ly Pb xIn xOut) : BlkU1LkIx → Tup GF
  | .inl ⟨s, b⟩ => blkU1SgTupGF w s b
  | .inr (.inl ⟨d, j, b⟩) => blkU1LkAtGF w d (2 * j.val) b
  | .inr (.inr ⟨d, j, b⟩) => blkU1LkAtGF w d (2 * j.val + 1) b

private theorem map_list_sum_alg {α : Type} (f : α → GF) :
    ∀ (l : List α), algebraMap GF shdP_K (l.map f).sum = (l.map (fun x => algebraMap GF shdP_K (f x))).sum
  | [] => map_zero _
  | a :: l => by simp only [List.map_cons, List.sum_cons, map_add, map_list_sum_alg f l]

private theorem splitHt_hd12 (b : Fin 19 → Bool) :
    splitHt c0 (hd12 b) = ((splitS c0 b).1, (splitS c0 b).2.1) := by
  rw [← append_splitS_hd12 b]
  exact splitHt_append c0 ((splitS c0 b).1, (splitS c0 b).2.1)

private theorem tupK_mk (x t y z : GF) :
    tupK (K := shdP_K) ⟨x, t, y, z⟩ =
      ⟨algebraMap GF shdP_K x, algebraMap GF shdP_K t, algebraMap GF shdP_K y, algebraMap GF shdP_K z⟩ := rfl

private theorem blkU1LkTup_eq_AlkU1_exp {Ly : ShieldLayer} {Pb : BlockPublic (shieldShape Ly)}
    {xIn xOut : shieldS0.Pos → ℤ} (w : BlkU1Witness Ly Pb xIn xOut)
    (P : BlockParams) (D : CmData shdP_K P)
    (hMX : ∀ b : Fin 12 → Bool,
      aPl shdP_U P D (offU1 4) 12 b = algebraMap GF shdP_K (w.E.MX (splitHt c0 b)))
    (hS8 : ∀ b : Fin 19 → Bool,
      aPl shdP_U P D (offU1 39) 19 b = algebraMap GF shdP_K (blkU1DomPlane w 39 .S b))
    (hE : ∀ b : Fin 19 → Bool,
      aPl shdP_U P D (offU1 43) 19 b = algebraMap GF shdP_K (blkU1DomPlane w 43 .S b))
    (b : Fin 19 → Bool) :
    tupK (K := shdP_K) (blkU1ExpTupGF w b)
      = expTupU1 shdP_U P D Pb (shdP_bitLay Ly) (shdP_w16Pub Ly Pb) b := by
  unfold blkU1ExpTupGF expTupU1 expQuery tupK
  dsimp only
  rw [hMX, hS8, hE, splitHt_hd12 b]
  refine Tup.ext' ?_ (map_natCast _ _) rfl (map_zero _)
  change algebraMap GF shdP_K (w.E.MX ((splitS c0 b).1, (splitS c0 b).2.1)
      - (shdP_w16Pub Ly Pb).mask (splitS c0 b) * (w.E.S8 (splitS c0 b) + 127) + 127)
    = algebraMap GF shdP_K (w.E.MX ((splitS c0 b).1, (splitS c0 b).2.1))
      - algebraMap GF shdP_K ((shdP_w16Pub Ly Pb).mask (splitS c0 b)) * algebraMap GF shdP_K (w.E.S8 (splitS c0 b))
      + (-127 : shdP_K) * algebraMap GF shdP_K ((shdP_w16Pub Ly Pb).mask (splitS c0 b)) + 127
  simp only [map_add, map_sub, map_mul, map_ofNat]
  ring

private theorem blkU1LkTup_eq_AlkU1_act {Ly : ShieldLayer} {Pb : BlockPublic (shieldShape Ly)}
    {xIn xOut : shieldS0.Pos → ℤ} (w : BlkU1Witness Ly Pb xIn xOut)
    (P : BlockParams) (D : CmData shdP_K P)
    (hG : ∀ b : Fin 21 → Bool,
      aPl shdP_U P D (offU1 47) 21 b = algebraMap GF shdP_K (blkU1DomPlane w 47 .F b))
    (hA : ∀ b : Fin 21 → Bool,
      aPl shdP_U P D (offU1 50) 21 b = algebraMap GF shdP_K (blkU1DomPlane w 50 .F b))
    (b : Fin 21 → Bool) :
    tupK (K := shdP_K) (blkU1ActTupGF w b)
      = actTupU1 shdP_U P D Pb (shdP_bitLay Ly) (shdP_w16Pub Ly Pb) b := by
  unfold blkU1ActTupGF actTupU1
  rw [tupK_mk, hG, hA]
  refine Tup.ext' ?_ (map_natCast _ _) rfl rfl
  set gVal := w.E.G (splitF c0 b)
  show algebraMap GF shdP_K (gVal + 2048) = algebraMap GF shdP_K gVal + 2048
  exact (map_add (algebraMap GF shdP_K) gVal 2048).trans
    (congrArg (algebraMap GF shdP_K gVal + ·) (map_ofNat (algebraMap GF shdP_K) 2048))

/-- **Exact bridge from `blkU1LkTup` to `AlkU1`**: whenever committed `A` planes at `offU1 q`
match `w`, `tupK ∘ blkU1LkTup` equals `AlkU1` pointwise on all `34,897,920` W16U1 lookups. -/
theorem blkU1LkTup_eq_AlkU1 {Ly : ShieldLayer} {Pb : BlockPublic (shieldShape Ly)}
    {xIn xOut : shieldS0.Pos → ℤ} (w : BlkU1Witness Ly Pb xIn xOut)
    (P : BlockParams) (D : CmData shdP_K P)
    (hPl : ∀ (d : LkDomU1) (i : ℕ), i < (Exec.Block.DefW16.lookupsN c0 d.dom).length →
      ∀ t ∈ ((Exec.Block.DefW16.lookupsN c0 d.dom).getD i ⟨[], 0, 0⟩).terms,
      ∀ b : Fin d.log → Bool,
        aPl shdP_U P D (offU1 t.1) d.log b = algebraMap GF shdP_K (blkU1DomPlane w t.1 d b))
    (hMX : ∀ b : Fin 12 → Bool,
      aPl shdP_U P D (offU1 4) 12 b = algebraMap GF shdP_K (w.E.MX (splitHt c0 b)))
    (hS8 : ∀ b : Fin 19 → Bool,
      aPl shdP_U P D (offU1 39) 19 b = algebraMap GF shdP_K (blkU1DomPlane w 39 .S b))
    (hE : ∀ b : Fin 19 → Bool,
      aPl shdP_U P D (offU1 43) 19 b = algebraMap GF shdP_K (blkU1DomPlane w 43 .S b))
    (hG : ∀ b : Fin 21 → Bool,
      aPl shdP_U P D (offU1 47) 21 b = algebraMap GF shdP_K (blkU1DomPlane w 47 .F b))
    (hA : ∀ b : Fin 21 → Bool,
      aPl shdP_U P D (offU1 50) 21 b = algebraMap GF shdP_K (blkU1DomPlane w 50 .F b))
    (l : BlkU1LkIx) :
    tupK (K := shdP_K) (blkU1LkTup w l)
      = AlkU1 (L := 0) shdP_U P Pb (shdP_bitLay Ly) (shdP_w16Pub Ly Pb) (fun _ => D) [] l := by
  have hAt : ∀ (d : LkDomU1) (i : ℕ), i < (Exec.Block.DefW16.lookupsN c0 d.dom).length →
      ∀ b, tupK (K := shdP_K) (blkU1LkAtGF w d i b) = lkAtU1 shdP_U P D d i b := fun d i hi b => by
    unfold blkU1LkAtGF blkU1LkValGF lkAtU1 lkTupU1 tupK
    refine Tup.ext' ?_ (map_natCast _ _) (map_zero _) (map_zero _)
    dsimp only
    rw [map_add, map_intCast, map_list_sum_alg]
    congr 1
    refine congrArg List.sum (List.map_congr_left fun t ht => ?_)
    rw [map_mul, map_intCast, hPl d i hi t ht b]
  rcases l with ⟨s, b⟩ | ⟨d, j, b⟩ | ⟨d, j, b⟩
  · cases s with
    | D => exact hAt .D 18 (by rw [lkDomU1_len .D]; decide) b
    | S => exact hAt .S 6 (by rw [lkDomU1_len .S]; decide) b
    | F => exact hAt .F 6 (by rw [lkDomU1_len .F]; decide) b
    | Exp => exact blkU1LkTup_eq_AlkU1_exp w P D hMX hS8 hE b
    | Act => exact blkU1LkTup_eq_AlkU1_act w P D hG hA b
  · exact hAt d (2 * j.val) (by rw [lkDomU1_len d]; have := j.isLt; omega) b
  · exact hAt d (2 * j.val + 1) (by rw [lkDomU1_len d]; have := j.isLt; omega) b

/-! ### Active table lengths, `tabActiveU1`, and `rangeTargetU1` -/

theorem subW_c0_eq : Exec.Block.DefW16.subW c0 = [3, 4, 5, 6, 7, 12, 13, 15, 15, 16, 16, 16, 16] := by
  decide +kernel

theorem tabSubS_c0_eq : tabSubS c0 = [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 2, 3] := by
  decide +kernel

/-- Number of active rows in `SC_TAB` column `k : Fin 16` at `export_u1`:
`256` on U8 (`0`) and EXP (`1`), `nG * 4096` on ACT (`2`), and `supW (subW c0)[k - 3]` on range
sub-planes `3..15`. -/
def blkU1TabActiveLen (nG : ℕ) (k : Fin 16) : ℕ :=
  if k.val < 2 then 256
  else if k.val = 2 then nG * 4096
  else supW ((Exec.Block.DefW16.subW c0).getD (k.val - 3) 0)

theorem blkU1TabActiveLen_le (nG : ℕ) (hnG : nG ≤ 4) (k : Fin 16) :
    blkU1TabActiveLen nG k ≤ 16384 := by
  unfold blkU1TabActiveLen
  split_ifs
  · norm_num
  · omega
  · exact Nat.min_le_right _ _

private theorem sum_blkU1TabActiveLen_4 :
    ((List.range 16).map fun k =>
      if k < 2 then 256 else if k = 2 then 4 * 4096 else supW ((Exec.Block.DefW16.subW c0).getD (k - 3) 0)).sum
      = 127736 := by
  decide +kernel

private theorem finset_sum_range_eq_list_sum (f : ℕ → ℕ) :
    ∀ n, ∑ k ∈ Finset.range n, f k = ((List.range n).map f).sum
  | 0 => rfl
  | n + 1 => by
    rw [Finset.sum_range_succ, List.range_succ, List.map_append, List.sum_append,
      List.map_singleton, List.sum_singleton, finset_sum_range_eq_list_sum f n]

/-- Total active table entries across all 16 `SC_TAB` columns at `export_u1` is at most `127,736`
when `nG ≤ 4` (`256 + 256 + nG·4096 + 8 + 16 + 32 + 64 + 128 + 4096 + 8192 + 2·16384 + 4·16384`). -/
theorem sum_blkU1TabActiveLen_le (nG : ℕ) (hnG : nG ≤ 4) :
    ∑ k : Fin 16, blkU1TabActiveLen nG k ≤ 127736 := by
  have hle : ∑ k : Fin 16, blkU1TabActiveLen nG k ≤ ∑ k : Fin 16, blkU1TabActiveLen 4 k :=
    Finset.sum_le_sum fun k _ => by
      unfold blkU1TabActiveLen
      split_ifs <;> omega
  have h4 : ∑ k : Fin 16, blkU1TabActiveLen 4 k = 127736 := by
    unfold blkU1TabActiveLen
    rw [Fin.sum_univ_eq_sum_range (fun k =>
      if k < 2 then 256 else if k = 2 then 4 * 4096 else supW ((Exec.Block.DefW16.subW c0).getD (k - 3) 0)) 16,
      finset_sum_range_eq_list_sum]
    exact sum_blkU1TabActiveLen_4
  omega

/-- Active table predicate matching `SC_TAB`'s pad gates (`gateTabU1`):
`idx < 256` on U8 (`0`) and EXP (`1`), `idx < nG * 4096` on ACT (`2`), and
`idx < supW (subW c0)[k - 3]` on range sub-planes `3..15`. -/
def tabActiveU1 (nG : ℕ) (j : TbIxU1) : Prop :=
  Exec.msbIndex 14 j.2 < blkU1TabActiveLen nG j.1

instance instDecidablePredTabActiveU1 (nG : ℕ) : DecidablePred (tabActiveU1 nG) := fun j => by
  unfold tabActiveU1; infer_instance

/-- Canonical target `(k, msbBits 14 idx) : TbIxU1` for any range family width
`w ∈ {8, 3, 4, 5, 6, 7, 12, 13, 15, 16}` and value `v < 2^w`. -/
def rangeTargetU1 (w : ℕ) (v : ℕ) : TbIxU1 :=
  match w with
  | 8  => (⟨0, by norm_num⟩, Exec.msbBits 14 v)
  | 3  => (⟨3, by norm_num⟩, Exec.msbBits 14 v)
  | 4  => (⟨4, by norm_num⟩, Exec.msbBits 14 v)
  | 5  => (⟨5, by norm_num⟩, Exec.msbBits 14 v)
  | 6  => (⟨6, by norm_num⟩, Exec.msbBits 14 v)
  | 7  => (⟨7, by norm_num⟩, Exec.msbBits 14 v)
  | 12 => (⟨8, by norm_num⟩, Exec.msbBits 14 v)
  | 13 => (⟨9, by norm_num⟩, Exec.msbBits 14 v)
  | 15 => let s := (v / 16384) % 2; (⟨10 + s, by omega⟩, Exec.msbBits 14 (v % 16384))
  | 16 => let s := (v / 16384) % 4; (⟨12 + s, by omega⟩, Exec.msbBits 14 (v % 16384))
  | _  => (⟨0, by norm_num⟩, Exec.msbBits 14 0)

private theorem mem_famsLogUpW16U1_cases {w : ℕ} (hw : (tagW w, w) ∈ famsLogUpW16U1) :
    w = 8 ∨ w = 3 ∨ w = 4 ∨ w = 5 ∨ w = 6 ∨ w = 7 ∨ w = 12 ∨ w = 13 ∨ w = 15 ∨ w = 16 := by
  have hm : w = 8 ∨ w ∈ ZK60.RunShape.ShieldU1.widthsShieldW16U1 :=
    (ZK60.Exec.Slot.Build.Lay.mem_famsOf _ w).mp hw
  simp only [ZK60.RunShape.ShieldU1.widthsShieldW16U1, List.mem_cons, List.not_mem_nil, or_false] at hm
  exact hm

private theorem tabTupEU1_range_hit (exp : ℤ → ℤ) (act : ℕ → ℤ → ℤ) (nG : ℕ)
    (k : Fin 16) (hk3 : 3 ≤ k.val) (w s idx v : ℕ)
    (hw : (Exec.Block.DefW16.subW c0).getD (k.val - 3) 0 = w)
    (hs : (tabSubS c0).getD (k.val - 3) 0 = s)
    (hidx : idx < supW w) (hv : s * 2 ^ 14 + idx = v) :
    tabActiveU1 nG (k, Exec.msbBits 14 idx)
      ∧ tabTupEU1 exp act nG k (Exec.msbIndex 14 (Exec.msbBits 14 idx))
          = ⟨(v : GF), ((tagW w : ℕ) : GF), 0, 0⟩ := by
  have h14 : idx < 2 ^ 14 := lt_of_lt_of_le hidx (Nat.min_le_right _ _)
  have hmsb : Exec.msbIndex 14 (Exec.msbBits 14 idx) = idx := Exec.msbIndex_msbBits 14 idx h14
  refine ⟨?_, ?_⟩
  · unfold tabActiveU1 blkU1TabActiveLen; dsimp only
    rw [ite_eq_right (by omega), ite_eq_right (by omega), hw, hmsb]
    exact hidx
  · unfold tabTupEU1
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      hw, hs, hmsb, Nat.mod_eq_of_lt hidx, hv]

/-- Every range value `(w, v)` with `(tagW w, w) ∈ famsLogUpW16U1` and `v < 2^w` hits an active
entry of `SC_TAB` via `rangeTargetU1 w v`, whose `tabTupEU1` equals `⟨(v : GF), tagW w, 0, 0⟩`. -/
theorem rangeTargetU1_spec (exp : ℤ → ℤ) (act : ℕ → ℤ → ℤ) (nG : ℕ)
    (w : ℕ) (hw : (tagW w, w) ∈ famsLogUpW16U1) (v : ℕ) (hv : v < 2 ^ w) :
    tabActiveU1 nG (rangeTargetU1 w v)
      ∧ tabTupEU1 exp act nG (rangeTargetU1 w v).1 (Exec.msbIndex 14 (rangeTargetU1 w v).2)
          = ⟨(v : GF), ((tagW w : ℕ) : GF), 0, 0⟩ := by
  rcases mem_famsLogUpW16U1_cases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hidx : Exec.msbIndex 14 (Exec.msbBits 14 v) = v := Exec.msbIndex_msbBits 14 v (by omega)
    have hr8 : rangeTargetU1 8 v = (⟨0, by norm_num⟩, Exec.msbBits 14 v) := rfl
    rw [hr8]
    refine ⟨by unfold tabActiveU1 blkU1TabActiveLen; dsimp only; rw [ite_eq_left (by norm_num : 0 < 2), hidx]; omega, ?_⟩
    unfold tabTupEU1; dsimp only
    rw [ite_eq_left rfl, hidx, Nat.mod_eq_of_lt (by omega)]
  · exact tabTupEU1_range_hit exp act nG ⟨3, by norm_num⟩ (by norm_num) 3 0 v v
      (by rw [subW_c0_eq]; rfl) (by rw [tabSubS_c0_eq]; rfl) (by unfold supW; omega) (by omega)
  · exact tabTupEU1_range_hit exp act nG ⟨4, by norm_num⟩ (by norm_num) 4 0 v v
      (by rw [subW_c0_eq]; rfl) (by rw [tabSubS_c0_eq]; rfl) (by unfold supW; omega) (by omega)
  · exact tabTupEU1_range_hit exp act nG ⟨5, by norm_num⟩ (by norm_num) 5 0 v v
      (by rw [subW_c0_eq]; rfl) (by rw [tabSubS_c0_eq]; rfl) (by unfold supW; omega) (by omega)
  · exact tabTupEU1_range_hit exp act nG ⟨6, by norm_num⟩ (by norm_num) 6 0 v v
      (by rw [subW_c0_eq]; rfl) (by rw [tabSubS_c0_eq]; rfl) (by unfold supW; omega) (by omega)
  · exact tabTupEU1_range_hit exp act nG ⟨7, by norm_num⟩ (by norm_num) 7 0 v v
      (by rw [subW_c0_eq]; rfl) (by rw [tabSubS_c0_eq]; rfl) (by unfold supW; omega) (by omega)
  · exact tabTupEU1_range_hit exp act nG ⟨8, by norm_num⟩ (by norm_num) 12 0 v v
      (by rw [subW_c0_eq]; rfl) (by rw [tabSubS_c0_eq]; rfl) (by unfold supW; omega) (by omega)
  · exact tabTupEU1_range_hit exp act nG ⟨9, by norm_num⟩ (by norm_num) 13 0 v v
      (by rw [subW_c0_eq]; rfl) (by rw [tabSubS_c0_eq]; rfl) (by unfold supW; omega) (by omega)
  · have hmod : v % 16384 < supW 15 := by unfold supW; omega
    have hcases : v / 16384 = 0 ∨ v / 16384 = 1 := by omega
    rcases hcases with hs | hs
    · rw [show rangeTargetU1 15 v = (⟨10, by norm_num⟩, Exec.msbBits 14 (v % 16384)) from
        Prod.ext (Fin.ext (by show 10 + (v / 16384) % 2 = 10; omega)) rfl]
      exact tabTupEU1_range_hit exp act nG ⟨10, by norm_num⟩ (by norm_num) 15 0 (v % 16384) v
        (by rw [subW_c0_eq]; rfl) (by rw [tabSubS_c0_eq]; rfl) hmod (by omega)
    · rw [show rangeTargetU1 15 v = (⟨11, by norm_num⟩, Exec.msbBits 14 (v % 16384)) from
        Prod.ext (Fin.ext (by show 10 + (v / 16384) % 2 = 11; omega)) rfl]
      exact tabTupEU1_range_hit exp act nG ⟨11, by norm_num⟩ (by norm_num) 15 1 (v % 16384) v
        (by rw [subW_c0_eq]; rfl) (by rw [tabSubS_c0_eq]; rfl) hmod (by omega)
  · have hmod : v % 16384 < supW 16 := by unfold supW; omega
    have hcases : v / 16384 = 0 ∨ v / 16384 = 1 ∨ v / 16384 = 2 ∨ v / 16384 = 3 := by omega
    rcases hcases with hs | hs | hs | hs
    · rw [show rangeTargetU1 16 v = (⟨12, by norm_num⟩, Exec.msbBits 14 (v % 16384)) from
        Prod.ext (Fin.ext (by show 12 + (v / 16384) % 4 = 12; omega)) rfl]
      exact tabTupEU1_range_hit exp act nG ⟨12, by norm_num⟩ (by norm_num) 16 0 (v % 16384) v
        (by rw [subW_c0_eq]; rfl) (by rw [tabSubS_c0_eq]; rfl) hmod (by omega)
    · rw [show rangeTargetU1 16 v = (⟨13, by norm_num⟩, Exec.msbBits 14 (v % 16384)) from
        Prod.ext (Fin.ext (by show 12 + (v / 16384) % 4 = 13; omega)) rfl]
      exact tabTupEU1_range_hit exp act nG ⟨13, by norm_num⟩ (by norm_num) 16 1 (v % 16384) v
        (by rw [subW_c0_eq]; rfl) (by rw [tabSubS_c0_eq]; rfl) hmod (by omega)
    · rw [show rangeTargetU1 16 v = (⟨14, by norm_num⟩, Exec.msbBits 14 (v % 16384)) from
        Prod.ext (Fin.ext (by show 12 + (v / 16384) % 4 = 14; omega)) rfl]
      exact tabTupEU1_range_hit exp act nG ⟨14, by norm_num⟩ (by norm_num) 16 2 (v % 16384) v
        (by rw [subW_c0_eq]; rfl) (by rw [tabSubS_c0_eq]; rfl) hmod (by omega)
    · rw [show rangeTargetU1 16 v = (⟨15, by norm_num⟩, Exec.msbBits 14 (v % 16384)) from
        Prod.ext (Fin.ext (by show 12 + (v / 16384) % 4 = 15; omega)) rfl]
      exact tabTupEU1_range_hit exp act nG ⟨15, by norm_num⟩ (by norm_num) 16 3 (v % 16384) v
        (by rw [subW_c0_eq]; rfl) (by rw [tabSubS_c0_eq]; rfl) hmod (by omega)

/-! ### Per-domain lookup validity and canonical active target `blkU1LkTarget` -/

private theorem lookupsN_c0_L :
    Exec.Block.DefW16.lookupsN c0 .L = [⟨[(6, 1)], 0, 8⟩, ⟨[(7, 1)], 0, 8⟩] := rfl

private theorem lookupsN_c0_D :
    Exec.Block.DefW16.lookupsN c0 .D =
      [⟨[(8, 1)], 32768, 16⟩, ⟨[(9, 1)], 32768, 16⟩,
       ⟨[(10, 1)], 0, 16⟩, ⟨[(11, 1)], 0, 8⟩, ⟨[(12, 1)], 0, 16⟩, ⟨[(13, 1)], 0, 8⟩,
       ⟨[(14, 1)], 32768, 16⟩, ⟨[(15, 1)], 0, 16⟩, ⟨[(16, 1)], 0, 5⟩,
       ⟨[(17, 1)], 32768, 16⟩, ⟨[(18, 1)], 32768, 16⟩,
       ⟨[(19, 1)], 0, 16⟩, ⟨[(20, 1)], 0, 8⟩, ⟨[(21, 1)], 0, 16⟩, ⟨[(22, 1)], 0, 8⟩,
       ⟨[(23, 1)], 32768, 16⟩, ⟨[(24, 1)], 0, 16⟩, ⟨[(25, 1)], 0, 6⟩,
       ⟨[(26, 1)], 32768, 16⟩] := rfl

private theorem lookupsN_c0_Q :
    Exec.Block.DefW16.lookupsN c0 .Q =
      [⟨[(27, 1)], 32768, 16⟩, ⟨[(28, 1)], 0, 15⟩,
       ⟨[(29, 1)], 32768, 16⟩, ⟨[(30, 1)], 0, 7⟩,
       ⟨[(31, 1)], 32768, 16⟩, ⟨[(32, 1)], 0, 12⟩] := rfl

private theorem lookupsN_c0_Kv :
    Exec.Block.DefW16.lookupsN c0 .Kv =
      [⟨[(33, 1)], 32768, 16⟩, ⟨[(34, 1)], 0, 15⟩,
       ⟨[(35, 1)], 32768, 16⟩, ⟨[(36, 1)], 0, 16⟩,
       ⟨[(37, 1)], 32768, 16⟩, ⟨[(38, 1)], 0, 7⟩] := rfl

private theorem lookupsN_c0_S :
    Exec.Block.DefW16.lookupsN c0 .S =
      [⟨[(39, 1)], 127, 8⟩, ⟨[(39, -1)], 127, 8⟩,
       ⟨[(40, 1)], 0, 16⟩, ⟨[(41, 1)], 0, 3⟩,
       ⟨[(44, 1)], 0, 13⟩, ⟨[(45, 1)], 0, 16⟩, ⟨[(46, 1)], 0, 16⟩] := rfl

private theorem lookupsN_c0_F :
    Exec.Block.DefW16.lookupsN c0 .F =
      [⟨[(48, 1)], 0, 16⟩, ⟨[(49, 1)], 0, 4⟩,
       ⟨[(51, 1)], 32768, 16⟩, ⟨[(52, 1)], 0, 12⟩,
       ⟨[(53, 1), (54, -65536)], 0, 16⟩, ⟨[(54, 1)], 128, 8⟩,
       ⟨[(55, 1)], 0, 16⟩] := rfl

private theorem lookupsN_c0_D_pad_ok :
    ∀ l ∈ Exec.Block.DefW16.lookupsN c0 .D,
      (tagW l.tag, l.tag) ∈ famsLogUpW16U1 ∧ l.tag ≤ 16 ∧ 0 ≤ l.cst ∧ l.cst < (2 : ℤ) ^ l.tag := by
  decide +kernel

private theorem lookupsN_c0_F_pad_ok :
    ∀ l ∈ Exec.Block.DefW16.lookupsN c0 .F,
      (tagW l.tag, l.tag) ∈ famsLogUpW16U1 ∧ l.tag ≤ 16 ∧ 0 ≤ l.cst ∧ l.cst < (2 : ℤ) ^ l.tag := by
  decide +kernel

private theorem forall_mem_nil {α : Type} {P : α → Prop} : (∀ x ∈ ([] : List α), P x) ↔ True :=
  ⟨fun _ => trivial, fun _ _ h => by cases h⟩

private theorem forall_mem_cons {α : Type} {P : α → Prop} {a : α} {l : List α} :
    (∀ x ∈ a :: l, P x) ↔ P a ∧ ∀ x ∈ l, P x :=
  ⟨fun h => ⟨h a List.mem_cons_self, fun x hx => h x (List.mem_cons_of_mem _ hx)⟩,
   fun ⟨ha, hl⟩ x hx => (List.mem_cons.mp hx).elim (fun h => h ▸ ha) (hl x)⟩

private theorem ok_one {Ly : ShieldLayer} {Pb : BlockPublic (shieldShape Ly)} {xIn xOut : shieldS0.Pos → ℤ}
    {w : BlkU1Witness Ly Pb xIn xOut} {d : LkDomU1} {q : ℕ} {cst : ℤ} {tag : ℕ} {b : Fin d.log → Bool}
    {v : GF} (hv : blkU1DomPlane w q d b + (cst : GF) = v)
    (hm : (tagW tag, tag) ∈ famsLogUpW16U1) (hle : tag ≤ 16)
    (h : CodeTable famsLogUpW16U1 Pb.exp Pb.act Ly.nG (rangeQuery (tagW tag) v)) :
    (tagW tag, tag) ∈ famsLogUpW16U1 ∧ InRange tag (blkU1LkValGF w d ⟨[(q, 1)], cst, tag⟩ b) ∧ tag ≤ 16 := by
  refine ⟨hm, ?_, hle⟩
  unfold blkU1LkValGF
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_one, one_mul]
  rw [hv]
  exact (codeTable_range_iff famsOK_shieldU1 Pb.exp Pb.act Ly.nG hm v).mp h

private theorem ok_plain {Ly : ShieldLayer} {Pb : BlockPublic (shieldShape Ly)} {xIn xOut : shieldS0.Pos → ℤ}
    {w : BlkU1Witness Ly Pb xIn xOut} {d : LkDomU1} {q : ℕ} {tag : ℕ} {b : Fin d.log → Bool}
    {v : GF} (hv : blkU1DomPlane w q d b = v)
    (hm : (tagW tag, tag) ∈ famsLogUpW16U1) (hle : tag ≤ 16)
    (h : CodeTable famsLogUpW16U1 Pb.exp Pb.act Ly.nG (rangeQuery (tagW tag) v)) :
    (tagW tag, tag) ∈ famsLogUpW16U1 ∧ InRange tag (blkU1LkValGF w d ⟨[(q, 1)], 0, tag⟩ b) ∧ tag ≤ 16 :=
  ok_one (by rw [hv, Int.cast_zero, add_zero]) hm hle h

private theorem ok_word {Ly : ShieldLayer} {Pb : BlockPublic (shieldShape Ly)} {xIn xOut : shieldS0.Pos → ℤ}
    {w : BlkU1Witness Ly Pb xIn xOut} {d : LkDomU1} {q : ℕ} {b : Fin d.log → Bool}
    {v : GF} (hv : blkU1DomPlane w q d b = v)
    (h : CodeTable famsLogUpW16U1 Pb.exp Pb.act Ly.nG (rangeQuery (tagW 16) (v + 32768))) :
    (tagW 16, 16) ∈ famsLogUpW16U1 ∧ InRange 16 (blkU1LkValGF w d ⟨[(q, 1)], 32768, 16⟩ b) ∧ 16 ≤ 16 :=
  ok_one (by rw [hv, Int.cast_ofNat]) mem_famsU1_16 le_rfl h

private theorem ok_pad {Ly : ShieldLayer} {Pb : BlockPublic (shieldShape Ly)} {xIn xOut : shieldS0.Pos → ℤ}
    {w : BlkU1Witness Ly Pb xIn xOut} {d : LkDomU1} {b : Fin d.log → Bool}
    (hpad : ∀ q, blkU1DomPlane w q d b = 0)
    (l : LkW) (hm : (tagW l.tag, l.tag) ∈ famsLogUpW16U1) (hle : l.tag ≤ 16)
    (h0 : 0 ≤ l.cst) (h1 : l.cst < (2 : ℤ) ^ l.tag) :
    (tagW l.tag, l.tag) ∈ famsLogUpW16U1 ∧ InRange l.tag (blkU1LkValGF w d l b) ∧ l.tag ≤ 16 := by
  refine ⟨hm, ?_, hle⟩
  unfold blkU1LkValGF
  have hz : (l.terms.map fun t => (t.2 : GF) * blkU1DomPlane w t.1 d b).sum = 0 := by
    induction l.terms with
    | nil => rfl
    | cons t ts ih => simp only [List.map_cons, List.sum_cons, hpad t.1, mul_zero, zero_add, ih]
  rw [hz, zero_add]
  exact ⟨l.cst, h0, h1, rfl⟩

private theorem remLk_two_mem {exp : ℤ → ℤ} {act : ℕ → ℤ → ℤ} {nG : ℕ}
    {b k : ℕ} (hb : ¬ b ≤ 16) (hk : b - 16 = k) {lo hi : GF}
    (h : ∀ q ∈ remLk b lo hi, CodeTable famsLogUpW16U1 exp act nG q) :
    CodeTable famsLogUpW16U1 exp act nG (rangeQuery (tagW 16) lo)
      ∧ CodeTable famsLogUpW16U1 exp act nG (rangeQuery (tagW k) hi) := by
  unfold remLk at h
  rw [ite_eq_right hb, hk] at h
  exact ⟨h _ (by simp), h _ (by simp)⟩

private theorem remLk_one_mem {exp : ℤ → ℤ} {act : ℕ → ℤ → ℤ} {nG : ℕ}
    {b k : ℕ} (hb : b ≤ 16) (hk : b = k) {lo hi : GF}
    (h : ∀ q ∈ remLk b lo hi, CodeTable famsLogUpW16U1 exp act nG q) :
    CodeTable famsLogUpW16U1 exp act nG (rangeQuery (tagW k) lo) := by
  unfold remLk at h
  rw [ite_eq_left hb, hk] at h
  exact h _ (by simp)

private theorem blkU1Lk_inRange_D {Ly : ShieldLayer} {Pb : BlockPublic (shieldShape Ly)}
    {xIn xOut : shieldS0.Pos → ℤ} (w : BlkU1Witness Ly Pb xIn xOut) (b : Fin 19 → Bool) :
    ∀ l ∈ Exec.Block.DefW16.lookupsN c0 .D,
      (tagW l.tag, l.tag) ∈ famsLogUpW16U1 ∧ InRange l.tag (blkU1LkValGF w .D l b) ∧ l.tag ≤ 16 := by
  by_cases h : Exec.msbIndex 12 (splitD c0 b).2 < 3072
  · rw [lookupsN_c0_D]
    have hP := precR_shieldU1 Ly w.hLy
    have hsao : (shieldShape Ly).sao = 21 := hP.sao
    have hsdown : (shieldShape Ly).sdown = 22 := hP.sdown
    let p : shieldS0.Pos := (blkTokInv (splitD c0 b).1, ⟨Exec.msbIndex 12 (splitD c0 b).2, h⟩)
    have hx : splitD c0 b = (shdP_bitLay Ly).dPos p :=
      Prod.ext (emb_blkTokInv Ly _).symm (Exec.msbBits_msbIndex 12 _).symm
    obtain ⟨hnr, hns, hmr, hms, hrao, hrd⟩ := w.hLook.dR p
    obtain ⟨hnr0, hnr1⟩ := remLk_two_mem (by norm_num) rfl hnr
    obtain ⟨hns0, hns1⟩ := remLk_two_mem (by norm_num) rfl hns
    obtain ⟨hmr0, hmr1⟩ := remLk_two_mem (by norm_num) rfl hmr
    obtain ⟨hms0, hms1⟩ := remLk_two_mem (by norm_num) rfl hms
    obtain ⟨hrao0, hrao1⟩ := remLk_two_mem (by omega) (show (shieldShape Ly).sao - 16 = 5 by omega) hrao
    obtain ⟨hrd0, hrd1⟩ := remLk_two_mem (by omega) (show (shieldShape Ly).sdown - 16 = 6 by omega) hrd
    simp only [forall_mem_cons, forall_mem_nil, and_true]
    exact ⟨
      ok_word (congrArg w.E.X hx) (w.hLook.dW p _ (List.Mem.head _)),
      ok_word (congrArg w.E.Y hx) (w.hLook.dW p _ (List.Mem.tail _ (List.Mem.head _))),
      ok_plain (congrArg w.E.nr.lo hx) mem_famsU1_16 le_rfl hnr0,
      ok_plain (congrArg w.E.nr.hi hx) mem_famsU1_8 (by norm_num) hnr1,
      ok_plain (congrArg w.E.ns.lo hx) mem_famsU1_16 le_rfl hns0,
      ok_plain (congrArg w.E.ns.hi hx) mem_famsU1_8 (by norm_num) hns1,
      ok_word (congrArg w.E.AO hx) (w.hLook.dW p _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))),
      ok_plain (congrArg w.E.rao.lo hx) mem_famsU1_16 le_rfl hrao0,
      ok_plain (congrArg w.E.rao.hi hx) mem_famsU1_5 (by norm_num) hrao1,
      ok_word (congrArg w.E.X1 hx) (w.hLook.dW p _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))),
      ok_word (congrArg w.E.YM hx) (w.hLook.dW p _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))),
      ok_plain (congrArg w.E.mr.lo hx) mem_famsU1_16 le_rfl hmr0,
      ok_plain (congrArg w.E.mr.hi hx) mem_famsU1_8 (by norm_num) hmr1,
      ok_plain (congrArg w.E.ms.lo hx) mem_famsU1_16 le_rfl hms0,
      ok_plain (congrArg w.E.ms.hi hx) mem_famsU1_8 (by norm_num) hms1,
      ok_word (congrArg w.E.Z hx) (w.hLook.dW p _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))),
      ok_plain (congrArg w.E.rd.lo hx) mem_famsU1_16 le_rfl hrd0,
      ok_plain (congrArg w.E.rd.hi hx) mem_famsU1_6 (by norm_num) hrd1,
      ok_word (congrArg w.E.X2 hx) (w.hLook.dW p _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))⟩
  · intro l hl
    obtain ⟨hm, hle, h0, h1⟩ := lookupsN_c0_D_pad_ok l hl
    exact ok_pad (fun q => blkU1DomPlane_pad_D w q b h) l hm hle h0 h1

private theorem blkU1Lk_inRange_Q {Ly : ShieldLayer} {Pb : BlockPublic (shieldShape Ly)}
    {xIn xOut : shieldS0.Pos → ℤ} (w : BlkU1Witness Ly Pb xIn xOut) (b : Fin 19 → Bool) :
    ∀ l ∈ Exec.Block.DefW16.lookupsN c0 .Q,
      (tagW l.tag, l.tag) ∈ famsLogUpW16U1 ∧ InRange l.tag (blkU1LkValGF w .Q l b) ∧ l.tag ≤ 16 := by
  rw [lookupsN_c0_Q]
  have hP := precR_shieldU1 Ly w.hLy
  have hsq : (shieldShape Ly).sq = 15 := hP.sq
  have hspv : (shieldShape Ly).spv = 12 := hP.spv
  let p := qPt Ly (splitQ c0 b)
  have hx : splitQ c0 b = (shdP_bitLay Ly).qPos p := (qPos_qPt Ly _).symm
  obtain ⟨hrq, hrqr, hro⟩ := w.hLook.qR p
  simp only [forall_mem_cons, forall_mem_nil, and_true]
  exact ⟨
    ok_word (congrArg w.E.Q hx) (w.hLook.qW p _ (List.Mem.head _)),
    ok_plain (congrArg w.E.rq.lo hx) mem_famsU1_15 (by norm_num) (remLk_one_mem (by omega) hsq hrq),
    ok_word (congrArg w.E.QR hx) (w.hLook.qW p _ (List.Mem.tail _ (List.Mem.head _))),
    ok_plain (congrArg w.E.rqr.lo hx) mem_famsU1_7 (by norm_num) (remLk_one_mem (by norm_num) rfl hrqr),
    ok_word (congrArg w.E.O hx) (w.hLook.qW p _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))),
    ok_plain (congrArg w.E.ro.lo hx) mem_famsU1_12 (by norm_num) (remLk_one_mem (by omega) hspv hro)⟩

private theorem blkU1Lk_inRange_Kv {Ly : ShieldLayer} {Pb : BlockPublic (shieldShape Ly)}
    {xIn xOut : shieldS0.Pos → ℤ} (w : BlkU1Witness Ly Pb xIn xOut) (b : Fin 17 → Bool) :
    ∀ l ∈ Exec.Block.DefW16.lookupsN c0 .Kv,
      (tagW l.tag, l.tag) ∈ famsLogUpW16U1 ∧ InRange l.tag (blkU1LkValGF w .Kv l b) ∧ l.tag ≤ 16 := by
  rw [lookupsN_c0_Kv]
  have hP := precR_shieldU1 Ly w.hLy
  have hsk : (shieldShape Ly).sk = 15 := hP.sk
  have hsv : (shieldShape Ly).sv = 16 := hP.sv
  let p := kPt Ly (splitK c0 b)
  have hx : splitK c0 b = (shdP_bitLay Ly).kPos p := (kPos_kPt Ly _).symm
  obtain ⟨hrk, hrv, hrkr⟩ := w.hLook.kR p
  simp only [forall_mem_cons, forall_mem_nil, and_true]
  exact ⟨
    ok_word (congrArg w.E.K hx) (w.hLook.kW p _ (List.Mem.head _)),
    ok_plain (congrArg w.E.rk.lo hx) mem_famsU1_15 (by norm_num) (remLk_one_mem (by omega) hsk hrk),
    ok_word (congrArg w.E.V hx) (w.hLook.kW p _ (List.Mem.tail _ (List.Mem.head _))),
    ok_plain (congrArg w.E.rv.lo hx) mem_famsU1_16 le_rfl (remLk_one_mem (by omega) hsv hrv),
    ok_word (congrArg w.E.KR hx) (w.hLook.kW p _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))),
    ok_plain (congrArg w.E.rkr.lo hx) mem_famsU1_7 (by norm_num) (remLk_one_mem (by norm_num) rfl hrkr)⟩

private theorem blkU1Lk_inRange_S {Ly : ShieldLayer} {Pb : BlockPublic (shieldShape Ly)}
    {xIn xOut : shieldS0.Pos → ℤ} (w : BlkU1Witness Ly Pb xIn xOut) (b : Fin 19 → Bool) :
    ∀ l ∈ Exec.Block.DefW16.lookupsN c0 .S,
      (tagW l.tag, l.tag) ∈ famsLogUpW16U1 ∧ InRange l.tag (blkU1LkValGF w .S l b) ∧ l.tag ≤ 16 := by
  rw [lookupsN_c0_S]
  have hP := precR_shieldU1 Ly w.hLy
  have hss : (shieldShape Ly).ss = 19 := hP.ss
  have hfp : (shieldShape Ly).fp = 12 := hP.fp
  have hwrho : (shieldShape Ly).wrho = 16 := hP.wrho
  let p := sPt Ly (splitS c0 b)
  have hx : splitS c0 b = (shdP_bitLay Ly).sPos p := (sPos_sPt Ly _).symm
  obtain ⟨hrs, hpp, hsr, hsg⟩ := w.hLook.sR p
  obtain ⟨hrs0, hrs1⟩ := remLk_two_mem (by omega) (show (shieldShape Ly).ss - 16 = 3 by omega) hrs
  have hpp' : CodeTable famsLogUpW16U1 Pb.exp Pb.act Ly.nG (rangeQuery (tagW 13) (w.E.PP ((shdP_bitLay Ly).sPos p))) := by
    rw [show (13 : ℕ) = (shieldShape Ly).fp + 1 by omega]; exact hpp
  simp only [forall_mem_cons, forall_mem_nil, and_true]
  refine ⟨?_, ?_,
    ok_plain (congrArg w.E.rs.lo hx) mem_famsU1_16 le_rfl hrs0,
    ok_plain (congrArg w.E.rs.hi hx) mem_famsU1_3 (by norm_num) hrs1,
    ok_plain (congrArg w.E.PP hx) mem_famsU1_13 (by norm_num) hpp',
    ok_plain (congrArg w.E.sr.lo hx) mem_famsU1_16 le_rfl (remLk_one_mem (by omega) hwrho hsr),
    ok_plain (congrArg w.E.sg.lo hx) mem_famsU1_16 le_rfl (remLk_one_mem (by omega) hwrho hsg)⟩
  · refine ⟨mem_famsU1_8, ?_, by norm_num⟩
    unfold blkU1LkValGF
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_one, one_mul, Int.cast_ofNat]
    change InRange 8 (w.E.S8 (splitS c0 b) + 127)
    rw [hx]
    exact (codeTable_range_iff famsOK_shieldU1 _ _ _ mem_famsU1_8 _).mp (w.hLook.sB p).1
  · refine ⟨mem_famsU1_8, ?_, by norm_num⟩
    unfold blkU1LkValGF
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_neg, Int.cast_one,
      neg_one_mul, Int.cast_ofNat]
    change InRange 8 (-w.E.S8 (splitS c0 b) + 127)
    rw [hx]
    exact (codeTable_range_iff famsOK_shieldU1 _ _ _ mem_famsU1_8 _).mp (w.hLook.sB p).2

private theorem blkU1Lk_inRange_F {Ly : ShieldLayer} {Pb : BlockPublic (shieldShape Ly)}
    {xIn xOut : shieldS0.Pos → ℤ} (w : BlkU1Witness Ly Pb xIn xOut) (b : Fin 21 → Bool) :
    ∀ l ∈ Exec.Block.DefW16.lookupsN c0 .F,
      (tagW l.tag, l.tag) ∈ famsLogUpW16U1 ∧ InRange l.tag (blkU1LkValGF w .F l b) ∧ l.tag ≤ 16 := by
  by_cases h : Exec.msbIndex 14 (splitF c0 b).2 < 9216
  · rw [lookupsN_c0_F]
    have hP := precR_shieldU1 Ly w.hLy
    have hsgate : (shieldShape Ly).sgate = 20 := hP.sgate
    have hsup : (shieldShape Ly).sup = 12 := hP.sup
    have hsprod : (shieldShape Ly).sprod = 16 := hP.sprod
    let p : (shieldShape Ly).Tok × (shieldShape Ly).Hid :=
      (blkTokInv (splitF c0 b).1, ⟨Exec.msbIndex 14 (splitF c0 b).2, h⟩)
    have hx : splitF c0 b = (shdP_bitLay Ly).fPos p :=
      Prod.ext (emb_blkTokInv Ly _).symm (Exec.msbBits_msbIndex 14 _).symm
    obtain ⟨hrg, hU, hru, hHlo, hHtop, hrh⟩ := w.hLook.fR p
    obtain ⟨hrg0, hrg1⟩ := remLk_two_mem (by omega) (show (shieldShape Ly).sgate - 16 = 4 by omega) hrg
    simp only [forall_mem_cons, forall_mem_nil, and_true]
    refine ⟨
      ok_plain (congrArg w.E.rg.lo hx) mem_famsU1_16 le_rfl hrg0,
      ok_plain (congrArg w.E.rg.hi hx) mem_famsU1_4 (by norm_num) hrg1,
      ok_word (congrArg w.E.U hx) hU,
      ok_plain (congrArg w.E.ru.lo hx) mem_famsU1_12 (by norm_num) (remLk_one_mem (by omega) hsup hru),
      ?_,
      ok_one (by rw [show blkU1DomPlane w 54 .F b = w.E.Htop (splitF c0 b) from rfl, hx, Int.cast_ofNat])
        mem_famsU1_8 (by norm_num) hHtop,
      ok_plain (congrArg w.E.rh.lo hx) mem_famsU1_16 le_rfl (remLk_one_mem (by omega) hsprod hrh)⟩
    · refine ⟨mem_famsU1_16, ?_, le_rfl⟩
      unfold blkU1LkValGF
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_one, one_mul,
        Int.cast_neg, Int.cast_ofNat, Int.cast_zero]
      have heq : blkU1DomPlane w 53 .F b + -(65536 : GF) * blkU1DomPlane w 54 .F b
          = w.E.H ((shdP_bitLay Ly).fPos p) - 2 ^ 16 * w.E.Htop ((shdP_bitLay Ly).fPos p) := by
        change w.E.H (splitF c0 b) + -(65536 : GF) * w.E.Htop (splitF c0 b) = _
        have h65 : (65536 : GF) = 2 ^ 16 := by norm_num
        rw [hx, h65]; ring
      rw [heq]
      exact (codeTable_range_iff famsOK_shieldU1 _ _ _ mem_famsU1_16 _).mp hHlo
  · intro l hl
    obtain ⟨hm, hle, h0, h1⟩ := lookupsN_c0_F_pad_ok l hl
    exact ok_pad (fun q => blkU1DomPlane_pad_F w q b h) l hm hle h0 h1

private theorem blkU1LkAtGF_inRange {Ly : ShieldLayer} {Pb : BlockPublic (shieldShape Ly)}
    {xIn xOut : shieldS0.Pos → ℤ} (w : BlkU1Witness Ly Pb xIn xOut)
    (d : LkDomU1) (i : ℕ) (hi : i < (Exec.Block.DefW16.lookupsN c0 d.dom).length)
    (b : Fin d.log → Bool) :
    let lk := (Exec.Block.DefW16.lookupsN c0 d.dom).getD i ⟨[], 0, 0⟩
    (tagW lk.tag, lk.tag) ∈ famsLogUpW16U1
      ∧ InRange lk.tag (blkU1LkAtGF w d i b).x
      ∧ lk.tag ≤ 16 := by
  have hmem : (Exec.Block.DefW16.lookupsN c0 d.dom).getD i ⟨[], 0, 0⟩
      ∈ Exec.Block.DefW16.lookupsN c0 d.dom := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    exact List.getElem_mem hi
  cases d with
  | L =>
    rw [show LkDomU1.L.dom = .L from rfl, lookupsN_c0_L] at hmem
    have hall : ∀ l ∈ [⟨[(6, 1)], 0, 8⟩, ⟨[(7, 1)], 0, 8⟩],
        (tagW l.tag, l.tag) ∈ famsLogUpW16U1 ∧ InRange l.tag (blkU1LkValGF w .L l b) ∧ l.tag ≤ 16 := by
      simp only [forall_mem_cons, forall_mem_nil, and_true]
      exact ⟨⟨mem_famsU1_8, by unfold blkU1LkValGF; simp [blkU1DomPlane]; exact w.hLimbA_byte b, by norm_num⟩,
             ⟨mem_famsU1_8, by unfold blkU1LkValGF; simp [blkU1DomPlane]; exact w.hLimbM_byte b, by norm_num⟩⟩
    exact hall _ hmem
  | D => exact blkU1Lk_inRange_D w b _ hmem
  | Q => exact blkU1Lk_inRange_Q w b _ hmem
  | Kv => exact blkU1Lk_inRange_Kv w b _ hmem
  | S => exact blkU1Lk_inRange_S w b _ hmem
  | F => exact blkU1Lk_inRange_F w b _ hmem

/-- Canonical active table index `(k, msbBits 14 idx) : TbIxU1` hit by each W16U1 lookup `l : BlkU1LkIx`. -/
def blkU1LkTarget {Ly : ShieldLayer} {Pb : BlockPublic (shieldShape Ly)} {xIn xOut : shieldS0.Pos → ℤ}
    (w : BlkU1Witness Ly Pb xIn xOut) : BlkU1LkIx → TbIxU1
  | .inl ⟨.D, b⟩ =>
      rangeTargetU1 ((Exec.Block.DefW16.lookupsN c0 .D).getD 18 ⟨[], 0, 0⟩).tag (blkU1LkAtGF w .D 18 b).x.val
  | .inl ⟨.S, b⟩ =>
      rangeTargetU1 ((Exec.Block.DefW16.lookupsN c0 .S).getD 6 ⟨[], 0, 0⟩).tag (blkU1LkAtGF w .S 6 b).x.val
  | .inl ⟨.F, b⟩ =>
      rangeTargetU1 ((Exec.Block.DefW16.lookupsN c0 .F).getD 6 ⟨[], 0, 0⟩).tag (blkU1LkAtGF w .F 6 b).x.val
  | .inl ⟨.Exp, b⟩ => (⟨1, by norm_num⟩, Exec.msbBits 14 (blkU1ExpTupGF w b).x.val)
  | .inl ⟨.Act, b⟩ =>
      (⟨2, by norm_num⟩, Exec.msbBits 14 ((blkU1ActTupGF w b).z.val * 4096 + (blkU1ActTupGF w b).x.val))
  | .inr (.inl ⟨d, j, b⟩) =>
      rangeTargetU1 ((Exec.Block.DefW16.lookupsN c0 d.dom).getD (2 * j.val) ⟨[], 0, 0⟩).tag
        (blkU1LkAtGF w d (2 * j.val) b).x.val
  | .inr (.inr ⟨d, j, b⟩) =>
      rangeTargetU1 ((Exec.Block.DefW16.lookupsN c0 d.dom).getD (2 * j.val + 1) ⟨[], 0, 0⟩).tag
        (blkU1LkAtGF w d (2 * j.val + 1) b).x.val

private theorem blkU1LkAtGF_hit {Ly : ShieldLayer} {Pb : BlockPublic (shieldShape Ly)}
    {xIn xOut : shieldS0.Pos → ℤ} (w : BlkU1Witness Ly Pb xIn xOut)
    (d : LkDomU1) (i : ℕ) (hi : i < (Exec.Block.DefW16.lookupsN c0 d.dom).length)
    (b : Fin d.log → Bool) :
    let lk := (Exec.Block.DefW16.lookupsN c0 d.dom).getD i ⟨[], 0, 0⟩
    let tgt := rangeTargetU1 lk.tag (blkU1LkAtGF w d i b).x.val
    tabActiveU1 Ly.nG tgt
      ∧ blkU1LkAtGF w d i b = tabTupU1 Pb Ly.nG tgt.1 (Exec.msbIndex 14 tgt.2) := by
  obtain ⟨hm, hrange, hle⟩ := blkU1LkAtGF_inRange w d i hi b
  set lk := (Exec.Block.DefW16.lookupsN c0 d.dom).getD i ⟨[], 0, 0⟩
  have hv : (blkU1LkAtGF w d i b).x.val < 2 ^ lk.tag :=
    val_lt_of_inRange (by omega) hrange
  obtain ⟨hact, htup⟩ := rangeTargetU1_spec Pb.exp Pb.act Ly.nG lk.tag hm (blkU1LkAtGF w d i b).x.val hv
  refine ⟨hact, ?_⟩
  show blkU1LkAtGF w d i b = tabTupEU1 Pb.exp Pb.act Ly.nG _ _
  rw [htup, ZMod.natCast_zmod_val]
  exact Tup.ext' rfl rfl rfl rfl

private theorem tup_x_mk {α : Type} (x t y z : α) : (Tup.mk x t y z).x = x := rfl
private theorem tup_tag_mk {α : Type} (x t y z : α) : (Tup.mk x t y z).tag = t := rfl
private theorem tup_y_mk {α : Type} (x t y z : α) : (Tup.mk x t y z).y = y := rfl
private theorem tup_z_mk {α : Type} (x t y z : α) : (Tup.mk x t y z).z = z := rfl

private theorem blkU1LkTarget_spec_exp {Ly : ShieldLayer} {Pb : BlockPublic (shieldShape Ly)}
    {xIn xOut : shieldS0.Pos → ℤ} (w : BlkU1Witness Ly Pb xIn xOut) (b : Fin 19 → Bool) :
    tabActiveU1 Ly.nG (⟨1, by norm_num⟩, Exec.msbBits 14 (blkU1ExpTupGF w b).x.val)
      ∧ blkU1ExpTupGF w b = tabTupU1 Pb Ly.nG 1
          (Exec.msbIndex 14 (Exec.msbBits 14 (blkU1ExpTupGF w b).x.val)) := by
  let p := sPt Ly (splitS c0 b)
  have hs : splitS c0 b = (shdP_bitLay Ly).sPos p := (sPos_sPt Ly _).symm
  have hexp : ExpTable Pb.exp (blkU1ExpTupGF w b) := by
    unfold blkU1ExpTupGF; rw [hs]
    exact (codeTable_exp_iff famsOK_shieldU1 Pb.exp Pb.act Ly.nG _ _).mp (w.hLook.sExp p)
  obtain ⟨i, hi0, hi1, hx, hy⟩ := (expQuery_iff Pb.exp _ _).mp hexp
  have hx' : (blkU1ExpTupGF w b).x = (i : GF) := hx
  have hy' : (blkU1ExpTupGF w b).y = (Pb.exp i : GF) := hy
  set n := i.toNat
  have hnZ : (n : ℤ) = i := Int.toNat_of_nonneg hi0
  have hn256 : n < 256 := by omega
  have hxv : (blkU1ExpTupGF w b).x.val = n := by
    rw [hx', ← hnZ, Int.cast_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by unfold gP; omega)]
  have hidx : Exec.msbIndex 14 (Exec.msbBits 14 (blkU1ExpTupGF w b).x.val) = n := by
    rw [hxv]; exact Exec.msbIndex_msbBits 14 n (by omega)
  refine ⟨by unfold tabActiveU1 blkU1TabActiveLen; dsimp only; rw [ite_eq_left (by norm_num : 1 < 2), hidx]; exact hn256, ?_⟩
  unfold tabTupU1 tabTupEU1
  rw [ite_eq_right (by norm_num), ite_eq_left rfl, hidx, Nat.mod_eq_of_lt hn256]
  exact Tup.ext' (by rw [hx', ← hnZ, Int.cast_natCast]) rfl (by rw [hy', hnZ]) rfl

private theorem blkU1LkTarget_spec_act {Ly : ShieldLayer} {Pb : BlockPublic (shieldShape Ly)}
    {xIn xOut : shieldS0.Pos → ℤ} (w : BlkU1Witness Ly Pb xIn xOut)
    (hnGle : Ly.nG ≤ 4) (hnGge : 1 ≤ Ly.nG) (b : Fin 21 → Bool) :
    tabActiveU1 Ly.nG (⟨2, by norm_num⟩, Exec.msbBits 14 ((blkU1ActTupGF w b).z.val * 4096 + (blkU1ActTupGF w b).x.val))
      ∧ blkU1ActTupGF w b = tabTupU1 Pb Ly.nG 2
          (Exec.msbIndex 14 (Exec.msbBits 14 ((blkU1ActTupGF w b).z.val * 4096 + (blkU1ActTupGF w b).x.val))) := by
  suffices h_act : ∀ (u : Tup GF) (f : CtU1 × CfU1),
      u = ⟨w.E.G f + 2048, ((tagAct : ℕ) : GF), w.E.A f, (shdP_w16Pub Ly Pb).grpCol f⟩ →
      tabActiveU1 Ly.nG (⟨2, by norm_num⟩, Exec.msbBits 14 (u.z.val * 4096 + u.x.val))
        ∧ u = tabTupU1 Pb Ly.nG 2
          (Exec.msbIndex 14 (Exec.msbBits 14 (u.z.val * 4096 + u.x.val))) by
    exact h_act (blkU1ActTupGF w b) (splitF c0 b) rfl
  intro u f hu
  have hux0 : u.x = w.E.G f + 2048 := (congrArg Tup.x hu).trans (tup_x_mk _ _ _ _)
  have hutag0 : u.tag = ((tagAct : ℕ) : GF) := (congrArg Tup.tag hu).trans (tup_tag_mk _ _ _ _)
  have huy0 : u.y = w.E.A f := (congrArg Tup.y hu).trans (tup_y_mk _ _ _ _)
  have huz0 : u.z = (shdP_w16Pub Ly Pb).grpCol f := (congrArg Tup.z hu).trans (tup_z_mk _ _ _ _)
  by_cases hf : Exec.msbIndex 14 f.2 < 9216
  · obtain ⟨p, hfp⟩ : ∃ p : (shieldShape Ly).Tok × (shieldShape Ly).Hid, f = (shdP_bitLay Ly).fPos p :=
      ⟨(blkTokInv f.1, ⟨Exec.msbIndex 14 f.2, hf⟩),
        Prod.ext (emb_blkTokInv Ly f.1).symm (Exec.msbBits_msbIndex 14 f.2).symm⟩
    have hact : ActTable Pb.act Ly.nG (actQuery (w.E.G f) (w.E.A f) (Pb.grpF p.2)) := by
      rw [hfp]; exact (codeTable_act_iff famsOK_shieldU1 Pb.exp Pb.act Ly.nG _ _ _).mp (w.hLook.fAct p)
    have hgrpLt : Pb.grpF p.2 < Ly.nG := w.hPb.grpF p.2
    obtain ⟨gi, hgi0, hgi1, hg, ha⟩ := (actQuery_iff Pb.act Ly.nG (by unfold gP; omega) _ _ _ hgrpLt).mp hact
    set m := (gi + 2048).toNat
    have hmZ : (m : ℤ) = gi + 2048 := Int.toNat_of_nonneg (by omega)
    have hm4096 : m < 4096 := by omega
    have hux : u.x = (m : GF) := by
      rw [hux0, hg, ← Int.cast_natCast (R := GF) m, hmZ, Int.cast_add, Int.cast_ofNat]
    have huxv : u.x.val = m := by rw [hux, ZMod.val_natCast, Nat.mod_eq_of_lt (by unfold gP; omega)]
    have huz : u.z = (Pb.grpF p.2 : GF) := by
      rw [huz0, hfp]; exact (shdP_w16Pub Ly Pb).grpCol_emb p
    have huzv : u.z.val = Pb.grpF p.2 := by rw [huz, ZMod.val_natCast, Nat.mod_eq_of_lt (by unfold gP; omega)]
    have hflatLt : Pb.grpF p.2 * 4096 + m < Ly.nG * 4096 :=
      lt_of_lt_of_le (Nat.add_lt_add_left hm4096 _)
        (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right 4096 hgrpLt)
    have hidx : Exec.msbIndex 14 (Exec.msbBits 14 (u.z.val * 4096 + u.x.val)) = Pb.grpF p.2 * 4096 + m := by
      rw [huzv, huxv]; exact Exec.msbIndex_msbBits 14 _ (lt_of_lt_of_le hflatLt (by omega))
    refine ⟨by unfold tabActiveU1 blkU1TabActiveLen; dsimp only; rw [ite_eq_right (by norm_num : ¬ 2 < 2), ite_eq_left rfl, hidx]; exact hflatLt, ?_⟩
    unfold tabTupU1 tabTupEU1
    rw [ite_eq_right (by norm_num), ite_eq_right (by norm_num), ite_eq_left rfl, hidx, ite_eq_left hflatLt,
      show (Pb.grpF p.2 * 4096 + m) / 4096 = Pb.grpF p.2 by omega,
      show (Pb.grpF p.2 * 4096 + m) % 4096 = m by omega]
    exact Tup.ext' hux hutag0 (by rw [huy0, ha, hmZ]) huz
  · have hG0 : w.E.G f = 0 := w.hPadF.G f.1 f.2 hf
    have hA0 : w.E.A f = 0 := w.hPadF.A f.1 f.2 hf
    have hgr0 : (shdP_w16Pub Ly Pb).grpCol f = 0 := shdP_w16Pub_grpCol_pad Ly Pb f hf
    have hux : u.x = ((2048 : ℕ) : GF) := by rw [hux0, hG0, zero_add, Nat.cast_ofNat]
    have huxv : u.x.val = 2048 := by rw [hux, ZMod.val_natCast, Nat.mod_eq_of_lt (by unfold gP; omega)]
    have huz : u.z = ((0 : ℕ) : GF) := by rw [huz0, Nat.cast_zero]; exact hgr0
    have huzv : u.z.val = 0 := by rw [huz, Nat.cast_zero]; exact ZMod.val_zero
    have hidx : Exec.msbIndex 14 (Exec.msbBits 14 (u.z.val * 4096 + u.x.val)) = 2048 := by
      rw [huzv, huxv, zero_mul, zero_add]; exact Exec.msbIndex_msbBits 14 2048 (by norm_num)
    refine ⟨by unfold tabActiveU1 blkU1TabActiveLen; dsimp only; rw [ite_eq_right (by norm_num : ¬ 2 < 2), ite_eq_left rfl, hidx]; omega, ?_⟩
    unfold tabTupU1 tabTupEU1
    rw [ite_eq_right (by norm_num), ite_eq_right (by norm_num), ite_eq_left rfl, hidx,
      ite_eq_left (by omega : 2048 < Ly.nG * 4096),
      show 2048 / 4096 = 0 by norm_num, show 2048 % 4096 = 2048 by norm_num]
    exact Tup.ext' hux hutag0 (by rw [huy0, hA0, show ((2048 : ℕ) : ℤ) = 2048 by norm_num, w.hAct0, Int.cast_zero]) huz

/-- **Every W16U1 lookup targets an active entry of `SC_TAB` (`tabActiveU1`), and equals that entry's `tabTupU1`.** -/
theorem blkU1LkTarget_spec {Ly : ShieldLayer} {Pb : BlockPublic (shieldShape Ly)}
    {xIn xOut : shieldS0.Pos → ℤ} (w : BlkU1Witness Ly Pb xIn xOut) (l : BlkU1LkIx) :
    tabActiveU1 Ly.nG (blkU1LkTarget w l)
      ∧ blkU1LkTup w l = tabTupU1 Pb Ly.nG (blkU1LkTarget w l).1 (Exec.msbIndex 14 (blkU1LkTarget w l).2) := by
  obtain ⟨-, -, -, -, -, -, hnG3, hnG4⟩ := shieldExportU1_uniform Ly w.hLy
  rcases l with ⟨s, b⟩ | ⟨d, j, b⟩ | ⟨d, j, b⟩
  · cases s with
    | D => exact blkU1LkAtGF_hit w .D 18 (by rw [lkDomU1_len .D]; decide) b
    | S => exact blkU1LkAtGF_hit w .S 6 (by rw [lkDomU1_len .S]; decide) b
    | F => exact blkU1LkAtGF_hit w .F 6 (by rw [lkDomU1_len .F]; decide) b
    | Exp => exact blkU1LkTarget_spec_exp w b
    | Act => exact blkU1LkTarget_spec_act w hnG4 (by omega) b
  · exact blkU1LkAtGF_hit w d (2 * j.val) (by rw [lkDomU1_len d]; have := j.isLt; omega) b
  · exact blkU1LkAtGF_hit w d (2 * j.val + 1) (by rw [lkDomU1_len d]; have := j.isLt; omega) b

theorem blkU1LkTarget_active {Ly : ShieldLayer} {Pb : BlockPublic (shieldShape Ly)}
    {xIn xOut : shieldS0.Pos → ℤ} (w : BlkU1Witness Ly Pb xIn xOut) (l : BlkU1LkIx) :
    tabActiveU1 Ly.nG (blkU1LkTarget w l) := (blkU1LkTarget_spec w l).1

theorem blkU1LkTup_eq_tabTupU1 {Ly : ShieldLayer} {Pb : BlockPublic (shieldShape Ly)}
    {xIn xOut : shieldS0.Pos → ℤ} (w : BlkU1Witness Ly Pb xIn xOut) (l : BlkU1LkIx) :
    blkU1LkTup w l = tabTupU1 Pb Ly.nG (blkU1LkTarget w l).1 (Exec.msbIndex 14 (blkU1LkTarget w l).2) :=
  (blkU1LkTarget_spec w l).2

theorem blkU1LkTup_eq_TU1 {Ly : ShieldLayer} {Pb : BlockPublic (shieldShape Ly)}
    {xIn xOut : shieldS0.Pos → ℤ} (w : BlkU1Witness Ly Pb xIn xOut) (l : BlkU1LkIx) :
    tupK (K := shdP_K) (blkU1LkTup w l) = TU1 (K := shdP_K) Pb Ly.nG (blkU1LkTarget w l) :=
  congrArg tupK (blkU1LkTup_eq_tabTupU1 w l)

/-! ### Multiplicities (`blkU1Mult`, `blkU1MultTab`), `< gP` bounds, and Fiberwise LogUp Sums -/

/-- Exact LogUp multiplicity of table entry `j : TbIxU1` across all `34,897,920` W16U1 lookups. -/
noncomputable def blkU1Mult {Ly : ShieldLayer} {Pb : BlockPublic (shieldShape Ly)}
    {xIn xOut : shieldS0.Pos → ℤ} (w : BlkU1Witness Ly Pb xIn xOut) (j : TbIxU1) : ℕ :=
  (Finset.univ.filter (fun l : BlkU1LkIx => blkU1LkTarget w l = j)).card

/-- Per-column table multiplicity plane `k : Fin 16`, `idx : Fin 16384`. -/
noncomputable def blkU1MultTab {Ly : ShieldLayer} {Pb : BlockPublic (shieldShape Ly)}
    {xIn xOut : shieldS0.Pos → ℤ} (w : BlkU1Witness Ly Pb xIn xOut) (k : Fin 16) (idx : Fin 16384) : ℕ :=
  blkU1Mult w (k, Exec.msbBits 14 idx.val)

theorem blkU1Mult_eq_zero_of_not_active {Ly : ShieldLayer} {Pb : BlockPublic (shieldShape Ly)}
    {xIn xOut : shieldS0.Pos → ℤ} (w : BlkU1Witness Ly Pb xIn xOut) (j : TbIxU1) (hj : ¬ tabActiveU1 Ly.nG j) :
    blkU1Mult w j = 0 :=
  Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun l _ hEq => hj (hEq ▸ blkU1LkTarget_active w l))

theorem blkU1MultTab_pad {Ly : ShieldLayer} {Pb : BlockPublic (shieldShape Ly)}
    {xIn xOut : shieldS0.Pos → ℤ} (w : BlkU1Witness Ly Pb xIn xOut) (k : Fin 16) (idx : Fin 16384)
    (h : ¬ idx.val < blkU1TabActiveLen Ly.nG k) :
    blkU1MultTab w k idx = 0 :=
  blkU1Mult_eq_zero_of_not_active w (k, Exec.msbBits 14 idx.val) (by
    unfold tabActiveU1; dsimp only
    rw [Exec.msbIndex_msbBits 14 idx.val idx.isLt]; exact h)

/-- Every multiplicity count is strictly below `gP` (via `hN_u1`: `34,897,920 < gP`). -/
theorem blkU1Mult_lt_gP {Ly : ShieldLayer} {Pb : BlockPublic (shieldShape Ly)}
    {xIn xOut : shieldS0.Pos → ℤ} (w : BlkU1Witness Ly Pb xIn xOut) (j : TbIxU1) :
    blkU1Mult w j < gP := by
  have hle : blkU1Mult w j ≤ Fintype.card BlkU1LkIx :=
    (Finset.card_filter_le _ _).trans_eq Finset.card_univ
  have h1 : Fintype.card BlkU1LkIx = Fintype.card SgIxU1 + Fintype.card (PrIxU1 ⊕ PrIxU1) :=
    @Fintype.card_sum SgIxU1 (PrIxU1 ⊕ PrIxU1) _ _
  have h2 : Fintype.card (PrIxU1 ⊕ PrIxU1) = Fintype.card PrIxU1 + Fintype.card PrIxU1 :=
    @Fintype.card_sum PrIxU1 PrIxU1 _ _
  have h3 : Fintype.card BlkU1LkIx = 5767168 + 2 * 14565376 := by
    rw [h1, h2, card_sgIxU1, card_prIxU1]
  have hN := hN_u1 (K := shdP_K)
  rw [ZK60.Exec.ringChar_eq_gP, card_sgIxU1, card_prIxU1] at hN
  exact lt_of_le_of_lt (h3 ▸ hle) hN

theorem blkU1MultTab_lt_gP {Ly : ShieldLayer} {Pb : BlockPublic (shieldShape Ly)}
    {xIn xOut : shieldS0.Pos → ℤ} (w : BlkU1Witness Ly Pb xIn xOut) (k : Fin 16) (idx : Fin 16384) :
    blkU1MultTab w k idx < gP :=
  blkU1Mult_lt_gP w _

/-- Non-pole propagation: if every active `SC_TAB` entry has `α - fold β γ (TU1 Pb Ly.nG j) ≠ 0`,
then every W16U1 lookup `l : BlkU1LkIx` has `α - fold β γ (tupK (blkU1LkTup w l)) ≠ 0`. -/
theorem blkU1Lk_denom_ne_zero {Ly : ShieldLayer} {Pb : BlockPublic (shieldShape Ly)}
    {xIn xOut : shieldS0.Pos → ℤ} (w : BlkU1Witness Ly Pb xIn xOut) (β γ α : shdP_K)
    (hne : ∀ j : TbIxU1, tabActiveU1 Ly.nG j → α - fold β γ (TU1 Pb Ly.nG j) ≠ 0) (l : BlkU1LkIx) :
    α - fold β γ (tupK (blkU1LkTup w l)) ≠ 0 := by
  rw [blkU1LkTup_eq_TU1 w l]; exact hne (blkU1LkTarget w l) (blkU1LkTarget_active w l)

/-- General fiberwise partition identity across all W16U1 lookups and all `TbIxU1`. -/
theorem blkU1Mult_sum_fiber_all {Ly : ShieldLayer} {Pb : BlockPublic (shieldShape Ly)}
    {xIn xOut : shieldS0.Pos → ℤ} (w : BlkU1Witness Ly Pb xIn xOut) (φ : Tup shdP_K → shdP_K) :
    ∑ l : BlkU1LkIx, φ (tupK (blkU1LkTup w l))
      = ∑ j : TbIxU1, (blkU1Mult w j : shdP_K) * φ (TU1 Pb Ly.nG j) := by
  rw [Finset.sum_congr rfl (fun l _ => congrArg φ (blkU1LkTup_eq_TU1 w l)),
    ← Finset.sum_fiberwise' Finset.univ (blkU1LkTarget w) (fun j => φ (TU1 Pb Ly.nG j))]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Finset.sum_const, nsmul_eq_mul]; rfl

/-- General fiberwise partition identity restricted to active `TbIxU1` entries. -/
theorem blkU1Mult_sum_fiber {Ly : ShieldLayer} {Pb : BlockPublic (shieldShape Ly)}
    {xIn xOut : shieldS0.Pos → ℤ} (w : BlkU1Witness Ly Pb xIn xOut) (φ : Tup shdP_K → shdP_K) :
    ∑ l : BlkU1LkIx, φ (tupK (blkU1LkTup w l))
      = ∑ j ∈ Finset.univ.filter (fun j : TbIxU1 => tabActiveU1 Ly.nG j),
          (blkU1Mult w j : shdP_K) * φ (TU1 Pb Ly.nG j) := by
  have hzero : ∑ j ∈ Finset.univ.filter (fun j : TbIxU1 => ¬ tabActiveU1 Ly.nG j),
      (blkU1Mult w j : shdP_K) * φ (TU1 Pb Ly.nG j) = 0 :=
    Finset.sum_eq_zero fun j hj => by
      rw [blkU1Mult_eq_zero_of_not_active w j (Finset.mem_filter.mp hj).2, Nat.cast_zero, zero_mul]
  rw [blkU1Mult_sum_fiber_all w φ,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : TbIxU1 => tabActiveU1 Ly.nG j), hzero, add_zero]

/-- **Exact LogUp fiberwise sum identity** over `BlkU1LkIx` and active `TbIxU1`. -/
theorem blkU1Mult_logup_sum {Ly : ShieldLayer} {Pb : BlockPublic (shieldShape Ly)}
    {xIn xOut : shieldS0.Pos → ℤ} (w : BlkU1Witness Ly Pb xIn xOut) (β γ α : shdP_K)
    (_hne : ∀ j : TbIxU1, tabActiveU1 Ly.nG j → α - fold β γ (TU1 Pb Ly.nG j) ≠ 0) :
    ∑ l : BlkU1LkIx, (α - fold β γ (tupK (blkU1LkTup w l)))⁻¹
      = ∑ j ∈ Finset.univ.filter (fun j : TbIxU1 => tabActiveU1 Ly.nG j),
          (blkU1Mult w j : shdP_K) * (α - fold β γ (TU1 Pb Ly.nG j))⁻¹ :=
  blkU1Mult_sum_fiber w (fun q => (α - fold β γ q)⁻¹)

/-- **16-table expanded LogUp fiberwise sum identity** in terms of `blkU1MultTab` over `Fin 16 × (Fin 14 → Bool)`. -/
theorem blkU1Mult_logup_sum_16 {Ly : ShieldLayer} {Pb : BlockPublic (shieldShape Ly)}
    {xIn xOut : shieldS0.Pos → ℤ} (w : BlkU1Witness Ly Pb xIn xOut) (β γ α : shdP_K)
    (_hne : ∀ j : TbIxU1, tabActiveU1 Ly.nG j → α - fold β γ (TU1 Pb Ly.nG j) ≠ 0) :
    ∑ l : BlkU1LkIx, (α - fold β γ (tupK (blkU1LkTup w l)))⁻¹
      = ∑ k : Fin 16, ∑ b : Fin 14 → Bool,
          (blkU1MultTab w k ⟨Exec.msbIndex 14 b, Exec.msbIndex_lt 14 b⟩ : shdP_K)
            * (α - fold β γ (TU1 Pb Ly.nG (k, b)))⁻¹ := by
  rw [blkU1Mult_sum_fiber_all w (fun q => (α - fold β γ q)⁻¹), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun b _ => ?_))
  unfold blkU1MultTab; dsimp only
  rw [Exec.msbBits_msbIndex 14 b]

end BlockLogUp

end ZK60.HonestShieldU1
