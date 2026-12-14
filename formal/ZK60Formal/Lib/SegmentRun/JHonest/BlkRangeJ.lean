/-
The block claims' layout facts at J's installed block program (blocks, item 1 of the J8 lane record, session 15): every
`A`/`H` private table of every accepted definition at `progW16 (cfgShieldU1 cnA cnM) ioIn ioOut` has a nonempty slice
list, a log size below `64`, a point of its log size, data slices inside the data words (`2280` / `2516` rows of `2^14`
words) and its reserved pair at an even site row inside the virtual mask rows (`2280 ≤ row`, `row + 2 ≤ 2502`; `H`:
`2516`, `2604`). Proved by evaluation of the program (`decide +kernel` at `(0, 0, 0, 0)`), transported to every layer
and every endpoint row as `AlJ.progW16_al` (the tables do not depend on `(cnA, cnM)`, the numbering does not read the
endpoint rows for `A`/`H`).

* `privRangeB`, `tabRangeB`, `progRangeB`; **`progW16_range`**; `privRangeE`, **`defineS_range`**, `privRange_spec`.
* `buildClaim_claimAl`: a claim built from an aligned table (`AlJ.privAlE`) at row log `14` with a nonempty slice list
  is `JTowerSound.ClaimW.ClaimAl` (every part aligned, every part keyed as the head);
* `buildClaim_in`: every part of it lies below the reserved pair's second row's end;
* `buildClaim_wf`: every part has a log size below `64`, a point of its log size, canonical point and coefficient.

Non-vacuity: `privRangeB` holds of a one-slice `A` table at site row `2280`; failure control: at site row `2501` (its
pair would cross the virtual rows' end) it fails.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.AlJ
import ZK60Formal.Lib.SegmentRun.JTowerSound.ClaimTab

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JHonest.BlkRangeJ

open ZK60.Exec ZK60.Exec.Block ZK60.Exec.Block.DefW16
open ZK60.Lib.SegmentRun.JRunSoundClosure.AlJ (privAlE ClaimAlJ PartAlJ buildClaim_al)
open ZK60.Lib.SegmentRun.JTowerSound.ClaimW (ClaimAl)
open ZK60.Lib.SegmentRun.JTowerSound.ClaimTab (key_eq claimAl_of)
open private rawSlot_tabs_shieldU1 from ZK60Formal.BlockDefineW16Shield

/-! ## 1. The program check -/

/-- The range check of one table of base `b` rows and pair rows up to `e`. -/
def rangeOk (b e : ℕ) (p : PrivS) : Bool :=
  !p.slices.isEmpty && decide (p.log < 64) && decide (p.coords.length = p.log)
    && p.slices.all (fun s => decide (s.1 + 2 ^ p.log ≤ b * 2 ^ 14))
    && decide (b ≤ p.maskRow ∧ p.maskRow + 2 ≤ e ∧ (p.maskRow - b) % 2 = 0)

/-- An `A` table: base `2280`, pairs up to `2502`; an `H` table: `2516`, `2604`; others unchecked. -/
def privRangeB (p : PrivS) : Bool :=
  if p.cm = Cm.a then rangeOk 2280 2502 p else if p.cm = Cm.h then rangeOk 2516 2604 p else true

def tabRangeB : TabS → Bool
  | .priv p => privRangeB p
  | _ => true

def progRangeB (prog : List SlotS) : Bool := prog.all (fun s => s.tabs.all tabRangeB)

set_option maxRecDepth 16000 in
theorem progRange_zero : progRangeB (progW16 (cfgShieldU1 0 0) 0 0) = true := by
  decide +kernel

theorem privRangeB_setRow (aB hB ioIn ioOut ak hk : ℕ) (p : PrivS) :
    privRangeB (setRow aB hB ioIn ioOut ak hk p) = privRangeB (setRow aB hB 0 0 ak hk p) := by
  obtain ⟨cm, sl, lg, co, mr, er⟩ := p
  cases cm <;> rfl

theorem numTabs_range (aB hB ioIn ioOut : ℕ) : ∀ (ts : List TabS) (ak hk pk : ℕ),
    (numTabs aB hB ioIn ioOut ak hk pk ts).all tabRangeB = (numTabs aB hB 0 0 ak hk pk ts).all tabRangeB
  | [], _, _, _ => rfl
  | .priv p :: ts, ak, hk, pk => by
    show (privRangeB (setRow aB hB ioIn ioOut ak hk p) && (numTabs aB hB ioIn ioOut _ _ pk ts).all tabRangeB)
      = (privRangeB (setRow aB hB 0 0 ak hk p) && (numTabs aB hB 0 0 _ _ pk ts).all tabRangeB)
    rw [privRangeB_setRow, numTabs_range aB hB ioIn ioOut ts]
  | .pub _ :: ts, ak, hk, pk => by
    show (true && (numTabs aB hB ioIn ioOut ak hk (pk + 1) ts).all tabRangeB)
      = (true && (numTabs aB hB 0 0 ak hk (pk + 1) ts).all tabRangeB)
    rw [numTabs_range aB hB ioIn ioOut ts]
  | .eq _ _ :: ts, ak, hk, pk => by
    show (true && (numTabs aB hB ioIn ioOut ak hk pk ts).all tabRangeB)
      = (true && (numTabs aB hB 0 0 ak hk pk ts).all tabRangeB)
    rw [numTabs_range aB hB ioIn ioOut ts]

theorem numProg_range (aB hB ioIn ioOut : ℕ) : ∀ (ss : List SlotS) (ak hk : ℕ),
    progRangeB (numProg aB hB ioIn ioOut ak hk ss) = progRangeB (numProg aB hB 0 0 ak hk ss)
  | [], _, _ => rfl
  | s :: ss, ak, hk => by
    show ((numTabs aB hB ioIn ioOut ak hk 0 s.tabs).all tabRangeB && progRangeB (numProg aB hB ioIn ioOut _ _ ss))
      = ((numTabs aB hB 0 0 ak hk 0 s.tabs).all tabRangeB && progRangeB (numProg aB hB 0 0 _ _ ss))
    rw [numTabs_range, numProg_range aB hB ioIn ioOut ss]

/-- The numbered program's check reads only the raw slots' tables. -/
theorem numProg_tabs (aB hB ioIn ioOut : ℕ) : ∀ (ss₁ ss₂ : List SlotS) (ak hk : ℕ),
    ss₁.map SlotS.tabs = ss₂.map SlotS.tabs →
    progRangeB (numProg aB hB ioIn ioOut ak hk ss₁) = progRangeB (numProg aB hB ioIn ioOut ak hk ss₂)
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | s₁ :: ss₁, s₂ :: ss₂, ak, hk, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    show ((numTabs aB hB ioIn ioOut ak hk 0 s₁.tabs).all tabRangeB
        && progRangeB (numProg aB hB ioIn ioOut (ak + cmCountS .a s₁.tabs) (hk + cmCountS .h s₁.tabs) ss₁))
      = ((numTabs aB hB ioIn ioOut ak hk 0 s₂.tabs).all tabRangeB
        && progRangeB (numProg aB hB ioIn ioOut (ak + cmCountS .a s₂.tabs) (hk + cmCountS .h s₂.tabs) ss₂))
    rw [h.1, numProg_tabs aB hB ioIn ioOut ss₁ ss₂ _ _ h.2]

/-- **J's installed block program passes the range check**, at every layer's `(cnA, cnM)` and every endpoint row. -/
theorem progW16_range (cnA cnM ioIn ioOut : ℕ) : progRangeB (progW16 (cfgShieldU1 cnA cnM) ioIn ioOut) = true := by
  unfold progW16
  rw [numProg_range, (dataRows_shieldU1 cnA cnM).1, (dataRows_shieldU1 cnA cnM).2,
    numProg_tabs _ _ 0 0 _ (rawProg (cfgShieldU1 0 0)) 0 0 (by
      unfold rawProg
      rw [List.map_map, List.map_map]
      exact List.map_congr_left fun s _ => rawSlot_tabs_shieldU1 cnA cnM s)]
  have h := progRange_zero
  unfold progW16 at h
  rwa [(dataRows_shieldU1 0 0).1, (dataRows_shieldU1 0 0).2] at h

/-! ## 2. The definitions' tables -/

def rangeOkE (b e : ℕ) (p : Priv) : Bool :=
  !p.slices.isEmpty && decide (p.log < 64) && decide (p.coords.length = p.log)
    && p.slices.all (fun s => decide (s.1 + 2 ^ p.log ≤ b * 2 ^ 14))
    && decide (b ≤ p.maskRow ∧ p.maskRow + 2 ≤ e ∧ (p.maskRow - b) % 2 = 0)

/-- The evaluated table's check (the same body on `Priv`). -/
def privRangeE (p : Priv) : Bool :=
  if p.cm = Cm.a then rangeOkE 2280 2502 p else if p.cm = Cm.h then rangeOkE 2516 2604 p else true

theorem rangeOkE_eval (ev : Sym → Fp2) (b e : ℕ) (p : PrivS) : rangeOkE b e (p.eval ev) = rangeOk b e p := by
  unfold rangeOkE rangeOk PrivS.eval
  dsimp only
  rw [List.all_map, List.length_map]
  cases p.slices <;> rfl

theorem privRangeE_eval (ev : Sym → Fp2) (p : PrivS) : privRangeE (p.eval ev) = privRangeB p := by
  unfold privRangeE privRangeB
  rw [rangeOkE_eval, rangeOkE_eval]
  rfl

/-- **Every private table of an accepted definition passes the range check**, when the program does. -/
theorem defineS_range {prog : List SlotS} {pubs : PubTabs} {k : ℕ} {hist : Hist} {dr : List Fp2} {df : SlotDef}
    (hp : progRangeB prog = true) (h : defineS prog pubs k hist dr = .ok df) :
    ∀ p : Priv, Tab.priv p ∈ df.tabs → privRangeE p = true := by
  obtain ⟨-, rfl⟩ := defineS_ok h
  intro p hm
  obtain ⟨t, ht, he⟩ := List.mem_map.mp hm
  have hslot : (prog.getD k SlotS.empty).tabs.all tabRangeB = true := by
    rw [List.getD_eq_getElem?_getD]
    cases hk : prog[k]? with
    | none => rfl
    | some s => exact List.all_eq_true.mp hp s (List.mem_of_getElem? hk)
  have htt := List.all_eq_true.mp hslot t ht
  cases t with
  | eq _ _ => cases he
  | pub _ => cases he
  | priv q =>
    cases he
    rw [privRangeE_eval]
    exact htt

/-- What the check gives of an `A` / `H` table of base `b`, pairs up to `e`. -/
structure RangeSpec (b e : ℕ) (p : Priv) : Prop where
  ne : p.slices ≠ []
  log64 : p.log < 64
  coords : p.coords.length = p.log
  slices : ∀ s ∈ p.slices, s.1 + 2 ^ p.log ≤ b * 2 ^ 14
  rowLo : b ≤ p.maskRow
  rowHi : p.maskRow + 2 ≤ e
  even : (p.maskRow - b) % 2 = 0

theorem rangeOkE_spec (b e : ℕ) (p : Priv) (h : rangeOkE b e p = true) : RangeSpec b e p := by
  unfold rangeOkE at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, decide_eq_true_eq,
    List.all_eq_true] at h
  obtain ⟨⟨⟨⟨hne, h64⟩, hco⟩, hsl⟩, hlo, hhi, hev⟩ := h
  exact ⟨hne, h64, hco, hsl, hlo, hhi, hev⟩

theorem privRange_a (p : Priv) (h : privRangeE p = true) (hcm : p.cm = Cm.a) : RangeSpec 2280 2502 p := by
  unfold privRangeE at h
  rw [ite_eq_left hcm] at h
  exact rangeOkE_spec _ _ p h

theorem privRange_h (p : Priv) (h : privRangeE p = true) (hcm : p.cm = Cm.h) : RangeSpec 2516 2604 p := by
  unfold privRangeE at h
  rw [ite_eq_right (by rw [hcm]; decide), ite_eq_left hcm] at h
  exact rangeOkE_spec _ _ p h

/-! ## 3. The built claims -/

section Built

variable (P : BlockParams) (p : Priv) (point : List Fp2) (cd cm v : Fp2)

theorem mem_buildClaim (q : Block.ZPart) (hq : q ∈ (buildClaim P p point cd cm v).parts) :
    (∃ s ∈ p.slices, q = ⟨s.1, p.log, s.2.mul cd, point⟩) ∨
      (∃ k : ℕ, k < 2 ∧ q = ⟨(p.maskRow + k) * 2 ^ rowLog P p.cm + privC0 P p, min p.log (rowLog P p.cm),
        if k = 0 then cm.mul Fp2.one else cm.mul fp2U, point.drop (p.log - min p.log (rowLog P p.cm))⟩) := by
  rw [buildClaim_parts] at hq
  simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with ⟨s, hs, rfl⟩ | rfl | rfl
  · exact Or.inl ⟨s, hs, rfl⟩
  · exact Or.inr ⟨0, by norm_num, by simp⟩
  · exact Or.inr ⟨1, by norm_num, by simp⟩

/-- **A built claim of an aligned table at row log `14` is `ClaimAl`.** -/
theorem buildClaim_claimAl (R : ℕ) (hcm : p.cm = Cm.a ∨ p.cm = Cm.h) (hlog : P.logCols = 14)
    (hal : privAlE p = true) (hne : p.slices ≠ []) :
    ClaimAl R 14 (toZClaim (buildClaim P p point cd cm v)) := by
  have hrl : rowLog P p.cm = 14 := by
    rcases hcm with h | h <;> rw [h] <;> exact hlog
  have hJ := buildClaim_al P p point cd cm v hcm hlog hal
  obtain ⟨s0, ss, hs⟩ := List.exists_cons_of_ne_nil hne
  let h0 : Block.ZPart := ⟨s0.1, p.log, s0.2.mul cd, point⟩
  have hhead : (buildClaim P p point cd cm v).parts.head? = some h0 := by
    rw [buildClaim_parts, hs]
    rfl
  obtain ⟨rest, hrest⟩ : ∃ rest, (buildClaim P p point cd cm v).parts = h0 :: rest := by
    rw [buildClaim_parts, hs]
    exact ⟨_, rfl⟩
  refine claimAl_of R 14 _ (toZPart h0) (rest.map toZPart) (by
    show (buildClaim P p point cd cm v).parts.map toZPart = _
    rw [hrest]
    rfl) ?_
  intro q hq
  obtain ⟨q0, hq0, rfl⟩ := List.mem_map.mp hq
  obtain ⟨hpa, hcol⟩ := hJ q0 hq0
  refine ⟨hpa, key_eq (toZPart q0) (toZPart h0) R 14 ?_ ?_⟩
  · intro hw
    change 14 ≤ p.log at hw
    rcases mem_buildClaim P p point cd cm v q0 hq0 with ⟨s, -, rfl⟩ | ⟨k, -, rfl⟩
    · exact ⟨hw, rfl⟩
    · show 14 ≤ min p.log (rowLog P p.cm) ∧
        (point.drop (p.log - min p.log (rowLog P p.cm))).drop (min p.log (rowLog P p.cm) - 14)
          = point.drop (p.log - 14)
      rw [hrl, Nat.min_eq_right hw, Nat.sub_self, List.drop_zero]
      exact ⟨le_rfl, rfl⟩
  · intro hn
    change p.log < 14 at hn
    have hc := hcol
    rcases mem_buildClaim P p point cd cm v q0 hq0 with ⟨s, -, rfl⟩ | ⟨k, -, rfl⟩
    · exact ⟨rfl, rfl, hc hn h0 hhead⟩
    · have hmin : min p.log (rowLog P p.cm) = p.log := by rw [hrl]; exact Nat.min_eq_left (Nat.le_of_lt hn)
      refine ⟨hmin, ?_, ?_⟩
      · show point.drop (p.log - min p.log (rowLog P p.cm)) = point
        rw [hmin, Nat.sub_self, List.drop_zero]
      · exact hc (by show min p.log (rowLog P p.cm) < 14; rw [hmin]; exact hn) h0 hhead

/-- **Every part of a built claim of a ranged table lies below its pair's second row's end.** -/
theorem buildClaim_in (b e : ℕ) (hb : b ≤ e) (hcm : p.cm = Cm.a ∨ p.cm = Cm.h) (hlog : P.logCols = 14)
    (hal : privAlE p = true) (hr : RangeSpec b e p) :
    ∀ q ∈ (buildClaim P p point cd cm v).parts, q.offset + 2 ^ q.logSize ≤ e * 2 ^ 14 := by
  have hrl : rowLog P p.cm = 14 := by
    rcases hcm with h | h <;> rw [h] <;> exact hlog
  have hJ := buildClaim_al P p point cd cm v hcm hlog hal
  intro q hq
  have hpa := (hJ q hq).1
  rcases mem_buildClaim P p point cd cm v q hq with ⟨s, hs, rfl⟩ | ⟨k, hk, rfl⟩
  · exact (hr.slices s hs).trans (Nat.mul_le_mul_right _ hb)
  · obtain ⟨hw, hn⟩ := hpa
    simp only [hrl] at hw hn ⊢
    have hc0 : privC0 P p < 2 ^ 14 := by
      unfold privC0
      rw [hrl]
      split_ifs
      · exact Nat.mod_lt _ (by norm_num)
      · norm_num
    have hlt : (p.maskRow + k) * 2 ^ 14 + privC0 P p + 2 ^ min p.log 14 ≤ (p.maskRow + k + 1) * 2 ^ 14 := by
      by_cases h14 : 14 ≤ p.log
      · rw [Nat.min_eq_right h14] at hw ⊢
        have h0 := hw le_rfl
        rw [show (2 : ℕ) ^ 14 = 16384 from rfl] at h0 hc0 ⊢
        omega
      · have hm : min p.log 14 < 14 := by omega
        have h1 := hn hm
        rw [show (2 : ℕ) ^ 14 = 16384 from rfl] at h1 hc0 ⊢
        omega
    have hrow : p.maskRow + k + 1 ≤ e := by have := hr.rowHi; omega
    exact hlt.trans (Nat.mul_le_mul_right _ hrow)

/-- **Every part of a built claim is well formed**: log size below `64`, a point of its log size, canonical point
and coefficient. -/
theorem buildClaim_wf (h64 : p.log < 64) (hpl : point.length = p.log) (hpc : ∀ a ∈ point, a.Canon) :
    ∀ q ∈ (buildClaim P p point cd cm v).parts,
      q.logSize < 64 ∧ q.point.length = q.logSize ∧ (∀ a ∈ q.point, a.Canon) ∧ q.coef.Canon := by
  intro q hq
  rcases mem_buildClaim P p point cd cm v q hq with ⟨s, -, rfl⟩ | ⟨k, -, rfl⟩
  · exact ⟨h64, hpl, hpc, Fp2.canon_mul _ _⟩
  · refine ⟨lt_of_le_of_lt (Nat.min_le_left _ _) h64, ?_, fun a ha => hpc a (List.mem_of_mem_drop ha), ?_⟩
    · show (point.drop (p.log - min p.log (rowLog P p.cm))).length = min p.log (rowLog P p.cm)
      rw [List.length_drop, hpl]
      omega
    · split_ifs <;> exact Fp2.canon_mul _ _

end Built

/-! ## Non-vacuity -/

/-- A one-slice `A` table of log size `14` at offset `0`, its pair at site row `r`. -/
def fxRangePriv (r : ℕ) : PrivS := ⟨Cm.a, [(0, false)], 14, List.replicate 14 (CoordS.rho 0), r, 0⟩

def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := ℕ
  premises r := r = 2280
  honestAccepts r := privRangeB (fxRangePriv r) = true ∧ privRangeB (fxRangePriv 2501) = false

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := ⟨(2280 : ℕ), rfl, by decide, by decide⟩

end ZK60.Lib.SegmentRun.JHonest.BlkRangeJ
