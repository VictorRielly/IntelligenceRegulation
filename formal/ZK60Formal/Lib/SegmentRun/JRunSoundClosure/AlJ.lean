/-
D102 step 7, J7 closure: the tower's claim-alignment premise `hal` (approved with mandatory discharge at J's installed
layout) DISCHARGED: **every part of every claim the tower is handed at J's installed block parameters is aligned to
the rows of `2^14` words**, proved by evaluation of J's installed slot program, not assumed.

The premise (`JTowerSound.LegW.PartAl`): a part at least a row wide (`log ≥ 14`) starts a row
(`offset % 2^14 = 0`); a narrower part (`log < 14`) does not cross a row end (`offset % 2^14 + 2^log ≤ 2^14`) and sits
in its claim's head part's column (`offset % 2^14 = head.offset % 2^14`).

* `PartAlJ N q` (`LegW.PartAl` at `toZPart q`, `partAlJ_legW`), `ClaimAlJ N c` (every part `PartAlJ`, every narrower
  part in the head part's column);
* `privAlB` / `progAlB` (a Bool check of a slot program's private `A`/`H` tables' slices), **`progW16_al`** (J's
  installed program `progW16 (cfgShieldU1 cnA cnM) ioIn ioOut` passes, for EVERY `cnA cnM ioIn ioOut`: by
  `decide +kernel` at `(0, 0)` (`rawProg_al_zero`), the tables not depending on `(cnA, cnM)`
  (`BlockDefineW16Shield`'s `rawSlot_tabs_shieldU1`), the numbering changing only the reserved rows);
* `buildClaim_al` (a claim built from an aligned table at row log `14` is `ClaimAlJ 14`: the reserved pair's parts
  sit at the head's column `c0`, with `min log 14`), `slotClaims_al`, `slotsLoop_al`, `blockSlots_al` (every `A`/`H`
  claim an accepting slot phase leaves is aligned when every definition's tables are);
* `logupSumW16_al` (the LogUp sum claim: 88 parts, each row-aligned with `log ≥ 14`; `decide +kernel`);
* **`jPk_tower_al`**: at J's installed block parameters `jPk … k` (every block `k`), an accepting slot phase's
  `towerClaims` are all `ClaimAlJ 14`; `jPk_tower_legW`: every part of every tower claim, as the legacy weights read
  it (`toZClaim`), is `LegW.PartAl 14`. This IS `hal` at J's installed layout; no premise.

Concrete numbers (the evaluation behind `rawProg_al_zero`): 199 `A`/`H` data parts over
the 23 slots, logs `{7, 12, 14, 17, 19, 21}`, the 18 `log = 7` parts (the limb sub-slices `limb_off`) at columns
`0, 128, …, 1024` of their rows; the LogUp sum claim's 88 parts at column `0` with logs `{14, 17, 19, 21}`. The
code (`layout.rs` `for_shape`: `a_off`/`h_off` are `row * n`; `limb_off(k) = a_off + k * t_pad`, `t_pad = 2^7`;
`argument.rs` `build_claim`: the reserved pair at `(mask_row + k) * n + c0`, `log_size = min(log, log_n)`) agrees.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `ClaimAlJ 14` holds of `buildClaim` of a `log = 7` table at column
`128` (`fxAl_ok`) and FAILS for the same table at column `16380` (crossing the row end: `fxAl_fail`), so the check
is load-bearing.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.JRunInst
import ZK60Formal.ExtractW16Terminal
import ZK60Formal.BlockW16U1Base
import ZK60Formal.B6bFirstExtract
import ZK60Formal.ExecOpeningBlock
import ZK60Formal.Lib.SegmentRun.JTowerSound.LegW
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.AlJ

open ZK60.Exec ZK60.Exec.Block ZK60.Exec.Block.DefW16
open private rawSlot_tabs_shieldU1 from ZK60Formal.BlockDefineW16Shield

/-! ## 1. Alignment -/

/-- **A part aligned to rows of `2^N` words** (the body of `JTowerSound.LegW.PartAl`): at least a row wide, it
starts a row; narrower, it does not cross a row end. -/
def PartAlJ (N : ℕ) (q : Block.ZPart) : Prop :=
  (N ≤ q.logSize → q.offset % 2 ^ N = 0) ∧ (q.logSize < N → q.offset % 2 ^ N + 2 ^ q.logSize ≤ 2 ^ N)

/-- `PartAlJ` IS the tower's `LegW.PartAl` at the legacy view of the part. -/
theorem partAlJ_legW (N : ℕ) (q : Block.ZPart) :
    PartAlJ N q ↔ ZK60.Lib.SegmentRun.JTowerSound.LegW.PartAl N (toZPart q) := Iff.rfl

/-- **A claim aligned to rows of `2^N` words**: every part aligned, and every narrower part in the head part's
column. -/
def ClaimAlJ (N : ℕ) (c : Block.ZClaim) : Prop :=
  ∀ q ∈ c.parts, PartAlJ N q ∧ (q.logSize < N → ∀ h, c.parts.head? = some h → q.offset % 2 ^ N = h.offset % 2 ^ N)

/-! ## 2. The program check -/

/-- One slice of a table of log `lg` with head offset `hd`, at rows of `2^14`. -/
def sliceAlB (lg hd off : ℕ) : Bool :=
  (if 14 ≤ lg then off % 2 ^ 14 == 0 else decide (off % 2 ^ 14 + 2 ^ lg ≤ 2 ^ 14))
    && (decide (14 ≤ lg) || off % 2 ^ 14 == hd % 2 ^ 14)

/-- A private table of a slot program: an `A`/`H` table's slices are aligned (other commitments unchecked). -/
def privAlB (p : PrivS) : Bool :=
  (!(decide (p.cm = Cm.a) || decide (p.cm = Cm.h)))
    || p.slices.all (fun s => sliceAlB p.log (p.slices.headD (0, false)).1 s.1)

def tabAlB : TabS → Bool
  | .priv p => privAlB p
  | _ => true

/-- **A slot program's check**: every private `A`/`H` table of every slot aligned. -/
def progAlB (prog : List SlotS) : Bool := prog.all (fun s => s.tabs.all tabAlB)

theorem rawProg_al_zero : progAlB (rawProg (cfgShieldU1 0 0)) = true := by
  decide +kernel

theorem rawProg_al (cnA cnM : ℕ) : progAlB (rawProg (cfgShieldU1 cnA cnM)) = true := by
  have e : (fun s : SlotS => s.tabs.all tabAlB) ∘ rawSlot (cfgShieldU1 cnA cnM)
      = (fun s : SlotS => s.tabs.all tabAlB) ∘ rawSlot (cfgShieldU1 0 0) := by
    funext s
    show (rawSlot (cfgShieldU1 cnA cnM) s).tabs.all tabAlB = (rawSlot (cfgShieldU1 0 0) s).tabs.all tabAlB
    rw [rawSlot_tabs_shieldU1 cnA cnM s]
  have h0 := rawProg_al_zero
  unfold progAlB rawProg at h0 ⊢
  rw [List.all_map] at h0 ⊢
  rw [e]
  exact h0

theorem privAlB_setRow (aB hB ioIn ioOut ak hk : ℕ) (p : PrivS) :
    privAlB (setRow aB hB ioIn ioOut ak hk p) = privAlB p := rfl

theorem numTabs_al (aB hB ioIn ioOut : ℕ) : ∀ (ts : List TabS) (ak hk pk : ℕ),
    (numTabs aB hB ioIn ioOut ak hk pk ts).all tabAlB = ts.all tabAlB
  | [], _, _, _ => rfl
  | .priv p :: ts, ak, hk, pk => by
    show (privAlB (setRow aB hB ioIn ioOut ak hk p) && (numTabs aB hB ioIn ioOut _ _ pk ts).all tabAlB)
      = (privAlB p && ts.all tabAlB)
    rw [privAlB_setRow, numTabs_al aB hB ioIn ioOut ts]
  | .pub _ :: ts, ak, hk, pk => by
    show (true && (numTabs aB hB ioIn ioOut ak hk (pk + 1) ts).all tabAlB) = (true && ts.all tabAlB)
    rw [numTabs_al aB hB ioIn ioOut ts]
  | .eq _ _ :: ts, ak, hk, pk => by
    show (true && (numTabs aB hB ioIn ioOut ak hk pk ts).all tabAlB) = (true && ts.all tabAlB)
    rw [numTabs_al aB hB ioIn ioOut ts]

theorem numProg_al (aB hB ioIn ioOut : ℕ) : ∀ (ss : List SlotS) (ak hk : ℕ),
    progAlB (numProg aB hB ioIn ioOut ak hk ss) = progAlB ss
  | [], _, _ => rfl
  | s :: ss, ak, hk => by
    show ((numTabs aB hB ioIn ioOut ak hk 0 s.tabs).all tabAlB && progAlB (numProg aB hB ioIn ioOut _ _ ss))
      = (s.tabs.all tabAlB && progAlB ss)
    rw [numTabs_al, numProg_al aB hB ioIn ioOut ss]

/-- **J's installed slot program passes the alignment check**, at every layer's `(cnA, cnM)` and every reserved
endpoint rows. -/
theorem progW16_al (cnA cnM ioIn ioOut : ℕ) : progAlB (progW16 (cfgShieldU1 cnA cnM) ioIn ioOut) = true := by
  unfold progW16
  rw [numProg_al]
  exact rawProg_al cnA cnM

/-! ## 3. From the program to the definitions and the claims -/

/-- The evaluated table's check (the same body on `Priv`). -/
def privAlE (p : Priv) : Bool :=
  (!(decide (p.cm = Cm.a) || decide (p.cm = Cm.h)))
    || p.slices.all (fun s => sliceAlB p.log (p.slices.headD (0, Fp2.zero)).1 s.1)

theorem privAlE_eval (ev : Sym → Fp2) (p : PrivS) : privAlE (p.eval ev) = privAlB p := by
  unfold privAlE privAlB PrivS.eval
  dsimp only
  rw [List.all_map]
  have hh : ((p.slices.map fun s => (s.1, if s.2 then fp2U else Fp2.one)).headD (0, Fp2.zero)).1
      = (p.slices.headD (0, false)).1 := by
    cases p.slices with
    | nil => rfl
    | cons x xs => rfl
  rw [hh]
  rfl

/-- **Every private table of an accepted definition is aligned**, when the program passes. -/
theorem defineS_al {prog : List SlotS} {pubs : PubTabs} {k : ℕ} {hist : Hist} {dr : List Fp2} {df : SlotDef}
    (hp : progAlB prog = true) (h : defineS prog pubs k hist dr = .ok df) :
    ∀ p : Priv, Tab.priv p ∈ df.tabs → privAlE p = true := by
  obtain ⟨-, rfl⟩ := defineS_ok h
  intro p hm
  obtain ⟨t, ht, he⟩ := List.mem_map.mp hm
  have hslot : (prog.getD k SlotS.empty).tabs.all tabAlB = true := by
    rw [List.getD_eq_getElem?_getD]
    cases hk : prog[k]? with
    | none => rfl
    | some s =>
      have hs : s ∈ prog := List.mem_of_getElem? hk
      exact List.all_eq_true.mp hp s hs
  have htt := List.all_eq_true.mp hslot t ht
  cases t with
  | eq _ _ => cases he
  | pub _ => cases he
  | priv q =>
    cases he
    rw [privAlE_eval]
    exact htt

theorem sliceAlB_spec {lg hd off : ℕ} (h : sliceAlB lg hd off = true) :
    (14 ≤ lg → off % 2 ^ 14 = 0) ∧ (lg < 14 → off % 2 ^ 14 + 2 ^ lg ≤ 2 ^ 14 ∧ off % 2 ^ 14 = hd % 2 ^ 14) := by
  unfold sliceAlB at h
  rw [Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  by_cases hl : 14 ≤ lg
  · rw [ite_eq_left hl] at h1
    exact ⟨fun _ => by simpa using h1, fun h' => absurd hl (by omega)⟩
  · rw [ite_eq_right hl] at h1
    have h2' : (off % 2 ^ 14 == hd % 2 ^ 14) = true := by simpa [hl] using h2
    exact ⟨fun h' => absurd h' hl, fun _ => ⟨of_decide_eq_true h1, by simpa using h2'⟩⟩

/-- Every part of a built claim is a data slice (its offset, the table's log) or a reserved-pair part (a row start
plus the head's column `c0`, log `min log rowLog`). -/
theorem buildClaim_mem (P : BlockParams) (p : Priv) (point : List Fp2) (cd cm value : Fp2) (q : Block.ZPart)
    (hq : q ∈ (buildClaim P p point cd cm value).parts) :
    (∃ s ∈ p.slices, q.offset = s.1 ∧ q.logSize = p.log)
      ∨ (∃ r : ℕ, q.offset = r * 2 ^ rowLog P p.cm
          + (if p.log < rowLog P p.cm then (p.slices.headD (0, Fp2.zero)).1 % 2 ^ rowLog P p.cm else 0)
          ∧ q.logSize = min p.log (rowLog P p.cm)) := by
  unfold buildClaim at hq
  simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with ⟨s, hs, rfl⟩ | rfl | rfl
  · exact Or.inl ⟨s, hs, rfl, rfl⟩
  · exact Or.inr ⟨p.maskRow, rfl, rfl⟩
  · exact Or.inr ⟨p.maskRow + 1, rfl, rfl⟩

/-- **A claim built from an aligned `A`/`H` table at row log `14` is aligned.** -/
theorem buildClaim_al (P : BlockParams) (p : Priv) (point : List Fp2) (cd cm value : Fp2)
    (hcm : p.cm = Cm.a ∨ p.cm = Cm.h) (hlog : P.logCols = 14) (hp : privAlE p = true) :
    ClaimAlJ 14 (buildClaim P p point cd cm value) := by
  have hrl : rowLog P p.cm = 14 := by
    rcases hcm with h | h <;> rw [h] <;> exact hlog
  have hall : p.slices.all (fun s => sliceAlB p.log (p.slices.headD (0, Fp2.zero)).1 s.1) = true := by
    unfold privAlE at hp
    have hn : (!(decide (p.cm = Cm.a) || decide (p.cm = Cm.h))) = false := by
      rcases hcm with h | h <;> simp [h]
    rw [hn, Bool.false_or] at hp
    exact hp
  have hsl : ∀ s ∈ p.slices, (14 ≤ p.log → s.1 % 2 ^ 14 = 0)
      ∧ (p.log < 14 → s.1 % 2 ^ 14 + 2 ^ p.log ≤ 2 ^ 14
        ∧ s.1 % 2 ^ 14 = (p.slices.headD (0, Fp2.zero)).1 % 2 ^ 14) :=
    fun s hs => sliceAlB_spec (List.all_eq_true.mp hall s hs)
  have hfit : p.log < 14 → (p.slices.headD (0, Fp2.zero)).1 % 2 ^ 14 + 2 ^ p.log ≤ 2 ^ 14 := by
    intro hl
    cases hc : p.slices with
    | nil =>
      have : 2 ^ p.log ≤ 2 ^ 14 := Nat.pow_le_pow_right (by norm_num) (by omega)
      simpa using this
    | cons x xs =>
      have hx := (hsl x (by rw [hc]; exact List.mem_cons_self)).2 hl
      exact hx.1
  have hpart : ∀ q ∈ (buildClaim P p point cd cm value).parts, PartAlJ 14 q
      ∧ (q.logSize < 14 → p.log < 14 ∧ q.offset % 2 ^ 14 = (p.slices.headD (0, Fp2.zero)).1 % 2 ^ 14) := by
    intro q hq
    unfold PartAlJ
    rcases buildClaim_mem P p point cd cm value q hq with ⟨s, hs, ho, hl⟩ | ⟨r, ho, hl⟩
    · rw [ho, hl]
      exact ⟨⟨fun h => (hsl s hs).1 h, fun h => ((hsl s hs).2 h).1⟩, fun h => ⟨h, ((hsl s hs).2 h).2⟩⟩
    · rw [hrl] at ho hl
      rw [ho, hl]
      by_cases hl14 : p.log < 14
      · rw [ite_eq_left hl14, Nat.min_eq_left (Nat.le_of_lt hl14)]
        have hmod : (r * 2 ^ 14 + (p.slices.headD (0, Fp2.zero)).1 % 2 ^ 14) % 2 ^ 14
            = (p.slices.headD (0, Fp2.zero)).1 % 2 ^ 14 := by
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_mod]
        exact ⟨⟨fun h => absurd h (by omega), fun _ => by rw [hmod]; exact hfit hl14⟩, fun _ => ⟨hl14, hmod⟩⟩
      · rw [ite_eq_right hl14, Nat.min_eq_right (by omega)]
        exact ⟨⟨fun _ => by simp, fun h => absurd h (Nat.lt_irrefl _)⟩, fun h => absurd h (Nat.lt_irrefl _)⟩
  intro q hq
  obtain ⟨hpa, hcol⟩ := hpart q hq
  refine ⟨hpa, fun hl h hh => ?_⟩
  have hhm : h ∈ (buildClaim P p point cd cm value).parts := List.mem_of_mem_head? hh
  obtain ⟨hpl, hq'⟩ := hcol hl
  have hhl : h.logSize < 14 := by
    rcases buildClaim_mem P p point cd cm value h hhm with ⟨s, -, -, hl'⟩ | ⟨r, -, hl'⟩
    · rw [hl']; exact hpl
    · rw [hl', hrl]; omega
  rw [hq', ((hpart h hhm).2 hhl).2]

/-- The `A` and `H` claims of an accumulator are all aligned. -/
def AccAl (cl : Claims4) : Prop := ∀ c ∈ cl.a ++ cl.h, ClaimAlJ 14 c

theorem accAl_push (cl : Claims4) (cm : Cm) (c : Block.ZClaim) (hcl : AccAl cl)
    (hc : (cm = Cm.a ∨ cm = Cm.h) → ClaimAlJ 14 c) : AccAl (cl.push cm c) := by
  intro x hx
  cases cm with
  | a =>
    simp only [Claims4.push, List.mem_append, List.mem_singleton] at hx
    rcases hx with (hx | rfl) | hx
    · exact hcl x (List.mem_append_left _ hx)
    · exact hc (Or.inl rfl)
    · exact hcl x (List.mem_append_right _ hx)
  | h =>
    simp only [Claims4.push, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | (hx | rfl)
    · exact hcl x (List.mem_append_left _ hx)
    · exact hcl x (List.mem_append_right _ hx)
    · exact hc (Or.inr rfl)
  | inp => exact hcl x hx
  | out => exact hcl x hx

theorem slotClaims_al (P : BlockParams) (hlog : P.logCols = 14) (rho es terms : List Fp2) :
    ∀ (ts : List Tab) (k : ℕ) (cl : Claims4), (∀ p : Priv, Tab.priv p ∈ ts → privAlE p = true) → AccAl cl →
      AccAl (slotClaims P rho es terms ts k cl)
  | [], _, _, _, hcl => hcl
  | .priv p :: ts, k, cl, ht, hcl => by
    show AccAl (slotClaims P rho es terms ts (k + 1) _)
    refine slotClaims_al P hlog rho es terms ts (k + 1) _ (fun q hq => ht q (List.mem_cons_of_mem _ hq)) ?_
    exact accAl_push _ _ _ hcl (fun hcm => buildClaim_al P p _ _ _ _ hcm hlog (ht p List.mem_cons_self))
  | .eq _ _ :: ts, k, cl, ht, hcl =>
    slotClaims_al P hlog rho es terms ts k cl (fun q hq => ht q (List.mem_cons_of_mem _ hq)) hcl
  | .pub _ :: ts, k, cl, ht, hcl =>
    slotClaims_al P hlog rho es terms ts k cl (fun q hq => ht q (List.mem_cons_of_mem _ hq)) hcl

section Loop

variable (H : HIn → Dig)

/-- **An accepting slot loop keeps the `A`/`H` claims aligned**, when every accepted definition's tables are. -/
theorem slotsLoop_al (P : BlockParams) (hlog : P.logCols = 14) (b g a : Fp2)
    (hdef : ∀ (k : ℕ) (hist : Hist) (dr : List Fp2) (df : SlotDef), P.define k hist dr = .ok df →
      ∀ p : Priv, Tab.priv p ∈ df.tabs → privAlE p = true) :
    ∀ (sps : List SlotProof) (recs : List SlotRec) (j : ℕ) (acc : Acc) (t : Tr) (recs' : List SlotRec) (acc' : Acc)
      (t' : Tr), slotsLoop H P b g a recs j sps acc t = .ok (recs', acc', t') → AccAl acc.claims → AccAl acc'.claims
  | [], recs, j, acc, t, recs', acc', t', h, ha => by
    simp only [slotsLoop, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl, -⟩ := h
    exact ha
  | sp0 :: sps, recs, j, acc, t, recs', acc', t', h, ha => by
    simp only [slotsLoop] at h
    split at h
    · cases h
    · rename_i r0 acc0 t0 hstep
      obtain ⟨df, vals, rhoFull, hdf, -, -, -, -, -, -, hacc0⟩ :=
        slotStep_ok_terminal H P j _ sp0 acc t r0 acc0 t0 hstep
      refine slotsLoop_al P hlog b g a hdef sps (recs ++ [r0]) (j + 1) acc0 t0 recs' acc' t' h ?_
      rw [hacc0, slotAcc_claims]
      exact slotClaims_al P hlog _ _ _ df.tabs 0 acc.claims (hdef j _ _ df hdf) ha

theorem accAl_empty : AccAl ({} : Claims4) := fun _ h => by simp at h

/-- **An accepting slot phase leaves aligned `A`/`H` claims.** -/
theorem blockSlots_al (P : BlockParams) (hlog : P.logCols = 14)
    (hdef : ∀ (k : ℕ) (hist : Hist) (dr : List Fp2) (df : SlotDef), P.define k hist dr = .ok df →
      ∀ p : Priv, Tab.priv p ∈ df.tabs → privAlE p = true)
    (core : Core) (t : Tr) (bga : Fp2 × Fp2 × Fp2) (rs : List SlotRec) (acc : Acc) (t' : Tr)
    (h : blockSlots H P core t = .ok (bga, rs, acc, t')) : AccAl acc.claims := by
  unfold blockSlots at h
  dsimp only at h
  split at h
  · rename_i r hr
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact slotsLoop_al H P hlog _ _ _ hdef core.slots [] 0 {} _ _ _ _ hr accAl_empty
  · cases h

end Loop

/-! ## 4. The LogUp sum claim and the tower's claims -/

def partAlB (q : Block.ZPart) : Bool :=
  if 14 ≤ q.logSize then q.offset % 2 ^ 14 == 0 else decide (q.offset % 2 ^ 14 + 2 ^ q.logSize ≤ 2 ^ 14)

theorem logupSum_c0_al : (logupSumW16 (cfgShieldU1 0 0)).parts.all (fun q => decide (14 ≤ q.logSize) && partAlB q)
    = true := by
  decide +kernel

/-- **The LogUp sum claim is aligned** (every part row-aligned and at least a row wide). -/
theorem logupSumW16_al (cnA cnM : ℕ) : ClaimAlJ 14 (logupSumW16 (cfgShieldU1 cnA cnM)) := by
  have e : logupSumW16 (cfgShieldU1 cnA cnM) = logupSumW16 (cfgShieldU1 0 0) :=
    ZK60.Exec.Block.Join.W16U1.logupSumW16_cfgU1 cnA cnM
  rw [e]
  intro q hq
  have hb := List.all_eq_true.mp logupSum_c0_al q hq
  rw [Bool.and_eq_true] at hb
  have h14 : 14 ≤ q.logSize := of_decide_eq_true hb.1
  have h2 := hb.2
  unfold partAlB at h2
  rw [ite_eq_left h14] at h2
  exact ⟨⟨fun _ => by simpa using h2, fun h => absurd h14 (by omega)⟩, fun h => absurd h14 (by omega)⟩

/-- **The tower's claims are aligned** when the accumulator's `A`/`H` claims and the LogUp claim are. -/
theorem towerClaims_al (P : BlockParams) (acc : Acc) (ha : AccAl acc.claims) (hl : ClaimAlJ 14 P.logupSumClaim) :
    ∀ x ∈ ZK60.J.Blk.towerClaims P acc, ClaimAlJ 14 x.2 := by
  intro x hx
  unfold ZK60.J.Blk.towerClaims at hx
  rcases List.mem_append.mp hx with hx | hx
  · rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
      exact ha c (List.mem_append_left _ hc)
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
      exact ha c (List.mem_append_right _ hc)
  · rw [List.mem_singleton] at hx
    rw [hx]
    exact hl

/-! ## 5. `hal` at J's installed layout -/

section Inst

variable (tag : MTag) (ioIn ioOut : ℕ) (checkOpening : (HIn → Dig) → Cm → List Block.ZClaim → Tr → Except String Unit)
  (Rp : ZK60.RunShape.ClassifyRunPublicP ZK60.RunShape.Shield.shieldS0)

/-- **`hal` at J's installed block parameters** (every block `k`): an accepting slot phase's tower claims (`A`'s, `H`'s,
the LogUp claim) are all aligned to the rows of `2^14` words. No premise. -/
theorem jPk_tower_al (H : HIn → Dig) (k : ℕ) (core : Core) (t : Tr) (bga : Fp2 × Fp2 × Fp2) (rs : List SlotRec)
    (acc : Acc) (t' : Tr) (h : blockSlots H (ZK60.J.Run.jPk tag ioIn ioOut checkOpening Rp k) core t = .ok (bga, rs, acc, t')) :
    ∀ x ∈ ZK60.J.Blk.towerClaims (ZK60.J.Run.jPk tag ioIn ioOut checkOpening Rp k) acc, ClaimAlJ 14 x.2 := by
  obtain ⟨Ly, Pb, e⟩ := ZK60.J.Run.jPk_cov tag ioIn ioOut checkOpening Rp k
  rw [e] at h ⊢
  refine towerClaims_al _ acc ?_ (logupSumW16_al Ly.cnA Ly.cnM)
  refine blockSlots_al H _ rfl ?_ core t bga rs acc t' h
  intro j hist dr df hdf
  exact defineS_al (progW16_al Ly.cnA Ly.cnM ioIn ioOut) hdf

/-- **`hal` in the tower's form**: every part of every tower claim at J's installed block parameters, as the legacy
weights read it (`toZClaim`), is `LegW.PartAl 14`. -/
theorem jPk_tower_legW (H : HIn → Dig) (k : ℕ) (core : Core) (t : Tr) (bga : Fp2 × Fp2 × Fp2) (rs : List SlotRec)
    (acc : Acc) (t' : Tr) (h : blockSlots H (ZK60.J.Run.jPk tag ioIn ioOut checkOpening Rp k) core t = .ok (bga, rs, acc, t')) :
    ∀ x ∈ ZK60.J.Blk.towerClaims (ZK60.J.Run.jPk tag ioIn ioOut checkOpening Rp k) acc,
      ∀ q ∈ (toZClaim x.2).parts, ZK60.Lib.SegmentRun.JTowerSound.LegW.PartAl 14 q := by
  intro x hx q hq
  obtain ⟨q0, hq0, rfl⟩ := List.mem_map.mp hq
  exact ((jPk_tower_al tag ioIn ioOut checkOpening Rp H k core t bga rs acc t' h) x hx q0 hq0).1

end Inst

/-! ## 6. Non-vacuity -/

/-- A `log = 7` `A` table at offset `off`, its reserved pair at row `10`. -/
def fxPriv (off : ℕ) : Priv := ⟨Cm.a, [(off, Fp2.one)], 7, [], 10, 0⟩

theorem fxPriv_ok : privAlE (fxPriv 128) = true := by decide

/-- A row-`14` parameter record (only `logCols` is read by `buildClaim`), at J's block geometry. -/
def fxP : BlockParams where
  geom := ZK60.Exec.Block.R13.geom ZK60.Exec.Block.W16R2.shieldSlots ZK60.Exec.Block.W16R2.shieldTerms 50 36 2504 9 2606
  logCols := 14
  endpointLogN := 14
  aRows := 0
  hRows := 0
  aPath := 0
  hPath := 0
  maskPath := 0
  preChecks := .ok ()
  kind _ := SlotKind.priv
  name _ := ""
  draws _ := 0
  define _ _ _ := .error "fixture"
  nFunctionals := 0
  logupSumClaim := ⟨[], Fp2.zero⟩
  maskVerify _ _ _ _ t := .ok t
  checkOpening _ _ _ _ := .ok ()
  pcsVerify _ _ _ _ _ t := .ok t

theorem fxAl_ok : ClaimAlJ 14 (buildClaim fxP (fxPriv 128) [] Fp2.one Fp2.one Fp2.zero) :=
  buildClaim_al fxP (fxPriv 128) [] Fp2.one Fp2.one Fp2.zero (Or.inl rfl) rfl fxPriv_ok

/-- Offset `16380` with `2^7` words crosses the row end: the claim is NOT aligned. -/
theorem fxAl_fail : ¬ ClaimAlJ 14 (buildClaim fxP (fxPriv 16380) [] Fp2.one Fp2.one Fp2.zero) := by
  intro h
  have := (h ⟨16380, 7, Fp2.one.mul Fp2.one, []⟩ (by simp [buildClaim, fxPriv])).1.2 (by norm_num)
  norm_num at this

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises off := privAlE (fxPriv off) = true
  honestAccepts off := ClaimAlJ 14 (buildClaim fxP (fxPriv off) [] Fp2.one Fp2.one Fp2.zero)
    ∧ ¬ ClaimAlJ 14 (buildClaim fxP (fxPriv 16380) [] Fp2.one Fp2.one Fp2.zero)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(128 : ℕ), fxPriv_ok, fxAl_ok, fxAl_fail⟩

end ZK60.Lib.SegmentRun.JRunSoundClosure.AlJ
