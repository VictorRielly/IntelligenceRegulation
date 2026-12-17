/-
FINDING 9 of the J8 lane record (ruling (a)): the designated opening-group keys of IN-C and OUT-C, the collision
sites, and the site family `siteExtractorC`.

**Designated keys.** `openingGroupsAt` files a claim under `partKeyAt` of its first part at row width `2^12` (point
tail, column window). Read off the stage definitions (`StageVerifyExecInC`, `StageVerifyExecOutC`) at J's logs
(IN-C `tiLog = 12`, `vocLog = 17`, endpoint words `2^8`; OUT-C `llo = ldo = ltab = dBits = 12`, `lift = 0`,
`toLog = 1`, every `A` plane offset a multiple of `2^12`), each group has one key, written from the records `ρ_j`:

* `long j lo z`: `0^z ++ ρ_j[lo .. lo + 12 - z)`, window `(0, 2^12)` (a plane of log `≥ 12`);
* `short j w`: `[ρ_j[0]]`, window `(w, 2)` (an OUT-C slice of log `1` at column offset `w`);
* `fixed0 w`: `[0]`, window `(w, 2)` (OUT-C slot 5's `D` at the fixed point);
* `empty`: `[]`, window `(0, 2^12)` (the LogUp sum claim; no point).

IN-C `A` (`repsInA`, 3): slot 0 `TOK` `long 0 0 4`, slot 1 `TOK` `long 1 0 0`, slot 2 `MULT` `long 2 5 0`. IN-C `H`
(`repsInH`, 4): slots 1, 2, 3 (`h_q`, `h_tab`, `u`) and the sum claim. OUT-C `A` (`repsOutA`, 16): slots 0, 1 (`X`), slot 2's
nine windows `2kk` (`D` and `DSQ` share window `0` with limb `0`), slots 3 (`Y`), 4 (`LIMB`), 5 (the twelve planes,
one key), slot 5's fixed `D`, slot 6 (`MULT`). OUT-C `H` (`repsOutH`, 5): slots 4, 5 (six planes, one key), 6, 7 and
the sum claim.

**Pairs and sites.** The pairs `(a, b)`, `a < b`, of each list in lexicographic order (`pairList`): IN-C `3 + 6 = 9`,
OUT-C `120 + 10 = 130`, 139 in all. Pair `q` of IN-C takes kind-1 index `32772 + q` (`< 32781 ≤ 39321`), pair `q` of
OUT-C kind-1 index `24002 + q` (`< 24132 ≤ 26214`); `collSlot` is injective by construction (an offset). Those
indices' old extractors never fire (`incOpenZeroTr` / `outOpenZeroTr` return `none` past `32771` / `24001`), so
`siteExtractorC` keeps every per-kind bound (`siteExtractorC_bound_le`) and the total `≤ εcTarget = 2^-40` is
unchanged.

`pairSpec x y` is the pair's event: for two `long` keys of slots `j < j'`, `ρ_{j'}[last] = ρ_j[last]` (the later
slot's last key coordinate is squeezed after the earlier slot's records are fixed); for `short j w` against
`fixed0 w`, `ρ_j[0] = 0`; otherwise `none` (the keys differ in window or length: equality is impossible).

* **`coll_of_eq`**: equal keys (under `pairOkB`) give the pair's event.
* **`inColl_fires`**, **`outColl_fires`**: the event at the final cursor fires the pair's site (`CollLoopJ.loop_slot_at`).

Non-vacuity: the pair counts `9`, `130`, an IN-C pair spec and its event at a toy record list; failure control: a
pair of different windows has no spec.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.CollLoopJ
import ZK60Formal.Lib.SegmentRun.JHonest.GroupCollJ
import ZK60Formal.Lib.SegmentRun.JHonest.BlkAlphaSiteJ

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000

namespace ZK60.Lib.SegmentRun.JHonest.CollSiteJ

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.Circuit
open ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.ProtocolClassify ZK60.HonestClassify
open JRunInterface (Cursor)
open ZK60.Lib.SegmentRun
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28Base
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28InC
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28OutC
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28Sealed
open ZK60.Lib.SegmentRun.JHonest.CollLoopJ
open ZK60.Lib.SegmentRun.JHonest.GroupCollJ (collExtractor extractorFires_coll)
open ZK60.Lib.SegmentRun.JHonest.BlkAlphaSiteJ (siteExtractorA siteExtractorA_bound_le)
open private incOpenZeroTr from ZK60Formal.Lib.SegmentRun.JHonest.InstalledCover28InC
open private outOpenZeroTr from ZK60Formal.Lib.SegmentRun.JHonest.InstalledCover28OutC

/-! ## 1. Designated keys -/

/-- The shape of a designated key, read from the records. -/
inductive RepK where
  | long (j lo z : ℕ)
  | short (j w : ℕ)
  | fixed0 (w : ℕ)
  | empty
  deriving DecidableEq

/-- `ρ[lo .. lo + n)`. -/
def rhoSeg (rho : List Fp2) (lo n : ℕ) : List Fp2 := (List.range' lo n).map fun k => rho.getD k Fp2.zero

/-- **The designated key** at the records `l`. -/
def repKey (l : List SlotRec) : RepK → List Fp2 × ℕ × ℕ
  | .long j lo z => (List.replicate z Fp2.zero ++ rhoSeg (rhoAt l j) lo (12 - z), 0, 4096)
  | .short j w => ([(rhoAt l j).getD 0 Fp2.zero], w, 2)
  | .fixed0 w => ([Fp2.zero], w, 2)
  | .empty => ([], 0, 4096)

/-- The index of a `long` key's last coordinate in `ρ_j`. -/
def lastK (lo z : ℕ) : ℕ := lo + 11 - z

theorem rhoSeg_getD (rho : List Fp2) (lo n k : ℕ) (hk : k < n) :
    (rhoSeg rho lo n).getD k Fp2.zero = rho.getD (lo + k) Fp2.zero := by
  simp [rhoSeg, List.getD_eq_getElem?_getD, List.getElem?_range', hk]

theorem longPt_getD (rho : List Fp2) (lo z : ℕ) (hz : z ≤ 11) :
    (List.replicate z Fp2.zero ++ rhoSeg rho lo (12 - z)).getD 11 Fp2.zero = rho.getD (lastK lo z) Fp2.zero := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp; omega), List.length_replicate,
    ← List.getD_eq_getElem?_getD, rhoSeg_getD _ _ _ _ (by omega)]
  congr 1
  unfold lastK
  omega

theorem longPt_length (rho : List Fp2) (lo z : ℕ) (hz : z ≤ 11) :
    (List.replicate z Fp2.zero ++ rhoSeg rho lo (12 - z)).length = 12 := by
  simp [rhoSeg]
  omega

/-! ## 2. Pair events -/

/-- A collision event: `ρ_{jb}[kb]` equals the source value (`ρ_{ja}[ka]`, or `0`). -/
structure CollSpec where
  jb : ℕ
  kb : ℕ
  src : Option (ℕ × ℕ)
  deriving DecidableEq

/-- The source value at the records `l`. -/
def CollSpec.val (c : CollSpec) (l : List SlotRec) : Fp2 :=
  match c.src with
  | some (ja, ka) => (rhoAt l ja).getD ka Fp2.zero
  | none => Fp2.zero

/-- The event. -/
def CollSpec.Event (c : CollSpec) (l : List SlotRec) : Prop := (rhoAt l c.jb).getD c.kb Fp2.zero = c.val l

/-- The source is an earlier slot (fixed before slot `jb`'s squeezes). -/
def CollSpec.below (c : CollSpec) : Bool :=
  match c.src with
  | some (ja, _) => decide (ja < c.jb)
  | none => true

/-- **The pair's event** (`none`: the two keys can never be equal). -/
def pairSpec : RepK → RepK → Option CollSpec
  | .long j lo z, .long j' lo' z' =>
    if j < j' then some ⟨j', lastK lo' z', some (j, lastK lo z)⟩
    else if j' < j then some ⟨j, lastK lo z, some (j', lastK lo' z')⟩ else none
  | .short j w, .fixed0 w' => if w = w' then some ⟨j, 0, none⟩ else none
  | .fixed0 w', .short j w => if w = w' then some ⟨j, 0, none⟩ else none
  | _, _ => none

/-- The designated keys of a pair are meant to differ: different slots for `long` keys (`z ≤ 11`), different windows
for `short` / `fixed0` keys, never two `empty` keys. -/
def pairOkB : RepK → RepK → Bool
  | .long j _ z, .long j' _ z' => decide (j ≠ j') && decide (z ≤ 11) && decide (z' ≤ 11)
  | .long _ _ z, _ => decide (z ≤ 11)
  | _, .long _ _ z => decide (z ≤ 11)
  | .short _ w, .short _ w' => decide (w ≠ w')
  | .fixed0 w, .fixed0 w' => decide (w ≠ w')
  | .empty, .empty => false
  | _, _ => true

theorem pairSpec_below (x y : RepK) (c : CollSpec) (h : pairSpec x y = some c) : c.below = true := by
  cases x <;> cases y <;> simp only [pairSpec] at h <;> (try (cases h; done))
  all_goals (split_ifs at h <;> cases h <;> simp_all [CollSpec.below])

theorem val_congr (c : CollSpec) (hb : c.below = true) (l l' : List SlotRec) (h : ∀ i < c.jb, l[i]? = l'[i]?) :
    c.val l = c.val l' := by
  unfold CollSpec.val
  unfold CollSpec.below at hb
  split
  · rename_i ja ka hs
    rw [hs] at hb
    simp only [decide_eq_true_eq] at hb
    rw [rhoAt_congr l l' ja (h ja hb)]
  · rfl

/-- **Equal designated keys give the pair's event.** -/
theorem coll_of_eq (l : List SlotRec) (x y : RepK) (hok : pairOkB x y = true) (h : repKey l x = repKey l y) :
    ∃ c, pairSpec x y = some c ∧ c.Event l := by
  cases x with
  | long j lo z =>
    cases y with
    | long j' lo' z' =>
      simp only [pairOkB, Bool.and_eq_true, decide_eq_true_eq] at hok
      obtain ⟨⟨hjj, hz⟩, hz'⟩ := hok
      have h1 := congrArg (fun k => k.1.getD 11 Fp2.zero) h
      simp only [repKey] at h1
      rw [longPt_getD _ _ _ hz, longPt_getD _ _ _ hz'] at h1
      simp only [pairSpec]
      by_cases hlt : j < j'
      · refine ⟨⟨j', lastK lo' z', some (j, lastK lo z)⟩, by rw [if_pos hlt], ?_⟩
        exact h1.symm
      · have hgt : j' < j := by omega
        refine ⟨⟨j, lastK lo z, some (j', lastK lo' z')⟩, by rw [if_neg hlt, if_pos hgt], ?_⟩
        exact h1
    | short j' w => have := congrArg (fun k => k.2.2) h; simp [repKey] at this
    | fixed0 w => have := congrArg (fun k => k.2.2) h; simp [repKey] at this
    | empty =>
      simp only [pairOkB, decide_eq_true_eq] at hok
      have := congrArg (fun k => k.1.length) h
      simp only [repKey, List.length_nil] at this
      rw [longPt_length _ _ _ hok] at this
      cases this
  | short j w =>
    cases y with
    | long j' lo z => have := congrArg (fun k => k.2.2) h; simp [repKey] at this
    | short j' w' =>
      simp only [pairOkB, decide_eq_true_eq] at hok
      exact absurd (congrArg (fun k => k.2.1) h) hok
    | fixed0 w' =>
      have hw := congrArg (fun k => k.2.1) h
      have hp := congrArg (fun k => k.1.getD 0 Fp2.zero) h
      simp only [repKey] at hw hp
      refine ⟨⟨j, 0, none⟩, by simp [pairSpec, hw], ?_⟩
      simpa [CollSpec.Event, CollSpec.val] using hp
    | empty => have := congrArg (fun k => k.2.2) h; simp [repKey] at this
  | fixed0 w =>
    cases y with
    | long j' lo z => have := congrArg (fun k => k.2.2) h; simp [repKey] at this
    | short j' w' =>
      have hw := congrArg (fun k => k.2.1) h
      have hp := congrArg (fun k => k.1.getD 0 Fp2.zero) h
      simp only [repKey] at hw hp
      refine ⟨⟨j', 0, none⟩, by simp [pairSpec, hw], ?_⟩
      simpa [CollSpec.Event, CollSpec.val] using hp.symm
    | fixed0 w' =>
      simp only [pairOkB, decide_eq_true_eq] at hok
      exact absurd (congrArg (fun k => k.2.1) h) hok
    | empty => have := congrArg (fun k => k.2.2) h; simp [repKey] at this
  | empty =>
    cases y with
    | long j' lo z =>
      simp only [pairOkB, decide_eq_true_eq] at hok
      have := congrArg (fun k => k.1.length) h
      simp only [repKey, List.length_nil] at this
      rw [longPt_length _ _ _ hok] at this
      cases this
    | short j' w => have := congrArg (fun k => k.2.2) h; simp [repKey] at this
    | fixed0 w => have := congrArg (fun k => k.2.2) h; simp [repKey] at this
    | empty => simp [pairOkB] at hok

/-! ## 3. The pair lists -/

/-- The pairs `(a, b)`, `a < b < m`, in lexicographic order. -/
def pairList (m : ℕ) : List (ℕ × ℕ) :=
  (List.range m).flatMap fun a => (List.range' (a + 1) (m - (a + 1))).map fun b => (a, b)

theorem mem_pairList (m a b : ℕ) (hab : a < b) (hb : b < m) : (a, b) ∈ pairList m := by
  exact List.mem_flatMap.mpr ⟨a, List.mem_range.mpr (by omega),
    List.mem_map.mpr ⟨b, List.mem_range'_1.mpr ⟨by omega, by omega⟩, rfl⟩⟩

/-- A list's pair events, in pair order. -/
def specList (reps : List RepK) : List (Option CollSpec) :=
  (pairList reps.length).map fun p => pairSpec (reps.getD p.1 .empty) (reps.getD p.2 .empty)

/-- The designated keys of a list are pairwise meant to differ. -/
def RepsOk (reps : List RepK) : Prop :=
  ∀ a < reps.length, ∀ b < reps.length, a < b → pairOkB (reps.getD a .empty) (reps.getD b .empty) = true

/-- **Two equal designated keys give an event in the list's pair list.** -/
theorem specList_coll (reps : List RepK) (hok : RepsOk reps) (l : List SlotRec) (a b : ℕ)
    (ha : a < reps.length) (hb : b < reps.length) (hne : a ≠ b)
    (h : repKey l (reps.getD a .empty) = repKey l (reps.getD b .empty)) :
    ∃ (q : ℕ) (c : CollSpec), (specList reps)[q]? = some (some c) ∧ c.Event l := by
  wlog hab : a < b generalizing a b
  · exact this b a hb ha (Ne.symm hne) h.symm (by omega)
  obtain ⟨c, hc, hev⟩ := coll_of_eq l _ _ (hok a ha b hb hab) h
  obtain ⟨q, hq⟩ := List.mem_iff_getElem?.mp (mem_pairList reps.length a b hab hb)
  refine ⟨q, c, ?_, hev⟩
  simp only [specList, List.getElem?_map, hq, Option.map_some, hc]

/-! ## 4. The stages' designated keys -/

/-- IN-C `A` (slot 0 `TOK` at `0^4 ++ ρ_0`, slot 1 `TOK` at `ρ_1`, slot 2 `MULT` at `ρ_2[5..17)`). -/
def repsInA : List RepK := [.long 0 0 4, .long 1 0 0, .long 2 5 0]
/-- IN-C `H` (slots 1, 2, 3 and the LogUp sum claim). -/
def repsInH : List RepK := [.long 1 0 0, .long 2 5 0, .long 3 0 0, .empty]
/-- OUT-C `A`. -/
def repsOutA : List RepK :=
  [.long 0 0 0, .long 1 0 0] ++ (List.range 9).map (fun kk => .short 2 (2 * kk)) ++
    [.long 3 0 0, .long 4 0 0, .long 5 0 0, .fixed0 0, .long 6 0 0]
/-- OUT-C `H` (slots 4, 5, 6, 7 and the LogUp sum claim). -/
def repsOutH : List RepK := [.long 4 0 0, .long 5 0 0, .long 6 0 0, .long 7 0 0, .empty]

theorem repsInA_ok : RepsOk repsInA := by unfold RepsOk; decide
theorem repsInH_ok : RepsOk repsInH := by unfold RepsOk; decide
theorem repsOutA_ok : RepsOk repsOutA := by unfold RepsOk; decide +kernel
theorem repsOutH_ok : RepsOk repsOutH := by unfold RepsOk; decide

theorem repsInA_length : repsInA.length = incAGroups := rfl
theorem repsInH_length : repsInH.length = incHGroups := rfl
theorem repsOutA_length : repsOutA.length = outcAGroups := by decide
theorem repsOutH_length : repsOutH.length = outcHGroups := rfl

/-- IN-C's pair events: `A` then `H` (`3 + 6`). -/
def specIn : List (Option CollSpec) := specList repsInA ++ specList repsInH
/-- OUT-C's pair events: `A` then `H` (`120 + 10`). -/
def specOut : List (Option CollSpec) := specList repsOutA ++ specList repsOutH

theorem specIn_length : specIn.length = 9 := by decide
theorem specOut_length : specOut.length = 130 := by decide +kernel

/-- IN-C slot mains `(8, 12, 17, 12)`. -/
def inMain : List ℕ := [8, 12, 17, 12]
/-- OUT-C slot mains. -/
def outMain : List ℕ := [12, 12, 1, 12, 12, 12, 12, 12]

/-- A pair event's bounds: slot `< n`, round `<` that slot's main. -/
def boundOk (main : List ℕ) (n : ℕ) : Option CollSpec → Bool
  | some c => decide (c.jb < n) && decide (c.kb < main.getD c.jb 0)
  | none => true

theorem specIn_bounds : specIn.all (boundOk inMain 4) = true := by decide
theorem specOut_bounds : specOut.all (boundOk outMain 8) = true := by decide +kernel

theorem bounds_of_all (L : List (Option CollSpec)) (main : List ℕ) (n : ℕ) (hall : L.all (boundOk main n) = true)
    (q : ℕ) (c : CollSpec) (h : L[q]? = some (some c)) : c.jb < n ∧ c.kb < main.getD c.jb 0 := by
  have := List.all_eq_true.mp hall _ (List.mem_of_getElem? h)
  simpa [boundOk] using this

theorem specIn_mem (q : ℕ) (c : CollSpec) (h : specIn[q]? = some (some c)) :
    c.jb < 4 ∧ c.kb < inMain.getD c.jb 0 := bounds_of_all _ _ _ specIn_bounds q c h

theorem specOut_mem (q : ℕ) (c : CollSpec) (h : specOut[q]? = some (some c)) :
    c.jb < 8 ∧ c.kb < outMain.getD c.jb 0 := bounds_of_all _ _ _ specOut_bounds q c h

theorem specList_below (reps : List RepK) (c : CollSpec) (h : some c ∈ specList reps) : c.below = true := by
  simp only [specList, List.mem_map] at h
  obtain ⟨p, -, hp⟩ := h
  exact pairSpec_below _ _ c hp

theorem specIn_below (q : ℕ) (c : CollSpec) (h : specIn[q]? = some (some c)) : c.below = true := by
  rcases List.mem_append.mp (List.mem_of_getElem? h) with h1 | h1 <;> exact specList_below _ c h1

theorem specOut_below (q : ℕ) (c : CollSpec) (h : specOut[q]? = some (some c)) : c.below = true := by
  rcases List.mem_append.mp (List.mem_of_getElem? h) with h1 | h1 <;> exact specList_below _ c h1

/-! ## Non-vacuity -/

/-- A toy record with `ρ = 1^12`. -/
def toyRecC : SlotRec := ⟨[], Fp2.zero, Fp2.zero, Fp2.zero, List.replicate 12 Fp2.one, [], [], Fp2.zero⟩

/-- Non-vacuity. Fixture: two records with equal `ρ`; the pair counts are `9` and `130`; two `long` keys of slots
`0 < 1` give the event "`ρ_1[11] = ρ_0[11]`", which holds at the fixture (their keys are equal). Failure control: a
`short` key against a `fixed0` key of another window has no event, and their keys differ. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := List SlotRec
  premises l := l = [toyRecC, toyRecC]
  honestAccepts l := specIn.length = 9 ∧ specOut.length = 130 ∧
    pairSpec (.long 0 0 0) (.long 1 0 0) = some ⟨1, 11, some (0, 11)⟩ ∧
    CollSpec.Event ⟨1, 11, some (0, 11)⟩ l ∧ repKey l (.long 0 0 0) = repKey l (.long 1 0 0) ∧
    pairSpec (.short 2 0) (.fixed0 2) = none ∧ repKey l (.short 2 0) ≠ repKey l (.fixed0 2)

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  refine ⟨_, rfl, specIn_length, specOut_length, rfl, rfl, rfl, rfl, ?_⟩
  intro h
  have := congrArg (fun k => k.2.1) h
  simp [repKey] at this

end ZK60.Lib.SegmentRun.JHonest.CollSiteJ
