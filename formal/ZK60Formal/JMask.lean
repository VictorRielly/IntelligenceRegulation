/-
D63 for profile J (`w16b6j-dev-v1`), lane J4 (part 1): **COMPACT SLOT MASKS**, the terminal and claim lemmas of the
/2 form, which replace W16R2's mask-row forms.

Read 2026-12-02 at head 201c336e5 (paths relative to `ops/zkp-mvp/gpu-metal/`; nothing there is changed):
* `hashline/src/private_block/block_compact.rs:107-125` (`Source::new`): at /2 the A and H data are cut at their mask
  base (`data.truncate(mask_base·n)`) and `prepare_data_and_site_masks` draws ONE `Fp2` per site, packed into the wide
  source's site cells; `CompactSlotMasks::new(mask_base, masks)`;
* `hashline/src/private_block/argument.rs:368-394` (`CompactSlotMasks`): `consume(row)` refuses unless
  `row − first_row` is even and its half indexes a pair not used before; `finish` (`:4317`) refuses unless every pair
  was used;
* `argument.rs:2249-2312`: in extension round `m` only the tables with `ext_round = m` have a tail; at a joint block
  the IO table of the capability's lane takes J's pair (`io.take(lane)`), A and H tables consume their compact scalar,
  the others evaluate their mask row; every table's value is then `masked_terminal(v, ext, e)`;
  `zkp-core/src/sumcheck.rs:317-319` (`masked_terminal = fin + ρ·(ext − fin)`);
* `argument.rs:2352-2369`: the degenerate terminal challenge refusal (`e = 0` or `e = 1`), `cd = Π(1 − e)`,
  `cm = e[ext_round]·Π_{later}(1 − e)`, the IO record or `build_claim`;
* `hashline/src/private_block/joint_boundary.rs:186-202` (`PairOwner::prepare`: one fresh pair per site, packed by
  `Layout::pack_owned`, `wide/wide_claim.rs:89-120`, after the 27 planes), `:239-249` (`StageHandle::take`: the
  stage's site must be `next`; the pair is read once and zeroed), `:234-236` (`PairOwner::finish`: `next = SITES`);
* `wide/wide_claim.rs:76-82` (`mask_pair`), `:167-171` (the claim's mask terms `(re, cm)`, `(im, cm·U)`).

What is proved:
* `terminal_closed`: the table's value after all extension rounds is `cd·fin + cm·x` with the code's `cd` and `cm`
  folds (`prod1m`, `cmFold`), `x` the mask the table read in its own round;
* `cmFold_ne_zero`: the challenges that pass the degenerate-challenge refusal give `cm ≠ 0` (so the census's and
  `eval_claims`' `cm = 0` refusals never fire on an honest terminal);
* **`compactTerminal_uniform`**: with a fresh uniform pair `(m_re, m_im)` and `cm ≠ 0`, the compact terminal
  `cd·b + cm·(m_re + U·m_im)` is exactly uniform on `Fp2`, whatever `b = Σ coef·MLE(B)(r)` (the terminal lemma of the
  /2 form; W16R2's masked terminal read two mask ROWS at the tail); `compactTerminal_law_indep`;
* `compactClaim_mask`, `compactClaim_true`, `compact_pair_coeffs_independent`: the claim's two mask terms read the
  pair as `cm·(m_re + U·m_im)`, so the claim is true of the source exactly when the terminal is the compact terminal of
  the pair; the two coefficients are independent (W16R2's `pair_coeffs_independent` at `c = cm`);
* **consume-once**, block A/H: `consume_once` (every accepted run of `consume` followed by `finish` uses each pair
  exactly once: the indices are a permutation of `0 … count − 1`, and the rows are distinct);
* **consume-once**, J's pairs: `pairTakeAll_iff` (the prover's takes succeed and `finish` holds exactly when the takes
  are J's schedule in order, so pair `s` is read once, by site `s`'s terminal);
* `packOwned_pair`: the pair taken for site `s` is committed at `maskPair s`, in J's last row (`maskPair_row`).
-/
import ZK60Formal.JCensus
import ZK60Formal.HidingMOpening
import ZK60Formal.HidingRows

namespace ZK60.J

open ZK60.Hiding

/-! ## The terminal after the extension rounds -/

section Terminal

variable {K : Type} [Field K]

/-- `masked_terminal(fin, ext, ρ) = fin + ρ·(ext − fin)` (`zkp-core/src/sumcheck.rs:317-319`). -/
def maskedTerminal (fin ext e : K) : K := fin + e * (ext - fin)

/-- A table's value through extension rounds that are not its own: there it has no tail and its mask reads zero
(`argument.rs:2259-2264`, the `_ => Ok(Fp2::ZERO)` arms). -/
def zeroRounds (es : List K) (v : K) : K := es.foldl (fun v e => maskedTerminal v 0 e) v

/-- `cd = Π(1 − e)` as the code folds it (`argument.rs:2359`). -/
def prod1m (es : List K) : K := es.foldl (fun a e => a * (1 - e)) 1

/-- `cm = e_j·Π_{later}(1 − e)` as the code folds it (`argument.rs:2363`). -/
def cmFold (e : K) (later : List K) : K := later.foldl (fun a e' => a * (1 - e')) e

theorem foldl_mul_one_sub (es : List K) (a : K) : es.foldl (fun a e => a * (1 - e)) a = a * prod1m es := by
  induction es generalizing a with
  | nil => simp [prod1m]
  | cons e es ih =>
    simp only [List.foldl_cons, prod1m]
    rw [ih, ih (1 * (1 - e))]
    ring

theorem prod1m_cons (e : K) (es : List K) : prod1m (e :: es) = (1 - e) * prod1m es := by
  have h : prod1m (e :: es) = es.foldl (fun a e => a * (1 - e)) (1 * (1 - e)) := rfl
  rw [h, foldl_mul_one_sub]
  ring

theorem prod1m_append (l₁ l₂ : List K) : prod1m (l₁ ++ l₂) = prod1m l₁ * prod1m l₂ := by
  unfold prod1m
  rw [List.foldl_append, foldl_mul_one_sub]
  rfl

theorem cmFold_eq (e : K) (later : List K) : cmFold e later = e * prod1m later := foldl_mul_one_sub later e

theorem zeroRounds_eq (es : List K) (v : K) : zeroRounds es v = prod1m es * v := by
  induction es generalizing v with
  | nil => simp [zeroRounds, prod1m]
  | cons e es ih =>
    have h1 : zeroRounds (e :: es) v = zeroRounds es (maskedTerminal v 0 e) := rfl
    rw [h1, ih, prod1m_cons]
    unfold maskedTerminal
    ring

/-- **The masked terminal in closed form**: rounds `pre` (not the table's own), the table's own round with challenge
`e` and mask `x`, rounds `post`; the value is `cd·fin + cm·x` with the code's `cd` over all the rounds and its `cm`. -/
theorem terminal_closed (pre post : List K) (e fin x : K) :
    zeroRounds post (maskedTerminal (zeroRounds pre fin) x e) = prod1m (pre ++ e :: post) * fin + cmFold e post * x := by
  rw [zeroRounds_eq, zeroRounds_eq, prod1m_append, prod1m_cons, cmFold_eq]
  unfold maskedTerminal
  ring

theorem prod1m_ne_zero (es : List K) (h : ∀ e ∈ es, e ≠ 1) : prod1m es ≠ 0 := by
  induction es with
  | nil => simp [prod1m]
  | cons e es ih =>
    rw [prod1m_cons]
    refine mul_ne_zero ?_ (ih fun x hx => h x (List.mem_cons_of_mem e hx))
    exact sub_ne_zero.mpr (Ne.symm (h e (List.mem_cons_self ..)))

/-- The degenerate terminal-challenge refusal (`argument.rs:2354-2355`, `token_io.rs:1137-1138`): every extension
challenge is neither `0` nor `1`. -/
def TermChallengesOk (es : List K) : Prop := ∀ e ∈ es, e ≠ 0 ∧ e ≠ 1

/-- **Challenges that pass the degenerate refusal give `cm ≠ 0`**, for every table's extension round. -/
theorem cmFold_ne_zero (es : List K) (h : TermChallengesOk es) (j : ℕ) (hj : j < es.length) :
    cmFold es[j] (es.drop (j + 1)) ≠ 0 := by
  rw [cmFold_eq]
  refine mul_ne_zero (h _ (List.getElem_mem hj)).1 (prod1m_ne_zero _ fun e he => (h e ?_).2)
  exact List.mem_of_mem_drop he

/-- And `cd ≠ 0`. -/
theorem prod1m_ne_zero_of_ok (es : List K) (h : TermChallengesOk es) : prod1m es ≠ 0 :=
  prod1m_ne_zero es fun e he => (h e he).2

/-- With the installed unit IO slice and a zero-reflecting field encoding, the
extra census check changes nothing after the terminal-challenge refusal. -/
theorem siteClaimOk_iff_of_unit_io {next s : ℕ} {t : TermClaim} (es : List K)
    (hes : TermChallengesOk es) (encode : K → Word2)
    (reflectZero : ∀ x, encode x = (0, 0) → x = 0)
    (hcoef : t.coef = encode (1 * prod1m es)) :
    SiteClaimOk next s t ↔ SiteClaimGeometryAndEncodingOk next s t := by
  apply siteClaimOk_iff_of_data_ne_zero
  intro hzero
  exact prod1m_ne_zero_of_ok es hes (by simpa only [one_mul] using reflectZero _ (hcoef.symm.trans hzero))

end Terminal

/-! ## The compact terminal is uniform -/

section Uniform

variable {F K : Type} [Field F] [Field K] [Algebra F K] [Fintype F] [Fintype K]

/-- **The /2 compact terminal**: `cd·b + cm·(m_re + U·m_im)`, `b = Σ coef·MLE(B)(r)` the data part at the claim
point, `(m_re, m_im)` the table's one compact pair (read in `K` by `fp2`, `Fp2::new`). -/
def compactTerminal (U cd cm b : K) (m : F × F) : K := cd * b + cm * fp2 U m

/-- **The compact terminal is exactly uniform** on `K = Fp2` when the pair is fresh and uniform and `cm ≠ 0`,
whatever the data `b`. -/
theorem compactTerminal_uniform (hK : Module.finrank F K = 2) {U : K} {κ : F} (hU : U ^ 2 = algebraMap F K κ)
    (hκ : ∀ s : F, s * s ≠ κ) {cm : K} (hcm : cm ≠ 0) (cd b : K) :
    (PMF.uniformOfFintype (F × F)).map (compactTerminal U cd cm b) = PMF.uniformOfFintype K := by
  have hsurj := fp2_surjective hK (not_mem_range_of_sq hU hκ)
  have hf : compactTerminal (F := F) U cd cm b = fun m => cd * b + (fun m => cm * fp2 U m) m := rfl
  rw [hf]
  refine map_uniform_add_left_of_surjective (fun m => cm * fp2 U m) (fun x y => by rw [fp2_add, mul_add]) ?_ (cd * b)
  intro y
  obtain ⟨m, hm⟩ := hsurj (cm⁻¹ * y)
  exact ⟨m, by simp only [hm]; field_simp⟩

/-- The terminal's law does not depend on the data. -/
theorem compactTerminal_law_indep (hK : Module.finrank F K = 2) {U : K} {κ : F} (hU : U ^ 2 = algebraMap F K κ)
    (hκ : ∀ s : F, s * s ≠ κ) {cm : K} (hcm : cm ≠ 0) (cd b b' : K) :
    (PMF.uniformOfFintype (F × F)).map (compactTerminal U cd cm b) =
      (PMF.uniformOfFintype (F × F)).map (compactTerminal U cd cm b') := by
  rw [compactTerminal_uniform hK hU hκ hcm, compactTerminal_uniform hK hU hκ hcm]

end Uniform

section Claim

variable {F K : Type} [Field F] [Field K] [Algebra F K]

/-- **The claim's mask terms read the pair as `cm·(m_re + U·m_im)`** (`wide_claim.rs:167-171`: the term at
`mask_pair(site)[0]` with coefficient `cm`, at `[1]` with `cm·U`; in the block sources, `build_claim`'s two parts with
`cm`, `cm·u`, `argument.rs:1777-1779`, which `SourceSchedule::eval_claims` maps to the site's pair). -/
theorem compactClaim_mask (U cm : K) (m : F × F) :
    cm * algebraMap F K m.1 + cm * U * algebraMap F K m.2 = cm * fp2 U m := by
  unfold fp2
  ring

/-- **The claim is true of the source exactly when the value is the compact terminal of the source's pair**: a claim
with data part `cd·b` and the two mask terms on the pair `m` holds of value `v` iff `v = compactTerminal U cd cm b m`. -/
theorem compactClaim_true (U cd cm b v : K) (m : F × F) :
    v = cd * b + (cm * algebraMap F K m.1 + cm * U * algebraMap F K m.2) ↔ v = compactTerminal U cd cm b m := by
  rw [compactClaim_mask]
  rfl

/-- The two mask coefficients `cm`, `cm·U` are `F`-independent (`pair_coeffs_independent` at `c = cm`). -/
theorem compact_pair_coeffs_independent {U : K} {κ : F} (hU : U ^ 2 = algebraMap F K κ) (hκ : ∀ s : F, s * s ≠ κ)
    {cm : K} (hcm : cm ≠ 0) : LinearIndependent F ![cm, cm * U] :=
  pair_coeffs_independent hcm (not_mem_range_of_sq hU hκ)

end Claim

/-! ## Consume-once: the block's A and H pairs (`CompactSlotMasks`) -/

/-- `CompactSlotMasks::consume`'s index (`argument.rs:384-386`): refused unless `row ≥ first_row`, the offset is even
and its half indexes one of the `count` pairs. -/
def slotMaskIndex (first count row : ℕ) : Option ℕ :=
  if first ≤ row ∧ (row - first) % 2 = 0 ∧ (row - first) / 2 < count then some ((row - first) / 2) else none

/-- A run of `consume` calls (`:384-389`): the pairs used so far, refused on a repeat. -/
def consumeAll (first count : ℕ) : List ℕ → List ℕ → Option (List ℕ)
  | used, [] => some used
  | used, row :: rows =>
    match slotMaskIndex first count row with
    | none => none
    | some i => if i ∈ used then none else consumeAll first count (used ++ [i]) rows

/-- `CompactSlotMasks::finish` (`:391-394`): every pair used. -/
def consumeFinish (count : ℕ) (used : List ℕ) : Bool := (List.range count).all (· ∈ used)

theorem slotMaskIndex_eq_some {first count row i : ℕ} (h : slotMaskIndex first count row = some i) :
    i = (row - first) / 2 ∧ i < count ∧ first ≤ row ∧ (row - first) % 2 = 0 := by
  unfold slotMaskIndex at h
  split_ifs at h with hc
  simp only [Option.some.injEq] at h
  subst h
  exact ⟨rfl, hc.2.2, hc.1, hc.2.1⟩

theorem consumeAll_spec (first count : ℕ) (rows used0 used : List ℕ) (h : consumeAll first count used0 rows = some used)
    (hn : used0.Nodup) (hl : ∀ i ∈ used0, i < count) :
    used = used0 ++ rows.map (fun r => (r - first) / 2) ∧ used.Nodup ∧ (∀ i ∈ used, i < count) ∧
      ∀ r ∈ rows, first ≤ r ∧ (r - first) % 2 = 0 := by
  induction rows generalizing used0 with
  | nil =>
    simp only [consumeAll, Option.some.injEq] at h
    subst h
    exact ⟨by simp, hn, hl, by simp⟩
  | cons r rs ih =>
    simp only [consumeAll] at h
    cases hi : slotMaskIndex first count r with
    | none => rw [hi] at h; cases h
    | some i =>
      rw [hi] at h
      simp only at h
      split_ifs at h with hmem
      obtain ⟨rfl, hic, hr1, hr2⟩ := slotMaskIndex_eq_some hi
      have hn' : (used0 ++ [(r - first) / 2]).Nodup := List.nodup_append.mpr
        ⟨hn, List.nodup_singleton _, by simpa using (fun a ha hEq => hmem (hEq ▸ ha) : ∀ a ∈ used0, ¬a = (r - first) / 2)⟩
      have hl' : ∀ j ∈ used0 ++ [(r - first) / 2], j < count := by
        intro j hj
        rcases List.mem_append.mp hj with hj | hj
        · exact hl j hj
        · simp only [List.mem_singleton] at hj; subst hj; exact hic
      obtain ⟨h1, h2, h3, h4⟩ := ih _ h hn' hl'
      refine ⟨by rw [h1]; simp, h2, h3, ?_⟩
      intro r' hr'
      rcases List.mem_cons.mp hr' with rfl | hr'
      · exact ⟨hr1, hr2⟩
      · exact h4 r' hr'

/-- **Consume-once for the block's compact pairs**: if a run of `consume` calls and then `finish` accept, each of the
`count` pairs was consumed exactly once (the consumed indices are a permutation of `0 … count − 1`, one per call), and
no row was consumed twice. -/
theorem consume_once (first count : ℕ) (rows used : List ℕ) (h : consumeAll first count [] rows = some used)
    (hf : consumeFinish count used = true) :
    used.Perm (List.range count) ∧ used = rows.map (fun r => (r - first) / 2) ∧ rows.Nodup ∧ rows.length = count := by
  obtain ⟨h1, h2, h3, -⟩ := consumeAll_spec first count rows [] used h List.nodup_nil (by simp)
  simp only [List.nil_append] at h1
  have hperm : used.Perm (List.range count) := by
    rw [List.perm_ext_iff_of_nodup h2 List.nodup_range]
    intro a
    constructor
    · intro ha; exact List.mem_range.mpr (h3 a ha)
    · intro ha
      unfold consumeFinish at hf
      rw [List.all_eq_true] at hf
      simpa using hf a ha
  refine ⟨hperm, h1, ?_, ?_⟩
  · rw [h1] at h2; exact List.Nodup.of_map _ h2
  · have := hperm.length_eq
    rw [h1, List.length_map, List.length_range] at this
    exact this

/-! ## Consume-once: J's pairs (`PairOwner`, `StageHandle`) -/

/-- `StageHandle::take` (`joint_boundary.rs:239-249`): the stage's site for the lane (refused off schedule) must be
the owner's `next`; then `next` advances. -/
def pairTake (next : ℕ) (st : Stage) (ln : Lane) : Option ℕ :=
  match st.site ln with
  | some s => if s = next then some (next + 1) else none
  | none => none

/-- The takes of a whole run, from `next`. -/
def pairTakeAll : ℕ → List (Stage × Lane) → Option ℕ
  | n, [] => some n
  | n, p :: xs => (pairTake n p.1 p.2).bind fun n' => pairTakeAll n' xs

theorem pairTakeAll_spec (n m : ℕ) (xs : List (Stage × Lane)) (h : pairTakeAll n xs = some m) :
    m = n + xs.length ∧ ∀ i (hi : i < xs.length), (xs[i]).1.site (xs[i]).2 = some (n + i) := by
  induction xs generalizing n with
  | nil =>
    simp only [pairTakeAll, Option.some.injEq] at h
    subst h
    simp
  | cons p xs ih =>
    simp only [pairTakeAll] at h
    unfold pairTake at h
    cases hs : p.1.site p.2 with
    | none => rw [hs] at h; cases h
    | some s =>
      rw [hs] at h
      simp only at h
      split_ifs at h with hsn
      · simp only [Option.bind_some] at h
        obtain ⟨h1, h2⟩ := ih _ h
        refine ⟨by rw [h1]; simp; omega, ?_⟩
        intro i hi
        cases i with
        | zero => simpa [hsn] using hs
        | succ j =>
          have := h2 j (by simpa using hi)
          simp only [List.getElem_cons_succ]
          rw [this]
          congr 1
          omega
      · simp at h

/-- **Consume-once for J's pairs**: the takes of a run succeed and `PairOwner::finish` (`next = SITES`,
`joint_boundary.rs:234-236`) holds exactly when the takes are J's schedule, in order. So pair `s` is read exactly once,
by the terminal of site `s`. -/
theorem pairTakeAll_iff (xs : List (Stage × Lane)) : pairTakeAll 0 xs = some sites ↔ xs = siteSchedule := by
  constructor
  · intro h
    obtain ⟨hlen, hall⟩ := pairTakeAll_spec 0 sites xs h
    apply List.ext_getElem
    · rw [siteSchedule_length]; omega
    · intro i h1 h2
      have hs := hall i h1
      rw [zero_add, site_eq_some_iff, siteStage_getElem i h2] at hs
      exact (Option.some.inj hs).symm
  · rintro rfl
    decide

/-- The executable verdict of a run of takes then `finish`, with the place of the refusal (`none` = accepted;
`some i`, `i < n`: take `i` refused; `some n`: `finish` refused), as the agreement corpus records it. -/
def pairFirstRefusal : ℕ → List (Stage × Lane) → ℕ → Option ℕ
  | n, [], i => if n = sites then none else some i
  | n, p :: xs, i =>
    match pairTake n p.1 p.2 with
    | none => some i
    | some n' => pairFirstRefusal n' xs (i + 1)

theorem pairFirstRefusal_eq_none_iff' (n : ℕ) (xs : List (Stage × Lane)) (i : ℕ) :
    pairFirstRefusal n xs i = none ↔ pairTakeAll n xs = some sites := by
  induction xs generalizing n i with
  | nil =>
    simp only [pairFirstRefusal, pairTakeAll, Option.some.injEq]
    by_cases h : n = sites <;> simp [h]
  | cons p xs ih =>
    simp only [pairFirstRefusal, pairTakeAll]
    cases h : pairTake n p.1 p.2 with
    | none => simp
    | some n' => simp only [Option.bind_some]; exact ih n' (i + 1)

/-- **The corpus's executable for the pairs agrees with consume-once.** -/
theorem pairFirstRefusal_eq_none_iff (xs : List (Stage × Lane)) : pairFirstRefusal 0 xs 0 = none ↔ xs = siteSchedule := by
  rw [pairFirstRefusal_eq_none_iff', pairTakeAll_iff]

/-! ## J's pair is committed in J's last row -/

/-- `Layout::pack_owned` (`wide_claim.rs:89-120`) before its unused-word fill: the message words, then each site's
pair, in site order. -/
def packOwned {α : Type} (msg : List α) (masks : List (α × α)) : List α := msg ++ masks.flatMap fun m => [m.1, m.2]

theorem flatMap_pair_getElem? {α : Type} (masks : List (α × α)) (s : ℕ) (hs : s < masks.length) :
    (masks.flatMap fun m => [m.1, m.2])[2 * s]? = some (masks[s]).1 ∧
      (masks.flatMap fun m => [m.1, m.2])[2 * s + 1]? = some (masks[s]).2 := by
  induction masks generalizing s with
  | nil => simp at hs
  | cons m ms ih =>
    cases s with
    | zero => simp
    | succ s =>
      have h := ih s (by simpa using hs)
      have e1 : 2 * (s + 1) = 2 * s + 1 + 1 := by ring
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, e1, List.getElem?_cons_succ,
        List.getElem_cons_succ]
      exact h

/-- **The pair of site `s` sits at `maskPair s`**: after the `PLANES·WIDTH` message words, at `+ 2s` and `+ 2s + 1`,
in J's last row (`maskPair_row`). -/
theorem packOwned_pair {α : Type} (msg : List α) (masks : List (α × α)) (hmsg : msg.length = planes * width) (s : ℕ)
    (hs : s < masks.length) :
    (packOwned msg masks)[(maskPair s).1]? = some (masks[s]).1 ∧
      (packOwned msg masks)[(maskPair s).2]? = some (masks[s]).2 := by
  unfold packOwned maskPair
  simp only
  rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega), hmsg]
  have h1 : planes * width + 2 * s - planes * width = 2 * s := by omega
  have h2 : planes * width + 2 * s + 1 - planes * width = 2 * s + 1 := by omega
  rw [h1, h2]
  exact flatMap_pair_getElem? masks s hs

end ZK60.J
