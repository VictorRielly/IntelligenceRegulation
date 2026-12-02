/-
D63 for profile J (`w16b6j-dev-v1`), lane J4 (part 2): **J'S CENSUS**, proved equal to the Rust's accept/refuse
decision, and J's site schedule proved a bijection onto J's 54 sites in run order.

Read 2026-12-02 at head 201c336e5 (paths relative to `ops/zkp-mvp/gpu-metal/hashline/src/private_block/`; nothing
there is changed). Since J1's reading (974aab818) `joint_boundary.rs` gained `JointConfig` (J's constants now sit in
`JointConfig::SHIELD_3B`, `:51-64`) and the D55 fork mode (D90, the 8B J31 profile, not J); J's own path keeps the
same checks at new lines:
* `Stage::site` = `JointConfig::SHIELD_3B.site` (`:83-104`, the `has_endpoint_stages` branch `:84-91`);
* `StageIo::record` (`:425-445`, the `Sequential` arm `:431`): exactly ONE slice, the cube log fits `u32`, the
  coefficient becomes `coefficient·cd`;
* `ClaimCensus::push` (`:515-518`) = `validate_site_claim` (`:479-491`) then `push_site_claim` (`:520-528`):
  site on schedule, span `2^log` exists and `≤ WIDTH`, column aligned and `≤ WIDTH − span`, point length `= log`,
  `cm` canonical and nonzero (raw `is_zero`, `field.rs:197`), coefficient canonical and nonzero, value and every coordinate canonical; then
  site `=` the schedule's site `=` `next`;
* `ClaimCensus::into_wide` (`:532-548`): `next = SITES`, every record present, then `Layout::eval_claims`
  (`../../../wide/wide_claim.rs:147-175`, with `data_claim` `:122-142` and `split` `:192-208`).

What is proved here:
* `site_eq_some_iff`, `site_injective`, `site_lt`, `site_surjective`, `siteSchedule_nodup`: `Stage.site` is a
  bijection from the on-schedule (stage, lane) pairs onto `{0, …, 53}`, inverse `siteStage`;
* `foldlM_pushOne_isSome`, **`censusRun_isSome_iff`**: the executable census (the pushes then the finish, as
  `J.accept` runs them) accepts EXACTLY when J1's predicate `CensusOk` holds (the agreement J1 left to J4);
* `censusOk_schedule`: an accepted census's (stage, lane) sequence IS `siteSchedule` (out-of-order, skipped or
  repeated sites are refused);
* **`censusRun_wideOk`**: on an accepted census every check of `into_wide`'s `Layout::eval_claims` passes, so
  `into_wide` refuses nothing beyond the finish's count (the census predicate is the WHOLE decision);
* `pushAll_eq`, `pushAll_append`: `J.accept`'s per-stage pushes are one fold over the run's records;
* the record level: `stepIn`, `censusRunIn` (record then push, per terminal, then finish) and
  **`censusRunIn_isSome_iff`**: it accepts exactly when every terminal's `record` succeeds and `CensusOk` holds of the
  results; `firstRefusal` (the executable used by the agreement corpus, which also reports WHERE the run is refused)
  and `firstRefusal_eq_none_iff`.
-/
import ZK60Formal.JGeom

namespace ZK60.J

/-! ## The site schedule is a bijection onto `{0, …, 53}` -/

/-- The inverse of `Stage.site`: site 0 is IN-C's output, site 53 OUT-C's input, an odd site `2k + 1` block `k`'s
input, an even site `2(k + 1)` block `k`'s output. -/
def siteStage (s : ℕ) : Option (Stage × Lane) :=
  if s = 0 then some (.inC, .output)
  else if s = sites - 1 then some (.outC, .input)
  else if s < sites then
    if s % 2 = 1 then some (.block (s / 2), .input) else some (.block (s / 2 - 1), .output)
  else none

/-- **`Stage.site` and `siteStage` are inverse.** -/
theorem site_eq_some_iff (st : Stage) (ln : Lane) (s : ℕ) : st.site ln = some s ↔ siteStage s = some (st, ln) := by
  have hS : sites = 54 := rfl
  have hB : blocks = 26 := rfl
  unfold siteStage
  rw [hS]
  cases st with
  | inC =>
    cases ln with
    | input => simp only [Stage.site, reduceCtorEq, false_iff]; split_ifs <;> simp
    | output =>
      simp only [Stage.site, Option.some.injEq]
      constructor
      · rintro rfl; simp
      · intro h; split_ifs at h with h0 h1 h2 h3 <;> simp_all
  | outC =>
    cases ln with
    | input =>
      simp only [Stage.site, Option.some.injEq]
      rw [hS]
      constructor
      · rintro rfl; simp
      · intro h; split_ifs at h with h0 h1 h2 h3 <;> simp_all
    | output => simp only [Stage.site, reduceCtorEq, false_iff]; split_ifs <;> simp
  | block k =>
    cases ln with
    | input =>
      simp only [Stage.site, hB]
      constructor
      · intro h
        split_ifs at h with hk
        simp only [Option.some.injEq] at h
        subst h
        split_ifs <;> simp_all <;> omega
      · intro h
        split_ifs at h with h0 h1 h2 h3 <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq,
          Stage.block.injEq, and_false, false_and] at h
        split_ifs with hk <;> (try simp only [Option.some.injEq]) <;> omega
    | output =>
      simp only [Stage.site, hB]
      constructor
      · intro h
        split_ifs at h with hk
        simp only [Option.some.injEq] at h
        subst h
        split_ifs <;> simp_all <;> omega
      · intro h
        split_ifs at h with h0 h1 h2 h3 <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq,
          Stage.block.injEq, and_false, false_and] at h
        split_ifs with hk <;> (try simp only [Option.some.injEq]) <;> omega

/-- Two on-schedule (stage, lane) pairs with the same site are the same pair. -/
theorem site_injective {st st' : Stage} {ln ln' : Lane} {s : ℕ} (h : st.site ln = some s) (h' : st'.site ln' = some s) :
    st = st' ∧ ln = ln' := by
  rw [site_eq_some_iff] at h h'
  rw [h] at h'
  simp only [Option.some.injEq, Prod.mk.injEq] at h'
  exact h'

/-- Every scheduled site is one of J's 54. -/
theorem site_lt {st : Stage} {ln : Lane} {s : ℕ} (h : st.site ln = some s) : s < sites := by
  rw [site_eq_some_iff] at h
  have hS : sites = 54 := rfl
  unfold siteStage at h
  rw [hS] at h ⊢
  split_ifs at h <;> omega

/-- Every one of J's 54 sites is some stage's. -/
theorem site_surjective (s : ℕ) (hs : s < sites) : ∃ (st : Stage) (ln : Lane), st.site ln = some s := by
  obtain ⟨⟨st, ln⟩, hp⟩ : ∃ p, siteStage s = some p := by
    have hS : sites = 54 := rfl
    unfold siteStage
    rw [hS] at hs ⊢
    split_ifs <;> exact ⟨_, rfl⟩
  exact ⟨st, ln, (site_eq_some_iff st ln s).mpr hp⟩

/-- `siteStage` read along the sites is the schedule. -/
theorem siteStage_range : (List.range sites).map siteStage = siteSchedule.map some := by decide

theorem siteSchedule_length : siteSchedule.length = sites := by decide

theorem siteStage_getElem (i : ℕ) (hi : i < siteSchedule.length) : siteStage i = some siteSchedule[i] := by
  have h := congrArg (fun l => l[i]?) siteStage_range
  simp only [List.getElem?_map, List.getElem?_range (by rw [siteSchedule_length] at hi; exact hi),
    List.getElem?_eq_getElem hi, Option.map_some] at h
  exact Option.some.inj h

/-- The schedule lists every on-schedule pair once. -/
theorem siteSchedule_nodup : siteSchedule.Nodup := by decide

/-! ## The executable census equals J1's predicate -/

/-- One push of a run's record `(stage, lane, record)`. -/
def pushOne (c : Census) (p : Stage × Lane × TermClaim) : Option Census := censusPush c p.1 p.2.1 p.2.2

theorem pushOne_eq_some {c c' : Census} {p : Stage × Lane × TermClaim} :
    pushOne c p = some c' ↔ ∃ s, p.1.site p.2.1 = some s ∧ SiteClaimOk c.length s p.2.2 ∧ c' = c ++ [(s, p.2.2)] := by
  unfold pushOne censusPush
  cases h : p.1.site p.2.1 with
  | none => simp
  | some s =>
    by_cases hs : SiteClaimOk c.length s p.2.2
    · simp only [hs, ↓reduceIte, Option.some.injEq, true_and, exists_eq_left']
      exact eq_comm
    · simp [hs]

theorem foldlM_pushOne_length (ps : List (Stage × Lane × TermClaim)) (c c' : Census)
    (h : ps.foldlM pushOne c = some c') : c'.length = c.length + ps.length := by
  induction ps generalizing c with
  | nil =>
    simp only [List.foldlM_nil] at h
    cases h
    simp
  | cons p ps ih =>
    rw [List.foldlM_cons] at h
    cases hp : pushOne c p with
    | none => rw [hp] at h; cases h
    | some c1 =>
      rw [hp] at h
      obtain ⟨s, -, -, rfl⟩ := pushOne_eq_some.mp hp
      have := ih _ h
      simp only [List.length_append, List.length_cons, List.length_nil] at this ⊢
      omega

/-- **The pushes accept exactly when each record is at its stage's scheduled site, that site is the next one, and the
record passes every check.** -/
theorem foldlM_pushOne_isSome (ps : List (Stage × Lane × TermClaim)) (c : Census) :
    (ps.foldlM pushOne c).isSome = true ↔
      ∀ i (h : i < ps.length), ∃ s, (ps[i]).1.site (ps[i]).2.1 = some s ∧ SiteClaimOk (c.length + i) s (ps[i]).2.2 := by
  induction ps generalizing c with
  | nil => simp
  | cons p ps ih =>
    rw [List.foldlM_cons]
    cases hp : pushOne c p with
    | none =>
      simp only [Option.bind_eq_bind, Option.bind_none, Option.isSome_none, Bool.false_eq_true, false_iff]
      intro hall
      obtain ⟨s, hs, hok⟩ := hall 0 (by simp)
      have : pushOne c p = some (c ++ [(s, p.2.2)]) := pushOne_eq_some.mpr ⟨s, hs, by simpa using hok, rfl⟩
      rw [hp] at this
      cases this
    | some c1 =>
      obtain ⟨s, hs, hok, rfl⟩ := pushOne_eq_some.mp hp
      simp only [Option.bind_eq_bind, Option.bind_some]
      rw [ih]
      constructor
      · intro hall i hi
        cases i with
        | zero => exact ⟨s, hs, by simpa using hok⟩
        | succ j =>
          obtain ⟨s', h1, h2⟩ := hall j (by simpa using hi)
          refine ⟨s', by simpa using h1, ?_⟩
          have : (c ++ [(s, p.2.2)]).length + j = c.length + (j + 1) := by simp; omega
          rw [← this]
          simpa using h2
      · intro hall j hj
        obtain ⟨s', h1, h2⟩ := hall (j + 1) (by simpa using hj)
        refine ⟨s', by simpa using h1, ?_⟩
        have : (c ++ [(s, p.2.2)]).length + j = c.length + (j + 1) := by simp; omega
        rw [this]
        simpa using h2

/-- The census of a whole run: the pushes in run order from the empty census, then `into_wide`'s count. -/
def censusRun (ps : List (Stage × Lane × TermClaim)) : Option Census := ps.foldlM pushOne [] >>= censusFinish

/-- **The executable census accepts exactly when J1's `CensusOk` holds.** -/
theorem censusRun_isSome_iff (ps : List (Stage × Lane × TermClaim)) : (censusRun ps).isSome = true ↔ CensusOk ps := by
  unfold censusRun CensusOk
  cases hf : ps.foldlM pushOne [] with
  | none =>
    simp only [Option.bind_eq_bind, Option.bind_none, Option.isSome_none, Bool.false_eq_true, false_iff, not_and]
    intro _ hall
    have := (foldlM_pushOne_isSome ps []).mpr (by simpa using hall)
    rw [hf] at this
    cases this
  | some c =>
    have hlen := foldlM_pushOne_length ps [] c hf
    have hall := (foldlM_pushOne_isSome ps []).mp (by rw [hf]; rfl)
    simp only [Option.bind_eq_bind, Option.bind_some, censusFinish, List.length_nil, zero_add] at hlen hall ⊢
    by_cases h : c.length = sites
    · simp only [h, ↓reduceIte, Option.isSome_some, true_iff]
      exact ⟨by omega, hall⟩
    · simp only [h, ↓reduceIte, Option.isSome_none, Bool.false_eq_true, false_iff, not_and]
      intro h'
      exact absurd (by omega) h

/-- **An accepted census was pushed in exactly the schedule's order.** -/
theorem censusOk_schedule (ps : List (Stage × Lane × TermClaim)) (h : CensusOk ps) :
    ps.map (fun p => (p.1, p.2.1)) = siteSchedule := by
  obtain ⟨hlen, hall⟩ := h
  apply List.ext_getElem
  · rw [List.length_map, hlen, siteSchedule_length]
  · intro i h1 h2
    obtain ⟨s, hs, hok⟩ := hall i (by simpa using h1)
    have hsi : s = i := hok.1.2.1
    subst hsi
    rw [site_eq_some_iff, siteStage_getElem s h2] at hs
    simp only [Option.some.injEq] at hs
    simp [hs]

/-! ## `into_wide` refuses nothing more -/

/-- **Every check of `Layout::eval_claims` (`wide_claim.rs:147-175`), `data_claim` (`:122-142`) and `split`
(`:192-208`) on the finished census**, the census's `(site, record)` list in order: the count is `SITES`; each
ordinal is a site (`mask_pair`) and appears once (`used`); `cm` canonical and nonzero; the record's span
`[row·WIDTH + column, … + 2^log)` lies inside the `PLANES·WIDTH` message words (`Bounds`); the point has `log`
coordinates (`Arity`); the coefficient and coordinates are canonical. (`data_claim`'s one part is never empty and
carries a point, by construction in `into_wide`.) -/
def WideOk (c : Census) : Prop :=
  c.length = sites ∧ (c.map Prod.fst).Nodup ∧
    ∀ x ∈ c, x.1 < sites ∧ canonical x.2.mask ∧ x.2.mask ≠ (0, 0) ∧
      wideOffset x.1 x.2 + 2 ^ x.2.logSize ≤ planes * width ∧ x.2.point.length = x.2.logSize ∧
      canonical x.2.coef ∧ ∀ y ∈ x.2.point, canonical y

/-- The census invariant: entry `j` sits at site `j` and passed `push`'s checks. -/
def CensusInv (c : Census) : Prop := ∀ j (h : j < c.length), SiteClaimOk j (c[j]).1 (c[j]).2

theorem pushOne_inv {c c' : Census} {p : Stage × Lane × TermClaim} (hc : CensusInv c) (h : pushOne c p = some c') :
    CensusInv c' := by
  obtain ⟨s, -, hok, rfl⟩ := pushOne_eq_some.mp h
  intro j hj
  simp only [List.length_append, List.length_cons, List.length_nil] at hj
  by_cases hjc : j < c.length
  · rw [List.getElem_append_left hjc]
    exact hc j hjc
  · have hjeq : j = c.length := by omega
    subst hjeq
    rw [List.getElem_append_right (le_refl _)]
    simpa using hok

theorem foldlM_pushOne_inv (ps : List (Stage × Lane × TermClaim)) (c c' : Census) (hc : CensusInv c)
    (h : ps.foldlM pushOne c = some c') : CensusInv c' := by
  induction ps generalizing c with
  | nil =>
    simp only [List.foldlM_nil] at h
    cases h
    exact hc
  | cons p ps ih =>
    rw [List.foldlM_cons] at h
    cases hp : pushOne c p with
    | none => rw [hp] at h; cases h
    | some c1 =>
      rw [hp] at h
      exact ih c1 (pushOne_inv hc hp) h

theorem censusInv_nil : CensusInv [] := fun j hj => absurd hj (by simp)

/-- A census of 54 entries with the invariant passes every `eval_claims` check. -/
theorem wideOk_of_inv (c : Census) (hlen : c.length = sites) (hinv : CensusInv c) : WideOk c := by
  have hfst : c.map Prod.fst = List.range c.length := by
    apply List.ext_getElem
    · simp
    · intro j h1 h2
      simp only [List.getElem_map, List.getElem_range]
      exact (hinv j (by simpa using h1)).1.2.1
  refine ⟨hlen, by rw [hfst]; exact List.nodup_range, ?_⟩
  intro x hx
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
  obtain ⟨hspan, hsj, halign, hcol, hpt, hcm, hcm0, hcoef, hval, hpts⟩ := (hinv j hj).1
  have hjs : (c[j]).1 < sites := by rw [hsj, ← hlen]; exact hj
  refine ⟨hjs, hcm, hcm0, ?_, hpt, hcoef, hpts⟩
  unfold wideOffset siteRow
  have hW : width = 524288 := rfl
  have hP : planes = 27 := rfl
  have hS : sites = 54 := rfl
  rw [hW] at hspan hcol ⊢
  rw [hP]
  rw [hS] at hjs
  generalize 2 ^ (c[j]).2.logSize = n at hspan hcol ⊢
  omega

/-- **On an accepted census `into_wide`'s `Layout::eval_claims` refuses nothing**: the census predicate is the
whole accept/refuse decision of the census. -/
theorem censusRun_wideOk (ps : List (Stage × Lane × TermClaim)) (c : Census) (h : censusRun ps = some c) : WideOk c := by
  unfold censusRun at h
  cases hf : ps.foldlM pushOne [] with
  | none => rw [hf] at h; cases h
  | some c0 =>
    rw [hf] at h
    simp only [Option.bind_eq_bind, Option.bind_some, censusFinish] at h
    split_ifs at h with hlen
    cases h
    exact wideOk_of_inv c hlen (foldlM_pushOne_inv ps [] c censusInv_nil hf)

/-! ## The stages' pushes are one fold over the run -/

theorem pushAll_eq (c : Census) (st : Stage) (recs : List (Lane × TermClaim)) :
    pushAll c st recs = (recs.map fun r => (st, r.1, r.2)).foldlM pushOne c := by
  rw [List.foldlM_map]
  rfl

theorem pushAll_append (ps qs : List (Stage × Lane × TermClaim)) (c : Census) :
    (ps ++ qs).foldlM pushOne c = ps.foldlM pushOne c >>= fun c' => qs.foldlM pushOne c' :=
  List.foldlM_append

/-! ## The record level: from the terminal's raw values -/

/-- One IO terminal as its stage's slot hands it to `StageIo::record` (`argument.rs:2366`, `token_io.rs:1150`):
the stage (the capability's), the lane, the terminal's slices `(offset, coefficient)`, its cube log, its claim
point, `cd`, `cm` and the masked terminal value, each `Fp2` as its two raw limbs. -/
structure TermIn where
  stage : Stage
  lane : Lane
  slices : List (ℕ × Word2)
  log : ℕ
  point : List Word2
  cd : Word2
  cm : Word2
  value : Word2
  deriving DecidableEq, Repr

/-- `record` of a terminal, tagged with its stage and lane. -/
def recordIn (mul : Word2 → Word2 → Word2) (x : TermIn) : Option (Stage × Lane × TermClaim) :=
  (record mul x.slices x.log x.point x.cd x.cm x.value).map fun t => (x.stage, x.lane, t)

/-- One terminal's census step: `StageIo::record` then `ClaimCensus::push`. -/
def stepIn (mul : Word2 → Word2 → Word2) (c : Census) (x : TermIn) : Option Census :=
  recordIn mul x >>= pushOne c

/-- The census of a run from its terminals, in run order, then `into_wide`'s count. -/
def censusRunIn (mul : Word2 → Word2 → Word2) (xs : List TermIn) : Option Census :=
  xs.foldlM (stepIn mul) [] >>= censusFinish

theorem foldlM_stepIn (mul : Word2 → Word2 → Word2) (xs : List TermIn) (c : Census) :
    xs.foldlM (stepIn mul) c = xs.mapM (recordIn mul) >>= fun ps => ps.foldlM pushOne c := by
  induction xs generalizing c with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldlM_cons, List.mapM_cons]
    have hstep : stepIn mul c x = recordIn mul x >>= pushOne c := rfl
    rw [hstep]
    cases hx : recordIn mul x with
    | none => simp
    | some p =>
      cases hp : pushOne c p with
      | none => cases hm : xs.mapM (recordIn mul) <;> simp [hp]
      | some c1 =>
        have ih1 := ih c1
        cases hm : xs.mapM (recordIn mul) <;> simp_all

/-- **The census on raw terminals accepts exactly when every terminal's `record` succeeds and J1's `CensusOk` holds
of the records.** -/
theorem censusRunIn_isSome_iff (mul : Word2 → Word2 → Word2) (xs : List TermIn) :
    (censusRunIn mul xs).isSome = true ↔ ∃ ps, xs.mapM (recordIn mul) = some ps ∧ CensusOk ps := by
  unfold censusRunIn
  rw [foldlM_stepIn]
  cases hm : xs.mapM (recordIn mul) with
  | none => simp
  | some ps =>
    simp only [Option.bind_eq_bind, Option.bind_some, Option.some.injEq, exists_eq_left']
    rw [← censusRun_isSome_iff]
    rfl

/-- **The executable verdict with the place of the refusal**: `none` = accepted; `some i` with `i < n` = refused at
terminal `i` (its `record` or its `push`); `some n` = refused by `into_wide`'s count. -/
def firstRefusal (mul : Word2 → Word2 → Word2) : Census → List TermIn → ℕ → Option ℕ
  | c, [], i => if c.length = sites then none else some i
  | c, x :: xs, i =>
    match stepIn mul c x with
    | none => some i
    | some c' => firstRefusal mul c' xs (i + 1)

theorem firstRefusal_eq_none_iff' (mul : Word2 → Word2 → Word2) (xs : List TermIn) (c : Census) (i : ℕ) :
    firstRefusal mul c xs i = none ↔ (xs.foldlM (stepIn mul) c >>= censusFinish).isSome = true := by
  induction xs generalizing c i with
  | nil =>
    simp only [firstRefusal, List.foldlM_nil]
    by_cases h : c.length = sites <;> simp [censusFinish, h]
  | cons x xs ih =>
    simp only [firstRefusal, List.foldlM_cons]
    cases h : stepIn mul c x with
    | none => simp
    | some c' => simp only [Option.bind_eq_bind, Option.bind_some]; exact ih c' (i + 1)

/-- **The corpus's executable agrees with the census.** -/
theorem firstRefusal_eq_none_iff (mul : Word2 → Word2 → Word2) (xs : List TermIn) :
    firstRefusal mul [] xs 0 = none ↔ ∃ ps, xs.mapM (recordIn mul) = some ps ∧ CensusOk ps := by
  rw [firstRefusal_eq_none_iff', ← censusRunIn_isSome_iff]
  rfl

/-! ## Two geometry refusals around the census, as predicates

They sit inside `J.accept`'s abstract decoders (`RunSteps.decodeFrame`, `.decodeIn`, `.decodeOut`); stated here so the
census's place in the run is explicit: the frames the census's block pushes come from are exactly segments `1 … 26`,
and the two endpoint segments are `0` (with one close) and `27` (with none). -/

/-- `BlockFrame::limit`'s geometry refusal (`wire/joint.rs:73-75`): the frame's index is a block's, `1 … BLOCKS`, and
its layout is the compact /2 one. -/
def FrameGeomOk (index : ℕ) (rev2 : Bool) : Prop := 1 ≤ index ∧ index ≤ blocks ∧ rev2 = true

/-- `StageSegGeom::joint_openings`' geometry refusal (`token_io/compact_wire/joint.rs:16-20`): the run's segment count,
the joint magic, no boundary root, index `0` with one close (IN-C) or `OUT_INDEX` with none (OUT-C). -/
def EndpointGeomOk (total : ℕ) (magicOk hasBRoot : Bool) (index closes : ℕ) (incoming : Bool) : Prop :=
  total = segments ∧ magicOk = true ∧ hasBRoot = false ∧ index = (if incoming then 0 else outIndex) ∧
    closes = (if incoming then 1 else 0)

/-- The block loop of `J.accept` reads frame `k + 1` for block `k`: exactly the indices `BlockFrame::limit` admits. -/
theorem frameGeom_iff (k : ℕ) : FrameGeomOk (k + 1) true ↔ k < blocks := by
  unfold FrameGeomOk
  simp only [and_true]
  omega

/-- The segments are partitioned: `0` (IN-C), `1 … 26` (the blocks), `27` (OUT-C). -/
theorem segments_partition (i : ℕ) (hi : i < segments) :
    i = 0 ∨ FrameGeomOk i true ∨ i = outIndex := by
  have h1 : segments = 28 := rfl
  have h2 : outIndex = 27 := rfl
  have h3 : blocks = 26 := rfl
  unfold FrameGeomOk
  rw [h1] at hi
  rw [h2, h3]
  simp only [and_true]
  omega

end ZK60.J
