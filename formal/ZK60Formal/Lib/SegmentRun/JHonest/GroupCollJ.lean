/-
FINDING 9 of the J8 lane record (coordinator ruling: option (a)), the generic part.

`checkOpeningExec` refuses unless `openingGroupsAt` finds exactly the schedule's number of groups; a group is a
point-column key (`partKeyAt` of the claim's first part). When two of the schedule's groups get the same key (their
points coincide), the groups merge and the honest run is refused. That is a random event, so the honest-cursor clause
`gs.length = groups` is weakened to "unless two designated keys collide", and the collision goes to a charged site.

* `keyOf logN c`: the key `openingGroupsAt` files claim `c` under.
* `openingGroupsAt_spec`: on success the group keys are duplicate-free and are exactly the claims' keys.
* **`groupCount_or_coll`**: given `m` designated keys `reps` covering every claim's key (each designated key held by
  some claim), the group count is `m`, or two different designated keys are equal.
* `groupCount_of_inj`: with pairwise distinct designated keys the count is `m` (the honest branch).
* `checkOpening_refuses_of_count`: a count different from the schedule's refuses (after a passing audit).
* `collExtractor pairOf`: the collision site. Squeeze point: the transcript before the later group's fresh key draw;
  context: the earlier group's value (fixed before that point); bad set: that one value; `boundK = 1` (the per-value
  cost of kind 1). `extractorFires_coll`: a draw equal to the context value fires the site.

Non-vacuity: two claims at distinct keys give two groups (the count matches); at equal keys they give one group, the
collision disjunct holds, a schedule of two refuses, and the collision site's bad set holds the colliding value.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.InstalledCover28Base

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JHonest.GroupCollJ

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Circuit
open ZK60.ProtocolClassify ZK60.HonestClassify
open ZK60.Lib.SegmentRun
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28Base

private noncomputable instance instFintypeFpG : Fintype Fp :=
  Fintype.ofEquiv UInt64 ⟨Fp.mk, Fp.v, fun ⟨_⟩ => rfl, fun _ => rfl⟩

private noncomputable instance instFintypeFp2G : Fintype Fp2 :=
  Fintype.ofEquiv (Fp × Fp) ⟨fun p => ⟨p.1, p.2⟩, fun a => (a.c0, a.c1), fun ⟨_, _⟩ => rfl, fun ⟨_, _⟩ => rfl⟩

/-! ## 1. The group keys -/

/-- The key `openingGroupsAt` files a claim under. -/
def keyOf (logN : ℕ) (c : Block.ZClaim) : List Fp2 × ℕ × ℕ :=
  partKeyAt (c.parts.headD ⟨0, 0, Fp2.zero, []⟩) logN

theorem bumpKey_mem (key k : List Fp2 × ℕ × ℕ) :
    ∀ gs : List ((List Fp2 × ℕ × ℕ) × ℕ), k ∈ (bumpKey key gs).map Prod.fst ↔ k = key ∨ k ∈ gs.map Prod.fst
  | [] => by simp [bumpKey]
  | (k0, c) :: rest => by
    unfold bumpKey
    by_cases h : k0 = key
    · subst h; simp only [↓reduceIte, List.map_cons, List.mem_cons]; tauto
    · simp only [h, ↓reduceIte, List.map_cons, List.mem_cons]
      rw [bumpKey_mem key k rest]; tauto

theorem bumpKey_nodup (key : List Fp2 × ℕ × ℕ) :
    ∀ gs : List ((List Fp2 × ℕ × ℕ) × ℕ), (gs.map Prod.fst).Nodup → ((bumpKey key gs).map Prod.fst).Nodup
  | [] => fun _ => by simp [bumpKey]
  | (k0, c) :: rest => fun h => by
    unfold bumpKey
    by_cases hk : k0 = key
    · subst hk; simpa using h
    · simp only [hk, ↓reduceIte, List.map_cons, List.nodup_cons] at h ⊢
      refine ⟨fun hm => ?_, bumpKey_nodup key rest h.2⟩
      rcases (bumpKey_mem key k0 rest).mp hm with h1 | h1
      · exact hk h1
      · exact h.1 h1

private theorem foldSpec (logN : ℕ) :
    ∀ (cl : List Block.ZClaim) (init gs : List ((List Fp2 × ℕ × ℕ) × ℕ)),
      (init.map Prod.fst).Nodup →
      cl.foldlM (fun gs c =>
        let key := partKeyAt (c.parts.headD ⟨0, 0, Fp2.zero, []⟩) logN
        if c.parts.any (fun p => partKeyAt p logN ≠ key) then
          (throw "private block: claim parts with different column weights" : Except String _)
        else pure (bumpKey key gs)) init = .ok gs →
      (gs.map Prod.fst).Nodup ∧ ∀ k, k ∈ gs.map Prod.fst ↔ k ∈ init.map Prod.fst ∨ k ∈ cl.map (keyOf logN)
  | [], init, gs, hn, h => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at h
    subst h; exact ⟨hn, fun k => by simp⟩
  | c :: cl, init, gs, hn, h => by
    rw [List.foldlM_cons] at h
    by_cases hb : (c.parts.any (fun p => partKeyAt p logN ≠ partKeyAt (c.parts.headD ⟨0, 0, Fp2.zero, []⟩) logN)) = true
    · simp only [hb, ↓reduceIte] at h; cases h
    · simp only [hb, ↓reduceIte, Bool.false_eq_true] at h
      obtain ⟨h1, h2⟩ := foldSpec logN cl _ gs (bumpKey_nodup _ init hn) h
      refine ⟨h1, fun k => ?_⟩
      rw [h2 k, bumpKey_mem]
      simp only [List.map_cons, List.mem_cons, keyOf]
      tauto

/-- **On success, the group keys are duplicate-free and are exactly the claims' keys.** -/
theorem openingGroupsAt_spec (cl : List Block.ZClaim) (logN : ℕ) (gs : List ((List Fp2 × ℕ × ℕ) × ℕ))
    (h : openingGroupsAt cl logN = .ok gs) :
    (gs.map Prod.fst).Nodup ∧ ∀ k, k ∈ gs.map Prod.fst ↔ k ∈ cl.map (keyOf logN) := by
  obtain ⟨h1, h2⟩ := foldSpec logN cl [] gs (by simp) h
  exact ⟨h1, fun k => by rw [h2 k]; simp⟩

/-! ## 2. Count or collision -/

/-- **The group count is the number of designated keys, or two designated keys collide.** -/
theorem groupCount_or_coll (cl : List Block.ZClaim) (logN : ℕ) (gs : List ((List Fp2 × ℕ × ℕ) × ℕ))
    (h : openingGroupsAt cl logN = .ok gs) (m : ℕ) (reps : Fin m → List Fp2 × ℕ × ℕ)
    (hcov : ∀ c ∈ cl, ∃ i, keyOf logN c = reps i) (hheld : ∀ i, ∃ c ∈ cl, keyOf logN c = reps i) :
    gs.length = m ∨ ∃ i j, i ≠ j ∧ reps i = reps j := by
  classical
  obtain ⟨hnd, hmem⟩ := openingGroupsAt_spec cl logN gs h
  by_cases hinj : Function.Injective reps
  · left
    have hset : (gs.map Prod.fst).toFinset = Finset.univ.image reps := by
      ext k
      simp only [List.mem_toFinset, Finset.mem_image, Finset.mem_univ, true_and]
      rw [hmem k, List.mem_map]
      constructor
      · rintro ⟨c, hc, rfl⟩
        obtain ⟨i, hi⟩ := hcov c hc
        exact ⟨i, hi.symm⟩
      · rintro ⟨i, rfl⟩
        exact hheld i
    have h1 := List.toFinset_card_of_nodup hnd
    rw [hset, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin, List.length_map] at h1
    exact h1.symm
  · right
    simp only [Function.Injective, not_forall] at hinj
    obtain ⟨i, j, heq, hne⟩ := hinj
    exact ⟨i, j, hne, heq⟩

/-- **The honest branch**: distinct designated keys give the schedule's count. -/
theorem groupCount_of_inj (cl : List Block.ZClaim) (logN : ℕ) (gs : List ((List Fp2 × ℕ × ℕ) × ℕ))
    (h : openingGroupsAt cl logN = .ok gs) (m : ℕ) (reps : Fin m → List Fp2 × ℕ × ℕ)
    (hcov : ∀ c ∈ cl, ∃ i, keyOf logN c = reps i) (hheld : ∀ i, ∃ c ∈ cl, keyOf logN c = reps i)
    (hinj : ∀ i j, i ≠ j → reps i ≠ reps j) : gs.length = m := by
  rcases groupCount_or_coll cl logN gs h m reps hcov hheld with h1 | ⟨i, j, hne, heq⟩
  · exact h1
  · exact absurd heq (hinj i j hne)

/-- **A count other than the schedule's refuses** (after a passing audit). -/
theorem checkOpening_refuses_of_count (H : HIn → Dig) (g : OpenGeom) (logN : ℕ) (cl : List Block.ZClaim) (t : Tr)
    (gs : List ((List Fp2 × ℕ × ℕ) × ℕ))
    (haud : auditClaims cl (2 ^ logN) g.rows g.siteRows g.sumRows g.prox = .ok ())
    (h : openingGroupsAt cl logN = .ok gs) (hne : gs.length ≠ g.groups) :
    ∃ e, checkOpeningExec H g logN cl t = .error e := by
  unfold checkOpeningExec
  simp only [haud, h, Bind.bind, Except.bind, ne_eq, hne, not_false_eq_true, ↓reduceIte]
  exact ⟨_, rfl⟩

/-! ## 3. The collision site -/

/-- **The collision site.** `pairOf s` gives the squeeze point of the later group's fresh key draw and the earlier
group's value there (fixed before that point); the site fires when the draw equals it. One bad value. -/
noncomputable def collExtractor (pairOf : NativeWiring.NativeSample → Option (Tr × Fp2)) : SiteExtractor where
  PreCtx := Fp2
  trOf s := (pairOf s).map Prod.fst
  prevOf s := (pairOf s).map Prod.snd
  bad v := {v.toK shdP_U}
  boundK := 1
  card_le _ := by simp

/-- **An equal draw fires the collision site.** -/
theorem extractorFires_coll (P : NativeWiring.ShieldInstance) (pairOf : NativeWiring.NativeSample → Option (Tr × Fp2))
    (s : NativeWiring.NativeSample) (tr : Tr) (v : Fp2) (hp : pairOf s = some (tr, v))
    (heq : challengeFp2Of (P.H (squeezeIn tr)) = v) :
    extractorFires P (collExtractor pairOf) s := by
  refine ⟨tr, v, by simp [collExtractor, hp], by simp [collExtractor, hp], ?_⟩
  simp only [collExtractor, Finset.mem_singleton, heq]

/-- The collision site's cost is a kind-1 site's: one value. -/
theorem collExtractor_bound (pairOf : NativeWiring.NativeSample → Option (Tr × Fp2)) :
    (collExtractor pairOf).boundK ≤ kPer gP (2 ^ 17) (2 ^ 20) 1 := le_refl _

/-! ## Non-vacuity -/

/-- Two toy claims, one part each, at points `[a]`, `[b]` (log size `1 = logN`: the key is the point). -/
def toyCl (a b : Fp2) : List Block.ZClaim :=
  [⟨[⟨0, 1, Fp2.one, [a]⟩], Fp2.zero⟩, ⟨[⟨4, 1, Fp2.one, [b]⟩], Fp2.zero⟩]

/-- The toy keys. -/
def toyReps (a b : Fp2) : Fin 2 → List Fp2 × ℕ × ℕ := fun i => if i.val = 0 then ([a], 0, 2) else ([b], 0, 2)

theorem toy_groups (a b : Fp2) :
    openingGroupsAt (toyCl a b) 1 = .ok (bumpKey ([b], 0, 2) (bumpKey ([a], 0, 2) [])) := by
  simp [openingGroupsAt, toyCl, partKeyAt, List.foldlM, pure, Except.pure, Bind.bind, Except.bind]

/-- Non-vacuity. Fixture: the toy claims at keys `[1]`, `[0]`. Both branches: at distinct keys the count is the
schedule's `2`; at equal keys `[1]`, `[1]` the count is `1`, the collision disjunct holds, and the collision site's
bad set holds the colliding value (failure control). -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Fp2 × Fp2
  premises x := x = (Fp2.one, Fp2.zero)
  honestAccepts x :=
    (∀ gs, openingGroupsAt (toyCl x.1 x.2) 1 = .ok gs → gs.length = 2) ∧
    (∀ gs, openingGroupsAt (toyCl x.1 x.1) 1 = .ok gs → gs.length ≠ 2) ∧
    (∃ i j, i ≠ j ∧ toyReps x.1 x.1 i = toyReps x.1 x.1 j) ∧
    x.1.toK shdP_U ∈ (collExtractor (fun _ => none)).bad x.1

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  refine ⟨_, rfl, ?_, ?_, ⟨0, 1, by decide, rfl⟩, by simp [collExtractor]⟩
  · intro gs h
    rw [toy_groups] at h
    cases h
    decide +kernel
  · intro gs h
    rw [toy_groups] at h
    cases h
    decide +kernel

end ZK60.Lib.SegmentRun.JHonest.GroupCollJ
