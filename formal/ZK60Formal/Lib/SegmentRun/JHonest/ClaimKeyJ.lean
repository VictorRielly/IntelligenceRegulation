/-
FINDING 9 of the J8 lane record (ruling (a)), the inhabitation part, generic: the opening-group keys of the claims an
honest stage loop pushes.

* `coordVal`, `claimPoint_eq`: `claimPoint` is a map of the table's coordinates.
* `symKey N p`: a private table's key at row width `2^N`, symbolic in `ρ` (coordinate tail, column window);
  `evalKey`. **`buildClaim_key`**: a claim built from a table that passes `privOkB` (nonempty slices, and below a row
  every slice in the head's column) has key `evalKey ρ (symKey N p)`, and every part carries that key (`Uniform`).
* `pushedSyms`: the symbolic keys a slot's claims loop pushes to one commitment (the selected lane's IO table is
  recorded, not pushed). **`jSlotClaims_keys`**: J's claims loop appends exactly claims with those keys, all uniform.
* **`advance_claims`**: one step of J's loop appends one record `r` and runs the claims loop at `r.ρ` on the slot's
  accepted definition (at the drawn challenges).
* `repSym`: a designated key's symbolic form; `repKey_eval`, `repKey_snoc_old`, `repKey_snoc_new`.
* `KeyInv`: every claim so far is uniform and keyed by a designated key of an earlier slot, and every designated key
  of an earlier slot is held. **`keyInv_step`**; **`loop_keyInv`**: through the whole loop, from slot-wise symbolic
  facts (`SlotKeysOk`).
* **`opening_groups`**: covered, held and uniform claims give `openingGroupsAt` success, the count-or-collision
  disjunct (`CollFireJ.KeyColl`) and the count sum.

Non-vacuity: a one-slice table of log `12` at row log `12` passes `privOkB` and has the `long` key's symbolic form;
failure control: a table with no slice fails `privOkB`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.CollFireJ

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JHonest.ClaimKeyJ

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Run
open ZK60.HonestClassify (SlotData slotProve)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.OwnedSchedule
open ZK60.Lib.SegmentRun.JHonest.GroupCollJ (keyOf groupCount_or_coll)
open ZK60.Lib.SegmentRun.JHonest.CollLoopJ (rhoAt rhoAt_congr)
open ZK60.Lib.SegmentRun.JHonest.CollSiteJ (RepK repKey rhoSeg)
open ZK60.J.Blk (ioLane jSlotClaims recordOf)

deriving instance DecidableEq for ZK60.Exec.Block.Coord

/-! ## 1. The key of a built claim -/

/-- A coordinate's value at `ρ` (`claimPoint`'s map). -/
def coordVal (rho : List Fp2) : Coord → Fp2
  | .rho k => rho.getD k Fp2.zero
  | .flip k => Fp2.one.sub (rho.getD k Fp2.zero)
  | .fixed v => v

theorem claimPoint_eq (p : Priv) (rho : List Fp2) : claimPoint p rho = p.coords.map (coordVal rho) := by
  unfold claimPoint
  congr 1

/-- A symbolic key: coordinate tail, column offset, column width. -/
abbrev SymKey := List Coord × ℕ × ℕ

/-- **A private table's key at row width `2^N`**, symbolic in `ρ`. -/
def symKey (N : ℕ) (p : Priv) : SymKey :=
  (p.coords.drop (p.log - N), if N ≤ p.log then 0 else (p.slices.headD (0, Fp2.zero)).1 % 2 ^ N,
    if N ≤ p.log then 2 ^ N else 2 ^ p.log)

theorem symKey_ge (N : ℕ) (p : Priv) (h : N ≤ p.log) : symKey N p = (p.coords.drop (p.log - N), 0, 2 ^ N) := by
  simp [symKey, h]

/-- A symbolic key at `ρ`. -/
def evalKey (rho : List Fp2) (k : SymKey) : List Fp2 × ℕ × ℕ := (k.1.map (coordVal rho), k.2)

/-- The table has a slice, and below a row every slice is in the head's column. -/
def privOkB (N : ℕ) (p : Priv) : Bool :=
  !p.slices.isEmpty &&
    (decide (N ≤ p.log) || p.slices.all (fun sc => sc.1 % 2 ^ N == (p.slices.headD (0, Fp2.zero)).1 % 2 ^ N))

theorem privOkB_ge (N : ℕ) (p : Priv) (h : N ≤ p.log) (hs : p.slices ≠ []) : privOkB N p = true := by
  simp [privOkB, h, hs]

/-- Every part of the claim carries the claim's key. -/
def Uniform (N : ℕ) (c : Block.ZClaim) : Prop := ∀ q ∈ c.parts, partKeyAt q N = keyOf N c

theorem partKeyAt_eq (q : Block.ZPart) (N : ℕ) :
    partKeyAt q N = (q.point.drop (q.logSize - N), if N ≤ q.logSize then 0 else q.offset % 2 ^ N,
      if N ≤ q.logSize then 2 ^ N else 2 ^ q.logSize) := by
  unfold partKeyAt
  dsimp only
  have hp : (if q.point.isEmpty then [] else q.point.drop (q.logSize - N)) = q.point.drop (q.logSize - N) := by
    cases hq : q.point with
    | nil => simp
    | cons x xs => simp
  rw [hp]
  by_cases h : N ≤ q.logSize
  · simp [h]
  · simp [h]

/-- **The key of a built claim**, and every part carries it. -/
theorem buildClaim_key (P : BlockParams) (p : Priv) (rho : List Fp2) (cd cm v : Fp2) (N : ℕ)
    (hN : rowLog P p.cm = N) (hok : privOkB N p = true) :
    keyOf N (buildClaim P p (claimPoint p rho) cd cm v) = evalKey rho (symKey N p) ∧
      Uniform N (buildClaim P p (claimPoint p rho) cd cm v) := by
  unfold privOkB at hok
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, Bool.or_eq_true,
    decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at hok
  obtain ⟨hne, hcol⟩ := hok
  obtain ⟨s0, ss, hs⟩ := List.exists_cons_of_ne_nil hne
  have hhead : (p.slices.headD (0, Fp2.zero)) = s0 := by rw [hs]; rfl
  have hkey0 : evalKey rho (symKey N p) =
      ((claimPoint p rho).drop (p.log - N), if N ≤ p.log then 0 else s0.1 % 2 ^ N,
        if N ≤ p.log then 2 ^ N else 2 ^ p.log) := by
    unfold evalKey symKey
    rw [hhead, claimPoint_eq, List.map_drop]
  have hparts : (buildClaim P p (claimPoint p rho) cd cm v).parts =
      (⟨s0.1, p.log, s0.2.mul cd, claimPoint p rho⟩ : Block.ZPart) ::
        (ss.map (fun sc => (⟨sc.1, p.log, sc.2.mul cd, claimPoint p rho⟩ : Block.ZPart)) ++
          [⟨p.maskRow * 2 ^ N + (if p.log < N then s0.1 % 2 ^ N else 0), min p.log N, cm.mul Fp2.one,
              (claimPoint p rho).drop (p.log - min p.log N)⟩,
            ⟨(p.maskRow + 1) * 2 ^ N + (if p.log < N then s0.1 % 2 ^ N else 0), min p.log N, cm.mul fp2U,
              (claimPoint p rho).drop (p.log - min p.log N)⟩]) := by
    unfold buildClaim
    rw [hN, hs, hhead.symm, hs]
    rfl
  have hk : keyOf N (buildClaim P p (claimPoint p rho) cd cm v) = evalKey rho (symKey N p) := by
    unfold keyOf
    rw [hparts, List.headD_cons, partKeyAt_eq, hkey0]
  refine ⟨hk, fun q hq => ?_⟩
  rw [hk, hkey0, partKeyAt_eq]
  rw [hparts] at hq
  simp only [List.mem_cons, List.mem_append, List.mem_map, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | ⟨sc, hsc, rfl⟩ | rfl | rfl
  · rfl
  · dsimp only
    by_cases h : N ≤ p.log
    · simp [h]
    · have := hcol.resolve_left h sc (by rw [hs]; exact List.mem_cons_of_mem _ hsc)
      rw [hhead] at this
      simp [h, this]
  · dsimp only
    by_cases h : N ≤ p.log
    · have h1 : min p.log N = N := Nat.min_eq_right h
      simp only [h1, h, ↓reduceIte, Nat.sub_self, List.drop_zero, le_refl]
    · have h1 : min p.log N = p.log := Nat.min_eq_left (by omega)
      have h2 : p.log < N := by omega
      have h3 : p.log - N = 0 := by omega
      have h4 : (p.maskRow * 2 ^ N + s0.1 % 2 ^ N) % 2 ^ N = s0.1 % 2 ^ N := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_mod]
      simp [h1, h, h2, h3, h4]
  · dsimp only
    by_cases h : N ≤ p.log
    · have h1 : min p.log N = N := Nat.min_eq_right h
      simp only [h1, h, ↓reduceIte, Nat.sub_self, List.drop_zero, le_refl]
    · have h1 : min p.log N = p.log := Nat.min_eq_left (by omega)
      have h2 : p.log < N := by omega
      have h3 : p.log - N = 0 := by omega
      have h4 : ((p.maskRow + 1) * 2 ^ N + s0.1 % 2 ^ N) % 2 ^ N = s0.1 % 2 ^ N := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_mod]
      simp [h1, h, h2, h3, h4]

/-! ## 2. The claims loop of a slot -/

/-- The selected lane's IO table (recorded, not pushed). -/
def recB (sel : Option Lane) (p : Priv) : Bool :=
  match sel with
  | some ln => decide (ioLane p.cm = some ln)
  | none => false

/-- **The symbolic keys a slot's claims loop pushes to `cm`.** -/
def pushedSyms (N : ℕ) (sel : Option Lane) (cm : Cm) : List Tab → List SymKey
  | [] => []
  | .eq _ _ :: ts => pushedSyms N sel cm ts
  | .pub _ :: ts => pushedSyms N sel cm ts
  | .priv p :: ts => (if !recB sel p && decide (p.cm = cm) then [symKey N p] else []) ++ pushedSyms N sel cm ts

/-- Every `A` / `H` table passes `privOkB`. -/
def tabsOkB (N : ℕ) : List Tab → Bool
  | [] => true
  | .eq _ _ :: ts => tabsOkB N ts
  | .pub _ :: ts => tabsOkB N ts
  | .priv p :: ts => (!(decide (p.cm = .a) || decide (p.cm = .h)) || privOkB N p) && tabsOkB N ts

theorem push_a (c : Claims4) (cm : Cm) (z : Block.ZClaim) : (c.push cm z).a = c.a ++ (if cm = .a then [z] else []) := by
  cases cm <;> simp [Claims4.push]

theorem push_h (c : Claims4) (cm : Cm) (z : Block.ZClaim) : (c.push cm z).h = c.h ++ (if cm = .h then [z] else []) := by
  cases cm <;> simp [Claims4.push]

/-- The slot's claims to one commitment. -/
def SlotAdds (N : ℕ) (rho : List Fp2) (syms : List SymKey) (L : List Block.ZClaim) : Prop :=
  L.map (keyOf N) = syms.map (evalKey rho) ∧ ∀ c ∈ L, Uniform N c

theorem slotAdds_nil (N : ℕ) (rho : List Fp2) : SlotAdds N rho [] [] := ⟨rfl, fun _ h => by cases h⟩

theorem slotAdds_append (N : ℕ) (rho : List Fp2) (s1 s2 : List SymKey) (L1 L2 : List Block.ZClaim)
    (h1 : SlotAdds N rho s1 L1) (h2 : SlotAdds N rho s2 L2) : SlotAdds N rho (s1 ++ s2) (L1 ++ L2) := by
  refine ⟨by rw [List.map_append, List.map_append, h1.1, h2.1], fun c hc => ?_⟩
  rcases List.mem_append.mp hc with h | h
  · exact h1.2 c h
  · exact h2.2 c h

/-- **J's claims loop appends exactly claims with the pushed symbolic keys**, all uniform. -/
theorem jSlotClaims_keys (P : BlockParams) (N : ℕ) (hA : rowLog P .a = N) (hH : rowLog P .h = N)
    (sel : Option Lane) (rho es terms : List Fp2) :
    ∀ (tabs : List Tab) (k : ℕ) (cl : Claims4) (rs : List (Lane × TermClaim)) (cl' : Claims4)
      (rs' : List (Lane × TermClaim)),
      tabsOkB N tabs = true →
      jSlotClaims P sel rho es terms tabs k cl rs = .ok (cl', rs') →
      ∃ La Lh, cl'.a = cl.a ++ La ∧ cl'.h = cl.h ++ Lh ∧
        SlotAdds N rho (pushedSyms N sel .a tabs) La ∧ SlotAdds N rho (pushedSyms N sel .h tabs) Lh
  | [], k, cl, rs, cl', rs', _, h => by
    simp only [jSlotClaims, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨[], [], by simp, by simp, slotAdds_nil N rho, slotAdds_nil N rho⟩
  | .eq _ _ :: ts, k, cl, rs, cl', rs', hok, h => by
    simp only [jSlotClaims] at h
    exact jSlotClaims_keys P N hA hH sel rho es terms ts k cl rs cl' rs' hok h
  | .pub _ :: ts, k, cl, rs, cl', rs', hok, h => by
    simp only [jSlotClaims] at h
    exact jSlotClaims_keys P N hA hH sel rho es terms ts k cl rs cl' rs' hok h
  | .priv p :: ts, k, cl, rs, cl', rs', hok, h => by
    simp only [tabsOkB, Bool.and_eq_true] at hok
    obtain ⟨hp, hts⟩ := hok
    -- the pushed case, shared by both `sel` branches
    have hpush : ∀ cl'' rs'', jSlotClaims P sel rho es terms ts (k + 1)
        (cl.push p.cm (buildClaim P p (claimPoint p rho) (oneMinusProd es) (maskCoef es p.extRound)
          (terms.getD k Fp2.zero))) rs = .ok (cl'', rs'') → recB sel p = false →
        ∃ La Lh, cl''.a = cl.a ++ La ∧ cl''.h = cl.h ++ Lh ∧
          SlotAdds N rho (pushedSyms N sel .a (.priv p :: ts)) La ∧
          SlotAdds N rho (pushedSyms N sel .h (.priv p :: ts)) Lh := by
      intro cl'' rs'' h' hrec
      obtain ⟨La, Lh, ha, hh, hsa, hsh⟩ := jSlotClaims_keys P N hA hH sel rho es terms ts (k + 1) _ rs cl'' rs'' hts h'
      let z := buildClaim P p (claimPoint p rho) (oneMinusProd es) (maskCoef es p.extRound) (terms.getD k Fp2.zero)
      refine ⟨(if p.cm = .a then [z] else []) ++ La, (if p.cm = .h then [z] else []) ++ Lh, ?_, ?_, ?_, ?_⟩
      · rw [ha, push_a, List.append_assoc]
      · rw [hh, push_h, List.append_assoc]
      · simp only [pushedSyms, hrec, Bool.not_false, Bool.true_and]
        refine slotAdds_append N rho _ _ _ _ ?_ hsa
        by_cases hc : p.cm = .a
        · have hk := buildClaim_key P p rho (oneMinusProd es) (maskCoef es p.extRound) (terms.getD k Fp2.zero) N
            (by rw [hc]; exact hA) (by simpa [hc] using hp)
          simp only [hc, ↓reduceIte, decide_true]
          exact ⟨by simp only [List.map_cons, List.map_nil]; exact congrArg (fun x => [x]) hk.1,
            fun c hc' => by rw [List.mem_singleton.mp hc']; exact hk.2⟩
        · simp only [hc, ↓reduceIte, decide_false]
          exact slotAdds_nil N rho
      · simp only [pushedSyms, hrec, Bool.not_false, Bool.true_and]
        refine slotAdds_append N rho _ _ _ _ ?_ hsh
        by_cases hc : p.cm = .h
        · have hk := buildClaim_key P p rho (oneMinusProd es) (maskCoef es p.extRound) (terms.getD k Fp2.zero) N
            (by rw [hc]; exact hH) (by simpa [hc] using hp)
          simp only [hc, ↓reduceIte, decide_true]
          exact ⟨by simp only [List.map_cons, List.map_nil]; exact congrArg (fun x => [x]) hk.1,
            fun c hc' => by rw [List.mem_singleton.mp hc']; exact hk.2⟩
        · simp only [hc, ↓reduceIte, decide_false]
          exact slotAdds_nil N rho
    cases hsel : sel with
    | none =>
      rw [hsel] at h hpush
      simp only [jSlotClaims] at h
      exact hpush cl' rs' h rfl
    | some ln =>
      rw [hsel] at h hpush
      by_cases hio : ioLane p.cm = some ln
      · simp only [jSlotClaims, hio, ↓reduceIte] at h
        have hna : p.cm ≠ .a := fun hc => by rw [hc] at hio; cases hio
        have hnh : p.cm ≠ .h := fun hc => by rw [hc] at hio; cases hio
        cases hrc : recordOf p (claimPoint p rho) (oneMinusProd es) (maskCoef es p.extRound) (terms.getD k Fp2.zero) with
        | none => rw [hrc] at h; cases h
        | some tc =>
          rw [hrc] at h
          obtain ⟨La, Lh, ha, hh, hsa, hsh⟩ := jSlotClaims_keys P N hA hH (some ln) rho es terms ts (k + 1) cl _ cl' rs'
            hts h
          refine ⟨La, Lh, ha, hh, ?_, ?_⟩
          · simpa [pushedSyms, recB, hio, hna] using hsa
          · simpa [pushedSyms, recB, hio, hnh] using hsh
      · simp only [jSlotClaims, hio, ↓reduceIte] at h
        exact hpush cl' rs' h (by simp [recB, hio])

/-! ## 3. One step of the loop -/

section Step

variable (H : HIn → Dig) (P : BlockParams) (elog : ℕ → ℕ) (sel : ℕ → Option Lane)
  (D : (s : ℕ) → Fp2 → SlotData (atLog P (elog s))) (prepared : PreparedPairSource) (stage : Stage)
  (beta gamma alpha : Fp2)

open private advance_noPair advance_withPair appendSlot from ZK60Formal.Lib.SegmentRun.JHonest.OwnedSchedule

theorem jStSlotProve_claims (P' : BlockParams) (D' : SlotData P') (sl : Option Lane) (s : ℕ) (hist : Hist)
    (acc : Acc) (t : Tr) (out : SlotProof × SlotRec × Acc × List (Lane × TermClaim) × Tr)
    (h : jStSlotProve H P' D' sl s hist acc t = .ok out) :
    ∃ df, P'.define s hist (t.challengeFp2Vec H (P'.draws s)).1 = .ok df ∧
      ∃ new, jSlotClaims P' sl out.2.1.rho out.2.1.es out.2.1.terms df.tabs 0 acc.claims [] =
        .ok (out.2.2.1.claims, new) := by
  unfold jStSlotProve at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i sp₁ r₁ a₁ t₁ hslot
      have hdr := BlkHostJ.slotProve_rec H P' D' s hist acc t sp₁ r₁ a₁ t₁ hslot
      split at h
      · cases h
      · rename_i df hdf
        split at h
        · cases h
        · rename_i cl new hcl
          cases h
          exact ⟨df, by rw [← hdr]; exact hdf, new, hcl⟩

/-- **One step of the loop appends one record and runs the claims loop at its `ρ`** on the slot's accepted
definition. -/
theorem advance_claims (s : ℕ) (before next : SlotCursor) (sp : SlotProof)
    (h : advance H P elog sel D prepared stage beta gamma alpha s before = .ok (sp, next)) :
    ∃ (r : SlotRec) (df : SlotDef), next.recs = before.recs ++ [r] ∧
      (atLog P (elog s)).define s (histOf beta gamma alpha before.recs)
        (before.tr.challengeFp2Vec H ((atLog P (elog s)).draws s)).1 = .ok df ∧
      ∃ new, jSlotClaims (atLog P (elog s)) (sel s) r.rho r.es r.terms df.tabs 0 before.acc.claims [] =
        .ok (next.acc.claims, new) := by
  cases hsel : sel s with
  | none =>
    obtain ⟨r, hr, hout⟩ := advance_noPair H P elog sel D prepared stage beta gamma alpha s before next sp hsel h
    have hn := congrArg Prod.snd hout
    change next = _ at hn
    obtain ⟨df, hdf, new, hcl⟩ := jStSlotProve_claims H _ _ none s _ _ _ r hr
    refine ⟨r.2.1, df, by rw [hn]; rfl, hdf, new, ?_⟩
    rw [hn]
    exact hcl
  | some lane =>
    obtain ⟨z, hz, hout⟩ := advance_withPair H P elog sel D prepared stage beta gamma alpha s lane before next sp
      hsel h
    obtain ⟨pair, -, hj, -⟩ := OwnedSlot.proveOwnedSlot_trace H (atLog P (elog s)) (D s)
      (OwnedSlot.sourcePlane prepared before.pairs.next) stage lane s (histOf beta gamma alpha before.recs)
      before.acc before.tr before.pairs before.census z hz
    have hn := congrArg Prod.snd hout
    change next = _ at hn
    obtain ⟨df, hdf, new, hcl⟩ := jStSlotProve_claims H _ _ (some lane) s _ _ _ _ hj
    refine ⟨z.slot.2.1, df, by rw [hn]; rfl, hdf, new, ?_⟩
    rw [hn]
    exact hcl

end Step

/-! ## 4. Designated keys, symbolically -/

/-- A designated key's symbolic form. -/
def repSym : RepK → SymKey
  | .long _ lo z => (List.replicate z (.fixed Fp2.zero) ++ (List.range' lo (12 - z)).map Coord.rho, 0, 4096)
  | .short _ w => ([.rho 0], w, 2)
  | .fixed0 w => ([.fixed Fp2.zero], w, 2)
  | .empty => ([], 0, 4096)

/-- The designated key reads slot `j`'s records (or none). -/
def repSlotB (x : RepK) (j : ℕ) : Bool :=
  match x with
  | .long j' _ _ => decide (j' = j)
  | .short j' _ => decide (j' = j)
  | _ => true

theorem repKey_eval (l : List SlotRec) (x : RepK) (j : ℕ) (hj : repSlotB x j = true) :
    repKey l x = evalKey (rhoAt l j) (repSym x) := by
  cases x with
  | long j' lo z =>
    simp only [repSlotB, decide_eq_true_eq] at hj
    subst hj
    simp [repKey, repSym, evalKey, rhoSeg, coordVal, List.map_replicate]
  | short j' w =>
    simp only [repSlotB, decide_eq_true_eq] at hj
    subst hj
    simp [repKey, repSym, evalKey, coordVal]
  | fixed0 w => simp [repKey, repSym, evalKey, coordVal]
  | empty => simp [repKey, repSym, evalKey]

theorem rhoAt_snoc_old (l : List SlotRec) (r : SlotRec) (j : ℕ) (hj : j < l.length) :
    rhoAt (l ++ [r]) j = rhoAt l j :=
  rhoAt_congr _ _ j (List.getElem?_append_left hj)

theorem rhoAt_snoc_new (l : List SlotRec) (r : SlotRec) : rhoAt (l ++ [r]) l.length = r.rho := by
  simp [rhoAt]

theorem repKey_snoc_old (l : List SlotRec) (r : SlotRec) (x : RepK) (j : ℕ) (hj : repSlotB x j = true)
    (hlt : j < l.length) : repKey (l ++ [r]) x = repKey l x := by
  rw [repKey_eval _ x j hj, repKey_eval _ x j hj, rhoAt_snoc_old l r j hlt]

theorem repKey_snoc_new (l : List SlotRec) (r : SlotRec) (x : RepK) (hj : repSlotB x l.length = true) :
    repKey (l ++ [r]) x = evalKey r.rho (repSym x) := by
  rw [repKey_eval _ x l.length hj, rhoAt_snoc_new]

/-! ## 5. The loop invariant -/

/-- **The key invariant** after `s` slots: every claim is uniform and keyed by a designated key of an earlier slot;
every designated key of an earlier slot is held. -/
def KeyInv (N : ℕ) (reps : List RepK) (own : List ℕ) (s : ℕ) (cl : List Block.ZClaim) (recs : List SlotRec) : Prop :=
  (∀ c ∈ cl, Uniform N c ∧ ∃ i < reps.length, own.getD i 0 < s ∧ keyOf N c = repKey recs (reps.getD i .empty)) ∧
  (∀ i < reps.length, own.getD i 0 < s → ∃ c ∈ cl, keyOf N c = repKey recs (reps.getD i .empty))

/-- The symbolic keys of slot `s` are exactly the designated keys it owns. -/
def MatchB (reps : List RepK) (own : List ℕ) (s : ℕ) (syms : List SymKey) : Bool :=
  syms.all (fun y => (List.range reps.length).any (fun i => decide (own.getD i 0 = s) &&
      decide (repSym (reps.getD i .empty) = y))) &&
    (List.range reps.length).all (fun i => !decide (own.getD i 0 = s) || decide (repSym (reps.getD i .empty) ∈ syms))

/-- Each designated key reads its owner's records. -/
def OwnB (reps : List RepK) (own : List ℕ) : Bool :=
  (List.range reps.length).all (fun i => repSlotB (reps.getD i .empty) (own.getD i 0))

theorem keyInv_zero (N : ℕ) (reps : List RepK) (own : List ℕ) (recs : List SlotRec) :
    KeyInv N reps own 0 [] recs :=
  ⟨fun _ h => (by cases h), fun _ _ h => absurd h (Nat.not_lt_zero _)⟩

/-- **One slot keeps the key invariant.** -/
theorem keyInv_step (N : ℕ) (reps : List RepK) (own : List ℕ) (hown : OwnB reps own = true)
    (recs : List SlotRec) (r : SlotRec) (cl L : List Block.ZClaim) (syms : List SymKey)
    (hinv : KeyInv N reps own recs.length cl recs) (hadd : SlotAdds N r.rho syms L)
    (hm : MatchB reps own recs.length syms = true) :
    KeyInv N reps own (recs.length + 1) (cl ++ L) (recs ++ [r]) := by
  unfold MatchB at hm
  simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true, List.mem_range, decide_eq_true_eq,
    Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hm
  obtain ⟨hm1, hm2⟩ := hm
  unfold OwnB at hown
  simp only [List.all_eq_true, List.mem_range] at hown
  have hold : ∀ i < reps.length, own.getD i 0 < recs.length →
      repKey (recs ++ [r]) (reps.getD i .empty) = repKey recs (reps.getD i .empty) :=
    fun i hi hlt => repKey_snoc_old recs r _ _ (hown i hi) hlt
  have hnew : ∀ i < reps.length, own.getD i 0 = recs.length →
      repKey (recs ++ [r]) (reps.getD i .empty) = evalKey r.rho (repSym (reps.getD i .empty)) :=
    fun i hi he => repKey_snoc_new recs r _ (by rw [← he]; exact hown i hi)
  refine ⟨fun c hc => ?_, fun i hi hlt => ?_⟩
  · rcases List.mem_append.mp hc with h | h
    · obtain ⟨hu, i, hi, hlt, hk⟩ := hinv.1 c h
      exact ⟨hu, i, hi, by omega, by rw [hk, hold i hi hlt]⟩
    · refine ⟨hadd.2 c h, ?_⟩
      have hm : keyOf N c ∈ syms.map (evalKey r.rho) := by
        rw [← hadd.1]; exact List.mem_map_of_mem h
      obtain ⟨y, hy, hyk⟩ := List.mem_map.mp hm
      obtain ⟨i, hi, hown', hsym⟩ := hm1 y hy
      exact ⟨i, hi, by omega, by rw [hnew i hi hown', hsym, hyk]⟩
  · by_cases hlt' : own.getD i 0 < recs.length
    · obtain ⟨c, hc, hk⟩ := hinv.2 i hi hlt'
      exact ⟨c, List.mem_append_left _ hc, by rw [hk, hold i hi hlt']⟩
    · have he : own.getD i 0 = recs.length := by omega
      have hmem := (hm2 i hi).resolve_left (by simpa using he)
      have hm' : evalKey r.rho (repSym (reps.getD i .empty)) ∈ L.map (keyOf N) := by
        rw [hadd.1]; exact List.mem_map_of_mem hmem
      obtain ⟨c, hc, hk⟩ := List.mem_map.mp hm'
      exact ⟨c, List.mem_append_right _ hc, by rw [hk, hnew i hi he]⟩

/-- **A slot's symbolic key facts**: wherever the slot's definition accepts at drawn challenges, its `A` / `H`
tables pass `tabsOkB` and push exactly the designated keys the slot owns. -/
def SlotKeysOk (H : HIn → Dig) (P : BlockParams) (elog : ℕ → ℕ) (sel : ℕ → Option Lane) (N : ℕ)
    (repsA repsH : List RepK) (ownA ownH : List ℕ) (s : ℕ) : Prop :=
  ∀ (hist : Hist) (t : Tr) (df : SlotDef),
    (atLog P (elog s)).define s hist (t.challengeFp2Vec H ((atLog P (elog s)).draws s)).1 = .ok df →
    tabsOkB N df.tabs = true ∧ MatchB repsA ownA s (pushedSyms N (sel s) .a df.tabs) = true ∧
      MatchB repsH ownH s (pushedSyms N (sel s) .h df.tabs) = true

section Loop

variable (H : HIn → Dig) (P : BlockParams) (elog : ℕ → ℕ) (sel : ℕ → Option Lane)
  (D : (s : ℕ) → Fp2 → SlotData (atLog P (elog s))) (prepared : PreparedPairSource) (stage : Stage)
  (beta gamma alpha : Fp2)

/-- **The key invariant through the loop.** -/
theorem loop_keyInv (N : ℕ) (hA : ∀ s, rowLog (atLog P (elog s)) .a = N) (hH : ∀ s, rowLog (atLog P (elog s)) .h = N)
    (repsA repsH : List RepK) (ownA ownH : List ℕ) (hoA : OwnB repsA ownA = true) (hoH : OwnB repsH ownH = true)
    (hslot : ∀ s, SlotKeysOk H P elog sel N repsA repsH ownA ownH s) :
    ∀ (n s : ℕ) (cur cur1 : SlotCursor) (slots : List SlotProof), cur.recs.length = s →
      KeyInv N repsA ownA s cur.acc.claims.a cur.recs → KeyInv N repsH ownH s cur.acc.claims.h cur.recs →
      proveLoop H P elog sel D prepared stage beta gamma alpha n s cur = .ok (slots, cur1) →
      cur1.recs.length = s + n ∧ KeyInv N repsA ownA (s + n) cur1.acc.claims.a cur1.recs ∧
        KeyInv N repsH ownH (s + n) cur1.acc.claims.h cur1.recs
  | 0, s, cur, cur1, slots, hl, ha, hh, h => by
    simp only [proveLoop, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact ⟨hl, ha, hh⟩
  | n + 1, s, cur, cur1, slots, hl, ha, hh, h => by
    simp only [proveLoop, ZK60.ProtocolClassify.ex_bind_ok_iff] at h
    obtain ⟨⟨sp, next⟩, hf, ⟨tail, last⟩, hr, heq⟩ := h
    simp only [Except.ok.injEq, Prod.mk.injEq] at heq
    obtain ⟨-, rfl⟩ := heq
    obtain ⟨r, df, hrecs, hdf, new, hcl⟩ := advance_claims H P elog sel D prepared stage beta gamma alpha s cur next sp hf
    obtain ⟨hok, hmA, hmH⟩ := hslot s _ _ df hdf
    obtain ⟨La, Lh, hLa, hLh, hsa, hsh⟩ := jSlotClaims_keys (atLog P (elog s)) N (hA s) (hH s) (sel s) r.rho r.es
      r.terms df.tabs 0 cur.acc.claims [] next.acc.claims new hok hcl
    have hlen : next.recs.length = s + 1 := by rw [hrecs, List.length_append, hl]; rfl
    have hA' : KeyInv N repsA ownA (s + 1) next.acc.claims.a next.recs := by
      rw [hLa, hrecs, ← hl]
      exact keyInv_step N repsA ownA hoA cur.recs r _ La _ (by rw [hl]; exact ha) hsa (by rw [hl]; exact hmA)
    have hH' : KeyInv N repsH ownH (s + 1) next.acc.claims.h next.recs := by
      rw [hLh, hrecs, ← hl]
      exact keyInv_step N repsH ownH hoH cur.recs r _ Lh _ (by rw [hl]; exact hh) hsh (by rw [hl]; exact hmH)
    obtain ⟨h1, h2, h3⟩ := loop_keyInv N hA hH repsA repsH ownA ownH hoA hoH hslot n (s + 1) next last tail hlen hA' hH' hr
    exact ⟨by rw [h1]; omega, by rw [show s + (n + 1) = s + 1 + n by omega]; exact h2,
      by rw [show s + (n + 1) = s + 1 + n by omega]; exact h3⟩

end Loop

/-! ## 6. Opening groups -/

theorem bumpKey_sum (key : List Fp2 × ℕ × ℕ) :
    ∀ gs : List ((List Fp2 × ℕ × ℕ) × ℕ), ((bumpKey key gs).map Prod.snd).sum = (gs.map Prod.snd).sum + 1
  | [] => by simp [bumpKey]
  | (k0, c) :: rest => by
    unfold bumpKey
    by_cases h : k0 = key
    · simp only [h, ↓reduceIte, List.map_cons, List.sum_cons]; omega
    · simp only [h, ↓reduceIte, List.map_cons, List.sum_cons, bumpKey_sum key rest]; omega

theorem groups_fold_ok (N : ℕ) :
    ∀ (cl : List Block.ZClaim) (init : List ((List Fp2 × ℕ × ℕ) × ℕ)), (∀ c ∈ cl, Uniform N c) →
      ∃ gs, cl.foldlM (fun gs c =>
        let key := partKeyAt (c.parts.headD ⟨0, 0, Fp2.zero, []⟩) N
        if c.parts.any (fun p => partKeyAt p N ≠ key) then
          (throw "private block: claim parts with different column weights" : Except String _)
        else pure (bumpKey key gs)) init = .ok gs ∧ (gs.map Prod.snd).sum = (init.map Prod.snd).sum + cl.length
  | [], init, _ => ⟨init, rfl, by simp⟩
  | c :: cl, init, hu => by
    have hb : (c.parts.any (fun p => partKeyAt p N ≠ partKeyAt (c.parts.headD ⟨0, 0, Fp2.zero, []⟩) N)) = false := by
      rw [List.any_eq_false]
      intro q hq
      have h1 := hu c List.mem_cons_self q hq
      unfold keyOf at h1
      rw [h1]
      simp
    obtain ⟨gs, h1, h2⟩ := groups_fold_ok N cl (bumpKey (keyOf N c) init) (fun c' h => hu c' (List.mem_cons_of_mem _ h))
    refine ⟨gs, ?_, by rw [h2, bumpKey_sum, List.length_cons]; omega⟩
    rw [List.foldlM_cons]
    simp only [hb, Bool.false_eq_true, ↓reduceIte]
    exact h1

/-- **Opening groups of covered, held, uniform claims**: success, the count or a collision of two designated keys,
and the count sum. -/
theorem opening_groups (cl : List Block.ZClaim) (N : ℕ) (reps : List RepK) (recs : List SlotRec)
    (hunif : ∀ c ∈ cl, Uniform N c)
    (hcov : ∀ c ∈ cl, ∃ i < reps.length, keyOf N c = repKey recs (reps.getD i .empty))
    (hheld : ∀ i < reps.length, ∃ c ∈ cl, keyOf N c = repKey recs (reps.getD i .empty)) :
    ∃ gs, openingGroupsAt cl N = .ok gs ∧ (gs.length = reps.length ∨ CollFireJ.KeyColl reps recs) ∧
      (gs.map Prod.snd).sum = cl.length := by
  obtain ⟨gs, hgs, hsum⟩ := groups_fold_ok N cl [] hunif
  have hok : openingGroupsAt cl N = .ok gs := hgs
  refine ⟨gs, hok, ?_, by simpa using hsum⟩
  rcases groupCount_or_coll cl N gs hok reps.length (fun i => repKey recs (reps.getD i.val .empty))
      (fun c hc => by obtain ⟨i, hi, hk⟩ := hcov c hc; exact ⟨⟨i, hi⟩, hk⟩)
      (fun i => hheld i.val i.isLt) with h | ⟨i, j, hne, heq⟩
  · exact Or.inl h
  · exact Or.inr ⟨i.val, j.val, i.isLt, j.isLt, fun h => hne (Fin.ext h), heq⟩

/-- **The final cover**: after the loop, every designated key owned by a slot `< n` is held, and the extra claims
(the LogUp sum claim) hold the rest. -/
theorem final_cover (N : ℕ) (reps : List RepK) (own : List ℕ) (n : ℕ) (cl E : List Block.ZClaim) (recs : List SlotRec)
    (hinv : KeyInv N reps own n cl recs)
    (hE : ∀ e ∈ E, Uniform N e ∧ ∃ i < reps.length, keyOf N e = repKey recs (reps.getD i .empty))
    (hrest : ∀ i < reps.length, n ≤ own.getD i 0 → ∃ e ∈ E, keyOf N e = repKey recs (reps.getD i .empty)) :
    ∃ gs, openingGroupsAt (cl ++ E) N = .ok gs ∧ (gs.length = reps.length ∨ CollFireJ.KeyColl reps recs) ∧
      (gs.map Prod.snd).sum = (cl ++ E).length := by
  refine opening_groups (cl ++ E) N reps recs (fun c hc => ?_) (fun c hc => ?_) (fun i hi => ?_)
  · rcases List.mem_append.mp hc with h | h
    · exact (hinv.1 c h).1
    · exact (hE c h).1
  · rcases List.mem_append.mp hc with h | h
    · obtain ⟨-, i, hi, -, hk⟩ := hinv.1 c h
      exact ⟨i, hi, hk⟩
    · exact (hE c h).2
  · by_cases hlt : own.getD i 0 < n
    · obtain ⟨c, hc, hk⟩ := hinv.2 i hi hlt
      exact ⟨c, List.mem_append_left _ hc, hk⟩
    · obtain ⟨e, he, hk⟩ := hrest i hi (by omega)
      exact ⟨e, List.mem_append_right _ he, hk⟩

/-- **The LogUp sum claim** is uniform with the empty key when every `H` plane is at least a row. -/
theorem logupSum_key (L : Lay) (N : ℕ) (hN : ∀ p < L.hLog.length, N ≤ L.hLog.getD p 0) (hne : 0 < L.hLog.length) :
    Uniform N L.logupSumClaim ∧ keyOf N L.logupSumClaim = ([], 0, 2 ^ N) := by
  have hall : ∀ q ∈ L.logupSumClaim.parts, partKeyAt q N = ([], 0, 2 ^ N) := by
    intro q hq
    simp only [Lay.logupSumClaim, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
      or_false] at hq
    obtain ⟨p, hp, hq⟩ := hq
    have h := hN p hp
    rcases hq with rfl | rfl <;> simp only [partKeyAt_eq, if_pos h, List.drop_nil]
  have hhead : L.logupSumClaim.parts.headD ⟨0, 0, Fp2.zero, []⟩ ∈ L.logupSumClaim.parts := by
    obtain ⟨n, hn⟩ : ∃ n, L.hLog.length = n + 1 := ⟨L.hLog.length - 1, by omega⟩
    simp only [Lay.logupSumClaim, hn, List.range_succ_eq_map, List.flatMap_cons, List.cons_append, List.headD_cons]
    exact List.mem_cons_self
  have hk : keyOf N L.logupSumClaim = ([], 0, 2 ^ N) := hall _ hhead
  exact ⟨fun q hq => by rw [hall q hq, hk], hk⟩

/-! ## Non-vacuity -/

/-- A one-slice `A` table of log `12` on `ρ_0 .. ρ_11`. -/
def toyPriv : Priv := ⟨.a, [(0, Fp2.one)], 12, (List.range' 0 12).map Coord.rho, 0, 0⟩

/-- Non-vacuity. Fixture: the toy table; it passes `privOkB` at row log `12` and its symbolic key is the `long` key's.
Failure control: the same table with no slice fails `privOkB`. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Priv
  premises p := p = toyPriv
  honestAccepts p := privOkB 12 p = true ∧ symKey 12 p = repSym (.long 0 0 0) ∧
    privOkB 12 { p with slices := [] } = false

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  refine ⟨_, rfl, ?_⟩
  refine ⟨by decide, ?_, by decide⟩
  unfold symKey repSym toyPriv
  decide

end ZK60.Lib.SegmentRun.JHonest.ClaimKeyJ
