/-
J8 completeness, the squeeze-freshness premise, part 9 (item 2 (d) of the session-42 plan): **the counter discipline
of the endpoint opening pieces**, prover forks and verifier re-runs.

A prover fork whose transcript is dropped need not advance exactly: its log must only lie below the counter the
verifier re-run that follows it reaches. `DiscU k G n d ok A` (upper discipline) says: on a result meeting `ok`, the log
is below `n + d` (provided `n + |log| < 2^64`).

* `okEJ`, `DiscU`, `discU_mono`, `discU_ok`, `discU_of_discX`, `discU_ret`, `discU_bindT`, `discU_bind_ret`,
  `discU_ebindX`; forks: **`disc_forkU`**, **`disc_ebind_forkU`**;
* the index draw (`discU_jcChIdxOC`), the row combinations (**`discX_rhosOC`**, `rhosBd`), the vector absorbs
  (`discX_absorbVecsOC`), the PCS prover (**`discU_pcsProveOC`**, **`discU_pcsStoredOC`**: `rhosBd T.rows.length
  (pGroups ..) + idxSq nQ nQ`);
* the Merkle reads of the checks are free under the tag's keys (`logBelow_jcHOC_key`, `logBelow_jcFoldPathOC`,
  `logBelow_colsCheckOC`); the PCS check (**`discX_pcsVerifyOC`**, **`discX_pcsAtOC`**: exactly `rhosBd rows
  (groupZclaims ..) + idxSq q q` on acceptance);
* the opening checks (transcript dropped): `discX_groupDrawsOC`, `discX_gdFoldOC`, `discU_openingChallengesOC`,
  **`discU_checkOpeningOC`** (`Σ` group sizes `+ rows`, with the group counts equal to `groupZclaims`'s at every row
  count: `HonestShield.openingGroupsAt_counts_eq_groupZclaims`), **`discU_checkTokenEpOC`** (`1 + data + 5`).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the row combinations of no group with `2` proximity rows advance exactly
`2` at the toy start; failure control: they do NOT advance at least `3` (`Disc`), so the bound is tight.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.FreshSlotJ
import ZK60Formal.Lib.SegmentRun.JPrivacy.QLOpenAH
import ZK60Formal.HonestShieldZKProg

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000

namespace ZK60.Lib.SegmentRun.JHonest.FreshOpenJ

open ZK60 ZK60.Exec
open ZK60.HonestOpen (Table pGroups combVec)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.FreshLogJ
open ZK60.Lib.SegmentRun.JHonest.FreshStepJ
open ZK60.Lib.SegmentRun.JHonest.FreshSlotJ (discX_err discX_post)
open ZK60.Lib.SegmentRun.JHonest.OpeningBackends (CommitShape)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SlotRep (jcSqOC jcAbOC jcChVecOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermPrim (jcChIdxOC jcHOC jcFoldPathOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TailRep (idxSq)
open ZK60.Lib.SegmentRun.JPrivacy.QLBase (ebind ocFoldl)
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (LeafOC colLeafOC)
open ZK60.Lib.SegmentRun.JPrivacy.QLOpen (rhosOC rhosBd absorbVecsOC pcsProveOC)
open ZK60.Lib.SegmentRun.JPrivacy.QLOpenAH (pcsStoredOC)
open ZK60.Lib.SegmentRun.JPrivacy.QLEpV (groupDrawsOC gdFoldOC openingChallengesOC checkOpeningOC colsCheckOC
  pcsVerifyOC pcsAtOC)
open ZK60.Lib.SegmentRun.JPrivacy.QLInC (checkTokenEpOC)
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)

/-! ## 1. Upper discipline and forks -/

section Gen

variable {L : ℕ} {α β ε : Type} {k : Option Dig} {G : QB L → Dig}

/-- An accepted result. -/
def okEJ : Except ε α → Prop
  | .ok _ => True
  | .error _ => False

/-- **Upper discipline**: on a result meeting `ok`, the log is below `n + d`. -/
def DiscU (k : Option Dig) (G : QB L → Dig) (n d : ℕ) (ok : α → Prop) (A : OC (QB L) Dig α) : Prop :=
  ok (A.run G) → n + (OC.queries G A).length < 2 ^ 64 → LogBelow k (n + d) G A

theorem discU_mono {n d d' : ℕ} {ok : α → Prop} {A : OC (QB L) Dig α} (hd : d ≤ d') (h : DiscU k G n d ok A) :
    DiscU k G n d' ok A := fun ho hw => logBelow_mono (by omega) (h ho hw)

theorem discU_ok {n d : ℕ} {ok ok' : α → Prop} {A : OC (QB L) Dig α} (h : DiscU k G n d ok A)
    (ho : ok' (A.run G) → ok (A.run G)) : DiscU k G n d ok' A := fun h1 hw => h (ho h1) hw

theorem discU_of_discX {n d : ℕ} {ctr : α → Option ℕ} {ok : α → Prop} {A : OC (QB L) Dig α}
    (h : DiscX k G n d ctr A) (hc : ok (A.run G) → ∃ m, ctr (A.run G) = some m) : DiscU k G n d ok A := by
  intro ho hw
  obtain ⟨m, hm⟩ := hc ho
  obtain ⟨h1, -, h3⟩ := h m hm hw
  rw [← h1]
  exact h3

theorem discU_ret {n d : ℕ} {ok : α → Prop} (a : α) : DiscU k G n d ok (OC.ret a : OC (QB L) Dig α) :=
  fun _ _ => logBelow_ret a

/-- An exact prefix at a total counter, then upper discipline. -/
theorem discU_bindT {n d1 d2 : ℕ} {c : α → ℕ} {ok : β → Prop} {A : OC (QB L) Dig α} {f : α → OC (QB L) Dig β}
    (hA : DiscX k G n d1 (fun a => some (c a)) A) (hf : DiscU k G (c (A.run G)) d2 ok (f (A.run G))) :
    DiscU k G n (d1 + d2) ok (A.bind f) := by
  intro ho hw
  rw [OC.run_bind] at ho
  rw [OC.queries_bind, List.length_append] at hw
  obtain ⟨h1, h2, h3⟩ := hA _ rfl (by omega)
  have h4 := hf ho (by omega)
  rw [h1, Nat.add_assoc] at h4
  rw [h1] at h3
  exact logBelow_bind (logBelow_mono (by omega) h3) h4

/-- A pure post-processing of an unconditionally disciplined computation. -/
theorem discU_bind_ret {n d : ℕ} {ok : β → Prop} {A : OC (QB L) Dig α} (f : α → β)
    (h : DiscU k G n d (fun _ => True) A) : DiscU k G n d ok (A.bind fun a => .ret (f a)) := by
  intro _ hw
  rw [OC.queries_bind, List.length_append] at hw
  exact logBelow_bind (h trivial (by omega)) (logBelow_ret _)

/-- An exact accepted prefix, then upper discipline on accepted results. -/
theorem discU_ebindX {n d1 d2 : ℕ} {cA : α → ℕ} {A : OC (QB L) Dig (Except ε α)} {f : α → OC (QB L) Dig (Except ε β)}
    (hA : DiscX k G n d1 (eC cA) A) (hf : ∀ a, A.run G = .ok a → DiscU k G (cA a) d2 okEJ (f a)) :
    DiscU k G n (d1 + d2) okEJ (ebind A f) := by
  intro ho hw
  unfold ebind at ho hw ⊢
  rw [OC.run_bind] at ho
  rw [OC.queries_bind, List.length_append] at hw
  revert ho hw
  cases hr : A.run G with
  | error x => intro ho; exact absurd ho id
  | ok a =>
    intro ho hw
    dsimp only at ho hw
    obtain ⟨h1, h2, h3⟩ := hA (cA a) (by rw [hr]; rfl) (by omega)
    have h4 := hf a hr ho (by omega)
    rw [h1, Nat.add_assoc] at h4
    rw [h1] at h3
    have h5 := logBelow_bind (f := fun (e : Except ε α) => match e with
        | .error x => (OC.ret (.error x) : OC (QB L) Dig (Except ε β)) | .ok a => f a)
      (logBelow_mono (show n + d1 ≤ n + (d1 + d2) by omega) h3)
    rw [hr] at h5
    exact h5 h4

/-- **A fork with upper discipline**: `A` from `n` (log below `n + d`, result read, transcript dropped), then `f` from
the SAME `n`, advancing at least `e ≥ d`. -/
theorem disc_forkU {n d e : ℕ} {cB : β → Option ℕ} {A : OC (QB L) Dig α} {f : α → OC (QB L) Dig β}
    (hA : DiscU k G n d (fun _ => True) A) (hf : Disc k G n e cB (f (A.run G))) (hd : d ≤ e) :
    Disc k G n e cB (A.bind f) := by
  intro m hm hw
  rw [OC.run_bind] at hm
  rw [OC.queries_bind, List.length_append] at hw ⊢
  have h3 := hA trivial (by omega)
  obtain ⟨h4, h5, h6⟩ := hf m hm (by omega)
  exact ⟨h4, by omega, logBelow_bind (logBelow_mono (by omega) h3) h6⟩

/-- **An accepted fork with upper discipline.** -/
theorem disc_ebind_forkU {n d e : ℕ} {cB : β → ℕ} {A : OC (QB L) Dig (Except ε α)}
    {f : α → OC (QB L) Dig (Except ε β)} (hA : DiscU k G n d okEJ A)
    (hf : ∀ a, A.run G = .ok a → Disc k G n e (eC cB) (f a)) (hd : d ≤ e) : Disc k G n e (eC cB) (ebind A f) := by
  intro m' hm hw
  unfold ebind at hm hw ⊢
  rw [OC.run_bind] at hm
  rw [OC.queries_bind, List.length_append] at hw ⊢
  revert hm hw
  cases hr : A.run G with
  | error x => intro hm; cases hm
  | ok a =>
    intro hm hw
    dsimp only at hm hw ⊢
    have h3 := hA (by rw [hr]; trivial) (by omega)
    obtain ⟨h4, h5, h6⟩ := hf a hr m' hm (by omega)
    refine ⟨h4, by omega, ?_⟩
    have h7 := logBelow_bind (f := fun e => match e with | .error x => .ret (.error x) | .ok a => f a)
      (logBelow_mono (show n + d ≤ m' by omega) h3)
    rw [hr] at h7
    exact h7 h6

theorem ebind_retOk {I O : Type} {γ : Type} (a : α) (f : α → OC I O (Except ε γ)) :
    ebind (OC.ret (.ok a) : OC I O (Except ε α)) f = f a := rfl

/-- A refusal names no counter. -/
theorem disc_err {n e : ℕ} {ctr : α → Option ℕ} (a : α) (h : ctr a = none) :
    Disc k G n e ctr (OC.ret a : OC (QB L) Dig α) :=
  (discX_err (d := e) a h).disc

end Gen

/-! ## 2. The PCS prover -/

section Prove

variable {L : ℕ} (G : QB L → Dig) (k : Option Dig) (h47 : 47 ≤ L)
include h47

/-- **The index draw is below `idxSq n n`**, whether it accepts or not. -/
theorem discU_jcChIdxOC (t : Tr) (n bound : ℕ) :
    DiscU k G t.counter.toNat (idxSq n n) (fun _ => True) (jcChIdxOC t n bound) := by
  intro _ hw
  by_cases hb : isPow2 bound = true
  · have hs : ∃ r, (jcChIdxOC (L := L) t n bound).run G = some r := by
      unfold jcChIdxOC
      rw [if_pos hb, OC.run_bind]
      exact ⟨_, rfl⟩
    obtain ⟨r, hr⟩ := hs
    obtain ⟨h1, -, h3⟩ := discX_jcChIdxOC G k h47 t n bound _ (by rw [hr]; rfl) hw
    rw [← h1]
    exact h3
  · unfold jcChIdxOC
    rw [if_neg hb]
    exact logBelow_ret _

/-- **The row combinations advance exactly `rhosBd`.** -/
theorem discX_rhosOC (rows : ℕ) : ∀ (gs : List (List Fp2 × List (List Fp2 × Fp2))) (t : Tr),
    DiscX k G t.counter.toNat (rhosBd rows gs) (fun r : List (List Fp2) × List Fp2 × Tr => some r.2.2.counter.toNat)
      (rhosOC rows gs t)
  | [], t => by
    unfold rhosOC
    refine discX_d_eq (show rows + 0 = rhosBd rows [] by simp [rhosBd])
      (discX_bindT (discX_jcChVecOC G k h47 t rows) ?_)
    exact discX_ret _ fun _ hm => (Option.some.inj hm).symm
  | g :: gs, t => by
    unfold rhosOC
    refine discX_d_eq (show g.2.length + (rhosBd rows gs + 0) = rhosBd rows (g :: gs) by
        simp only [rhosBd, List.map_cons, List.sum_cons]; omega)
      (discX_bindT (discX_jcChVecOC G k h47 t g.2.length) (discX_bindT (discX_rhosOC rows gs _) ?_))
    exact discX_ret _ fun _ hm => (Option.some.inj hm).symm

/-- The vector absorbs advance nothing. -/
theorem discX_absorbVecsOC : ∀ (vs : List (List Fp2)) (t : Tr),
    DiscX k G t.counter.toNat 0 (fun t' : Tr => some t'.counter.toNat) (absorbVecsOC vs t)
  | [], t => discX_ret _ fun _ hm => (Option.some.inj hm).symm
  | v :: vs, t => by
    unfold absorbVecsOC
    rw [ocFoldl]
    exact discX_bindT (discX_jcAbOC G k h47 t _ _) (discX_absorbVecsOC vs _)

/-- **The PCS prover's log is below `rhosBd T.rows.length (pGroups ..) + idxSq nQ nQ`.** -/
theorem discU_pcsProveOC (lv : List (Array Dig)) (prm : PcsPrm) (T : Table) (claims : List ZClaim) (t : Tr) :
    DiscU k G t.counter.toNat (rhosBd T.rows.length (pGroups prm T claims) + idxSq prm.nQ prm.nQ) (fun _ => True)
      (pcsProveOC lv prm T claims t) := by
  unfold pcsProveOC
  refine discU_mono (d := rhosBd T.rows.length (pGroups prm T claims) + (0 + (0 + idxSq prm.nQ prm.nQ))) (by omega)
    (discU_bindT (discX_rhosOC G k h47 _ _ t) ?_)
  refine discU_bindT (discX_absorbVecsOC G k h47 _ _) ?_
  refine discU_bindT (discX_jcAbOC G k h47 _ _ _) ?_
  exact discU_bind_ret _ (discU_jcChIdxOC G k h47 _ _ _)

/-- **A PCS opening on a stored tree** (`pcsStoredOC`): below the same bound, at the shape's parameters. -/
theorem discU_pcsStoredOC (lv : List (Array Dig)) (g : CommitShape) (table : Table) (root : Dig)
    (cs : List Block.ZClaim) (t : Tr) {ok : Except String Block.OpeningZk → Prop} :
    DiscU k G t.counter.toNat (rhosBd table.rows.length
        (pGroups ⟨g.logN, 2 ^ (g.depth - g.logN), g.checks, g.checks⟩ table (cs.map toZClaim)) + idxSq g.checks g.checks)
      ok (pcsStoredOC lv g table root cs t) := by
  unfold pcsStoredOC
  split
  · exact discU_ret _
  split
  · exact discU_ret _
  exact discU_bind_ret _ (discU_pcsProveOC G k h47 _ _ _ _ t)

end Prove

/-! ## 3. The PCS check -/

section Check

variable {lr : ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec.LeafRule} {L : ℕ}
  (lo : LeafOC lr L) (G : QB L → Dig) (k : Option Dig)

theorem logBelow_jcHOC_key (n : ℕ) (q : HIn) (hk : q.key ≠ k) : LogBelow k n G (jcHOC (L := L) q) := by
  unfold jcHOC
  split
  · intro y hy
    rw [OC.queries_ask, List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact sqBelow_key_ne hk
    · exact logBelow_ret _ y hy
  · exact logBelow_ret _

/-- **A Merkle path check** asks only node queries. -/
theorem logBelow_jcFoldPathOC (tag : MTag) (hn : tag.node ≠ k) (n : ℕ) :
    ∀ (cur : Dig) (idx : ℕ) (path : List Dig), LogBelow k n G (jcFoldPathOC (L := L) tag cur idx path)
  | cur, idx, [] => logBelow_ret _
  | cur, idx, sib :: rest => by
    unfold jcFoldPathOC
    refine logBelow_bind (logBelow_jcHOC_key G k n _ ?_) (logBelow_jcFoldPathOC tag hn n _ _ rest)
    split <;> exact hn

/-- **The column checks are free** under the tag's keys. -/
theorem logBelow_colsCheckOC (tag : MTag) (hlo : ∀ s b m, LogBelow k m G (lo.oc tag s b)) (hn : tag.node ≠ k)
    (root : Dig) (rows : ℕ) (rhos : List (List Fp2)) (evAt : ℕ → List Fp2) (m : ℕ) :
    ∀ (cs : List OCol) (ws : List ℕ), LogBelow k m G (colsCheckOC lo tag root rows rhos evAt cs ws)
  | [], ws => by
    rw [colsCheckOC]
    exact logBelow_ret _
  | (j, col, salt, path) :: cs, [] => by
    rw [colsCheckOC]
    exact logBelow_ret _
  | (j, col, salt, path) :: cs, wj :: ws => by
    rw [colsCheckOC]
    split_ifs
    · exact logBelow_ret _
    · exact logBelow_ret _
    refine logBelow_bind (hlo _ _ m) (logBelow_bind (logBelow_jcFoldPathOC G k tag hn m _ _ _) ?_)
    split
    · exact logBelow_ret _
    · split
      · exact logBelow_ret _
      · exact logBelow_colsCheckOC tag hlo hn root rows rhos evAt m cs ws

variable (h47 : 47 ≤ L)
include h47

/-- **An accepted PCS check advances exactly `rhosBd rows (groupZclaims ..) + idxSq nQ nQ`.** -/
theorem discX_pcsVerifyOC (tag : MTag) (hlo : ∀ s b m, LogBelow k m G (lo.oc tag s b)) (hn : tag.node ≠ k)
    (prm : PcsPrm) (pt : ℕ → Fp) (ev : Fp → List (List Fp2) → List Fp2) (root : Dig) (rows cmLogCols : ℕ)
    (claims : List ZClaim) (op : OpeningZk) (t : Tr) :
    DiscX k G t.counter.toNat (rhosBd rows (groupZclaims claims rows prm.logCols) + idxSq prm.nQ prm.nQ)
      (eC fun t' : Tr => t'.counter.toNat) (pcsVerifyOC lo tag prm pt ev root rows cmLogCols claims op t) := by
  unfold pcsVerifyOC
  split
  · exact discX_err _ rfl
  split
  · exact discX_err _ rfl
  split
  · exact discX_err _ rfl
  split
  · exact discX_err _ rfl
  refine discX_bindT (discX_rhosOC G k h47 rows _ t) ?_
  split
  · exact discX_err _ rfl
  refine discX_d_eq (Nat.zero_add _) (discX_bindT (discX_absorbVecsOC G k h47 _ _) ?_)
  split
  · exact discX_err _ rfl
  refine discX_d_eq (Nat.zero_add _) (discX_bindT (discX_jcAbOC G k h47 _ _ _) ?_)
  refine discX_d_eq (Nat.add_zero _) (discX_bind (discX_jcChIdxOC G k h47 _ prm.nQ prm.nn) fun m' hm' => ?_)
  revert hm'
  generalize (jcChIdxOC (L := L) _ prm.nQ prm.nn).run G = ci
  rcases ci with _ | ⟨idx, t3⟩
  · intro hm'
    cases hm'
  · intro _
    refine ⟨t3.counter.toNat, rfl, ?_⟩
    dsimp only
    split
    · exact discX_err _ rfl
    refine discX_bind_free (fun m => logBelow_colsCheckOC lo G k tag hlo hn _ _ _ _ m _ _) ?_
    refine discX_ret _ fun m hm => ?_
    revert hm
    split
    · intro hm; cases hm
    · intro hm; exact (Option.some.inj hm).symm

/-- **An accepted `pcsAtR` check** advances exactly `rhosBd rows (groupZclaims ..) + idxSq q q`. -/
theorem discX_pcsAtOC (tag : MTag) (hlo : ∀ s b m, LogBelow k m G (lo.oc tag s b)) (hn : tag.node ≠ k)
    (logN lr' q : ℕ) (root : Dig) (rows : ℕ) (cl : List Block.ZClaim) (o : Block.OpeningZk) (t : Tr) :
    DiscX k G t.counter.toNat (rhosBd rows (groupZclaims (cl.map toZClaim) rows logN) + idxSq q q)
      (eC fun t' : Tr => t'.counter.toNat) (pcsAtOC lo tag logN lr' q root rows cl o t) := by
  unfold pcsAtOC
  refine discX_post _ (discX_pcsVerifyOC lo G k h47 tag hlo hn (⟨logN, 2 ^ lr', q, q⟩ : PcsPrm)
    (cosetPt (rootFp (logN + lr'))) (colEncLag (rootFp logN) (2 ^ logN) q) root rows logN (cl.map toZClaim) (toOZ o) t)
    fun m hm => ?_
  revert hm
  generalize (pcsVerifyOC lo tag (⟨logN, 2 ^ lr', q, q⟩ : PcsPrm) (cosetPt (rootFp (logN + lr')))
    (colEncLag (rootFp logN) (2 ^ logN) q) root rows logN (cl.map toZClaim) (toOZ o) t).run G = e
  cases e with
  | error x => intro hm; cases hm
  | ok a => intro hm; exact hm

end Check

/-! ## 4. The opening checks (transcript dropped) -/

section Open

variable {L : ℕ} (G : QB L → Dig) (k : Option Dig) (h47 : 47 ≤ L)
include h47

theorem discX_groupDrawsOC : ∀ (n : ℕ) (t : Tr),
    DiscX k G t.counter.toNat n (eC fun t' : Tr => t'.counter.toNat) (groupDrawsOC (L := L) n t)
  | 0, t => discX_ret _ fun _ hm => (Option.some.inj hm).symm
  | n + 1, t => by
    rw [groupDrawsOC]
    refine discX_d_eq (show 1 + n = n + 1 by omega) (discX_bindT (discX_jcSqOC G k h47 t) ?_)
    split
    · exact discX_err _ rfl
    · exact discX_groupDrawsOC n _

theorem discX_gdFoldOC : ∀ (cs : List ℕ) (t : Tr),
    DiscX k G t.counter.toNat cs.sum (eC fun t' : Tr => t'.counter.toNat) (gdFoldOC (L := L) cs t)
  | [], t => discX_ret _ fun _ hm => (Option.some.inj hm).symm
  | c :: cs, t => by
    rw [gdFoldOC, List.sum_cons]
    exact discX_ebind (discX_groupDrawsOC G k h47 c t) fun t' _ => discX_gdFoldOC cs t'

theorem discU_openingChallengesOC (counts : List ℕ) (rows prox : ℕ) (t : Tr) :
    DiscU k G t.counter.toNat (counts.sum + rows) okEJ (openingChallengesOC (L := L) counts rows prox t) := by
  unfold openingChallengesOC
  refine discU_mono (d := counts.sum + (rows + 0)) (by omega)
    (discU_ebindX (discX_gdFoldOC G k h47 counts t) fun t1 _ => ?_)
  exact discU_bindT (d2 := 0) (discX_jcChVecOC G k h47 t1 rows) (discU_ret _)

/-- **An accepted opening check is below `Σ` group sizes `+ rows`**, the group sizes counted by `groupZclaims` at ANY
row count `r`. -/
theorem discU_checkOpeningOC (g : OpenGeom) (logN : ℕ) (claims : List Block.ZClaim) (t : Tr) (r : ℕ) :
    DiscU k G t.counter.toNat
      (((groupZclaims (claims.map toZClaim) r logN).map fun x => x.2.length).sum + g.rows) okEJ
      (checkOpeningOC (L := L) g logN claims t) := by
  unfold checkOpeningOC
  cases ha : auditClaims claims (2 ^ logN) g.rows g.siteRows g.sumRows g.prox with
  | error x => exact discU_ret _
  | ok u =>
    cases hg : openingGroupsAt claims logN with
    | error x => exact discU_ret _
    | ok gs =>
      have hcnt := ZK60.HonestShield.openingGroupsAt_counts_eq_groupZclaims claims r logN gs
        (ZK60.HonestShield.auditClaims_parts_nonempty claims (2 ^ logN) g.rows g.siteRows g.sumRows g.prox
          (by cases u; exact ha)) hg
      have hs : (gs.map (·.2)).sum = ((groupZclaims (claims.map toZClaim) r logN).map fun x => x.2.length).sum :=
        congrArg List.sum hcnt
      rw [ebind_retOk, ebind_retOk]
      split
      · exact discU_ret _
      · exact discU_mono (le_of_eq (by rw [hs])) (discU_openingChallengesOC G k h47 (gs.map (·.2)) g.rows g.prox t)

/-- **An accepted token-endpoint check is below `1 + data + epMaskRows`.** -/
theorem discU_checkTokenEpOC (cl : List Block.ZClaim) (data n : ℕ) (t : Tr) :
    DiscU k G t.counter.toNat (1 + (data + StageV.epMaskRows)) okEJ (checkTokenEpOC (L := L) cl data n t) := by
  unfold checkTokenEpOC
  split
  · split
    · split
      · exact discU_mono (by simp) (discU_openingChallengesOC G k h47 [1] _ _ t)
      · exact discU_ret _
    · exact discU_ret _
  · exact discU_ret _

end Open

/-! ## Non-vacuity -/

/-- Non-vacuity. Fixture: a start transcript; premise: it is the toy start; conclusion: the row combinations of no
group with `2` proximity rows advance exactly `2` under its key at the oracle `0`, and (failure control) they do NOT
advance at least `3`. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Tr
  premises t := t = toyT
  honestAccepts t :=
    DiscX (L := 64) t.key (fun _ => zeroDig) t.counter.toNat 2
      (fun r : List (List Fp2) × List Fp2 × Tr => some r.2.2.counter.toNat) (rhosOC 2 [] t) ∧
    ¬ Disc (L := 64) t.key (fun _ => zeroDig) t.counter.toNat 3
      (fun r : List (List Fp2) × List Fp2 × Tr => some r.2.2.counter.toNat) (rhosOC 2 [] t)

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  have hx := discX_rhosOC (L := 64) (fun _ => zeroDig) toyT.key (by omega) 2 [] toyT
  have hx2 : DiscX (L := 64) toyT.key (fun _ => zeroDig) toyT.counter.toNat 2
      (fun r : List (List Fp2) × List Fp2 × Tr => some r.2.2.counter.toNat) (rhosOC 2 [] toyT) :=
    discX_d_eq (by simp [rhosBd]) hx
  refine ⟨toyT, rfl, hx2, fun h => ?_⟩
  have hl := OC.length_queries_le (fun _ : QB 64 => zeroDig) (rhosOC (L := 64) 2 [] toyT) _
    (ZK60.Lib.SegmentRun.JPrivacy.QLOpen.rhosOC_bounded 2 [] toyT)
  have h0 : toyT.counter.toNat = 0 := rfl
  have hb : rhosBd 2 [] = 2 := rfl
  obtain ⟨h1, -, -⟩ := h _ rfl (by omega)
  obtain ⟨h2, -, -⟩ := hx2 _ rfl (by omega)
  omega

end ZK60.Lib.SegmentRun.JHonest.FreshOpenJ
