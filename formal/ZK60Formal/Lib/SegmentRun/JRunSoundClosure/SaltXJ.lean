/-
Profile J v2 (D109), the reduction's opening-extraction step at the SALTED leaf: **the tag-checked extraction of an
opening of a single-query salted Merkle commitment** (`ExecMerkleSalted.SaltedMerkleEnc`: leaf `H(leafQ salt column)`,
nodes `H(nodeQ l r)`), and its failure bound in any run.

The v1 extraction (`RunEpBExt.ebOpenX`, `RunEpXExt.epx_open_of_opens`, `epx_fail_run`) reads the two-query leaf of
`MerkleEnc` (`colQ`, then `leafQ`). The v2 leaf is one query, so the extraction is one lookup shorter:

* `sNode`, `sDescP`, **`sOpenX`**: the checked descent (each found node accepted only if it IS `nodeQ l r`) and the
  checked leaf (the found preimage of the leaf-level digest accepted only if it IS `leafQ salt column`);
* **`sDescP_climb`**, **`sOpenX_opens`**: on a log consistent with the oracle every opening it returns opens (no event);
* `sKids`, `sTargets`, `sTargets_card`: the digests a logged question names as a node's child (at most two per
  question, and the root);
* **`sDesc_of_climb`**, **`sOpen_of_opens`**: where an opening opens, the checked extraction returns it, unless the
  extraction's bad event `ExtBad` holds of the verifier's queries (`openQs`, the leaf query and the climb);
* **`epxG_fail_run`**: L16's run bound GENERIC in the encoding: for any per-question kid set `kd` (at most three
  digests a question), any opening predicate `Op` with queries `oq`, and any failure `Bad` that forces `ExtBad` at the
  targets `tgG kd`, the failure is at most `collBound T D + (2T² + (1 + nr)·T)/|D|` (the v1 bound, unchanged); at v1,
  `tgG (nodeKids ∪ leafKid)` IS `MerkleEnc.targets` (`tgG_v1`); **`sOpenX_fail_run`**: the salted instance.

No new premise. Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at a two-entry log over `ℕ`, consistent with a toy oracle,
the extraction returns the logged opening and it opens (`sOpenX_two`, `fx_sOpenX_some`, `sOpenX_opens`); failure fixture: at the empty log it returns nothing (`fx_sOpenX_none`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.RunEpXExt
import ZK60Formal.ExecMerkleSalted
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SaltXJ

open ZK60 ZK60.Sound ZK60.Exec
open scoped ENNReal
open Finset

/-! ## 1. The checked extraction and its soundness -/

section Ext

variable {Q D S Col : Type} (M : SaltedMerkleEnc Q D S Col) [DecidableEq Q] [DecidableEq D]

/-- **A found node, checked**: the first logged question whose answer is `t`, decoded as a node `(l, r)`, accepted
only if it IS the node query `nodeQ l r`. -/
def sNode (L : List (Q × D)) (t : D) : Option (D × D) :=
  (findPre L t).bind fun y => (M.nodeDec y).bind fun lr => if M.nodeQ lr.1 lr.2 = y then some lr else none

/-- **The checked descent with its path**: from a digest `t` at height `h`, the leaf-level digest at position `j` and
the siblings met, bottom up. -/
def sDescP (L : List (Q × D)) : ℕ → ℕ → D → Option (D × List D)
  | 0, _, t => some (t, [])
  | h + 1, j, t =>
    match sNode M L t with
    | some lr =>
      (sDescP L h j (if (j / 2 ^ h) % 2 = 0 then lr.1 else lr.2)).map
        (fun r => (r.1, r.2 ++ [if (j / 2 ^ h) % 2 = 0 then lr.2 else lr.1]))
    | none => none

/-- **A found salted leaf, checked**: the first logged question whose answer is `ℓ`, decoded as `(salt, column)`,
accepted only if it IS the leaf query `leafQ salt column`. -/
def sLeaf (L : List (Q × D)) (ℓ : D) : Option (S × Col) :=
  (findPre L ℓ).bind fun y => (M.leafDec y).bind fun sc => if M.leafQ sc.1 sc.2 = y then some sc else none

/-- **THE TAG-CHECKED EXTRACTION OF A SALTED OPENING** at position `j` of a tree of height `h` with this root: the
checked descent to the leaf-level digest, its logged preimage checked as `leafQ salt column`; the opening
`(column, salt, path)`. -/
def sOpenX (L : List (Q × D)) (h j : ℕ) (root : D) : Option (MerkleOpening D S Col) :=
  (sDescP M L h j root).bind fun lp => (sLeaf M L lp.1).map fun sc => ⟨sc.2, sc.1, lp.2⟩

/-- The salted climb along `p ++ [s]` ends with one more node query, at the bit `|p|` of the position. -/
theorem sClimb_append (H : Q → D) (p : List D) (s : D) :
    ∀ (j : ℕ) (cur : D), M.climb H j cur (p ++ [s]) = H (M.stepQ (j / 2 ^ p.length) (M.climb H j cur p) s) := by
  induction p with
  | nil => intro j cur; simp [SaltedMerkleEnc.climb]
  | cons s' p ih =>
    intro j cur
    simp only [List.cons_append, SaltedMerkleEnc.climb, List.length_cons]
    rw [ih, Nat.div_div_eq_div_mul, ← pow_succ']

/-- The node queries of the salted climb along `p ++ [s]`. -/
theorem sClimbQs_append (H : Q → D) (p : List D) (s : D) :
    ∀ (j : ℕ) (cur : D), M.climbQs H j cur (p ++ [s])
      = M.climbQs H j cur p ++ [M.stepQ (j / 2 ^ p.length) (M.climb H j cur p) s] := by
  induction p with
  | nil => intro j cur; simp [SaltedMerkleEnc.climb, SaltedMerkleEnc.climbQs]
  | cons s' p ih =>
    intro j cur
    simp only [List.cons_append, SaltedMerkleEnc.climbQs, SaltedMerkleEnc.climb, List.length_cons]
    rw [ih, Nat.div_div_eq_div_mul, ← pow_succ']

theorem s_findPre_H (H : Q → D) (L : List (Q × D)) (hL : ∀ e ∈ L, e.2 = H e.1) {t : D} {y : Q}
    (hy : findPre L t = some y) : H y = t := by
  obtain ⟨e, he, he1, he2⟩ := findPre_some hy
  rw [← he1, ← hL e he, he2]

/-- **THE CHECKED DESCENT FOLLOWS A CLIMB**: on a log consistent with the oracle, if the checked descent from `t` at
height `h` returns `ℓ` and the path `p`, then `p` has `h` entries and the salted climb from `ℓ` along `p` reaches `t`. -/
theorem sDescP_climb (H : Q → D) (L : List (Q × D)) (hL : ∀ e ∈ L, e.2 = H e.1) (j : ℕ) :
    ∀ (h : ℕ) (t ℓ : D) (p : List D), sDescP M L h j t = some (ℓ, p) → p.length = h ∧ M.climb H j ℓ p = t
  | 0, t, ℓ, p, hd => by
    simp only [sDescP, Option.some.injEq, Prod.mk.injEq] at hd
    rw [← hd.1, ← hd.2]
    exact ⟨rfl, rfl⟩
  | h + 1, t, ℓ, p, hd => by
    rcases hn : sNode M L t with _ | lr
    · simp only [sDescP, hn, reduceCtorEq] at hd
    · obtain ⟨y, hy, hy2⟩ := Option.bind_eq_some_iff.mp hn
      obtain ⟨lr', -, hif⟩ := Option.bind_eq_some_iff.mp hy2
      by_cases hq : M.nodeQ lr'.1 lr'.2 = y
      · rw [ite_eq_left hq] at hif
        have hlr : lr' = lr := Option.some.inj hif
        rw [hlr] at hq
        simp only [sDescP, hn] at hd
        obtain ⟨⟨ℓ', p'⟩, hd', heq⟩ := Option.map_eq_some_iff.mp hd
        simp only [Prod.mk.injEq] at heq
        rw [← heq.1, ← heq.2]
        obtain ⟨hlen, hcl⟩ := sDescP_climb H L hL j h _ ℓ' p' hd'
        have hst : M.stepQ (j / 2 ^ h) (if (j / 2 ^ h) % 2 = 0 then lr.1 else lr.2)
            (if (j / 2 ^ h) % 2 = 0 then lr.2 else lr.1) = y := by
          unfold SaltedMerkleEnc.stepQ
          by_cases hb : (j / 2 ^ h) % 2 = 0
          · simp only [hb, ↓reduceIte]
            exact hq
          · simp only [hb, ↓reduceIte]
            exact hq
        refine ⟨by simp [hlen], ?_⟩
        rw [sClimb_append, hlen, hcl, hst, s_findPre_H H L hL hy]
      · rw [ite_eq_right hq] at hif
        cases hif

/-- **EVERY OPENING THE CHECKED SALTED EXTRACTION RETURNS OPENS**: on a log consistent with the oracle, no event. -/
theorem sOpenX_opens (H : Q → D) (L : List (Q × D)) (hL : ∀ e ∈ L, e.2 = H e.1) (h j : ℕ) (root : D)
    (o : MerkleOpening D S Col) (hx : sOpenX M L h j root = some o) : M.Opens H h root j o := by
  unfold sOpenX at hx
  obtain ⟨⟨ℓ, p⟩, hd, hrest⟩ := Option.bind_eq_some_iff.mp hx
  obtain ⟨sc, hsc, hco⟩ := Option.map_eq_some_iff.mp hrest
  obtain ⟨y, hy, hy2⟩ := Option.bind_eq_some_iff.mp hsc
  obtain ⟨sc', -, hif⟩ := Option.bind_eq_some_iff.mp hy2
  by_cases hq : M.leafQ sc'.1 sc'.2 = y
  · rw [ite_eq_left hq] at hif
    have hsc' : sc' = sc := Option.some.inj hif
    rw [hsc'] at hq
    obtain ⟨hlen, hcl⟩ := sDescP_climb M H L hL j h root ℓ p hd
    rw [← hco]
    refine ⟨hlen, ?_⟩
    show M.climb H j (H (M.leafQ sc.1 sc.2)) p = root
    rw [hq, s_findPre_H H L hL hy, hcl]
  · rw [ite_eq_right hq] at hif
    cases hif

end Ext

/-! ## 2. The targets and the completeness of the extraction outside the bad event -/

section Tg

variable {Q D S Col : Type} (M : SaltedMerkleEnc Q D S Col) [DecidableEq Q] [DecidableEq D]

/-- **The targets of a per-question kid set**: the root and every digest a logged question names. -/
def tgG (kd : Q → Finset D) (L : List (Q × D)) (root : D) : Finset D :=
  insert root ((L.map Prod.fst).toFinset.biUnion kd)

/-- **At v1 they ARE `MerkleEnc.targets`** (kids: node children and leaf contents). -/
theorem tgG_v1 (M1 : MerkleEnc Q D S Col) (L : List (Q × D)) (root : D) :
    tgG (fun y => M1.nodeKids y ∪ M1.leafKid y) L root = M1.targets L root := rfl

/-- The children a logged question names as a salted node. -/
def sKids (y : Q) : Finset D :=
  match M.nodeDec y with
  | some lr => {lr.1, lr.2}
  | none => ∅

theorem sKids_card (y : Q) : (sKids M y).card ≤ 3 := by
  unfold sKids
  split
  · exact card_le_two.trans (by norm_num)
  · simp

/-- **The salted targets**: the root and every node child a logged question names. -/
def sTargets (L : List (Q × D)) (root : D) : Finset D := tgG (sKids M) L root

theorem sTargets_card (L : List (Q × D)) (root : D) : (sTargets M L root).card ≤ 3 * L.length + 1 := by
  unfold sTargets tgG
  refine (card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
  refine card_biUnion_le.trans ?_
  calc ∑ y ∈ (L.map Prod.fst).toFinset, (sKids M y).card
      ≤ ∑ _y ∈ (L.map Prod.fst).toFinset, 3 := sum_le_sum (fun y _ => sKids_card M y)
    _ = 3 * (L.map Prod.fst).toFinset.card := by rw [sum_const, smul_eq_mul, mul_comm]
    _ ≤ 3 * L.length := Nat.mul_le_mul_left _ ((List.toFinset_card_le _).trans (by simp))

theorem root_mem_sTargets (L : List (Q × D)) (root : D) : root ∈ sTargets M L root := mem_insert_self _ _

theorem sKid_mem_sTargets {L : List (Q × D)} {root : D} {y : Q} (hy : y ∈ L.map Prod.fst) {lr : D × D}
    (hd : M.nodeDec y = some lr) : lr.1 ∈ sTargets M L root ∧ lr.2 ∈ sTargets M L root := by
  have hk : lr.1 ∈ sKids M y ∧ lr.2 ∈ sKids M y := by
    unfold sKids
    rw [hd]
    simp
  exact ⟨mem_insert_of_mem (mem_biUnion.mpr ⟨y, List.mem_toFinset.mpr hy, hk.1⟩),
    mem_insert_of_mem (mem_biUnion.mpr ⟨y, List.mem_toFinset.mpr hy, hk.2⟩)⟩

theorem nodeDec_stepQS (j : ℕ) (cur sib : D) :
    M.nodeDec (M.stepQ j cur sib) = some (if j % 2 = 0 then (cur, sib) else (sib, cur)) := by
  unfold SaltedMerkleEnc.stepQ
  split_ifs
  · exact M.nodeDec_nodeQ cur sib
  · exact M.nodeDec_nodeQ sib cur

/-- **THE CHECKED DESCENT FOLLOWS THE CLIMB** (salted): if the climb along `p` from `cur` reaches a target `t`, and
every node a logged question names has target children, the checked descent from `t` returns `cur` and `p`, unless the
bad event holds for the climb's queries. -/
theorem sDesc_of_climb (H : Q → D) (L : List (Q × D)) (hL : ∀ e ∈ L, e.2 = H e.1) (Tg : Finset D)
    (hTg : ∀ y ∈ L.map Prod.fst, ∀ lr, M.nodeDec y = some lr → lr.1 ∈ Tg ∧ lr.2 ∈ Tg) (j : ℕ) (p : List D) :
    ∀ (cur t : D), t ∈ Tg → M.climb H j cur p = t →
      (sDescP M L p.length j t = some (cur, p) ∧ cur ∈ Tg) ∨ ExtBad H L Tg (M.climbQs H j cur p) := by
  induction p using List.reverseRecOn with
  | nil =>
    intro cur t ht hc
    left
    simp only [SaltedMerkleEnc.climb] at hc
    subst hc
    exact ⟨rfl, ht⟩
  | append_singleton p s ih =>
    intro cur t ht hc
    rw [sClimb_append] at hc
    subst hc
    rcases find_or_bad H L hL Tg _ ht with hf | hb
    · obtain ⟨e, he, he1, -⟩ := findPre_some hf
      have hmem : M.stepQ (j / 2 ^ p.length) (M.climb H j cur p) s ∈ L.map Prod.fst :=
        he1 ▸ List.mem_map_of_mem he
      have hk := hTg _ hmem _ (nodeDec_stepQS M (j / 2 ^ p.length) (M.climb H j cur p) s)
      have hkid : M.climb H j cur p ∈ Tg := by
        by_cases hbit : (j / 2 ^ p.length) % 2 = 0
        · simpa [hbit] using hk.1
        · simpa [hbit] using hk.2
      have h1 : sNode M L (H (M.stepQ (j / 2 ^ p.length) (M.climb H j cur p) s))
          = (M.nodeDec (M.stepQ (j / 2 ^ p.length) (M.climb H j cur p) s)).bind
            (fun lr => if M.nodeQ lr.1 lr.2 = M.stepQ (j / 2 ^ p.length) (M.climb H j cur p) s then some lr
              else none) := by
        simp only [sNode, hf, Option.bind_some]
      have hnode : sNode M L (H (M.stepQ (j / 2 ^ p.length) (M.climb H j cur p) s))
          = some (if (j / 2 ^ p.length) % 2 = 0 then (M.climb H j cur p, s) else (s, M.climb H j cur p)) := by
        rw [h1, nodeDec_stepQS]
        by_cases hbit : (j / 2 ^ p.length) % 2 = 0
        · simp [hbit, SaltedMerkleEnc.stepQ]
        · simp [hbit, SaltedMerkleEnc.stepQ]
      have hdesc : sDescP M L (p ++ [s]).length j (H (M.stepQ (j / 2 ^ p.length) (M.climb H j cur p) s))
          = (sDescP M L p.length j (M.climb H j cur p)).map (fun r => (r.1, r.2 ++ [s])) := by
        rw [List.length_append, List.length_singleton, sDescP, hnode]
        by_cases hbit : (j / 2 ^ p.length) % 2 = 0
        · simp [hbit]
        · simp [hbit]
      rcases ih cur _ hkid rfl with ⟨hd, hcur⟩ | hb'
      · left
        refine ⟨?_, hcur⟩
        simp only [hdesc, hd, Option.map_some]
      · right
        refine hb'.mono (fun w hw => ?_)
        rw [sClimbQs_append]
        exact List.mem_append_left _ hw
    · right
      refine hb.mono (fun w hw => ?_)
      rw [List.mem_singleton] at hw
      rw [hw, sClimbQs_append]
      simp

/-- **THE CHECKED SALTED EXTRACTION RETURNS THE WHOLE OPENING UNLESS BAD**: if an opening at position `j` opens
against `root`, the checked extraction from the log returns it, unless one of the verifier's queries collides with a
logged question or a never-logged verifier's query has an answer among the salted targets. -/
theorem sOpen_of_opens (H : Q → D) (L : List (Q × D)) (hL : ∀ e ∈ L, e.2 = H e.1) (root : D)
    {h j : ℕ} {o : MerkleOpening D S Col} (ho : M.Opens H h root j o) :
    sOpenX M L h j root = some o ∨ ExtBad H L (sTargets M L root) (M.openQs H j o) := by
  rcases sDesc_of_climb M H L hL (sTargets M L root) (fun y hy lr hd => sKid_mem_sTargets M hy hd) j o.path
      (M.leafDigest H o.salt o.col) root (root_mem_sTargets M L root) ho.2 with ⟨hd, hℓ⟩ | hb
  · rw [ho.1] at hd
    rcases find_or_bad H L hL (sTargets M L root) (M.leafQ o.salt o.col) hℓ with hf | hb
    · left
      have hl : sLeaf M L (M.leafDigest H o.salt o.col) = some (o.salt, o.col) := by
        unfold sLeaf SaltedMerkleEnc.leafDigest
        rw [hf, Option.bind_some, M.leafDec_leafQ, Option.bind_some, ite_eq_left rfl]
      unfold sOpenX
      rw [hd, Option.bind_some, hl, Option.map_some]
    · right
      exact hb.mono (fun v hv => by rw [List.mem_singleton] at hv; simp [SaltedMerkleEnc.openQs, hv])
  · right
    exact hb.mono (fun v hv => by simp [SaltedMerkleEnc.openQs, hv])

end Tg

/-! ## 3. The run bound, generic in the encoding -/

section Run

variable {Q D : Type} [Fintype Q] [DecidableEq Q] [Fintype D] [Nonempty D] [DecidableEq D]

/-- **The digests a run's log names for a generic extractor**: every kid of a logged question, every root a logged
question (or the query itself) absorbs, and the roots the replayed prover outputs. -/
def extNamedG (kd : Q → Finset D) (absOf : Q → Option D) {α : Type} (A : OC Q D α) (rootsOf : α → List D)
    (P : List (Q × D)) (y : Q) : Finset D :=
  (P.map Prod.fst).toFinset.biUnion (fun y' => kd y' ∪ (absOf y').toFinset)
    ∪ (absOf y).toFinset ∪ ((A.replay P).map (fun r => (rootsOf r.1).toFinset)).getD ∅

omit [Fintype Q] [Fintype D] [Nonempty D] in
theorem extNamedG_card (kd : Q → Finset D) (hkd : ∀ y, (kd y).card ≤ 3) (absOf : Q → Option D) {α : Type}
    (A : OC Q D α) (rootsOf : α → List D) (nr : ℕ) (hnr : ∀ a, (rootsOf a).length ≤ nr) (P : List (Q × D)) (y : Q) :
    (extNamedG kd absOf A rootsOf P y).card ≤ 4 * P.length + (1 + nr) := by
  unfold extNamedG
  have hk : ∀ y', (kd y' ∪ (absOf y').toFinset).card ≤ 4 := by
    intro y'
    have h3 := ChainEnc.option_card_toFinset_le (absOf y')
    have := card_union_le (kd y') (absOf y').toFinset
    have := hkd y'
    omega
  have hb : ((P.map Prod.fst).toFinset.biUnion (fun y' => kd y' ∪ (absOf y').toFinset)).card ≤ 4 * P.length := by
    refine card_biUnion_le.trans ?_
    calc ∑ y' ∈ (P.map Prod.fst).toFinset, (kd y' ∪ (absOf y').toFinset).card
        ≤ ∑ _y' ∈ (P.map Prod.fst).toFinset, 4 := sum_le_sum (fun y' _ => hk y')
      _ = 4 * (P.map Prod.fst).toFinset.card := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ 4 * P.length := Nat.mul_le_mul_left _ ((List.toFinset_card_le _).trans (by simp))
  have h4 := ChainEnc.option_card_toFinset_le (absOf y)
  have h5 : (((A.replay P).map (fun r => (rootsOf r.1).toFinset)).getD ∅).card ≤ nr := by
    rcases A.replay P with _ | r
    · simp
    · simp only [Option.map_some, Option.getD_some]
      exact (List.toFinset_card_le _).trans (hnr _)
  refine (card_union_le _ _).trans ?_
  have := card_union_le ((P.map Prod.fst).toFinset.biUnion (fun y' => kd y' ∪ (absOf y').toFinset))
    (absOf y).toFinset
  omega

/-- **AN EXTRACTION FAILURE THAT FORCES THE BAD EVENT IS RARE, IN ANY RUN, FOR ANY ENCODING** (`RunEpXExt.epx_fail_run`
with the encoding abstracted to a kid set `kd`, an opening predicate `Op` and its queries `oq`). -/
theorem epxG_fail_run (kd : Q → Finset D) (hkd : ∀ y, (kd y).card ≤ 3) (absOf : Q → Option D) {α β O : Type}
    (A : OC Q D α) (rootsOf : α → List D) (nr : ℕ) (hnr : ∀ a, (rootsOf a).length ≤ nr) (V : α → OC Q D β) (T : ℕ)
    (hCm : (A.bind V).Bounded T) (Op : (Q → D) → ℕ → D → ℕ → O → Prop) (oq : (Q → D) → ℕ → O → List Q)
    (Bad : List (Q × D) → ℕ → ℕ → D → O → Prop)
    (hBad : ∀ (H : Q → D) (L : List (Q × D)), (∀ e ∈ L, e.2 = H e.1) →
      ∀ (r : D) (h j : ℕ) (o : O), Op H h r j o → Bad L h j r o → ExtBad H L (tgG kd L r) (oq H j o)) :
    prH (fun H => ∃ r ∈ rootsOf (A.run H), ∃ (h j : ℕ) (o : O), Op H h r j o
        ∧ (∀ v ∈ oq H j o, v ∈ OC.queries H (A.bind V))
        ∧ Bad (cutAt absOf r (A.runLog H).2) h j r o)
      ≤ collBound T D + ((2 * T * T + (1 + nr) * T : ℕ) : ℝ≥0∞) / Fintype.card D := by
  classical
  set Cm := A.bind V with hCmdef
  set FX : List (Q × D) → Q → Finset D := extNamedG kd absOf A rootsOf with hFX
  have hcoll := collision_prob_le Cm T hCm
  have hfr := freshHitQ_prob_le_gen Cm T hCm FX (fun t => 4 * t + (1 + nr))
    (fun P y => extNamedG_card kd hkd absOf A rootsOf nr hnr P y)
  have hfr' : prH (fun H => FreshHitQ FX (Cm.runLog H).2)
      ≤ ((2 * T * T + (1 + nr) * T : ℕ) : ℝ≥0∞) / Fintype.card D :=
    hfr.trans (ENNReal.div_le_div_right (Nat.cast_le.mpr (sum_range_four_mul_add_le (1 + nr) T)) _)
  refine le_trans (MeasureTheory.measure_mono ?_) ((MeasureTheory.measure_union_le _ _).trans
    (add_le_add hcoll hfr'))
  rintro H ⟨r, hr, h, j, o, hop, hv, hne⟩
  set Lp := (A.runLog H).2 with hLp
  set Lc := cutAt absOf r Lp with hLcdef
  obtain ⟨Lr, hLr⟩ : ∃ Lr, (Cm.runLog H).2 = Lp ++ Lr := ⟨_, OC.runLog_bind H A V⟩
  have hLpQ : ∀ y ∈ Lp.map Prod.fst, y ∈ OC.queries H Cm := by
    intro y hy
    show y ∈ (Cm.runLog H).2.map Prod.fst
    rw [hLr, List.map_append]
    exact List.mem_append_left _ hy
  have hLcA : ∀ e ∈ Lc, e.2 = H e.1 := fun e he => OC.runLog_answer H A e (List.mem_of_mem_take he)
  obtain ⟨v, hvq, hb⟩ := hBad H Lc hLcA r h j o hop hne
  rcases hb with ⟨y, hy, hyv, hHy⟩ | ⟨hvL, hvT⟩
  · left
    have hyLp : y ∈ Lp.map Prod.fst := by
      obtain ⟨e', he', rfl⟩ := List.mem_map.mp hy
      exact List.mem_map_of_mem (List.mem_of_mem_take he')
    exact ⟨y, hLpQ y hyLp, v, hv v hvq, hyv, hHy⟩
  · right
    have hvC : v ∈ (Cm.runLog H).2.map Prod.fst := hv v hvq
    refine freshHitQ_of_first H (OC.runLog_answer H Cm) FX hvC (fun t e ht he hfirst => ?_)
    set c := Lp.findIdx (isAbsAt absOf r) with hc
    have hLc : Lc = Lp.take c := rfl
    have hsplit : (Cm.runLog H).2 = Lc ++ (Lp.drop c ++ Lr) := by
      rw [hLr, hLc, ← List.append_assoc, List.take_append_drop]
    have htc : Lc.length ≤ t := first_after_prefix hvL (by rw [← hsplit]; exact ht) he
    have hpre : Lc <+: (Cm.runLog H).2.take t := by
      rw [hsplit, List.take_append, List.take_of_length_le htc]
      exact List.prefix_append _ _
    rw [tgG, Finset.mem_insert] at hvT
    rcases hvT with hvr | hvb
    · rw [hvr]
      by_cases hcl : c < Lp.length
      · have hpc : isAbsAt absOf r (Lp[c]'hcl) = true := List.findIdx_getElem
        have hra : absOf (Lp[c]'hcl).1 = some r := by simpa [isAbsAt] using hpc
        have hLclen : Lc.length = c := by rw [hLc, List.length_take, min_eq_left hcl.le]
        have hLc_c : (Cm.runLog H).2[c]? = some (Lp[c]'hcl) := by
          rw [hLr, List.getElem?_append_left hcl, List.getElem?_eq_getElem hcl]
        rcases Nat.lt_or_ge c t with hlt | hge
        · have hmem : (Lp[c]'hcl).1 ∈ ((Cm.runLog H).2.take t).map Prod.fst := mem_take_of_getElem? hLc_c hlt
          refine mem_union_left _ (mem_union_left _ (mem_biUnion.mpr ⟨_, List.mem_toFinset.mpr hmem, ?_⟩))
          refine mem_union_right _ ?_
          rw [hra]
          simp
        · have htc' : t = c := le_antisymm hge (hLclen ▸ htc)
          rw [htc'] at ht
          have hee : e = Lp[c]'hcl := Option.some.inj (ht.symm.trans hLc_c)
          refine mem_union_left _ (mem_union_right _ ?_)
          rw [← he, hee, hra]
          simp
      · have hcl' : c = Lp.length := le_antisymm List.findIdx_le_length (not_lt.mp hcl)
        have hLcLp : Lc = Lp := by rw [hLc, hcl', List.take_length]
        have htLp : Lp.length ≤ t := hLcLp ▸ htc
        have hrep : A.replay ((Cm.runLog H).2.take t) = some (A.run H, Lp.length) := by
          rw [hLr, List.take_append, List.take_of_length_le htLp]
          exact OC.replay_runLog_append H A _
        refine mem_union_right _ ?_
        rw [hrep]
        simp [hr]
    · obtain ⟨y', hy', hvy'⟩ := mem_biUnion.mp hvb
      have hy'P : y' ∈ ((Cm.runLog H).2.take t).map Prod.fst := by
        obtain ⟨e', he', rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hy')
        exact List.mem_map_of_mem (hpre.subset he')
      exact mem_union_left _ (mem_union_left _ (mem_biUnion.mpr ⟨y', List.mem_toFinset.mpr hy'P,
        mem_union_left _ hvy'⟩))

/-- **THE SALTED EXTRACTION FAILS RARELY, IN ANY RUN**: an opening that opens against one of the prover's roots, all of
whose queries the run asked, but which the checked salted extraction from the prover's log cut at that root's first
absorption does not return, has probability at most `collBound T D + (2T² + (1 + nr)·T)/|D|`. -/
theorem sOpenX_fail_run {S Col : Type} (M : SaltedMerkleEnc Q D S Col) (absOf : Q → Option D) {α β : Type}
    (A : OC Q D α) (rootsOf : α → List D) (nr : ℕ) (hnr : ∀ a, (rootsOf a).length ≤ nr) (V : α → OC Q D β) (T : ℕ)
    (hCm : (A.bind V).Bounded T) :
    prH (fun H => ∃ r ∈ rootsOf (A.run H), ∃ (h j : ℕ) (o : MerkleOpening D S Col), M.Opens H h r j o
        ∧ (∀ v ∈ M.openQs H j o, v ∈ OC.queries H (A.bind V))
        ∧ sOpenX M (cutAt absOf r (A.runLog H).2) h j r ≠ some o)
      ≤ collBound T D + ((2 * T * T + (1 + nr) * T : ℕ) : ℝ≥0∞) / Fintype.card D :=
  epxG_fail_run (sKids M) (sKids_card M) absOf A rootsOf nr hnr V T hCm (fun H h r j o => M.Opens H h r j o)
    (fun H j o => M.openQs H j o) (fun L hh jj rr oo => sOpenX M L hh jj rr ≠ some oo)
    (fun H L hL r h j o hop hne => (sOpen_of_opens M H L hL r hop).resolve_left hne)

end Run

/-! ## 4. Non-vacuity -/

/-- **A depth-1 opening logged in order is extracted**: at the log `[(leafQ s c, ℓ), (nodeQ ℓ sib, root)]` with
`ℓ ≠ root`, the checked extraction at position `0` returns `(c, s, [sib])`, for every salted encoding. -/
theorem sOpenX_two {Q D S Col : Type} [DecidableEq Q] [DecidableEq D] (M : SaltedMerkleEnc Q D S Col) (s : S)
    (c : Col) (ℓ sib root : D) (hne : ℓ ≠ root) :
    sOpenX M [(M.leafQ s c, ℓ), (M.nodeQ ℓ sib, root)] 1 0 root = some ⟨c, s, [sib]⟩ := by
  have hfr : findPre [(M.leafQ s c, ℓ), (M.nodeQ ℓ sib, root)] root = some (M.nodeQ ℓ sib) := by
    simp [findPre, List.find?, hne]
  have hfl : findPre [(M.leafQ s c, ℓ), (M.nodeQ ℓ sib, root)] ℓ = some (M.leafQ s c) := by
    simp [findPre, List.find?]
  have hn : sNode M [(M.leafQ s c, ℓ), (M.nodeQ ℓ sib, root)] root = some (ℓ, sib) := by
    simp [sNode, hfr, M.nodeDec_nodeQ]
  have hl : sLeaf M [(M.leafQ s c, ℓ), (M.nodeQ ℓ sib, root)] ℓ = some (s, c) := by
    simp [sLeaf, hfl, M.leafDec_leafQ]
  simp [sOpenX, sDescP, hn, hl]

/-- A toy salted encoding over `ℕ`: a question is a kind (`0` leaf, `1` node) and two numbers. -/
def fxToyS : SaltedMerkleEnc (ℕ × ℕ × ℕ) ℕ ℕ ℕ where
  leafQ s c := (0, s, c)
  nodeQ l r := (1, l, r)
  leafDec q := if q.1 = 0 then some (q.2.1, q.2.2) else none
  nodeDec q := if q.1 = 1 then some (q.2.1, q.2.2) else none
  leafDec_leafQ _ _ := rfl
  nodeDec_nodeQ _ _ := rfl

/-- The toy oracle the fixture's log is consistent with: the leaf `(salt 3, column 4)` hashes to `5`, the node
`(5, 7)` to `9`, everything else to `0`. -/
def fxToyH (q : ℕ × ℕ × ℕ) : ℕ :=
  if q = (0, 3, 4) then 5 else if q = (1, 5, 7) then 9 else 0

/-- The fixture's log. -/
def fxLog : List ((ℕ × ℕ × ℕ) × ℕ) := [((0, 3, 4), 5), ((1, 5, 7), 9)]

/-- **Fixture.** The checked extraction at position `0` of the depth-1 tree with root `9` returns `(4, 3, [7])`, and by
`sOpenX_opens` that opening opens under the toy oracle. -/
theorem fx_sOpenX_some : sOpenX fxToyS fxLog 1 0 9 = some ⟨4, 3, [7]⟩ :=
  sOpenX_two fxToyS 3 4 5 7 9 (by decide)

theorem fx_log_consistent : ∀ e ∈ fxLog, e.2 = fxToyH e.1 := by decide

/-- **Failure fixture.** At the empty log the extraction returns nothing. -/
theorem fx_sOpenX_none : sOpenX fxToyS ([] : List ((ℕ × ℕ × ℕ) × ℕ)) 1 0 9 = none := rfl

/-- Premises: the fixture log is consistent with the toy oracle. Honest: the extraction returns the opening and it opens
(`sOpenX_opens`); control: the empty log gives nothing. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := List ((ℕ × ℕ × ℕ) × ℕ)
  premises L := ∀ e ∈ L, e.2 = fxToyH e.1
  honestAccepts L := sOpenX fxToyS L 1 0 9 = some ⟨4, 3, [7]⟩
    ∧ fxToyS.Opens fxToyH 1 9 0 ⟨4, 3, [7]⟩
    ∧ sOpenX fxToyS ([] : List ((ℕ × ℕ × ℕ) × ℕ)) 1 0 9 = none

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨fxLog, fx_log_consistent, fx_sOpenX_some,
    sOpenX_opens fxToyS fxToyH fxLog fx_log_consistent 1 0 9 _ fx_sOpenX_some, fx_sOpenX_none⟩

end ZK60.Lib.SegmentRun.JRunSoundClosure.SaltXJ
