/-
One-query `RootProg` and `PProg` twins for the single-query salted-column leaf rule (profile J v2).

Placed beside `HonestShieldProgBase.lean` (`colDigestP`, `saltLeafP`, `rootOfP`), without modifying any existing Lean
file. Provides:
1. `leafAtSalted`, `rootOfSalted`, `pathOfSalted`, `verifyPath_honest_salted`, and `verifyColumnSalted_honest`:
   honest table commitment and verification under `saltedColLeaf H tag salt col`.
2. `saltedColLeafColP` and `saltedColLeafP`: single-query `RootProg` twins of `colDigestP` / `saltLeafP` (one `.ext`
   query of length `32 + 8 * col.length ≠ 47`, `Sep key` for every `key`, `SqLE 0`).
3. `rootOfSaltedP`: `RootProg` for `rootOfSalted` via `treeRootP` and `saltedColLeafP`.
4. `saltedLeafLayerPProg` (`PProg` one-query leaf layer with `DepIn ∅`, `PtLE n`, `QLE n`, and exact `run` agreement
   with `saltedColLeaf`), directly usable by zero-knowledge privacy proofs without any `.dep` column-digest queries.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.HonestShieldProgBase
import ZK60Formal.ExecMerkleSalted
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false

namespace ZK60.HonestShield

open ZK60 ZK60.Exec ZK60.Sound ZK60.HonestOpen ZK60.HonestOracle ZK60.HonestRun ZK60.ZKHonest

/-! ## 1. Honest table commitment under `saltedColLeaf` -/

section TableSalted

variable (H : HIn → Dig) (tag : MTag)

/-- Single-query salted leaf of column `j` of table `T`: `H(tag.leaf; T.salts j ‖ colBytes (T.cols j))`. -/
def leafAtSalted (T : Table) (j : ℕ) : Dig :=
  saltedColLeaf H tag (T.salts j) (T.cols j)

/-- Honest Merkle root over `2^depth` single-query salted leaves (internal nodes use `tag.node`, unchanged). -/
def rootOfSalted (depth : ℕ) (T : Table) : Dig :=
  ZK60.Complete.treeRoot (merkleEnc tag) H depth (leafAtSalted H tag T)

/-- Honest authentication path of column `j` in the single-query salted tree. -/
def pathOfSalted (depth : ℕ) (T : Table) (j : ℕ) : List Dig :=
  ZK60.Complete.treePath (merkleEnc tag) H depth (leafAtSalted H tag T) j

theorem pathOfSalted_length (depth : ℕ) (T : Table) (j : ℕ) :
    (pathOfSalted H tag depth T j).length = depth :=
  ZK60.Complete.treePath_length (merkleEnc tag) H depth _ j

/-- The honest path verifies against `rootOfSalted` from `saltedColLeaf`. -/
theorem verifyPath_honest_salted (depth : ℕ) (T : Table) (j : ℕ) (hj : j < 2 ^ depth) :
    verifyPath H tag (rootOfSalted H tag depth T) j (saltedColLeaf H tag (T.salts j) (T.cols j))
      (pathOfSalted H tag depth T j) = true := by
  unfold verifyPath
  rw [decide_eq_true_eq, foldPath_eq_climb]
  exact ZK60.Complete.climb_treePath (merkleEnc tag) H depth (leafAtSalted H tag T) j hj

/-- Full executable opening check passes on honest single-query table commitments. -/
theorem verifyColumnSalted_honest (depth rows : ℕ) (T : Table) (j : ℕ) (hj : j < 2 ^ depth)
    (hlen : (T.cols j).length = rows) :
    verifyColumnSalted H tag depth rows (rootOfSalted H tag depth T) j (T.cols j) (T.salts j)
      (pathOfSalted H tag depth T j) = true := by
  unfold verifyColumnSalted
  simp only [pathOfSalted_length, hlen, decide_true, Bool.true_and, verifyPath_honest_salted H tag depth T j hj]

end TableSalted

/-! ## 2. One-query `RootProg` twins (`saltedColLeafP`, `saltedColLeafColP`, `rootOfSaltedP`) -/

section RootProgSalted

/-- One-query `RootProg` for `saltedColLeaf H tag s col` (any salt and column, e.g. stage or tower columns). -/
def saltedColLeafColP (tag : MTag) (s : Dig) (col : List Fp) :
    RootProg (fun H => saltedColLeaf H tag s col) where
  p := .ext ⟨tag.leaf, s.toList ++ colBytes col⟩ (fun ld => .done ld)
  final_eq _ _ := rfl
  sep _ := ⟨Or.inr (saltColBytes_length_ne_47 s col), fun _ => trivial⟩
  sq _ := trivial

/-- One-query `RootProg` twin of `saltLeafP`: hashes `T.salts j ‖ colBytes (T.cols j)` under `tag.leaf` in a single
`.ext` query (`32 + 8 * len ≠ 47`, `Sep key` for all `key`, `SqLE 0`). -/
def saltedColLeafP (tag : MTag) (T : Table) (j : ℕ) :
    RootProg (fun H => leafAtSalted H tag T j) :=
  saltedColLeafColP tag (T.salts j) (T.cols j)

/-- `RootProg` twin of `rootOfP` using `saltedColLeafP` at the leaves and `treeRootP` for internal nodes. -/
def rootOfSaltedP (tag : MTag) (d : ℕ) (T : Table) :
    RootProg (fun H => rootOfSalted H tag d T) where
  p := (treeRootP tag d (v := fun H i => leafAtSalted H tag T i) (fun i => saltedColLeafP tag T i) 0).p
  final_eq H t := by
    have h := (treeRootP tag d (v := fun H i => leafAtSalted H tag T i) (fun i => saltedColLeafP tag T i) 0).final_eq H t
    simpa [rootOfSalted] using h
  sep := (treeRootP tag d (v := fun H i => leafAtSalted H tag T i) (fun i => saltedColLeafP tag T i) 0).sep
  sq := (treeRootP tag d (v := fun H i => leafAtSalted H tag T i) (fun i => saltedColLeafP tag T i) 0).sq

end RootProgSalted

/-! ## 3. Zero-`.dep` `PProg` leaf layer for single-query salted columns -/

section PProgSalted

private def pprogAndThen {Q D α β : Type} : PProg Q D α → (α → PProg Q D β) → PProg Q D β
  | .ret a, f => f a
  | .dep z k, f => .dep z (fun d => pprogAndThen (k d) f)
  | .pt z k, f => .pt z (fun d => pprogAndThen (k d) f)

private theorem pprogAndThen_run {Q D α β : Type} (G : Q → D) :
    ∀ (p : PProg Q D α) (f : α → PProg Q D β),
      (pprogAndThen p f).run G = (f (p.run G)).run G
  | .ret _, _ => rfl
  | .dep z k, f => pprogAndThen_run G (k (G z)) f
  | .pt z k, f => pprogAndThen_run G (k (G z)) f

private theorem pprogAndThen_ptLE {Q D α β : Type} :
    ∀ (p : PProg Q D α) (f : α → PProg Q D β) (m n : ℕ),
      p.PtLE m → (∀ a, (f a).PtLE n) → (pprogAndThen p f).PtLE (m + n)
  | .ret a, f, m, n, _, hf => by
    have hmono : ∀ {γ : Type} (q : PProg Q D γ) {a b : ℕ}, q.PtLE a → a ≤ b → q.PtLE b := by
      intro γ q
      induction q with
      | ret _ => intro _ _ _ _; trivial
      | dep _ k ihk => intro a b h hab d; exact ihk d (h d) hab
      | pt _ k ihk => intro a b h hab; exact ⟨by have := h.1; omega, fun d => ihk d (h.2 d) (by omega)⟩
    exact hmono (f a) (hf a) (Nat.le_add_left n m)
  | .dep _ k, f, m, n, hp, hf => fun d => pprogAndThen_ptLE (k d) f m n (hp d) hf
  | .pt _ k, f, m, n, hp, hf =>
    ⟨by have := hp.1; omega, fun d => by
      have h1 := pprogAndThen_ptLE (k d) f (m - 1) n (hp.2 d) hf
      have hsub : m - 1 + n = m + n - 1 := by have := hp.1; omega
      rwa [hsub] at h1⟩

private theorem pprogAndThen_qLE {Q D α β : Type} :
    ∀ (p : PProg Q D α) (f : α → PProg Q D β) (m n : ℕ),
      p.QLE m → (∀ a, (f a).QLE n) → (pprogAndThen p f).QLE (m + n)
  | .ret a, f, m, n, _, hf => by
    have hmono : ∀ {γ : Type} (q : PProg Q D γ) {a b : ℕ}, q.QLE a → a ≤ b → q.QLE b := by
      intro γ q
      induction q with
      | ret _ => intro _ _ _ _; trivial
      | dep _ k ihk => intro a b h hab; exact ⟨by have := h.1; omega, fun d => ihk d (h.2 d) (by omega)⟩
      | pt _ k ihk => intro a b h hab; exact ⟨by have := h.1; omega, fun d => ihk d (h.2 d) (by omega)⟩
    exact hmono (f a) (hf a) (Nat.le_add_left n m)
  | .dep _ k, f, m, n, hp, hf =>
    ⟨by have := hp.1; omega, fun d => by
      have h1 := pprogAndThen_qLE (k d) f (m - 1) n (hp.2 d) hf
      have hsub : m - 1 + n = m + n - 1 := by have := hp.1; omega
      rwa [hsub] at h1⟩
  | .pt _ k, f, m, n, hp, hf =>
    ⟨by have := hp.1; omega, fun d => by
      have h1 := pprogAndThen_qLE (k d) f (m - 1) n (hp.2 d) hf
      have hsub : m - 1 + n = m + n - 1 := by have := hp.1; omega
      rwa [hsub] at h1⟩

private theorem pprogAndThen_depIn {Q D α β : Type} {S : Set Q} :
    ∀ (p : PProg Q D α) (f : α → PProg Q D β),
      p.DepIn S → (∀ a, (f a).DepIn S) → (pprogAndThen p f).DepIn S
  | .ret a, _, _, hf => hf a
  | .dep _ k, f, hp, hf => ⟨hp.1, fun d => pprogAndThen_depIn (k d) f (hp.2 d) hf⟩
  | .pt _ k, f, hp, hf => fun d => pprogAndThen_depIn (k d) f (hp d) hf

/-- Emit `n` single-query salted leaves as pure `.pt` queries (`0` `.dep` queries), returning `Fin n → Dig`. -/
def saltedLeafLayerPProg (Lq : ℕ) (tag : MTag) :
    ∀ (n : ℕ) (colOf : Fin n → List Fp), (Fin n → Dig) →
      (∀ j, 32 + 8 * (colOf j).length ≤ Lq) → PProg (QB Lq) Dig (Fin n → Dig)
  | 0, _, _, _ => .ret (fun _ => zeroDig)
  | n + 1, colOf, saltOf, hlen =>
    .pt (tag.leaf, ⟨(saltOf 0).toList ++ colBytes (colOf 0), by
        rw [saltColBytes_length]; exact hlen 0⟩) fun ld =>
      pprogAndThen
        (saltedLeafLayerPProg Lq tag n (fun j => colOf j.succ) (fun j => saltOf j.succ) (fun j => hlen j.succ))
        fun rest => .ret (Fin.cons (α := fun _ => Dig) ld rest)

theorem saltedLeafLayerPProg_run (Lq : ℕ) (tag : MTag) (G : QB Lq → Dig) :
    ∀ (n : ℕ) (colOf : Fin n → List Fp) (saltOf : Fin n → Dig)
      (hlen : ∀ j, 32 + 8 * (colOf j).length ≤ Lq) (j : Fin n),
      (saltedLeafLayerPProg Lq tag n colOf saltOf hlen).run G j =
        saltedColLeaf (liftH G) tag (saltOf j) (colOf j)
  | 0, _, _, _, j => (Nat.not_lt_zero j.val j.isLt).elim
  | n + 1, colOf, saltOf, hlen, j => by
    unfold saltedLeafLayerPProg
    show (pprogAndThen (saltedLeafLayerPProg Lq tag n (fun i => colOf i.succ) (fun i => saltOf i.succ)
      (fun i => hlen i.succ))
      (fun rest => .ret (Fin.cons (α := fun _ => Dig)
        (G (tag.leaf, ⟨(saltOf 0).toList ++ colBytes (colOf 0), by rw [saltColBytes_length]; exact hlen 0⟩))
        rest))).run G j = _
    rw [pprogAndThen_run]
    refine Fin.cases ?_ (fun k => ?_) j
    · simp only [PProg.run, Fin.cons_zero]
      exact (liftH_eq G tag.leaf ((saltOf 0).toList ++ colBytes (colOf 0))
        (by rw [saltColBytes_length]; exact hlen 0)).symm
    · simp only [PProg.run, Fin.cons_succ]
      exact saltedLeafLayerPProg_run Lq tag G n (fun i => colOf i.succ) (fun i => saltOf i.succ)
        (fun i => hlen i.succ) k

/-- Every single-query salted leaf layer makes at most `n` `.pt` queries, at most `n` total queries, and **zero** `.dep`
queries (`DepIn ∅`). -/
theorem saltedLeafLayerPProg_spec (Lq : ℕ) (tag : MTag) :
    ∀ (n : ℕ) (colOf : Fin n → List Fp) (saltOf : Fin n → Dig)
      (hlen : ∀ j, 32 + 8 * (colOf j).length ≤ Lq),
      let p := saltedLeafLayerPProg Lq tag n colOf saltOf hlen
      p.PtLE n ∧ p.QLE n ∧ p.DepIn ∅
  | 0, _, _, _ => ⟨trivial, trivial, trivial⟩
  | n + 1, colOf, saltOf, hlen => by
    have ih := saltedLeafLayerPProg_spec Lq tag n (fun j => colOf j.succ) (fun j => saltOf j.succ)
      (fun j => hlen j.succ)
    refine ⟨⟨Nat.zero_lt_succ n, fun ld => ?_⟩, ⟨Nat.zero_lt_succ n, fun ld => ?_⟩, fun ld => ?_⟩
    · have h := pprogAndThen_ptLE
        (saltedLeafLayerPProg Lq tag n (fun j => colOf j.succ) (fun j => saltOf j.succ) (fun j => hlen j.succ))
        (fun rest => .ret (Fin.cons (α := fun _ => Dig) ld rest)) n 0 ih.1 (fun _ => trivial)
      simpa using h
    · have h := pprogAndThen_qLE
        (saltedLeafLayerPProg Lq tag n (fun j => colOf j.succ) (fun j => saltOf j.succ) (fun j => hlen j.succ))
        (fun rest => .ret (Fin.cons (α := fun _ => Dig) ld rest)) n 0 ih.2.1 (fun _ => trivial)
      simpa using h
    · exact pprogAndThen_depIn
        (saltedLeafLayerPProg Lq tag n (fun j => colOf j.succ) (fun j => saltOf j.succ) (fun j => hlen j.succ))
        (fun rest => .ret (Fin.cons (α := fun _ => Dig) ld rest)) ih.2.2 (fun _ => trivial)

end PProgSalted

/-! ## 4. Non-vacuity -/

namespace Salted

private def fxDig (b : UInt8) : Dig := ⟨List.replicate 32 b, by simp⟩
private def fxH (q : HIn) : Dig :=
  let k : UInt8 := match q.key with | some d => d.toList.headD 0 | none => 0
  fxDig (k * 3 + q.msg.headD 0 * 7 + q.msg[32]?.getD 0 * 19 + UInt8.ofNat q.msg.length * 5)
private def fxTag : MTag := ⟨some (fxDig 1), some (fxDig 2), some (fxDig 3)⟩
private def fxTable : Table where
  rows := [[Fp.new 3, Fp.new 5]]
  cols j := [Fp.new (UInt64.ofNat (j + 1))]
  salts j := fxDig (UInt8.ofNat (j + 10))
private def fxTr : Tr := ⟨fxDig 0, 0, some (fxDig 9)⟩

theorem saltedRootProg_fixture :
    ((saltedColLeafP fxTag fxTable 0).p.final fxH fxTr).2 = leafAtSalted fxH fxTag fxTable 0 ∧
    ((rootOfSaltedP fxTag 1 fxTable).p.final fxH fxTr).2 = rootOfSalted fxH fxTag 1 fxTable ∧
    verifyColumnSalted fxH fxTag 1 1 (rootOfSalted fxH fxTag 1 fxTable) 0 (fxTable.cols 0) (fxTable.salts 0)
      (pathOfSalted fxH fxTag 1 fxTable 0) = true :=
  ⟨congrArg Prod.snd ((saltedColLeafP fxTag fxTable 0).final_eq fxH fxTr),
   congrArg Prod.snd ((rootOfSaltedP fxTag 1 fxTable).final_eq fxH fxTr),
   verifyColumnSalted_honest fxH fxTag 1 1 fxTable 0 (by decide) rfl⟩

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises j := j < 2
  honestAccepts j :=
    ((saltedColLeafP fxTag fxTable j).p.final fxH fxTr).2 = leafAtSalted fxH fxTag fxTable j ∧
    verifyColumnSalted fxH fxTag 1 1 (rootOfSalted fxH fxTag 1 fxTable) j (fxTable.cols j) (fxTable.salts j)
      (pathOfSalted fxH fxTag 1 fxTable j) = true

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(0 : ℕ), by dsimp [nonVacuitySpec]; decide, saltedRootProg_fixture.1, saltedRootProg_fixture.2.2⟩

end Salted

end ZK60.HonestShield
