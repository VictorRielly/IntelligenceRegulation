/-
D102 step 7, lane J7 tower soundness, bridge B3 (D63, profile J `w16b6j-dev-v1`; ruling R1, 2026-12-04): **the
concrete extracted source table `Vx`** the tie `CsTie` (bridge B1) reads, built from the Merkle extraction at the
run's own cuts and roots, and the concrete W2 table `Vw2` that `W2GoodB` (bridge B6) reads.

The run's extraction cuts (`cutsOf`, `ExtractW16Block.lean`) cut the prover's log at the first query whose chain item
absorbs the root's BYTES (`absOfC (chainEncB ..)` at `root.toList`); the first rung's extraction lemmas
(`firstA/H_auth_eq_extracted`, `B6bFirstAH.lean`) cut at a `Dig`-valued reader. `cutAt_congr` and `absDigC_iff` show
the two cuts are the same list, so the table `CsTie` reads and the columns the first rung's Merkle extraction speaks
about are one object.

**What is defined and proved.**
* `cutAt_congr`: two readers that recognise the same queries give the same cut. `absDigC` (the digest a chain query
  absorbs), `absDigC_iff`, **`cutO_absOfC`**, **`cutsOf_a`**, **`cutsOf_h`**, `cutsOf_m`: each of the run's three
  cuts is `cutAt (absDigC (chainEncB ..))` at the core's root digest.
* `colXR` (the column extracted under a role's tag at a cut and a root read from bytes), `wAH` (A's words normalized
  to A's lane count `nA`, then H's; the column the code's `srcCol` reads, `oldCols`, `B6bFirstExec.lean`), `wX`, **`VxJ`** (the source table:
  `srcTab` of `wX`, `B6bFirstTable.lean`; the export for the closure lane's `BlkInst` constructor: `Vx := VxJ tags L
  h64 nA dA dH pos kr rows`), `UxJ` (U's row from the same columns).
* **`colXR_a_of_auth`**, **`colXR_h_of_auth`**, **`wX_of_auth`**: outside the code's A/H extraction failure event
  (`EvFirstAH` with the reader `absDigC (chainEncB ..)`, bounded by `firstAH_code_extract_fail`), at every position
  whose A and H columns the executable `authenticate` accepts against the prover's roots, the table's column is the
  accepted columns' words (A's then H's), at the run's cuts `cutsOf` and roots `rootsOf`: the same arguments `CsTie`
  is evaluated at in `evFirstSrc`.
* **`vxJ_folded_of_auth`**: there, the code's folded value and U value of that column (`srcCol`) are the model's
  `folded ρ (VxJ ..) j` (`binLaterRung`) and `UxJ .. j`.
* `mapM_some_mem`, **`oldCols_mem`**: every old column of an accepted `oldCols` (the first rung's column loop) is at
  its position, has A's and H's columns authenticated, and its generator target is `srcCol` of A's words then H's.
* `xW2J`, **`Vw2J`** (the W2 table at the verifier's W2 root, cut at that root's absorb under the W2-root label
  `absLbl lbl`: the export for `W2GoodB`'s `Vw2`), `gYlog_vw2J` (the log reader `gYlog` of `B6bFirstLog.lean` reads
  the same table), **`vw2J_of_auth`** (outside W2's extraction failure event, an accepted W2 column is the table's
  column at its position).

* `vxJ_congr` (the table reads only the A and H cuts and roots), **`vxLog`** (the table read from a log: the prover's
  part `proverLog A P` cut at the roots a statement names; what the bind's and the first rung's statements on the
  code's chain read, bridge B5), **`vxLog_stable`** (frozen once both roots' absorbs are logged: the table part of
  `fs_code_handoff_log_pos_step`'s `hrd₁`), **`vxLog_run`** (on the whole run's log, at the prover's roots,
  `vxLog = VxJ (cutsOf ..) (rootsOf ..)`, the table of `evFirstSrc`).

No new probability bound: definitions and pointwise equalities outside the existing extraction events.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JTowerSound
import ZK60Formal.B6bFirstJoin
import ZK60Formal.B6bFirstTable

set_option autoImplicit false

namespace ZK60.Lib.SegmentRun.JTower

open ZK60.Sound
open ZK60.Exec
open ZK60.Exec.Block
open ZK60.Exec.Link
open ZK60.J.Blk
open ZK60.B6b.TowerExec (Shp Role Col authenticate srcTab srcURow srcCol eqW w2Tab w2ColX absLbl oldCols OldCol
  FirstGeo srcCol_folded_tab)
open ZK60.Circuit (GF)
open scoped ENNReal

/-! ## 1. Two readers, one cut -/

section Cut

variable {Q D β β' : Type} [DecidableEq β] [DecidableEq β']

/-- **Two readers that recognise the same queries give the same cut.** -/
theorem cutAt_congr (absOf : Q → Option β) (r : β) (absOf' : Q → Option β') (r' : β')
    (h : ∀ y, absOf y = some r ↔ absOf' y = some r') (P : List (Q × D)) :
    cutAt absOf r P = cutAt absOf' r' P := by
  have hf : isAbsAt (D := D) absOf r = isAbsAt absOf' r' := by
    funext e
    unfold isAbsAt
    exact decide_eq_decide.mpr (h e.1)
  unfold cutAt
  rw [hf]

end Cut

/-! ## 2. The run's cuts at the roots' digests -/

section DigCut

variable {L : ℕ} {Q : Type}

/-- **The digest a chain query absorbs**: its absorbed bytes, read as a digest. -/
def absDigC (C : ChainEnc (ItB L) Q Dig) (y : Q) : Option Dig := (absOfC C y).bind digOf?

theorem absDigC_iff (C : ChainEnc (ItB L) Q Dig) (y : Q) (d : Dig) :
    absOfC C y = some d.toList ↔ absDigC C y = some d := by
  unfold absDigC
  constructor
  · intro h
    rw [h]
    exact digOf?_toList d
  · intro h
    obtain ⟨x, hx, hd⟩ := Option.bind_eq_some_iff.mp h
    rw [hx, digOf?_some hd]

/-- **The byte cut at a digest's bytes is the digest cut.** -/
theorem cutO_absOfC (C : ChainEnc (ItB L) Q Dig) {D : Type} (d : Dig) (P : List (Q × D)) :
    cutO (absOfC C) (some d.toList) P = cutAt (absDigC C) d P := by
  simp only [cutO]
  exact cutAt_congr _ _ _ _ (fun y => absDigC_iff C y d) P

variable (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
  (hL : (startMsg domain).length ≤ L)

/-- **The run's A cut** is the digest cut at the core's A root. -/
theorem cutsOf_a {α : Type} (A : OC (QB L) Dig (α × Core)) (G : QB L → Dig) :
    (cutsOf key domain hs hL A G).1
      = cutAt (absDigC (chainEncB key domain hs L hL)) (A.run G).2.aRoot (A.runLog G).2 := by
  unfold cutsOf cuts3 rootsOf
  exact cutO_absOfC _ _ _

/-- **The run's H cut** is the digest cut at the core's H root. -/
theorem cutsOf_h {α : Type} (A : OC (QB L) Dig (α × Core)) (G : QB L → Dig) :
    (cutsOf key domain hs hL A G).2.2
      = cutAt (absDigC (chainEncB key domain hs L hL)) (A.run G).2.hRoot (A.runLog G).2 := by
  unfold cutsOf cuts3 rootsOf
  exact cutO_absOfC _ _ _

/-- The run's M cut is the digest cut at the core's mask root. -/
theorem cutsOf_m {α : Type} (A : OC (QB L) Dig (α × Core)) (G : QB L → Dig) :
    (cutsOf key domain hs hL A G).2.1
      = cutAt (absDigC (chainEncB key domain hs L hL)) (A.run G).2.maskRoot (A.runLog G).2 := by
  unfold cutsOf cuts3 rootsOf
  exact cutO_absOfC _ _ _

end DigCut

/-! ## 3. The extracted source table -/

section Table

variable (tags : Role → MTag) (L : ℕ) (h64 : 64 ≤ L)

/-- **The column extracted under role `ro`'s tag** from the cut `cut`, at depth `depth`, position `j`, at the root
whose bytes are `rb` (none when no root, or bytes that are not a digest). -/
noncomputable def colXR (ro : Role) (depth : ℕ) (cut : List (QB L × Dig)) (rb : Option (List UInt8)) (j : ℕ) :
    Option (ColV L) :=
  match rb.bind digOf? with
  | some d => (merkleEncV (tags ro) L h64).extractCol cut depth j d
  | none => none

/-- **A's words, normalized to A's `nA` lanes, then H's** (the column the code's `srcCol` reads, `oldCols`). A's
words are cut or zero-padded to exactly `nA` (Neon rulings 2026-12-05T04:21:00Z (b) and 04:30:00Z (b')): the table's
A rows then read the A cut alone at every position, also where H's column is not extracted (A's words alone) or A's
extracted column is short; an accepted A column has exactly `nA = sA.lanes` words (`auth_words_len`), so nothing
changes there. Empty when A's column is not extracted. -/
def wAH (nA : ℕ) (oa oh : Option (ColV L)) : List Fp :=
  match oa, oh with
  | some a, some h => (a.1 ++ List.replicate nA Fp.zero).take nA ++ h.1
  | some a, none => (a.1 ++ List.replicate nA Fp.zero).take nA
  | none, _ => []

variable {ι : Type}

/-- **The extracted column family**: at `j`, the A column (depth `dA`) extracted at the A cut and root, then the H
column (depth `dH`) at the H cut and root, at the domain index `pos j`. -/
noncomputable def wX (nA dA dH : ℕ) (pos : ι → ℕ) (cu : Cuts3 L) (rt : RootsO) : ι → List Fp :=
  fun j => wAH L nA (colXR tags L h64 .a dA cu.1 rt.1 (pos j)) (colXR tags L h64 .h dH cu.2.2 rt.2.2 (pos j))

/-- **The extracted source table `Vx`** (export for the `BlkInst` constructor, `CsTie`'s `Vx`): row `b` at position
`j` is row `rowIdx b` of A's words then H's (`srcTab`, zero beyond `rows`). -/
noncomputable def VxJ {K : Type} [Field K] [Algebra GF K] (nA dA dH : ℕ) (pos : ι → ℕ) (kr rows : ℕ) :
    Cuts3 L → RootsO → (Fin kr → Bool) → ι → K :=
  fun cu rt => srcTab (K := K) kr rows (wX tags L h64 nA dA dH pos cu rt)

/-- **U's row from the same extracted columns** (the two lanes after the `rows` real rows). -/
noncomputable def UxJ {K : Type} [Field K] [Algebra GF K] (U : K) (nA dA dH : ℕ) (pos : ι → ℕ) (rows : ℕ) :
    Cuts3 L → RootsO → ι → K :=
  fun cu rt => srcURow U rows (wX tags L h64 nA dA dH pos cu rt)

variable (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
  (hL : (startMsg domain).length ≤ L)
variable {α β : Type}

/-- **An accepted A column is the table's A column**: outside the code's A/H extraction failure event (reader
`absDigC (chainEncB ..)`), a column the executable check accepts against the prover's A root under A's tag is the
column `colXR` extracts at the run's A cut and A root. -/
theorem colXR_a_of_auth (A : OC (QB L) Dig (α × Core)) (V : α × Core → OC (QB L) Dig β) (G : QB L → Dig)
    (hX : ¬ EvFirstAH (merkleEncV (tags .a) L h64) (merkleEncV (tags .h) L h64)
      (absDigC (chainEncB key domain hs L hL)) A (fun o => o.2.aRoot) (fun o => o.2.hRoot) V G)
    (s : Shp) (hsr : s.role = .a) (p : ℕ) (c : Col) (hLs : 8 * s.lanes ≤ L)
    (hau : authenticate (liftH G) tags s (A.run G).2.aRoot p c = true)
    (hq : ∀ hc : 8 * c.words.length ≤ L,
      ∀ v ∈ (merkleEncV (tags .a) L h64).openQs G p ⟨⟨c.words, hc⟩, c.salt, c.path⟩, v ∈ OC.queries G (A.bind V)) :
    ∃ hc : 8 * c.words.length ≤ L,
      colXR tags L h64 .a s.codeLog (cutsOf key domain hs hL A G).1 (rootsOf (A.run G).2).1 p = some ⟨c.words, hc⟩ := by
  obtain ⟨hc, he⟩ := firstA_auth_eq_extracted tags L h64 (absDigC (chainEncB key domain hs L hL)) A
    (fun o => o.2.aRoot) (fun o => o.2.hRoot) V G hX s hsr p c hLs hau hq
  refine ⟨hc, ?_⟩
  rw [cutsOf_a]
  simp only [colXR, rootsOf, Option.bind_some, digOf?_toList]
  exact he

/-- **An accepted H column is the table's H column** (as `colXR_a_of_auth`, at the H cut and H root). -/
theorem colXR_h_of_auth (A : OC (QB L) Dig (α × Core)) (V : α × Core → OC (QB L) Dig β) (G : QB L → Dig)
    (hX : ¬ EvFirstAH (merkleEncV (tags .a) L h64) (merkleEncV (tags .h) L h64)
      (absDigC (chainEncB key domain hs L hL)) A (fun o => o.2.aRoot) (fun o => o.2.hRoot) V G)
    (s : Shp) (hsr : s.role = .h) (p : ℕ) (c : Col) (hLs : 8 * s.lanes ≤ L)
    (hau : authenticate (liftH G) tags s (A.run G).2.hRoot p c = true)
    (hq : ∀ hc : 8 * c.words.length ≤ L,
      ∀ v ∈ (merkleEncV (tags .h) L h64).openQs G p ⟨⟨c.words, hc⟩, c.salt, c.path⟩, v ∈ OC.queries G (A.bind V)) :
    ∃ hc : 8 * c.words.length ≤ L,
      colXR tags L h64 .h s.codeLog (cutsOf key domain hs hL A G).2.2 (rootsOf (A.run G).2).2.2 p
        = some ⟨c.words, hc⟩ := by
  obtain ⟨hc, he⟩ := firstH_auth_eq_extracted tags L h64 (absDigC (chainEncB key domain hs L hL)) A
    (fun o => o.2.aRoot) (fun o => o.2.hRoot) V G hX s hsr p c hLs hau hq
  refine ⟨hc, ?_⟩
  rw [cutsOf_h]
  simp only [colXR, rootsOf, Option.bind_some, digOf?_toList]
  exact he

/-- **An accepted column has exactly the shape's lane count of words** (`authenticate`'s length check). -/
theorem auth_words_len (H : HIn → Dig) (tags : Role → MTag) (s : Shp) (root : Dig) (p : ℕ) (c : Col)
    (h : authenticate H tags s root p c = true) : c.words.length = s.lanes := by
  unfold authenticate at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1.2

/-- **At an accepted position the table's column is the accepted columns' words**, A's then H's, at the run's cuts
and roots (the arguments `CsTie` is evaluated at in `evFirstSrc`). -/
theorem wX_of_auth (A : OC (QB L) Dig (α × Core)) (V : α × Core → OC (QB L) Dig β) (G : QB L → Dig)
    (hX : ¬ EvFirstAH (merkleEncV (tags .a) L h64) (merkleEncV (tags .h) L h64)
      (absDigC (chainEncB key domain hs L hL)) A (fun o => o.2.aRoot) (fun o => o.2.hRoot) V G)
    (sA sH : Shp) (hra : sA.role = .a) (hrh : sH.role = .h) (hLa : 8 * sA.lanes ≤ L) (hLh : 8 * sH.lanes ≤ L)
    (pos : ι → ℕ) (j : ι) (cA cH : Col)
    (hauA : authenticate (liftH G) tags sA (A.run G).2.aRoot (pos j) cA = true)
    (hauH : authenticate (liftH G) tags sH (A.run G).2.hRoot (pos j) cH = true)
    (hqA : ∀ hc : 8 * cA.words.length ≤ L,
      ∀ v ∈ (merkleEncV (tags .a) L h64).openQs G (pos j) ⟨⟨cA.words, hc⟩, cA.salt, cA.path⟩,
        v ∈ OC.queries G (A.bind V))
    (hqH : ∀ hc : 8 * cH.words.length ≤ L,
      ∀ v ∈ (merkleEncV (tags .h) L h64).openQs G (pos j) ⟨⟨cH.words, hc⟩, cH.salt, cH.path⟩,
        v ∈ OC.queries G (A.bind V)) :
    wX tags L h64 sA.lanes sA.codeLog sH.codeLog pos (cutsOf key domain hs hL A G) (rootsOf (A.run G).2) j
      = cA.words ++ cH.words := by
  obtain ⟨_, ha⟩ := colXR_a_of_auth tags L h64 key domain hs hL A V G hX sA hra (pos j) cA hLa hauA hqA
  obtain ⟨_, hh⟩ := colXR_h_of_auth tags L h64 key domain hs hL A V G hX sH hrh (pos j) cH hLh hauH hqH
  show wAH L sA.lanes (colXR tags L h64 .a sA.codeLog (cutsOf key domain hs hL A G).1 (rootsOf (A.run G).2).1 (pos j))
    (colXR tags L h64 .h sH.codeLog (cutsOf key domain hs hL A G).2.2 (rootsOf (A.run G).2).2.2 (pos j)) = _
  rw [ha, hh]
  show (cA.words ++ List.replicate sA.lanes Fp.zero).take sA.lanes ++ cH.words = _
  rw [List.take_left' (auth_words_len (liftH G) tags sA _ (pos j) cA hauA)]

/-- **The code's column read is the model's folded value of `Vx`**: at an accepted position (outside the A/H
extraction failure event), `srcCol` of the accepted A then H words gives `folded ρ (VxJ ..) j` (`binLaterRung`) and
U's value `UxJ .. j`, at the run's cuts and roots. -/
theorem vxJ_folded_of_auth {K : Type} [Field K] [Algebra GF K] (U : K) (hU : U ^ 2 = algebraMap GF K 7)
    [Fintype ι] {μ ν : Type} [Fintype μ] (point : List Fp2) (enc : (μ → K) →ₗ[K] (ι → K)) (e : ℕ)
    (W : (Fin point.length → Bool) → μ → K) (uw : (μ → K) → ℕ → K) (src upart : (ν → K) → μ → K)
    (hp : ∀ x ∈ point, x.Canon) (rows : ℕ) (hrows : rows ≤ 2 ^ point.length)
    (A : OC (QB L) Dig (α × Core)) (V : α × Core → OC (QB L) Dig β) (G : QB L → Dig)
    (hX : ¬ EvFirstAH (merkleEncV (tags .a) L h64) (merkleEncV (tags .h) L h64)
      (absDigC (chainEncB key domain hs L hL)) A (fun o => o.2.aRoot) (fun o => o.2.hRoot) V G)
    (sA sH : Shp) (hra : sA.role = .a) (hrh : sH.role = .h) (hLa : 8 * sA.lanes ≤ L) (hLh : 8 * sH.lanes ≤ L)
    (pos : ι → ℕ) (j : ι) (cA cH : Col)
    (hauA : authenticate (liftH G) tags sA (A.run G).2.aRoot (pos j) cA = true)
    (hauH : authenticate (liftH G) tags sH (A.run G).2.hRoot (pos j) cH = true)
    (hqA : ∀ hc : 8 * cA.words.length ≤ L,
      ∀ v ∈ (merkleEncV (tags .a) L h64).openQs G (pos j) ⟨⟨cA.words, hc⟩, cA.salt, cA.path⟩,
        v ∈ OC.queries G (A.bind V))
    (hqH : ∀ hc : 8 * cH.words.length ≤ L,
      ∀ v ∈ (merkleEncV (tags .h) L h64).openQs G (pos j) ⟨⟨cH.words, hc⟩, cH.salt, cH.path⟩,
        v ∈ OC.queries G (A.bind V))
    (fs u : Fp2) (hcol : srcCol ((List.range rows).map (eqW point)) rows (cA.words ++ cH.words) = some (fs, u)) :
    fs.toK U = (ZK60.B6b.binLaterRung enc e point.length W uw src upart).folded
        (fun n => (point.getD n Fp2.zero).toK U)
        (VxJ tags L h64 sA.lanes sA.codeLog sH.codeLog pos point.length rows (cutsOf key domain hs hL A G)
          (rootsOf (A.run G).2)) j
      ∧ u.toK U = UxJ tags L h64 U sA.lanes sA.codeLog sH.codeLog pos rows (cutsOf key domain hs hL A G)
          (rootsOf (A.run G).2) j := by
  rw [← wX_of_auth tags L h64 key domain hs hL A V G hX sA sH hra hrh hLa hLh pos j cA cH hauA hauH hqA hqH] at hcol
  exact srcCol_folded_tab U hU point enc e W uw src upart hp rows hrows _ j fs u hcol

end Table

/-! ## 4. The first rung's column loop -/

section Loop

/-- Every member of a successful `mapM` has its image in the result. -/
theorem mapM_some_mem {α β : Type} (f : α → Option β) :
    ∀ (l : List α) (r : List β), l.mapM f = some r → ∀ x ∈ l, ∃ y ∈ r, f x = some y
  | [], _, _, x, hx => by simp at hx
  | a :: l, r, h, x, hx => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨b, hb, bs, hbs, rfl⟩ := h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨b, List.mem_cons_self .., hb⟩
    · obtain ⟨y, hy, hfy⟩ := mapM_some_mem f l bs hbs x hx
      exact ⟨y, List.mem_cons_of_mem _ hy, hfy⟩

/-- **Every old column of an accepted column loop** (`oldCols`, `native.rs:1520-1534`) is at its position, has A's
and H's columns authenticated against A's and H's roots, and its generator target is `srcCol` of A's words then H's
(the column `wX_of_auth` identifies with the extracted table's). -/
theorem oldCols_mem (H : HIn → Dig) (tags : Role → MTag) (G : FirstGeo) (aRoot hRoot : Dig) (point : List Fp2)
    (pos : List ℕ) (cols : List OldCol) (gens : List (ℕ × Fp2 × Fp2))
    (h : oldCols H tags G aRoot hRoot point pos cols = some gens) :
    ∀ x ∈ List.zip pos cols, x.1 = x.2.pos ∧ authenticate H tags G.a aRoot x.1 x.2.a = true
      ∧ authenticate H tags G.h hRoot x.1 x.2.h = true
      ∧ ∃ fu, srcCol ((List.range (G.a.rows + G.h.rows)).map (eqW point)) (G.a.rows + G.h.rows)
          (x.2.a.words ++ x.2.h.words) = some fu ∧ (x.1, fu.1, fu.2) ∈ gens := by
  intro x hx
  obtain ⟨y, hy, hfy⟩ := mapM_some_mem _ _ gens h x hx
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, ZK60.B6b.TowerExec.guard_some_iff, Option.pure_def,
    Option.some.injEq, exists_const] at hfy
  obtain ⟨h1, h2, h3, fu, hfu, rfl⟩ := hfy
  exact ⟨h1, h2, h3, fu, hfu, hy⟩

end Loop

/-! ## 5. The W2 table at the verifier's W2 root -/

section W2

variable (tags : Role → MTag) (L : ℕ) (h64 : 64 ≤ L)
variable {K : Type} [Field K] {ι Rw : Type}

/-- **The W2 table from a cut log and a root** (`w2Tab` of `w2ColX`, `B6bFirstRoot.lean`/`B6bFirstW2.lean`). -/
noncomputable def xW2J (rd : List Fp → Rw → K) (pos : ι → ℕ) (depth : ℕ) : List (QB L × Dig) → Dig → Rw → ι → K :=
  fun cut r => w2Tab rd pos (w2ColX tags L h64 depth cut r)

/-- **The W2 table `Vw2`** (export for `W2GoodB`'s `Vw2`): on the prover's log `P`, at the W2 root `r` the verifier
uses, the columns extracted from `P` cut at `r`'s first absorb under the W2-root label `lbl`. -/
noncomputable def Vw2J (lbl : List UInt8) (rd : List Fp → Rw → K) (pos : ι → ℕ) (depth : ℕ) :
    List (QB L × Dig) → Dig → Rw → ι → K :=
  fun P r => xW2J tags L h64 rd pos depth (cutAt (absLbl lbl) r P) r

/-- **The log reader of `B6bFirstLog.lean` reads the same table** (uncurried), at the root the message names. -/
theorem gYlog_vw2J {M : Type} (lbl : List UInt8) (rd : List Fp → Rw → K) (pos : ι → ℕ) (depth : ℕ)
    (rootOf : M → Option Dig) (m : M) (r : Dig) (hr : rootOf m = some r) (P : List (QB L × Dig)) (x : Rw × ι) :
    ZK60.B6b.gYlog (absLbl lbl) rootOf (fun cut r (x : Rw × ι) => xW2J tags L h64 rd pos depth cut r x.1 x.2) P m x
      = Vw2J tags L h64 lbl rd pos depth P r x.1 x.2 := by
  unfold ZK60.B6b.gYlog
  rw [hr]
  rfl

variable {α β : Type}

/-- **An accepted W2 column is the W2 table's column**: outside W2's extraction failure event (reader `absLbl lbl`,
`firstW2_extract_fail`), at a position whose W2 column the executable check accepts against the root `rW`, the table
`Vw2J` on the run's log at `rW` reads the accepted column's words. -/
theorem vw2J_of_auth (lbl : List UInt8) (rd : List Fp → Rw → K) (A : OC (QB L) Dig α) (rW : α → Dig)
    (V : α → OC (QB L) Dig β) (G : QB L → Dig)
    (hX : ¬ ∃ (h j : ℕ) (o : MerkleOpening Dig Dig (ColV L)), (merkleEncV (tags .w2) L h64).Opens G h
          (rW (A.run G)) j o
        ∧ (∀ v ∈ (merkleEncV (tags .w2) L h64).openQs G j o, v ∈ OC.queries G (A.bind V))
        ∧ (merkleEncV (tags .w2) L h64).extractCol (cutAt (absLbl lbl) (rW (A.run G)) (A.runLog G).2) h j
          (rW (A.run G)) ≠ some o.col)
    (s : Shp) (hs : s.role = .w2) (pos : ι → ℕ) (j : ι) (c : Col) (hLs : 8 * s.lanes ≤ L)
    (h : authenticate (liftH G) tags s (rW (A.run G)) (pos j) c = true)
    (hq : ∀ hc : 8 * c.words.length ≤ L,
      ∀ v ∈ (merkleEncV (tags .w2) L h64).openQs G (pos j) ⟨⟨c.words, hc⟩, c.salt, c.path⟩,
        v ∈ OC.queries G (A.bind V)) (r : Rw) :
    Vw2J tags L h64 lbl rd pos s.codeLog (A.runLog G).2 (rW (A.run G)) r j = rd c.words r := by
  obtain ⟨hc, he⟩ := ZK60.B6b.TowerExec.firstW2_auth_eq_extracted tags L h64 (absLbl lbl) A rW V G hX s hs (pos j) c
    hLs h hq
  exact ZK60.B6b.TowerExec.w2Tab_some rd pos _ j ⟨c.words, hc⟩ he r

end W2

/-! ## 6. The table read from a log (bridge B5's `hrd₁`, and the event's table on the actual run) -/

section Log

variable (tags : Role → MTag) (L : ℕ) (h64 : 64 ≤ L) {ι : Type}

/-- **`VxJ` reads only the A and H cuts and roots** (not the mask's). -/
theorem vxJ_congr {K : Type} [Field K] [Algebra GF K] (nA dA dH : ℕ) (pos : ι → ℕ) (kr rows : ℕ) (cu cu' : Cuts3 L)
    (rt rt' : RootsO) (h1 : cu.1 = cu'.1) (h3 : cu.2.2 = cu'.2.2) (r1 : rt.1 = rt'.1) (r3 : rt.2.2 = rt'.2.2) :
    VxJ (K := K) tags L h64 nA dA dH pos kr rows cu rt = VxJ tags L h64 nA dA dH pos kr rows cu' rt' := by
  have hw : wX tags L h64 nA dA dH pos cu rt = wX tags L h64 nA dA dH pos cu' rt' := by
    funext j
    unfold wX
    rw [h1, h3, r1, r3]
  unfold VxJ
  rw [hw]

/-- **The source table read from a log** (the bind's statement on the code's chain reads THIS): the prover's part of
the log `P` (`proverLog A P`, recovered by replay) cut at the first absorb of the A root and of the H root the
statement names, and the columns extracted there. -/
noncomputable def vxLog {K : Type} [Field K] [Algebra GF K] {γ : Type} (A : OC (QB L) Dig γ)
    (absOf : QB L → Option Dig) (nA dA dH : ℕ) (pos : ι → ℕ) (kr rows : ℕ) (P : List (QB L × Dig)) (aRoot hRoot : Dig) :
    (Fin kr → Bool) → ι → K :=
  VxJ tags L h64 nA dA dH pos kr rows (cutAt absOf aRoot (proverLog A P), [], cutAt absOf hRoot (proverLog A P))
    (some aRoot.toList, none, some hRoot.toList)

/-- **The log table is frozen once both roots' absorbs are logged** (`cutAt_proverLog_stable` at each root): a longer
log gives the same table, the stability premise `hrd₁` of `fs_code_handoff_log_pos_step` for the bind. -/
theorem vxLog_stable {K : Type} [Field K] [Algebra GF K] {γ : Type} (A : OC (QB L) Dig γ)
    (absOf : QB L → Option Dig) (nA dA dH : ℕ) (pos : ι → ℕ) (kr rows : ℕ) (aRoot hRoot : Dig)
    (P P' : List (QB L × Dig)) (hpre : P <+: P') (ha : ∃ e ∈ P, absOf e.1 = some aRoot)
    (hh : ∃ e ∈ P, absOf e.1 = some hRoot) :
    vxLog (K := K) tags L h64 A absOf nA dA dH pos kr rows P' aRoot hRoot
      = vxLog tags L h64 A absOf nA dA dH pos kr rows P aRoot hRoot := by
  unfold vxLog
  rw [cutAt_proverLog_stable A absOf aRoot P P' hpre ha, cutAt_proverLog_stable A absOf hRoot P P' hpre hh]

/-- **On the actual run the log table is `CsTie`'s table at the run's cuts and roots**: on any log that starts with
the prover's own log (the whole run's log, the prover followed by the verifier), read at the prover's roots with the
chain reader `absDigC (chainEncB ..)`, `vxLog` is `VxJ (cutsOf ..) (rootsOf ..)`, the table of `evFirstSrc`. -/
theorem vxLog_run {K : Type} [Field K] [Algebra GF K] (nA dA dH : ℕ) (pos : ι → ℕ) (kr rows : ℕ) (key : Option Dig)
    (domain : List UInt8) (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L) {α : Type}
    (A : OC (QB L) Dig (α × Core)) (G : QB L → Dig) (R : List (QB L × Dig)) :
    vxLog (K := K) tags L h64 A (absDigC (chainEncB key domain hs L hL)) nA dA dH pos kr rows ((A.runLog G).2 ++ R)
        (A.run G).2.aRoot (A.run G).2.hRoot
      = VxJ tags L h64 nA dA dH pos kr rows (cutsOf key domain hs hL A G) (rootsOf (A.run G).2) := by
  unfold vxLog
  rw [proverLog_runLog]
  exact vxJ_congr tags L h64 nA dA dH pos kr rows _ _ _ _ (cutsOf_a key domain hs hL A G).symm
    (cutsOf_h key domain hs hL A G).symm rfl rfl

end Log

end ZK60.Lib.SegmentRun.JTower

namespace ZK60.Lib.SegmentRun.JTowerSound.Vx

open ZK60.Exec ZK60.Lib.SegmentRun.JTower

/-- The fixture's two readers on `ℕ`: `some y` and `some (y + 1)`, at `2` and `3`. -/
def nvLog : List (ℕ × Unit) := [(0, ()), (1, ()), (2, ()), (3, ())]

/-- The component's non-vacuity (gate convention): two different readers that recognise the same query (`2` read as
`2`, and as `3` by the shifted reader) — `cutAt_congr`'s premise HOLDS — give the same NONEMPTY cut (the two entries
before the absorb); and the table's column is A's words then H's (`wAH`, a one-word A column and a three-word H
column give the four words in that order; with H's column missing, A's one word is kept; a one-word A column at
`nA = 2` is padded with a zero before H's word). -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := ∀ y : ℕ, (some y = some 2 ↔ some (y + 1) = some 3)
  honestAccepts _ := cutAt (fun y : ℕ => some y) 2 nvLog = cutAt (fun y : ℕ => some (y + 1)) 3 nvLog
    ∧ cutAt (fun y : ℕ => some y) 2 nvLog = [(0, ()), (1, ())]
    ∧ wAH 64 1 (some ⟨[Fp.one], by simp⟩) (some ⟨[Fp.zero, Fp.zero, Fp.one], by simp⟩)
      = [Fp.one, Fp.zero, Fp.zero, Fp.one]
    ∧ wAH 64 1 (some ⟨[Fp.one], by simp⟩) none = [Fp.one]
    ∧ wAH 64 2 (some ⟨[Fp.one], by simp⟩) (some ⟨[Fp.one], by simp⟩) = [Fp.one, Fp.zero, Fp.one]

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨(), fun y => by simp,
    ⟨cutAt_congr _ _ _ _ (fun y => by simp) nvLog, by decide, rfl, rfl, rfl⟩⟩

end ZK60.Lib.SegmentRun.JTowerSound.Vx
