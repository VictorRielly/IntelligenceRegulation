/-
D63 for profile J (`w16b6j-dev-v1`), lane J5, MILESTONE 2: what the EXECUTABLE FIRST RUNG (`B6bFirstExec.lean`)
accepts, and its computed values read in the J2 model (`B6bFirstSound.lean`, `B6bTowerSound.lean`).

**What is proved** (every premise explicit; only `propext`, `Classical.choice`, `Quot.sound`):
* `claimBatch_target_toK`: the batched target `from_weighted` computes is, read in any `K ⊇ GF` with `U² = 7`,
  `Σ_q θ_q·v_q` over the claims in order: the model's `firstTarget v θ` with the bind's draws as `θ`;
* `foldRounds_toK`: the fold rounds' final target is J2's round polynomial `quadRound` (the model's `rp`) iterated at
  the drawn points, one point per round;
* `eqW_toK`: the row weight `eq(ρ, i)` is the product, over the point's coordinates top bit first, of `x` for a one bit
  and `1 − x` for a zero bit: the model's `bitW` product (`binLaterRung`'s `L`);
* `srcCol_toK`: one source column's folded value is `Σ_i rowW_i·row_i(at)` (the model's `folded` at that position,
  with the base-field words embedded) and its U value is the last two lanes;
* `firstJoint_eq_some_iff`, `firstBlockReplay_eq_some_iff`: each form of the first rung accepts, with outgoing W2
  batch `b2`, exactly when the claim batch forms, the round count and the U sum hold, `ε` is drawn (block: canonical,
  nonzero unless /2), every round passes `advance`, the positions are drawn after the W2 root, every column is at its
  position and authenticates against its root(s), and the BAT forms; `b2` is then the computed batch;
* `jointVerifyX_ok_iff`: J's whole tower verifier with the executable first rung, unfolded.

**Not proved here.** That the outgoing W2 WEIGHTS (`firstBatchW`: generator weights, `add_terms`, the mask target)
are the model's next-claim functional `LaterRung.nextVal` (the same gap as the later rungs in `B6bTowerExecSpec.lean`);
the block's multiproof expansion (`expand`, abstract, not trusted: every column is authenticated again); an agreement
corpus against the Rust.
-/
import ZK60Formal.B6bFirstExec
import ZK60Formal.B6bTowerExecSpec

set_option autoImplicit false

namespace ZK60.B6b.TowerExec

open ZK60.Exec
open ZK60.Circuit (gP GF)

section Values

variable {K : Type} [Field K] [Algebra GF K] (U : K) (hU : U ^ 2 = algebraMap GF K 7)

include hU in
/-- The batched-target accumulation, read in `K`. -/
theorem foldl_claimTarget_toK :
    ∀ (l : List ((ℕ × (List TermJ × Fp2)) × Fp2)) (a : Fp2), a.Canon →
      (l.foldl (fun s p => s.add (p.2.mul p.1.2.2)) a).toK U
        = a.toK U + (l.map fun p => p.2.toK U * p.1.2.2.toK U).sum
  | [], a, _ => by simp
  | p :: l, a, ha => by
    rw [List.foldl_cons, foldl_claimTarget_toK l _ (canon_add _ _), Fp2.toK_add U _ _ ha (Fp2.canon_mul _ _),
      Fp2.toK_mul U hU]
    simp only [List.map_cons, List.sum_cons]
    ring

include hU in
/-- **The batched target is the model's `firstTarget`**: `Σ_q θ_q·v_q`, the claims in order (`from_weighted`). -/
theorem claimBatch_target_toK (k width : ℕ) (allowZero : Bool) (groups : List (ℕ × List (List TermJ × Fp2)))
    (ws : List Fp2) (tgt : Fp2) (ts : List WTerm) (h : claimBatch k width allowZero groups ws = some (tgt, ts)) :
    tgt.toK U = ((List.zip (groups.flatMap fun g => g.2.map fun c => (g.1, c)) ws).map
      fun p => p.2.toK U * p.1.2.2.toK U).sum := by
  unfold claimBatch at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, guard_some_iff, exists_const, Option.pure_def,
    Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨-, -, -, -, rfl, -⟩ := h
  rw [foldl_claimTarget_toK U hU _ _ canon_zero, toK_zero, zero_add]

include hU in
/-- **The fold rounds, read in `K`**: one point per round, and the final target is `quadRound` (the model's `rp`)
iterated at the drawn points. -/
theorem foldRounds_toK (H : HIn → Dig) :
    ∀ (ms : List (Fp2 × Fp2)) (pt : List Fp2) (T : Fp2) (t : Tr) (c : List Fp2) (pt' : List Fp2) (T' : Fp2) (t' : Tr)
      (c' : List Fp2), T.Canon → foldRounds H ms pt T t c = some (pt', T', t', c') →
      ∃ xs : List Fp2, pt' = pt ++ xs ∧ xs.length = ms.length ∧
        T'.toK U = (List.zip ms xs).foldl
          (fun T mx => (ZK60.B6b.quadRound (mx.1.1.toK U, mx.1.2.toK U) T).eval (mx.2.toK U)) (T.toK U)
  | [], pt, T, t, c, pt', T', t', c', _, h => by
    simp only [foldRounds, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, -, -⟩ := h
    exact ⟨[], by simp, rfl, rfl⟩
  | m :: ms, pt, T, t, c, pt', T', t', c', hT, h => by
    simp only [foldRounds] at h
    rcases ha : advance H m T t with _ | ⟨x, T1, t1⟩
    · rw [ha] at h
      exact absurd h (by simp)
    rw [ha] at h
    obtain ⟨hk, hc⟩ := advance_target_toK H U hU m T t x T1 t1 ha hT
    obtain ⟨xs, rfl, hl, htk⟩ := foldRounds_toK H ms (pt ++ [x]) T1 t1 _ pt' T' t' c' hc h
    refine ⟨x :: xs, by simp, by simp [hl], ?_⟩
    rw [htk, hk]
    rfl

/-- One factor of `eqW`. -/
def eqWFactor (point : List Fp2) (index : ℕ) (p : Fp2 × ℕ) : Fp2 :=
  if (index >>> (point.length - p.2 - 1)) % 2 = 0 then Fp2.one.sub p.1 else p.1

theorem foldl_mul_toK (hU : U ^ 2 = algebraMap GF K 7) (g : Fp2 × ℕ → Fp2) :
    ∀ (l : List (Fp2 × ℕ)) (a : Fp2), (l.foldl (fun acc p => acc.mul (g p)) a).toK U
      = a.toK U * (l.map fun p => (g p).toK U).prod
  | [], a => by simp
  | p :: l, a => by
    rw [List.foldl_cons, foldl_mul_toK hU g l, Fp2.toK_mul U hU]
    simp only [List.map_cons, List.prod_cons]
    ring

include hU in
/-- **The row weight `eq(ρ, i)` read in `K`**: over the point's coordinates in order (top bit first), `x` for a one
bit of the index and `1 − x` for a zero bit: the model's `bitW` product. -/
theorem eqW_toK (point : List Fp2) (hp : ∀ x ∈ point, x.Canon) (index : ℕ) :
    (eqW point index).toK U = (point.zipIdx.map fun p =>
      ZK60.B6b.bitW (p.1.toK U) ((index >>> (point.length - p.2 - 1)) % 2 = 1)).prod := by
  have h1 : eqW point index = point.zipIdx.foldl (fun acc p => acc.mul (eqWFactor point index p)) Fp2.one := by
    unfold eqW eqWFactor
    rfl
  rw [h1, foldl_mul_toK U hU, Fp2.toK_one, one_mul]
  congr 1
  refine List.map_congr_left fun p hp' => ?_
  have hx : p.1.Canon := by
    obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hp'
    rw [← he, List.getElem_zipIdx]
    exact hp _ (List.getElem_mem _)
  unfold eqWFactor ZK60.B6b.bitW
  by_cases hb : (index >>> (point.length - p.2 - 1)) % 2 = 0
  · simp only [hb, ↓reduceIte]
    rw [Fp2.toK_sub U _ _ (by decide) hx, Fp2.toK_one]
    simp
  · have hb1 : (index >>> (point.length - p.2 - 1)) % 2 = 1 := by omega
    simp only [hb1, ↓reduceIte, decide_true]
    simp

/-- The column fold, read in `K`. -/
theorem foldl_srcCol_toK :
    ∀ (l : List (Fp2 × Fp)) (a : Fp2), a.Canon →
      (l.foldl (fun s (cx : Fp2 × Fp) => s.add (cx.1.mulBase cx.2)) a).toK U
        = a.toK U + (l.map fun p => p.1.toK U * ptK (K := K) p.2).sum
  | [], a, _ => by simp
  | p :: l, a, ha => by
    rw [List.foldl_cons, foldl_srcCol_toK l _ (canon_add _ _), Fp2.toK_add U _ _ ha (canon_mulBase _ _),
      Fp2.toK_mulBase]
    simp only [List.map_cons, List.sum_cons, ptK]
    ring

/-- **One source column, read in `K`**: the folded value is `Σ_i rowW_i·row_i` over the source's base-field rows,
and U's value is the column's last two lanes. -/
theorem srcCol_toK (rowW : List Fp2) (rows : ℕ) (words : List Fp) (fs u : Fp2)
    (h : srcCol rowW rows words = some (fs, u)) :
    words.length = rows + 2 ∧
      fs.toK U = ((List.zip rowW (words.take rows)).map fun p => p.1.toK U * ptK (K := K) p.2).sum ∧
      u = ⟨words.getD rows Fp.zero, words.getD (rows + 1) Fp.zero⟩ := by
  unfold srcCol at h
  split_ifs at h with hl
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  refine ⟨hl, ?_, rfl⟩
  have := foldl_srcCol_toK U (List.zip rowW (words.take rows)) Fp2.zero canon_zero
  rw [toK_zero, zero_add] at this
  rw [← this]

end Values

/-! ## Acceptance -/

section Accept

variable (H : HIn → Dig) (tags : Role → MTag)

/-- **J's first rung accepts, with W2 batch `b2`, exactly when** the sites are present, their batch forms with the
bind's draws, the fold has `k` rounds and a canonical U sum, `ε` is drawn after the target and the U sum, every round
passes `advance`, the positions are drawn after the W2 root, there is one column per position, each is at its
position, authenticates against J's root and reads as a source column, and the BAT forms; `b2` is that batch. -/
theorem firstJoint_eq_some_iff (C : JointCfg) (sites : List SiteJ) (child : Tr) (ws : List Fp2) (root : Dig)
    (fr : LaterP) (b2 : Batch) :
    firstJoint H tags C sites child ws root fr = some b2 ↔
      sites ≠ [] ∧
      ∃ tgt ts, claimBatch C.geo.src.rowVars C.geo.src.width true [(0, sites.map fun c => (c.terms, c.value))] ws
          = some (tgt, ts) ∧
        fr.fold.rounds.length = C.geo.src.rowVars ∧ canon fr.fold.maskSum = true ∧
        ∃ eps t1, drawField H ((child.absorbFp2 H (ascii "joint-classifier-fold-target") [tgt]).absorbFp2 H
            (ascii "joint-classifier-fold-mask-sum") [fr.fold.maskSum]) true = some (eps, t1) ∧
          ∃ point ptarget t2 c', foldRounds H fr.fold.rounds [] (fr.fold.maskSum.add (eps.mul tgt)) t1 []
              = some (point, ptarget, t2, c') ∧
            ∃ pos t3, Tr.challengeIndices H
                (t2.absorb H (ascii "joint-classifier-w2-root-before-source-columns") fr.nextRoot.toList)
                C.geo.src.checks C.geo.src.domain = some (pos, t3) ∧
              pos.length = fr.cols.length ∧
              ∃ gens, srcCols H tags C.geo.src root point pos fr.cols = some gens ∧
                firstBatchW H C.nttLog C.geo.src C.geo.src.maskWords C.geo.later.w2 (jointT3 H t3 ptarget gens)
                  (ascii "joint-classifier-w2-bat-weights") eps ptarget point ts gens true = some b2 := by
  unfold firstJoint
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, guard_some_iff, exists_const, Prod.exists]

/-- **The columns of J's first rung pass exactly when** each is at its drawn position, authenticates against J's
root, and reads as a source column (exactly `rows + 2` words). -/
theorem srcCols_isSome_iff (s : Shp) (root : Dig) (point : List Fp2) (pos : List ℕ) (cols : List Opened) :
    (∃ gens, srcCols H tags s root point pos cols = some gens) ↔
      ∀ x ∈ List.zip pos cols, x.1 = x.2.pos ∧ authenticate H tags s root x.1 x.2.col = true ∧
        x.2.col.words.length = s.rows + 2 := by
  unfold srcCols
  rw [mapM_option_isSome]
  refine forall₂_congr fun x _ => ?_
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, guard_some_iff, exists_const, Option.pure_def]
  constructor
  · rintro ⟨y, hq, ha, fu, hf, -⟩
    refine ⟨hq, ha, ?_⟩
    unfold srcCol at hf
    split_ifs at hf with hl
    exact hl
  · rintro ⟨hq, ha, hl⟩
    exact ⟨_, hq, ha, _, by unfold srcCol; split_ifs with h0 <;> first | rfl | exact absurd hl h0, rfl⟩

/-- **The block's first rung accepts, with W2 batch `b2`, exactly when** both claim lists are present and audited,
their batch forms with the bind's draws (A's at row 0, H's after A's), the fold has `k` rounds, the pad budget holds,
the U sum is canonical, `ε` is canonical and nonzero unless /2, every round passes `advance`, the positions are drawn
after the W2 root, there is one old column per position, each is at its position with A's and H's columns
authenticated, and the BAT forms on A's shape with `2k + 1` U words; `b2` is that batch. -/
theorem firstBlockReplay_eq_some_iff (G : FirstGeo) (kOpen : Dig) (nttLog : ℕ) (allowZero : Bool) (src : BlockSrc)
    (parent : Dig) (ws : List Fp2) (aRoot hRoot : Dig) (p : FirstRungP) (b2 : Batch) :
    firstBlockReplay H tags G kOpen nttLog allowZero src parent ws aRoot hRoot p = some b2 ↔
      (src.a ≠ [] ∧ src.h ≠ [] ∧ src.auditOk = true) ∧
      ∃ tgt ts, claimBatch G.k G.a.width allowZero [(0, src.a), (G.a.rows, src.h)] ws = some (tgt, ts) ∧
        p.fold.rounds.length = G.k ∧ (0 < G.a.checks ∧ G.a.checks ≤ G.a.pads ∧ G.a.pads ≤ G.a.width) ∧
        canon p.fold.maskSum = true ∧
        ∃ eps t1, (firstStartT H G (firstT0 H kOpen G parent) aRoot hRoot tgt p.fold.maskSum).challengeFp2 H
            = (eps, t1) ∧ (canon eps = true ∧ (allowZero = true ∨ eps.isZero = false)) ∧
          ∃ point ptarget t2 c', foldRounds H p.fold.rounds [] (p.fold.maskSum.add (eps.mul tgt)) t1 []
              = some (point, ptarget, t2, c') ∧
            ∃ pos t3, (t2.absorb H (ascii "b6b-bind-w2-before-old-positions") p.w2Root.toList).challengeIndices H
                G.a.checks G.a.domain = some (pos, t3) ∧ pos.length = p.cols.length ∧
              ∃ gens, oldCols H tags G aRoot hRoot point pos p.cols = some gens ∧
                firstBatchW H nttLog G.a G.uWords G.w2 (blockT3 H t3 ptarget gens) (ascii "b6b-w2-bat-weights") eps
                  ptarget point ts gens allowZero = some b2 := by
  unfold firstBlockReplay
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, guard_some_iff, exists_const, Prod.exists,
    Option.some.injEq]

/-- **J's whole tower verifier with the executable first rung**, unfolded: the wire decodes, the bind accepts, the
first rung (`firstJoint`) accepts, the later chain accepts, and the outer transcript is the clone after the terminal
absorb. Nothing in it is abstract. -/
theorem jointVerifyX_ok_iff (C : JointCfg) (outer : Tr) (root : Dig) (sites : List SiteJ) (bytes : List UInt8)
    (out : Tr) :
    jointVerifyX H tags C outer root sites bytes = some out ↔
      ∃ fr tail trial child ws b2 terminal,
        decodeJoint C.geo bytes = some (fr, tail) ∧
        bindJoint H C.kJoint C.geo C.evalSites outer root sites = some (trial, child, ws) ∧
        firstJoint H tags C sites child ws root fr = some b2 ∧
        laterChain H tags C.nttLog C.geo.later fr.nextRoot b2 tail = some terminal ∧
        out = absorbTerminal H trial terminal :=
  jointVerify_ok_iff H tags C _ outer root sites bytes out

end Accept

end ZK60.B6b.TowerExec
