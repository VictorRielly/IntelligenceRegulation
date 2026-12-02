/-
D63 for profile J (`w16b6j-dev-v1`), lane J5, MILESTONE 1: what the executable tower verifier of the later rungs
(`B6bTowerExec.lean`) ACCEPTS, stated as conditions, and BASE's arithmetic checks identified with the J2 model's
BASE acceptance event (`B6bTowerSound.lean`, `BaseRung.col_round`'s event).

**What is proved** (every premise explicit; only `propext`, `Classical.choice`, `Quot.sound`):
* `towerVerify_ok_iff`, `jointVerify_ok_iff`: each form of `verify_attached` accepts, with new outer transcript `out`,
  exactly when the wire decodes, the bind on the clone accepts (giving the child: the block's context digest, J's child
  transcript), the abstract first rung accepts, the later chain accepts with terminal transcript `terminal`, and
  `out = absorbTerminal trial terminal`;
* `laterChain_eq_some_iff`: the later chain accepts exactly when W2 → W3, W3 → BASE and BASE accept, in order, each on
  the previous rung's batch and the root the previous rung carried;
* `replay_eq_some_iff`: a later rung accepts exactly when its geometry holds, its U sum is canonical, `ε` is drawn
  (zero allowed in /2), every fold round passes `advance`, the positions are drawn after the next root, and at each
  position the opened column is at that position and authenticates (`authenticate`, which `ExecMerkle.lean`'s
  `verifyColumn_iff` identifies with `SoundMerkle.lean`'s `Opens`), the batching draws pass, and `generator_weights`
  fits; the outgoing batch is then the one computed;
* `laterCols_isSome_iff`: the opened columns pass exactly when each is at its drawn position and authenticates;
* `advance_target_toK`: `advance`'s next target is J2's round polynomial `quadRound` (the model's `rp`) evaluated at
  the drawn point;
* `draws_target_toK`: the batched target a later rung hands down is J2's `LaterRung.nextTgt` formula, `sc·T +
  Σ_q (a_q·folded_q + u_q·U_q)`, with the scalar and per-position draws as the model's `β`;
* `verifyBase_eq_some_iff`: BASE accepts exactly when its geometry holds, its targets and responses are canonical,
  `λ` and the positions are drawn, the claim check and every column check hold;
* `toK_dot`, `toK_horner`, `generatorAt_toK`: `dot` and `generator_at` are, read in any field `K ⊇ GF` with `U² = 7`,
  the linear functional `Σ_i w_i·r_i` and the coefficient-form RS encoder `encLin pts (coefForm _)` of
  `ExecOpeningCode.lean` at the points `pts j = evalPt codeLog j`;
* **`verifyBase_ok_iff_J2`**: for an injective reading of canonical pairs (`toK_bijective` gives it for
  `GF[u]/(u² − 7)`: `toK_injOn_adjoin`), BASE accepts exactly when its geometry and draws
  hold, every opened column authenticates against its root, and the J2 BASE event holds: with the `BaseRung` whose
  encoder is that RS encoder and whose claim is the incoming weights' functional (`baseRungOf`), the responses `r`
  satisfy `claim r = Mt + λ·T` and `λ·d₀(J q) + m(J q) = enc r (J q)` at every drawn position `J q`, for the opened
  data and mask words `d₀`, `m`: exactly `BaseRung.col_round`'s event.

**Not proved here (what remains of J5).** That the outgoing WEIGHTS of a later rung, read in `K`, are the J2 model's
next claim functional: `generatorWeights` + the folded coefficients + `maskTargetAdd` against `LaterRung.nextVal` on
the switch's read-outs `src`/`upart` (`switch.rs:156-205`); `folded_source = Σ eq(ρ, i)·row_i` against
`binLaterRung`'s `L`; that `evalPt` is the coset `7·ω^j` with `ω` a
primitive root (`rootGF`), i.e. the points are distinct (J2's code hypotheses). The first rung is abstract.
-/
import ZK60Formal.B6bTowerExec
import ZK60Formal.B6bTowerSound
import ZK60Formal.ExecOpeningCode

set_option autoImplicit false

namespace ZK60.B6b.TowerExec

open ZK60.Exec
open ZK60.Circuit (gP GF)

/-! ## `mapM` over `Option` -/

theorem mapM_option_isSome {α β : Type} (f : α → Option β) :
    ∀ l : List α, (∃ ys, l.mapM f = some ys) ↔ ∀ x ∈ l, ∃ y, f x = some y
  | [] => by simp
  | x :: xs => by
    rw [List.mapM_cons]
    constructor
    · rintro ⟨ys, h⟩
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
      obtain ⟨y, hy, zs, hzs, -⟩ := h
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact ⟨y, hy⟩
      · exact (mapM_option_isSome f xs).mp ⟨zs, hzs⟩ z hz
    · intro h
      obtain ⟨y, hy⟩ := h x List.mem_cons_self
      obtain ⟨zs, hzs⟩ := (mapM_option_isSome f xs).mpr fun z hz => h z (List.mem_cons_of_mem _ hz)
      exact ⟨y :: zs, by simp [hy, hzs]⟩

/-! ## Composition -/

section Compose

variable (H : HIn → Dig) (tags : Role → MTag) (nttLog : ℕ)

/-- **The later chain accepts exactly when its three rungs accept, in order.** -/
theorem laterChain_eq_some_iff (G : LaterGeo) (w2Root : Dig) (b2 : Batch) (p : LaterTail) (t : Tr) :
    laterChain H tags nttLog G w2Root b2 p = some t ↔
      ∃ b3 b4, replay H tags nttLog ⟨G.w2, G.w3⟩ w2Root b2 p.second = some b3 ∧
        replay H tags nttLog ⟨G.w3, G.w4⟩ p.second.nextRoot b3 p.third = some b4 ∧
        verifyBase H tags G.w4 p.third.nextRoot b4 p.base = some t := by
  simp only [laterChain, Option.bind_eq_bind, Option.bind_eq_some_iff]
  constructor
  · rintro ⟨b3, h1, b4, h2, h3⟩
    exact ⟨b3, b4, h1, h2, h3⟩
  · rintro ⟨b3, b4, h1, h2, h3⟩
    exact ⟨b3, h1, b4, h2, h3⟩

/-- **`towerVerify_ok_iff`: the block tower's `verify_attached` (two sources, later rungs executable, first rung
abstract) accepts with new outer transcript `out` exactly when** the wire decodes (its first opening by the first
rung's decoder), the bind on the clone accepts, the first rung accepts on the native-tower-plan child digest, the later
chain accepts, and `out` is the clone after absorbing the terminal transcript. -/
theorem towerVerify_ok_iff {FP : Type} (C : BlockCfg) (first : FirstBlock FP) (outer : Tr) (aRoot hRoot : Dig)
    (va vh : List Fp2) (bytes : List UInt8) (out : Tr) :
    towerVerify H tags C first outer aRoot hRoot va vh bytes = some out ↔
      ∃ fp tail trial parent ws b2 terminal,
        decodeTower C.later (first.decode aRoot hRoot) bytes = some (fp, tail) ∧
        bindBlock H C.kOpen outer aRoot hRoot va vh C.allowZero = some (trial, parent, ws) ∧
        first.replay (context H C.kOpen C.later parent) ws aRoot hRoot fp = some b2 ∧
        laterChain H tags C.nttLog C.later (first.w2Root fp) b2 tail = some terminal ∧
        out = absorbTerminal H trial terminal := by
  simp only [towerVerify, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists, Option.pure_def,
    Option.some.injEq]
  constructor
  · rintro ⟨fp, tail, hd, trial, parent, ws, hb, b2, hf, terminal, hl, rfl⟩
    exact ⟨fp, tail, trial, parent, ws, b2, terminal, hd, hb, hf, hl, rfl⟩
  · rintro ⟨fp, tail, trial, parent, ws, b2, terminal, hd, hb, hf, hl, rfl⟩
    exact ⟨fp, tail, hd, trial, parent, ws, hb, b2, hf, terminal, hl, rfl⟩

/-- **`jointVerify_ok_iff`: J's `verify_attached` (one source, later rungs executable, first rung abstract) accepts
with new outer transcript `out` exactly when** the wire decodes (J's source rung as a `LaterWire`), the bind on the
clone accepts with its child transcript, the first rung accepts on that child, the later chain accepts from the first
rung's W2 root, and `out` is the clone after absorbing the terminal transcript. -/
theorem jointVerify_ok_iff (C : JointCfg) (first : FirstJoint) (outer : Tr) (root : Dig) (sites : List SiteJ)
    (bytes : List UInt8) (out : Tr) :
    jointVerify H tags C first outer root sites bytes = some out ↔
      ∃ fr tail trial child ws b2 terminal,
        decodeJoint C.geo bytes = some (fr, tail) ∧
        bindJoint H C.kJoint C.geo C.evalSites outer root sites = some (trial, child, ws) ∧
        first child ws root fr = some b2 ∧
        laterChain H tags C.nttLog C.geo.later fr.nextRoot b2 tail = some terminal ∧
        out = absorbTerminal H trial terminal := by
  simp only [jointVerify, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists, Option.pure_def,
    Option.some.injEq]
  constructor
  · rintro ⟨fr, tail, hd, trial, child, ws, hb, b2, hf, terminal, hl, rfl⟩
    exact ⟨fr, tail, trial, child, ws, b2, terminal, hd, hb, hf, hl, rfl⟩
  · rintro ⟨fr, tail, trial, child, ws, b2, terminal, hd, hb, hf, hl, rfl⟩
    exact ⟨fr, tail, hd, trial, child, ws, hb, b2, hf, terminal, hl, rfl⟩

end Compose

/-! ## BASE, as the program checks it -/

section Base

variable (H : HIn → Dig) (tags : Role → MTag)

/-- BASE's transcript before `λ` (`base_start`, `tower.rs:315-319`). -/
def baseT0 (s : Shp) (root : Dig) (b : Batch) (p : BaseP) : Tr :=
  (((b.tr.absorb H (ascii "b6b-base-geometry") s.bytes).absorb H (ascii "b6b-base-data-root") root.toList).absorb H
    (ascii "b6b-base-independent-mask-root") p.maskRoot.toList).absorbFp2 H (ascii "b6b-base-targets")
    [b.target, p.maskTarget]

/-- After `λ`: the masked responses (`base_positions`, `tower.rs:334-335`). -/
def baseT1 (t : Tr) (p : BaseP) : Tr :=
  (t.absorbFp2 H (ascii "b6b-base-masked-message") p.msg).absorbFp2 H (ascii "b6b-base-masked-pads") p.pads

/-- The opened data pair `Fp2::new(words[0], words[1])` (`tower.rs:436`). -/
def BaseCol.d (c : BaseCol) : Fp2 := ⟨c.data.words.getD 0 Fp.zero, c.data.words.getD 1 Fp.zero⟩

/-- The opened mask pair (`tower.rs:437`). -/
def BaseCol.m (c : BaseCol) : Fp2 := ⟨c.mask.words.getD 0 Fp.zero, c.mask.words.getD 1 Fp.zero⟩

/-- One opened column's authentication: at the drawn position, the data column against BASE's root, the mask column
against the independent mask root (`tower.rs:421-434`). -/
def baseColAuth (s : Shp) (root : Dig) (p : BaseP) (q : ℕ) (c : BaseCol) : Prop :=
  q = c.pos ∧ authenticate H tags s root q c.data = true ∧
    authenticate H tags (s.withRole .baseMask) p.maskRoot q c.mask = true

/-- One opened column's checks, as the program makes them. -/
def baseColOk (s : Shp) (root : Dig) (p : BaseP) (lam : Fp2) (q : ℕ) (c : BaseCol) : Prop :=
  baseColAuth H tags s root p q c ∧ ∃ r, generatorAt p.msg p.pads s.codeLog q = some r ∧ (c.d.mul lam).add c.m = r

/-- BASE's geometry, as `base_start` refuses it. -/
def baseGeom (s : Shp) (b : Batch) : Prop :=
  s.role = .w4 ∧ s.rows = 1 ∧ b.rows = 1 ∧ b.width = s.width ∧ b.weights.length = s.width

theorem guard_some_iff (p : Prop) [Decidable p] (a : Unit) : (guard p : Option Unit) = some a ↔ p := by
  by_cases hp : p <;> simp [hp]

/-- **`verifyBase_eq_some_iff`**: BASE accepts, with terminal transcript `t`, exactly when its geometry holds, the
mask target is canonical, `λ` is drawn, the responses have BASE's lengths and are canonical, the positions are drawn
(ending at `t`), there is one opened column per position, the claim check holds and every column's checks hold. -/
theorem verifyBase_eq_some_iff (s : Shp) (root : Dig) (b : Batch) (p : BaseP) (t : Tr) :
    verifyBase H tags s root b p = some t ↔
      baseGeom s b ∧ canon p.maskTarget = true ∧
      ∃ lam t1 pos, drawField H (baseT0 H s root b p) b.allowZero = some (lam, t1) ∧
        (p.msg.length = s.width ∧ p.pads.length = s.pads) ∧ (p.msg ++ p.pads).all canon = true ∧
        (baseT1 H t1 p).challengeIndices H s.checks s.domain = some (pos, t) ∧ pos.length = p.cols.length ∧
        p.maskTarget.add (b.target.mul lam) = dot b.weights p.msg ∧
        ∀ x ∈ List.zip pos p.cols, baseColOk H tags s root p lam x.1 x.2 := by
  constructor
  · intro h
    unfold verifyBase at h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, guard_some_iff, exists_const, Prod.exists,
      Option.pure_def, Option.some.injEq, exists_and_right] at h
    obtain ⟨hg, hc, lam, t1, hd, hl, hcan, pos, t2, hpos, hlen, hclaim, ⟨ys, hys⟩, rfl⟩ := h
    refine ⟨hg, hc, lam, t1, pos, hd, hl, hcan, hpos, hlen, hclaim, ?_⟩
    intro x hx
    obtain ⟨y, hy⟩ := (mapM_option_isSome _ _).mp ⟨ys, hys⟩ x hx
    simp only [Option.bind_eq_some_iff, guard_some_iff, exists_const] at hy
    obtain ⟨hq, ha, hm, r, hr, he, -⟩ := hy
    exact ⟨⟨hq, ha, hm⟩, r, hr, he⟩
  · rintro ⟨hg, hc, lam, t1, pos, hd, hl, hcan, hpos, hlen, hclaim, hcols⟩
    unfold verifyBase
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, guard_some_iff, exists_const, Prod.exists,
      Option.pure_def, Option.some.injEq, exists_and_right]
    refine ⟨hg, hc, lam, t1, hd, hl, hcan, pos, t, hpos, hlen, hclaim, ?_, rfl⟩
    apply (mapM_option_isSome _ _).mpr
    intro x hx
    obtain ⟨⟨hq, ha, hm⟩, r, hr, he⟩ := hcols x hx
    refine ⟨(), ?_⟩
    simp only [Option.bind_eq_some_iff, guard_some_iff, exists_const]
    exact ⟨hq, ha, hm, r, hr, he, trivial⟩

end Base

/-! ## BASE's arithmetic read in a field `K ⊇ GF` with `U² = 7` -/

section Field

variable {K : Type} [Field K] [Algebra GF K] (U : K)

open Polynomial

/-- A base-field word in `K`. -/
def ptK (z : Fp) : K := algebraMap GF K z.toGF

theorem canon_iff (x : Fp2) : canon x = true ↔ x.Canon := by
  unfold canon Fp2.Canon Fp.Canon
  rw [Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff, P64_toNat, Fp.gP_val]

theorem canon_zero : Fp2.zero.Canon := by decide

theorem canon_add (a b : Fp2) : (a.add b).Canon := ⟨Fp.add_canon _ _, Fp.add_canon _ _⟩

theorem canon_mulBase (a : Fp2) (r : Fp) : (a.mulBase r).Canon := ⟨Fp.mul_canon _ _, Fp.mul_canon _ _⟩

theorem getD_append_left' {α : Type} (l l' : List α) (d : α) {i : ℕ} (h : i < l.length) :
    (l ++ l').getD i d = l.getD i d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_append_right' {α : Type} (l l' : List α) (d : α) (i : ℕ) :
    (l ++ l').getD (l.length + i) d = l'.getD i d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right]

theorem toK_zero : Fp2.zero.toK U = 0 := by
  simp [Fp2.toK, Fp2.zero, ZK60.Hiding.fp2, Fp.zero, Fp.toGF]

/-- `dot`'s accumulation, read in `K`. -/
theorem toK_dot_aux (hU : U ^ 2 = algebraMap GF K 7) :
    ∀ (c v : List Fp2) (a : Fp2), a.Canon → c.length = v.length →
      ((List.zip c v).foldl (fun s (x, y) => s.add (x.mul y)) a).toK U
          = a.toK U + ∑ i ∈ Finset.range c.length, (c.getD i Fp2.zero).toK U * (v.getD i Fp2.zero).toK U
        ∧ ((List.zip c v).foldl (fun s (x, y) => s.add (x.mul y)) a).Canon
  | [], _, a, ha, _ => by simp [ha]
  | x :: c, [], a, _, h => by simp at h
  | x :: c, y :: v, a, ha, h => by
    have hl : c.length = v.length := by simpa using h
    obtain ⟨ih, ihc⟩ := toK_dot_aux hU c v (a.add (x.mul y)) (canon_add _ _) hl
    simp only [List.zip_cons_cons, List.foldl_cons]
    refine ⟨?_, ihc⟩
    rw [ih, Fp2.toK_add U _ _ ha (Fp2.canon_mul _ _), Fp2.toK_mul U hU, List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    ring

/-- **`dot` is the linear functional `Σ_i c_i·v_i`** (`tower.rs:340-344`), for canonical words. -/
theorem toK_dot (hU : U ^ 2 = algebraMap GF K 7) (c v : List Fp2) (h : c.length = v.length) :
    (dot c v).toK U = ∑ i ∈ Finset.range c.length, (c.getD i Fp2.zero).toK U * (v.getD i Fp2.zero).toK U
      ∧ (dot c v).Canon := by
  obtain ⟨h1, h2⟩ := toK_dot_aux U hU c v Fp2.zero canon_zero h
  exact ⟨by rw [dot, h1, toK_zero, zero_add], h2⟩

/-- **Horner, read in `K`** (`row_fold.rs:919`): `Σ_i v_i·zⁱ`. -/
theorem toK_horner (z : Fp) :
    ∀ v : List Fp2, (∀ c ∈ v, c.Canon) →
      (v.foldr (fun c x => (x.mulBase z).add c) Fp2.zero).toK U
          = ∑ i ∈ Finset.range v.length, (v.getD i Fp2.zero).toK U * ptK z ^ i
        ∧ (v.foldr (fun c x => (x.mulBase z).add c) Fp2.zero).Canon
  | [], _ => by simp [toK_zero, canon_zero]
  | c :: v, hv => by
    obtain ⟨ih, ihc⟩ := toK_horner z v fun x hx => hv x (List.mem_cons_of_mem _ hx)
    simp only [List.foldr_cons]
    refine ⟨?_, canon_add _ _⟩
    rw [Fp2.toK_add U _ _ (canon_mulBase _ _) (hv c List.mem_cons_self), Fp2.toK_mulBase, ih, List.length_cons,
      Finset.sum_range_succ']
    simp only [List.getD_cons_zero, List.getD_cons_succ, pow_zero, mul_one, pow_succ, ptK, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring

/-- The responses as the clear vector (message, then pads) of `BaseRung`'s encoder, in `K`. -/
def respVec (msg pads : List Fp2) : Fin (msg.length + pads.length) → K :=
  fun i => ((msg ++ pads).getD i Fp2.zero).toK U

/-- The evaluation points of a `2^codeLog` domain, in `K` (`evalPt`: `7·ω^j`). -/
def ptsK (codeLog : ℕ) : Fin (2 ^ codeLog) → K := fun j => ptK (evalPt codeLog j)

omit [Algebra GF K] in
theorem coefPoly_eval {k : ℕ} (v : Fin k → K) (x : K) :
    (coefPoly v).eval x = ∑ i ∈ Finset.range k, (if h : i < k then v ⟨i, h⟩ else 0) * x ^ i := by
  simp only [coefPoly_apply, eval_finsetSum, eval_monomial]
  rw [← Fin.sum_univ_eq_sum_range (fun i => (if h : i < k then v ⟨i, h⟩ else 0) * x ^ i)]
  exact Finset.sum_congr rfl fun i _ => by simp [i.isLt]

/-- **`generator_at` is the coefficient-form RS encoder** (`row_fold.rs:895-921`; `ExecOpeningCode.lean`'s
`encLin pts (coefForm _)` with message then pads), read in `K`, at the position's point. -/
theorem generatorAt_toK (msg pads : List Fp2) (codeLog q : ℕ) (r : Fp2)
    (h : generatorAt msg pads codeLog q = some r) (hn : 0 < msg.length) (hq : q < 2 ^ codeLog) :
    r.toK U = encLin (Q := pads.length) (ptsK codeLog) (coefForm (F := K) hn) (respVec U msg pads) ⟨q, hq⟩
      ∧ r.Canon := by
  unfold generatorAt at h
  dsimp only at h
  split_ifs at h with hg hc
  simp only [Option.some.injEq] at h
  subst h
  have hall : ∀ c ∈ msg ++ pads, c.Canon := fun c hc' => (canon_iff c).mp (List.all_eq_true.mp hc c hc')
  have hm := toK_horner U (evalPt codeLog q) msg fun c h' => hall c (List.mem_append_left _ h')
  have hp := toK_horner U (evalPt codeLog q) pads fun c h' => hall c (List.mem_append_right _ h')
  refine ⟨?_, canon_add _ _⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
  obtain ⟨⟨⟨⟨-, -⟩, hk⟩, -⟩, h32⟩ := hg
  have hn64 : msg.length < 2 ^ 64 := by
    have : 2 ^ codeLog ≤ 2 ^ 32 := Nat.pow_le_pow_right (by norm_num) h32
    omega
  have hdiv : algebraMap GF K (((evalPt codeLog q).pow (UInt64.ofNat msg.length)).sub Fp.one).toGF
      = ptK (evalPt codeLog q) ^ msg.length - 1 := by
    rw [Fp.toGF_sub _ _ (Fp.pow_canon _ _) (by decide), Fp.toGF_pow, Fp.one_toGF, UInt64.toNat_ofNat',
      Nat.mod_eq_of_lt hn64, map_sub, map_pow, map_one, ptK]
  have hA : ∑ i ∈ Finset.range msg.length, (msg.getD i Fp2.zero).toK U * ptK (evalPt codeLog q) ^ i
      = (coefPoly fun i => respVec U msg pads (Fin.castAdd pads.length i)).eval (ptK (evalPt codeLog q)) := by
    rw [coefPoly_eval]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    simp only [hi, ↓reduceDIte]
    simp only [respVec, Fin.val_castAdd]
    rw [getD_append_left' _ _ _ hi]
  have hB : ∑ i ∈ Finset.range pads.length, (pads.getD i Fp2.zero).toK U * ptK (evalPt codeLog q) ^ i
      = (coefPoly fun k => respVec U msg pads (Fin.natAdd msg.length k)).eval (ptK (evalPt codeLog q)) := by
    rw [coefPoly_eval]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    simp only [hi, ↓reduceDIte]
    simp only [respVec, Fin.val_natAdd]
    rw [getD_append_right']
  rw [Fp2.toK_add U _ _ hm.2 (canon_mulBase _ _), Fp2.toK_mulBase, hm.1, hp.1, hdiv, hA, hB, encLin_apply, encPoly]
  simp only [coefForm, ptsK, eval_add, eval_mul, eval_sub, eval_pow, eval_X, eval_one]
  ring

end Field

/-! ## BASE against the J2 model's BASE event -/

section BaseJ2

variable (H : HIn → Dig) (tags : Role → MTag) {K : Type} [Field K] [Algebra GF K] (U : K)

/-- The incoming weights on BASE's message words, in `K`. -/
def wK (w : List Fp2) (n : ℕ) : Fin n → K := fun i => (w.getD i Fp2.zero).toK U

/-- The claim of BASE: the weights' functional on the message part of the clear vector (the pads weigh zero:
`base_start` requires `weights.len() == width`). -/
def claimLin (n Q : ℕ) (w : Fin n → K) : (Fin (n + Q) → K) →ₗ[K] K where
  toFun r := ∑ i : Fin n, w i * r (Fin.castAdd Q i)
  map_add' a b := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c a := by simp [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring

/-- **J2's BASE rung for this BASE** (`B6bTowerSound.lean`, `BaseRung`): the coefficient-form RS encoder at the points
`evalPt codeLog j` (`generator_at`), the claim the incoming weights' functional, radius `e` (J2's instance sets it to
`Rung.radius`; the acceptance event does not depend on it). -/
noncomputable def baseRungOf (n Q codeLog e : ℕ) (hn : 0 < n) (w : Fin n → K) :
    BaseRung K (Fin (2 ^ codeLog)) (Fin (n + Q)) where
  enc := encLin (ptsK codeLog) (coefForm hn)
  e := e
  claim := claimLin n Q w

/-- `generator_at`'s geometry at a position (`row_fold.rs:907-913`). -/
def genGeom (msg pads : List Fp2) (codeLog q : ℕ) : Prop :=
  isPow2 msg.length = true ∧ pads ≠ [] ∧ msg.length + pads.length + 2 ≤ 2 ^ codeLog ∧ q < 2 ^ codeLog ∧ codeLog ≤ 32

theorem genGeom_of {msg pads : List Fp2} {codeLog q : ℕ} {r : Fp2} (h : generatorAt msg pads codeLog q = some r) :
    genGeom msg pads codeLog q := by
  unfold generatorAt at h
  dsimp only at h
  split_ifs at h with hg
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hg
  exact ⟨hg.1.1.1.1, hg.1.1.1.2, hg.1.1.2, hg.1.2, hg.2⟩

theorem generatorAt_isSome (msg pads : List Fp2) (codeLog q : ℕ) (hg : genGeom msg pads codeLog q)
    (hc : (msg ++ pads).all canon = true) : ∃ r, generatorAt msg pads codeLog q = some r := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hg
  have hb : (isPow2 msg.length && !pads.isEmpty && decide (msg.length + pads.length + 2 ≤ 2 ^ codeLog)
      && decide (q < 2 ^ codeLog) && decide (codeLog ≤ 32)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.isEmpty_eq_false_iff]
    exact ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
  unfold generatorAt
  dsimp only
  simp only [hb, hc, ↓reduceIte]
  exact ⟨_, rfl⟩

theorem getD_canon (ws : List Fp) (i : ℕ) (h : ws.all (fun w => decide (w.v.toNat < P64.toNat)) = true) :
    (ws.getD i Fp.zero).Canon := by
  rw [List.getD_eq_getElem?_getD]
  cases hi : ws[i]? with
  | none => simp [Fp.Canon, Fp.zero, Fp.gP_val]
  | some w =>
    have hw := List.all_eq_true.mp h w (List.mem_of_getElem? hi)
    simp only [P64_toNat] at hw
    simp only [Option.getD_some, Fp.Canon, Fp.gP_val]
    exact of_decide_eq_true hw

theorem authenticate_canon (s : Shp) (root : Dig) (q : ℕ) (c : Col) (h : authenticate H tags s root q c = true)
    (i : ℕ) : (c.words.getD i Fp.zero).Canon := by
  unfold authenticate at h
  simp only [Bool.and_eq_true] at h
  exact getD_canon c.words i h.1.2

/-- **`verifyBase_ok_iff_J2`: BASE accepts exactly when** its geometry holds, its mask target is canonical, `λ` and
the positions are drawn, the responses have BASE's lengths and are canonical, every opened column is at its position
and authenticates (data against BASE's root, mask against the independent mask root), and **J2's BASE acceptance
event holds** for the `BaseRung` `baseRungOf` (the RS coefficient-form encoder at `evalPt`, the claim the incoming
weights' functional): `claim r = Mt + λ·T` and, at every drawn position `J q` with the generator defined there,
`λ·d₀(J q) + m(J q) = enc r (J q)` for the opened data and mask pairs: `BaseRung.col_round`'s event. Premise: the
reading `toK` of canonical pairs is injective (`toK_bijective` for `GF[u]/(u² − 7)`: `toK_injOn_adjoin`); BASE has
at least one message word. -/
theorem verifyBase_ok_iff_J2 (hU : U ^ 2 = algebraMap GF K 7)
    (hinj : ∀ a b : Fp2, a.Canon → b.Canon → a.toK U = b.toK U → a = b)
    (s : Shp) (root : Dig) (b : Batch) (p : BaseP) (t : Tr) (hn : 0 < p.msg.length) (e : ℕ) :
    verifyBase H tags s root b p = some t ↔
      baseGeom s b ∧ canon p.maskTarget = true ∧
      ∃ lam t1 pos, drawField H (baseT0 H s root b p) b.allowZero = some (lam, t1) ∧
        (p.msg.length = s.width ∧ p.pads.length = s.pads) ∧ (p.msg ++ p.pads).all canon = true ∧
        (baseT1 H t1 p).challengeIndices H s.checks s.domain = some (pos, t) ∧ pos.length = p.cols.length ∧
        (∀ x ∈ List.zip pos p.cols, baseColAuth H tags s root p x.1 x.2) ∧
        (baseRungOf p.msg.length p.pads.length s.codeLog e hn (wK U b.weights p.msg.length)).claim
            (respVec U p.msg p.pads) = p.maskTarget.toK U + lam.toK U * b.target.toK U ∧
        ∀ x ∈ List.zip pos p.cols, genGeom p.msg p.pads s.codeLog x.1 ∧
          ∀ hq : x.1 < 2 ^ s.codeLog, lam.toK U * x.2.d.toK U + x.2.m.toK U
            = (baseRungOf p.msg.length p.pads.length s.codeLog e hn (wK U b.weights p.msg.length)).enc
                (respVec U p.msg p.pads) ⟨x.1, hq⟩ := by
  rw [verifyBase_eq_some_iff]
  -- the claim check, read in `K`
  have hclaim : ∀ lam : Fp2, baseGeom s b → p.msg.length = s.width → canon p.maskTarget = true →
      (∀ c ∈ p.msg, c.Canon) →
      (p.maskTarget.add (b.target.mul lam) = dot b.weights p.msg ↔
        (baseRungOf p.msg.length p.pads.length s.codeLog e hn (wK U b.weights p.msg.length)).claim
            (respVec U p.msg p.pads) = p.maskTarget.toK U + lam.toK U * b.target.toK U) := by
    intro lam hg hl hc hm
    have hlen : b.weights.length = p.msg.length := by rw [hg.2.2.2.2, hl]
    obtain ⟨hd, hdc⟩ := toK_dot U hU b.weights p.msg hlen
    have hmt : p.maskTarget.Canon := (canon_iff _).mp hc
    have hl' : (p.maskTarget.add (b.target.mul lam)).toK U = p.maskTarget.toK U + lam.toK U * b.target.toK U := by
      rw [Fp2.toK_add U _ _ hmt (Fp2.canon_mul _ _), Fp2.toK_mul U hU]
      ring
    have hr : (baseRungOf p.msg.length p.pads.length s.codeLog e hn (wK U b.weights p.msg.length)).claim
        (respVec U p.msg p.pads) = (dot b.weights p.msg).toK U := by
      rw [hd]
      show ∑ i : Fin p.msg.length, wK U b.weights p.msg.length i * respVec U p.msg p.pads (Fin.castAdd _ i) = _
      simp only [wK, respVec, Fin.val_castAdd]
      rw [Fin.sum_univ_eq_sum_range (fun i => (b.weights.getD i Fp2.zero).toK U * ((p.msg ++ p.pads).getD i
          Fp2.zero).toK U), hlen]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      rw [getD_append_left' _ _ _ hi]
    rw [hr]
    constructor
    · intro h
      rw [← h, hl']
    · intro h
      exact hinj _ _ (canon_add _ _) hdc (hl'.trans h.symm)
  constructor
  · rintro ⟨hg, hc, lam, t1, pos, hd, hl, hcan, hpos, hlen, hcl, hcols⟩
    have hall : ∀ c ∈ p.msg ++ p.pads, c.Canon := fun c h' => (canon_iff c).mp (List.all_eq_true.mp hcan c h')
    refine ⟨hg, hc, lam, t1, pos, hd, hl, hcan, hpos, hlen, fun x hx => (hcols x hx).1,
      (hclaim lam hg hl.1 hc fun c h' => hall c (List.mem_append_left _ h')).mp hcl, fun x hx => ?_⟩
    obtain ⟨hauth, r, hr, he⟩ := hcols x hx
    refine ⟨genGeom_of hr, fun hq => ?_⟩
    obtain ⟨hrK, -⟩ := generatorAt_toK U p.msg p.pads s.codeLog x.1 r hr hn hq
    have hmc : x.2.m.Canon := ⟨authenticate_canon H tags _ _ _ _ hauth.2.2 0, authenticate_canon H tags _ _ _ _ hauth.2.2 1⟩
    rw [← he, Fp2.toK_add U _ _ (Fp2.canon_mul _ _) hmc, Fp2.toK_mul U hU] at hrK
    show _ = encLin (ptsK s.codeLog) (coefForm hn) (respVec U p.msg p.pads) ⟨x.1, hq⟩
    rw [← hrK]
    ring
  · rintro ⟨hg, hc, lam, t1, pos, hd, hl, hcan, hpos, hlen, hauth, hcl, hcols⟩
    have hall : ∀ c ∈ p.msg ++ p.pads, c.Canon := fun c h' => (canon_iff c).mp (List.all_eq_true.mp hcan c h')
    refine ⟨hg, hc, lam, t1, pos, hd, hl, hcan, hpos, hlen,
      (hclaim lam hg hl.1 hc fun c h' => hall c (List.mem_append_left _ h')).mpr hcl, fun x hx => ?_⟩
    obtain ⟨hgeo, heq⟩ := hcols x hx
    obtain ⟨r, hr⟩ := generatorAt_isSome p.msg p.pads s.codeLog x.1 hgeo hcan
    refine ⟨hauth x hx, r, hr, ?_⟩
    obtain ⟨hrK, hrc⟩ := generatorAt_toK U p.msg p.pads s.codeLog x.1 r hr hn hgeo.2.2.2.1
    have hmc : x.2.m.Canon :=
      ⟨authenticate_canon H tags _ _ _ _ (hauth x hx).2.2 0, authenticate_canon H tags _ _ _ _ (hauth x hx).2.2 1⟩
    refine hinj _ _ (canon_add _ _) hrc ?_
    have h' : lam.toK U * x.2.d.toK U + x.2.m.toK U
        = encLin (ptsK s.codeLog) (coefForm hn) (respVec U p.msg p.pads) ⟨x.1, hgeo.2.2.2.1⟩ := heq hgeo.2.2.2.1
    rw [Fp2.toK_add U _ _ (Fp2.canon_mul _ _) hmc, Fp2.toK_mul U hU, hrK, ← h']
    ring

end BaseJ2

/-! ## The reading of canonical pairs in `GF[u]/(u² − 7)` is injective -/

open Polynomial in
/-- The premise `hinj` of `verifyBase_ok_iff_J2` holds in `GF[u]/(u² − 7)` (`toK_bijective`). -/
theorem toK_injOn_adjoin :
    haveI : Fact (Irreducible (X ^ 2 - C 7 : GF[X])) :=
      ⟨X_pow_sub_C_irreducible_of_prime Nat.prime_two (fun b hb => seven_not_square b (by rw [← hb]; ring))⟩
    ∀ a b : Fp2, a.Canon → b.Canon →
      a.toK (AdjoinRoot.root (X ^ 2 - C 7 : GF[X])) = b.toK (AdjoinRoot.root (X ^ 2 - C 7 : GF[X])) → a = b := by
  intro a b ha hb h
  have := Fp2.toK_bijective.1 (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) h
  exact congrArg Subtype.val this

/-! ## A later rung -/

section Later

variable (H : HIn → Dig) (tags : Role → MTag) (nttLog : ℕ)

/-- **`advance` is J2's round polynomial**: the next target is `quadRound (c, q) T` (the model's `rp`,
`B6bTowerSound.lean`) at the drawn point, read in any `K ⊇ GF` with `U² = 7`. -/
theorem advance_target_toK {K : Type} [Field K] [Algebra GF K] (U : K) (hU : U ^ 2 = algebraMap GF K 7)
    (m : Fp2 × Fp2) (T : Fp2) (t : Tr) (x T' : Fp2) (t' : Tr) (h : advance H m T t = some (x, T', t'))
    (hT : T.Canon) :
    T'.toK U = (quadRound (m.1.toK U, m.2.toK U) (T.toK U)).eval (x.toK U) ∧ T'.Canon := by
  unfold advance at h
  dsimp only at h
  split_ifs at h with hm hx
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, -⟩ := h
  simp only [Bool.and_eq_true] at hm
  have hc := (canon_iff _).mp hm.1
  have hq := (canon_iff _).mp hm.2
  have hd : (dbl m.1).Canon := canon_add _ _
  have hs1 : (T.sub (dbl m.1)).Canon := ⟨Fp.sub_canon _ _ hT.1 hd.1, Fp.sub_canon _ _ hT.2 hd.2⟩
  have hl : ((T.sub (dbl m.1)).sub m.2).Canon := ⟨Fp.sub_canon _ _ hs1.1 hq.1, Fp.sub_canon _ _ hs1.2 hq.2⟩
  refine ⟨?_, canon_add _ _⟩
  rw [Fp2.toK_add U _ _ hc (Fp2.canon_mul _ _), Fp2.toK_mul U hU,
    Fp2.toK_add U _ _ hl (Fp2.canon_mul _ _), Fp2.toK_mul U hU, Fp2.toK_sub U _ _ hs1 hq, Fp2.toK_sub U _ _ hT hd,
    dbl, Fp2.toK_add U _ _ hc hc]
  simp only [quadRound, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_pow]
  ring

/-- **`replay_eq_some_iff`: a later rung accepts, with outgoing batch `b'`, exactly when** its fold has `k` rounds,
the incoming batch has the source's shape, the U sum is canonical, `ε` is drawn (zero refused unless /2), the
incoming weights fill the source's cells, every round passes `advance`, the positions are drawn after the next root,
there is one opened column per position, every column is at its position, authenticates against the source root and
gives its targets, the batching draws pass, `generator_weights` fits; `b'` is then the computed batch. -/
theorem replay_eq_some_iff (T : Trans) (root : Dig) (b : Batch) (p : LaterP) (b' : Batch) :
    replay H tags nttLog T root b p = some b' ↔
      p.fold.rounds.length = T.src.rowVars ∧ (b.width = T.src.width ∧ b.rows = T.src.rows) ∧
      canon p.fold.maskSum = true ∧
      ∃ eps t1, drawField H (laterT0 H T root b p) b.allowZero = some (eps, t1) ∧
        b.weights.length = T.src.rows * T.src.width ∧
        ∃ point ptarget t2 coeff,
          foldRounds H p.fold.rounds [] (p.fold.maskSum.add (eps.mul b.target)) t1 (padded T.src b.weights)
            = some (point, ptarget, t2, coeff) ∧
          ∃ pos t3, (t2.absorb H (ascii "b6b-later-bind-next-before-old-positions") p.nextRoot.toList).challengeIndices
              H T.src.checks T.src.domain = some (pos, t3) ∧ pos.length = p.cols.length ∧
            ∃ gens, laterCols H tags T root point pos p.cols = some gens ∧
              ∃ sc dtarget pairs t4,
                draws H (laterT3 H t3 ptarget gens) (ascii "b6b-later-bat-weights") ptarget gens b.allowZero
                  = some (sc, dtarget, pairs, t4) ∧
                ∃ w, generatorWeights nttLog T.src T.src.maskWords T.nxt pairs = some w ∧
                  b' = ⟨T.nxt.rows, T.nxt.width, laterWeights T.src w coeff point sc eps, dtarget, t4, b.allowZero⟩ := by
  constructor
  · intro h
    unfold replay at h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, guard_some_iff, exists_const, Prod.exists,
      Option.pure_def, Option.some.injEq] at h
    obtain ⟨h1, h2, h3, eps, t1, hd, h4, point, ptarget, t2, coeff, hf, pos, t3, hp, h5, gens, hg, sc, dtarget, pairs,
      t4, hdr, w, hw, rfl⟩ := h
    exact ⟨h1, h2, h3, eps, t1, hd, h4, point, ptarget, t2, coeff, hf, pos, t3, hp, h5, gens, hg, sc, dtarget, pairs,
      t4, hdr, w, hw, rfl⟩
  · rintro ⟨h1, h2, h3, eps, t1, hd, h4, point, ptarget, t2, coeff, hf, pos, t3, hp, h5, gens, hg, sc, dtarget, pairs,
      t4, hdr, w, hw, rfl⟩
    unfold replay
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, guard_some_iff, exists_const, Prod.exists,
      Option.pure_def, Option.some.injEq]
    exact ⟨h1, h2, h3, eps, t1, hd, h4, point, ptarget, t2, coeff, hf, pos, t3, hp, h5, gens, hg, sc, dtarget, pairs,
      t4, hdr, w, hw, rfl⟩

/-- **The opened columns of a later rung pass exactly when** each is at its drawn position and authenticates against
the source root (its targets then exist: `genTarget` reads the authenticated column's pairs). -/
theorem laterCols_isSome_iff (T : Trans) (root : Dig) (point : List Fp2) (pos : List ℕ) (cols : List Opened) :
    (∃ gens, laterCols H tags T root point pos cols = some gens) ↔
      ∀ x ∈ List.zip pos cols, x.1 = x.2.pos ∧ authenticate H tags T.src root x.1 x.2.col = true ∧
        ∃ fu, genTarget ((List.range T.src.rows).map (eqW point)) T.src.rows x.2.col = some fu := by
  unfold laterCols
  rw [mapM_option_isSome]
  refine forall₂_congr fun x _ => ?_
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, guard_some_iff, exists_const, Option.pure_def]
  constructor
  · rintro ⟨y, hq, ha, fu, hf, -⟩
    exact ⟨hq, ha, fu, hf⟩
  · rintro ⟨hq, ha, fu, hf⟩
    exact ⟨_, hq, ha, fu, hf, rfl⟩

theorem foldl_drawStep_none (allowZero : Bool) :
    ∀ gs : List (ℕ × Fp2 × Fp2), gs.foldl (drawStep H allowZero) none = none
  | [] => rfl
  | _ :: gs => foldl_drawStep_none allowZero gs

/-- The batching fold, read in `K`: each position adds `a·folded + u·U` with its own two draws. -/
theorem foldl_drawStep_toK {K : Type} [Field K] [Algebra GF K] (U : K) (hU : U ^ 2 = algebraMap GF K 7)
    (allowZero : Bool) :
    ∀ (gs : List (ℕ × Fp2 × Fp2)) (tg0 : Fp2) (ps0 : List (ℕ × Fp2 × Fp2)) (t0 : Tr) (tg : Fp2)
      (ps : List (ℕ × Fp2 × Fp2)) (t : Tr), tg0.Canon →
      gs.foldl (drawStep H allowZero) (some (tg0, ps0, t0)) = some (tg, ps, t) →
      ∃ nw : List (ℕ × Fp2 × Fp2), ps = ps0 ++ nw ∧ nw.map Prod.fst = gs.map Prod.fst ∧
        tg.toK U = tg0.toK U
          + ((List.zip gs nw).map fun x => x.2.2.1.toK U * x.1.2.1.toK U + x.2.2.2.toK U * x.1.2.2.toK U).sum
        ∧ tg.Canon
  | [], tg0, ps0, t0, tg, ps, t, h0, h => by
    simp only [List.foldl_nil, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨[], by simp, by simp, by simp, h0⟩
  | g :: gs, tg0, ps0, t0, tg, ps, t, h0, h => by
    rw [List.foldl_cons] at h
    rcases ha : drawField H t0 allowZero with _ | ⟨a, t1⟩
    · have e : drawStep H allowZero (some (tg0, ps0, t0)) g = none := by simp [drawStep, ha]
      rw [e, foldl_drawStep_none] at h
      simp at h
    rcases hu : drawField H t1 allowZero with _ | ⟨u, t2⟩
    · have e : drawStep H allowZero (some (tg0, ps0, t0)) g = none := by simp [drawStep, ha, hu]
      rw [e, foldl_drawStep_none] at h
      simp at h
    have e : drawStep H allowZero (some (tg0, ps0, t0)) g
        = some ((tg0.add (a.mul g.2.1)).add (u.mul g.2.2), ps0 ++ [(g.1, a, u)], t2) := by
      simp [drawStep, ha, hu]
    rw [e] at h
    obtain ⟨nw, hps, hfst, htk, hc⟩ :=
      foldl_drawStep_toK U hU allowZero gs _ _ _ tg ps t (canon_add _ _) h
    refine ⟨(g.1, a, u) :: nw, by rw [hps]; simp, by simp [hfst], ?_, hc⟩
    rw [htk, Fp2.toK_add U _ _ (canon_add _ _) (Fp2.canon_mul _ _), Fp2.toK_add U _ _ h0 (Fp2.canon_mul _ _),
      Fp2.toK_mul U hU, Fp2.toK_mul U hU]
    simp only [List.zip_cons_cons, List.map_cons, List.sum_cons]
    ring

/-- **The batched target a later rung hands down is J2's `nextTgt`** (`bat.rs:61-83`; `LaterRung.nextTgt`,
`B6bTowerSound.lean`): with the scalar draw `sc` (the model's `β none`) and per position `q` the draws `a_q`, `u_q`
(`β (q, false)`, `β (q, true)`), `T' = sc·T + Σ_q (a_q·folded_q + u_q·U_q)`, the positions in order. -/
theorem draws_target_toK {K : Type} [Field K] [Algebra GF K] (U : K) (hU : U ^ 2 = algebraMap GF K 7) (t : Tr)
    (label : List UInt8) (T : Fp2) (gens : List (ℕ × Fp2 × Fp2)) (allowZero : Bool) (sc tg : Fp2)
    (pairs : List (ℕ × Fp2 × Fp2)) (t' : Tr) (h : draws H t label T gens allowZero = some (sc, tg, pairs, t')) :
    pairs.map Prod.fst = gens.map Prod.fst ∧
      tg.toK U = sc.toK U * T.toK U
        + ((List.zip gens pairs).map fun x => x.2.2.1.toK U * x.1.2.1.toK U + x.2.2.2.toK U * x.1.2.2.toK U).sum := by
  unfold draws at h
  rcases hs : drawField H (t.absorb H label (ascii "scalar,ordered-source-and-u")) allowZero with _ | ⟨s0, t1⟩
  · rw [hs] at h
    simp at h
  rw [hs] at h
  simp only [Option.map_eq_some_iff, Prod.exists, Prod.mk.injEq] at h
  obtain ⟨tg1, ps1, t2, hf, rfl, rfl, rfl, rfl⟩ := h
  obtain ⟨nw, hps, hfst, htk, -⟩ := foldl_drawStep_toK H U hU allowZero gens _ _ _ _ _ _ (Fp2.canon_mul _ _) hf
  simp only [List.nil_append] at hps
  subst hps
  refine ⟨hfst, ?_⟩
  rw [htk, Fp2.toK_mul U hU]
  ring

end Later

end ZK60.B6b.TowerExec
