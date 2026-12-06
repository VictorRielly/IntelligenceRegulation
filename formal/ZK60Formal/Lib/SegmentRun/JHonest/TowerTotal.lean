/-
J8 Option (c), Phase 1 Piece 4: deterministic totality of the B6b tower primitives under the
installed `/2` zero-draw-allowed policy (`allowZero = true`), proving **zero random refusal sites**
in transcript draws, fold round advancement, index sampling, claim batching, block/joint binding,
initial weight expansion, switch packing, and A/H union witness assembly.

* `challengeFp2_canon`, `drawField_true_total`, `drawFields_true_total`: `drawField`/`drawFields`
  with `allowZero = true` never refuse and return canonical `Fp2` challenges;
* `advance_total`: `B6b.TowerExec.advance` succeeds unconditionally on canonical `(m.1, m.2)`;
* `challengeIndices_total`, `idxLoop_len`, `idxLoop_lt`: `Tr.challengeIndices` is deterministically
  total on every power-of-two domain `2 ^ k`, returning exactly `n` indices strictly below `2 ^ k`;
* `initialWeights_total`: `ProverTower.initialWeights` is total and returns a canonical length-`rows * width` vector;
* `switchPack_total`, `unionWitness_installed_total`: deterministic totality of `ProverCommit.switchPack`
  and `ProverBlockTower.unionWitness` at the installed `blockFirstGeometry`;
* `claimBatch_true_total`, `bindBlock_true_total`, `bindJoint_total`: deterministic totality of
  `claimBatch`, `bindBlock` (`allowZero = true`), and `bindJoint` at any keyed outer transcript.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.RunReadyInv

set_option autoImplicit false

namespace ZK60.Lib.SegmentRun.JHonest.TowerTotal

open ZK60.Exec ZK60.B6b.TowerExec ZK60.J.Blk
open ZK60.Lib.SegmentRun.JHonest.CommitTotal (fp_new_canon)

/-! ## 1. Canonical arithmetic and `drawField` / `drawFields` / `advance` totality -/

theorem fp2_canon_of (x : Fp2) (h0 : x.c0.v < P64) (h1 : x.c1.v < P64) : canon x = true := by
  simp only [canon, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨UInt64.lt_iff_toNat_lt.mp h0, UInt64.lt_iff_toNat_lt.mp h1⟩

theorem fp2_zero_canon : canon Fp2.zero = true := by decide

theorem fp2_add_canon (a b : Fp2) : canon (a.add b) = true :=
  fp2_canon_of (a.add b) (UInt64.lt_iff_toNat_lt.mpr (Fp.add_canon a.c0 b.c0))
    (UInt64.lt_iff_toNat_lt.mpr (Fp.add_canon a.c1 b.c1))

theorem fp2_mul_canon (a b : Fp2) : canon (a.mul b) = true := by
  have h0 : (a.mul b).c0.Canon := Fp.add_canon _ _
  have h1 : (a.mul b).c1.Canon := Fp.add_canon _ _
  exact fp2_canon_of (a.mul b) (UInt64.lt_iff_toNat_lt.mpr h0) (UInt64.lt_iff_toNat_lt.mpr h1)

theorem challengeFp2_canon (H : HIn → Dig) (t : Tr) : canon (t.challengeFp2 H).1 = true := by
  unfold Tr.challengeFp2 challengeFp2Of
  exact fp2_canon_of _ (fp_new_canon _) (fp_new_canon _)

/-- **`drawField` with `allowZero = true` never refuses** and returns a canonical challenge. -/
theorem drawField_true_total (H : HIn → Dig) (t : Tr) :
    drawField H t true = some (t.challengeFp2 H) ∧ canon (t.challengeFp2 H).1 = true ∧
      (t.challengeFp2 H).2.key = t.key :=
  ⟨by simp [drawField], challengeFp2_canon H t, rfl⟩

/-- **`drawFields` with `allowZero = true` never refuses** and returns `n` canonical challenges
while preserving `t.key`. -/
theorem drawFields_true_total (H : HIn → Dig) :
    ∀ (n : ℕ) (t : Tr),
      ∃ ws t', drawFields H t n true = some (ws, t') ∧
        ws.length = n ∧ (∀ x ∈ ws, canon x = true) ∧ t'.key = t.key
  | 0, t => ⟨[], t, rfl, rfl, (fun _ h => by cases h), rfl⟩
  | n + 1, t => by
    obtain ⟨hdraw, hcan, hkey⟩ := drawField_true_total H t
    obtain ⟨ws, t', hrec, hlen, hws, htk⟩ := drawFields_true_total H n (t.challengeFp2 H).2
    refine ⟨(t.challengeFp2 H).1 :: ws, t', ?_, by simp [hlen], ?_, htk.trans hkey⟩
    · change (match drawField H t true with
        | some (w, t1) => (drawFields H t1 n true).map fun (p : List Fp2 × Tr) => (w :: p.1, p.2)
        | none => none) = _
      rw [hdraw]
      dsimp only
      rw [hrec]
      rfl
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact hcan
      · exact hws x hmem

/-- **`B6b.TowerExec.advance` is deterministic and total** on any canonical message pair `(m.1, m.2)`. -/
theorem advance_total (H : HIn → Dig) (m : Fp2 × Fp2) (target : Fp2) (t : Tr)
    (h1 : canon m.1 = true) (h2 : canon m.2 = true) :
    let t1 := t.absorbFp2 H (ascii "b6b-source-fold-round") [m.1, m.2]
    let r := t1.challengeFp2 H
    let lin := (target.sub (dbl m.1)).sub m.2
    advance H m target t = some (r.1, m.1.add (r.1.mul (lin.add (r.1.mul m.2))), r.2) ∧
      canon r.1 = true ∧ canon (m.1.add (r.1.mul (lin.add (r.1.mul m.2)))) = true ∧
      r.2.key = t.key := by
  intro t1 r lin
  have hr : canon r.1 = true := challengeFp2_canon H t1
  refine ⟨?_, hr, fp2_add_canon _ _, rfl⟩
  unfold advance
  simp [h1, h2, t1, r, lin, hr]

/-! ## 2. `Tr.challengeIndices` totality, exact length, and domain bound -/

theorem isPow2_pow_two (k : ℕ) : isPow2 (2 ^ k) = true := by
  unfold isPow2
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq]
  refine ⟨(Nat.two_pow_pos k).ne', ?_⟩
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_self]

theorem idxLoop_len (H : HIn → Dig) (bound : ℕ) :
    ∀ fuel t rem acc, rem ≤ fuel → (idxLoop H bound fuel t rem acc).1.length = acc.length + rem
  | 0, _, rem, acc, hle => by
    have h0 : rem = 0 := by omega
    subst h0; simp [idxLoop]
  | fuel + 1, t, rem, acc, hle => by
    unfold idxLoop
    by_cases hz : rem = 0
    · subst hz; simp
    · rw [ite_eq_right hz]
      dsimp only
      have hch : (chunks8 (t.squeeze H).1).length = 4 := by
        unfold chunks8
        have hlen : (t.squeeze H).1.toList.length = 32 := (t.squeeze H).1.2
        simp
      by_cases h4 : rem ≤ 4
      · rw [ite_eq_left h4]
        simp only [List.length_append, List.length_take, List.length_map, hch]
        omega
      · rw [ite_eq_right h4]
        rw [idxLoop_len H bound fuel (t.squeeze H).2 (rem - 4) _ (by omega)]
        simp only [List.length_append, List.length_map, hch]
        omega

theorem and_pow2_sub_one_lt (x k : ℕ) : x &&& (2 ^ k - 1) < 2 ^ k := by
  have hle : x &&& (2 ^ k - 1) ≤ 2 ^ k - 1 := Nat.and_le_right
  have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
  omega

theorem idxLoop_lt (H : HIn → Dig) (k : ℕ) :
    ∀ fuel t rem acc, (∀ i ∈ acc, i < 2 ^ k) →
      ∀ i ∈ (idxLoop H (2 ^ k) fuel t rem acc).1, i < 2 ^ k
  | 0, _, _, acc, hacc => hacc
  | fuel + 1, t, rem, acc, hacc => by
    unfold idxLoop
    by_cases hz : rem = 0
    · rw [ite_eq_left hz]; exact hacc
    · rw [ite_eq_right hz]
      dsimp only
      have hvals : ∀ i ∈ (chunks8 (t.squeeze H).1).map (fun c => leNat c &&& (2 ^ k - 1)), i < 2 ^ k := by
        intro i hi
        rcases List.mem_map.mp hi with ⟨c, _, rfl⟩
        exact and_pow2_sub_one_lt (leNat c) k
      by_cases h4 : rem ≤ 4
      · rw [ite_eq_left h4]
        intro i hi
        rcases List.mem_append.mp hi with ha | hv
        · exact hacc i ha
        · exact hvals i (List.mem_of_mem_take hv)
      · rw [ite_eq_right h4]
        apply idxLoop_lt H k fuel (t.squeeze H).2 (rem - 4)
        intro i hi
        rcases List.mem_append.mp hi with ha | hv
        · exact hacc i ha
        · exact hvals i hv

/-- **`Tr.challengeIndices` is deterministic and total** on any power-of-two domain `2 ^ k`,
returning exactly `n` indices strictly below `2 ^ k` while preserving `t.key`. -/
theorem challengeIndices_pow2_total (H : HIn → Dig) (t : Tr) (n k : ℕ) :
    ∃ pos t', t.challengeIndices H n (2 ^ k) = some (pos, t') ∧
      pos.length = n ∧ (∀ i ∈ pos, i < 2 ^ k) ∧ t'.key = t.key := by
  refine ⟨(idxLoop H (2 ^ k) n t n []).1, (idxLoop H (2 ^ k) n t n []).2, ?_, ?_, ?_, ?_⟩
  · unfold Tr.challengeIndices
    rw [isPow2_pow_two k]
    rfl
  · simpa using idxLoop_len H (2 ^ k) n t n [] (le_refl n)
  · exact idxLoop_lt H k n t n [] (fun _ h => by cases h)
  · exact RunReadyInv.idxLoop_key H (2 ^ k) n t n []

/-! ## 3. `initialWeights`, `switchPack`, `unionWitness`, `claimBatch`, `bindBlock`, `bindJoint` -/

private theorem array_modify_size {α : Type} (a : Array α) (i : ℕ) (f : α → α) :
    (a.modify i f).size = a.size := Array.size_modify

private theorem array_modify_canon (a : Array Fp2) (i : ℕ) (f : Fp2 → Fp2)
    (ha : ∀ x ∈ a, canon x = true) (hf : ∀ x, canon x = true → canon (f x) = true) :
    ∀ x ∈ a.modify i f, canon x = true := by
  intro x hx
  have hx' : x ∈ (a.modify i f).toList := Array.mem_def.mp hx
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx'
  have hks : k < a.size := by simpa [Array.size_modify] using hk
  have hget : (a.modify i f).toList[k]'hk = (a.modify i f)[k]'(by simpa using hk) := rfl
  rw [hget]
  by_cases heq : k = i
  · subst heq
    rw [Array.getElem_modify]
    simp only [↓reduceIte]
    exact hf a[k] (ha _ (Array.getElem_mem hks))
  · rw [Array.getElem_modify]
    simp only [Ne.symm heq, ↓reduceIte]
    exact ha a[k] (Array.getElem_mem hks)

private theorem foldl_modify_props (g : Shp) :
    ∀ (ts : List WTerm) (vec : Array Fp2),
      vec.size = g.rows * g.width → (∀ x ∈ vec, canon x = true) →
      let out := ts.foldl (fun vec t =>
        (List.range (2 ^ t.2.2.1)).foldl (fun vec j =>
          let col := t.2.1 + j
          vec.modify (t.1 * g.width + col) (fun x => x.add (termAmt col t))) vec) vec
      out.size = g.rows * g.width ∧ ∀ x ∈ out, canon x = true
  | [], vec, hsz, hcan => ⟨hsz, hcan⟩
  | t :: ts, vec, hsz, hcan => by
    have inner : ∀ (js : List ℕ) (v : Array Fp2),
        v.size = g.rows * g.width → (∀ x ∈ v, canon x = true) →
        let out := js.foldl (fun v j =>
          let col := t.2.1 + j
          v.modify (t.1 * g.width + col) (fun x => x.add (termAmt col t))) v
        out.size = g.rows * g.width ∧ ∀ x ∈ out, canon x = true := by
      intro js
      induction js with
      | nil => intro v hs hc; exact ⟨hs, hc⟩
      | cons j js ih =>
        intro v hs hc
        apply ih
        · rw [Array.size_modify]; exact hs
        · exact array_modify_canon v _ _ hc (fun x _ => fp2_add_canon x _)
    obtain ⟨hsz1, hcan1⟩ := inner (List.range (2 ^ t.2.2.1)) vec hsz hcan
    exact foldl_modify_props g ts _ hsz1 hcan1

/-- **`ProverTower.initialWeights` is deterministic and total** on well-bounded `terms`,
returning a canonical vector of length `g.rows * g.width`. -/
theorem initialWeights_total (g : Shp) (terms : List WTerm)
    (hb : ∀ t ∈ terms, t.1 < g.rows ∧ t.2.1 + 2 ^ t.2.2.1 ≤ g.width) :
    ∃ w, ProverTower.initialWeights g terms = some w ∧
      w.length = g.rows * g.width ∧ ∀ x ∈ w, canon x = true := by
  have hall : (terms.all fun t => decide (t.1 < g.rows ∧ t.2.1 + 2 ^ t.2.2.1 ≤ g.width)) = true := by
    rw [List.all_eq_true]
    intro t ht
    exact decide_eq_true (hb t ht)
  have hinitSz : (Array.replicate (g.rows * g.width) Fp2.zero).size = g.rows * g.width := by
    simp
  have hinitCan : ∀ x ∈ Array.replicate (g.rows * g.width) Fp2.zero, canon x = true := by
    intro x hx
    have hEq : x = Fp2.zero := by
      rw [Array.mem_def, Array.toList_replicate] at hx
      exact List.eq_of_mem_replicate hx
    rw [hEq]; exact fp2_zero_canon
  let out := terms.foldl (fun vec t =>
    (List.range (2 ^ t.2.2.1)).foldl (fun vec j =>
      let col := t.2.1 + j
      vec.modify (t.1 * g.width + col) (fun x => x.add (termAmt col t))) vec)
    (Array.replicate (g.rows * g.width) Fp2.zero)
  obtain ⟨hsz, hcan⟩ := foldl_modify_props g terms (Array.replicate (g.rows * g.width) Fp2.zero)
    hinitSz hinitCan
  refine ⟨out.toList, ?_, ?_, ?_⟩
  · unfold ProverTower.initialWeights
    rw [hall]
    rfl
  · simpa [out] using hsz
  · intro x hx
    exact hcan x (Array.mem_def.mpr hx)

/-- **`ProverCommit.switchPack` is deterministic and total** when folded lengths, carry bounds,
and `sourceRowsOk` hold. -/
theorem switchPack_total (old next : Shp) (fold : ProverFold.RoundState) (oldU : List Fp2)
    (coins : ProverCommit.SwitchCoins)
    (hdata : fold.data.length = old.width) (hpads : fold.pads.length = old.pads)
    (hu : oldU.length = old.maskWords + old.pads)
    (hcarryLe : (fold.data ++ fold.pads ++ oldU).length ≤ next.rows * next.width)
    (hcarryGt : (next.rows - 1) * next.width < (fold.data ++ fold.pads ++ oldU).length)
    (hok : ProverCommit.sourceRowsOk next
      ⟨(fold.data ++ fold.pads ++ oldU) ++ coins.unusedWords, coins.freshPads, coins.freshU⟩ = true) :
    ProverCommit.switchPack old next fold oldU coins =
      some ⟨(fold.data ++ fold.pads ++ oldU) ++ coins.unusedWords, coins.freshPads, coins.freshU⟩ := by
  unfold ProverCommit.switchPack
  dsimp only
  simp only [hdata, hpads, hu, hcarryLe, hcarryGt, hok, and_self, guard_true, pure_bind]

/-- **`ProverBlockTower.unionWitness` is deterministic and total** at the installed block first-rung
geometry whenever `A` and `H` pass `sourceRowsOk` / `sourceRowsOkWith`. -/
theorem unionWitness_installed_total (key : Dig) (nttLog : ℕ) (a h : ProverCommit.SourceRows)
    (ha : ProverCommit.sourceRowsOk shpAV2 a = true)
    (hh : ProverCommit.sourceRowsOkWith shpHV2 (TowerBackend.blockFirstGeometry key nttLog).uWords h = true) :
    ProverBlockTower.unionWitness (TowerBackend.blockFirstGeometry key nttLog) a h =
      some ⟨a.data ++ h.data, a.pads ++ h.pads, h.u⟩ := by
  have hG : TowerBackend.blockFirstGeometry key nttLog = ⟨shpAV2, shpHV2, laterV2.w2⟩ := rfl
  unfold ProverBlockTower.unionWitness
  rw [hG] at hh ⊢
  have hgeom : shpAV2.role = .a ∧ shpHV2.role = .h ∧ shpAV2.width = shpHV2.width ∧
      shpAV2.pads = shpHV2.pads ∧ shpAV2.checks = shpHV2.checks ∧ shpAV2.codeLog = shpHV2.codeLog := by
    decide
  simp [hgeom, ha, hh]

/-- **`B6b.TowerExec.claimBatch` with `allowZero = true` is deterministic and total** on canonical
well-formed claim groups and canonical draws. -/
theorem claimBatch_true_total (k width : ℕ) (groups : List (ℕ × List (List TermJ × Fp2)))
    (ws : List Fp2)
    (hw : 1 + 2 * k ≤ width)
    (hlen : (groups.flatMap fun g => g.2.map fun c => (g.1, c)).length = ws.length)
    (hvalCan : ∀ g ∈ groups, ∀ c ∈ g.2, canon c.2 = true)
    (hwsCan : ∀ w ∈ ws, canon w = true)
    (htermOk : ∀ g ∈ groups, ∀ c ∈ g.2, ∀ m ∈ c.1, ∀ pt, m.point = some pt → pt.length = m.log) :
    ∃ tgt ts, claimBatch k width true groups ws = some (tgt, ts) ∧ canon tgt = true := by
  let cl := groups.flatMap fun g => g.2.map fun c => (g.1, c)
  let pairs := List.zip cl ws
  have hpairs : pairs.all (fun p => canon p.1.2.2 && canon p.2 && (true || !p.2.isZero)) = true := by
    rw [List.all_eq_true]
    intro p hp
    have hmem1 := List.of_mem_zip hp
    rcases List.mem_flatMap.mp hmem1.1 with ⟨g, hg, hcg⟩
    rcases List.mem_map.mp hcg with ⟨c, hc, hce⟩
    have hcval : canon p.1.2.2 = true := by rw [← hce]; exact hvalCan g hg c hc
    have hwval : canon p.2 = true := hwsCan p.2 hmem1.2
    simp [hcval, hwval]
  have hts : (pairs.flatMap fun p => claimTerms p.1.1 p.2 p.1.2.1).all WTerm.ok = true := by
    rw [List.all_eq_true]
    intro t ht
    rcases List.mem_flatMap.mp ht with ⟨p, hp, htp⟩
    have hmem1 := List.of_mem_zip hp
    rcases List.mem_flatMap.mp hmem1.1 with ⟨g, hg, hcg⟩
    rcases List.mem_map.mp hcg with ⟨c, hc, hce⟩
    rw [← hce] at htp
    rcases List.mem_map.mp htp with ⟨m, hm, rfl⟩
    unfold WTerm.ok
    cases hpt : m.point with
    | none => rfl
    | some pt => exact beq_iff_eq.mpr (htermOk g hg c hc m hm pt hpt)
  let tgt := pairs.foldl (fun s p => s.add (p.2.mul p.1.2.2)) Fp2.zero
  let ts := pairs.flatMap fun p => claimTerms p.1.1 p.2 p.1.2.1
  have htgt : canon tgt = true := by
    have aux : ∀ (ps : List ((ℕ × (List TermJ × Fp2)) × Fp2)) (acc : Fp2),
        canon acc = true → canon (ps.foldl (fun s p => s.add (p.2.mul p.1.2.2)) acc) = true := by
      intro ps
      induction ps with
      | nil => intro acc hacc; exact hacc
      | cons p ps ih => intro acc _; exact ih _ (fp2_add_canon acc (p.2.mul p.1.2.2))
    exact aux pairs Fp2.zero fp2_zero_canon
  refine ⟨tgt, ts, ?_, htgt⟩
  unfold claimBatch
  have hg1 : (guard (1 + 2 * k ≤ width) : Option PUnit) = some PUnit.unit := by simp [hw]
  have hg2 : (guard (cl.length = ws.length) : Option PUnit) = some PUnit.unit := by simp [cl, hlen]
  have hg3 : (guard (pairs.all (fun p => canon p.1.2.2 && canon p.2 && (true || !p.2.isZero)) = true) :
      Option PUnit) = some PUnit.unit := by rw [hpairs]; rfl
  have hg4 : (guard (ts.all WTerm.ok = true) : Option PUnit) = some PUnit.unit := by simp [ts, hts]
  change ((guard (1 + 2 * k ≤ width) : Option PUnit) >>= fun _ =>
    (guard (cl.length = ws.length) : Option PUnit) >>= fun _ =>
    (guard (pairs.all (fun p => canon p.1.2.2 && canon p.2 && (true || !p.2.isZero)) = true) : Option PUnit) >>= fun _ =>
    (guard (ts.all WTerm.ok = true) : Option PUnit) >>= fun _ =>
    pure (tgt, ts)) = some (tgt, ts)
  rw [hg1, hg2, hg3, hg4]
  rfl

/-- **`B6b.TowerExec.bindBlock` with `allowZero = true` is deterministic and total** at every keyed
outer transcript, returning `va.length + vh.length` canonical draws and preserving `outer.key`. -/
theorem bindBlock_true_total (H : HIn → Dig) (kOpen : Dig) (outer : Tr) (aRoot hRoot : Dig)
    (va vh : List Fp2) (hk : outer.key.isSome = true) :
    ∃ t anchor ws, bindBlock H kOpen outer aRoot hRoot va vh true = some (t, anchor, ws) ∧
      ws.length = va.length + vh.length ∧ (∀ x ∈ ws, canon x = true) ∧ t.key = outer.key := by
  cases hko : outer.key with
  | none => simp [hko] at hk
  | some pk =>
    let t1 := (((outer.absorb H (ascii "b6b-source-bat-a-root") aRoot.toList).absorb H
      (ascii "b6b-source-bat-h-root") hRoot.toList).absorbFp2 H
      (ascii "b6b-source-bat-a-values") va).absorbFp2 H (ascii "b6b-source-bat-h-values") vh
    obtain ⟨ws, t2, hdraw, hlen, hcan, htk⟩ := drawFields_true_total H (va.length + vh.length) t1
    let anc := (((Tr.newTagged H (ascii "b6b-source-bat-outer-anchor") kOpen).absorb H
      (ascii "b6b-outer-profile-key") pk.toList).absorb H
      (ascii "b6b-outer-state") t2.state.toList).absorbU64 H (ascii "b6b-outer-counter") t2.counter
    refine ⟨t2, anc.state, ws, ?_, hlen, hcan, htk.trans hko⟩
    unfold bindBlock
    rw [hko]
    dsimp only [Bind.bind, Option.bind]
    change (drawFields H t1 (va.length + vh.length) true >>= _) = _
    rw [hdraw]
    rfl

private theorem absorbSites_foldlM_total (H : HIn → Dig) :
    ∀ (xs : List (SiteJ × ℕ)) (t : Tr),
      (∀ p ∈ xs, p.1.layoutOk = true ∧ p.1.kind = some p.2 ∧ canon p.1.value = true) →
      ∃ t', xs.foldlM (m := Option) (fun t x => do
        guard (x.1.layoutOk = true ∧ x.1.kind = some x.2)
        guard (canon x.1.value = true)
        pure (absorbSite H t x.2 x.1)) t = some t' ∧ t'.key = t.key
  | [], t, _ => ⟨t, rfl, rfl⟩
  | (c, o) :: rest, t, hall => by
    obtain ⟨hl, hk, hc⟩ := hall (c, o) List.mem_cons_self
    dsimp only at hl hk hc
    obtain ⟨t', hrec, htk⟩ := absorbSites_foldlM_total H rest (absorbSite H t o c)
      (fun p hp => hall p (List.mem_cons_of_mem _ hp))
    have habsKey : (absorbSite H t o c).key = t.key := by
      unfold absorbSite
      have aux : ∀ (ts : List TermJ) (ta : Tr),
          (ts.foldl (fun t m =>
            let t := t.absorbU64 H (ascii "joint-classifier-term-row") (UInt64.ofNat m.row)
            let t := t.absorbU64 H (ascii "joint-classifier-term-column") (UInt64.ofNat m.column)
            let t := t.absorbU64 H (ascii "joint-classifier-term-log") (UInt64.ofNat m.log)
            let t := t.absorbFp2 H (ascii "joint-classifier-term-coefficient") [m.coef]
            let t := t.absorbU64 H (ascii "joint-classifier-term-is-evaluation") (if m.point.isSome then 1 else 0)
            t.absorbFp2 H (ascii "joint-classifier-term-point") (m.point.getD [])) ta).key = ta.key := by
        intro ts
        induction ts with
        | nil => intro _; rfl
        | cons _ ts ih => intro ta; exact ih _
      exact aux c.terms _
    refine ⟨t', ?_, htk.trans habsKey⟩
    rw [List.foldlM_cons]
    have hstep : (show Option Tr from do
        guard (c.layoutOk = true ∧ c.kind = some o)
        guard (canon c.value = true)
        pure (absorbSite H t o c)) = some (absorbSite H t o c) := by
      simp [hl, hk, hc]
    change ((show Option Tr from do
        guard (c.layoutOk = true ∧ c.kind = some o)
        guard (canon c.value = true)
        pure (absorbSite H t o c)) >>= _) = some t'
    rw [hstep]
    exact hrec

/-- **`B6b.TowerExec.bindJoint` is deterministic and total** at every keyed outer transcript
with `evalSites` well-indexed canonical `SiteJ` claims, returning `evalSites` canonical draws
and preserving `outer.key`. -/
theorem bindJoint_total (H : HIn → Dig) (kJoint : Dig) (J : JointGeo) (evalSites : ℕ)
    (outer : Tr) (root : Dig) (sites : List SiteJ)
    (hk : outer.key.isSome = true) (hlen : sites.length = evalSites)
    (hsites : ∀ p ∈ sites.zipIdx, p.1.layoutOk = true ∧ p.1.kind = some p.2 ∧ canon p.1.value = true) :
    ∃ t ch ws, bindJoint H kJoint J evalSites outer root sites = some (t, ch, ws) ∧
      ws.length = evalSites ∧ (∀ x ∈ ws, canon x = true) ∧ t.key = outer.key := by
  cases hko : outer.key with
  | none => simp [hko] at hk
  | some pk =>
    let t0 := (outer.absorb H (ascii "joint-classifier-final-source-root") root.toList).absorbU64 H
      (ascii "joint-classifier-final-site-count") (UInt64.ofNat sites.length)
    obtain ⟨t1, hfold, ht1k⟩ := absorbSites_foldlM_total H sites.zipIdx t0 hsites
    obtain ⟨ws, t2, hdraw, hwlen, hwcan, ht2k⟩ := drawFields_true_total H sites.length t1
    let ch := ((((((((Tr.newTagged H (ascii jointOpening) kJoint).absorb H
      (ascii "joint-classifier-outer-key") pk.toList).absorb H
      (ascii "joint-classifier-outer-anchor") t2.state.toList).absorbU64 H
      (ascii "joint-classifier-outer-draw-count") t2.counter).absorb H
      (ascii "joint-classifier-bound-source") root.toList).absorb H
      (ascii "joint-classifier-source-shape") J.src.bytes).absorb H
      (ascii "joint-classifier-w2-shape") J.later.w2.bytes).absorb H
      (ascii "joint-classifier-w3-shape") J.later.w3.bytes).absorb H
      (ascii "joint-classifier-w4-shape") J.later.w4.bytes
    refine ⟨t2, ch, ws, ?_, hwlen.trans hlen, hwcan, ht2k.trans (ht1k.trans hko)⟩
    unfold bindJoint
    rw [hko]
    have hgl : (guard (sites.length = evalSites) : Option PUnit) = some PUnit.unit := by simp [hlen]
    have hmb : ∀ {α β : Type} (x : α) (f : α → Option β), (some x >>= f) = f x := fun _ _ => rfl
    rw [hmb, hgl, hmb]
    simp only []
    change (sites.zipIdx.foldlM (m := Option) (fun t x => do
      guard (x.1.layoutOk = true ∧ x.1.kind = some x.2)
      guard (canon x.1.value = true)
      pure (absorbSite H t x.2 x.1)) t0 >>= _) = _
    rw [hfold, hmb, hdraw, hmb]
    rfl

/-! ## 4. Non-vacuity and negative control -/

private def zeroH : HIn → Dig := fun _ => ⟨List.replicate 32 0, by simp⟩
private def keyedTr : Tr := ⟨⟨List.replicate 32 0, by simp⟩, 0, some ⟨List.replicate 32 1, by simp⟩⟩

/-- Positive fixture (`allowZero = true` accepts zero draw) + negative control (`allowZero = false` refuses zero draw). -/
theorem drawField_zero_policy_fixture :
    (drawField zeroH keyedTr true).isSome = true ∧
    drawField zeroH keyedTr false = none := by
  refine ⟨by rw [(drawField_true_total zeroH keyedTr).1]; rfl, ?_⟩
  decide

def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Bool
  premises allowZero := allowZero = true
  honestAccepts allowZero := (drawField zeroH keyedTr allowZero).isSome = true ∧
    drawField zeroH keyedTr false = none

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨true, rfl, drawField_zero_policy_fixture⟩

end ZK60.Lib.SegmentRun.JHonest.TowerTotal
