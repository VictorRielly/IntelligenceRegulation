import SlotIrEval.Loop
import ZK60Formal.SlotW16Ir

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 350000

namespace SlotIrEval

open Aeneas Aeneas.Std Result ControlFlow slot_ir_eval
abbrev Vec := alloc.vec.Vec

@[simp] private theorem deref_val {α : Type} (x : Vec α) : x.deref.val = x.val := by
  simp [alloc.vec.Vec.deref]

@[simp] private theorem deref_length {α : Type} (x : Vec α) : x.deref.length = x.length := by
  change x.deref.val.length = x.val.length
  rw [deref_val]

abbrev values (s : Slice field.Fp2) : List Word := s.val.map toWord

def modelFactor : Factor → ZK60.Exec.Slot.Factor
  | .Table k => .tab k.val
  | .Node k => .node k.val

def modelSub (s : SubTerm) : ZK60.Exec.Slot.SubTerm Word :=
  ⟨toWord s.coef, s.factors.val.map modelFactor⟩

def modelAffine (entry : field.Fp2 × Std.U16) : Word × Nat := (toWord entry.1, entry.2.val)

def modelBody : NodeBody → ZK60.Exec.Slot.Body Word
  | .Affine k ts => .affine (toWord k) (ts.val.map modelAffine)
  | .Sum ts => .sum (ts.val.map modelSub)

def modelTerm (s : SlotTerm) : ZK60.Exec.Slot.Term Word :=
  ⟨toWord s.coef, s.wrapper.val.map UScalar.val, s.inner.val.map modelFactor⟩

def modelIr (ir : SlotIr) : ZK60.Exec.Slot.Ir Word :=
  ⟨ir.nodes.val.map modelBody, ir.terms.val.map modelTerm⟩

open ZK60.Exec.Slot (fvalW bodyValW nodeValsW termValW irEvalW)

/-- Each table index must be in the terminal table list. While evaluating node
    `k`, only nodes `0` through `k - 1` are available. -/
def factorFits (tables nodes : Nat) : Factor → Prop
  | .Table idx => idx.val < tables
  | .Node idx => idx.val < nodes

def bodyFits (tables nodes : Nat) : NodeBody → Prop
  | .Affine _ ts => ∀ p ∈ ts.val, p.2.val < tables
  | .Sum ts => ∀ s ∈ ts.val, ∀ f ∈ s.factors.val, factorFits tables nodes f

def termFits (tables nodes : Nat) (t : SlotTerm) : Prop :=
  (∀ i ∈ t.wrapper.val, i.val < tables) ∧ ∀ f ∈ t.inner.val, factorFits tables nodes f

def WellFormed (ir : SlotIr) (tableCount : Nat) : Prop :=
  (∀ (i : Nat) (h : i < ir.nodes.val.length), bodyFits tableCount i ir.nodes.val[i]) ∧
  ∀ t ∈ ir.terms.val, termFits tableCount ir.nodes.length t

private theorem table_read (s : Slice field.Fp2) (k : Std.U16) (hk : k.val < s.length) :
    ∃ w, Slice.index_usize s (UScalar.cast .Usize k) = ok w ∧
      toWord w = (values s).getD k.val ZK60.Exec.Fp2.zero := by
  obtain ⟨j, hj, jval⟩ := u16_index k
  have bound : j.val < s.length := by rwa [jval]
  refine ⟨s.val[j.val], ?_, ?_⟩
  · rw [hj]
    exact slice_read s j bound
  · have mapBound : k.val < (values s).length := by simpa using hk
    rw [List.getD_eq_getElem _ _ mapBound, List.getElem_map]
    simp only [jval]

private theorem factor_run (f : Factor) (v nv : Slice field.Fp2) (h : factorFits v.length nv.length f) :
    ∃ w, factor_value f v nv = ok w ∧ toWord w = fvalW (values v) (values nv) (modelFactor f) := by
  cases f with
  | Table k =>
    obtain ⟨w, run, eq⟩ := table_read v k h
    exact ⟨w, by simpa [factor_value, lift] using run, eq⟩
  | Node k =>
    obtain ⟨w, run, eq⟩ := table_read nv k h
    exact ⟨w, by simpa [factor_value, lift] using run, eq⟩

private theorem word_loop {A : Type} (xs : List A) (limit : xs.length ≤ Usize.max)
    (step : Word → A → Word)
    (body : field.Fp2 × Std.Usize → Result (ControlFlow (field.Fp2 × Std.Usize) field.Fp2))
    (doneAt : ∀ acc j, j.val = xs.length → body (acc, j) = ok (done acc))
    (stepAt : ∀ acc j (h : j.val < xs.length) next, j + 1#usize = ok next →
      body (acc, j) = ok (cont (fromWord (step (toWord acc) xs[j.val]), next)))
    (acc : field.Fp2) : ∃ out, loop body (acc, 0#usize) = ok out ∧ toWord out = xs.foldl step (toWord acc) := by
  apply indexed_loop xs step body (fun _ x y => toWord x = y) doneAt _ xs.length acc 0#usize (toWord acc) (by simp) rfl
  intro state j a h eq
  obtain ⟨next, runNext, index⟩ := next_index j xs.length h limit
  exact ⟨_, next, stepAt state j h next runNext, index, by simp [eq]⟩

private theorem affine_run (k : field.Fp2) (ts : Slice (field.Fp2 × Std.U16)) (v : Slice field.Fp2)
    (fits : ∀ p ∈ ts.val, p.2.val < v.length) :
    ∃ w, affine_value k ts v = ok w ∧ toWord w = bodyValW (values v) [] (.affine (toWord k) (ts.val.map modelAffine)) := by
  let step := fun (acc : Word) (p : field.Fp2 × Std.U16) =>
    acc.add ((toWord p.1).mul ((values v).getD p.2.val ZK60.Exec.Fp2.zero))
  have doneAt (acc j) (h : j.val = ts.length) : affine_value_loop.body ts v acc j = ok (done acc) := by
    have stop : ¬ j < ts.len := by change ¬ j.val < ts.length; omega
    simp [affine_value_loop.body, stop]
  have stepAt (acc j) (h : j.val < ts.length) next (inc : j + 1#usize = ok next) :
      affine_value_loop.body ts v acc j = ok (cont (fromWord (step (toWord acc) ts.val[j.val]), next)) := by
    have more : j < ts.len := h
    obtain ⟨w, run, eq⟩ := table_read v ts.val[j.val].2 (fits _ (List.getElem_mem h))
    simp only [affine_value_loop.body, more, ↓reduceIte, slice_read ts j h, bind_ok]
    generalize hPair : ts.val[j.val] = pair at run eq ⊢
    cases pair with
    | mk c i =>
      change (do
        let address ← lift (UScalar.cast .Usize i)
        let f ← Slice.index_usize v address
        let p ← field.Fp2.mul c f
        let a ← field.Fp2.add acc p
        let k ← j + 1#usize
        ok (cont (a, k))) = _
      change Slice.index_usize v (UScalar.cast .Usize i) = ok w at run
      change toWord w = (values v).getD i.val ZK60.Exec.Fp2.zero at eq
      simp [lift, run, mul_run, add_run, inc, step, eq]
  obtain ⟨out, run, eq⟩ := word_loop ts.val ts.length_ineq step (fun (acc,j) => affine_value_loop.body ts v acc j)
    doneAt stepAt k
  refine ⟨out, run, ?_⟩
  simpa [bodyValW, List.foldl_map, modelAffine, step] using eq

private theorem factor_product_run (k : field.Fp2) (fs : Slice Factor) (v nv : Slice field.Fp2)
    (fits : ∀ f ∈ fs.val, factorFits v.length nv.length f) :
    ∃ w, factor_product k fs v nv = ok w ∧
      toWord w = (fs.val.map modelFactor).foldl (fun acc f => acc.mul (fvalW (values v) (values nv) f)) (toWord k) := by
  let step := fun (acc : Word) (f : Factor) => acc.mul (fvalW (values v) (values nv) (modelFactor f))
  have doneAt (acc j) (h : j.val = fs.length) : factor_product_loop.body fs v nv acc j = ok (done acc) := by
    have stop : ¬ j < fs.len := by change ¬ j.val < fs.length; omega
    simp [factor_product_loop.body, stop]
  have stepAt (acc j) (h : j.val < fs.length) next (inc : j + 1#usize = ok next) :
      factor_product_loop.body fs v nv acc j = ok (cont (fromWord (step (toWord acc) fs.val[j.val]), next)) := by
    have more : j < fs.len := h
    let factor := fs.val[j.val]
    have readFactor : Slice.index_usize fs j = ok factor := slice_read fs j h
    obtain ⟨w, run, eq⟩ := factor_run factor v nv (fits _ (List.getElem_mem h))
    change factor_product_loop.body fs v nv acc j = ok (cont (fromWord (step (toWord acc) factor), next))
    simp only [factor_product_loop.body, more, ↓reduceIte, readFactor, bind_ok]
    rw [run]
    simp only [bind_ok, mul_run, inc, step, eq]
  obtain ⟨out, run, eq⟩ := word_loop fs.val fs.length_ineq step (fun (acc,j) => factor_product_loop.body fs v nv acc j)
    doneAt stepAt k
  exact ⟨out, run, by simpa [List.foldl_map, step] using eq⟩

private theorem sum_run (ts : Slice SubTerm) (v nv : Slice field.Fp2)
    (fits : ∀ s ∈ ts.val, ∀ f ∈ s.factors.val, factorFits v.length nv.length f) :
    ∃ w, sum_value ts v nv = ok w ∧ toWord w = bodyValW (values v) (values nv) (.sum (ts.val.map modelSub)) := by
  let step := fun (acc : Word) (s : SubTerm) => acc.add ((modelSub s).factors.foldl
    (fun p f => p.mul (fvalW (values v) (values nv) f)) (toWord s.coef))
  have doneAt (acc j) (h : j.val = ts.length) : sum_value_loop.body ts v nv acc j = ok (done acc) := by
    have stop : ¬ j < ts.len := by change ¬ j.val < ts.length; omega
    simp [sum_value_loop.body, stop]
  have stepAt (acc j) (h : j.val < ts.length) next (inc : j + 1#usize = ok next) :
      sum_value_loop.body ts v nv acc j = ok (cont (fromWord (step (toWord acc) ts.val[j.val]), next)) := by
    have more : j < ts.len := h
    let sub := ts.val[j.val]
    have f : ∀ f ∈ sub.factors.deref.val, factorFits v.length nv.length f := by
      simpa only [deref_val, sub] using fits ts.val[j.val] (List.getElem_mem h)
    obtain ⟨w, run, eq⟩ := factor_product_run sub.coef sub.factors.deref v nv f
    have readSub : Slice.index_usize ts j = ok sub := slice_read ts j h
    rw [deref_val] at eq
    change sum_value_loop.body ts v nv acc j = ok (cont (fromWord (step (toWord acc) sub), next))
    simp only [sum_value_loop.body, more, ↓reduceIte, readSub, bind_ok]
    rw [run]
    simp only [bind_ok, add_run, inc, step, modelSub, eq]
  obtain ⟨out, run, eq⟩ := word_loop ts.val ts.length_ineq step (fun (acc,j) => sum_value_loop.body ts v nv acc j)
    doneAt stepAt field.Fp2.ZERO
  refine ⟨out, run, ?_⟩
  simpa [bodyValW, List.foldl_map, modelSub, step] using eq

private theorem body_run (b : NodeBody) (v nv : Slice field.Fp2) (fits : bodyFits v.length nv.length b) :
    ∃ w, node_value b v nv = ok w ∧ toWord w = bodyValW (values v) (values nv) (modelBody b) := by
  cases b with
  | Affine k ts =>
    have h : ∀ p ∈ ts.deref.val, p.2.val < v.length := by simpa [bodyFits, alloc.vec.Vec.deref] using fits
    simpa [node_value, modelBody, bodyValW, alloc.vec.Vec.deref] using affine_run k ts.deref v h
  | Sum ts =>
    have h : ∀ s ∈ ts.deref.val, ∀ f ∈ s.factors.val, factorFits v.length nv.length f := by
      simpa [bodyFits, alloc.vec.Vec.deref] using fits
    simpa [node_value, modelBody, alloc.vec.Vec.deref] using sum_run ts.deref v nv h

private theorem vec_read {α : Type} (v : Vec α) (j : Std.Usize) (h : j.val < v.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v j = ok v.val[j.val] := by
  rw [alloc.vec.Vec.index_slice_index]
  obtain ⟨x, run, eq⟩ := spec_success (alloc.vec.Vec.index_usize_spec v j h)
  simpa only [eq] using run

private theorem wrapper_run (ws : Vec Std.U16) (v : Slice field.Fp2) (coef : field.Fp2)
    (fits : ∀ i ∈ ws.val, i.val < v.length) :
    ∃ w, term_value_loop ws v coef 0#usize = ok w ∧ toWord w =
      (ws.val.map UScalar.val).foldl (fun p i => p.mul ((values v).getD i ZK60.Exec.Fp2.zero)) (toWord coef) := by
  let step := fun (acc : Word) (i : Std.U16) => acc.mul ((values v).getD i.val ZK60.Exec.Fp2.zero)
  have doneAt (acc j) (h : j.val = ws.length) : term_value_loop.body ws v acc j = ok (done acc) := by
    have stop : ¬ j < ws.len := by change ¬ j.val < ws.length; omega
    simp [term_value_loop.body, stop]
  have stepAt (acc j) (h : j.val < ws.length) next (inc : j + 1#usize = ok next) :
      term_value_loop.body ws v acc j = ok (cont (fromWord (step (toWord acc) ws.val[j.val]), next)) := by
    have more : j < ws.len := h
    let index := ws.val[j.val]
    have readIndex : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U16) ws j = ok index := vec_read ws j h
    obtain ⟨w, run, eq⟩ := table_read v index (fits _ (List.getElem_mem h))
    change term_value_loop.body ws v acc j = ok (cont (fromWord (step (toWord acc) index), next))
    simp only [term_value_loop.body, more, ↓reduceIte, readIndex, bind_ok, lift]
    rw [run]
    simp only [bind_ok, mul_run, inc, step, eq]
  obtain ⟨out, run, eq⟩ := word_loop ws.val ws.property step (fun (acc,j) => term_value_loop.body ws v acc j)
    doneAt stepAt coef
  exact ⟨out, run, by simpa [List.foldl_map, step] using eq⟩

private theorem term_run (t : SlotTerm) (v nv : Slice field.Fp2) (fits : termFits v.length nv.length t) :
    ∃ w, term_value t v nv = ok w ∧ toWord w = termValW (values v) (values nv) (modelTerm t) := by
  obtain ⟨wrapped, runWrap, wrapVal⟩ := wrapper_run t.wrapper v t.coef fits.1
  have hinner : ∀ f ∈ t.inner.deref.val, factorFits v.length nv.length f := by
    simpa only [deref_val] using fits.2
  obtain ⟨out, run, eq⟩ := factor_product_run wrapped t.inner.deref v nv hinner
  refine ⟨out, by simp only [term_value, runWrap, bind_ok, run], ?_⟩
  simpa only [wrapVal, termValW, modelTerm, deref_val] using eq

private theorem terms_run (ts : Slice SlotTerm) (v nv : Slice field.Fp2)
    (fits : ∀ t ∈ ts.val, termFits v.length nv.length t) :
    ∃ w, term_sum ts v nv = ok w ∧ toWord w =
      (ts.val.map modelTerm).foldl (fun acc t => acc.add (termValW (values v) (values nv) t)) ZK60.Exec.Fp2.zero := by
  let step := fun (acc : Word) (t : SlotTerm) => acc.add (termValW (values v) (values nv) (modelTerm t))
  have doneAt (acc j) (h : j.val = ts.length) : term_sum_loop.body ts v nv acc j = ok (done acc) := by
    have stop : ¬ j < ts.len := by change ¬ j.val < ts.length; omega
    simp [term_sum_loop.body, stop]
  have stepAt (acc j) (h : j.val < ts.length) next (inc : j + 1#usize = ok next) :
      term_sum_loop.body ts v nv acc j = ok (cont (fromWord (step (toWord acc) ts.val[j.val]), next)) := by
    have more : j < ts.len := h
    let term := ts.val[j.val]
    have readTerm : Slice.index_usize ts j = ok term := slice_read ts j h
    obtain ⟨w, run, eq⟩ := term_run term v nv (fits _ (List.getElem_mem h))
    change term_sum_loop.body ts v nv acc j = ok (cont (fromWord (step (toWord acc) term), next))
    simp only [term_sum_loop.body, more, ↓reduceIte, readTerm, bind_ok]
    rw [run]
    simp only [bind_ok, add_run, inc, step, eq]
  obtain ⟨out, run, eq⟩ := word_loop ts.val ts.length_ineq step (fun (acc,j) => term_sum_loop.body ts v nv acc j)
    doneAt stepAt field.Fp2.ZERO
  exact ⟨out, run, by simpa [List.foldl_map, step] using eq⟩

private theorem nodes_fold (v start : List Word) (bs : List NodeBody) :
    bs.foldl (fun prev b => prev ++ [bodyValW v prev (modelBody b)]) start =
      nodeValsW v (bs.map modelBody) start := by
  induction bs generalizing start with
  | nil => rfl
  | cons b bs ih => simp only [List.foldl_cons, List.map_cons, nodeValsW, ih]

private theorem nodes_run (bs : Vec NodeBody) (v : Slice field.Fp2)
    (fits : ∀ (i : Nat) (h : i < bs.length), bodyFits v.length i bs.val[i]) :
    ∃ out, SlotIr.eval_loop bs v (alloc.vec.Vec.with_capacity field.Fp2 bs.len) 0#usize = ok out ∧
      out.length = bs.length ∧ out.val.map toWord = nodeValsW (values v) (bs.val.map modelBody) [] := by
  let step := fun (prev : List Word) (b : NodeBody) => prev ++ [bodyValW (values v) prev (modelBody b)]
  let inv := fun (i : Nat) (prev : Vec field.Fp2) (vr : List Word) => prev.length = i ∧ prev.val.map toWord = vr
  have doneAt (prev j) (h : j.val = bs.length) : SlotIr.eval_loop.body bs v prev j = ok (done prev) := by
    have stop : ¬ j < bs.len := by change ¬ j.val < bs.length; omega
    simp [SlotIr.eval_loop.body, stop]
  have advance (prev j vr) (h : j.val < bs.length) (invariant : inv j.val prev vr) :
      ∃ next k, SlotIr.eval_loop.body bs v prev j = ok (cont (next, k)) ∧ k.val = j.val + 1 ∧
        inv k.val next (step vr bs.val[j.val]) := by
    have more : j < bs.len := h
    have sizes : prev.length = j.val ∧ prev.val.map toWord = vr := invariant
    have f : bodyFits v.length prev.deref.length bs.val[j.val] := by
      rw [deref_length, sizes.1]
      exact fits _ h
    let node := bs.val[j.val]
    have readNode : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice NodeBody) bs j = ok node := vec_read bs j h
    obtain ⟨w, run, eq⟩ := body_run node v prev.deref f
    have room : prev.val.length < Usize.max := by
      have cap : bs.length ≤ Usize.max := bs.property
      change prev.length < Usize.max
      omega
    obtain ⟨new, push, pushed⟩ := spec_success (alloc.vec.Vec.push_spec prev w room)
    obtain ⟨next, inc, idx⟩ := next_index j bs.length h bs.property
    refine ⟨new, next, ?_, idx, ?_, ?_⟩
    · simp only [SlotIr.eval_loop.body, more, ↓reduceIte, readNode, bind_ok]
      rw [run]
      simp only [bind_ok, push, inc]
    · change new.val.length = next.val
      simp [pushed, idx, ← sizes.1]
    · simp only [pushed, List.map_append, List.map_cons, List.map_nil, sizes.2, step]
      simp only [eq, values, deref_val, sizes.2]
      rfl
  let start := alloc.vec.Vec.with_capacity field.Fp2 bs.len
  have empty : inv 0 start [] := ⟨rfl, rfl⟩
  obtain ⟨out, run, len, eq⟩ := indexed_loop bs.val step (fun (s,j) => SlotIr.eval_loop.body bs v s j)
    inv doneAt advance bs.length start 0#usize [] (by simp) empty
  have zero : (0#usize).val = 0 := rfl
  exact ⟨out, run, len, by simpa only [zero, List.drop_zero, step, nodes_fold] using eq⟩

/-- For every graph with valid table indices and only backward references in node
    bodies, the extracted plain-loop evaluator returns exactly the Lean IR value. -/
theorem eval_refines (ir : SlotIr) (v : Slice field.Fp2) (fits : WellFormed ir v.length) :
    ∃ w, evaluate ir v = ok w ∧ toWord w = irEvalW (modelIr ir) (values v) := by
  obtain ⟨nodes, runNodes, nodeLen, nodeVals⟩ := nodes_run ir.nodes v fits.1
  have termBounds : ∀ t ∈ ir.terms.deref.val, termFits v.length nodes.deref.length t := by
    simp only [deref_val, deref_length, nodeLen]
    exact fits.2
  obtain ⟨w, runTerms, eq⟩ := terms_run ir.terms.deref v nodes.deref termBounds
  refine ⟨w, by simp only [evaluate, SlotIr.eval, runNodes, bind_ok, runTerms], ?_⟩
  simpa only [modelIr, irEvalW, deref_val, values, nodeVals] using eq

#print axioms eval_refines

end SlotIrEval
