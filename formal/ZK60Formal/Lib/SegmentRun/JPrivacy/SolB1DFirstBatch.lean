/-
Original first batch weights at the folded dense coefficient interface.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.SolB1DFirstCarry
import ZK60Formal.Lib.SegmentRun.JPrivacy.ZkSDXW3
import ZK60Formal.Lib.SegmentRun.JHonest.TowerFirstK
import ZK60Formal.Lib.SegmentRun.JPrivacy.B1TowerDet

set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 600000

namespace ZK60.Lib.SegmentRun.JPrivacy.SolB1DFirstBatch

open scoped BigOperators
open ZK60 ZK60.Exec ZK60.B6b ZK60.B6b.TowerExec ZK60.ProtocolClassify ZK60.HonestClassify
open ZK60.HonestShield ZK60.ZKHonest
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.ProverFold (RoundState)
open ZK60.Lib.SegmentRun.JTower (firstW)
open ZK60.Lib.SegmentRun.JTowerSound.LaterWeights (dotK laterWeights_canon coeff_padded_toK)
open ZK60.Lib.SegmentRun.JTowerSound.FirstW (firstW_length firstW_canon)
open ZK60.Lib.SegmentRun.JPrivacy.IdealL1DrawsBridge (idealExtWords)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DTowerProg (towerProgPoints towerProgRho)
open private jntMakeB2 from ZK60Formal.Lib.SegmentRun.JPrivacy.B1TowerJnt

/-- A single-cell reading extracts the exact native extension-field word. -/
theorem firstBatch_dot_single (w : List Fp2) (i : ℕ) (hi : i < w.length) :
    dotK shdP_U w (fun n => if n = i then 1 else 0) = (w.getD i Fp2.zero).toK shdP_U := by
  unfold dotK
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [hji]
  · intro h
    exact absurd (Finset.mem_range.mpr hi) h

/-- Equal claims determine the ENTIRE canonical word vector, without a chosen-list approximation. -/
theorem firstBatch_words_ext (w z : List Fp2) (hlen : w.length = z.length)
    (hw : ∀ x ∈ w, x.Canon) (hz : ∀ x ∈ z, x.Canon)
    (he : ∀ y : ℕ → shdP_K, dotK shdP_U w y = dotK shdP_U z y) : w = z := by
  apply List.ext_getElem hlen
  intro i hi hj
  have h := he (fun n => if n = i then 1 else 0)
  rw [firstBatch_dot_single w i hi,firstBatch_dot_single z i hj,
    List.getD_eq_getElem _ _ hi,List.getD_eq_getElem _ _ hj] at h
  exact Fp2.toK_injective shdP_U shdP_hU (hw _ (List.getElem_mem hi)) (hz _ (List.getElem_mem hj)) h

/-- The ORIGINAL sparse first weights are exactly laterWeights of the original shrunk dense initial weights.
These are lower producer facts; actual native batching and public draw consumers discharge them. -/
theorem firstBatch_sparse_dense (s : Shp) (terms : List WTerm) (coeff : List Fp2)
    (hinit : ProverTower.initialWeights s terms = some coeff)
    (ht : ∀ t ∈ terms, t.2.2.2.2.Canon) (w xs : List Fp2) (sc eps : Fp2)
    (hw : ∀ x ∈ w, x.Canon) (hxs : xs.length = s.rowVars) (hxc : ∀ x ∈ xs, x.Canon)
    (hrows : s.rows ≤ 2^s.rowVars) (hm : s.width+s.pads+(1+2*xs.length) ≤ w.length) (hsc : sc.Canon) :
    firstW s w terms sc eps xs = laterWeights s w (xs.foldl shrink (padded s coeff)) xs sc eps := by
  obtain ⟨hcl,hcc,_⟩ := TowerDense.dotK_initialWeights shdP_U s terms coeff hinit ht (fun _ => 0)
  have hcfl := (coeff_padded_toK shdP_U shdP_hU s coeff xs hxs hcl hrows hcc).1
  have hcw : s.width ≤ w.length := by omega
  apply firstBatch_words_ext
  · rw [firstW_length s w terms sc eps xs hm,
      JTowerSound.LaterHw.laterWeights_length s w _ xs sc eps (by rw [hcfl]; exact hcw) hm]
  · exact firstW_canon s w terms sc eps xs hw
  · exact laterWeights_canon s w _ xs sc eps hw
  · intro y
    exact TowerFirstK.dotK_firstW_later shdP_U shdP_hU s terms coeff hinit ht w xs sc eps hw
      hxs hxc hrows hm hcw hsc y

/-- Changing only source.rows leaves the original generator computation unchanged. -/
theorem firstBatch_generator_rows (s next : Shp) (rows nttLog uWords : ℕ) (pairs : List (ℕ × Fp2 × Fp2)) :
    generatorWeights nttLog {s with rows := rows} uWords next pairs = generatorWeights nttLog s uWords next pairs := rfl

/-- The original joint batch builder has EXACTLY the sparse first-weight vector. -/
theorem firstBatch_joint_native (g : JointGeo) (terms : List WTerm) (pt : List Fp2) (eps : Fp2)
    (draws : Fp2 × Fp2 × List (ℕ × Fp2 × Fp2) × Tr) :
    (jntMakeB2 g terms pt eps draws).weights =
      firstW g.src ((generatorWeights 21 g.src g.src.maskWords g.later.w2 draws.2.2.1).getD []) terms draws.1 eps pt := rfl

/-- The original block builder uses the same sparse form on the logical A/H union.
Its generator source.rows difference is harmless and kept explicit. -/
theorem firstBatch_block_native (g : FirstGeo) (terms : List WTerm) (pt : List Fp2) (eps : Fp2)
    (draws : Fp2 × Fp2 × List (ℕ × Fp2 × Fp2) × Tr) :
    (B1TowerBlk.blkMakeB2 g terms pt eps draws).weights =
      firstW (ProverBlockTower.unionShape g) ((generatorWeights 21 g.a g.uWords g.w2 draws.2.2.1).getD [])
        terms draws.1 eps pt := rfl

/-- Native public fold points are the canonical words of their existing field reader. -/
theorem firstBatch_points_words (u : ℕ → Dig) (base n : ℕ) :
    towerProgPoints u base n = idealExtWords (fun i : Fin n => towerProgRho u base i.val) := by
  unfold towerProgPoints idealExtWords
  apply congrArg List.ofFn
  funext i
  apply Fp2.toK_injective shdP_U shdP_hU (challengeFp2Of_canon _) (ofK_canon _ _ _)
  rw [toK_ofK]
  rfl

/-- All native fold points have the original count and canonical limbs. -/
theorem firstBatch_points_facts (u : ℕ → Dig) (base n : ℕ) :
    (towerProgPoints u base n).length = n ∧ ∀ p ∈ towerProgPoints u base n, p.Canon := by
  refine ⟨by rw [towerProgPoints,List.length_ofFn],?_⟩
  intro p hp
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp
  exact challengeFp2Of_canon _

/-- The original loop's final coefficient vector shrinks at EXACTLY its own native returned points. -/
theorem firstBatch_fold_coeff {L : ℕ} (hL : 2 ^ 20 ≤ L) (tk : B1SliceCore.JTrTag)
    (s : Shp) (coeff data pads u : List Fp2) (target sum eps : Fp2) (tr : Tr)
    (H : QB L → Dig) (v : ℕ → Dig) (base : ℕ) :
    let r := (B1TowerOps.foldRoundsFixedProg L hL tk s.rowVars u eps s.rowVars
      ⟨[],sum.add (eps.mul target),tr,padded s coeff,padded s data,
        pads ++ List.replicate ((2^s.rowVars-s.rows)*s.pads) Fp2.zero⟩).res H v base
    r.2.coeff = r.2.point.foldl shrink (padded s coeff) := by
  dsimp only
  rw [SolB1DTowerProg.towerProg_points]
  dsimp only [List.nil_append]
  exact (SolB1DTowerProg.towerProg_arrays hL tk s.rowVars u eps H v s.rowVars _ base).1


/-- The ordered public batching pairs, ignoring only generator values which do not enter their addresses. -/
def firstBatchPairWords : List ℕ → List Fp2 → List (ℕ × Fp2 × Fp2)
  | [], _ => []
  | p::ps, a::b::ws => (p,a,b)::firstBatchPairWords ps ws
  | _::_, _ => []

/-- The ORIGINAL combiner keeps the entire ordered pair list, including either zero scalar. -/
theorem firstBatch_go_pairs : ∀ (gens : List (ℕ × Fp2 × Fp2)) (ws : List Fp2) (tg : Fp2)
    (acc : List (ℕ × Fp2 × Fp2)),
    (B1TowerOps.combineBatDraws.go gens ws tg acc).2 = acc ++ firstBatchPairWords (gens.map Prod.fst) ws
  | [], ws, tg, acc => by simp only [B1TowerOps.combineBatDraws.go,List.map_nil,firstBatchPairWords,List.append_nil]
  | g::gs, [], tg, acc => by simp only [B1TowerOps.combineBatDraws.go,List.map_cons,firstBatchPairWords,List.append_nil]
  | g::gs, a::[], tg, acc => by simp only [B1TowerOps.combineBatDraws.go,List.map_cons,firstBatchPairWords,List.append_nil]
  | g::gs, a::b::ws, tg, acc => by
    rw [B1TowerOps.combineBatDraws.go,firstBatch_go_pairs]
    simp only [List.map_cons,firstBatchPairWords,List.append_assoc,List.singleton_append]

/-- The ORIGINAL combiner scalar is exactly its first challenge word. -/
theorem firstBatch_combine_scalar (target : Fp2) (gens : List (ℕ × Fp2 × Fp2)) (ws : List Fp2) :
    (B1TowerOps.combineBatDraws target gens ws).1 = ws.headD Fp2.zero := by
  unfold B1TowerOps.combineBatDraws
  generalize B1TowerOps.combineBatDraws.go gens ws.tail (target.mul (ws.headD Fp2.zero)) [] = r
  cases r
  rfl

/-- Exact original combination of the remaining ordered challenge words. -/
theorem firstBatch_combine_pairs (target : Fp2) (gens : List (ℕ × Fp2 × Fp2)) (ws : List Fp2) :
    (B1TowerOps.combineBatDraws target gens ws).2.2 = firstBatchPairWords (gens.map Prod.fst) ws.tail := by
  unfold B1TowerOps.combineBatDraws
  change (B1TowerOps.combineBatDraws.go gens ws.tail (target.mul (ws.headD Fp2.zero)) []).2 = _
  rw [firstBatch_go_pairs]
  rfl

/-- One-sided public vector equation, preserving the ORIGINAL address order. -/
theorem firstBatch_fpAt_succ (u : ℕ → Dig) (base n : ℕ) :
    ZkSDRead.fpAt u base (n+1) = challengeFp2Of (u base) :: ZkSDRead.fpAt u (base+1) n := by
  unfold ZkSDRead.fpAt
  rw [List.range_succ_eq_map,List.map_cons,List.map_map,Nat.add_zero]
  apply congrArg (List.cons (challengeFp2Of (u base)))
  apply List.map_congr_left
  intro i _
  dsimp only [Function.comp_apply]
  congr 2
  omega

/-- All declared pairs are retained when the original generator positions have the declared count. -/
theorem firstBatch_pairWords_public (u : ℕ → Dig) : ∀ n (pos : Fin n → ℕ) base,
    firstBatchPairWords (List.ofFn pos) (ZkSDRead.fpAt u base (2*n)) =
      List.ofFn (fun i : Fin n => (pos i,challengeFp2Of (u (base+2*i.val)),challengeFp2Of (u (base+2*i.val+1))))
  | 0, pos, base => by simp only [List.ofFn_zero,firstBatchPairWords]
  | n+1, pos, base => by
    rw [List.ofFn_succ,show 2*(n+1) = (2*n+1)+1 by omega,firstBatch_fpAt_succ,firstBatch_fpAt_succ]
    rw [firstBatchPairWords,firstBatch_pairWords_public u n]
    rw [List.ofFn_succ]
    dsimp only [Fin.val_zero,Fin.val_succ,Nat.mul_zero,Nat.add_zero]
    apply congrArg (List.cons _)
    apply congrArg List.ofFn
    funext i
    congr 4 <;> omega

/-- The original draws program returns exactly the public challenge vector through its original combiner. -/
theorem firstBatch_draws_combine {L : ℕ} (hL : 2^20 ≤ L) (tk : B1SliceCore.JTrTag) (n : ℕ)
    (tr : Tr) (label : List UInt8) (hlab : label.length ≤ 64) (target : Fp2) (gens : List (ℕ × Fp2 × Fp2))
    (H : QB L → Dig) (u : ℕ → Dig) (base : ℕ) :
    let r := (B1TowerOps.drawsFixedProg L hL tk n tr label hlab target gens).res H u base
    (r.1,r.2.2.1) = ((B1TowerOps.combineBatDraws target gens (ZkSDRead.fpAt u (base+1) (1+2*n))).1,
      (B1TowerOps.combineBatDraws target gens (ZkSDRead.fpAt u (base+1) (1+2*n))).2.2) := by
  unfold B1TowerOps.drawsFixedProg
  rw [PProg.res_andThen H u _ _ 1 base (trAbsorbKeyed_ptLen L hL tk.key tr label hlab _)]
  rw [PProg.res_andThen H u _ _ (1+2*n) (base+1) (trChallengeFp2VecKeyed_ptLen L (by omega) tk.key (1+2*n) _)]
  rw [B1PackRes.trChallengeFp2VecKeyed_res]
  rfl

/-- The original native scalar and ALL ordered pairs, at their exact public addresses.
The position equality is discharged by native index/opening consumers. -/
theorem firstBatch_draws_public {L : ℕ} (hL : 2^20 ≤ L) (tk : B1SliceCore.JTrTag) (n : ℕ)
    (tr : Tr) (label : List UInt8) (hlab : label.length ≤ 64) (target : Fp2) (gens : List (ℕ × Fp2 × Fp2))
    (pos : Fin n → ℕ) (hpos : gens.map Prod.fst = List.ofFn pos)
    (H : QB L → Dig) (u : ℕ → Dig) (base : ℕ) :
    let r := (B1TowerOps.drawsFixedProg L hL tk n tr label hlab target gens).res H u base
    r.1 = challengeFp2Of (u (base+1)) ∧ r.2.2.1 =
      List.ofFn (fun i : Fin n => (pos i,challengeFp2Of (u (base+2+2*i.val)),challengeFp2Of (u (base+3+2*i.val)))) := by
  have h := firstBatch_draws_combine hL tk n tr label hlab target gens H u base
  have hs := congrArg Prod.fst h
  have hp := congrArg Prod.snd h
  dsimp only at hs hp
  rw [firstBatch_combine_scalar,show 1+2*n=2*n+1 by omega,firstBatch_fpAt_succ] at hs
  dsimp only [List.headD_cons] at hs
  refine ⟨hs,?_⟩
  rw [firstBatch_combine_pairs,hpos,show 1+2*n=2*n+1 by omega,firstBatch_fpAt_succ] at hp
  dsimp only [List.tail_cons] at hp
  rw [firstBatch_pairWords_public] at hp
  exact hp.trans (by
    apply congrArg List.ofFn
    funext i
    congr 4
    omega)


/-- Original column extraction cannot refuse when its original two-U-lane count holds. -/
theorem firstBatch_srcCol_some (w : List Fp2) (rows : ℕ) (words : List Fp) (hl : words.length = rows+2) :
    ∃ fu : Fp2 × Fp2, srcCol w rows words = some fu := by
  unfold srcCol
  rw [ite_eq_left hl]
  exact ⟨_,rfl⟩

/-- The original zip/mapM extraction retains ALL original positions when each source column extracts. -/
theorem firstBatch_gens_positions {A : Type} (f : A → Option (Fp2 × Fp2)) :
    ∀ (pos : List ℕ) (cols : List A), cols.length = pos.length → (∀ c ∈ cols, ∃ fu, f c = some fu) →
      ∃ gens : List (ℕ × Fp2 × Fp2),
        (List.zip pos cols).mapM (fun x => (f x.2).map (fun fu => (x.1,fu.1,fu.2))) = some gens ∧
        gens.map Prod.fst = pos
  | [], cols, hl, _ => by
    have hc : cols = [] := List.length_eq_zero_iff.mp hl
    subst hc
    exact ⟨[],rfl,rfl⟩
  | p::ps, [], hl, _ => by simp only [List.length_nil,List.length_cons] at hl; omega
  | p::ps, c::cs, hl, hf => by
    obtain ⟨fu,hu⟩ := hf c List.mem_cons_self
    obtain ⟨gs,hgs,hpos⟩ := firstBatch_gens_positions f ps cs (by simpa only [List.length_cons,Nat.add_right_cancel_iff] using hl)
      (fun a ha => hf a (List.mem_cons_of_mem _ ha))
    refine ⟨(p,fu.1,fu.2)::gs,?_,?_⟩
    · simp only [List.zip_cons_cons,List.mapM_cons,hu,Option.map_some,hgs,pure]
      rfl
    · simp only [List.map_cons,hpos]

/-- A complete bounded position list is exactly its existing idxFin reader, with no modulo discrepancy. -/
theorem firstBatch_positions_reader (pos : List ℕ) (n log : ℕ) (hl : pos.length = n)
    (hb : ∀ p ∈ pos, p < 2^log) :
    pos = List.ofFn (fun i : Fin n => (ZkSDRead.idxFin pos n log i).val) := by
  apply List.ext_getElem (by rw [List.length_ofFn,hl])
  intro i hi hj
  rw [List.getElem_ofFn,ZkSDRead.idxFin_val pos n log _ (by
    rw [List.getD_eq_getElem _ _ hi]
    exact hb _ (List.getElem_mem hi))]
  exact (List.getD_eq_getElem _ 0 hi).symm

/-- Original public index decoding supplies the exact count, domain and complete existing position reader. -/
theorem firstBatch_index_reader (u : ℕ → Dig) (base n log : ℕ) :
    let pos := ZkSDRead.idxAt u base n (2^log)
    pos.length = n ∧ (∀ p ∈ pos, p < 2^log) ∧
      pos = List.ofFn (fun i : Fin n => (ZkSDRead.idxFin pos n log i).val) := by
  have hl : (ZkSDRead.idxAt u base n (2^log)).length = n :=
    B1TowerSuffix.decodeChIdx_length (2^log) n _ (by simp only [List.length_map,List.length_range])
  have hb : ∀ p ∈ ZkSDRead.idxAt u base n (2^log), p < 2^log := B1TowerShape.decodeChIdx_lt log n _
  exact ⟨hl,hb,firstBatch_positions_reader _ n log hl hb⟩


open ZK60.Lib.SegmentRun.JHonest.ProverTower (Committed)
open ZK60.Lib.SegmentRun.JHonest.ProverCommit (OracleData)
open private openAt from ZK60Formal.Lib.SegmentRun.JHonest.ProverTower
open private jointTowerIdxDrawProg_unpack blockTowerIdxDrawProg_unpack from ZK60Formal.Lib.SegmentRun.JPrivacy.B1TowerDet

/-- Exact public scalar and ordered batching-pair fields; no data or target is supplied by this reader. -/
def firstBatchDrawsOk {n : ℕ} (r : Fp2 × Fp2 × List (ℕ × Fp2 × Fp2) × Tr)
    (pos : Fin n → ℕ) (u : ℕ → Dig) (base : ℕ) : Prop :=
  r.1 = challengeFp2Of (u (base+1)) ∧ r.2.2.1 =
    List.ofFn (fun i : Fin n => (pos i,challengeFp2Of (u (base+2+2*i.val)),challengeFp2Of (u (base+3+2*i.val))))

/-- The original joint index/draw stage preserves every decoded position and returns its exact public draws.
The original source oracle is the only lower source fact; actual prefix consumers construct it. -/
theorem firstBatch_joint_idx {L : ℕ} (hL : 2^20 ≤ L) (g : JointGeo)
    (hLane : g.src.lanes = g.src.rows+2) (source : Committed) (st : RoundState) (odW2 : OracleData)
    (H : QB L → Dig) (u : ℕ → Dig) (base bSrc : ℕ) (hOd : B1TowerShape.OracleWell g.src source.oracle u bSrc) :
    firstBatchDrawsOk ((B1TowerJnt.jointTowerIdxDrawProg L hL g source st odW2).res H u base).2
      (fun i : Fin g.src.checks => (ZkSDRead.idxFin
        (ZkSDRead.idxAt u (base+1) g.src.checks g.src.domain) g.src.checks g.src.codeLog i).val)
      u (base+1+(g.src.checks+3)/4+(1+2*g.src.checks)) := by
  generalize hid : (B1TowerJnt.jointTowerIdxDrawProg L hL g source st odW2).res H u base = out
  rcases out with ⟨cols,dr⟩
  obtain ⟨idx,t3,hidx,hcols,_,hdr⟩ := jointTowerIdxDrawProg_unpack L hL g source st odW2 H u base hid
  have hi := congrArg Prod.fst hidx
  rw [B1PackRes.chIdxFixedProg_res] at hi
  change ZkSDRead.idxAt u (base+1) g.src.checks g.src.domain = idx.1 at hi
  rw [← hi] at hcols hdr
  have hf := firstBatch_index_reader u (base+1) g.src.checks g.src.codeLog
  dsimp only at hf
  obtain ⟨columns,hopen,hlen,_,hall⟩ := B1TowerShape.openAt_levelsOfV hOd
    (ZkSDRead.idxAt u (base+1) g.src.checks g.src.domain) hf.2.1
  have hc : cols = columns := hcols.trans (by rw [hopen]; rfl)
  rw [hc] at hdr
  obtain ⟨gens,hgens,hpos⟩ := firstBatch_gens_positions
    (fun o : Opened => srcCol ((List.range g.src.rows).map (eqW st.point)) g.src.rows o.col.words)
    (ZkSDRead.idxAt u (base+1) g.src.checks g.src.domain) columns hlen (by
      intro o ho
      exact firstBatch_srcCol_some _ _ _ ((hall o ho).2.1.trans hLane))
  rw [hgens,Option.getD_some] at hdr
  have hd := firstBatch_draws_public hL .jointOpen g.src.checks t3 (ascii "joint-classifier-w2-bat-weights")
    (by decide +kernel) st.sum gens
    (fun i : Fin g.src.checks => (ZkSDRead.idxFin
      (ZkSDRead.idxAt u (base+1) g.src.checks g.src.domain) g.src.checks g.src.codeLog i).val)
    (hpos.trans hf.2.2) H u (base+1+(g.src.checks+3)/4+(1+2*g.src.checks))
  rw [hdr] at hd
  exact hd


/-- The original block index/draw stage likewise retains ALL decoded A/H columns and ordered public draws. -/
theorem firstBatch_block_idx {L : ℕ} (hL : 2^20 ≤ L) (g : FirstGeo)
    (hCode : g.h.codeLog = g.a.codeLog) (hLanes : g.a.lanes+g.h.lanes = g.a.rows+g.h.rows+2)
    (a h : Committed) (st : RoundState) (odW2 : OracleData) (H : QB L → Dig) (u : ℕ → Dig) (base bA bH : ℕ)
    (hA : B1TowerShape.OracleWell g.a a.oracle u bA) (hH : B1TowerShape.OracleWell g.h h.oracle u bH) :
    firstBatchDrawsOk ((B1TowerBlk.blockTowerIdxDrawProg L hL g a h st odW2).res H u base).2
      (fun i : Fin g.a.checks => (ZkSDRead.idxFin
        (ZkSDRead.idxAt u (base+1) g.a.checks g.a.domain) g.a.checks g.a.codeLog i).val)
      u (base+1+(g.a.checks+3)/4+(1+2*g.a.checks)) := by
  generalize hid : (B1TowerBlk.blockTowerIdxDrawProg L hL g a h st odW2).res H u base = out
  rcases out with ⟨cols,dr⟩
  obtain ⟨idx,t3,hidx,hcols,_,hdr⟩ := blockTowerIdxDrawProg_unpack L hL g a h st odW2 H u base hid
  have hi := congrArg Prod.fst hidx
  rw [B1PackRes.chIdxFixedProg_res] at hi
  change ZkSDRead.idxAt u (base+1) g.a.checks g.a.domain = idx.1 at hi
  rw [← hi] at hcols hdr
  have hf := firstBatch_index_reader u (base+1) g.a.checks g.a.codeLog
  dsimp only at hf
  have hbh : ∀ p ∈ ZkSDRead.idxAt u (base+1) g.a.checks g.a.domain, p < 2^g.h.codeLog := by
    rw [hCode]
    exact hf.2.1
  obtain ⟨columns,hopen,hlen,_,hall⟩ := B1TowerShape.pairOpen_levelsOfV OldCol.mk OldCol.pos (fun _ _ _ => rfl)
    hA hH (ZkSDRead.idxAt u (base+1) g.a.checks g.a.domain) hf.2.1 hbh
  have hc : cols = columns := hcols.trans (by rw [hopen]; rfl)
  rw [hc] at hdr
  obtain ⟨gens,hgens,hpos⟩ := firstBatch_gens_positions
    (fun o : OldCol => srcCol ((List.range (g.a.rows+g.h.rows)).map (eqW st.point))
      (g.a.rows+g.h.rows) (o.a.words++o.h.words))
    (ZkSDRead.idxAt u (base+1) g.a.checks g.a.domain) columns hlen (by
      intro o ho
      obtain ⟨p,ca,ch,rfl,_,_,ha,_,_,hh,_,_⟩ := hall o ho
      apply firstBatch_srcCol_some
      rw [List.length_append,ha,hh]
      exact hLanes)
  rw [hgens,Option.getD_some] at hdr
  have hd := firstBatch_draws_public hL .blkOpen g.a.checks t3 (ascii "b6b-w2-bat-weights")
    (by decide +kernel) st.sum gens
    (fun i : Fin g.a.checks => (ZkSDRead.idxFin
      (ZkSDRead.idxAt u (base+1) g.a.checks g.a.domain) g.a.checks g.a.codeLog i).val)
    (hpos.trans hf.2.2) H u (base+1+(g.a.checks+3)/4+(1+2*g.a.checks))
  rw [hdr] at hd
  exact hd

/-- A native decoded challenge is exactly its canonical field-word serialization. -/
theorem firstBatch_challenge_word (d : Dig) :
    challengeFp2Of d = ofK shdP_U shdP_hbij ((challengeFp2Of d).toK shdP_U) := by
  apply Fp2.toK_injective shdP_U shdP_hU (challengeFp2Of_canon _) (ofK_canon _ _ _)
  rw [toK_ofK]

/-- Existing rungAt records supply the same scalar and ALL ordered canonical batching words. -/
theorem firstBatch_rung_fields (a : Rung) (u : ℕ → Dig) (pe pf pi pd : ℕ)
    (r : Fp2 × Fp2 × List (ℕ × Fp2 × Fp2) × Tr)
    (hr : firstBatchDrawsOk r (fun i : Fin a.checks => ((ZkSDRead.rungAt a u pe pf pi pd).s i).val) u pd) :
    r.1 = ofK shdP_U shdP_hbij (ZkSDRead.rungAt a u pe pf pi pd).sig ∧
      r.2.2.1 = List.ofFn (fun i : Fin a.checks => (((ZkSDRead.rungAt a u pe pf pi pd).s i).val,
        ofK shdP_U shdP_hbij ((ZkSDRead.rungAt a u pe pf pi pd).al i),
        ofK shdP_U shdP_hbij ((ZkSDRead.rungAt a u pe pf pi pd).be i))) := by
  refine ⟨hr.1.trans (firstBatch_challenge_word _),?_⟩
  rw [hr.2]
  apply congrArg List.ofFn
  funext i
  exact Prod.ext rfl (Prod.ext (firstBatch_challenge_word _) (firstBatch_challenge_word _))


open ZK60.Lib.SegmentRun.JPrivacy.Level1View (JJointFirstRung JJointTailChain JBlkFirstRung JBlkTailChain)
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge (JFullSaltedCoins JTreeId jTreeDepth)
open ZK60.Lib.SegmentRun.JHonest.NativeWiring (NativeConfig NativeSample)
open private commitTableFixedProg_ptLen from ZK60Formal.Lib.SegmentRun.JPrivacy.B1ShapeIndep

variable {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin ZK60.J.blocks → JBlkFirstRung} {tB : Fin ZK60.J.blocks → JBlkTailChain}

/-- The ORIGINAL A/M prefix constructs its A oracle at its exact first tree offset. -/
theorem firstBatch_prefix_A_oracle {L : ℕ} (hL : 2^20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tidA tidM : JTreeId) (hDA : B1StageProg.jBlkFirstGeo.a.codeLog = jTreeDepth tidA)
    (C : NativeConfig) (s : NativeSample) (k : Fin ZK60.J.blocks) (before : WireRun.RunState Committed)
    (H : QB L → Dig) (u : ℕ → Dig) (base : ℕ) :
    B1TowerShape.OracleWell B1StageProg.jBlkFirstGeo.a
      ((B1StageProg.jBlkCommitAMProg L hL cs tidA tidM C s k before).res H u base).2.1 u (base+2) := by
  unfold B1StageProg.jBlkCommitAMProg
  rw [PProg.res_andThen H u _ _ 2 base (B1TowerOps.trAbsOpsFixedProg_ptLen L hL .stage _ _ _)]
  rw [PProg.res_andThen H u _ _ (B1TowerSuffix.treePtLen tidA) (base+2)
    (B1TowerShape.commitTowerTreeFixedProg_ptLen L hL cs tidA _ _ _ _)]
  rw [PProg.res_andThen H u _ _ (B1TowerSuffix.treePtLen tidM) (base+2+B1TowerSuffix.treePtLen tidA)
    (commitTableFixedProg_ptLen L hL cs tidM _)]
  exact B1TowerShape.commitTowerTreeFixedProg_res_well L hL cs tidA B1StageProg.jBlkFirstGeo.a hDA _ _ _ H u (base+2)

/-- The ORIGINAL H prefix constructs its oracle after the seven absorbs and three public draws. -/
theorem firstBatch_prefix_H_oracle {L : ℕ} (hL : 2^20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tidH : JTreeId) (hDH : B1StageProg.jBlkFirstGeo.h.codeLog = jTreeDepth tidH)
    (s : NativeSample) (k : Fin ZK60.J.blocks) (ar mr : Dig) (tr : Tr)
    (H : QB L → Dig) (u : ℕ → Dig) (base : ℕ) :
    B1TowerShape.OracleWell B1StageProg.jBlkFirstGeo.h
      ((B1StageProg.jBlkDrawHProg L hL cs tidH s k ar mr tr).res H u base).2.1 u (base+7+3) := by
  unfold B1StageProg.jBlkDrawHProg
  rw [PProg.res_andThen H u _ _ 7 base (B1TowerOps.trAbsOpsFixedProg_ptLen L hL .stage _ _ _)]
  rw [PProg.res_andThen H u _ _ 3 (base+7) (trChallengeFp2VecKeyed_ptLen L (by omega) B1SliceCore.JTrTag.stage.key 3 _)]
  rw [PProg.res_andThen H u _ _ (B1TowerSuffix.treePtLen tidH) (base+7+3)
    (B1TowerShape.commitTowerTreeFixedProg_ptLen L hL cs tidH _ _ _ _)]
  rw [PProg.res_andThen H u _ _ 6 (base+7+3+B1TowerSuffix.treePtLen tidH)
    (B1TowerOps.trAbsOpsFixedProg_ptLen L hL .stage _ _ _)]
  exact B1TowerShape.commitTowerTreeFixedProg_res_well L hL cs tidH B1StageProg.jBlkFirstGeo.h hDH _ _ _ H u (base+7+3)

/-- Installed joint source commitment depth, kept opaque at producer applications. -/
theorem firstBatch_joint_depth : OutWire.shield3bOutJointGeo.src.codeLog = jTreeDepth (.inr .jointSrc) := rfl

/-- Installed original block commitment depths. -/
theorem firstBatch_block_depth (k : Fin ZK60.J.blocks) :
    B1StageProg.jBlkFirstGeo.a.codeLog = jTreeDepth (.inr (.blkA k)) ∧
    B1StageProg.jBlkFirstGeo.h.codeLog = jTreeDepth (.inr (.blkH k)) := ⟨rfl,rfl⟩

open ZK60.RunShape ZK60.RunShape.Shield ZK60.RunShape.ShieldU1
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.ShieldProtocolBridge (AdmissibleFor)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSAInst (BPartA)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDTowAt (towSideAt vJ)
open ZK60.Lib.SegmentRun.JPrivacy.B1RunProg (JAdmInput dSampleStatic dInstStatic)

variable {Hdr PB Theta : Type} {L : ℕ} {hL : 2^20 ≤ L}
  {R : ClassifyRunPublicP shieldS0} {hR : ShieldU1Run R} {hW : ∀ b ∈ R.blks, b.pub.Valid}
  {hIn : R.inp.Valid} {hOut : R.out.Valid} {cfg : JDeployedConfigS Hdr PB Theta R} {dBase : ShieldSample.Draws}
  (B : BPartA (Hdr:=Hdr) (PB:=PB) (Θ:=Theta) L hL R hR hW hIn hOut cfg dBase rJ tJ rB tB)
  (hdom : (startMsg cfg.domain).length ≤ L)
  (hsh : 48+abLabShape.length+(cfg.hw cfg.hdr).shape.length ≤ L)
  (W : Unit) (v : Fin (B.FM W).k → Dig) (vd : ℕ) (y : AdmissibleFor R vd) (cs : JFullSaltedCoins rJ tJ rB tB)

/-- The ACTUAL accepted joint source oracle is the SAME original head commitment, with no supplied oracle fact. -/
theorem firstBatch_joint_oracle (e : SolB1DGlobalParts.Ends)
    (he : SolB1DGlobalParts.EndsOk hL R hR hW hIn hOut cfg hdom hsh dBase (SolB1DGlobalParts.asAdm y) cs
      (fun _ => zeroDig) (extend (vJ B W v)) e) :
    B1TowerShape.OracleWell OutWire.shield3bOutJointGeo.src e.stages.block.1.owner.sourceSeal.source.oracle
      (extend (vJ B W v)) B1RunProg.jSrcBase := by
  have hs := SolB1DStageSource.stageSource_joint hL R hR hW hIn hOut cfg hdom hsh dBase (SolB1DGlobalParts.asAdm y) cs
    (fun _ => zeroDig) (extend (vJ B W v)) e.stages he.1
  have ho := congrArg (fun c : Committed => c.oracle) hs
  dsimp only at ho
  rw [ho]
  dsimp only [SolB1DRunCuts.headAt]
  exact B1TowerShape.commitTowerTreeFixedProg_res_well L hL cs (.inr .jointSrc) OutWire.shield3bOutJointGeo.src
    firstBatch_joint_depth _ _ _ (fun _ => zeroDig) (extend (vJ B W v)) B1RunProg.jSrcBase


/-- Canonical scalar and pair words at the existing joint draw record. -/
noncomputable def firstBatchJointWordsOk (d : AstParams.JointTowerDraws)
    (r : Fp2 × Fp2 × List (ℕ × Fp2 × Fp2) × Tr) : Prop :=
  r.1 = ofK shdP_U shdP_hbij d.first.sig ∧ r.2.2.1 = List.ofFn (fun i : Fin ZK60.J.sourceRung.checks =>
    ((d.first.s i).val,ofK shdP_U shdP_hbij (d.first.al i),ofK shdP_U shdP_hbij (d.first.be i)))

/-- Canonical scalar and pair words at an existing block draw record. -/
noncomputable def firstBatchBlockWordsOk (d : AstParams.BlkTowerDraws)
    (r : Fp2 × Fp2 × List (ℕ × Fp2 × Fp2) × Tr) : Prop :=
  r.1 = ofK shdP_U shdP_hbij d.first.sig ∧ r.2.2.1 = List.ofFn (fun i : Fin firstRungV2.checks =>
    ((d.first.s i).val,ofK shdP_U shdP_hbij (d.first.al i),ofK shdP_U shdP_hbij (d.first.be i)))

/-- The original joint address arithmetic is exactly the existing parameter reader. -/
theorem firstBatch_joint_read (u : ℕ → Dig) (base : ℕ) (terms : List (List TermJ))
    (r : Fp2 × Fp2 × List (ℕ × Fp2 × Fp2) × Tr)
    (hr : firstBatchDrawsOk r (fun i : Fin ZkSDRead.gJ.checks => (ZkSDRead.idxFin
      (ZkSDRead.idxAt u (ZkSDRead.jointFirstFold base+2*ZkSDRead.gJ.rowVars+B1TowerSuffix.treePtLen (.inr .jointW2)+1)
        ZkSDRead.gJ.checks ZkSDRead.gJ.domain) ZkSDRead.gJ.checks ZkSDRead.gJ.codeLog i).val) u
      (ZkSDRead.jointFirstFold base+2*ZkSDRead.gJ.rowVars+B1TowerSuffix.treePtLen (.inr .jointW2)+1+
        (ZkSDRead.gJ.checks+3)/4+(1+2*ZkSDRead.gJ.checks))) :
    firstBatchJointWordsOk (ZkSDRead.jointDrawsAt u base terms) r := by
  change firstBatchDrawsOk r (fun i : Fin ZK60.J.sourceRung.checks =>
    ((ZkSDRead.rungAt ZK60.J.sourceRung u (ZkSDRead.jointFirstEps base) (ZkSDRead.jointFirstFold base)
      (ZkSDRead.jointIdxPos base) (ZkSDRead.jointDrawPos base)).s i).val) u (ZkSDRead.jointDrawPos base) at hr
  exact firstBatch_rung_fields ZK60.J.sourceRung u (ZkSDRead.jointFirstEps base) (ZkSDRead.jointFirstFold base)
    (ZkSDRead.jointIdxPos base) (ZkSDRead.jointDrawPos base) r hr

/-- The same original block address arithmetic at every block, with its actual tree id. -/
theorem firstBatch_block_read (k : Fin ZK60.J.blocks) (u : ℕ → Dig) (base : ℕ) (a h : List (List TermJ))
    (r : Fp2 × Fp2 × List (ℕ × Fp2 × Fp2) × Tr)
    (hr : firstBatchDrawsOk r (fun i : Fin ZkSDRead.gB.a.checks => (ZkSDRead.idxFin
      (ZkSDRead.idxAt u (ZkSDRead.blkFirstFold base+2*ZkSDRead.gB.k+B1TowerSuffix.treePtLen (.inr (.blkW2 k))+1)
        ZkSDRead.gB.a.checks ZkSDRead.gB.a.domain) ZkSDRead.gB.a.checks ZkSDRead.gB.a.codeLog i).val) u
      (ZkSDRead.blkFirstFold base+2*ZkSDRead.gB.k+B1TowerSuffix.treePtLen (.inr (.blkW2 k))+1+
        (ZkSDRead.gB.a.checks+3)/4+(1+2*ZkSDRead.gB.a.checks))) :
    firstBatchBlockWordsOk (ZkSDRead.blkDrawsAt k u base a h) r := by
  change firstBatchDrawsOk r (fun i : Fin firstRungV2.checks =>
    ((ZkSDRead.rungAt firstRungV2 u (ZkSDRead.blkFirstEps base) (ZkSDRead.blkFirstFold base)
      (ZkSDRead.blkIdxPos k base) (ZkSDRead.blkDrawPos k base)).s i).val) u (ZkSDRead.blkDrawPos k base) at hr
  exact firstBatch_rung_fields firstRungV2 u (ZkSDRead.blkFirstEps base) (ZkSDRead.blkFirstFold base)
    (ZkSDRead.blkIdxPos k base) (ZkSDRead.blkDrawPos k base) r hr

/-- The actual first block shapes have the original shared domain and exactly two U lanes in their union. -/
theorem firstBatch_block_geometry : ZkSDRead.gB.h.codeLog = ZkSDRead.gB.a.codeLog ∧
    ZkSDRead.gB.a.lanes+ZkSDRead.gB.h.lanes = ZkSDRead.gB.a.rows+ZkSDRead.gB.h.rows+2 := by decide +kernel

/-- ORIGINAL accepted joint index/draw output at current public parameters, without an oracle premise. -/
theorem firstBatch_joint_draws_at (hx0 : Nonempty (JAdmInput R)) (e : SolB1DGlobalParts.Ends)
    (he : SolB1DGlobalParts.EndsOk hL R hR hW hIn hOut cfg hdom hsh dBase (SolB1DGlobalParts.asAdm y) cs
      (fun _ => zeroDig) (extend (vJ B W v)) e) (st : RoundState) (odW2 : OracleData) :
    firstBatchJointWordsOk ((towSideAt B hdom hsh hx0).jdOf W v)
      ((B1TowerJnt.jointTowerIdxDrawProg L hL OutWire.shield3bOutJointGeo e.stages.block.1.owner.sourceSeal.source st odW2).res
        (fun _ => zeroDig) (extend (vJ B W v)) (ZkSDRead.jointFirstFold ZkSDRead.jointBase+2*ZkSDRead.gJ.rowVars+
          B1TowerSuffix.treePtLen (.inr .jointW2))).2 := by
  have ho := firstBatch_joint_oracle B hdom hsh W v vd y cs e he
  have hd := firstBatch_joint_idx hL OutWire.shield3bOutJointGeo (by rfl)
    e.stages.block.1.owner.sourceSeal.source st odW2 (fun _ => zeroDig) (extend (vJ B W v))
    (ZkSDRead.jointFirstFold ZkSDRead.jointBase+2*ZkSDRead.gJ.rowVars+B1TowerSuffix.treePtLen (.inr .jointW2))
    B1RunProg.jSrcBase ho
  rw [ZkSDTowAt.towSideAt_jdOf]
  exact firstBatch_joint_read (extend (vJ B W v)) ZkSDRead.jointBase _ _ hd

/-- Original block first draws at the SAME internally constructed A/M and H prefix oracles.
The commitment identifiers stay opaque while all original oracle facts are derived. -/
theorem firstBatch_block_draws_core (k : Fin ZK60.J.blocks) (tidA tidM tidH : JTreeId)
    (hDA : B1StageProg.jBlkFirstGeo.a.codeLog = jTreeDepth tidA)
    (hDH : B1StageProg.jBlkFirstGeo.h.codeLog = jTreeDepth tidH) (C : NativeConfig) (s : NativeSample)
    (before : WireRun.RunState Committed) (base : ℕ) (aTerms hTerms : List (List TermJ))
    (st : RoundState) (odW2 : OracleData) (H : QB L → Dig) (u : ℕ → Dig) :
    let am := (B1StageProg.jBlkCommitAMProg L hL cs tidA tidM C s k before).res H u base
    let hh := (B1StageProg.jBlkDrawHProg L hL cs tidH s k am.2.1.root am.2.2.getRoot am.1).res H u
      (base+B1StageProg.jBlkCommitAMLen tidA tidM)
    firstBatchBlockWordsOk (ZkSDRead.blkDrawsAt k u (ZkSDRead.blkBase k) aTerms hTerms)
      ((B1TowerBlk.blockTowerIdxDrawProg L hL ZkSDRead.gB ⟨B1StageProg.blkSrcA (s.middle k),am.2.1⟩
        ⟨B1StageProg.blkSrcH (s.middle k) hh.1,hh.2.1⟩ st odW2).res H u
          (ZkSDRead.blkFirstFold (ZkSDRead.blkBase k)+2*ZkSDRead.gB.k+B1TowerSuffix.treePtLen (.inr (.blkW2 k)))).2 := by
  have ha := firstBatch_prefix_A_oracle hL cs tidA tidM
    hDA C s k before H u base
  dsimp only
  generalize ham : (B1StageProg.jBlkCommitAMProg L hL cs tidA tidM C s k before).res H u base = am at ha ⊢
  have hh := firstBatch_prefix_H_oracle hL cs tidH hDH s k
    am.2.1.root am.2.2.getRoot am.1 H u
    (base+B1StageProg.jBlkCommitAMLen tidA tidM)
  generalize hhh : (B1StageProg.jBlkDrawHProg L hL cs tidH s k am.2.1.root am.2.2.getRoot am.1).res H u
    (base+B1StageProg.jBlkCommitAMLen tidA tidM) = hc at hh ⊢
  have hd := firstBatch_block_idx hL ZkSDRead.gB firstBatch_block_geometry.1 firstBatch_block_geometry.2
    ⟨B1StageProg.blkSrcA (s.middle k),am.2.1⟩ ⟨B1StageProg.blkSrcH (s.middle k) hc.1,hc.2.1⟩ st odW2 H u
    (ZkSDRead.blkFirstFold (ZkSDRead.blkBase k)+2*ZkSDRead.gB.k+B1TowerSuffix.treePtLen (.inr (.blkW2 k))) _ _ ha hh
  exact firstBatch_block_read k u (ZkSDRead.blkBase k) aTerms hTerms _ hd


/-- Original block first draws at the SAME internally constructed A/M and H prefix oracles.
All prefix oracle assumptions are discharged at the actual original commitments. -/
theorem firstBatch_block_draws_prefix (k : Fin ZK60.J.blocks) (C : NativeConfig) (s : NativeSample)
    (before : WireRun.RunState Committed) (base : ℕ) (aTerms hTerms : List (List TermJ))
    (st : RoundState) (odW2 : OracleData) (H : QB L → Dig) (u : ℕ → Dig) :
    let am := (B1StageProg.jBlkCommitAMProg L hL cs (.inr (.blkA k)) (.inl (.segM (ZkSD2BlkG.blkSeg k))) C s k before).res H u base
    let hh := (B1StageProg.jBlkDrawHProg L hL cs (.inr (.blkH k)) s k am.2.1.root am.2.2.getRoot am.1).res H u
      (base+B1StageProg.jBlkCommitAMLen (.inr (.blkA k)) (.inl (.segM (ZkSD2BlkG.blkSeg k))))
    firstBatchBlockWordsOk (ZkSDRead.blkDrawsAt k u (ZkSDRead.blkBase k) aTerms hTerms)
      ((B1TowerBlk.blockTowerIdxDrawProg L hL ZkSDRead.gB ⟨B1StageProg.blkSrcA (s.middle k),am.2.1⟩
        ⟨B1StageProg.blkSrcH (s.middle k) hh.1,hh.2.1⟩ st odW2).res H u
          (ZkSDRead.blkFirstFold (ZkSDRead.blkBase k)+2*ZkSDRead.gB.k+B1TowerSuffix.treePtLen (.inr (.blkW2 k)))).2 := by
  exact firstBatch_block_draws_core cs k (.inr (.blkA k))
    (.inl (.segM (ZkSD2BlkG.blkSeg k))) (.inr (.blkH k))
    (firstBatch_block_depth k).1 (firstBatch_block_depth k).2 C s before base aTerms hTerms st odW2 H u


open ZK60.Lib.SegmentRun.JPrivacy.IdealL1DrawsBridge (jJointSrcShp jJointW2Shp jBlockSrcShp jBlockW2Shp)

/-- The block generator source differs from the logical source only in its unused rows field. -/
theorem firstBatch_block_generator (pairs : List (ℕ × Fp2 × Fp2)) :
    (generatorWeights 21 ZkSDRead.gB.a ZkSDRead.gB.uWords ZkSDRead.gB.w2 pairs).getD [] =
      (generatorWeights 21 jBlockSrcShp jBlockSrcShp.maskWords jBlockW2Shp pairs).getD [] := by
  rw [← firstBatch_generator_rows ZkSDRead.gB.a ZkSDRead.gB.w2
    (ZkSDRead.gB.a.rows+ZkSDRead.gB.h.rows) 21 ZkSDRead.gB.uWords pairs]
  rfl

/-- Original first joint batch: its COMPLETE weight words are the CURRENT W2 parameter matrix.
Every input is a lower native producer fact; actual accepted-call consumers discharge them. -/
theorem firstBatch_joint_param (d : AstParams.JointTowerDraws) (terms : List WTerm) (coeff pt : List Fp2)
    (eps : Fp2) (r : Fp2 × Fp2 × List (ℕ × Fp2 × Fp2) × Tr)
    (hinit : ProverTower.initialWeights jJointSrcShp terms = some coeff)
    (ht : ∀ t ∈ terms, t.2.2.2.2.Canon)
    (hpt : pt = idealExtWords (fun i : Fin ZK60.J.sourceRung.foldRounds => d.first.rho i.val))
    (hcf : pt.foldl shrink (padded jJointSrcShp coeff) = idealExtWords (AstParams.astJointRung d).P.cf)
    (heps : eps = ofK shdP_U shdP_hbij d.first.eps) (hr : firstBatchJointWordsOk d r) :
    (jntMakeB2 OutWire.shield3bOutJointGeo terms pt eps r).weights =
      idealExtWords (fun j : Fin (jJointW2Shp.rows*jJointW2Shp.width) =>
        (AstParams.jointW2 d).P.w (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2) := by
  have hp := (ZkSDXW3.zkdxw_joint_all d).1
  dsimp only at hp
  rw [firstBatch_joint_native,hr.2,hr.1]
  change firstW jJointSrcShp ((generatorWeights 21 jJointSrcShp jJointSrcShp.maskWords jJointW2Shp _).getD [])
    terms (ofK shdP_U shdP_hbij d.first.sig) eps pt = _
  generalize hg : (generatorWeights 21 jJointSrcShp jJointSrcShp.maskWords jJointW2Shp
    (List.ofFn (fun i : Fin ZK60.J.sourceRung.checks =>
      ((d.first.s i).val,ofK shdP_U shdP_hbij (d.first.al i),ofK shdP_U shdP_hbij (d.first.be i))))).getD [] = gen at hp ⊢
  have hl : pt.length = jJointSrcShp.rowVars := by rw [hpt,ZkSDXW1.zkdxw_ideal_length]; rfl
  have hc : ∀ x ∈ pt, x.Canon := by rw [hpt]; exact ZkSDXW1.zkdxw_ideal_canon _
  have hm : jJointSrcShp.width+jJointSrcShp.pads+(1+2*pt.length) ≤ gen.length := by
    rw [hl,hp.2.1]
    decide +kernel
  rw [firstBatch_sparse_dense jJointSrcShp terms coeff hinit ht gen pt _ eps hp.2.2.1 hl hc
    (by decide +kernel) hm (ofK_canon _ _ _),hcf,hpt,heps]
  exact hp.2.2.2.2.2

/-- Original first block batch: the SAME complete weight-word identity at the CURRENT block W2 matrix. -/
theorem firstBatch_block_param (d : AstParams.BlkTowerDraws) (terms : List WTerm) (coeff pt : List Fp2)
    (eps : Fp2) (r : Fp2 × Fp2 × List (ℕ × Fp2 × Fp2) × Tr)
    (hinit : ProverTower.initialWeights jBlockSrcShp terms = some coeff)
    (ht : ∀ t ∈ terms, t.2.2.2.2.Canon)
    (hpt : pt = idealExtWords (fun i : Fin firstRungV2.foldRounds => d.first.rho i.val))
    (hcf : pt.foldl shrink (padded jBlockSrcShp coeff) = idealExtWords (AstParams.astBlkRung d).P.cf)
    (heps : eps = ofK shdP_U shdP_hbij d.first.eps) (hr : firstBatchBlockWordsOk d r) :
    (B1TowerBlk.blkMakeB2 ZkSDRead.gB terms pt eps r).weights =
      idealExtWords (fun j : Fin (jBlockW2Shp.rows*jBlockW2Shp.width) =>
        (AstParams.blkW2 d).P.w (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2) := by
  have hp := (ZkSDXW3.zkdxw_blk_all d).1
  dsimp only at hp
  rw [firstBatch_block_native,firstBatch_block_generator,hr.2,hr.1]
  change firstW jBlockSrcShp ((generatorWeights 21 jBlockSrcShp jBlockSrcShp.maskWords jBlockW2Shp _).getD [])
    terms (ofK shdP_U shdP_hbij d.first.sig) eps pt = _
  generalize hg : (generatorWeights 21 jBlockSrcShp jBlockSrcShp.maskWords jBlockW2Shp
    (List.ofFn (fun i : Fin firstRungV2.checks =>
      ((d.first.s i).val,ofK shdP_U shdP_hbij (d.first.al i),ofK shdP_U shdP_hbij (d.first.be i))))).getD [] = gen at hp ⊢
  have hl : pt.length = jBlockSrcShp.rowVars := by rw [hpt,ZkSDXW1.zkdxw_ideal_length]; rfl
  have hc : ∀ x ∈ pt, x.Canon := by rw [hpt]; exact ZkSDXW1.zkdxw_ideal_canon _
  have hm : jBlockSrcShp.width+jBlockSrcShp.pads+(1+2*pt.length) ≤ gen.length := by
    rw [hl,hp.2.1]
    decide +kernel
  rw [firstBatch_sparse_dense jBlockSrcShp terms coeff hinit ht gen pt _ eps hp.2.2.1 hl hc
    (by decide +kernel) hm (ofK_canon _ _ _),hcf,hpt,heps]
  exact hp.2.2.2.2.2


/-- Original one-generator output retains its exact position, even at the zero public answers. -/
theorem firstBatch_fixture_pos (g : ℕ) :
    ((B1TowerOps.drawsFixedProg (2^20) le_rfl .jointOpen 1 ⟨zeroDig,0,none⟩
      (ascii "b6b-w2-bat-weights") (by decide +kernel) Fp2.zero [(g,Fp2.zero,Fp2.zero)]).res
        (fun _ => zeroDig) (fun _ => zeroDig) 0).2.2.1 =
      [(g,challengeFp2Of zeroDig,challengeFp2Of zeroDig)] := by
  exact (firstBatch_draws_public le_rfl .jointOpen 1 _ _ _ Fp2.zero [(g,Fp2.zero,Fp2.zero)]
    (fun _ => g) rfl (fun _ => zeroDig) (fun _ => zeroDig) 0).2

/-- The original draw block cannot silently replace the retained generator position. -/
theorem firstBatch_failure :
    ((B1TowerOps.drawsFixedProg (2^20) le_rfl .jointOpen 1 ⟨zeroDig,0,none⟩
      (ascii "b6b-w2-bat-weights") (by decide +kernel) Fp2.zero [(6,Fp2.zero,Fp2.zero)]).res
        (fun _ => zeroDig) (fun _ => zeroDig) 0).2.2.1 ≠
      [(5,challengeFp2Of zeroDig,challengeFp2Of zeroDig)] := by
  rw [firstBatch_fixture_pos]
  intro h
  have hp := congrArg (fun ps : List (ℕ × Fp2 × Fp2) => ps.map Prod.fst) h
  exact absurd hp (by decide +kernel)

open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2Asm (goodAt)
open ZK60.Lib.SegmentRun.JHonest.AdmTokSJ
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2Inst (jDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSNVAcc (admX admDom admSh)

/-- The original accepted joint index stage and every original block prefix preserve all public draw words.
This is an index/draw component witness; actual batch-weight inputs are discharged by its consumers. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := JAdmInput admRunS
  premises x := x.1 = admTokS
  honestAccepts x := (∀ (dBase : ShieldSample.Draws) (rJ : JJointFirstRung) (tJ : JJointTailChain)
    (rB : Fin ZK60.J.blocks → JBlkFirstRung) (tB : Fin ZK60.J.blocks → JBlkTailChain)
    (B : BPartA (Hdr:=Unit) (PB:=Dig) (Θ:=Unit) (2^20) le_rfl admRunS admRunS_shieldU1
      admRunS_weightsValid admRunS_inValid admRunS_outValid (jDeployedConfigS admRunS) dBase rJ tJ rB tB)
    (W : Unit), ∃ v : Fin (B.FM W).k → Dig,
      goodAt B admDom admSh ⟨x⟩ W v ∧
      ∀ vd (y : AdmissibleFor admRunS vd) (cs : JFullSaltedCoins rJ tJ rB tB), ∃ e : SolB1DGlobalParts.Ends,
        SolB1DGlobalParts.EndsOk le_rfl admRunS admRunS_shieldU1 admRunS_weightsValid admRunS_inValid admRunS_outValid
          (jDeployedConfigS admRunS) admDom admSh dBase (SolB1DGlobalParts.asAdm y) cs
          (fun _ => zeroDig) (extend (vJ B W v)) e ∧
        (∀ (st : RoundState) (odW2 : OracleData),
          firstBatchJointWordsOk ((towSideAt B admDom admSh ⟨x⟩).jdOf W v)
            ((B1TowerJnt.jointTowerIdxDrawProg (2^20) le_rfl OutWire.shield3bOutJointGeo
              e.stages.block.1.owner.sourceSeal.source st odW2).res (fun _ => zeroDig) (extend (vJ B W v))
              (ZkSDRead.jointFirstFold ZkSDRead.jointBase+2*ZkSDRead.gJ.rowVars+B1TowerSuffix.treePtLen (.inr .jointW2))).2) ∧
        (∀ (k : Fin ZK60.J.blocks) (C : NativeConfig) (before : WireRun.RunState Committed) (base : ℕ)
          (aTerms hTerms : List (List TermJ)) (st : RoundState) (odW2 : OracleData),
          let s := dSampleStatic admRunS admRunS_shieldU1 admRunS_weightsValid admRunS_inValid admRunS_outValid
            (jDeployedConfigS admRunS) dBase (SolB1DGlobalParts.asAdm y) cs
          let am := (B1StageProg.jBlkCommitAMProg (2^20) le_rfl cs (.inr (.blkA k))
            (.inl (.segM (ZkSD2BlkG.blkSeg k))) C s k before).res (fun _ => zeroDig) (extend (vJ B W v)) base
          let hh := (B1StageProg.jBlkDrawHProg (2^20) le_rfl cs (.inr (.blkH k)) s k am.2.1.root am.2.2.getRoot am.1).res
            (fun _ => zeroDig) (extend (vJ B W v))
            (base+B1StageProg.jBlkCommitAMLen (.inr (.blkA k)) (.inl (.segM (ZkSD2BlkG.blkSeg k))))
          firstBatchBlockWordsOk (ZkSDRead.blkDrawsAt k (extend (vJ B W v)) (ZkSDRead.blkBase k) aTerms hTerms)
            ((B1TowerBlk.blockTowerIdxDrawProg (2^20) le_rfl ZkSDRead.gB ⟨B1StageProg.blkSrcA (s.middle k),am.2.1⟩
              ⟨B1StageProg.blkSrcH (s.middle k) hh.1,hh.2.1⟩ st odW2).res (fun _ => zeroDig) (extend (vJ B W v))
              (ZkSDRead.blkFirstFold (ZkSDRead.blkBase k)+2*ZkSDRead.gB.k+B1TowerSuffix.treePtLen (.inr (.blkW2 k)))).2)) ∧
    ((B1TowerOps.drawsFixedProg (2^20) le_rfl .jointOpen 1 ⟨zeroDig,0,none⟩
      (ascii "b6b-w2-bat-weights") (by decide +kernel) Fp2.zero [(6,Fp2.zero,Fp2.zero)]).res
        (fun _ => zeroDig) (fun _ => zeroDig) 0).2.2.1 ≠
      [(5,challengeFp2Of zeroDig,challengeFp2Of zeroDig)]

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := by
  refine ⟨admX,rfl,?_,firstBatch_failure⟩
  intro dBase rJ tJ rB tB B W
  obtain ⟨v,ha,_⟩ := ZkSNVGood.exists_goodBranches_adm dBase rJ tJ rB tB B ⟨admX⟩ W
  refine ⟨v,ha,?_⟩
  intro vd y cs
  have hok := (B1ShapeIndep.jAccepts_iff _ le_rfl admRunS admRunS_shieldU1 admRunS_weightsValid
    admRunS_inValid admRunS_outValid (jDeployedConfigS admRunS) admDom admSh dBase ⟨admX⟩
    (SolB1DGlobalParts.asAdm y) cs (fun _ => zeroDig) (vJ B W v)).mp ha
  obtain ⟨e,he⟩ := SolB1DGlobalParts.accepted_ends le_rfl admRunS admRunS_shieldU1 admRunS_weightsValid
    admRunS_inValid admRunS_outValid (jDeployedConfigS admRunS) admDom admSh dBase (SolB1DGlobalParts.asAdm y) cs
    (fun _ => zeroDig) (extend (vJ B W v)) hok
  refine ⟨e,he,?_,?_⟩
  · intro st odW2
    exact firstBatch_joint_draws_at B admDom admSh W v vd y cs ⟨admX⟩ e he st odW2
  · intro k C before base aTerms hTerms st odW2
    exact firstBatch_block_draws_prefix cs k C _ before base aTerms hTerms st odW2 _ _

/-- The same original generator-position control is included in the component specification. -/
theorem nonVacuity_discriminates :
    ((B1TowerOps.drawsFixedProg (2^20) le_rfl .jointOpen 1 ⟨zeroDig,0,none⟩
      (ascii "b6b-w2-bat-weights") (by decide +kernel) Fp2.zero [(6,Fp2.zero,Fp2.zero)]).res
        (fun _ => zeroDig) (fun _ => zeroDig) 0).2.2.1 ≠
      [(5,challengeFp2Of zeroDig,challengeFp2Of zeroDig)] := firstBatch_failure

end ZK60.Lib.SegmentRun.JPrivacy.SolB1DFirstBatch
