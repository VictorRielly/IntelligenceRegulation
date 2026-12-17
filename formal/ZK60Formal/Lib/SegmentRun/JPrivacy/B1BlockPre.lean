/-
Route (b1), D110, item 2c, step 3 (part 2): the block tower prover's re-asked parts.

The block prover (`QLTowerB.produceBlockTowerOC`) re-asks four computations: its first-rung replay
(`QLFirst.firstBlockReplayOC`, on its own fold, absorb and positions and on the A and H trees the block stage committed),
its first-rung encoder (`QLFirstW.firstEncodeOC`: the frontier packs expand the A and H commitments' leaves and nodes),
and, inside the verifier re-run, its own bind and context blocks. Here:

* `jcFoldRoundsOC_coeff` (the rounds' log and transcript do not read the coefficient list), `chFp2_draw_queries`,
  `chFp2_of_draw` (the replay's `ε` asks the prover's draw);
* `blockStartOC_queries`, `blockStartOC_some` (the fold's prefix: `firstT0`, the start absorbs, `ε`);
* `encSide`, `packSide_reaskOk`, **`firstEncodeOC_reaskOk`** (on honest openings the encoder re-asks `expPs` of the A
  tree then of the H tree: the decode's list, `B1PackWire.decode_reaskOk_enc`);
* `blockCols_some`, `zip_map_pos` (the stored old columns are honest openings at the drawn positions);
* `blockList`, **`blockReplay_reaskOk`** (the replay re-asks the prover's fold block, its absorb-and-positions block and
  the A and H trees' columns);
* `reaskOk_fresh_block` (a block asked fresh is re-asked by its positions);
* **`honest_towerVerifyT_path`** (`B1TOCBlock.honest_towerVerifyT` with the chain's second and third parts needed only
  on the path the verifier takes).

Fixture: a two-entry block asked at positions `1, 2` is re-asked by them; failure control: not by `0, 1`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.B1BlockTail
import ZK60Formal.Lib.SegmentRun.JPrivacy.B1TOCBlock

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000

namespace ZK60.Lib.SegmentRun.JPrivacy.B1BlockPre

open ZK60 ZK60.Exec
open ZK60.J.Run
open ZK60.B6b.TowerExec
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.ProverTower (Committed)
open ZK60.Lib.SegmentRun.JPrivacy.QLBase (obind obind_run obind_queries queries_ret)
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (LeafOC)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule)
open ZK60.Lib.SegmentRun.JPrivacy.QLCommit (treeOC)
open ZK60.Lib.SegmentRun.JPrivacy.QLAuth (replayOC verifyBaseOC)
open ZK60.Lib.SegmentRun.JPrivacy.QLFront (expandOCR packOCR)
open ZK60.Lib.SegmentRun.JPrivacy.QLFirst (firstBlockReplayOC)
open ZK60.Lib.SegmentRun.JPrivacy.QLFirstW (firstEncodeOC firstDecodeOC)
open ZK60.Lib.SegmentRun.JPrivacy.QLTowerB (blockStartOC blockCols)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermPrim
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermReplay
open ZK60.Lib.SegmentRun.JRunSoundClosure.SlotRep (jcAbOC jcSqOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.First (jcFirstT0OC jcFirstStartOps jcChFp2OC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Base (jcDecTowerOC)
open ZK60.Lib.SegmentRun.JPrivacy.B1Tagged
open ZK60.Lib.SegmentRun.JPrivacy.B1Tagged.TOC
open ZK60.Lib.SegmentRun.JPrivacy.B1TOCCommit (leafF)
open ZK60.Lib.SegmentRun.JPrivacy.B1TOCAuth (b1QBInhabited)
open ZK60.Lib.SegmentRun.JPrivacy.B1TOCCols (OpenOk opening_colOk)
open ZK60.Lib.SegmentRun.JPrivacy.B1TOCBase (ListOk listOk_append listOk_range reaskOk_of_prefix)
open ZK60.Lib.SegmentRun.JPrivacy.B1TOCChain (laterChainT honest_laterChainT)
open ZK60.Lib.SegmentRun.JPrivacy.B1TOCBlock (oldColsPs fbFold fbAb fbS fbPQ firstBlockReplayOC_reaskOk towerVerifyT
  honest_pbindT)
open ZK60.Lib.SegmentRun.JPrivacy.B1Front (reaskOk_bind_or reaskOk_bind_nil hcW expPs expandOCR_reaskOk
  expandOCR_len)
open ZK60.Lib.SegmentRun.JPrivacy.B1Pack (packCandidate_hcW limit_of_packCandidate)
open ZK60.Lib.SegmentRun.JPrivacy.B1PackWire (flatMap_records canon_of_wellSized sizes_of_wellSized)
open ZK60.Lib.SegmentRun.JPrivacy.B1Later (b1_getElem?_off b1_getElem?_pre)
open private vget from ZK60Formal.Lib.SegmentRun.JHonest.ProverCommit
open private packCandidate from ZK60Formal.Lib.SegmentRun.JHonest.RetainedFrontier
open private geometry plainRecord wellSized from ZK60Formal.Lib.SegmentRun.JHonest.BlockFirstWire

/-! ## 1. Transcript facts -/

section Tr

variable {L : ℕ}

/-- **The rounds' log and transcript do not read the coefficient list.** -/
theorem jcFoldRoundsOC_coeff (G : QB L → Dig) : ∀ (ms : List (Fp2 × Fp2)) (pt : List Fp2) (tgt : Fp2) (t : Tr)
    (c c' : List Fp2),
    OC.queries G (jcFoldRoundsOC (L := L) ms pt tgt t c) = OC.queries G (jcFoldRoundsOC (L := L) ms pt tgt t c') ∧
      ((jcFoldRoundsOC (L := L) ms pt tgt t c).run G).map (fun r => (r.1, r.2.1, r.2.2.1)) =
        ((jcFoldRoundsOC (L := L) ms pt tgt t c').run G).map (fun r => (r.1, r.2.1, r.2.2.1))
  | [], _, _, _, _, _ => ⟨rfl, rfl⟩
  | m :: ms, pt, tgt, t, c, c' => by
    rw [jcFoldRoundsOC, jcFoldRoundsOC, OC.queries_bind, OC.queries_bind, OC.run_bind, OC.run_bind]
    cases (jcAdvanceOC (L := L) m tgt t).run G with
    | none => exact ⟨rfl, rfl⟩
    | some r =>
      obtain ⟨x, tgt', t'⟩ := r
      obtain ⟨h1, h2⟩ := jcFoldRoundsOC_coeff G ms (pt ++ [x]) tgt' t' (shrink c x) (shrink c' x)
      exact ⟨congrArg (OC.queries G (jcAdvanceOC (L := L) m tgt t) ++ ·) h1, h2⟩

/-- The replay's `ε` asks the prover's draw. -/
theorem chFp2_draw_queries (G : QB L → Dig) (t : Tr) (z : Bool) :
    OC.queries G (jcChFp2OC (L := L) t) = OC.queries G (jcDrawFieldOC (L := L) t z) := by
  unfold jcChFp2OC jcDrawFieldOC
  rw [OC.queries_bind, OC.queries_bind, queries_ret, queries_ret]

theorem chFp2_of_draw (G : QB L → Dig) (t : Tr) (z : Bool) (e : Fp2 × Tr)
    (h : (jcDrawFieldOC (L := L) t z).run G = some e) : (jcChFp2OC (L := L) t).run G = e := by
  unfold jcChFp2OC
  unfold jcDrawFieldOC at h
  rw [OC.run_bind] at h ⊢
  by_cases hz : (!z && (challengeFp2Of ((jcSqOC (L := L) t).run G).1).isZero) = true
  · rw [if_pos hz] at h
    exact absurd h (by simp [OC.run])
  · rw [if_neg hz] at h
    exact Option.some.inj h

/-- The fold's prefix asks `firstT0`, the start absorbs, then `ε`. -/
theorem blockStartOC_queries (G0 : QB L → Dig) (kOpen : Dig) (G : FirstGeo) (anchor ar hr : Dig) (target : Fp2)
    (z : Bool) (sum : Fp2) :
    OC.queries G0 (blockStartOC (L := L) kOpen G anchor ar hr target z sum) =
      OC.queries G0 (jcFirstT0OC (L := L) kOpen G anchor) ++
        (OC.queries G0 (jOpsOC (L := L) ((jcFirstT0OC (L := L) kOpen G anchor).run G0)
            (jcFirstStartOps G ar hr target sum)) ++
          OC.queries G0 (jcDrawFieldOC (L := L) ((jOpsOC (L := L) ((jcFirstT0OC (L := L) kOpen G anchor).run G0)
            (jcFirstStartOps G ar hr target sum)).run G0) z)) := by
  unfold blockStartOC
  rw [OC.queries_bind, OC.queries_bind, obind_queries]
  cases (jcDrawFieldOC (L := L) ((jOpsOC (L := L) ((jcFirstT0OC (L := L) kOpen G anchor).run G0)
      (jcFirstStartOps G ar hr target sum)).run G0) z).run G0 with
  | none => simp only [List.append_nil]
  | some r => simp only [queries_ret, List.append_nil]

/-- The fold's prefix on success: `ε` drawn after the start absorbs, the target `sum + ε·target`. -/
theorem blockStartOC_some (G0 : QB L → Dig) (kOpen : Dig) (G : FirstGeo) (anchor ar hr : Dig) (target : Fp2)
    (z : Bool) (sum : Fp2) (r0 : Fp2 × Fp2 × Tr)
    (h : (blockStartOC (L := L) kOpen G anchor ar hr target z sum).run G0 = some r0) :
    ∃ eps tr, (jcDrawFieldOC (L := L) ((jOpsOC (L := L) ((jcFirstT0OC (L := L) kOpen G anchor).run G0)
        (jcFirstStartOps G ar hr target sum)).run G0) z).run G0 = some (eps, tr) ∧
      r0 = (eps, sum.add (eps.mul target), tr) := by
  unfold blockStartOC at h
  rw [OC.run_bind, OC.run_bind, obind_run] at h
  cases hd : (jcDrawFieldOC (L := L) ((jOpsOC (L := L) ((jcFirstT0OC (L := L) kOpen G anchor).run G0)
      (jcFirstStartOps G ar hr target sum)).run G0) z).run G0 with
  | none =>
    rw [hd] at h
    exact absurd h (by simp)
  | some r =>
    rw [hd, Option.bind_some] at h
    by_cases hc : canon r.1 = true
    · rw [if_pos hc] at h
      exact ⟨r.1, r.2, rfl, (Option.some.inj h).symm⟩
    · rw [if_neg hc] at h
      exact absurd h (by simp [OC.run])

end Tr

/-! ## 2. The encoder re-asks the A and H commitments -/

section Enc

variable {lr : LeafRule} {L : ℕ} (lo : LeafOC lr L)

/-- One side of the encoder: the frontier pack of the side's opened columns, as an `Option`. -/
abbrev encSide (tag : MTag) (s : Shp) (root : Dig) (cs : List OldCol) (side : OldCol → Col) :
    OC (QB L) Dig (Option (List UInt8)) :=
  (packOCR lo tag (geometry s) root (cs.flatMap fun o => plainRecord o.pos (side o))).bind fun r => .ret r.toOption

/-- **One side of the encoder re-asks its tree's leaves and nodes** on honest openings; its log is no longer than the
list, and exactly as long when it succeeds. -/
theorem packSide_reaskOk (G : QB L → Dig) (tag : MTag) (s : Shp) (enc : List (Array Fp)) (salts : ℕ → Dig) (c : ℕ)
    (hc : ∀ i < s.domain, (OC.queries G (leafF lo tag enc salts i)).length = c) (h64 : 64 ≤ L)
    (off : ℕ) (log : List (QB L))
    (hlog : ∀ x q, (OC.queries G (treeOC lo tag s enc salts))[x]? = some q → log[off + x]? = some q)
    (hrows : enc.length = s.lanes) (root : Dig) (cs : List OldCol) (side : OldCol → Col) (hlen : cs.length = s.checks)
    (hok : ∀ o ∈ cs, OpenOk enc salts s ((treeOC lo tag s enc salts).run G) o.pos (side o))
    (hws : ∀ o ∈ cs, wellSized s o.pos (side o) = true) :
    ReaskOk G (expPs c s.domain off ((treeOC lo tag s enc salts).run G) (cs.map (·.pos)) s.codeLog)
        (encSide lo tag s root cs side) log ∧
      (OC.queries G (encSide lo tag s root cs side)).length ≤
        (expPs c s.domain off ((treeOC lo tag s enc salts).run G) (cs.map (·.pos)) s.codeLog).length ∧
      ∀ y, (encSide lo tag s root cs side).run G = some y → (OC.queries G (encSide lo tag s root cs side)).length =
        (expPs c s.domain off ((treeOC lo tag s enc salts).run G) (cs.map (·.pos)) s.codeLog).length := by
  set lv := (treeOC lo tag s enc salts).run G with hlv
  have hB : ∀ i ∈ cs.map (·.pos), i < s.domain := fun i hi => by
    obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hi
    exact (hok o ho).1
  have hcan : ∀ i ∈ cs.map (·.pos), ∀ row ∈ enc, (vget row i).Canon := fun i hi row hrow => by
    obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hi
    exact canon_of_wellSized enc salts s lv o.pos (side o) (hok o ho) (hws o ho) row hrow
  have hl : (cs.map (·.pos)).length = s.checks := by rw [List.length_map]; exact hlen
  have hR := expandOCR_reaskOk lo G tag s enc salts c hc h64 off log hlog (geometry s) rfl hrows (cs.map (·.pos)) hl
    hB hcan root
  have hL := expandOCR_len lo G tag s enc salts c hc h64 off log hlog (geometry s) rfl hrows (cs.map (·.pos)) hl
    hB hcan root
  unfold encSide packOCR
  cases hpc : packCandidate (geometry s) (cs.flatMap fun o => plainRecord o.pos (side o)) with
  | error e =>
    refine ⟨reaskOk_of_queries_nil G _ _ log rfl, Nat.zero_le _, fun y hy => ?_⟩
    exact absurd hy (by simp [OC.run_bind, OC.run, Except.toOption])
  | ok compact =>
    obtain ⟨lim, hlim⟩ := limit_of_packCandidate _ _ _ hpc
    have hlim' : ZK60.Lib.SegmentRun.JHonest.OutWire.jOutColumnsLimit s.checks s.lanes s.codeLog = .ok lim := hlim
    have hw := packCandidate_hcW enc salts s lv lim hlim' hrows (cs.map fun o => (o.pos, side o))
      (by rw [List.length_map]; exact hlen) fun x hx => by
        obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hx
        exact ⟨hok o ho, sizes_of_wellSized _ _ _ (hws o ho)⟩
    have hps : (cs.map fun o => (o.pos, side o)).map Prod.fst = cs.map (·.pos) := by rw [List.map_map]; rfl
    rw [← flatMap_records, hps, hpc] at hw
    cases hw
    dsimp only
    refine ⟨reaskOk_bind_nil G _ _ _ log (reaskOk_bind_nil G _ _ _ log hR rfl) rfl, ?_, fun y hy => ?_⟩
    · rw [OC.queries_bind, OC.queries_bind, queries_ret, queries_ret, List.append_nil, List.append_nil]
      exact hL.1
    · rw [OC.queries_bind, OC.queries_bind, queries_ret, queries_ret, List.append_nil, List.append_nil]
      rw [OC.run_bind, OC.run_bind] at hy
      cases hx : (expandOCR lo tag (geometry s) root (hcW (geometry s) (cs.map (·.pos)) enc salts lv)).run G with
      | error e =>
        rw [hx] at hy
        exact absurd hy (by simp [OC.run, Except.toOption])
      | ok z => exact hL.2 z hx

/-- **The encoder re-asks the A tree's leaves and nodes, then the H tree's** (the same list as the verifier re-run's
decode), on every oracle, when the opened columns are honest openings. -/
theorem firstEncodeOC_reaskOk (G : QB L → Dig) (tags : Role → MTag) (Gf : FirstGeo) (aRoot hRoot : Dig)
    (p : FirstRungP) (encA encH : List (Array Fp)) (saltsA saltsH : ℕ → Dig) (c : ℕ)
    (hcA : ∀ i < Gf.a.domain, (OC.queries G (leafF lo (tags Gf.a.role) encA saltsA i)).length = c)
    (hcH : ∀ i < Gf.h.domain, (OC.queries G (leafF lo (tags Gf.h.role) encH saltsH i)).length = c) (h64 : 64 ≤ L)
    (offA offH : ℕ) (log : List (QB L))
    (hlogA : ∀ x q, (OC.queries G (treeOC lo (tags Gf.a.role) Gf.a encA saltsA))[x]? = some q →
      log[offA + x]? = some q)
    (hlogH : ∀ x q, (OC.queries G (treeOC lo (tags Gf.h.role) Gf.h encH saltsH))[x]? = some q →
      log[offH + x]? = some q)
    (hrA : encA.length = Gf.a.lanes) (hrH : encH.length = Gf.h.lanes)
    (hok : ∀ o ∈ p.cols,
      OpenOk encA saltsA Gf.a ((treeOC lo (tags Gf.a.role) Gf.a encA saltsA).run G) o.pos o.a ∧
        OpenOk encH saltsH Gf.h ((treeOC lo (tags Gf.h.role) Gf.h encH saltsH).run G) o.pos o.h) :
    ReaskOk G (expPs c Gf.a.domain offA ((treeOC lo (tags Gf.a.role) Gf.a encA saltsA).run G) (p.cols.map (·.pos))
          Gf.a.codeLog ++
        expPs c Gf.h.domain offH ((treeOC lo (tags Gf.h.role) Gf.h encH saltsH).run G) (p.cols.map (·.pos))
          Gf.h.codeLog)
      (firstEncodeOC lo tags Gf aRoot hRoot p) log := by
  unfold firstEncodeOC
  by_cases g1 : Gf.a.checks = Gf.h.checks ∧ p.cols.length = Gf.a.checks ∧ p.fold.rounds.length = Gf.k
  swap
  · rw [jcOGuard_neg _ g1]
    exact reaskOk_of_queries_nil G _ _ log rfl
  rw [jcOGuard_pos _ g1]
  by_cases g2 : (canon p.fold.maskSum && p.fold.rounds.all (fun (a,b) => canon a && canon b)) = true
  swap
  · rw [jcOGuard_neg _ g2]
    exact reaskOk_of_queries_nil G _ _ log rfl
  rw [jcOGuard_pos _ g2]
  by_cases g3 : (p.cols.all (fun o => wellSized Gf.a o.pos o.a && wellSized Gf.h o.pos o.h)) = true
  swap
  · rw [jcOGuard_neg _ g3]
    exact reaskOk_of_queries_nil G _ _ log rfl
  rw [jcOGuard_pos _ g3]
  rw [List.all_eq_true] at g3
  have hws : ∀ o ∈ p.cols, wellSized Gf.a o.pos o.a = true ∧ wellSized Gf.h o.pos o.h = true := fun o ho =>
    Bool.and_eq_true _ _ ▸ g3 o ho
  obtain ⟨hA, hAl, hAe⟩ := packSide_reaskOk lo G (tags Gf.a.role) Gf.a encA saltsA c hcA h64 offA log hlogA hrA aRoot
    p.cols OldCol.a g1.2.1 (fun o ho => (hok o ho).1) (fun o ho => (hws o ho).1)
  obtain ⟨hH, -, -⟩ := packSide_reaskOk lo G (tags Gf.h.role) Gf.h encH saltsH c hcH h64 offH log hlogH hrH hRoot
    p.cols OldCol.h (g1.2.1.trans g1.1) (fun o ho => (hok o ho).2) (fun o ho => (hws o ho).2)
  unfold jcOBind
  refine reaskOk_bind_or G _ _ _ _ log hA ?_
  cases hx : (encSide lo (tags Gf.a.role) Gf.a aRoot p.cols OldCol.a).run G with
  | none => exact Or.inr ⟨hAl, rfl⟩
  | some a =>
    refine Or.inl ⟨hAe a hx, reaskOk_bind_nil G _ _ _ log hH ?_⟩
    cases (encSide lo (tags Gf.h.role) Gf.h hRoot p.cols OldCol.h).run G with
    | none => rfl
    | some hh =>
      dsimp only
      unfold jcOGuard
      split_ifs <;> rfl

end Enc

/-! ## 3. The stored old columns -/

section Cols

/-- **The stored old columns**: at the drawn positions, honest openings of the stored A and H trees. -/
theorem blockCols_some (a h : Committed) : ∀ (ps : List ℕ) (cols : List OldCol), blockCols a h ps = some cols →
    cols.map (·.pos) = ps ∧ ∀ o ∈ cols,
      OpenOk a.oracle.rows a.oracle.salts a.oracle.shape a.oracle.tree o.pos o.a ∧
        OpenOk h.oracle.rows h.oracle.salts h.oracle.shape h.oracle.tree o.pos o.h
  | [], cols, hc => by
    unfold blockCols at hc
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hc
    subst hc
    exact ⟨rfl, by simp⟩
  | p :: ps, cols, hc => by
    unfold blockCols at hc
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hc
    obtain ⟨o, ⟨ac, hac, hc', hhc, rfl⟩, os, hos, rfl⟩ := hc
    obtain ⟨h1, h2⟩ := blockCols_some a h ps os (by unfold blockCols; exact hos)
    refine ⟨by rw [List.map_cons, h1], fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨opening_colOk a.oracle p ac hac, opening_colOk h.oracle p hc' hhc⟩
    · exact h2 x hx

theorem zip_map_pos : ∀ (cols : List OldCol), ∀ x ∈ List.zip (cols.map (·.pos)) cols, x.1 = x.2.pos ∧ x.2 ∈ cols
  | [] => by simp
  | o :: os => by
    intro x hx
    rw [List.map_cons, List.zip_cons_cons, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact ⟨rfl, List.mem_cons_self⟩
    · obtain ⟨h1, h2⟩ := zip_map_pos os x hx
      exact ⟨h1, List.mem_cons_of_mem _ h2⟩

end Cols

/-! ## 4. The first-rung replay at the prover's blocks -/

section Replay

variable {lr : LeafRule} {L : ℕ} (lo : LeafOC lr L)

/-- **The block replay's list**: the fold block `m2, …, m3 - 1`, the absorb-and-positions block `m4, …, m6 - 1`, then
the old columns at the A tree (offset `offA`) and the H tree (offset `offH`). -/
def blockList (cL : ℕ) (G : FirstGeo) (offA offH : ℕ) (lvA lvH : List (Array Dig)) (m2 m3 m4 m6 : ℕ)
    (pos : List ℕ) (cols : List OldCol) : List ℕ :=
  ((List.range (m3 - m2)).map (m2 + ·) ++ (List.range (m6 - m4)).map (m4 + ·)) ++
    oldColsPs cL G offA offH lvA lvH (List.zip pos cols)

/-- **The replay's list fits** when the prover's fold block (the prefix and the rounds), the W2 commitment and the
absorb-and-positions block follow the log in that order and every old column is an honest opening. -/
theorem blockReplay_reaskOk (Gr : QB L → Dig) (tags : Role → MTag) (G : FirstGeo) (C : BlockCfg) (claims : BlockSrc)
    (anchor : Dig) (ws : List Fp2) (aRoot hRoot : Dig) (p : FirstRungP) (tgt : Fp2) (ts : List WTerm)
    (hcb : claimBatch G.k G.a.width C.allowZero [(0, claims.a), (G.a.rows, claims.h)] ws = some (tgt, ts))
    (eps : Fp2) (tr : Tr)
    (hd : (jcDrawFieldOC (L := L) (fbS Gr G C.kOpen anchor aRoot hRoot tgt p) C.allowZero).run Gr = some (eps, tr))
    (r2 : List Fp2 × Fp2 × Tr × List Fp2) (hf : (fbFold (L := L) p tgt (eps, tr)).run Gr = some r2)
    (pos : List ℕ) (tP : Tr)
    (hcI : (jcChIdxOC (L := L) ((fbAb (L := L) p r2).run Gr) G.a.checks G.a.domain).run Gr = some (pos, tP))
    (cL m2 : ℕ) (log rf rW ra ri : List (QB L)) (hc : log.length = m2)
    (hrf : rf = OC.queries Gr (jcFirstT0OC (L := L) C.kOpen G anchor) ++
      (OC.queries Gr (jOpsOC (L := L) ((jcFirstT0OC (L := L) C.kOpen G anchor).run Gr)
          (jcFirstStartOps G aRoot hRoot tgt p.fold.maskSum)) ++
        (OC.queries Gr (jcDrawFieldOC (L := L) (fbS Gr G C.kOpen anchor aRoot hRoot tgt p) C.allowZero) ++
          OC.queries Gr (fbFold (L := L) p tgt (eps, tr)))))
    (hra : ra ++ ri = OC.queries Gr (fbAb (L := L) p r2) ++
      OC.queries Gr (jcChIdxOC (L := L) ((fbAb (L := L) p r2).run Gr) G.a.checks G.a.domain))
    (encA encH : List (Array Fp)) (saltsA saltsH : ℕ → Dig)
    (hcA : ∀ i < G.a.domain, (OC.queries Gr (leafF lo (tags G.a.role) encA saltsA i)).length = cL)
    (hcH : ∀ i < G.h.domain, (OC.queries Gr (leafF lo (tags G.h.role) encH saltsH i)).length = cL) (h64 : 64 ≤ L)
    (offA offH : ℕ)
    (hlogA : ∀ x q, (OC.queries Gr (treeOC lo (tags G.a.role) G.a encA saltsA))[x]? = some q →
      log[offA + x]? = some q)
    (hlogH : ∀ x q, (OC.queries Gr (treeOC lo (tags G.h.role) G.h encH saltsH))[x]? = some q →
      log[offH + x]? = some q)
    (hcols : ∀ x ∈ List.zip pos p.cols,
      OpenOk encA saltsA G.a ((treeOC lo (tags G.a.role) G.a encA saltsA).run Gr) x.1 x.2.a ∧
        OpenOk encH saltsH G.h ((treeOC lo (tags G.h.role) G.h encH saltsH).run Gr) x.1 x.2.h) :
    ReaskOk Gr (blockList cL G offA offH ((treeOC lo (tags G.a.role) G.a encA saltsA).run Gr)
        ((treeOC lo (tags G.h.role) G.h encH saltsH).run Gr) m2 (m2 + rf.length) (m2 + rf.length + rW.length)
        (m2 + rf.length + rW.length + ra.length + ri.length) pos p.cols)
      (firstBlockReplayOC lo tags G C.kOpen C.nttLog C.allowZero claims anchor ws aRoot hRoot p)
      (log ++ rf ++ rW ++ ra ++ ri) := by
  have hfe := chFp2_of_draw Gr _ C.allowZero (eps, tr) hd
  have hf' : (fbFold (L := L) p tgt ((jcChFp2OC (L := L) (fbS Gr G C.kOpen anchor aRoot hRoot tgt p)).run Gr)).run Gr =
      some r2 := by rw [hfe]; exact hf
  have hpq : fbPQ Gr G C.kOpen anchor aRoot hRoot tgt p r2 = rf ++ (ra ++ ri) := by
    rw [hra, hrf]
    unfold fbPQ
    rw [chFp2_draw_queries Gr _ C.allowZero, hfe]
    simp only [List.append_assoc]
  have e1 : m2 + rf.length - m2 = rf.length := by omega
  have e2 : m2 + rf.length + rW.length + ra.length + ri.length - (m2 + rf.length + rW.length) =
      (ra ++ ri).length := by
    rw [List.length_append]
    omega
  unfold blockList
  rw [e1, e2]
  refine firstBlockReplayOC_reaskOk lo Gr tags G C.kOpen C.nttLog C.allowZero claims anchor ws aRoot hRoot p tgt ts hcb
    r2 (pos, tP) hf' hcI _ _ ?_ ?_ encA encH saltsA saltsH cL hcA hcH h64 offA offH ?_ ?_ hcols
  · rw [hpq]
    simp only [List.length_append, List.length_map, List.length_range]
  · rw [hpq]
    refine listOk_append _ _ _ _ _ (by simp) (listOk_range m2 rf _ fun i hi => ?_)
      (listOk_range _ (ra ++ ri) _ fun i hi => ?_)
    · rw [show log ++ rf ++ rW ++ ra ++ ri = log ++ (rf ++ (rW ++ ra ++ ri)) by simp only [List.append_assoc],
        b1_getElem?_off _ _ _ _ hc, b1_getElem?_pre _ _ _ hi]
    · rw [show log ++ rf ++ rW ++ ra ++ ri = (log ++ rf ++ rW) ++ (ra ++ ri) by simp only [List.append_assoc],
        b1_getElem?_off _ _ _ _ (by simp only [List.length_append, hc])]
  · intro x q hx
    have h1 := hlogA x q hx
    rw [show log ++ rf ++ rW ++ ra ++ ri = log ++ (rf ++ rW ++ ra ++ ri) by simp only [List.append_assoc],
      List.getElem?_append_left (List.getElem?_eq_some_iff.mp h1).1]
    exact h1
  · intro x q hx
    have h1 := hlogH x q hx
    rw [show log ++ rf ++ rW ++ ra ++ ri = log ++ (rf ++ rW ++ ra ++ ri) by simp only [List.append_assoc],
      List.getElem?_append_left (List.getElem?_eq_some_iff.mp h1).1]
    exact h1

end Replay

/-! ## 5. Fresh blocks re-asked; the verifier re-run on its path -/

section Verify

/-- **A block asked fresh is re-asked by its positions** at every log extending it. -/
theorem reaskOk_fresh_block {Q D α : Type} [Inhabited Q] (H : Q → D) (A : OC Q D α) (pre logF : List Q) (c : ℕ)
    (hc : pre.length = c) (hpre : pre ++ OC.queries H A <+: logF) :
    ReaskOk H ((List.range (OC.queries H A).length).map (c + ·)) A logF :=
  reaskOk_of_prefix H _ A _ logF (List.prefix_refl _) (listOk_range c _ logF fun i hi => by
    obtain ⟨u, rfl⟩ := hpre
    rw [List.append_assoc, b1_getElem?_off _ _ _ i hc, List.getElem?_append_left hi])

variable {L : ℕ} {lr : LeafRule} (lo : LeafOC lr L)

/-- **The block verifier's twin is honest** when each part's list names the right points on the path the verifier
takes (the chain's second and third parts are needed only after the decode, the bind and the first-rung replay
succeeded). -/
theorem honest_towerVerifyT_path (Gr : QB L → Dig) (tags : Role → MTag) (G : FirstGeo) (C : BlockCfg)
    (src : BlockSrc) (outer : Tr) (aRoot hRoot : Dig) (va vh : List Fp2) (bytes : List UInt8)
    (psD psB psX psF : List ℕ) (ps₁ ps₂ ps₃ : Batch → List ℕ) (log : List (QB L))
    (hD : ReaskOk Gr psD (jcDecTowerOC C.later (firstDecodeOC lo tags G aRoot hRoot) bytes) log)
    (hB : ReaskOk Gr psB (jcBindBlockOC C.kOpen outer aRoot hRoot va vh C.allowZero) log)
    (hX : ∀ r, (jcBindBlockOC C.kOpen outer aRoot hRoot va vh C.allowZero).run Gr = some r →
      ReaskOk Gr psX (jcContextOC C.kOpen C.later r.2.1) log)
    (hF : ∀ d r, (jcDecTowerOC C.later (firstDecodeOC lo tags G aRoot hRoot) bytes).run Gr = some d →
      (jcBindBlockOC C.kOpen outer aRoot hRoot va vh C.allowZero).run Gr = some r →
      ReaskOk Gr psF (firstBlockReplayOC lo tags G C.kOpen C.nttLog C.allowZero src
        ((jcContextOC C.kOpen C.later r.2.1).run Gr) r.2.2 aRoot hRoot d.1) log)
    (h₁ : ∀ d r b2, (jcDecTowerOC C.later (firstDecodeOC lo tags G aRoot hRoot) bytes).run Gr = some d →
      (jcBindBlockOC C.kOpen outer aRoot hRoot va vh C.allowZero).run Gr = some r →
      (firstBlockReplayOC lo tags G C.kOpen C.nttLog C.allowZero src
        ((jcContextOC C.kOpen C.later r.2.1).run Gr) r.2.2 aRoot hRoot d.1).run Gr = some b2 →
      ReaskOk Gr (ps₁ b2) (replayOC lo tags C.nttLog ⟨C.later.w2, C.later.w3⟩ d.1.w2Root b2 d.2.second) log)
    (h₂ : ∀ d r b2 b3, (jcDecTowerOC C.later (firstDecodeOC lo tags G aRoot hRoot) bytes).run Gr = some d →
      (jcBindBlockOC C.kOpen outer aRoot hRoot va vh C.allowZero).run Gr = some r →
      (firstBlockReplayOC lo tags G C.kOpen C.nttLog C.allowZero src
        ((jcContextOC C.kOpen C.later r.2.1).run Gr) r.2.2 aRoot hRoot d.1).run Gr = some b2 →
      (replayOC lo tags C.nttLog ⟨C.later.w2, C.later.w3⟩ d.1.w2Root b2 d.2.second).run Gr = some b3 →
      ReaskOk Gr (ps₂ b3) (replayOC lo tags C.nttLog ⟨C.later.w3, C.later.w4⟩ d.2.second.nextRoot b3 d.2.third) log)
    (h₃ : ∀ d r b2 b3 b4, (jcDecTowerOC C.later (firstDecodeOC lo tags G aRoot hRoot) bytes).run Gr = some d →
      (jcBindBlockOC C.kOpen outer aRoot hRoot va vh C.allowZero).run Gr = some r →
      (firstBlockReplayOC lo tags G C.kOpen C.nttLog C.allowZero src
        ((jcContextOC C.kOpen C.later r.2.1).run Gr) r.2.2 aRoot hRoot d.1).run Gr = some b2 →
      (replayOC lo tags C.nttLog ⟨C.later.w2, C.later.w3⟩ d.1.w2Root b2 d.2.second).run Gr = some b3 →
      (replayOC lo tags C.nttLog ⟨C.later.w3, C.later.w4⟩ d.2.second.nextRoot b3 d.2.third).run Gr = some b4 →
      ReaskOk Gr (ps₃ b4) (verifyBaseOC lo tags C.later.w4 d.2.third.nextRoot b4 d.2.base) log) :
    Honest Gr (towerVerifyT lo tags G C src outer aRoot hRoot va vh bytes psD psB psX psF ps₁ ps₂ ps₃) log := by
  unfold towerVerifyT
  rw [honest_obindT]
  refine ⟨honest_reaskL Gr _ _ log hD, fun d hd => ?_⟩
  rw [run_reaskL] at hd
  rw [honest_obindT]
  refine ⟨honest_reaskL Gr _ _ _ (reaskOk_mono Gr _ _ log _ hB (List.prefix_append _ _)), fun r hr => ?_⟩
  rw [run_reaskL] at hr
  rw [honest_pbindT, run_reaskL]
  have hp2 : log <+: log ++ rlog Gr (reaskL psD (jcDecTowerOC C.later (firstDecodeOC lo tags G aRoot hRoot) bytes))
      ++ rlog Gr (reaskL psB (jcBindBlockOC C.kOpen outer aRoot hRoot va vh C.allowZero)) :=
    (List.prefix_append log _).trans (List.prefix_append _ _)
  refine ⟨honest_reaskL Gr _ _ _ (reaskOk_mono Gr _ _ log _ (hX r hr) hp2), ?_⟩
  rw [honest_obindT]
  have hp3 := hp2.trans (List.prefix_append _
    (rlog Gr (reaskL psX (jcContextOC C.kOpen C.later r.2.1))))
  refine ⟨honest_reaskL Gr _ _ _ (reaskOk_mono Gr _ _ log _ (hF d r hd hr) hp3), fun b2 hb2 => ?_⟩
  rw [run_reaskL] at hb2
  rw [honest_obindT]
  have hp4 := hp3.trans (List.prefix_append _ (rlog Gr (reaskL psF (firstBlockReplayOC lo tags G C.kOpen C.nttLog
    C.allowZero src ((jcContextOC C.kOpen C.later r.2.1).run Gr) r.2.2 aRoot hRoot d.1))))
  refine ⟨honest_laterChainT lo Gr tags C.nttLog C.later d.1.w2Root b2 d.2 (ps₁ b2) ps₂ ps₃ _
    (reaskOk_mono Gr _ _ log _ (h₁ d r b2 hd hr hb2) hp4)
    (fun b3 hb3 => reaskOk_mono Gr _ _ log _ (h₂ d r b2 b3 hd hr hb2 hb3) hp4)
    (fun b3 b4 hb3 hb4 => reaskOk_mono Gr _ _ log _ (h₃ d r b2 b3 b4 hd hr hb2 hb3 hb4) hp4),
    fun _ _ => honest_ofOC Gr _ _⟩

end Verify

/-! ## 6. Fixture and failure fixture -/

section NonVac

/-- **Fixture**: a two-entry block asked at positions `1, 2` of `[7, 8, 9]` is re-asked by them. -/
theorem b1bp_fits : ListOk ((List.range 2).map (1 + ·)) [8, 9] [7, 8, 9] :=
  listOk_range 1 [8, 9] [7, 8, 9] (by decide)

/-- **Failure control**: one position early does not fit. -/
theorem b1bp_early : ¬ ListOk ((List.range 2).map (0 + ·)) [8, 9] [7, 8, 9] := by
  intro h
  have := (h 0 (by decide) (by decide)).2
  revert this
  decide

/-- **Non-vacuity**: a fresh block is re-asked by its own positions; the failure control: one position early. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := ℕ
  premises c := c = 1
  honestAccepts c := ListOk ((List.range 2).map (c + ·)) [8, 9] [7, 8, 9] ∧
    ¬ ListOk ((List.range 2).map ((c - 1) + ·)) [8, 9] [7, 8, 9]

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨(1 : ℕ), rfl, b1bp_fits, b1bp_early⟩

end NonVac

end ZK60.Lib.SegmentRun.JPrivacy.B1BlockPre
