/-
Route (b1), D110: the prover's re-run of a later rung's verifier (`QLAuth.replayOC`), tagged as re-queries with a
fresh tail.

`QLTowerP.proveLaterOC` folds, commits the next rung, absorbs its root, draws the positions, reads the columns from the
stored tree, then re-runs `replayOC` on its own proof. The re-run asks again the transcript the prover asked (`laterT0`,
`ε`, the fold rounds, the next-root absorb, the positions) and authenticates the opened columns against the committed
tree; its LAST part (`laterT3`, the BAT draws) the prover never asked: those are fresh points. Here:

* `rpPQ` (the transcript part), `rpTail` (the tail's log), `rpQ` (the whole log when every guard passes) and
  **`replayOC_queries_prefix`**: on every oracle the re-run's log is a prefix of `rpQ`;
* `laterColsOC_length_of_some` (a column loop that completes asks exactly its guarded positions);
* **`replayOC_reaskOk`**: with the transcript part at the prover's block `o, o + 1, …` and honest columns, the twin
  `reaskL ((range |rpPQ|).map (o + ·) ++ colsPs …) (replayOC …)` is honest; past the list (the tail) its queries are
  fresh points (`TOC.rlog_reaskL`).

Fixture: `listOk_append_of_le` at a block followed by a tail (positions `0, 1` hold the first two entries of a
three-entry log); failure control: a list longer than the re-asked part would name the tail.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.B1TOCBase

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000

namespace ZK60.Lib.SegmentRun.JPrivacy.B1TOCReplay

open ZK60 ZK60.Exec
open ZK60.J.Run
open ZK60.B6b.TowerExec
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)
open ZK60.Lib.SegmentRun.JPrivacy.QLBase (queries_ret)
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (LeafOC)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule)
open ZK60.Lib.SegmentRun.JPrivacy.QLCommit (treeOC)
open ZK60.Lib.SegmentRun.JPrivacy.QLAuth (authOC laterColsOC replayOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermPrim
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermRung
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermReplay
open ZK60.Lib.SegmentRun.JRunSoundClosure.SlotRep (jcAbOC)
open ZK60.Lib.SegmentRun.JPrivacy.B1Tagged.TOC (ReaskOk)
open ZK60.Lib.SegmentRun.JPrivacy.B1TOCCommit (leafF)
open ZK60.Lib.SegmentRun.JPrivacy.B1TOCAuth (b1QBInhabited)
open ZK60.Lib.SegmentRun.JPrivacy.B1TOCCols (OpenOk colsPs authPsG laterColsOC_reaskOk authOC_queries_length
  colLeaf_length)
open ZK60.Lib.SegmentRun.JPrivacy.B1TOCBase (ListOk listOk_append listOk_range reaskOk_of_prefix getD_map_prefix
  jcOGuard_queries_prefix jcOBind_queries jcOBind_ret_queries)

/-! ## 1. Lists -/

section List

variable {Q : Type} [Inhabited Q]

/-- A list no longer than `q₁` that fits `q₁` fits `q₁ ++ q₂`. -/
theorem listOk_append_of_le (ps : List ℕ) (q₁ q₂ log : List Q) (hle : ps.length ≤ q₁.length)
    (h : ListOk ps q₁ log) : ListOk ps (q₁ ++ q₂) log := by
  intro i hi _
  obtain ⟨h1, h2⟩ := h i hi (by omega)
  refine ⟨h1, ?_⟩
  rw [h2, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]

end List

/-! ## 2. The re-run's log -/

section Replay

variable {L : ℕ} {lr : LeafRule} (lo : LeafOC lr L)

/-- The fold rounds of the re-run at `ε`'s draw `r1`. -/
def rpFold (T : Trans) (b : Batch) (p : LaterP) (r1 : Fp2 × Tr) :
    OC (QB L) Dig (Option (List Fp2 × Fp2 × Tr × List Fp2)) :=
  jcFoldRoundsOC p.fold.rounds [] (p.fold.maskSum.add (r1.1.mul b.target)) r1.2 (padded T.src b.weights)

/-- The next-root absorb at the fold's result. -/
def rpAb (p : LaterP) (r2 : List Fp2 × Fp2 × Tr × List Fp2) : OC (QB L) Dig Tr :=
  jcAbOC r2.2.2.1 (ascii "b6b-later-bind-next-before-old-positions") p.nextRoot.toList

/-- **The transcript part** of the re-run at the honest draws (`ε`, the fold). -/
def rpPQ (G : QB L → Dig) (T : Trans) (root : Dig) (b : Batch) (p : LaterP) (r1 : Fp2 × Tr)
    (r2 : List Fp2 × Fp2 × Tr × List Fp2) : List (QB L) :=
  OC.queries G (jcLaterT0OC T root b p) ++ (OC.queries G (jcDrawFieldOC ((jcLaterT0OC T root b p).run G) b.allowZero) ++
    (OC.queries G (rpFold T b p r1) ++ (OC.queries G (rpAb p r2) ++
      OC.queries G (jcChIdxOC ((rpAb p r2).run G) T.src.checks T.src.domain))))

/-- The tail's log (`laterT3`, the BAT draws): queries the prover never asked. -/
def rpTail (G : QB L → Dig) (b : Batch) (r2 : List Fp2 × Fp2 × Tr × List Fp2) (r3 : List ℕ × Tr)
    (gens : List (ℕ × Fp2 × Fp2)) : List (QB L) :=
  OC.queries G (jcLaterT3OC r3.2 r2.2.1 gens) ++
    OC.queries G (jcDrawsOC ((jcLaterT3OC r3.2 r2.2.1 gens).run G) (ascii "b6b-later-bat-weights") r2.2.1 gens
      b.allowZero)

/-- **The re-run's log when every guard passes.** -/
def rpQ (G : QB L → Dig) (tags : Role → MTag) (T : Trans) (root : Dig) (b : Batch) (p : LaterP) : List (QB L) :=
  OC.queries G (jcLaterT0OC T root b p) ++ (OC.queries G (jcDrawFieldOC ((jcLaterT0OC T root b p).run G) b.allowZero) ++
    (((jcDrawFieldOC ((jcLaterT0OC T root b p).run G) b.allowZero).run G).map fun r1 =>
      OC.queries G (rpFold T b p r1) ++ (((rpFold T b p r1).run G).map fun r2 =>
        OC.queries G (rpAb p r2) ++ (OC.queries G (jcChIdxOC ((rpAb p r2).run G) T.src.checks T.src.domain) ++
          (((jcChIdxOC ((rpAb p r2).run G) T.src.checks T.src.domain).run G).map fun r3 =>
            OC.queries G (laterColsOC lo tags T root r2.1 (List.zip r3.1 p.cols)) ++
              (((laterColsOC lo tags T root r2.1 (List.zip r3.1 p.cols)).run G).map fun gens =>
                rpTail G b r2 r3 gens).getD []).getD [])).getD []).getD [])

/-- **On every oracle the re-run's log is a prefix of `rpQ`.** -/
theorem replayOC_queries_prefix (G : QB L → Dig) (tags : Role → MTag) (nttLog : ℕ) (T : Trans) (root : Dig)
    (b : Batch) (p : LaterP) : OC.queries G (replayOC lo tags nttLog T root b p) <+: rpQ lo G tags T root b p := by
  unfold replayOC
  refine jcOGuard_queries_prefix G _ _ _ fun _ => jcOGuard_queries_prefix G _ _ _ fun _ =>
    jcOGuard_queries_prefix G _ _ _ fun _ => ?_
  rw [OC.queries_bind]
  refine (List.prefix_append_right_inj _).mpr ?_
  rw [jcOBind_queries]
  refine (List.prefix_append_right_inj _).mpr ?_
  refine getD_map_prefix _ _ _ fun r1 => ?_
  refine jcOGuard_queries_prefix G _ _ _ fun _ => ?_
  rw [jcOBind_queries]
  refine (List.prefix_append_right_inj _).mpr ?_
  refine getD_map_prefix _ _ _ fun r2 => ?_
  rw [OC.queries_bind]
  refine (List.prefix_append_right_inj _).mpr ?_
  rw [jcOBind_queries]
  refine (List.prefix_append_right_inj _).mpr ?_
  refine getD_map_prefix _ _ _ fun r3 => ?_
  refine jcOGuard_queries_prefix G _ _ _ fun _ => jcOGuard_queries_prefix G _ _ _ fun _ => ?_
  rw [jcOBind_queries]
  refine (List.prefix_append_right_inj _).mpr ?_
  refine getD_map_prefix _ _ _ fun gens => ?_
  refine jcOGuard_queries_prefix G _ _ _ fun _ => ?_
  rw [OC.queries_bind, jcOBind_ret_queries]
  exact List.prefix_refl _

theorem rpQ_eq (G : QB L → Dig) (tags : Role → MTag) (T : Trans) (root : Dig) (b : Batch) (p : LaterP)
    (r1 : Fp2 × Tr) (r2 : List Fp2 × Fp2 × Tr × List Fp2) (r3 : List ℕ × Tr)
    (hd : (jcDrawFieldOC ((jcLaterT0OC T root b p).run G) b.allowZero).run G = some r1)
    (hf : (rpFold T b p r1).run G = some r2)
    (hc : (jcChIdxOC ((rpAb p r2).run G) T.src.checks T.src.domain).run G = some r3) :
    rpQ lo G tags T root b p = rpPQ G T root b p r1 r2 ++
      (OC.queries G (laterColsOC lo tags T root r2.1 (List.zip r3.1 p.cols)) ++
        (((laterColsOC lo tags T root r2.1 (List.zip r3.1 p.cols)).run G).map fun gens =>
          rpTail G b r2 r3 gens).getD []) := by
  unfold rpQ rpPQ
  rw [hd, Option.map_some, Option.getD_some, hf, Option.map_some, Option.getD_some, hc, Option.map_some,
    Option.getD_some]
  simp only [List.append_assoc]

/-- **A column loop that completes asks exactly its guarded positions.** -/
theorem laterColsOC_length_of_some (G : QB L → Dig) (tags : Role → MTag) (T : Trans) (root : Dig)
    (point : List Fp2) (off : ℕ) (lv : List (Array Dig)) (c : ℕ) (h64 : 64 ≤ L) :
    ∀ (xs : List (ℕ × Opened)),
      (∀ x ∈ xs, (OC.queries G (QLTree.colLeafOC lo (tags T.src.role) x.2.col.words x.2.col.salt)).length = c) →
      ∀ gens, (laterColsOC lo tags T root point xs).run G = some gens →
        (colsPs c T.src off lv xs).length = (OC.queries G (laterColsOC lo tags T root point xs)).length
  | [], _, _, _ => rfl
  | x :: xs, hcl, gens, hrun => by
    rw [laterColsOC] at hrun ⊢
    rw [OC.run_bind] at hrun
    rw [colsPs, List.flatMap_cons, OC.queries_bind, List.length_append, List.length_append,
      ← authOC_queries_length lo G tags T.src root x.1 off x.2.col lv c (hcl x (by simp)) h64]
    congr 1
    revert hrun
    generalize (authOC lo tags T.src root x.1 x.2.col).run G = ok
    intro hrun
    split at hrun
    · simp [OC.run] at hrun
    · next y _ =>
      rw [OC.run_bind] at hrun
      cases hr : (laterColsOC lo tags T root point xs).run G with
      | none => rw [hr] at hrun; simp [OC.run] at hrun
      | some r =>
        rw [OC.queries_bind, queries_ret, List.append_nil]
        exact laterColsOC_length_of_some G tags T root point off lv c h64 xs (fun z hz => hcl z (by simp [hz])) r hr

/-- **The re-run's twin is honest**: the transcript part at the prover's block `o, o + 1, …`, the columns at the
committed tree; the tail past the list is fresh. -/
theorem replayOC_reaskOk (G : QB L → Dig) (tags : Role → MTag) (nttLog : ℕ) (T : Trans) (root : Dig) (b : Batch)
    (p : LaterP) (r1 : Fp2 × Tr) (r2 : List Fp2 × Fp2 × Tr × List Fp2) (r3 : List ℕ × Tr)
    (hd : (jcDrawFieldOC ((jcLaterT0OC T root b p).run G) b.allowZero).run G = some r1)
    (hf : (rpFold T b p r1).run G = some r2)
    (hcI : (jcChIdxOC ((rpAb p r2).run G) T.src.checks T.src.domain).run G = some r3)
    (o : ℕ) (log : List (QB L))
    (hseg : ∀ i < (rpPQ G T root b p r1 r2).length, log[o + i]? = (rpPQ G T root b p r1 r2)[i]?)
    (enc : List (Array Fp)) (salts : ℕ → Dig) (c : ℕ)
    (hc : ∀ i < T.src.domain, (OC.queries G (leafF lo (tags T.src.role) enc salts i)).length = c) (h64 : 64 ≤ L)
    (off : ℕ)
    (hlog : ∀ x q, (OC.queries G (treeOC lo (tags T.src.role) T.src enc salts))[x]? = some q →
      log[off + x]? = some q)
    (hcols : ∀ x ∈ List.zip r3.1 p.cols,
      OpenOk enc salts T.src ((treeOC lo (tags T.src.role) T.src enc salts).run G) x.1 x.2.col) :
    ReaskOk G ((List.range (rpPQ G T root b p r1 r2).length).map (o + ·) ++
        colsPs c T.src off ((treeOC lo (tags T.src.role) T.src enc salts).run G) (List.zip r3.1 p.cols))
      (replayOC lo tags nttLog T root b p) log := by
  refine reaskOk_of_prefix G _ _ _ log (rpQ_eq lo G tags T root b p r1 r2 r3 hd hf hcI ▸
    replayOC_queries_prefix lo G tags nttLog T root b p) ?_
  refine listOk_append _ _ _ _ log (by simp) (listOk_range o _ log hseg) ?_
  have hcols' := laterColsOC_reaskOk lo G tags T root r2.1 enc salts c hc h64 off log hlog _ hcols
  cases hr : (laterColsOC lo tags T root r2.1 (List.zip r3.1 p.cols)).run G with
  | none =>
    rw [Option.map_none, Option.getD_none, List.append_nil]
    exact hcols'
  | some gens =>
    refine listOk_append_of_le _ _ _ log ?_ hcols'
    rw [laterColsOC_length_of_some lo G tags T root r2.1 off _ c h64 _
      (fun x hx => colLeaf_length lo G _ T.src enc salts c hc _ x.1 x.2.col (hcols x hx)) gens hr]

end Replay

/-! ## 3. Fixture and failure fixture -/

section NonVac

/-- **Fixture**: positions `0, 1` fit the re-asked part `[7, 8]` of the log `[7, 8, 9]` with the tail `[9]`. -/
theorem ncTail : ListOk [0, 1] ([7, 8] ++ [9]) [7, 8, 9] :=
  listOk_append_of_le [0, 1] [7, 8] [9] [7, 8, 9] (by decide) (listOk_range 0 [7, 8] [7, 8, 9] (by decide))

/-- **Failure control**: a list naming position `0` for the tail entry does not fit. -/
theorem ncTail_wrong : ¬ ListOk [0, 1, 0] ([7, 8] ++ [9]) [7, 8, 9] := by
  intro h
  have := (h 2 (by decide) (by decide)).2
  revert this
  decide

/-- **Non-vacuity**: a block re-asking the first two entries fits with a fresh tail after it; the failure control: a
list that also names a point for the tail entry does not. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := List ℕ
  premises ps := ps = [0, 1]
  honestAccepts ps := ListOk ps ([7, 8] ++ [9]) [7, 8, 9] ∧ ¬ ListOk (ps ++ [0]) ([7, 8] ++ [9]) [7, 8, 9]

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨[0, 1], rfl, ncTail, ncTail_wrong⟩

end NonVac

end ZK60.Lib.SegmentRun.JPrivacy.B1TOCReplay
