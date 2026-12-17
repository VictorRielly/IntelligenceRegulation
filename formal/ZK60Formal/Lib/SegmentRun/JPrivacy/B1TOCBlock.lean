/-
Route (b1), D110: the block tower prover's re-runs of its first-rung replay (`QLFirst.firstBlockReplayOC`) and of the
whole block tower verifier (`QLFirstW.towerVerifyOC`), tagged as re-queries.

The block tower prover (`QLTowerB.produceBlockTowerOC`) binds, reads the anchor, folds (its prefix `blockStartOC`, then
the rounds), commits W2, absorbs the W2 root, draws the positions, reads the old A and H columns from the stored trees
(the block stage committed A and H once), re-runs `firstBlockReplayOC`, builds the suffix, encodes the first rung (the
A and H frontier packs) and re-runs the whole block verifier. Here:

* the old-column loop: `oldColsPs` (per position the A column's then the H column's authentication),
  **`oldColsOC_reaskOk`** (each column re-asks its tree's leaf and path), `oldColsOC_length_of_some`;
* the first-rung replay: `fbFold`, `fbAb`, `fbPQ` (transcript part), `fbTail` (the `T3` absorbs and the BAT draws:
  fresh in the prover's own re-run), `fbQ`, **`firstBlockReplayOC_queries_prefix`**, **`firstBlockReplayOC_reaskOk`**
  (any list fitting the transcript part, then the old columns at the A and H trees);
* `pbindT` (plain bind of tagged programs); the block verifier's twin **`towerVerifyT`** (the decode, the bind, the
  anchor, the first-rung replay and the later chain re-asked by lists; the terminal absorb fresh),
  `toOC_towerVerifyT` (its untagged form IS `towerVerifyOC`), **`honest_towerVerifyT`**, **`rlog_towerVerifyT_le`**
  (lists as long as the budgets: at most the terminal absorb's two fresh points).

The decode part's list (the frontier expansions re-ask the A and H commitments' leaves and nodes) is a part premise of
`honest_towerVerifyT`, like every other part's; its lemma is the next item (record section 8).

Fixture: an old column pair's positions (the A list then the H list) fit a log holding the A entry, a W2 entry, the H
entry; failure control: the H list named first does not fit.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.QLFirstW
import ZK60Formal.Lib.SegmentRun.JPrivacy.B1TOCChain

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000

namespace ZK60.Lib.SegmentRun.JPrivacy.B1TOCBlock

open ZK60 ZK60.Exec
open ZK60.J.Run
open ZK60.B6b.TowerExec
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)
open ZK60.Lib.SegmentRun.JPrivacy.QLBase (obind queries_ret)
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (LeafOC)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule)
open ZK60.Lib.SegmentRun.JPrivacy.QLCommit (treeOC)
open ZK60.Lib.SegmentRun.JPrivacy.QLAuth (authOC replayOC replayB verifyBaseOC baseB)
open ZK60.Lib.SegmentRun.JPrivacy.QLFirst (oldColsOC firstBlockReplayOC firstBlockReplayOC_bounded firstRepB)
open ZK60.Lib.SegmentRun.JPrivacy.QLFirstW (firstDecodeOC firstDecodeOC_bounded firstWB towerVerifyOC)
open ZK60.Lib.SegmentRun.JPrivacy.QLJoint (absTermOC absTermOC_bounded)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermPrim
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermRung
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermReplay
open ZK60.Lib.SegmentRun.JRunSoundClosure.SlotRep (jcAbOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.First (jcFirstT0OC jcFirstStartOps jcChFp2OC jcBlockT3Ops
  jcOldStep)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Base (jcDecTowerOC jcDecTowerOC_bounded)
open ZK60.Lib.SegmentRun.JPrivacy.B1Tagged
open ZK60.Lib.SegmentRun.JPrivacy.B1Tagged.TOC
open ZK60.Lib.SegmentRun.JPrivacy.B1TOCCommit (leafF)
open ZK60.Lib.SegmentRun.JPrivacy.B1TOCAuth (b1QBInhabited reaskOk_bind_ret)
open ZK60.Lib.SegmentRun.JPrivacy.B1TOCCols (OpenOk authPsG authOC_queries_length authOC_reaskOkG colLeaf_length)
open ZK60.Lib.SegmentRun.JPrivacy.B1TOCBase (ListOk listOk_append listOk_range reaskOk_of_prefix getD_map_prefix
  jcOGuard_queries_prefix jcOBind_queries jcOBind_ret_queries)
open ZK60.Lib.SegmentRun.JPrivacy.B1TOCReplay (listOk_append_of_le)
open ZK60.Lib.SegmentRun.JPrivacy.B1TOCChain (laterChainT toOC_laterChainT honest_laterChainT rlog_laterChainT_nil
  jcOBind_eq_obind)

/-! ## 1. The old-column loop -/

section Old

variable {L : ℕ} {lr : LeafRule} (lo : LeafOC lr L)

/-- The positions of the old-column loop: per position, the A column's then the H column's authentication. -/
def oldColsPs (c : ℕ) (G : FirstGeo) (offA offH : ℕ) (lvA lvH : List (Array Dig)) (xs : List (ℕ × OldCol)) :
    List ℕ :=
  xs.flatMap fun x => authPsG c G.a offA x.1 x.2.a lvA ++ authPsG c G.h offH x.1 x.2.h lvH

/-- **The old-column loop's twin is honest** when every A and H column is the honest opening of its tree. -/
theorem oldColsOC_reaskOk (Gr : QB L → Dig) (tags : Role → MTag) (G : FirstGeo) (aRoot hRoot : Dig)
    (point : List Fp2) (encA encH : List (Array Fp)) (saltsA saltsH : ℕ → Dig) (c : ℕ)
    (hcA : ∀ i < G.a.domain, (OC.queries Gr (leafF lo (tags G.a.role) encA saltsA i)).length = c)
    (hcH : ∀ i < G.h.domain, (OC.queries Gr (leafF lo (tags G.h.role) encH saltsH i)).length = c) (h64 : 64 ≤ L)
    (offA offH : ℕ) (log : List (QB L))
    (hlogA : ∀ x q, (OC.queries Gr (treeOC lo (tags G.a.role) G.a encA saltsA))[x]? = some q →
      log[offA + x]? = some q)
    (hlogH : ∀ x q, (OC.queries Gr (treeOC lo (tags G.h.role) G.h encH saltsH))[x]? = some q →
      log[offH + x]? = some q) :
    ∀ xs : List (ℕ × OldCol),
      (∀ x ∈ xs, OpenOk encA saltsA G.a ((treeOC lo (tags G.a.role) G.a encA saltsA).run Gr) x.1 x.2.a ∧
        OpenOk encH saltsH G.h ((treeOC lo (tags G.h.role) G.h encH saltsH).run Gr) x.1 x.2.h) →
      ReaskOk Gr (oldColsPs c G offA offH ((treeOC lo (tags G.a.role) G.a encA saltsA).run Gr)
          ((treeOC lo (tags G.h.role) G.h encH saltsH).run Gr) xs)
        (oldColsOC lo tags G aRoot hRoot point xs) log
  | [], _ => reaskOk_of_queries_nil Gr _ _ log rfl
  | x :: xs, h => by
    obtain ⟨hxA, hxH⟩ := h x (by simp)
    rw [oldColsOC, oldColsPs, List.flatMap_cons, List.append_assoc]
    refine reaskOk_bind Gr _ _ _ _ log
      (authOC_queries_length lo Gr tags G.a aRoot x.1 offA x.2.a _ c
        (colLeaf_length lo Gr _ G.a encA saltsA c hcA _ x.1 x.2.a hxA) h64)
      (authOC_reaskOkG lo Gr tags G.a aRoot encA saltsA c hcA h64 x.1 offA x.2.a log hlogA hxA) ?_
    refine reaskOk_bind Gr _ _ _ _ log
      (authOC_queries_length lo Gr tags G.h hRoot x.1 offH x.2.h _ c
        (colLeaf_length lo Gr _ G.h encH saltsH c hcH _ x.1 x.2.h hxH) h64)
      (authOC_reaskOkG lo Gr tags G.h hRoot encH saltsH c hcH h64 x.1 offH x.2.h log hlogH hxH) ?_
    split
    · exact reaskOk_of_queries_nil Gr _ _ log rfl
    · exact reaskOk_bind_ret Gr _ _ _ log
        (oldColsOC_reaskOk Gr tags G aRoot hRoot point encA encH saltsA saltsH c hcA hcH h64 offA offH log hlogA
          hlogH xs fun y hy => h y (by simp [hy]))

/-- **An old-column loop that completes asks exactly its guarded positions.** -/
theorem oldColsOC_length_of_some (Gr : QB L → Dig) (tags : Role → MTag) (G : FirstGeo) (aRoot hRoot : Dig)
    (point : List Fp2) (offA offH : ℕ) (lvA lvH : List (Array Dig)) (c : ℕ) (h64 : 64 ≤ L) :
    ∀ (xs : List (ℕ × OldCol)),
      (∀ x ∈ xs, (OC.queries Gr (QLTree.colLeafOC lo (tags G.a.role) x.2.a.words x.2.a.salt)).length = c ∧
        (OC.queries Gr (QLTree.colLeafOC lo (tags G.h.role) x.2.h.words x.2.h.salt)).length = c) →
      ∀ gens, (oldColsOC lo tags G aRoot hRoot point xs).run Gr = some gens →
        (oldColsPs c G offA offH lvA lvH xs).length = (OC.queries Gr (oldColsOC lo tags G aRoot hRoot point xs)).length
  | [], _, _, _ => rfl
  | x :: xs, hcl, gens, hrun => by
    rw [oldColsOC] at hrun ⊢
    rw [OC.run_bind, OC.run_bind] at hrun
    rw [oldColsPs, List.flatMap_cons, OC.queries_bind, OC.queries_bind, List.length_append, List.length_append,
      List.length_append, List.length_append,
      ← authOC_queries_length lo Gr tags G.a aRoot x.1 offA x.2.a lvA c (hcl x (by simp)).1 h64,
      ← authOC_queries_length lo Gr tags G.h hRoot x.1 offH x.2.h lvH c (hcl x (by simp)).2 h64, Nat.add_assoc]
    congr 2
    revert hrun
    generalize (authOC lo tags G.a aRoot x.1 x.2.a).run Gr = okA
    generalize (authOC lo tags G.h hRoot x.1 x.2.h).run Gr = okH
    intro hrun
    split at hrun
    · simp [OC.run] at hrun
    · next y _ =>
      rw [OC.run_bind] at hrun
      cases hr : (oldColsOC lo tags G aRoot hRoot point xs).run Gr with
      | none => rw [hr] at hrun; simp [OC.run] at hrun
      | some r =>
        rw [OC.queries_bind, queries_ret, List.append_nil]
        exact oldColsOC_length_of_some Gr tags G aRoot hRoot point offA offH lvA lvH c h64 xs
          (fun z hz => hcl z (by simp [hz])) r hr

end Old

/-! ## 2. The first-rung replay's log -/

section Replay

variable {L : ℕ} {lr : LeafRule} (lo : LeafOC lr L)

/-- The first rung's fold rounds at the challenge `e`. -/
def fbFold (p : FirstRungP) (tgt : Fp2) (e : Fp2 × Tr) : OC (QB L) Dig (Option (List Fp2 × Fp2 × Tr × List Fp2)) :=
  jcFoldRoundsOC p.fold.rounds [] (p.fold.maskSum.add (e.1.mul tgt)) e.2 []

/-- The W2-root absorb at the fold's result. -/
def fbAb (p : FirstRungP) (r2 : List Fp2 × Fp2 × Tr × List Fp2) : OC (QB L) Dig Tr :=
  jcAbOC r2.2.2.1 (ascii "b6b-bind-w2-before-old-positions") p.w2Root.toList

/-- The start transcript (`T0`, then the six start absorbs). -/
def fbS (Gr : QB L → Dig) (G : FirstGeo) (kOpen parent aRoot hRoot : Dig) (tgt : Fp2) (p : FirstRungP) : Tr :=
  (jOpsOC ((jcFirstT0OC (L := L) kOpen G parent).run Gr) (jcFirstStartOps G aRoot hRoot tgt p.fold.maskSum)).run Gr

/-- **The transcript part** of the first-rung replay at the honest fold. -/
def fbPQ (Gr : QB L → Dig) (G : FirstGeo) (kOpen parent aRoot hRoot : Dig) (tgt : Fp2) (p : FirstRungP)
    (r2 : List Fp2 × Fp2 × Tr × List Fp2) : List (QB L) :=
  OC.queries Gr (jcFirstT0OC (L := L) kOpen G parent) ++
    (OC.queries Gr (jOpsOC (L := L) ((jcFirstT0OC (L := L) kOpen G parent).run Gr)
      (jcFirstStartOps G aRoot hRoot tgt p.fold.maskSum)) ++
    (OC.queries Gr (jcChFp2OC (L := L) (fbS Gr G kOpen parent aRoot hRoot tgt p)) ++
    (OC.queries Gr (fbFold p tgt ((jcChFp2OC (L := L) (fbS Gr G kOpen parent aRoot hRoot tgt p)).run Gr)) ++
    (OC.queries Gr (fbAb (L := L) p r2) ++
      OC.queries Gr (jcChIdxOC (L := L) ((fbAb (L := L) p r2).run Gr) G.a.checks G.a.domain)))))

/-- The tail's log (`T3` and the BAT draws). -/
def fbTail (Gr : QB L → Dig) (allowZero : Bool) (r2 : List Fp2 × Fp2 × Tr × List Fp2) (r3 : List ℕ × Tr)
    (gens : List (ℕ × Fp2 × Fp2)) : List (QB L) :=
  OC.queries Gr (jOpsOC (L := L) r3.2 (jcBlockT3Ops r2.2.1 gens)) ++
    OC.queries Gr (jcDrawsOC (L := L) ((jOpsOC (L := L) r3.2 (jcBlockT3Ops r2.2.1 gens)).run Gr)
      (ascii "b6b-w2-bat-weights") r2.2.1 gens allowZero)

/-- **The first-rung replay's log when every guard passes.** -/
def fbQ (Gr : QB L → Dig) (tags : Role → MTag) (G : FirstGeo) (kOpen : Dig) (allowZero : Bool)
    (parent aRoot hRoot : Dig) (tgt : Fp2) (p : FirstRungP) : List (QB L) :=
  OC.queries Gr (jcFirstT0OC (L := L) kOpen G parent) ++
    (OC.queries Gr (jOpsOC (L := L) ((jcFirstT0OC (L := L) kOpen G parent).run Gr)
      (jcFirstStartOps G aRoot hRoot tgt p.fold.maskSum)) ++
    (OC.queries Gr (jcChFp2OC (L := L) (fbS Gr G kOpen parent aRoot hRoot tgt p)) ++
    (OC.queries Gr (fbFold p tgt ((jcChFp2OC (L := L) (fbS Gr G kOpen parent aRoot hRoot tgt p)).run Gr)) ++
    (((fbFold p tgt ((jcChFp2OC (L := L) (fbS Gr G kOpen parent aRoot hRoot tgt p)).run Gr)).run Gr).map fun r2 =>
      OC.queries Gr (fbAb (L := L) p r2) ++
        (OC.queries Gr (jcChIdxOC (L := L) ((fbAb (L := L) p r2).run Gr) G.a.checks G.a.domain) ++
        (((jcChIdxOC (L := L) ((fbAb (L := L) p r2).run Gr) G.a.checks G.a.domain).run Gr).map fun r3 =>
          OC.queries Gr (oldColsOC lo tags G aRoot hRoot r2.1 (List.zip r3.1 p.cols)) ++
            (((oldColsOC lo tags G aRoot hRoot r2.1 (List.zip r3.1 p.cols)).run Gr).map fun gens =>
              fbTail Gr allowZero r2 r3 gens).getD []).getD [])).getD [])))

/-- **On every oracle the first-rung replay's log is a prefix of `fbQ`** (at the claim batch's target). -/
theorem firstBlockReplayOC_queries_prefix (Gr : QB L → Dig) (tags : Role → MTag) (G : FirstGeo) (kOpen : Dig)
    (nttLog : ℕ) (allowZero : Bool) (src : BlockSrc) (parent : Dig) (ws : List Fp2) (aRoot hRoot : Dig)
    (p : FirstRungP) (tgt : Fp2) (ts : List WTerm)
    (hcb : claimBatch G.k G.a.width allowZero [(0, src.a), (G.a.rows, src.h)] ws = some (tgt, ts)) :
    OC.queries Gr (firstBlockReplayOC lo tags G kOpen nttLog allowZero src parent ws aRoot hRoot p)
      <+: fbQ lo Gr tags G kOpen allowZero parent aRoot hRoot tgt p := by
  unfold firstBlockReplayOC
  refine jcOGuard_queries_prefix Gr _ _ _ fun _ => ?_
  rw [hcb]
  dsimp only
  refine jcOGuard_queries_prefix Gr _ _ _ fun _ => jcOGuard_queries_prefix Gr _ _ _ fun _ =>
    jcOGuard_queries_prefix Gr _ _ _ fun _ => ?_
  rw [OC.queries_bind]
  refine (List.prefix_append_right_inj _).mpr ?_
  rw [OC.queries_bind]
  refine (List.prefix_append_right_inj _).mpr ?_
  rw [OC.queries_bind]
  refine (List.prefix_append_right_inj _).mpr ?_
  refine jcOGuard_queries_prefix Gr _ _ _ fun _ => ?_
  rw [jcOBind_queries]
  refine (List.prefix_append_right_inj _).mpr ?_
  refine getD_map_prefix _ _ _ fun r2 => ?_
  rw [OC.queries_bind]
  refine (List.prefix_append_right_inj _).mpr ?_
  rw [jcOBind_queries]
  refine (List.prefix_append_right_inj _).mpr ?_
  refine getD_map_prefix _ _ _ fun r3 => ?_
  refine jcOGuard_queries_prefix Gr _ _ _ fun _ => jcOGuard_queries_prefix Gr _ _ _ fun _ => ?_
  rw [jcOBind_queries]
  refine (List.prefix_append_right_inj _).mpr ?_
  refine getD_map_prefix _ _ _ fun gens => ?_
  refine jcOGuard_queries_prefix Gr _ _ _ fun _ => ?_
  rw [OC.queries_bind, jcOBind_ret_queries]
  exact List.prefix_refl _

theorem fbQ_eq (Gr : QB L → Dig) (tags : Role → MTag) (G : FirstGeo) (kOpen : Dig) (allowZero : Bool)
    (parent aRoot hRoot : Dig) (tgt : Fp2) (p : FirstRungP) (r2 : List Fp2 × Fp2 × Tr × List Fp2)
    (r3 : List ℕ × Tr)
    (hf : (fbFold p tgt ((jcChFp2OC (L := L) (fbS Gr G kOpen parent aRoot hRoot tgt p)).run Gr)).run Gr = some r2)
    (hc : (jcChIdxOC (L := L) ((fbAb (L := L) p r2).run Gr) G.a.checks G.a.domain).run Gr = some r3) :
    fbQ lo Gr tags G kOpen allowZero parent aRoot hRoot tgt p = fbPQ Gr G kOpen parent aRoot hRoot tgt p r2 ++
      (OC.queries Gr (oldColsOC lo tags G aRoot hRoot r2.1 (List.zip r3.1 p.cols)) ++
        (((oldColsOC lo tags G aRoot hRoot r2.1 (List.zip r3.1 p.cols)).run Gr).map fun gens =>
          fbTail Gr allowZero r2 r3 gens).getD []) := by
  unfold fbQ fbPQ
  rw [hf, Option.map_some, Option.getD_some, hc, Option.map_some, Option.getD_some]
  simp only [List.append_assoc]

/-- **The first-rung replay's twin is honest**: any list fitting the transcript part, then the old columns at the A
and H trees; the tail past the list (`T3`, the BAT draws) is fresh. -/
theorem firstBlockReplayOC_reaskOk (Gr : QB L → Dig) (tags : Role → MTag) (G : FirstGeo) (kOpen : Dig)
    (nttLog : ℕ) (allowZero : Bool) (src : BlockSrc) (parent : Dig) (ws : List Fp2) (aRoot hRoot : Dig)
    (p : FirstRungP) (tgt : Fp2) (ts : List WTerm)
    (hcb : claimBatch G.k G.a.width allowZero [(0, src.a), (G.a.rows, src.h)] ws = some (tgt, ts))
    (r2 : List Fp2 × Fp2 × Tr × List Fp2) (r3 : List ℕ × Tr)
    (hf : (fbFold p tgt ((jcChFp2OC (L := L) (fbS Gr G kOpen parent aRoot hRoot tgt p)).run Gr)).run Gr = some r2)
    (hcI : (jcChIdxOC (L := L) ((fbAb (L := L) p r2).run Gr) G.a.checks G.a.domain).run Gr = some r3)
    (pt : List ℕ) (log : List (QB L)) (hptl : pt.length = (fbPQ Gr G kOpen parent aRoot hRoot tgt p r2).length)
    (hpt : ListOk pt (fbPQ Gr G kOpen parent aRoot hRoot tgt p r2) log)
    (encA encH : List (Array Fp)) (saltsA saltsH : ℕ → Dig) (c : ℕ)
    (hcA : ∀ i < G.a.domain, (OC.queries Gr (leafF lo (tags G.a.role) encA saltsA i)).length = c)
    (hcH : ∀ i < G.h.domain, (OC.queries Gr (leafF lo (tags G.h.role) encH saltsH i)).length = c) (h64 : 64 ≤ L)
    (offA offH : ℕ)
    (hlogA : ∀ x q, (OC.queries Gr (treeOC lo (tags G.a.role) G.a encA saltsA))[x]? = some q →
      log[offA + x]? = some q)
    (hlogH : ∀ x q, (OC.queries Gr (treeOC lo (tags G.h.role) G.h encH saltsH))[x]? = some q →
      log[offH + x]? = some q)
    (hcols : ∀ x ∈ List.zip r3.1 p.cols,
      OpenOk encA saltsA G.a ((treeOC lo (tags G.a.role) G.a encA saltsA).run Gr) x.1 x.2.a ∧
        OpenOk encH saltsH G.h ((treeOC lo (tags G.h.role) G.h encH saltsH).run Gr) x.1 x.2.h) :
    ReaskOk Gr (pt ++ oldColsPs c G offA offH ((treeOC lo (tags G.a.role) G.a encA saltsA).run Gr)
        ((treeOC lo (tags G.h.role) G.h encH saltsH).run Gr) (List.zip r3.1 p.cols))
      (firstBlockReplayOC lo tags G kOpen nttLog allowZero src parent ws aRoot hRoot p) log := by
  refine reaskOk_of_prefix Gr _ _ _ log (fbQ_eq lo Gr tags G kOpen allowZero parent aRoot hRoot tgt p r2 r3 hf hcI ▸
    firstBlockReplayOC_queries_prefix lo Gr tags G kOpen nttLog allowZero src parent ws aRoot hRoot p tgt ts hcb) ?_
  refine listOk_append _ _ _ _ log hptl hpt ?_
  have hcols' := oldColsOC_reaskOk lo Gr tags G aRoot hRoot r2.1 encA encH saltsA saltsH c hcA hcH h64 offA offH log
    hlogA hlogH _ hcols
  cases hr : (oldColsOC lo tags G aRoot hRoot r2.1 (List.zip r3.1 p.cols)).run Gr with
  | none =>
    rw [Option.map_none, Option.getD_none, List.append_nil]
    exact hcols'
  | some gens =>
    refine listOk_append_of_le _ _ _ log ?_ hcols'
    rw [oldColsOC_length_of_some lo Gr tags G aRoot hRoot r2.1 offA offH _ _ c h64 _
      (fun x hx => ⟨colLeaf_length lo Gr _ G.a encA saltsA c hcA _ x.1 x.2.a (hcols x hx).1,
        colLeaf_length lo Gr _ G.h encH saltsH c hcH _ x.1 x.2.h (hcols x hx).2⟩) gens hr]

end Replay

/-! ## 3. The plain bind of tagged programs -/

section Plain

variable {Q D α β : Type}

/-- **The plain bind** (`bindC` with a count-independent continuation). -/
def pbindT (t : TOC Q D α) (k : α → TOC Q D β) : TOC Q D β := bindC t 0 fun a _ => k a

theorem toOC_pbindT (t : TOC Q D α) (k : α → TOC Q D β) :
    toOC (pbindT t k) = (toOC t).bind fun a => toOC (k a) :=
  toOC_bindC_const t 0 k

theorem rlog_pbindT (H : Q → D) (t : TOC Q D α) (k : α → TOC Q D β) :
    rlog H (pbindT t k) = rlog H t ++ rlog H (k (t.run H)) :=
  rlog_bindC H t 0 _

theorem honest_pbindT [Inhabited Q] (H : Q → D) (t : TOC Q D α) (k : α → TOC Q D β) (log : List Q) :
    Honest H (pbindT t k) log ↔ Honest H t log ∧ Honest H (k (t.run H)) (log ++ rlog H t) :=
  honest_bindC H t 0 _ log

end Plain

/-! ## 4. The block tower verifier's twin -/

section Verify

variable {L : ℕ} {lr : LeafRule} (lo : LeafOC lr L)

/-- **The block tower verifier's twin**: the decode (the frontier expansions), the bind, the anchor, the first-rung
replay and the later chain re-asked by lists; the terminal absorb fresh. -/
def towerVerifyT (tags : Role → MTag) (G : FirstGeo) (C : BlockCfg) (src : BlockSrc) (outer : Tr) (aRoot hRoot : Dig)
    (va vh : List Fp2) (bytes : List UInt8) (psD psB psX psF : List ℕ) (ps₁ ps₂ ps₃ : Batch → List ℕ) :
    TOC (QB L) Dig (Option Tr) :=
  obindT (reaskL psD (jcDecTowerOC C.later (firstDecodeOC lo tags G aRoot hRoot) bytes)) fun d =>
  obindT (reaskL psB (jcBindBlockOC C.kOpen outer aRoot hRoot va vh C.allowZero)) fun r =>
  pbindT (reaskL psX (jcContextOC C.kOpen C.later r.2.1)) fun cx =>
  obindT (reaskL psF (firstBlockReplayOC lo tags G C.kOpen C.nttLog C.allowZero src cx r.2.2 aRoot hRoot d.1)) fun b2 =>
  obindT (laterChainT lo tags C.nttLog C.later d.1.w2Root b2 d.2 (ps₁ b2) ps₂ ps₃) fun terminal =>
  ofOC ((absTermOC r.1 terminal).bind fun t => .ret (some t))

/-- **Its untagged form is the block verifier**: run, log and budget are `towerVerifyOC`'s. -/
theorem toOC_towerVerifyT (tags : Role → MTag) (G : FirstGeo) (C : BlockCfg) (src : BlockSrc) (outer : Tr)
    (aRoot hRoot : Dig) (va vh : List Fp2) (bytes : List UInt8) (psD psB psX psF : List ℕ)
    (ps₁ ps₂ ps₃ : Batch → List ℕ) :
    toOC (towerVerifyT lo tags G C src outer aRoot hRoot va vh bytes psD psB psX psF ps₁ ps₂ ps₃)
      = towerVerifyOC lo tags G C src outer aRoot hRoot va vh bytes := by
  unfold towerVerifyT towerVerifyOC
  simp only [toOC_obindT, toOC_pbindT, toOC_reaskL, toOC_laterChainT, toOC_ofOC, jcOBind_eq_obind]

theorem run_towerVerifyT (Gr : QB L → Dig) (tags : Role → MTag) (G : FirstGeo) (C : BlockCfg) (src : BlockSrc)
    (outer : Tr) (aRoot hRoot : Dig) (va vh : List Fp2) (bytes : List UInt8) (psD psB psX psF : List ℕ)
    (ps₁ ps₂ ps₃ : Batch → List ℕ) :
    (towerVerifyT lo tags G C src outer aRoot hRoot va vh bytes psD psB psX psF ps₁ ps₂ ps₃).run Gr
      = (towerVerifyOC lo tags G C src outer aRoot hRoot va vh bytes).run Gr := by
  rw [← toOC_run, toOC_towerVerifyT]

/-- **The block verifier's twin is honest** when each part's list names the right points on the path taken. -/
theorem honest_towerVerifyT (Gr : QB L → Dig) (tags : Role → MTag) (G : FirstGeo) (C : BlockCfg) (src : BlockSrc)
    (outer : Tr) (aRoot hRoot : Dig) (va vh : List Fp2) (bytes : List UInt8) (psD psB psX psF : List ℕ)
    (ps₁ ps₂ ps₃ : Batch → List ℕ) (log : List (QB L))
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
    (h₂ : ∀ d b2 b3, (jcDecTowerOC C.later (firstDecodeOC lo tags G aRoot hRoot) bytes).run Gr = some d →
      (replayOC lo tags C.nttLog ⟨C.later.w2, C.later.w3⟩ d.1.w2Root b2 d.2.second).run Gr = some b3 →
      ReaskOk Gr (ps₂ b3) (replayOC lo tags C.nttLog ⟨C.later.w3, C.later.w4⟩ d.2.second.nextRoot b3 d.2.third) log)
    (h₃ : ∀ d b3 b4, (jcDecTowerOC C.later (firstDecodeOC lo tags G aRoot hRoot) bytes).run Gr = some d →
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
    (fun b3 hb3 => reaskOk_mono Gr _ _ log _ (h₂ d b2 b3 hd hb3) hp4)
    (fun b3 b4 _ hb4 => reaskOk_mono Gr _ _ log _ (h₃ d b3 b4 hd hb4) hp4),
    fun _ _ => honest_ofOC Gr _ _⟩

/-- **At most the terminal absorb's two fresh points** when every list is as long as its part's budget. -/
theorem rlog_towerVerifyT_le (Gr : QB L → Dig) (tags : Role → MTag) (G : FirstGeo) (C : BlockCfg) (src : BlockSrc)
    (outer : Tr) (aRoot hRoot : Dig) (va vh : List Fp2) (bytes : List UInt8) (psD psB psX psF : List ℕ)
    (ps₁ ps₂ ps₃ : Batch → List ℕ)
    (hlD : firstWB lo.bd G ≤ psD.length) (hlB : 8 + (va.length + vh.length) ≤ psB.length) (hlX : 4 ≤ psX.length)
    (hlF : firstRepB lo.bd G ≤ psF.length)
    (hl₁ : ∀ b, replayB lo.bd ⟨C.later.w2, C.later.w3⟩ ≤ (ps₁ b).length)
    (hl₂ : ∀ b, replayB lo.bd ⟨C.later.w3, C.later.w4⟩ ≤ (ps₂ b).length)
    (hl₃ : ∀ b, baseB lo.bd C.later.w4 ≤ (ps₃ b).length) :
    (rlog Gr (towerVerifyT lo tags G C src outer aRoot hRoot va vh bytes psD psB psX psF ps₁ ps₂ ps₃)).length ≤ 2 := by
  unfold towerVerifyT
  rw [rlog_obindT, rlog_reaskL_nil_of_bounded Gr _ _
    (jcDecTowerOC_bounded C.later _ _ (firstDecodeOC_bounded lo tags G aRoot hRoot) bytes) hlD, List.nil_append]
  cases (reaskL psD (jcDecTowerOC C.later (firstDecodeOC lo tags G aRoot hRoot) bytes)).run Gr with
  | none => simp
  | some d =>
    rw [Option.map_some, Option.getD_some, rlog_obindT,
      rlog_reaskL_nil_of_bounded Gr _ _ (jcBindBlockOC_bounded _ _ _ _ _ _ _) hlB, List.nil_append]
    cases (reaskL psB (jcBindBlockOC C.kOpen outer aRoot hRoot va vh C.allowZero)).run Gr with
    | none => simp
    | some r =>
      rw [Option.map_some, Option.getD_some, rlog_pbindT,
        rlog_reaskL_nil_of_bounded Gr _ _ (jcContextOC_bounded _ _ _) hlX, List.nil_append, rlog_obindT,
        rlog_reaskL_nil_of_bounded Gr _ _ (firstBlockReplayOC_bounded lo _ _ _ _ _ _ _ _ _ _ _) hlF,
        List.nil_append]
      cases (reaskL psF (firstBlockReplayOC lo tags G C.kOpen C.nttLog C.allowZero src
          ((reaskL psX (jcContextOC C.kOpen C.later r.2.1)).run Gr) r.2.2 aRoot hRoot d.1)).run Gr with
      | none => simp
      | some b2 =>
        rw [Option.map_some, Option.getD_some, rlog_obindT,
          rlog_laterChainT_nil lo Gr tags C.nttLog C.later d.1.w2Root b2 d.2 (ps₁ b2) ps₂ ps₃ (hl₁ b2) hl₂ hl₃,
          List.nil_append]
        cases (laterChainT lo tags C.nttLog C.later d.1.w2Root b2 d.2 (ps₁ b2) ps₂ ps₃).run Gr with
        | none => simp
        | some terminal =>
          rw [Option.map_some, Option.getD_some, rlog_ofOC]
          exact OC.length_queries_le Gr _ (2 + 0)
            (OC.Bounded.bind (absTermOC_bounded _ _) fun _ => jcRetB _)

end Verify

/-! ## 5. Fixture and failure fixture -/

section NonVac

/-- **Fixture**: an old column pair's positions, the A entry's `[0]` then the H entry's `[2]`, fit the pair's log
`[7, 9]` in the log `[7, 8, 9]` (a W2 entry between). -/
theorem ncPair : ListOk ([0] ++ [2]) ([7] ++ [9]) [7, 8, 9] :=
  listOk_append [0] [2] [7] [9] [7, 8, 9] rfl (listOk_range 0 [7] [7, 8, 9] (by decide))
    (listOk_range 2 [9] [7, 8, 9] (by decide))

/-- **Failure control**: the H list named first does not fit. -/
theorem ncPair_swapped : ¬ ListOk ([2] ++ [0]) ([7] ++ [9]) [7, 8, 9] := by
  intro h
  have := (h 0 (by decide) (by decide)).2
  revert this
  decide

/-- **Non-vacuity**: an old column pair's A-then-H positions fit its log; the failure control: the swapped order
does not. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := List ℕ × List ℕ
  premises ps := ps = ([0], [2])
  honestAccepts ps := ListOk (ps.1 ++ ps.2) ([7] ++ [9]) [7, 8, 9] ∧ ¬ ListOk (ps.2 ++ ps.1) ([7] ++ [9]) [7, 8, 9]

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨([0], [2]), rfl, ncPair, ncPair_swapped⟩

end NonVac

end ZK60.Lib.SegmentRun.JPrivacy.B1TOCBlock
