/-
Route (b1), D110: the joint tower prover's re-runs of its first joint rung (`QLJoint.firstJointOC`) and of the whole
joint verifier (`QLJoint.jointVerifyXOC`), tagged as re-queries.

The joint prover (`QLTowerB.produceJointTowerOC`) binds, folds (its prefix `jointStartOC`, then the rounds), commits W2,
absorbs the W2 root, draws the positions, reads the source columns from the stored joint source tree, then re-runs the
first joint rung `firstJointOC` on its own proof, builds the suffix, and re-runs the whole joint verifier. Here:

* a correction to the later-rung twin (`B1TOCReplay.replayOC_reaskOk`): there the transcript part is named by ONE
  contiguous block `o, o + 1, …`, but in the prover's fresh log the next rung's commitment lies between the fold rounds
  and the next-root absorb. **`replayOC_reaskOkL`** takes any list `pt` fitting the transcript part (`ListOk`), e.g.
  three blocks joined by `listOk_append`; the old lemma is the case of one block;
* the source column loop: `srcColsOC_length_of_some`, **`srcColsOC_reaskOk`** (each opened source column re-asks the
  joint source tree's leaf and path);
* the first joint rung: `fjFold`, `fjAb`, `fjPQ` (transcript part), `fjTail` (the `T3` absorbs and the BAT draws, never
  asked before: fresh), `fjQ`, **`firstJointOC_queries_prefix`**, **`firstJointOC_reaskOk`** (any list fitting the
  transcript part, then the source columns; the tail past the list fresh);
* the joint verifier's twin **`jointVerifyXT`** (the bind, the first joint rung and the later chain re-asked by lists,
  `B1TOCChain.laterChainT`; the terminal absorb fresh), `toOC_jointVerifyXT` (its untagged form IS `jointVerifyXOC`,
  so run, log and budget are the verifier's), **`honest_jointVerifyXT`**, **`rlog_jointVerifyXT_le`** (lists as long
  as the budgets: at most the terminal absorb's two fresh points).

Fixture: positions `0, 2` fit a transcript part `[7, 9]` split by a commitment `8` in the log `[7, 8, 9]`; failure
control: the contiguous block `0, 1` does not fit.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.QLJoint
import ZK60Formal.Lib.SegmentRun.JPrivacy.B1TOCChain

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000

namespace ZK60.Lib.SegmentRun.JPrivacy.B1TOCJoint

open ZK60 ZK60.Exec
open ZK60.J.Run
open ZK60.B6b.TowerExec
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)
open ZK60.Lib.SegmentRun.JPrivacy.QLBase (obind queries_ret)
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (LeafOC)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule)
open ZK60.Lib.SegmentRun.JPrivacy.QLCommit (treeOC)
open ZK60.Lib.SegmentRun.JPrivacy.QLAuth (authOC laterColsOC replayOC replayOC_bounded replayB verifyBaseOC
  verifyBaseOC_bounded baseB laterChainOC)
open ZK60.Lib.SegmentRun.JPrivacy.QLJoint (bindJOC bindJOC_bounded bindJB srcStep srcColsOC jfHeadOps firstJointOC
  firstJointOC_bounded firstJB absTermOC absTermOC_bounded jointVerifyXOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermPrim
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermRung
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermReplay
open ZK60.Lib.SegmentRun.JRunSoundClosure.SlotRep (jcAbOC)
open ZK60.Lib.SegmentRun.JTowerSound.FirstJointJCov (jointT3Ops)
open ZK60.Lib.SegmentRun.JPrivacy.B1Tagged
open ZK60.Lib.SegmentRun.JPrivacy.B1Tagged.TOC
open ZK60.Lib.SegmentRun.JPrivacy.B1TOCCommit (leafF)
open ZK60.Lib.SegmentRun.JPrivacy.B1TOCAuth (b1QBInhabited reaskOk_bind_ret)
open ZK60.Lib.SegmentRun.JPrivacy.B1TOCCols (OpenOk colsPs authPsG authOC_queries_length authOC_reaskOkG
  colLeaf_length)
open ZK60.Lib.SegmentRun.JPrivacy.B1TOCBase (ListOk listOk_append listOk_range reaskOk_of_prefix getD_map_prefix
  jcOGuard_queries_prefix jcOBind_queries jcOBind_ret_queries)
open ZK60.Lib.SegmentRun.JPrivacy.B1TOCReplay (listOk_append_of_le rpPQ rpQ_eq rpFold rpAb replayOC_queries_prefix
  laterColsOC_length_of_some)
open ZK60.Lib.SegmentRun.JPrivacy.B1TOCCols (laterColsOC_reaskOk)
open ZK60.Lib.SegmentRun.JPrivacy.B1TOCChain (laterChainT toOC_laterChainT honest_laterChainT rlog_laterChainT_nil
  jcOBind_eq_obind)

/-! ## 1. The later rung's re-run at any list fitting its transcript part -/

section Replay

variable {L : ℕ} {lr : LeafRule} (lo : LeafOC lr L)

/-- **The later rung's re-run at any list fitting its transcript part** (the prover's fresh log holds that part in
several blocks: the next rung's commitment lies between the fold rounds and the next-root absorb). -/
theorem replayOC_reaskOkL (G : QB L → Dig) (tags : Role → MTag) (nttLog : ℕ) (T : Trans) (root : Dig) (b : Batch)
    (p : LaterP) (r1 : Fp2 × Tr) (r2 : List Fp2 × Fp2 × Tr × List Fp2) (r3 : List ℕ × Tr)
    (hd : (jcDrawFieldOC ((jcLaterT0OC T root b p).run G) b.allowZero).run G = some r1)
    (hf : (rpFold T b p r1).run G = some r2)
    (hcI : (jcChIdxOC ((rpAb p r2).run G) T.src.checks T.src.domain).run G = some r3)
    (pt : List ℕ) (log : List (QB L)) (hptl : pt.length = (rpPQ G T root b p r1 r2).length)
    (hpt : ListOk pt (rpPQ G T root b p r1 r2) log)
    (enc : List (Array Fp)) (salts : ℕ → Dig) (c : ℕ)
    (hc : ∀ i < T.src.domain, (OC.queries G (leafF lo (tags T.src.role) enc salts i)).length = c) (h64 : 64 ≤ L)
    (off : ℕ)
    (hlog : ∀ x q, (OC.queries G (treeOC lo (tags T.src.role) T.src enc salts))[x]? = some q →
      log[off + x]? = some q)
    (hcols : ∀ x ∈ List.zip r3.1 p.cols,
      OpenOk enc salts T.src ((treeOC lo (tags T.src.role) T.src enc salts).run G) x.1 x.2.col) :
    ReaskOk G (pt ++ colsPs c T.src off ((treeOC lo (tags T.src.role) T.src enc salts).run G) (List.zip r3.1 p.cols))
      (replayOC lo tags nttLog T root b p) log := by
  refine reaskOk_of_prefix G _ _ _ log (rpQ_eq lo G tags T root b p r1 r2 r3 hd hf hcI ▸
    replayOC_queries_prefix lo G tags nttLog T root b p) ?_
  refine listOk_append _ _ _ _ log hptl hpt ?_
  have hcols' := laterColsOC_reaskOk lo G tags T root r2.1 enc salts c hc h64 off log hlog _ hcols
  cases hr : (laterColsOC lo tags T root r2.1 (List.zip r3.1 p.cols)).run G with
  | none =>
    rw [Option.map_none, Option.getD_none, List.append_nil]
    exact hcols'
  | some gens =>
    refine listOk_append_of_le _ _ _ log ?_ hcols'
    rw [laterColsOC_length_of_some lo G tags T root r2.1 off _ c h64 _
      (fun x hx => colLeaf_length lo G _ T.src enc salts c hc _ x.1 x.2.col (hcols x hx)) gens hr]

/-- The old lemma's single block is one such list. -/
theorem listOk_block {Q : Type} [Inhabited Q] (o : ℕ) (q log : List Q) (h : ∀ i < q.length, log[o + i]? = q[i]?) :
    ((List.range q.length).map (o + ·)).length = q.length ∧ ListOk ((List.range q.length).map (o + ·)) q log :=
  ⟨by simp, listOk_range o q log h⟩

end Replay

/-! ## 2. The source column loop -/

section Src

variable {L : ℕ} {lr : LeafRule} (lo : LeafOC lr L)

/-- **The source column loop's twin is honest** when every column is the honest opening of the joint source tree. -/
theorem srcColsOC_reaskOk (G : QB L → Dig) (tags : Role → MTag) (s : Shp) (root : Dig) (point : List Fp2)
    (enc : List (Array Fp)) (salts : ℕ → Dig) (c : ℕ)
    (hc : ∀ i < s.domain, (OC.queries G (leafF lo (tags s.role) enc salts i)).length = c) (h64 : 64 ≤ L)
    (off : ℕ) (log : List (QB L))
    (hlog : ∀ x q, (OC.queries G (treeOC lo (tags s.role) s enc salts))[x]? = some q → log[off + x]? = some q) :
    ∀ xs : List (ℕ × Opened),
      (∀ x ∈ xs, OpenOk enc salts s ((treeOC lo (tags s.role) s enc salts).run G) x.1 x.2.col) →
      ReaskOk G (colsPs c s off ((treeOC lo (tags s.role) s enc salts).run G) xs)
        (srcColsOC lo tags s root point xs) log
  | [], _ => reaskOk_of_queries_nil G _ _ log rfl
  | x :: xs, h => by
    have hx := h x (by simp)
    rw [srcColsOC, colsPs, List.flatMap_cons]
    refine reaskOk_bind G _ _ _ _ log
      (authOC_queries_length lo G tags s root x.1 off x.2.col _ c
        (colLeaf_length lo G _ s enc salts c hc _ x.1 x.2.col hx) h64)
      (authOC_reaskOkG lo G tags s root enc salts c hc h64 x.1 off x.2.col log hlog hx) ?_
    split
    · exact reaskOk_of_queries_nil G _ _ log rfl
    · exact reaskOk_bind_ret G _ _ _ log
        (srcColsOC_reaskOk G tags s root point enc salts c hc h64 off log hlog xs fun y hy => h y (by simp [hy]))

/-- **A source column loop that completes asks exactly its guarded positions.** -/
theorem srcColsOC_length_of_some (G : QB L → Dig) (tags : Role → MTag) (s : Shp) (root : Dig)
    (point : List Fp2) (off : ℕ) (lv : List (Array Dig)) (c : ℕ) (h64 : 64 ≤ L) :
    ∀ (xs : List (ℕ × Opened)),
      (∀ x ∈ xs, (OC.queries G (QLTree.colLeafOC lo (tags s.role) x.2.col.words x.2.col.salt)).length = c) →
      ∀ gens, (srcColsOC lo tags s root point xs).run G = some gens →
        (colsPs c s off lv xs).length = (OC.queries G (srcColsOC lo tags s root point xs)).length
  | [], _, _, _ => rfl
  | x :: xs, hcl, gens, hrun => by
    rw [srcColsOC] at hrun ⊢
    rw [OC.run_bind] at hrun
    rw [colsPs, List.flatMap_cons, OC.queries_bind, List.length_append, List.length_append,
      ← authOC_queries_length lo G tags s root x.1 off x.2.col lv c (hcl x (by simp)) h64]
    congr 1
    revert hrun
    generalize (authOC lo tags s root x.1 x.2.col).run G = ok
    intro hrun
    split at hrun
    · simp [OC.run] at hrun
    · next y _ =>
      rw [OC.run_bind] at hrun
      cases hr : (srcColsOC lo tags s root point xs).run G with
      | none => rw [hr] at hrun; simp [OC.run] at hrun
      | some r =>
        rw [OC.queries_bind, queries_ret, List.append_nil]
        exact srcColsOC_length_of_some G tags s root point off lv c h64 xs (fun z hz => hcl z (by simp [hz])) r hr

end Src

/-! ## 3. The first joint rung's log -/

section First

variable {L : ℕ} {lr : LeafRule} (lo : LeafOC lr L)

/-- The joint fold rounds at `ε`'s draw. -/
def fjFold (fr : LaterP) (tgt : Fp2) (r1 : Fp2 × Tr) : OC (QB L) Dig (Option (List Fp2 × Fp2 × Tr × List Fp2)) :=
  jcFoldRoundsOC fr.fold.rounds [] (fr.fold.maskSum.add (r1.1.mul tgt)) r1.2 []

/-- The W2-root absorb at the fold's result. -/
def fjAb (fr : LaterP) (r2 : List Fp2 × Fp2 × Tr × List Fp2) : OC (QB L) Dig Tr :=
  jcAbOC r2.2.2.1 (ascii "joint-classifier-w2-root-before-source-columns") fr.nextRoot.toList

/-- **The transcript part** of the first joint rung at the honest draws (`ε`, the fold). -/
def fjPQ (G : QB L → Dig) (s : Shp) (child : Tr) (tgt : Fp2) (fr : LaterP) (r1 : Fp2 × Tr)
    (r2 : List Fp2 × Fp2 × Tr × List Fp2) : List (QB L) :=
  OC.queries G (jOpsOC child (jfHeadOps tgt fr.fold.maskSum)) ++
    (OC.queries G (jcDrawFieldOC ((jOpsOC child (jfHeadOps tgt fr.fold.maskSum)).run G) true) ++
      (OC.queries G (fjFold fr tgt r1) ++ (OC.queries G (fjAb fr r2) ++
        OC.queries G (jcChIdxOC ((fjAb fr r2).run G) s.checks s.domain))))

/-- The tail's log (`T3` and the BAT draws): queries the prover asks for the first time in this rung. -/
def fjTail (G : QB L → Dig) (r2 : List Fp2 × Fp2 × Tr × List Fp2) (r3 : List ℕ × Tr)
    (gens : List (ℕ × Fp2 × Fp2)) : List (QB L) :=
  OC.queries G (jOpsOC r3.2 (jointT3Ops r2.2.1 gens)) ++
    OC.queries G (jcDrawsOC ((jOpsOC r3.2 (jointT3Ops r2.2.1 gens)).run G)
      (ascii "joint-classifier-w2-bat-weights") r2.2.1 gens true)

/-- **The first joint rung's log when every guard passes.** -/
def fjQ (G : QB L → Dig) (tags : Role → MTag) (s : Shp) (root : Dig) (child : Tr) (tgt : Fp2) (fr : LaterP) :
    List (QB L) :=
  OC.queries G (jOpsOC child (jfHeadOps tgt fr.fold.maskSum)) ++
    (OC.queries G (jcDrawFieldOC ((jOpsOC child (jfHeadOps tgt fr.fold.maskSum)).run G) true) ++
    (((jcDrawFieldOC ((jOpsOC child (jfHeadOps tgt fr.fold.maskSum)).run G) true).run G).map fun r1 =>
      OC.queries G (fjFold fr tgt r1) ++ (((fjFold fr tgt r1).run G).map fun r2 =>
        OC.queries G (fjAb fr r2) ++ (OC.queries G (jcChIdxOC ((fjAb fr r2).run G) s.checks s.domain) ++
          (((jcChIdxOC ((fjAb fr r2).run G) s.checks s.domain).run G).map fun r3 =>
            OC.queries G (srcColsOC lo tags s root r2.1 (List.zip r3.1 fr.cols)) ++
              (((srcColsOC lo tags s root r2.1 (List.zip r3.1 fr.cols)).run G).map fun gens =>
                fjTail G r2 r3 gens).getD []).getD [])).getD []).getD [])

/-- **On every oracle the first joint rung's log is a prefix of `fjQ`** (at the claim batch's target). -/
theorem firstJointOC_queries_prefix (G : QB L → Dig) (tags : Role → MTag) (C : JointCfg) (sites : List SiteJ)
    (child : Tr) (ws : List Fp2) (root : Dig) (fr : LaterP) (tgt : Fp2) (ts : List WTerm)
    (hcb : claimBatch C.geo.src.rowVars C.geo.src.width true [(0, sites.map fun c => (c.terms, c.value))] ws
      = some (tgt, ts)) :
    OC.queries G (firstJointOC lo tags C sites child ws root fr) <+: fjQ lo G tags C.geo.src root child tgt fr := by
  unfold firstJointOC
  refine jcOGuard_queries_prefix G _ _ _ fun _ => ?_
  rw [hcb]
  dsimp only
  refine jcOGuard_queries_prefix G _ _ _ fun _ => jcOGuard_queries_prefix G _ _ _ fun _ => ?_
  rw [OC.queries_bind]
  refine (List.prefix_append_right_inj _).mpr ?_
  rw [jcOBind_queries]
  refine (List.prefix_append_right_inj _).mpr ?_
  refine getD_map_prefix _ _ _ fun r1 => ?_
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

theorem fjQ_eq (G : QB L → Dig) (tags : Role → MTag) (s : Shp) (root : Dig) (child : Tr) (tgt : Fp2) (fr : LaterP)
    (r1 : Fp2 × Tr) (r2 : List Fp2 × Fp2 × Tr × List Fp2) (r3 : List ℕ × Tr)
    (hd : (jcDrawFieldOC ((jOpsOC child (jfHeadOps tgt fr.fold.maskSum)).run G) true).run G = some r1)
    (hf : (fjFold fr tgt r1).run G = some r2)
    (hc : (jcChIdxOC ((fjAb fr r2).run G) s.checks s.domain).run G = some r3) :
    fjQ lo G tags s root child tgt fr = fjPQ G s child tgt fr r1 r2 ++
      (OC.queries G (srcColsOC lo tags s root r2.1 (List.zip r3.1 fr.cols)) ++
        (((srcColsOC lo tags s root r2.1 (List.zip r3.1 fr.cols)).run G).map fun gens =>
          fjTail G r2 r3 gens).getD []) := by
  unfold fjQ fjPQ
  rw [hd, Option.map_some, Option.getD_some, hf, Option.map_some, Option.getD_some, hc, Option.map_some,
    Option.getD_some]
  simp only [List.append_assoc]

/-- **The first joint rung's twin is honest**: any list fitting the transcript part (the prover's head and `ε`, its
fold rounds, its W2-root absorb and positions), then the source columns at the joint source tree; the tail past the
list (`T3`, the BAT draws) is fresh. -/
theorem firstJointOC_reaskOk (G : QB L → Dig) (tags : Role → MTag) (C : JointCfg) (sites : List SiteJ)
    (child : Tr) (ws : List Fp2) (root : Dig) (fr : LaterP) (tgt : Fp2) (ts : List WTerm)
    (hcb : claimBatch C.geo.src.rowVars C.geo.src.width true [(0, sites.map fun c => (c.terms, c.value))] ws
      = some (tgt, ts))
    (r1 : Fp2 × Tr) (r2 : List Fp2 × Fp2 × Tr × List Fp2) (r3 : List ℕ × Tr)
    (hd : (jcDrawFieldOC ((jOpsOC child (jfHeadOps tgt fr.fold.maskSum)).run G) true).run G = some r1)
    (hf : (fjFold fr tgt r1).run G = some r2)
    (hcI : (jcChIdxOC ((fjAb fr r2).run G) C.geo.src.checks C.geo.src.domain).run G = some r3)
    (pt : List ℕ) (log : List (QB L)) (hptl : pt.length = (fjPQ G C.geo.src child tgt fr r1 r2).length)
    (hpt : ListOk pt (fjPQ G C.geo.src child tgt fr r1 r2) log)
    (enc : List (Array Fp)) (salts : ℕ → Dig) (c : ℕ)
    (hc : ∀ i < C.geo.src.domain, (OC.queries G (leafF lo (tags C.geo.src.role) enc salts i)).length = c)
    (h64 : 64 ≤ L) (off : ℕ)
    (hlog : ∀ x q, (OC.queries G (treeOC lo (tags C.geo.src.role) C.geo.src enc salts))[x]? = some q →
      log[off + x]? = some q)
    (hcols : ∀ x ∈ List.zip r3.1 fr.cols,
      OpenOk enc salts C.geo.src ((treeOC lo (tags C.geo.src.role) C.geo.src enc salts).run G) x.1 x.2.col) :
    ReaskOk G (pt ++ colsPs c C.geo.src off ((treeOC lo (tags C.geo.src.role) C.geo.src enc salts).run G)
        (List.zip r3.1 fr.cols))
      (firstJointOC lo tags C sites child ws root fr) log := by
  refine reaskOk_of_prefix G _ _ _ log (fjQ_eq lo G tags C.geo.src root child tgt fr r1 r2 r3 hd hf hcI ▸
    firstJointOC_queries_prefix lo G tags C sites child ws root fr tgt ts hcb) ?_
  refine listOk_append _ _ _ _ log hptl hpt ?_
  have hcols' := srcColsOC_reaskOk lo G tags C.geo.src root r2.1 enc salts c hc h64 off log hlog _ hcols
  cases hr : (srcColsOC lo tags C.geo.src root r2.1 (List.zip r3.1 fr.cols)).run G with
  | none =>
    rw [Option.map_none, Option.getD_none, List.append_nil]
    exact hcols'
  | some gens =>
    refine listOk_append_of_le _ _ _ log ?_ hcols'
    rw [srcColsOC_length_of_some lo G tags C.geo.src root r2.1 off _ c h64 _
      (fun x hx => colLeaf_length lo G _ C.geo.src enc salts c hc _ x.1 x.2.col (hcols x hx)) gens hr]

end First

/-! ## 4. The joint verifier's twin -/

section Verify

variable {L : ℕ} {lr : LeafRule} (lo : LeafOC lr L)

/-- **The joint verifier's twin**: the bind, the first joint rung and the later chain re-asked by lists (the later
lists read the values passed on); the terminal absorb fresh. -/
def jointVerifyXT (tags : Role → MTag) (C : JointCfg) (outer : Tr) (root : Dig) (sites : List SiteJ)
    (bytes : List UInt8) (psB : List ℕ) (psF : Tr × Tr × List Fp2 → List ℕ) (ps₁ ps₂ ps₃ : Batch → List ℕ) :
    TOC (QB L) Dig (Option Tr) :=
  match decodeJoint C.geo bytes with
  | none => TOC.ret none
  | some (fr, tail) =>
    obindT (reaskL psB (bindJOC C.kJoint C.geo C.evalSites outer root sites)) fun r =>
    obindT (reaskL (psF r) (firstJointOC lo tags C sites r.2.1 r.2.2 root fr)) fun b2 =>
    obindT (laterChainT lo tags C.nttLog C.geo.later fr.nextRoot b2 tail (ps₁ b2) ps₂ ps₃) fun terminal =>
    ofOC ((absTermOC r.1 terminal).bind fun t => .ret (some t))

/-- **Its untagged form is the joint verifier**: run, log and budget are `jointVerifyXOC`'s. -/
theorem toOC_jointVerifyXT (tags : Role → MTag) (C : JointCfg) (outer : Tr) (root : Dig) (sites : List SiteJ)
    (bytes : List UInt8) (psB : List ℕ) (psF : Tr × Tr × List Fp2 → List ℕ) (ps₁ ps₂ ps₃ : Batch → List ℕ) :
    toOC (jointVerifyXT lo tags C outer root sites bytes psB psF ps₁ ps₂ ps₃)
      = jointVerifyXOC lo tags C outer root sites bytes := by
  unfold jointVerifyXT jointVerifyXOC
  cases decodeJoint C.geo bytes with
  | none => rfl
  | some d =>
    obtain ⟨fr, tail⟩ := d
    dsimp only
    simp only [toOC_obindT, toOC_reaskL, toOC_laterChainT, toOC_ofOC, jcOBind_eq_obind]

theorem run_jointVerifyXT (G : QB L → Dig) (tags : Role → MTag) (C : JointCfg) (outer : Tr) (root : Dig)
    (sites : List SiteJ) (bytes : List UInt8) (psB : List ℕ) (psF : Tr × Tr × List Fp2 → List ℕ)
    (ps₁ ps₂ ps₃ : Batch → List ℕ) :
    (jointVerifyXT lo tags C outer root sites bytes psB psF ps₁ ps₂ ps₃).run G
      = (jointVerifyXOC lo tags C outer root sites bytes).run G := by
  rw [← toOC_run, toOC_jointVerifyXT]

/-- **The joint verifier's twin is honest** when each part's list names the right points on the path taken. -/
theorem honest_jointVerifyXT (G : QB L → Dig) (tags : Role → MTag) (C : JointCfg) (outer : Tr) (root : Dig)
    (sites : List SiteJ) (bytes : List UInt8) (psB : List ℕ) (psF : Tr × Tr × List Fp2 → List ℕ)
    (ps₁ ps₂ ps₃ : Batch → List ℕ) (log : List (QB L)) (fr : LaterP) (tail : LaterTail)
    (hdec : decodeJoint C.geo bytes = some (fr, tail))
    (hB : ReaskOk G psB (bindJOC C.kJoint C.geo C.evalSites outer root sites) log)
    (hF : ∀ r, (bindJOC C.kJoint C.geo C.evalSites outer root sites).run G = some r →
      ReaskOk G (psF r) (firstJointOC lo tags C sites r.2.1 r.2.2 root fr) log)
    (h₁ : ∀ r b2, (bindJOC C.kJoint C.geo C.evalSites outer root sites).run G = some r →
      (firstJointOC lo tags C sites r.2.1 r.2.2 root fr).run G = some b2 →
      ReaskOk G (ps₁ b2) (replayOC lo tags C.nttLog ⟨C.geo.later.w2, C.geo.later.w3⟩ fr.nextRoot b2 tail.second) log)
    (h₂ : ∀ r b2 b3, (bindJOC C.kJoint C.geo C.evalSites outer root sites).run G = some r →
      (firstJointOC lo tags C sites r.2.1 r.2.2 root fr).run G = some b2 →
      (replayOC lo tags C.nttLog ⟨C.geo.later.w2, C.geo.later.w3⟩ fr.nextRoot b2 tail.second).run G = some b3 →
      ReaskOk G (ps₂ b3) (replayOC lo tags C.nttLog ⟨C.geo.later.w3, C.geo.later.w4⟩ tail.second.nextRoot b3
        tail.third) log)
    (h₃ : ∀ r b2 b3 b4, (bindJOC C.kJoint C.geo C.evalSites outer root sites).run G = some r →
      (firstJointOC lo tags C sites r.2.1 r.2.2 root fr).run G = some b2 →
      (replayOC lo tags C.nttLog ⟨C.geo.later.w2, C.geo.later.w3⟩ fr.nextRoot b2 tail.second).run G = some b3 →
      (replayOC lo tags C.nttLog ⟨C.geo.later.w3, C.geo.later.w4⟩ tail.second.nextRoot b3 tail.third).run G
        = some b4 →
      ReaskOk G (ps₃ b4) (verifyBaseOC lo tags C.geo.later.w4 tail.third.nextRoot b4 tail.base) log) :
    Honest G (jointVerifyXT lo tags C outer root sites bytes psB psF ps₁ ps₂ ps₃) log := by
  unfold jointVerifyXT
  rw [hdec]
  dsimp only
  rw [honest_obindT]
  refine ⟨honest_reaskL G _ _ log hB, fun r hr => ?_⟩
  rw [run_reaskL] at hr
  rw [honest_obindT]
  refine ⟨honest_reaskL G _ _ _ (reaskOk_mono G _ _ log _ (hF r hr) (List.prefix_append _ _)), fun b2 hb2 => ?_⟩
  rw [run_reaskL] at hb2
  rw [honest_obindT]
  have hpre : log <+: log ++ rlog G (reaskL psB (bindJOC C.kJoint C.geo C.evalSites outer root sites))
      ++ rlog G (reaskL (psF r) (firstJointOC lo tags C sites r.2.1 r.2.2 root fr)) :=
    (List.prefix_append log _).trans (List.prefix_append _ _)
  refine ⟨honest_laterChainT lo G tags C.nttLog C.geo.later fr.nextRoot b2 tail (ps₁ b2) ps₂ ps₃ _
    (reaskOk_mono G _ _ log _ (h₁ r b2 hr hb2) hpre)
    (fun b3 hb3 => reaskOk_mono G _ _ log _ (h₂ r b2 b3 hr hb2 hb3) hpre)
    (fun b3 b4 hb3 hb4 => reaskOk_mono G _ _ log _ (h₃ r b2 b3 b4 hr hb2 hb3 hb4) hpre),
    fun _ _ => honest_ofOC G _ _⟩

/-- A refused decode is honest (no query). -/
theorem honest_jointVerifyXT_none (G : QB L → Dig) (tags : Role → MTag) (C : JointCfg) (outer : Tr) (root : Dig)
    (sites : List SiteJ) (bytes : List UInt8) (psB : List ℕ) (psF : Tr × Tr × List Fp2 → List ℕ)
    (ps₁ ps₂ ps₃ : Batch → List ℕ) (log : List (QB L)) (hdec : decodeJoint C.geo bytes = none) :
    Honest G (jointVerifyXT lo tags C outer root sites bytes psB psF ps₁ ps₂ ps₃) log := by
  unfold jointVerifyXT
  rw [hdec]
  trivial

/-- **At most the terminal absorb's two fresh points** when every list is as long as its part's budget. -/
theorem rlog_jointVerifyXT_le (G : QB L → Dig) (tags : Role → MTag) (C : JointCfg) (outer : Tr) (root : Dig)
    (sites : List SiteJ) (bytes : List UInt8) (psB : List ℕ) (psF : Tr × Tr × List Fp2 → List ℕ)
    (ps₁ ps₂ ps₃ : Batch → List ℕ)
    (hlB : bindJB sites ≤ psB.length) (hlF : ∀ r, firstJB lo.bd C.geo.src ≤ (psF r).length)
    (hl₁ : ∀ b, replayB lo.bd ⟨C.geo.later.w2, C.geo.later.w3⟩ ≤ (ps₁ b).length)
    (hl₂ : ∀ b, replayB lo.bd ⟨C.geo.later.w3, C.geo.later.w4⟩ ≤ (ps₂ b).length)
    (hl₃ : ∀ b, baseB lo.bd C.geo.later.w4 ≤ (ps₃ b).length) :
    (rlog G (jointVerifyXT lo tags C outer root sites bytes psB psF ps₁ ps₂ ps₃)).length ≤ 2 := by
  unfold jointVerifyXT
  cases decodeJoint C.geo bytes with
  | none => simp [rlog]
  | some d =>
    obtain ⟨fr, tail⟩ := d
    dsimp only
    rw [rlog_obindT, rlog_reaskL_nil_of_bounded G _ _ (bindJOC_bounded _ _ _ _ _ _) hlB, List.nil_append]
    cases (reaskL psB (bindJOC C.kJoint C.geo C.evalSites outer root sites)).run G with
    | none => simp
    | some r =>
      rw [Option.map_some, Option.getD_some, rlog_obindT,
        rlog_reaskL_nil_of_bounded G _ _ (firstJointOC_bounded lo _ _ _ _ _ _ _) (hlF r), List.nil_append]
      cases (reaskL (psF r) (firstJointOC lo tags C sites r.2.1 r.2.2 root fr)).run G with
      | none => simp
      | some b2 =>
        rw [Option.map_some, Option.getD_some, rlog_obindT,
          rlog_laterChainT_nil lo G tags C.nttLog C.geo.later fr.nextRoot b2 tail (ps₁ b2) ps₂ ps₃ (hl₁ b2) hl₂ hl₃,
          List.nil_append]
        cases (laterChainT lo tags C.nttLog C.geo.later fr.nextRoot b2 tail (ps₁ b2) ps₂ ps₃).run G with
        | none => simp
        | some terminal =>
          rw [Option.map_some, Option.getD_some, rlog_ofOC]
          exact OC.length_queries_le G _ (2 + 0)
            (OC.Bounded.bind (absTermOC_bounded _ _) fun _ => jcRetB _)

end Verify

/-! ## 5. Fixture and failure fixture -/

section NonVac

/-- **Fixture**: positions `0, 2` fit the transcript part `[7, 9]`, split in the log `[7, 8, 9]` by a commitment. -/
theorem ncSplit : ListOk [0, 2] [7, 9] [7, 8, 9] :=
  listOk_append [0] [2] [7] [9] [7, 8, 9] rfl (listOk_range 0 [7] [7, 8, 9] (by decide))
    (listOk_range 2 [9] [7, 8, 9] (by decide))

/-- **Failure control**: the contiguous block `0, 1` (the old lemma's only shape) does not fit. -/
theorem ncSplit_block : ¬ ListOk ((List.range 2).map (0 + ·)) [7, 9] [7, 8, 9] := by
  intro h
  have := (h 1 (by decide) (by decide)).2
  revert this
  decide

/-- **Non-vacuity**: a transcript part split by a commitment fits the list `0, 2`; the failure control: the single
contiguous block does not. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := List ℕ
  premises ps := ps = [0, 2]
  honestAccepts ps := ListOk ps [7, 9] [7, 8, 9] ∧ ¬ ListOk ((List.range 2).map (0 + ·)) [7, 9] [7, 8, 9]

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨[0, 2], rfl, ncSplit, ncSplit_block⟩

end NonVac

end ZK60.Lib.SegmentRun.JPrivacy.B1TOCJoint
