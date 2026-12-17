/-
Route (b1), D110: the prover's re-run of the BASE check (`QLAuth.verifyBaseOC`), tagged as re-queries.

`QLTowerP.proveBaseLineOC` commits the BASE mask, asks the transcript (four absorbs, `λ`, two absorbs, the positions),
reads the columns from the two stored trees, then re-runs `verifyBaseOC` on its own proof. The re-run asks again the
same transcript inputs (the same computations on the same values) and authenticates the columns against the two
committed trees. Here:

* list positions: `ListOk ps Q log` (the listed positions of `log` hold `Q`), `listOk_append`, `listOk_range` (a
  contiguous block), **`reaskOk_of_prefix`** (a computation whose log is a prefix of `Q` is re-asked honestly by a list
  fitting `Q`: guards that refuse early only shorten the log);
* `vbQ` (the BASE check's log when every guard passes: the transcript, then the columns) and
  **`verifyBaseOC_queries_prefix`**: on every oracle the BASE check's log is a prefix of `vbQ`;
* **`verifyBaseOC_reaskOk`**: if the transcript part `PQ` of `vbQ` sits at the prover's log positions `o, o + 1, …`
  (the prover asked the same computations there) and every opened data / mask column is the honest opening of its
  committed tree, the twin `reaskL ((range |PQ|).map (o + ·) ++ baseColsPs …) (verifyBaseOC …)` is honest, so the
  re-run adds no fresh point.

Fixture: `ListOk` of a contiguous block (positions `3, 4` holding the log's entries `3, 4`); failure control: the block
shifted by one does not fit.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.B1TOCCols

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000

namespace ZK60.Lib.SegmentRun.JPrivacy.B1TOCBase

open ZK60 ZK60.Exec
open ZK60.J.Run
open ZK60.B6b.TowerExec (Role Shp Col Batch BaseP BaseCol)
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)
open ZK60.Lib.SegmentRun.JPrivacy.QLBase (queries_ret)
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (LeafOC)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule)
open ZK60.Lib.SegmentRun.JPrivacy.QLCommit (treeOC)
open ZK60.Lib.SegmentRun.JPrivacy.QLAuth (baseColsOC verifyBaseOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermPrim
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermReplay (jcOBind jcOGuard)
open ZK60.Lib.SegmentRun.JPrivacy.B1Tagged.TOC (ReaskOk)
open ZK60.Lib.SegmentRun.JPrivacy.B1TOCCommit (leafF)
open ZK60.Lib.SegmentRun.JPrivacy.B1TOCAuth (b1QBInhabited)
open ZK60.Lib.SegmentRun.JPrivacy.B1TOCCols (OpenOk baseColsPs baseColsOC_reaskOk)

/-! ## 1. Positions reading a list -/

section List

variable {Q : Type} [Inhabited Q]

/-- **The listed positions of `log` hold `Q`** (on the indices both cover). -/
def ListOk (ps : List ℕ) (q : List Q) (log : List Q) : Prop :=
  ∀ i (hi : i < ps.length), i < q.length → ps[i] < log.length ∧ log.getD ps[i] default = q.getD i default

theorem listOk_append (ps₁ ps₂ : List ℕ) (q₁ q₂ log : List Q) (hlen : ps₁.length = q₁.length)
    (h₁ : ListOk ps₁ q₁ log) (h₂ : ListOk ps₂ q₂ log) : ListOk (ps₁ ++ ps₂) (q₁ ++ q₂) log := by
  intro i hi hiq
  by_cases hi1 : i < ps₁.length
  · have h := h₁ i hi1 (by omega)
    rw [List.getElem_append_left hi1]
    refine ⟨h.1, ?_⟩
    rw [h.2, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]
  · have hi2 : i - ps₁.length < ps₂.length := by rw [List.length_append] at hi; omega
    have h := h₂ (i - ps₁.length) hi2 (by rw [List.length_append] at hiq; omega)
    rw [List.getElem_append_right (by omega)]
    refine ⟨h.1, ?_⟩
    rw [h.2, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen]

/-- **A contiguous block**: positions `o, o + 1, …` holding `q`. -/
theorem listOk_range (o : ℕ) (q log : List Q) (h : ∀ i < q.length, log[o + i]? = q[i]?) :
    ListOk ((List.range q.length).map (o + ·)) q log := by
  intro i hi hiq
  simp only [List.length_map, List.length_range] at hi
  have h1 := h i hi
  rw [List.getElem?_eq_getElem hi] at h1
  simp only [List.getElem_map, List.getElem_range]
  refine ⟨(List.getElem?_eq_some_iff.mp h1).1, ?_⟩
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, h1, List.getElem?_eq_getElem hi]

/-- **A log that is a prefix of `q`** is re-asked honestly by a list fitting `q`. -/
theorem reaskOk_of_prefix {D α : Type} (H : Q → D) (ps : List ℕ) (A : OC Q D α) (q log : List Q)
    (hpre : OC.queries H A <+: q) (h : ListOk ps q log) : ReaskOk H ps A log := by
  intro i hi hiA
  have hiq : i < q.length := lt_of_lt_of_le hiA hpre.length_le
  obtain ⟨h1, h2⟩ := h i hi hiq
  refine ⟨h1, ?_⟩
  rw [h2, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
  rw [List.prefix_iff_eq_take.mp hpre, List.getElem?_take_of_lt hiA]

end List

/-! ## 2. The BASE check's log -/

section Base

variable {L : ℕ} {lr : LeafRule} (lo : LeafOC lr L)

/-- The first transcript block of the BASE check (four absorbs). -/
def vbT1 (s : Shp) (root : Dig) (b : Batch) (p : BaseP) : OC (QB L) Dig Tr :=
  jOpsOC b.tr [.absorb (ascii "b6b-base-geometry") s.bytes, .absorb (ascii "b6b-base-data-root") root.toList,
    .absorb (ascii "b6b-base-independent-mask-root") p.maskRoot.toList,
    .absorb (ascii "b6b-base-targets") ([b.target, p.maskTarget].flatMap Fp2.toBytes)]

/-- The second transcript block (two absorbs). -/
def vbT2 (t : Tr) (p : BaseP) : OC (QB L) Dig Tr :=
  jOpsOC t [.absorb (ascii "b6b-base-masked-message") (p.msg.flatMap Fp2.toBytes),
    .absorb (ascii "b6b-base-masked-pads") (p.pads.flatMap Fp2.toBytes)]

/-- **The BASE check's log when every guard passes**: the transcript, then the columns. -/
def vbQ (G : QB L → Dig) (tags : Role → MTag) (s : Shp) (root : Dig) (b : Batch) (p : BaseP) : List (QB L) :=
  OC.queries G (vbT1 s root b p) ++ (OC.queries G (jcDrawFieldOC ((vbT1 s root b p).run G) b.allowZero) ++
    (((jcDrawFieldOC ((vbT1 s root b p).run G) b.allowZero).run G).map fun r1 =>
      OC.queries G (vbT2 r1.2 p) ++ (OC.queries G (jcChIdxOC ((vbT2 r1.2 p).run G) s.checks s.domain) ++
        (((jcChIdxOC ((vbT2 r1.2 p).run G) s.checks s.domain).run G).map fun r3 =>
          OC.queries G (baseColsOC lo tags s root r1.1 p.maskRoot p.msg p.pads (List.zip r3.1 p.cols))).getD [])).getD [])

theorem getD_map_prefix {α β : Type} (o : Option α) (f g : α → List β) (h : ∀ a, f a <+: g a) :
    (o.map f).getD [] <+: (o.map g).getD [] := by
  cases o with
  | none => exact List.nil_prefix
  | some a => exact h a

theorem jcOGuard_queries_prefix {β : Type} (G : QB L → Dig) (c : Prop) [Decidable c] (k : OC (QB L) Dig (Option β))
    (q : List (QB L)) (h : c → OC.queries G k <+: q) : OC.queries G (jcOGuard c k) <+: q := by
  unfold jcOGuard
  split_ifs with hc
  · exact h hc
  · exact List.nil_prefix

theorem jcOBind_queries {α β : Type} (G : QB L → Dig) (o : OC (QB L) Dig (Option α)) (k : α → OC (QB L) Dig (Option β)) :
    OC.queries G (jcOBind o k) = OC.queries G o ++ ((o.run G).map fun a => OC.queries G (k a)).getD [] := by
  unfold jcOBind
  rw [OC.queries_bind]
  cases o.run G <;> rfl

theorem jcOBind_ret_queries {α β : Type} (G : QB L → Dig) (o : OC (QB L) Dig (Option α)) (f : α → Option β) :
    OC.queries G (jcOBind o fun a => .ret (f a)) = OC.queries G o := by
  unfold jcOBind
  rw [OC.queries_bind]
  cases o.run G <;> exact List.append_nil _

/-- **On every oracle the BASE check's log is a prefix of `vbQ`** (a refusing guard only shortens it). -/
theorem verifyBaseOC_queries_prefix (G : QB L → Dig) (tags : Role → MTag) (s : Shp) (root : Dig) (b : Batch)
    (p : BaseP) : OC.queries G (verifyBaseOC lo tags s root b p) <+: vbQ lo G tags s root b p := by
  unfold verifyBaseOC
  refine jcOGuard_queries_prefix G _ _ _ fun _ => jcOGuard_queries_prefix G _ _ _ fun _ => ?_
  rw [OC.queries_bind]
  refine (List.prefix_append_right_inj _).mpr ?_
  rw [jcOBind_queries]
  refine (List.prefix_append_right_inj _).mpr ?_
  refine getD_map_prefix _ _ _ fun r1 => ?_
  · refine jcOGuard_queries_prefix G _ _ _ fun _ => jcOGuard_queries_prefix G _ _ _ fun _ => ?_
    rw [OC.queries_bind]
    refine (List.prefix_append_right_inj _).mpr ?_
    rw [jcOBind_queries]
    refine (List.prefix_append_right_inj _).mpr ?_
    refine getD_map_prefix _ _ _ fun r3 => ?_
    · refine jcOGuard_queries_prefix G _ _ _ fun _ => jcOGuard_queries_prefix G _ _ _ fun _ =>
        jcOGuard_queries_prefix G _ _ _ fun _ => ?_
      rw [jcOBind_ret_queries]

/-- The transcript part of `vbQ` at the honest run's draws. -/
def vbPQ (G : QB L → Dig) (s : Shp) (root : Dig) (b : Batch) (p : BaseP) (r1 : Fp2 × Tr) : List (QB L) :=
  OC.queries G (vbT1 s root b p) ++ (OC.queries G (jcDrawFieldOC ((vbT1 s root b p).run G) b.allowZero) ++
    (OC.queries G (vbT2 r1.2 p) ++ OC.queries G (jcChIdxOC ((vbT2 r1.2 p).run G) s.checks s.domain)))

theorem vbQ_eq (G : QB L → Dig) (tags : Role → MTag) (s : Shp) (root : Dig) (b : Batch) (p : BaseP)
    (r1 : Fp2 × Tr) (r3 : List ℕ × Tr)
    (hd : (jcDrawFieldOC ((vbT1 s root b p).run G) b.allowZero).run G = some r1)
    (hc : (jcChIdxOC ((vbT2 r1.2 p).run G) s.checks s.domain).run G = some r3) :
    vbQ lo G tags s root b p = vbPQ G s root b p r1 ++
      OC.queries G (baseColsOC lo tags s root r1.1 p.maskRoot p.msg p.pads (List.zip r3.1 p.cols)) := by
  unfold vbQ vbPQ
  rw [hd, Option.map_some, Option.getD_some, hc, Option.map_some, Option.getD_some]
  simp only [List.append_assoc]

/-- **The BASE check's twin is honest**: the transcript part re-asked at the prover's block `o, o + 1, …`, the columns
at their committed trees. -/
theorem verifyBaseOC_reaskOk (G : QB L → Dig) (tags : Role → MTag) (s : Shp) (root : Dig) (b : Batch) (p : BaseP)
    (r1 : Fp2 × Tr) (r3 : List ℕ × Tr)
    (hd : (jcDrawFieldOC ((vbT1 s root b p).run G) b.allowZero).run G = some r1)
    (hcI : (jcChIdxOC ((vbT2 r1.2 p).run G) s.checks s.domain).run G = some r3)
    (o : ℕ) (log : List (QB L))
    (hseg : ∀ i < (vbPQ G s root b p r1).length, log[o + i]? = (vbPQ G s root b p r1)[i]?)
    (enc encM : List (Array Fp)) (salts saltsM : ℕ → Dig) (c : ℕ)
    (hc : ∀ i < s.domain, (OC.queries G (leafF lo (tags s.role) enc salts i)).length = c)
    (hcM : ∀ i < (s.withRole .baseMask).domain,
      (OC.queries G (leafF lo (tags (s.withRole .baseMask).role) encM saltsM i)).length = c) (h64 : 64 ≤ L)
    (offD offM : ℕ)
    (hlog : ∀ x q, (OC.queries G (treeOC lo (tags s.role) s enc salts))[x]? = some q → log[offD + x]? = some q)
    (hlogM : ∀ x q, (OC.queries G (treeOC lo (tags (s.withRole .baseMask).role) (s.withRole .baseMask) encM saltsM))[x]?
      = some q → log[offM + x]? = some q)
    (hcols : ∀ x ∈ List.zip r3.1 p.cols,
      OpenOk enc salts s ((treeOC lo (tags s.role) s enc salts).run G) x.1 x.2.data ∧
        OpenOk encM saltsM (s.withRole .baseMask)
          ((treeOC lo (tags (s.withRole .baseMask).role) (s.withRole .baseMask) encM saltsM).run G) x.1 x.2.mask) :
    ReaskOk G ((List.range (vbPQ G s root b p r1).length).map (o + ·) ++
        baseColsPs c s offD offM ((treeOC lo (tags s.role) s enc salts).run G)
          ((treeOC lo (tags (s.withRole .baseMask).role) (s.withRole .baseMask) encM saltsM).run G) (List.zip r3.1 p.cols))
      (verifyBaseOC lo tags s root b p) log := by
  refine reaskOk_of_prefix G _ _ _ log (vbQ_eq lo G tags s root b p r1 r3 hd hcI ▸
    verifyBaseOC_queries_prefix lo G tags s root b p) ?_
  refine listOk_append _ _ _ _ log (by simp) (listOk_range o _ log hseg) ?_
  exact baseColsOC_reaskOk lo G tags s root r1.1 p.maskRoot p.msg p.pads enc encM salts saltsM c hc hcM h64 offD offM
    log hlog hlogM _ hcols

end Base

/-! ## 3. Fixture and failure fixture -/

section NonVac

/-- **Fixture**: the positions `3, 4` of `[0, 1, 2, 3, 4]` hold `[3, 4]`. -/
theorem ncBlock : ListOk ((List.range 2).map (3 + ·)) [3, 4] [0, 1, 2, 3, 4] :=
  listOk_range 3 [3, 4] [0, 1, 2, 3, 4] (by decide)

/-- **Failure control**: the block shifted by one (`4, 5`) does not hold `[3, 4]`. -/
theorem ncBlock_shift : ¬ ListOk ((List.range 2).map (4 + ·)) [3, 4] [0, 1, 2, 3, 4] := by
  intro h
  have := (h 0 (by decide) (by decide)).2
  revert this
  decide

/-- **Non-vacuity**: a contiguous block of the log holding the re-run's transcript fits; the failure control: the
block shifted by one position does not. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := ℕ
  premises o := o = 3
  honestAccepts o := ListOk ((List.range 2).map (o + ·)) [3, 4] [0, 1, 2, 3, 4] ∧
    ¬ ListOk ((List.range 2).map (o + 1 + ·)) [3, 4] [0, 1, 2, 3, 4]

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨(3 : ℕ), rfl, ncBlock, ncBlock_shift⟩

end NonVac

end ZK60.Lib.SegmentRun.JPrivacy.B1TOCBase
