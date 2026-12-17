/-
FINDING 21 (a), the tower operation record, part 6: **the record's head is the plan digest's absorb** (towards
`HcovJ.RungTr`: the rung windows' heads absorb at position `0` the tower plan's digest).

* `wBind_rec` (a sequence's record is the two records in order), `wBind_run1`, `wLift_run`, `wOGuard_hd`;
* **`jcFirstReplayOCT_hd`**: the first rung's twin refuses with the empty record, or its record starts with the
  parent's absorb (`parentOp`, the first of the transcript start's five absorbs `jcFirstT0Ops G parent`);
* `FirstOCTH`: a `TwTerm.FirstOCT` whose recording replay meets that head form (`repT_hd`, `HdP`), **`jcFirstOCTH`** (J's
  installed first rung);
* **`jcTermOCHT_hd`**: block `j`'s terminal twin records `[]`, or the wire decodes, the bind accepts with result `r`,
  and the record starts with `absorb "b6b-native-rung-parent" cx` where `cx` is `jcContextOC kOpen later r.2.1`'s value
  (the tower plan's digest), at every oracle.

No premise. Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at J's zero first geometry, a source with no A claim is
refused with the empty record (left case); failure fixture: the start's record is not empty (`TwPrim.jcFirstT0OCT_rec`),
so the head form's right case is inhabited.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.TwTerm
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.TwHead

open ZK60.Sound
open ZK60.Exec
open ZK60.Exec.Block
open ZK60.J.Blk
open ZK60.J
open ZK60.J.Run
open ZK60.B6b.TowerExec
open ZK60.Lib.SegmentRun.JRunSoundClosure.Replay
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermPrim
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermReplay
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Base
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.First (jcFirstOC FirstExpandOC jcFirstT0Ops ncFirstGeo)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwPrim
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwRung
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwTerm

/-! ## 1. Records of the combinators -/

section W

variable {I O α β : Type}

theorem wBind_rec (G : I → O) (A : OC I O (α × List Op)) (k : α → OC I O (β × List Op)) :
    ((wBind A k).run G).2 = (A.run G).2 ++ ((k (A.run G).1).run G).2 := by
  unfold wBind
  rw [OC.run_bind, OC.run_bind]
  rfl

theorem wBind_run1 (G : I → O) (A : OC I O (α × List Op)) (k : α → OC I O (β × List Op)) :
    ((wBind A k).run G).1 = ((k (A.run G).1).run G).1 := by
  unfold wBind
  rw [OC.run_bind, OC.run_bind]
  rfl

theorem wLift_run (G : I → O) (A : OC I O α) : (wLift A).run G = (A.run G, []) := by
  unfold wLift
  rw [OC.run_bind]
  rfl

end W

/-! ## 2. The first rung's record starts with the parent's absorb -/

/-- The parent's absorb. -/
def parentOp (cx : Dig) : Op := .absorb (ascii "b6b-native-rung-parent") cx.toList

/-- **The head form of a refusable replay's output**: a refusal with the empty record, or a record starting with the
parent's absorb. -/
def HdP {β : Type} (cx : Dig) (x : Option β × List Op) : Prop :=
  x = (none, []) ∨ ∃ rest, x.2 = parentOp cx :: rest

section First

variable {L : ℕ}

theorem wOGuard_hd {β : Type} (G : QB L → Dig) (p : Prop) [Decidable p] (k : OC (QB L) Dig (Option β × List Op))
    (cx : Dig) (h : p → HdP cx (k.run G)) : HdP cx ((wOGuard p k).run G) := by
  unfold wOGuard
  split_ifs with hp
  · exact h hp
  · exact Or.inl rfl

/-- **The first rung's twin output has the head form at its parent.** -/
theorem jcFirstReplayOCT_hd (Gr : QB L → Dig) (au : AuOC L) (tags : Role → MTag) (G : FirstGeo) (kOpen : Dig)
    (nttLog : ℕ) (allowZero : Bool) (src : BlockSrc) (parent : Dig) (ws : List Fp2) (aRoot hRoot : Dig)
    (p : FirstRungP) :
    HdP parent ((jcFirstReplayOCT au tags G kOpen nttLog allowZero src parent ws aRoot hRoot p).run Gr) := by
  unfold jcFirstReplayOCT
  refine wOGuard_hd Gr _ _ parent fun _ => ?_
  rcases claimBatch G.k G.a.width allowZero [(0, src.a), (G.a.rows, src.h)] ws with _ | ⟨tgt, ts⟩
  · exact Or.inl rfl
  · dsimp only
    refine wOGuard_hd Gr _ _ parent fun _ => wOGuard_hd Gr _ _ parent fun _ => wOGuard_hd Gr _ _ parent fun _ => ?_
    right
    rw [wBind_rec, jcFirstT0OCT_rec]
    exact ⟨_, rfl⟩

end First

/-! ## 3. A first rung whose record has the head form -/

/-- **A recording first rung with the head form**: at every oracle and input, the replay refuses with the empty record
or its record starts with the absorb of the plan digest `cx` it is handed. -/
structure FirstOCTH (L : ℕ) (SrcC FP : Type) extends FirstOCT L SrcC FP where
  repT_hd : ∀ (G : QB L → Dig) (sc : SrcC) (cx : Dig) (ws : List Fp2) (a h : Dig) (fp : FP),
    HdP cx ((repT sc cx ws a h fp).run G)

variable {L : ℕ} {SrcC FP : Type}

/-- J's installed first rung with the head form. -/
def jcFirstOCTH (tags : Role → MTag) (G : FirstGeo) (kOpen : Dig) (nttLog : ℕ) (allowZero : Bool)
    (E : FirstExpandOC L) : FirstOCTH L BlockSrc FirstRungP where
  toFirstOCT := jcFirstOCT tags G kOpen nttLog allowZero E
  repT_hd Gr src cx ws a h p := jcFirstReplayOCT_hd Gr jcAuthOC tags G kOpen nttLog allowZero src cx ws a h p

/-- **Block `j`'s terminal twin record**: empty, or the wire decodes to `d`, the bind accepts with `r`, and the record
starts with the absorb of the tower plan's digest `jcContextOC kOpen later r.2.1`. -/
theorem jcTermOCHT_hd (G : QB L → Dig) (au : AuOC L) (tags : Role → MTag) (cfg : BlockCfg) (F : FirstOCTH L SrcC FP)
    (nB : ℕ → ℕ) (j : ℕ) (fr : Core × Option (List UInt8)) (sc : SrcC × List Fp2 × List Fp2) (tM : Tr) :
    ((jcTermOCHT au tags cfg F.toFirstOCT nB j fr sc tM).run G).2 = []
      ∨ ∃ (d : FP × LaterTail) (r : Tr × Dig × List Fp2) (rest : List Op),
        (jcDecTowerOC cfg.later (F.dec sc.1 fr.1.aRoot fr.1.hRoot) (fr.2.getD [])).run G = some d
        ∧ (jcBindBlockOC cfg.kOpen tM fr.1.aRoot fr.1.hRoot sc.2.1 sc.2.2 cfg.allowZero).run G = some r
        ∧ ((jcTermOCHT au tags cfg F.toFirstOCT nB j fr sc tM).run G).2
          = parentOp ((jcContextOC cfg.kOpen cfg.later r.2.1).run G) :: rest := by
  unfold jcTermOCHT
  split_ifs
  · rw [wBind_rec]
    simp only [wRet, OC.run, List.append_nil]
    unfold jcTermTowerOCHT wOBind
    rw [wBind_rec, wLift_run]
    dsimp only
    rcases hd : (jcDecTowerOC cfg.later (F.dec sc.1 fr.1.aRoot fr.1.hRoot) (fr.2.getD [])).run G with _ | d
    · left
      rfl
    · dsimp only
      rw [wBind_rec, wLift_run]
      dsimp only
      rcases hr : (jcBindBlockOC cfg.kOpen tM fr.1.aRoot fr.1.hRoot sc.2.1 sc.2.2 cfg.allowZero).run G with _ | r
      · left
        rfl
      · dsimp only
        rw [wBind_rec, wLift_run]
        dsimp only
        rw [wBind_rec]
        rcases F.repT_hd G sc.1 ((jcContextOC cfg.kOpen cfg.later r.2.1).run G) r.2.2 fr.1.aRoot fr.1.hRoot d.1
          with h0 | ⟨rest, h0⟩
        · left
          rw [h0]
          rfl
        · right
          refine ⟨d, r, ?_⟩
          simp only [h0, List.nil_append, List.cons_append]
          exact ⟨_, trivial, trivial, rfl⟩
  · left
    rfl

/-! ## Non-vacuity -/

section NonVac

/-- **A source with no A claim is refused with the empty record.** -/
theorem ncFirstT_refuses (h : List (List TermJ × Fp2)) (ws : List Fp2) (p : FirstRungP) (Gr : QB 256 → Dig) :
    (jcFirstReplayOCT (L := 256) jcAuthOC (fun _ => MTag.legacy) ncFirstGeo zeroDig 0 true ⟨[], h, true⟩ zeroDig ws
      zeroDig zeroDig p).run Gr = (none, []) := by
  have hn : ¬ (([] : List (List TermJ × Fp2)) ≠ [] ∧ h ≠ [] ∧ true = true) := by simp
  unfold jcFirstReplayOCT wOGuard
  rw [ite_eq_right_of_eq_false _ _ (eq_false hn)]
  rfl

/-- The component's non-vacuity (gate convention): at the zero first geometry a source with no A claim is refused with
the empty record (the head form's left case), while the start's record is the nonempty `jcFirstT0Ops` whose head is the
parent's absorb (its right case). -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := List (List TermJ × Fp2) × List Fp2 × FirstRungP
  premises _ := (jcFirstT0Ops ncFirstGeo zeroDig).head? = some (parentOp zeroDig)
  honestAccepts x := (∀ Gr : QB 256 → Dig,
      (jcFirstReplayOCT (L := 256) jcAuthOC (fun _ => MTag.legacy) ncFirstGeo zeroDig 0 true ⟨[], x.1, true⟩ zeroDig
        x.2.1 zeroDig zeroDig x.2.2).run Gr = (none, []))
    ∧ (∀ Gr : QB 256 → Dig, ((jcFirstT0OCT (L := 256) zeroDig ncFirstGeo zeroDig).run Gr).2 ≠ [])

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨([], [], ⟨zeroDig, ⟨Fp2.zero, []⟩, []⟩), rfl, fun Gr => ncFirstT_refuses _ _ _ Gr,
    fun Gr => by rw [jcFirstT0OCT_rec]; exact List.cons_ne_nil _ _⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.TwHead
