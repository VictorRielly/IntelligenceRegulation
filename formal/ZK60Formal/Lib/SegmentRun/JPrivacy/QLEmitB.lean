/-
The shared query-log model of the honest prover, part 32: the frame writers' and emitters' budgets.

* reader facts: `rdMany_len_ok` (a successful `rdMany r n` read returns `n` values), `gpPre_path` (the first column's
  path has the group's depth), `wgPre_group` (the group is the geometry's), `rdRecord_path`, `poPre_cols`;
* frame writers: `groupPackOC_bounded` (`groupB`), `writeGroupsOC_bounded` (`wgB`), `encodeInJOC_bounded`,
  `packMaskOC_bounded`, `encodeBlockJOC_bounded`, `nativeRootOC_bounded`, `packOutOC_bounded` (`poB`),
  `encodeJOutOC_bounded` (generic in the group writer);
* emitters, generic in the stage and attachment computations: `emitJInOC_bounded`, `emitBlockOC_bounded`,
  `finishJointOC_bounded`, `writeJOutOC_bounded`, `emitJOutOC_bounded`.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `rdMany` of zero values reads nothing and returns the empty list
(`ncRdMany_zero`), and one `rdMany` value on the empty input refuses (`ncRdMany_trunc`, the failure control).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.QLEmitJOut

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

namespace ZK60.Lib.SegmentRun.JPrivacy.QLEmitB

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Run
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.InWire (Group groupAt groupBound)
open ZK60.Lib.SegmentRun.JHonest.RetainedFrontier (Columns outColumns)
open private nativeTake rdRecord from ZK60Formal.Lib.SegmentRun.JHonest.RetainedFrontier
open JRunInterface (State Frame Cursor)
open ZK60.Lib.SegmentRun.JHonest.Bookends (Owner LocalEndpoint Finished FinalOut)
open ZK60.Lib.SegmentRun.JHonest.BlockWire
open ZK60.J.Blk (JFrame jLimit jValidates)
open ZK60.Lib.SegmentRun.JPrivacy.QLBase hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (LeafOC colLeafOC_bounded)
open ZK60.Lib.SegmentRun.JPrivacy.QLFront (packOCR_bounded payloadLeafOC_bounded)
open ZK60.Lib.SegmentRun.JPrivacy.QLEmit (gpPre groupPackOC wgPre writeGroupsOC eiPre encodeInJOC packMaskOC
  encodeBlockJOC enterJInOC emitJInOC emitBlockOC)
open ZK60.Lib.SegmentRun.JPrivacy.QLEmitOut (nativeRootOC poPre packOutOC ejPre encodeJOutOC)
open ZK60.Lib.SegmentRun.JPrivacy.QLEmitJOut (finishJointOC writeJOutOC emitJOutOC)
open ZK60.Lib.SegmentRun.JPrivacy.QLBlockB (ebind_bounded_dep)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermPrim (jcFoldPathOC_bounded)
open ZK60.Lib.SegmentRun.JRunSoundClosure.PosOC (posOC_bounded)
open ZK60.B6b.TowerExec (JointGeo)

/-! ## 1. Reader facts -/

section Read

/-- **A successful `rdMany r n` read returns `n` values.** -/
theorem rdMany_len_ok {α : Type} (r : Rd α) :
    ∀ (n : ℕ) (bs : List UInt8) (xs : List α) (rest : List UInt8), rdMany r n bs = .ok (xs, rest) → xs.length = n
  | 0, bs, xs, rest, h => by
    obtain ⟨rfl, -⟩ := Rd.ret_ok h
    rfl
  | n + 1, bs, xs, rest, h => by
    obtain ⟨a, mid, -, h1⟩ := Rd.bnd_ok h
    obtain ⟨ys, ending, h2, h3⟩ := Rd.bnd_ok h1
    obtain ⟨rfl, -⟩ := Rd.ret_ok h3
    rw [List.length_cons, rdMany_len_ok r n mid ys ending h2]

/-- **The first column read by `groupPackR` has the group's depth.** -/
theorem gpPre_path (d : Group) (o : List UInt8) (p : List UInt8 × List UInt8) (first : Column)
    (h : gpPre d o = .ok (p, first)) : first.path.length = d.columns.depth := by
  unfold gpPre at h
  cases hb : groupBound d with
  | error e => rw [hb] at h; cases h
  | ok extent =>
    rw [hb] at h
    simp only [Bind.bind, Except.bind] at h
    cases hj : jTake d.clear o with
    | error e => rw [hj] at h; cases h
    | ok cn =>
      obtain ⟨clear, native⟩ := cn
      rw [hj] at h
      dsimp only at h
      split at h
      · cases h
      · cases hr : rdColumn d.columns.rows (2 ^ d.columns.depth) d.columns.depth native with
        | error e => rw [hr] at h; cases h
        | ok fr =>
          obtain ⟨c, rest⟩ := fr
          rw [hr] at h
          cases h
          exact (rdColumn_ok hr).2.2.2.2

/-- **The group of an accepted `writeGroupsR` step is the geometry's.** -/
theorem wgPre_group (g : StageGeom) (i : ℕ) (raw : List UInt8) (d : Group) (plain after : List UInt8)
    (h : wgPre g i raw = .ok (d, plain, after)) : groupAt g i = some d := by
  unfold wgPre at h
  cases hg : groupAt g i with
  | none => rw [hg] at h; cases h
  | some d' =>
    rw [hg] at h
    simp only [Bind.bind, Except.bind] at h
    cases hb : groupBound d' with
    | error e => rw [hb] at h; cases h
    | ok extent =>
      rw [hb] at h
      dsimp only at h
      cases hj : jTake (d'.clear + extent) raw with
      | error e => rw [hj] at h; cases h
      | ok pa =>
        rw [hj] at h
        cases h
        rfl

/-- **A retained record's path has the columns' depth.** -/
theorem rdRecord_path (D : Columns) (native : List UInt8) (i : ℕ) (raw : List UInt8) (path : List Dig)
    (rest : List UInt8) (h : rdRecord D native = .ok ((i, raw, path), rest)) : path.length = D.depth := by
  unfold rdRecord at h
  obtain ⟨_, m1, -, h1⟩ := Rd.bnd_ok h
  obtain ⟨_, m2, -, h2⟩ := Rd.bnd_ok h1
  obtain ⟨p, m3, h3, h4⟩ := Rd.bnd_ok h2
  obtain ⟨he, -⟩ := Rd.ret_ok h4
  cases he
  exact rdMany_len_ok _ _ _ _ _ h3

/-- **The columns of an accepted `packOutR` step are the geometry's.** -/
theorem poPre_cols (g : StageGeom) (i : ℕ) (o : List UInt8) (d : Columns) (head native : List UInt8)
    (h : poPre g i o = .ok (d, head, native)) : outColumns g i = some d := by
  unfold poPre at h
  cases hg : outColumns g i with
  | none => rw [hg] at h; cases h
  | some d' =>
    rw [hg] at h
    simp only [Bind.bind, Except.bind] at h
    cases hb : OutWire.jOutColumnsLimit d'.count d'.rows d'.depth with
    | error e => rw [hb] at h; cases h
    | ok extent =>
      rw [hb] at h
      dsimp only at h
      split at h
      · cases h
      · split at h
        · cases h
        · cases h
          rfl

end Read

/-! ## 2. The frame writers' budgets -/

section Writers

variable {lr : LeafRule} {L : ℕ} (lo : LeafOC lr L)

/-- One retained group's budget: the first leaf, its path, the compact pack. -/
def groupB (bd : ℕ) (d : Group) : ℕ := bd + (d.columns.depth + ((bd + d.columns.depth) * d.columns.count + 0))

theorem groupPackOC_bounded (tag : MTag) (d : Group) (o : List UInt8) :
    (groupPackOC lo tag d o).Bounded (groupB lo.bd d) := by
  unfold groupPackOC groupB
  split
  · trivial
  · rename_i p first hp
    refine OC.Bounded.bind (colLeafOC_bounded lo tag _ _) fun leaf => ?_
    refine OC.Bounded.bind (OC.Bounded.mono (jcFoldPathOC_bounded tag leaf first.j first.path)
      (le_of_eq (gpPre_path d o p first hp))) fun root => ?_
    exact ebind_bounded (packOCR_bounded lo tag _ _ _) fun _ => ret_bounded (I := QB L) (O := Dig) _ 0

/-- The group writer's budget over a list of group indices. -/
def wgB (bd : ℕ) (g : StageGeom) : List ℕ → ℕ
  | [] => 0
  | i :: is => (match groupAt g i with
    | some d => groupB bd d
    | none => 0) + (wgB bd g is + 0)

theorem writeGroupsOC_bounded (tag : MTag) (g : StageGeom) :
    ∀ (is : List ℕ) (raw : List UInt8), (writeGroupsOC lo tag g is raw).Bounded (wgB lo.bd g is)
  | [], raw => trivial
  | i :: is, raw => by
    rw [writeGroupsOC, wgB]
    split
    · trivial
    · rename_i d plain after hw
      rw [wgPre_group g i raw d plain after hw]
      exact ebind_bounded (groupPackOC_bounded lo tag d plain) fun _ =>
        ebind_bounded (writeGroupsOC_bounded tag g is after) fun _ => ret_bounded (I := QB L) (O := Dig) _ 0

theorem encodeInJOC_bounded (tag : MTag) (g : StageGeom) (s : StageSeg) (root binding start endTag : Dig) :
    (encodeInJOC lo tag g s root binding start endTag).Bounded (wgB lo.bd g [0, 1, 2, 3] + 0) := by
  unfold encodeInJOC
  split
  · trivial
  · exact ebind_bounded (writeGroupsOC_bounded lo tag g _ _) fun _ => ret_bounded (I := QB L) (O := Dig) _ 0

theorem packMaskOC_bounded (tag : MTag) (g : Geom) (root : Dig) (opening : Block.MaskOpening) :
    (packMaskOC lo tag g root opening).Bounded ((lo.bd + (maskColumns g).depth) * (maskColumns g).count + 0) := by
  unfold packMaskOC
  split
  · trivial
  · split
    · trivial
    · exact ebind_bounded (packOCR_bounded lo tag _ _ _) fun _ => ret_bounded (I := QB L) (O := Dig) _ 0

theorem encodeBlockJOC_bounded (tag : MTag) (g : Geom) (rev2 : Bool) (k : Fin blocks) (f : JFrame)
    (binding start endTag : Dig) :
    (encodeBlockJOC lo tag g rev2 k f binding start endTag).Bounded
      (((lo.bd + (maskColumns g).depth) * (maskColumns g).count + 0) + 0) := by
  unfold encodeBlockJOC
  split
  · trivial
  · split
    · trivial
    · exact ebind_bounded (packMaskOC_bounded lo tag g _ _) fun _ => ret_bounded (I := QB L) (O := Dig) _ 0

theorem nativeRootOC_bounded (tag : MTag) (D : Columns) (native : List UInt8) :
    (nativeRootOC lo tag D native).Bounded (lo.bd + (D.depth + 0)) := by
  unfold nativeRootOC
  split
  · trivial
  · rename_i i raw path rest hr
    refine ebind_bounded (payloadLeafOC_bounded lo tag D raw) fun leaf => ?_
    exact OC.Bounded.bind (OC.Bounded.mono (jcFoldPathOC_bounded tag leaf i path)
      (le_of_eq (rdRecord_path D native i raw path rest hr))) fun _ => ret_bounded (I := QB L) (O := Dig) _ 0

/-- One OUT-C retained group's budget. -/
def poB (bd : ℕ) (g : StageGeom) (i : ℕ) : ℕ :=
  match outColumns g i with
  | some d => (bd + (d.depth + 0)) + ((bd + d.depth) * d.count + 0)
  | none => 0

theorem packOutOC_bounded (tag : MTag) (g : StageGeom) (i : ℕ) (o : List UInt8) :
    (packOutOC lo tag g i o).Bounded (poB lo.bd g i) := by
  unfold packOutOC
  split
  · trivial
  · rename_i d head native hp
    unfold poB
    rw [poPre_cols g i o d head native hp]
    exact ebind_bounded (nativeRootOC_bounded lo tag d native) fun root =>
      ebind_bounded (packOCR_bounded lo tag d root native) fun _ => ret_bounded (I := QB L) (O := Dig) _ 0

theorem encodeJOutOC_bounded (opEncOC : ℕ → List UInt8 → OC (QB L) Dig (Except String (List UInt8))) (b : ℕ → ℕ)
    (hb : ∀ i o, (opEncOC i o).Bounded (b i)) (g : StageGeom) (J : JointGeo) (s : StageSeg)
    (jointBytes : List UInt8) (binding start endTag : Dig) :
    (encodeJOutOC opEncOC g J s jointBytes binding start endTag).Bounded (b 0 + (b 1 + (b 2 + 0))) := by
  unfold encodeJOutOC
  split
  · trivial
  · refine ebind_bounded (hb 0 _) fun cm => ?_
    split
    · trivial
    · refine ebind_bounded (hb 1 _) fun ca => ?_
      split
      · trivial
      · exact ebind_bounded (hb 2 _) fun _ => ret_bounded (I := QB L) (O := Dig) _ 0

end Writers

/-! ## 3. The emitters' budgets -/

section Emit

variable {lr : LeafRule} {L : ℕ} (lo : LeafOC lr L) {Source Wide : Type}

theorem enterJInOC_bounded (stmtD : Dig → Dig) (s : State (Owner Source)) :
    (enterJInOC (L := L) stmtD s).Bounded (2 + (2 + 0)) := by
  unfold enterJInOC
  split
  · exact OC.Bounded.bind (posOC_bounded _) fun _ =>
      OC.Bounded.bind (jOpsOC_bounded _ _ 2 (by simp [jBindOps])) fun _ => ret_bounded (I := QB L) (O := Dig) _ 0
  · trivial

/-- **The IN-C emitter's budget**, at a stage computation with budget `bS`. -/
theorem emitJInOC_bounded (stmtD : Dig → Dig) (tag : MTag) (g : StageGeom)
    (proveOC : State (Owner Source) → OC (QB L) Dig (Except String (StageSeg × LivePairs × Census × Tr)))
    (bS : ℕ) (hp : ∀ st, (proveOC st).Bounded bS) (before : State (Owner Source)) :
    (emitJInOC lo stmtD tag g proveOC before).Bounded
      ((2 + (2 + 0)) + (bS + (2 + ((wgB lo.bd g [0, 1, 2, 3] + 0) + 0)))) := by
  unfold emitJInOC
  refine ebind_bounded (enterJInOC_bounded stmtD before) fun opened => ?_
  refine ebind_bounded (hp _) fun r => ?_
  refine OC.Bounded.bind (posOC_bounded _) fun endTag => ?_
  exact ebind_bounded (encodeInJOC_bounded lo tag g _ _ _ _ _) fun _ => ret_bounded (I := QB L) (O := Dig) _ 0

/-- **The block emitter's budget**, at block stage computations with budgets `bS k`. -/
theorem emitBlockOC_bounded (tag : MTag) (bdig : ℕ → Dig) (geom : Fin blocks → Geom) (rev2 : Fin blocks → Bool)
    (proveOC : Fin blocks → WireRun.RunState Source → OC (QB L) Dig (Except String (JFrame × LivePairs × Census × Tr)))
    (bS : Fin blocks → ℕ) (hp : ∀ k st, (proveOC k st).Bounded (bS k)) (k : Fin blocks)
    (before : WireRun.RunState Source) :
    (emitBlockOC lo tag bdig geom rev2 proveOC k before).Bounded
      (2 + (2 + (bS k + (2 + ((((lo.bd + (maskColumns (geom k)).depth) * (maskColumns (geom k)).count + 0) + 0)
        + 0))))) := by
  unfold emitBlockOC
  split
  · trivial
  · refine OC.Bounded.bind (posOC_bounded _) fun start => ?_
    refine OC.Bounded.bind (jOpsOC_bounded _ _ 2 (by simp [jStageOps])) fun t => ?_
    refine ebind_bounded (hp k _) fun r => ?_
    refine OC.Bounded.bind (posOC_bounded _) fun endTag => ?_
    exact ebind_bounded (encodeBlockJOC_bounded lo tag _ _ k _ _ _ _) fun _ => ret_bounded (I := QB L) (O := Dig) _ 0

/-- **The finish's budget**, at an attachment computation with budget `bA` on every claim list the projection
accepts. -/
theorem finishJointOC_bounded (evalClaims : Census → Option Wide)
    (attachOC : Source → Wide → Tr → OC (QB L) Dig (Option (List UInt8 × Tr))) (bA : ℕ)
    (hA : ∀ src c w t, evalClaims c = some w → (attachOC src w t).Bounded bA)
    (src : Source) (p : LivePairs) (claims : Census) (t : Tr) :
    (finishJointOC evalClaims attachOC src p claims t).Bounded (bA + 0) := by
  unfold finishJointOC
  split
  · trivial
  · rename_i c _
    split
    · trivial
    · rename_i w hw
      exact OC.Bounded.bind (hA src c w t hw) fun _ => ret_bounded (I := QB L) (O := Dig) _ 0

/-- **The OUT-C frame writer's budget.** -/
theorem writeJOutOC_bounded (tag : MTag) (g : StageGeom) (J : JointGeo) (evalClaims : Census → Option Wide)
    (attachOC : Source → Wide → Tr → OC (QB L) Dig (Option (List UInt8 × Tr))) (bA : ℕ)
    (hA : ∀ src c w t, evalClaims c = some w → (attachOC src w t).Bounded bA)
    (before : State (Owner Source)) (seg : StageSeg) (pairs : LivePairs) (claims : Census) (t : Tr) :
    (writeJOutOC lo tag g J evalClaims attachOC before seg pairs claims t).Bounded
      (0 + ((bA + 0) + (2 + (2 + ((poB lo.bd g 0 + (poB lo.bd g 1 + (poB lo.bd g 2 + 0))) + 0))))) := by
  unfold writeJOutOC
  split
  · trivial
  · refine ebind_bounded (ret_bounded (I := QB L) (O := Dig) _ 0) fun _ => ?_
    refine OC.Bounded.bind (finishJointOC_bounded evalClaims attachOC bA hA _ pairs claims t) fun fo => ?_
    split
    · trivial
    · refine OC.Bounded.bind (posOC_bounded _) fun st => ?_
      refine OC.Bounded.bind (posOC_bounded _) fun et => ?_
      exact ebind_bounded (encodeJOutOC_bounded (packOutOC lo tag g) (poB lo.bd g)
        (fun i o => packOutOC_bounded lo tag g i o) g J seg _ _ _ _) fun _ => ret_bounded (I := QB L) (O := Dig) _ 0

/-- **The OUT-C emitter's budget**, at a stage computation with budget `bS` and an attachment with budget `bA`. -/
theorem emitJOutOC_bounded (tag : MTag) (g : StageGeom) (J : JointGeo) (evalClaims : Census → Option Wide)
    (attachOC : Source → Wide → Tr → OC (QB L) Dig (Option (List UInt8 × Tr))) (bA : ℕ)
    (hA : ∀ src c w t, evalClaims c = some w → (attachOC src w t).Bounded bA)
    (proveOC : State (Owner Source) → OC (QB L) Dig (Except String (StageSeg × LivePairs × Census × Tr)))
    (bS : ℕ) (hp : ∀ st, (proveOC st).Bounded bS) (before : State (Owner Source)) :
    (emitJOutOC lo tag g J evalClaims attachOC proveOC before).Bounded
      (bS + (0 + ((bA + 0) + (2 + (2 + ((poB lo.bd g 0 + (poB lo.bd g 1 + (poB lo.bd g 2 + 0))) + 0)))))) := by
  unfold emitJOutOC
  exact ebind_bounded (hp before) fun r =>
    writeJOutOC_bounded lo tag g J evalClaims attachOC bA hA before r.1 r.2.1 r.2.2.1 r.2.2.2

end Emit

/-! ## 4. Non-vacuity -/

section NonVac

/-- **Fixture**: zero values read nothing and return the empty list. -/
theorem ncRdMany_zero (bs : List UInt8) : rdMany rdDig 0 bs = .ok ([], bs) := rfl

/-- **Failure fixture**: one digest on the empty input refuses. -/
theorem ncRdMany_trunc : ∃ e, rdMany rdDig 1 [] = .error e := ⟨_, rfl⟩

noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := List UInt8
  premises bs := bs = []
  honestAccepts bs := rdMany rdDig 0 bs = .ok ([], bs) ∧ (∃ e, rdMany rdDig 1 bs = .error e)
    ∧ ∀ (xs : List Dig) (rest : List UInt8), rdMany rdDig 2 bs = .ok (xs, rest) → xs.length = 2

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨[], rfl, ncRdMany_zero [], ncRdMany_trunc, fun xs rest h => rdMany_len_ok rdDig 2 [] xs rest h⟩

end NonVac

end ZK60.Lib.SegmentRun.JPrivacy.QLEmitB
