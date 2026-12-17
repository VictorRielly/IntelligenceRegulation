/- Prefix facts connecting the block replay to its bind and draw queries. -/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SolPosTermJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.GBlkS

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SolPosPrefixJ

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.J ZK60.J.Run
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.B6b.TowerExec
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermPos (bindOps)

/-- A prefix of operations gives a prefix of their counter-indexed items. -/
theorem opItems_prefix (ctr : UInt64) {a b : List Op} (h : a <+: b) :
    opItems ctr a <+: opItems ctr b := by
  obtain ⟨r, rfl⟩ := h
  rw [opItems_append]
  exact List.prefix_append _ _

/-- Drop an already traversed operation prefix from a listed item prefix. -/
theorem after_prefix {L : ℕ} {R : List UInt8 → Bool} {Ks : Option Dig → Prop} [DecidablePred Ks]
    (k : Option Dig) (items : List (ItF R Ks L)) (ctr : UInt64) (pre ops : List Op)
    (hc : ctr = opsCtr 0 pre)
    (hl : (opItems 0 (pre ++ ops)).map (NIt.std k) <+: items.map (fun x => x.1.1)) :
    (opItems ctr ops).map (NIt.std k) <+: (items.drop pre.length).map (fun x => x.1.1) := by
  rw [hc, List.map_drop]
  rw [opItems_append, List.map_append] at hl
  obtain ⟨r, hr⟩ := hl
  refine ⟨r, ?_⟩
  rw [← hr, List.append_assoc, List.drop_left' (by rw [List.length_map, opItems_length])]

/-- The block's listed tower yields all three prefixes used by the terminal proof. -/
theorem tower_prefixes {L : ℕ} {R : List UInt8 → Bool} {Ks : Option Dig → Prop} [DecidablePred Ks]
    (key : Dig) (items : List (ItF R Ks L)) (ctr : UInt64) (pre : List Op)
    (aRoot hRoot : Dig) (va vh : List Fp2) (term : Tr) (hc : ctr = opsCtr 0 pre)
    (hl : (opItems 0 (pre ++ jTowerOps aRoot hRoot va vh term)).map (NIt.std (some key))
      <+: items.map (fun x => x.1.1)) :
    ((opItems ctr (bindOps aRoot hRoot va vh ++ List.replicate (va.length + vh.length) Op.squeeze)).map
      (NIt.std (some key)) <+: (items.drop pre.length).map (fun x => x.1.1)) ∧
    ((opItems ctr (bindOps aRoot hRoot va vh)).map (NIt.std (some key))
      <+: (items.drop pre.length).map (fun x => x.1.1)) ∧
    ((opItems ctr (List.replicate (va.length + vh.length) Op.squeeze)).map (NIt.std (some key))
      <+: (items.drop (pre.length + 4)).map (fun x => x.1.1)) := by
  have hbs : (opItems 0 (pre ++ (bindOps aRoot hRoot va vh ++ List.replicate (va.length + vh.length) Op.squeeze))).map
      (NIt.std (some key)) <+: items.map (fun x => x.1.1) := by
    refine (List.IsPrefix.map _ (opItems_prefix 0 ?_)).trans hl
    rw [GBlkS.tower_split]
    simpa only [List.append_assoc] using
      List.prefix_append (pre ++ (bindOps aRoot hRoot va vh ++ List.replicate (va.length + vh.length) Op.squeeze))
        [.absorb (ascii "b6b-checked-tower-terminal") term.state.toList,
          .absorb (ascii "b6b-checked-tower-draws") (le64 term.counter)]
  have hb : (opItems 0 (pre ++ bindOps aRoot hRoot va vh)).map (NIt.std (some key))
      <+: items.map (fun x => x.1.1) := by
    refine (List.IsPrefix.map _ (opItems_prefix 0 ?_)).trans hbs
    simpa only [List.append_assoc] using
      List.prefix_append (pre ++ bindOps aRoot hRoot va vh) (List.replicate (va.length + vh.length) Op.squeeze)
  refine ⟨after_prefix (some key) items ctr pre _ hc hbs,
    after_prefix (some key) items ctr pre _ hc hb, ?_⟩
  have hc' : ctr = opsCtr 0 (pre ++ bindOps aRoot hRoot va vh) := by
    rw [opsCtr_append]
    simpa only [bindOps, opsCtr] using hc
  have hdraw := after_prefix (some key) items ctr (pre ++ bindOps aRoot hRoot va vh)
    (List.replicate (va.length + vh.length) Op.squeeze) hc'
    (by simpa only [List.append_assoc] using hbs)
  simpa only [List.length_append, bindOps, List.length_cons, List.length_nil] using hdraw

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := InvR.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := InvR.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.SolPosPrefixJ
