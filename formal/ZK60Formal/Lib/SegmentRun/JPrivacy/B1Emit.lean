/-
Route (b1), D110: tagged twins of the three frame writers (`encodeInJT`, `encodeBlockJT`, `encodeJOutT`) and the three
stage emitters (`emitJInT`, `emitBlockT`, `emitJOutT`).

Every frame writer re-asks the committed table trees (`lvM`, `lvA`, `lvH`, `lvTok`) with zero fresh queries; block and
OUT-C start `posOC` calls re-ask the preceding stage's end `posOC` (zero duplicate fresh points); and every emitter
exports its position info (`InEmitI`, `BlkEmitI`, `OutEmitI`) for the final receipt verifier's re-run.

* `packMaskT`, `encodeBlockJT`, `toOC_encodeBlockJT`, `rlog_encodeBlockJT`;
* `groupPackT`, `writeGroupsT`, `encodeInJT`, `toOC_encodeInJT`, `rlog_encodeInJT`;
* `nativeRootT`, `packOutT`, `encodeJOutT`, `toOC_encodeJOutT`, `rlog_encodeJOutT`;
* `InEmitI`, `emitJInT`, `fgt_emitJInT`;
* `BlkEmitI`, `emitBlockT`, `fgt_emitBlockT`;
* `OutEmitI`, `finishJointT`, `writeJOutT`, `emitJOutT`, `fgt_emitJOutT`.

Fixture: `writeGroupsT` on the empty group list returns `.ok ([], raw)` with zero fresh queries; failure control: group
index `4` refuses with no query.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.B1FrontTab
import ZK60Formal.Lib.SegmentRun.JPrivacy.B1InCStage
import ZK60Formal.Lib.SegmentRun.JPrivacy.B1BlkStage
import ZK60Formal.Lib.SegmentRun.JPrivacy.B1OutCStage
import ZK60Formal.Lib.SegmentRun.JPrivacy.QLEmitJOut

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2400000

namespace ZK60.Lib.SegmentRun.JPrivacy.B1Emit

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Run
open ZK60.Circuit (GF)
open ZK60.B6b.TowerExec (JointGeo)
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)
open ZK60.Lib.SegmentRun.JHonest
open JRunInterface (State Frame Cursor)
open ZK60.Lib.SegmentRun.JHonest.InWire (groupAt groupBound)
open ZK60.Lib.SegmentRun.JHonest.BlockWire (maskColumns retainedMaskExtent blockTowerCap)
open ZK60.Lib.SegmentRun.JHonest.Bookends (Owner BoundIn Finished FinalOut)
open private stateAfter from ZK60Formal.Lib.SegmentRun.JHonest.Bookends
open ZK60.J.Blk (JFrame jLimit jValidates)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermPrim (jcFoldPathOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.PosOC (posOC)
open ZK60.Lib.SegmentRun.JPrivacy.QLBase (ebind)
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (LeafOC colLeafOC lrV2OC)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule)
open ZK60.Lib.SegmentRun.JPrivacy.QLFront (payloadLeafOC packOCR)
open ZK60.Lib.SegmentRun.JPrivacy.QLEmit (gpPre groupPackOC wgPre writeGroupsOC eiPre eiPost encodeInJOC
  packMaskOC ebPost encodeBlockJOC enterJInOC emitJInOC emitBlockOC)
open ZK60.Lib.SegmentRun.JPrivacy.QLEmitOut (nativeRootOC poPre packOutOC ejPre ejPost encodeJOutOC)
open ZK60.Lib.SegmentRun.JPrivacy.QLEmitJOut (finishJointOC writeJOutOC emitJOutOC)
open ZK60.Lib.SegmentRun.JPrivacy.B1Tagged
open ZK60.Lib.SegmentRun.JPrivacy.B1Tagged.TOC
open ZK60.Lib.SegmentRun.JPrivacy.B1TOCAuth (leafPs pathPs)
open ZK60.Lib.SegmentRun.JPrivacy.B1Front (expPs)
open ZK60.Lib.SegmentRun.JPrivacy.B1Later (b1_rlog_ret)
open ZK60.Lib.SegmentRun.JPrivacy.B1SlotLoop (ebindC fgt_ebindC)
open ZK60.Lib.SegmentRun.JPrivacy.B1Block (BInfo)
open ZK60.Lib.SegmentRun.JPrivacy.B1Joint (JInfo)
open ZK60.Lib.SegmentRun.JPrivacy.B1InCStage (InCI)
open ZK60.Lib.SegmentRun.JPrivacy.B1BlkStage (BlkI)
open ZK60.Lib.SegmentRun.JPrivacy.B1OutCStage (OutCI)
open private rdRecord from ZK60Formal.Lib.SegmentRun.JHonest.RetainedFrontier

private theorem b1em_toOC_bC {Q D α β : Type} {A : OC Q D α} {K : α → OC Q D β} (t : TOC Q D α) (c : ℕ)
    (k : α → ℕ → TOC Q D β) (ht : toOC t = A) (hk : ∀ a m, toOC (k a m) = K a) :
    toOC (bindC t c k) = A.bind K := by
  rw [toOC_bindC_eq (G := K) t c k hk, ht]

private theorem b1em_toOC_ebC {Q D ε α β : Type} {A : OC Q D (Except ε α)} {K : α → OC Q D (Except ε β)}
    (t : TOC Q D (Except ε α)) (c : ℕ) (k : α → ℕ → TOC Q D (Except ε β))
    (ht : toOC t = A) (hk : ∀ a m, toOC (k a m) = K a) :
    toOC (ebindC t c k) = ebind A K := by
  unfold ebindC ebind
  exact b1em_toOC_bC t c _ ht fun e m => by cases e with | error x => rfl | ok a => exact hk a m

private theorem b1em_fgt_bC {Q D α β γ : Type} {f : β → γ} {A : OC Q D α} {K : α → OC Q D γ} (t : TOC Q D α) (c : ℕ)
    (k : α → ℕ → TOC Q D β) (ht : toOC t = A) (hk : ∀ a m, fgt f (k a m) = K a) :
    fgt f (bindC t c k) = A.bind K := by
  rw [fgt_bindC_eq t c k hk, ht]

private theorem b1em_fgt_ebC_plain {Q D ε α β γ : Type} {f : β → γ}
    {A : OC Q D (Except ε α)} {K : α → OC Q D (Except ε γ)}
    (t : TOC Q D (Except ε α)) (c : ℕ) (k : α → ℕ → TOC Q D (Except ε β))
    (ht : toOC t = A) (hk : ∀ a m, fgt (Except.map f) (k a m) = K a) :
    fgt (Except.map f) (ebindC t c k) = ebind A K := by
  unfold ebindC ebind
  exact b1em_fgt_bC t c _ ht fun e m => by cases e with | error x => rfl | ok a => exact hk a m

/-! ## 0. Structurally zero-fresh-query total re-ask twin (`reaskOnly`) -/

section ReaskOnly

variable {Q D α : Type}

/-- Pure-reask twin of an `OC` computation: emits zero fresh queries on every oracle, agreeing with `reaskL`
whenever `ps` covers every query of `A`. -/
def reaskOnly (ps : List ℕ) : OC Q D α → TOC Q D α
  | .ret a => ret a
  | .ask q k => again (ps.headD 0) q fun d => reaskOnly ps.tail (k d)

theorem toOC_reaskOnly : ∀ (ps : List ℕ) (A : OC Q D α), toOC (reaskOnly ps A) = A
  | _, .ret _ => rfl
  | ps, .ask q k => by
      show OC.ask q (fun d => toOC (reaskOnly ps.tail (k d))) = OC.ask q k
      congr 1; funext d; exact toOC_reaskOnly ps.tail (k d)

theorem run_reaskOnly (H : Q → D) (ps : List ℕ) (A : OC Q D α) :
    (reaskOnly ps A).run H = A.run H := by
  rw [← toOC_run, toOC_reaskOnly]

theorem rlog_reaskOnly (H : Q → D) : ∀ (ps : List ℕ) (A : OC Q D α), rlog H (reaskOnly ps A) = []
  | _, .ret _ => rfl
  | ps, .ask q k => rlog_reaskOnly H ps.tail (k (H q))

theorem honest_reaskOnly [Inhabited Q] (H : Q → D) :
    ∀ (ps : List ℕ) (A : OC Q D α) (log : List Q),
      ReaskOk H ps A log → (OC.queries H A).length ≤ ps.length → Honest H (reaskOnly ps A) log
  | _, .ret _, _, _, _ => trivial
  | [], .ask q k, _, _, hlen => by simp [OC.queries_ask] at hlen
  | p :: ps, .ask q k, log, hOk, hlen => by
      have h0 := hOk 0 (by simp) (by simp [OC.queries_ask])
      simp only [List.getElem_cons_zero, OC.queries_ask, List.getD_cons_zero] at h0
      refine ⟨h0.1, h0.2, honest_reaskOnly H ps (k (H q)) log (fun i hi hiA => ?_) ?_⟩
      · have h := hOk (i + 1) (by simp; omega) (by rw [OC.queries_ask, List.length_cons]; omega)
        simpa [OC.queries_ask] using h
      · rw [OC.queries_ask, List.length_cons, List.length_cons] at hlen; omega

end ReaskOnly

/-! ## 1. Block frame writer twin (`encodeBlockJT`) -/

section BlkW

variable {lr : LeafRule} {L : ℕ} (lo : LeafOC lr L)

/-- Re-asked mask frontier packer (`QLEmit.packMaskOC`). -/
def packMaskT (tag : MTag) (g : Geom) (root : Dig) (opening : Block.MaskOpening)
    (cL offM : ℕ) (lvM : List (Array Dig)) (c : ℕ) : TOC (QB L) Dig (Except String (List UInt8)) :=
  match retainedMaskExtent g with
  | .error e => ret (.error e)
  | .ok extent =>
      if (opening.columns.flatMap encColumn).length ≠ extent then ret (.error "native opening length") else
      ebindC (reaskOnly (expPs cL (2 ^ 12) offM lvM (opening.columns.map (·.j)) 12)
        (packOCR lo tag (maskColumns g) root (opening.columns.flatMap encColumn))) c fun compact _ =>
      ret (if 2 ^ 32 ≤ compact.length then .error "oversized compact opening" else
        .ok (encFp2s opening.q ++ encFp2s opening.prox ++ leBytes 4 compact.length ++ compact))

theorem toOC_packMaskT (tag : MTag) (g : Geom) (root : Dig) (opening : Block.MaskOpening)
    (cL offM : ℕ) (lvM : List (Array Dig)) (c : ℕ) :
    toOC (packMaskT lo tag g root opening cL offM lvM c) = packMaskOC lo tag g root opening := by
  unfold packMaskT packMaskOC
  cases retainedMaskExtent g with
  | error e => rfl
  | ok extent =>
      dsimp only
      split_ifs
      · rfl
      · exact b1em_toOC_ebC _ c _ (toOC_reaskOnly _ _) fun _ _ => rfl

theorem rlog_packMaskT (G : QB L → Dig) (tag : MTag) (g : Geom) (root : Dig) (opening : Block.MaskOpening)
    (cL offM : ℕ) (lvM : List (Array Dig)) (c : ℕ) :
    rlog G (packMaskT lo tag g root opening cL offM lvM c) = [] := by
  unfold packMaskT
  cases retainedMaskExtent g with
  | error e => rfl
  | ok extent =>
      dsimp only
      split_ifs
      · rfl
      · unfold ebindC
        rw [rlog_bindC, rlog_reaskOnly]
        cases (reaskOnly _ _).run G <;> rfl

/-- Re-asked block frame writer (`QLEmit.encodeBlockJOC`). -/
def encodeBlockJT (tag : MTag) (g : Geom) (rev2 : Bool) (k : Fin blocks) (f : JFrame) (binding start endTag : Dig)
    (cL offM : ℕ) (lvM : List (Array Dig)) (c : ℕ) : TOC (QB L) Dig (Except String (List UInt8)) :=
  match jLimit g blocks (k.val + 1) rev2 blockTowerCap with
  | .error e => ret (.error e)
  | .ok limit =>
      if (g.slots.length ≠ g.terms.length || !jValidates g blockTowerCap f) = true then
        ret (.error "joint compact block opening shape")
      else ebindC (packMaskT lo tag g f.maskRoot f.maskOpen cL offM lvM c) c fun mask _ =>
        ret (ebPost k f binding start endTag limit mask)

theorem toOC_encodeBlockJT (tag : MTag) (g : Geom) (rev2 : Bool) (k : Fin blocks) (f : JFrame)
    (binding start endTag : Dig) (cL offM : ℕ) (lvM : List (Array Dig)) (c : ℕ) :
    toOC (encodeBlockJT lo tag g rev2 k f binding start endTag cL offM lvM c) =
      encodeBlockJOC lo tag g rev2 k f binding start endTag := by
  unfold encodeBlockJT encodeBlockJOC
  cases jLimit g blocks (k.val + 1) rev2 blockTowerCap with
  | error e => rfl
  | ok limit =>
      dsimp only
      split_ifs
      · rfl
      · exact b1em_toOC_ebC _ c _ (toOC_packMaskT lo _ _ _ _ _ _ _ _) fun _ _ => rfl

theorem rlog_encodeBlockJT (G : QB L → Dig) (tag : MTag) (g : Geom) (rev2 : Bool) (k : Fin blocks) (f : JFrame)
    (binding start endTag : Dig) (cL offM : ℕ) (lvM : List (Array Dig)) (c : ℕ) :
    rlog G (encodeBlockJT lo tag g rev2 k f binding start endTag cL offM lvM c) = [] := by
  unfold encodeBlockJT
  cases jLimit g blocks (k.val + 1) rev2 blockTowerCap with
  | error e => rfl
  | ok limit =>
      dsimp only
      split_ifs
      · rfl
      · unfold ebindC
        rw [rlog_bindC, rlog_packMaskT]
        cases (packMaskT lo tag g f.maskRoot f.maskOpen cL offM lvM c).run G <;> rfl

end BlkW

/-! ## 2. IN-C and OUT-C frame writer twins (`encodeInJT`, `encodeJOutT`) -/

section EpW

variable {lr : LeafRule} {L : ℕ} (lo : LeafOC lr L)

/-- Stored tree metadata for one retained opening group: `(depth, off, lv, positions)`. -/
abbrev GrpInfo := ℕ × ℕ × List (Array Dig) × List ℕ

/-- Re-asked IN-C group packer (`QLEmit.groupPackOC`). -/
def groupPackT (tag : MTag) (d : InWire.Group) (ordinary : List UInt8) (cL : ℕ) (gi : GrpInfo) (c : ℕ) :
    TOC (QB L) Dig (Except String (List UInt8)) :=
  match gpPre d ordinary with
  | .error e => ret (.error e)
  | .ok (p, first) =>
      bindC (reaskOnly (leafPs cL gi.2.1 first.j) (colLeafOC lo tag first.col first.salt)) c fun leaf c1 =>
      bindC (reaskOnly (pathPs cL (2 ^ gi.1) gi.2.1 first.j gi.2.2.1 0 gi.1)
        (jcFoldPathOC tag leaf first.j first.path)) c1 fun root c2 =>
      ebindC (reaskOnly (expPs cL (2 ^ gi.1) gi.2.1 gi.2.2.1 gi.2.2.2 gi.1)
        (packOCR lo tag d.columns root p.2)) c2 fun compact _ =>
      ret (if 2 ^ 32 ≤ compact.length then .error "oversized compact opening" else
        .ok (p.1 ++ leBytes 4 compact.length ++ compact))

theorem toOC_groupPackT (tag : MTag) (d : InWire.Group) (ordinary : List UInt8) (cL : ℕ) (gi : GrpInfo) (c : ℕ) :
    toOC (groupPackT lo tag d ordinary cL gi c) = groupPackOC lo tag d ordinary := by
  unfold groupPackT groupPackOC
  cases gpPre d ordinary with
  | error e => rfl
  | ok pf =>
      obtain ⟨p, first⟩ := pf
      dsimp only
      refine b1em_toOC_bC _ c _ (toOC_reaskOnly _ _) fun leaf c1 => ?_
      refine b1em_toOC_bC _ c1 _ (toOC_reaskOnly _ _) fun root c2 => ?_
      exact b1em_toOC_ebC _ c2 _ (toOC_reaskOnly _ _) fun _ _ => rfl

theorem rlog_groupPackT (G : QB L → Dig) (tag : MTag) (d : InWire.Group) (ordinary : List UInt8) (cL : ℕ) (gi : GrpInfo)
    (c : ℕ) : rlog G (groupPackT lo tag d ordinary cL gi c) = [] := by
  unfold groupPackT
  cases gpPre d ordinary with
  | error e => rfl
  | ok pf =>
      obtain ⟨p, first⟩ := pf
      dsimp only
      rw [rlog_bindC, rlog_reaskOnly, rlog_bindC, rlog_reaskOnly]
      unfold ebindC
      rw [rlog_bindC, rlog_reaskOnly]
      cases (reaskOnly _ _).run G <;> rfl

/-- Re-asked IN-C group loop (`QLEmit.writeGroupsOC`). -/
def writeGroupsT (tag : MTag) (g : StageGeom) (cL : ℕ) (gInfo : ℕ → GrpInfo) :
    List ℕ → List UInt8 → ℕ → TOC (QB L) Dig (Except String (List UInt8 × List UInt8))
  | [], raw, _ => ret (.ok ([], raw))
  | i :: rest, raw, c =>
      match wgPre g i raw with
      | .error e => ret (.error e)
      | .ok (d, plain, after) =>
          ebindC (groupPackT lo tag d plain cL (gInfo i) c) c fun compact c1 =>
          ebindC (writeGroupsT tag g cL gInfo rest after c1) c1 fun r _ => ret (.ok (compact ++ r.1, r.2))

theorem toOC_writeGroupsT (tag : MTag) (g : StageGeom) (cL : ℕ) (gInfo : ℕ → GrpInfo) :
    ∀ (is : List ℕ) (raw : List UInt8) (c : ℕ),
      toOC (writeGroupsT lo tag g cL gInfo is raw c) = writeGroupsOC lo tag g is raw
  | [], _, _ => rfl
  | i :: rest, raw, c => by
      rw [writeGroupsT, writeGroupsOC]
      cases wgPre g i raw with
      | error e => rfl
      | ok x =>
          obtain ⟨d, plain, after⟩ := x
          dsimp only
          refine b1em_toOC_ebC _ c _ (toOC_groupPackT lo _ _ _ _ _ _) fun compact c1 => ?_
          exact b1em_toOC_ebC _ c1 _ (toOC_writeGroupsT tag g cL gInfo rest after c1) fun _ _ => rfl

theorem rlog_writeGroupsT (G : QB L → Dig) (tag : MTag) (g : StageGeom) (cL : ℕ) (gInfo : ℕ → GrpInfo) :
    ∀ (is : List ℕ) (raw : List UInt8) (c : ℕ),
      rlog G (writeGroupsT lo tag g cL gInfo is raw c) = []
  | [], _, _ => rfl
  | i :: rest, raw, c => by
      rw [writeGroupsT]
      cases wgPre g i raw with
      | error e => rfl
      | ok x =>
          obtain ⟨d, plain, after⟩ := x
          dsimp only
          unfold ebindC
          rw [rlog_bindC, rlog_groupPackT]
          cases (groupPackT lo tag d plain cL (gInfo i) c).run G with
          | error err => rfl
          | ok compact =>
              dsimp only
              rw [rlog_bindC, rlog_writeGroupsT G tag g cL gInfo rest after _]
              cases (writeGroupsT lo tag g cL gInfo rest after _).run G <;> rfl

/-- Re-asked IN-C frame writer (`QLEmit.encodeInJOC`). -/
def encodeInJT (tag : MTag) (g : StageGeom) (s : StageSeg) (root binding start endTag : Dig)
    (cL : ℕ) (gInfo : ℕ → GrpInfo) (c : ℕ) : TOC (QB L) Dig (Except String (List UInt8)) :=
  match eiPre g s binding start endTag with
  | .error e => ret (.error e)
  | .ok (header, body, afterBody) =>
      ebindC (writeGroupsT lo tag g cL gInfo [0, 1, 2, 3] afterBody c) c fun pk _ =>
        ret (eiPost g root header body pk)

theorem toOC_encodeInJT (tag : MTag) (g : StageGeom) (s : StageSeg) (root binding start endTag : Dig)
    (cL : ℕ) (gInfo : ℕ → GrpInfo) (c : ℕ) :
    toOC (encodeInJT lo tag g s root binding start endTag cL gInfo c) =
      encodeInJOC lo tag g s root binding start endTag := by
  unfold encodeInJT encodeInJOC
  cases eiPre g s binding start endTag with
  | error e => rfl
  | ok x =>
      obtain ⟨header, body, afterBody⟩ := x
      dsimp only
      exact b1em_toOC_ebC _ c _ (toOC_writeGroupsT lo _ _ _ _ _ _ _) fun _ _ => rfl

theorem rlog_encodeInJT (G : QB L → Dig) (tag : MTag) (g : StageGeom) (s : StageSeg) (root binding start endTag : Dig)
    (cL : ℕ) (gInfo : ℕ → GrpInfo) (c : ℕ) :
    rlog G (encodeInJT lo tag g s root binding start endTag cL gInfo c) = [] := by
  unfold encodeInJT
  cases eiPre g s binding start endTag with
  | error e => rfl
  | ok x =>
      obtain ⟨header, body, afterBody⟩ := x
      dsimp only
      unfold ebindC
      rw [rlog_bindC, rlog_writeGroupsT]
      cases (writeGroupsT lo tag g cL gInfo [0, 1, 2, 3] afterBody c).run G <;> rfl

/-- Re-asked OUT-C native root helper (`QLEmitOut.nativeRootOC`). -/
def nativeRootT (tag : MTag) (D : RetainedFrontier.Columns) (native : List UInt8) (cL : ℕ) (gi : GrpInfo) (c : ℕ) :
    TOC (QB L) Dig (Except String Dig) :=
  match rdRecord D native with
  | .error e => ret (.error e)
  | .ok ((i, raw, path), _) =>
      ebindC (reaskOnly (leafPs cL gi.2.1 i) (payloadLeafOC lo tag D raw)) c fun leaf c1 =>
      bindC (reaskOnly (pathPs cL (2 ^ gi.1) gi.2.1 i gi.2.2.1 0 gi.1) (jcFoldPathOC tag leaf i path)) c1 fun r _ =>
        ret (.ok r)

theorem toOC_nativeRootT (tag : MTag) (D : RetainedFrontier.Columns) (native : List UInt8) (cL : ℕ) (gi : GrpInfo)
    (c : ℕ) : toOC (nativeRootT lo tag D native cL gi c) = nativeRootOC lo tag D native := by
  unfold nativeRootT nativeRootOC
  cases rdRecord D native with
  | error e => rfl
  | ok x =>
      obtain ⟨⟨i, raw, path⟩, rest⟩ := x
      dsimp only
      refine b1em_toOC_ebC _ c _ (toOC_reaskOnly _ _) fun leaf c1 => ?_
      exact b1em_toOC_bC _ c1 _ (toOC_reaskOnly _ _) fun _ _ => rfl

theorem rlog_nativeRootT (G : QB L → Dig) (tag : MTag) (D : RetainedFrontier.Columns) (native : List UInt8)
    (cL : ℕ) (gi : GrpInfo) (c : ℕ) : rlog G (nativeRootT lo tag D native cL gi c) = [] := by
  unfold nativeRootT
  cases rdRecord D native with
  | error e => rfl
  | ok x =>
      obtain ⟨⟨i, raw, path⟩, rest⟩ := x
      dsimp only
      unfold ebindC
      rw [rlog_bindC, rlog_reaskOnly]
      cases (reaskOnly _ _).run G with
      | error err => rfl
      | ok leaf => rw [rlog_bindC, rlog_reaskOnly]; rfl

/-- Re-asked OUT-C group packer (`QLEmitOut.packOutOC`). -/
def packOutT (tag : MTag) (g : StageGeom) (i : ℕ) (ordinary : List UInt8) (cL : ℕ) (gi : GrpInfo) (c : ℕ) :
    TOC (QB L) Dig (Except String (List UInt8)) :=
  match poPre g i ordinary with
  | .error e => ret (.error e)
  | .ok (d, head, native) =>
      ebindC (nativeRootT lo tag d native cL gi c) c fun root c1 =>
      ebindC (reaskOnly (expPs cL (2 ^ gi.1) gi.2.1 gi.2.2.1 gi.2.2.2 gi.1)
        (packOCR lo tag d root native)) c1 fun compact _ =>
      ret (if 2 ^ 32 ≤ compact.length then .error "oversized compact opening" else
        .ok (head ++ leBytes 4 compact.length ++ compact))

theorem toOC_packOutT (tag : MTag) (g : StageGeom) (i : ℕ) (ordinary : List UInt8) (cL : ℕ) (gi : GrpInfo) (c : ℕ) :
    toOC (packOutT lo tag g i ordinary cL gi c) = packOutOC lo tag g i ordinary := by
  unfold packOutT packOutOC
  cases poPre g i ordinary with
  | error e => rfl
  | ok x =>
      obtain ⟨d, head, native⟩ := x
      dsimp only
      refine b1em_toOC_ebC _ c _ (toOC_nativeRootT lo _ _ _ _ _ _) fun root c1 => ?_
      exact b1em_toOC_ebC _ c1 _ (toOC_reaskOnly _ _) fun _ _ => rfl

theorem rlog_packOutT (G : QB L → Dig) (tag : MTag) (g : StageGeom) (i : ℕ) (ordinary : List UInt8)
    (cL : ℕ) (gi : GrpInfo) (c : ℕ) : rlog G (packOutT lo tag g i ordinary cL gi c) = [] := by
  unfold packOutT
  cases poPre g i ordinary with
  | error e => rfl
  | ok x =>
      obtain ⟨d, head, native⟩ := x
      dsimp only
      unfold ebindC
      rw [rlog_bindC, rlog_nativeRootT]
      cases (nativeRootT lo tag d native cL gi c).run G with
      | error err => rfl
      | ok root =>
          dsimp only
          rw [rlog_bindC, rlog_reaskOnly]
          cases (reaskOnly _ _).run G <;> rfl

/-- Re-asked OUT-C frame writer (`QLEmitOut.encodeJOutOC`). -/
def encodeJOutT (tag : MTag) (g : StageGeom) (J : JointGeo) (s : StageSeg) (jointBytes : List UInt8)
    (binding start endTag : Dig) (cL : ℕ) (gInfo : ℕ → GrpInfo) (c : ℕ) :
    TOC (QB L) Dig (Except String (List UInt8)) :=
  match ejPre g J s jointBytes binding start endTag with
  | .error e => ret (.error e)
  | .ok (leading, m) =>
      ebindC (packOutT lo tag g 0 m.1 cL (gInfo 0) c) c fun cm c1 =>
      match jTake (g.g.blk.openingLen g.g.aGroups g.g.aRows) m.2 with
      | .error e => ret (.error e)
      | .ok a =>
          ebindC (packOutT lo tag g 1 a.1 cL (gInfo 1) c1) c1 fun ca c2 =>
          match jTake (g.g.blk.openingLen g.g.hGroups g.g.hRows) a.2 with
          | .error e => ret (.error e)
          | .ok h =>
              ebindC (packOutT lo tag g 2 h.1 cL (gInfo 2) c2) c2 fun ch _ =>
                ret (ejPost g J jointBytes leading.1 cm ca ch h.2)

theorem toOC_encodeJOutT (tag : MTag) (g : StageGeom) (J : JointGeo) (s : StageSeg) (jointBytes : List UInt8)
    (binding start endTag : Dig) (cL : ℕ) (gInfo : ℕ → GrpInfo) (c : ℕ) :
    toOC (encodeJOutT lo tag g J s jointBytes binding start endTag cL gInfo c) =
      encodeJOutOC (packOutOC lo tag g) g J s jointBytes binding start endTag := by
  unfold encodeJOutT encodeJOutOC
  cases ejPre g J s jointBytes binding start endTag with
  | error e => rfl
  | ok x =>
      obtain ⟨leading, m⟩ := x
      dsimp only
      refine b1em_toOC_ebC _ c _ (toOC_packOutT lo _ _ _ _ _ _ _) fun cm c1 => ?_
      cases jTake (g.g.blk.openingLen g.g.aGroups g.g.aRows) m.2 with
      | error err => rfl
      | ok a =>
          dsimp only
          refine b1em_toOC_ebC _ c1 _ (toOC_packOutT lo _ _ _ _ _ _ _) fun ca c2 => ?_
          cases jTake (g.g.blk.openingLen g.g.hGroups g.g.hRows) a.2 with
          | error err => rfl
          | ok h =>
              dsimp only
              exact b1em_toOC_ebC _ c2 _ (toOC_packOutT lo _ _ _ _ _ _ _) fun _ _ => rfl

theorem rlog_encodeJOutT (G : QB L → Dig) (tag : MTag) (g : StageGeom) (J : JointGeo) (s : StageSeg)
    (jointBytes : List UInt8) (binding start endTag : Dig) (cL : ℕ) (gInfo : ℕ → GrpInfo) (c : ℕ) :
    rlog G (encodeJOutT lo tag g J s jointBytes binding start endTag cL gInfo c) = [] := by
  unfold encodeJOutT
  cases ejPre g J s jointBytes binding start endTag with
  | error e => rfl
  | ok x =>
      obtain ⟨leading, m⟩ := x
      dsimp only
      unfold ebindC
      rw [rlog_bindC, rlog_packOutT]
      cases (packOutT lo tag g 0 m.1 cL (gInfo 0) c).run G with
      | error err => rfl
      | ok cm =>
          dsimp only
          cases jTake (g.g.blk.openingLen g.g.aGroups g.g.aRows) m.2 with
          | error err => rfl
          | ok a =>
              dsimp only
              rw [rlog_bindC, rlog_packOutT]
              cases (packOutT lo tag g 1 a.1 cL (gInfo 1) _).run G with
              | error err => rfl
              | ok ca =>
                  dsimp only
                  cases jTake (g.g.blk.openingLen g.g.hGroups g.g.hRows) a.2 with
                  | error err => rfl
                  | ok h =>
                      dsimp only
                      rw [rlog_bindC, rlog_packOutT]
                      cases (packOutT lo tag g 2 h.1 cL (gInfo 2) _).run G <;> rfl

end EpW

/-! ## 3. Emitter twins (`emitJInT`, `emitBlockT`, `emitJOutT`) -/

section Emit

variable {lr : LeafRule} {L : ℕ} (lo : LeafOC lr L) {Source Wide : Type}

/-- Position info exported by `emitJInT`. -/
structure InEmitI where
  cPos0 : ℕ
  cBind : ℕ
  inCI : InCI
  cPosEnd : ℕ
  posM : List ℕ
  posA : List ℕ
  posH : List ℕ
  posT : List ℕ
  deriving Inhabited

/-- Position info exported by `emitBlockT`. -/
structure BlkEmitI where
  cPos0 : ℕ
  cStage : ℕ
  blkI : BlkI
  cPosEnd : ℕ
  posM : List ℕ
  deriving Inhabited

/-- Position info exported by `emitJOutT`. -/
structure OutEmitI where
  cPos0 : ℕ
  outCI : OutCI
  jInfo : JInfo
  cPosEnd : ℕ
  posM : List ℕ
  posA : List ℕ
  posH : List ℕ
  deriving Inhabited

/-- Group metadata extracted from an IN-C stage run (`M, A, H, Tok`). -/
def inGrpInfo (depthAH depthTok offTok : ℕ) (lvTok : List (Array Dig)) (inCI : InCI) (seg : StageSeg) :
    ℕ → GrpInfo
  | 0 => (12, inCI.offM, inCI.lvM, seg.core.maskOpen.columns.map (·.j))
  | 1 => (depthAH, inCI.offA, inCI.lvA, seg.core.aOpen.columns.map (·.j))
  | 2 => (depthAH, inCI.offH, inCI.lvH, seg.core.hOpen.columns.map (·.j))
  | _ => (depthTok, offTok, lvTok, (seg.closes.headD IncV.ozk0).columns.map (·.j))

/-- Group metadata extracted from an OUT-C stage run (`M, A, H`). -/
def outGrpInfo (depthAH : ℕ) (outCI : OutCI) (seg : StageSeg) : ℕ → GrpInfo
  | 0 => (12, outCI.offM, outCI.lvM, seg.core.maskOpen.columns.map (·.j))
  | 1 => (depthAH, outCI.offA, outCI.lvA, seg.core.aOpen.columns.map (·.j))
  | _ => (depthAH, outCI.offH, outCI.lvH, seg.core.hOpen.columns.map (·.j))

/-- **The IN-C emitter twin** (`QLEmit.emitJInOC`). -/
def emitJInT (stmtD : Dig → Dig) (tag : MTag) (g : StageGeom) (depthAH depthTok offTok : ℕ)
    (lvTok : List (Array Dig)) (cL : ℕ)
    (proveT : State (Owner Source) → ℕ → TOC (QB L) Dig (Except String ((StageSeg × LivePairs × Census × Tr) × InCI)))
    (before : State (Owner Source)) (c : ℕ) :
    TOC (QB L) Dig (Except String ((State (Owner Source) × Frame) × InEmitI)) :=
  if before.cursor = .inC ∧ before.root = none ∧ before.transcript.key.isSome = true then
    bindC (ofOC (posOC before.transcript)) c fun w c1 =>
    bindC (ofOC (jOpsOC before.transcript (jBindOps (stmtD before.binding) before.owner.sourceSeal.root))) c1
      fun t c2 =>
    let opened : BoundIn Source := ⟨w, ⟨before.cursor, t, before.binding, some before.owner.sourceSeal.root,
      before.joint, before.owner⟩⟩
    ebindC (proveT opened.state c2) c2 fun r c3 =>
    bindC (ofOC (posOC r.1.2.2.2)) c3 fun endTag c4 =>
    ebindC (encodeInJT lo tag g r.1.1 opened.state.owner.sourceSeal.root opened.state.binding opened.wireStart endTag
      cL (inGrpInfo depthAH depthTok offTok lvTok r.2 r.1.1) c4) c4 fun frame _ =>
    ret (.ok ((stateAfter opened.state Cursor.inC.next r.1.2.1 r.1.2.2.1 r.1.2.2.2, frame),
      ⟨c, c1, r.2, c3, r.1.1.core.maskOpen.columns.map (·.j), r.1.1.core.aOpen.columns.map (·.j),
        r.1.1.core.hOpen.columns.map (·.j), (r.1.1.closes.headD IncV.ozk0).columns.map (·.j)⟩))
  else ret (.error "joint input must start unbound at the keyed IN-C cursor")

theorem fgt_emitJInT (stmtD : Dig → Dig) (tag : MTag) (g : StageGeom) (depthAH depthTok offTok : ℕ)
    (lvTok : List (Array Dig)) (cL : ℕ)
    (proveT : State (Owner Source) → ℕ → TOC (QB L) Dig (Except String ((StageSeg × LivePairs × Census × Tr) × InCI)))
    (proveOC : State (Owner Source) → OC (QB L) Dig (Except String (StageSeg × LivePairs × Census × Tr)))
    (hp : ∀ st c', fgt (Except.map Prod.fst) (proveT st c') = proveOC st)
    (before : State (Owner Source)) (c : ℕ) :
    fgt (Except.map Prod.fst) (emitJInT lo stmtD tag g depthAH depthTok offTok lvTok cL proveT before c) =
      emitJInOC lo stmtD tag g proveOC before := by
  unfold emitJInT emitJInOC enterJInOC
  split_ifs
  · unfold ebind
    rw [b1_oc_bind_assoc]
    refine b1em_fgt_bC _ c _ (toOC_ofOC _) fun w c1 => ?_
    rw [b1_oc_bind_assoc]
    refine b1em_fgt_bC _ c1 _ (toOC_ofOC _) fun t c2 => ?_
    refine fgt_ebindC _ c2 _ _ _ (hp _ c2) fun r c3 => ?_
    refine b1em_fgt_bC _ c3 _ (toOC_ofOC _) fun endTag c4 => ?_
    exact b1em_fgt_ebC_plain _ c4 _ (toOC_encodeInJT lo _ _ _ _ _ _ _ _ _ _) fun _ _ => rfl
  · rfl

/-- **The block emitter twin** (`QLEmit.emitBlockOC`), re-asking `posOC before.transcript` at `prevPos`. -/
def emitBlockT (tag : MTag) (bdig : ℕ → Dig) (geom : Fin blocks → Geom) (rev2 : Fin blocks → Bool) (cL : ℕ)
    (proveT : Fin blocks → WireRun.RunState Source → ℕ →
      TOC (QB L) Dig (Except String ((JFrame × LivePairs × Census × Tr) × BlkI)))
    (k : Fin blocks) (before : WireRun.RunState Source) (prevPos c : ℕ) :
    TOC (QB L) Dig (Except String ((WireRun.RunState Source × Frame) × BlkEmitI)) :=
  if before.cursor ≠ .block k ∨ before.root ≠ some before.owner.sourceSeal.root then
    ret (.error "joint block requires its reached cursor and bound root")
  else
  bindC (reaskOnly [prevPos, prevPos + 1] (posOC before.transcript)) c fun start c1 =>
  bindC (ofOC (jOpsOC before.transcript (jStageOps k.val (bdig k.val)))) c1 fun t c2 =>
  ebindC (proveT k { before with transcript := t } c2) c2 fun r c3 =>
  bindC (ofOC (posOC r.1.2.2.2)) c3 fun endTag c4 =>
  ebindC (encodeBlockJT lo tag (geom k) (rev2 k) k r.1.1 before.binding start endTag cL r.2.offM r.2.lvM c4) c4
    fun bytes _ =>
  ret (.ok ((⟨(Cursor.block k).next, r.1.2.2.2, before.binding, before.root, ⟨r.1.2.1.next, r.1.2.2.1⟩,
    ⟨before.owner.sourceSeal, r.1.2.1⟩⟩, bytes), ⟨prevPos, c1, r.2, c3, r.1.1.maskOpen.columns.map (·.j)⟩))

theorem fgt_emitBlockT (tag : MTag) (bdig : ℕ → Dig) (geom : Fin blocks → Geom) (rev2 : Fin blocks → Bool) (cL : ℕ)
    (proveT : Fin blocks → WireRun.RunState Source → ℕ →
      TOC (QB L) Dig (Except String ((JFrame × LivePairs × Census × Tr) × BlkI)))
    (proveOC : Fin blocks → WireRun.RunState Source → OC (QB L) Dig (Except String (JFrame × LivePairs × Census × Tr)))
    (hp : ∀ k' st c', fgt (Except.map Prod.fst) (proveT k' st c') = proveOC k' st)
    (k : Fin blocks) (before : WireRun.RunState Source) (prevPos c : ℕ) :
    fgt (Except.map Prod.fst) (emitBlockT lo tag bdig geom rev2 cL proveT k before prevPos c) =
      emitBlockOC lo tag bdig geom rev2 proveOC k before := by
  unfold emitBlockT emitBlockOC
  split_ifs
  · rfl
  · refine b1em_fgt_bC _ c _ (toOC_reaskOnly _ _) fun start c1 => ?_
    refine b1em_fgt_bC _ c1 _ (toOC_ofOC _) fun t c2 => ?_
    refine fgt_ebindC _ c2 _ _ _ (hp k _ c2) fun r c3 => ?_
    refine b1em_fgt_bC _ c3 _ (toOC_ofOC _) fun endTag c4 => ?_
    exact b1em_fgt_ebC_plain _ c4 _ (toOC_encodeBlockJT lo _ _ _ _ _ _ _ _ _ _ _ _) fun _ _ => rfl

/-- **The joint finish twin** (`QLEmitJOut.finishJointOC`). -/
def finishJointT (evalClaims : Census → Option Wide)
    (attachT : Source → Wide → Tr → ℕ → TOC (QB L) Dig (Option ((List UInt8 × Tr) × JInfo)))
    (src : Source) (p : LivePairs) (claims : Census) (afterEndpoint : Tr) (c : ℕ) :
    TOC (QB L) Dig (Option (Finished Wide (List UInt8) × JInfo)) :=
  match finishCensusProjection ⟨p.next, claims⟩ with
  | none => ret none
  | some cn =>
      match evalClaims cn with
      | none => ret none
      | some w =>
          bindC (attachT src w afterEndpoint c) c fun r _ =>
            ret (r.map fun x => (⟨afterEndpoint, cn, w, x.1.1, x.1.2⟩, x.2))

theorem fgt_finishJointT (evalClaims : Census → Option Wide)
    (attachT : Source → Wide → Tr → ℕ → TOC (QB L) Dig (Option ((List UInt8 × Tr) × JInfo)))
    (attachOC : Source → Wide → Tr → OC (QB L) Dig (Option (List UInt8 × Tr)))
    (hA : ∀ src w t c', fgt (Option.map Prod.fst) (attachT src w t c') = attachOC src w t)
    (src : Source) (p : LivePairs) (claims : Census) (afterEndpoint : Tr) (c : ℕ) :
    fgt (Option.map Prod.fst) (finishJointT evalClaims attachT src p claims afterEndpoint c) =
      finishJointOC evalClaims attachOC src p claims afterEndpoint := by
  unfold finishJointT finishJointOC
  cases finishCensusProjection ⟨p.next, claims⟩ with
  | none => rfl
  | some cn =>
      dsimp only
      cases evalClaims cn with
      | none => rfl
      | some w =>
          dsimp only
          rw [← hA src w afterEndpoint c]
          unfold fgt
          rw [toOC_bindC_eq (G := fun r => .ret (r.map fun x => (⟨afterEndpoint, cn, w, x.1.1, x.1.2⟩, x.2))) _ c _
            (fun _ _ => rfl), b1_oc_bind_assoc, b1_oc_bind_assoc]
          congr 1; funext r
          cases r <;> rfl

/-- **The OUT-C emitter twin** (`QLEmitJOut.emitJOutOC`), re-asking `posOC before.transcript` at `prevPos`. -/
def emitJOutT (tag : MTag) (g : StageGeom) (J : JointGeo) (depthAH cL : ℕ)
    (evalClaims : Census → Option Wide)
    (attachT : Source → Wide → Tr → ℕ → TOC (QB L) Dig (Option ((List UInt8 × Tr) × JInfo)))
    (proveT : State (Owner Source) → ℕ → TOC (QB L) Dig (Except String ((StageSeg × LivePairs × Census × Tr) × OutCI)))
    (before : State (Owner Source)) (prevPos c : ℕ) :
    TOC (QB L) Dig (Except String (FinalOut Source Wide × OutEmitI)) :=
  ebindC (proveT before c) c fun r c1 =>
  if before.cursor ≠ .outC ∨ before.root ≠ some before.owner.sourceSeal.root then
    ret (.error "joint output must use the existing OUT-C cursor and bound root")
  else
  match InWire.validateStageWireShape g r.1.1 with
  | .error e => ret (.error e)
  | .ok _ =>
  bindC (finishJointT evalClaims attachT before.owner.sourceSeal.source r.1.2.1 r.1.2.2.1 r.1.2.2.2 c1) c1 fun fo c2 =>
  match fo with
  | none => ret (.error "joint output census or attachment refused")
  | some (finished, jInfo) =>
      bindC (reaskOnly [prevPos, prevPos + 1] (posOC before.transcript)) c2 fun st c3 =>
      bindC (ofOC (posOC finished.afterTower)) c3 fun et c4 =>
      ebindC (encodeJOutT lo tag g J r.1.1 finished.proof before.binding st et cL (outGrpInfo depthAH r.2 r.1.1) c4) c4
        fun frame _ =>
      ret (.ok (⟨finished, frame, stateAfter before .done r.1.2.1 finished.census finished.afterTower⟩,
        ⟨prevPos, r.2, jInfo, c3, r.1.1.core.maskOpen.columns.map (·.j), r.1.1.core.aOpen.columns.map (·.j),
          r.1.1.core.hOpen.columns.map (·.j)⟩))

theorem fgt_emitJOutT (tag : MTag) (g : StageGeom) (J : JointGeo) (depthAH cL : ℕ)
    (evalClaims : Census → Option Wide)
    (attachT : Source → Wide → Tr → ℕ → TOC (QB L) Dig (Option ((List UInt8 × Tr) × JInfo)))
    (attachOC : Source → Wide → Tr → OC (QB L) Dig (Option (List UInt8 × Tr)))
    (hA : ∀ src w t c', fgt (Option.map Prod.fst) (attachT src w t c') = attachOC src w t)
    (proveT : State (Owner Source) → ℕ → TOC (QB L) Dig (Except String ((StageSeg × LivePairs × Census × Tr) × OutCI)))
    (proveOC : State (Owner Source) → OC (QB L) Dig (Except String (StageSeg × LivePairs × Census × Tr)))
    (hp : ∀ st c', fgt (Except.map Prod.fst) (proveT st c') = proveOC st)
    (before : State (Owner Source)) (prevPos c : ℕ) :
    fgt (Except.map Prod.fst) (emitJOutT lo tag g J depthAH cL evalClaims attachT proveT before prevPos c) =
      emitJOutOC lo tag g J evalClaims attachOC proveOC before := by
  unfold emitJOutT emitJOutOC writeJOutOC
  refine fgt_ebindC _ c _ _ _ (hp before c) fun r c1 => ?_
  split_ifs
  · rfl
  · unfold ebind
    cases InWire.validateStageWireShape g r.1.1 with
    | error e => rfl
    | ok _ =>
        dsimp only
        have hfj := fgt_finishJointT evalClaims attachT attachOC hA before.owner.sourceSeal.source r.1.2.1 r.1.2.2.1
          r.1.2.2.2 c1
        unfold fgt at hfj
        rw [← hfj, b1_oc_bind_assoc]
        refine fgt_bindC_eq _ c1 _ fun fo c2 => ?_
        cases fo with
        | none => rfl
        | some fj =>
            obtain ⟨finished, jInfo⟩ := fj
            dsimp only
            refine b1em_fgt_bC _ c2 _ (toOC_reaskOnly _ _) fun st c3 => ?_
            refine b1em_fgt_bC _ c3 _ (toOC_ofOC _) fun et c4 => ?_
            exact b1em_fgt_ebC_plain _ c4 _ (toOC_encodeJOutT lo _ _ _ _ _ _ _ _ _ _ _) fun _ _ => rfl

end Emit

/-! ## 4. Non-vacuity: empty group writer + out-of-range group failure control -/

section NonVac

def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := List UInt8
  premises raw := raw = [1]
  honestAccepts raw :=
    (∀ (G : QB 64 → Dig) (tag : MTag) (g : StageGeom) (gi : ℕ → GrpInfo),
      (writeGroupsT (lrV2OC (L := 64)) tag g 1 gi [] raw 0).run G = .ok ([], raw) ∧
      rlog G (writeGroupsT (lrV2OC (L := 64)) tag g 1 gi [] raw 0) = []) ∧
    ∀ (G : QB 64 → Dig) (tag : MTag) (g : StageGeom) (gi : ℕ → GrpInfo),
      (writeGroupsT (lrV2OC (L := 64)) tag g 1 gi [4] raw 0).run G = .error "unexpected IN-C retained group"

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨[1], rfl, fun _ _ _ _ => ⟨rfl, rfl⟩, fun _ _ _ _ => rfl⟩

end NonVac

end ZK60.Lib.SegmentRun.JPrivacy.B1Emit
