/-
D102 step 7, lane J7 closure, session 18, option (A) piece 3 (Neon 2026-12-05T06:45:00Z, the record-field finding
06:42:26Z): **the installed IN-C and OUT-C segment decoders as oracle computations.**

The installed `RunSteps.decodeIn` (`RunPub.runStepsPub_decodeIn`: `InWire.decodeInstalledJInBytes H`, i.e.
`decode_joint_in` with the four retained groups each restored by `InWire.groupRead H`) and `RunSteps.decodeOut`
(`RunPub.runStepsPub_decodeOut`: `OutWire.decodeJointOut` with `RetainedFrontier.expandOut H`, three retained groups)
READ THE ORACLE through their frontier expansions. This file gives both as oracle computations that ask exactly the
expansions' queries:

* `exB`, `exBO` (a refusable step, then an oracle computation), `jDecOpensOC` (the openings in order, each an oracle
  computation; `jDecOpensOC_run`, `jDecOpensOC_bounded`: the sum of the per-opening budgets);
* IN-C: `groupReadOC` (`groupReadOC_run`), `decodeJointInOC` (`decodeJointInOC_run`: J's `decodeJointIn` at the
  opening decoder `fun i k r => (opOC i k r).run G`), **`decInOC`** with **`decInOC_run`** (`(decInOC V bytes b
  s).run G = (runStepsPub (liftH G) V).decodeIn bytes b s`, the installed field exactly) and **`decInOC_bounded`**
  (`Σ_{j<4} inB g j`, `inB g j = (2 + depth)·count` of retained group `j`); the SHAPED decoder for the adapter's
  segment type `JInSeg`: **`jDecInOC`** with **`jDecInOC_run`** (`= jDecIn … (groupRead (liftH G) tag g) …`, the
  model's shaped decoder at the installed opening reader);
* OUT-C: `jOutRetainedReadOC`, `expandOutOC` (`expandOutOC_run`: `= RetainedFrontier.expandOut (liftH G) …`),
  `decodeJOutEndpointOC` (`decodeJOutEndpointOC_run`), **`decOutOC`** with **`decOutOC_run`** (`(decOutOC V bytes b
  s).run G = (runStepsPub (liftH G) V).decodeOut bytes b s`) and **`decOutOC_bounded`** (`Σ_{j<3} outB g j`).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the opening loop with a one-query opening reader on two keys asks two
queries: it is bounded by `2` and NOT by `1` (`jDecOpensOC_asks2`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.DecOC
import Batteries.Tactic.OpenPrivate
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.DecIO

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J
open ZK60.J.Run (jTake jDigOf jDecOpens decodeJointIn jDecIn decodeJointIn_shaped JInSeg JIncShaped)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.RetainedFrontierOC (expandOC expandOC_run expandOC_bounded)
open ZK60.Lib.SegmentRun.JHonest.WireVerify (PublicInstance)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunPub (runStepsPub runStepsPub_decodeIn runStepsPub_decodeOut)
open ZK60.Lib.SegmentRun.JRunSoundClosure.DecOC (rdRestoreOC rdRestoreOC_run rdRestoreOC_bounded bind_ret_bounded)
open private decodeJAttachment from ZK60Formal.Lib.SegmentRun.JHonest.OutWire

/-! ## 1. Refusable steps and the openings loop -/

section Ex

variable {L : ℕ} {ε α β : Type}

theorem ocRun_ret (G : QB L → Dig) (a : α) : (OC.ret a : OC (QB L) Dig α).run G = a := rfl

/-- A refusable pure step, then an oracle computation. -/
def exB (x : Except ε α) (f : α → OC (QB L) Dig (Except ε β)) : OC (QB L) Dig (Except ε β) :=
  match x with
  | .ok a => f a
  | .error e => .ret (.error e)

/-- A refusable oracle computation, then another. -/
def exBO (x : OC (QB L) Dig (Except ε α)) (f : α → OC (QB L) Dig (Except ε β)) : OC (QB L) Dig (Except ε β) :=
  x.bind fun r => exB r f

theorem exB_run (G : QB L → Dig) (x : Except ε α) (f : α → OC (QB L) Dig (Except ε β)) :
    (exB x f).run G = x >>= fun a => (f a).run G := by
  rcases x with e | a <;> rfl

theorem exBO_run (G : QB L → Dig) (x : OC (QB L) Dig (Except ε α)) (f : α → OC (QB L) Dig (Except ε β)) :
    (exBO x f).run G = x.run G >>= fun a => (f a).run G := by
  unfold exBO
  rw [OC.run_bind]
  exact exB_run G _ f

theorem exB_bounded (x : Except ε α) (f : α → OC (QB L) Dig (Except ε β)) (n : ℕ) (hf : ∀ a, (f a).Bounded n) :
    (exB x f).Bounded n := by
  rcases x with e | a
  · trivial
  · exact hf a

theorem exBO_bounded (x : OC (QB L) Dig (Except ε α)) (f : α → OC (QB L) Dig (Except ε β)) (n₁ n₂ : ℕ)
    (hx : x.Bounded n₁) (hf : ∀ a, (f a).Bounded n₂) : (exBO x f).Bounded (n₁ + n₂) :=
  OC.Bounded.bind hx fun r => exB_bounded r f n₂ hf

/-- **The openings decoded in order** (`jDecOpens`), each opening an oracle computation. -/
def jDecOpensOC (opOC : ℕ → List UInt8 → List UInt8 → OC (QB L) Dig (Except String (List UInt8 × List UInt8))) :
    ℕ → List (List UInt8) → List UInt8 → OC (QB L) Dig (Except String (List UInt8 × List UInt8))
  | _, [], raw => .ret (.ok ([], raw))
  | i, k :: ks, raw =>
    exBO (opOC i k raw) fun p => exBO (jDecOpensOC opOC (i + 1) ks p.2) fun q => .ret (.ok (p.1 ++ q.1, q.2))

theorem jDecOpensOC_run (G : QB L → Dig)
    (opOC : ℕ → List UInt8 → List UInt8 → OC (QB L) Dig (Except String (List UInt8 × List UInt8))) :
    ∀ (i : ℕ) (ks : List (List UInt8)) (raw : List UInt8),
      (jDecOpensOC opOC i ks raw).run G = jDecOpens (fun i k r => (opOC i k r).run G) i ks raw
  | _, [], _ => rfl
  | i, k :: ks, raw => by
    simp only [jDecOpensOC, jDecOpens, exBO_run, ocRun_ret, jDecOpensOC_run G opOC (i + 1) ks]

theorem jDecOpensOC_bounded
    (opOC : ℕ → List UInt8 → List UInt8 → OC (QB L) Dig (Except String (List UInt8 × List UInt8))) (b : ℕ → ℕ)
    (hb : ∀ i k r, (opOC i k r).Bounded (b i)) :
    ∀ (i : ℕ) (ks : List (List UInt8)) (raw : List UInt8),
      (jDecOpensOC opOC i ks raw).Bounded (∑ j ∈ Finset.range ks.length, b (i + j))
  | _, [], _ => trivial
  | i, k :: ks, raw => by
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [Nat.add_zero, ← Nat.add_assoc, Nat.add_right_comm i _ 1]
    rw [Nat.add_comm]
    unfold jDecOpensOC
    refine exBO_bounded _ _ _ _ (hb i k raw) fun p => ?_
    have := exBO_bounded (L := L) _ (fun q : List UInt8 × List UInt8 =>
      (OC.ret (.ok (p.1 ++ q.1, q.2)) : OC (QB L) Dig (Except String (List UInt8 × List UInt8)))) _ 0
      (jDecOpensOC_bounded opOC b hb (i + 1) ks p.2) (fun _ => trivial)
    simpa using this

end Ex

/-! ## 2. IN-C: `decode_joint_in` with its four restored groups asked -/

section In

variable {L : ℕ}

/-- **`InWire.groupRead`** with the group's frontier expansion asked. -/
def groupReadOC (tag : MTag) (g : StageGeom) (i : ℕ) (key raw : List UInt8) :
    OC (QB L) Dig (Except String (List UInt8 × List UInt8)) :=
  exB (match InWire.groupAt g i with
    | some d => .ok d
    | none => .error "unexpected IN-C retained group") fun d =>
  exB (match digOf? key with
    | some root => .ok root
    | none => .error "invalid retained root extent") fun root =>
  rdRestoreOC d.clear (InWire.groupBound d) (expandOC tag d.columns root) raw

theorem groupReadOC_run (G : QB L → Dig) (tag : MTag) (g : StageGeom) (i : ℕ) (key raw : List UInt8) :
    (groupReadOC tag g i key raw).run G = InWire.groupRead (liftH G) tag g i key raw := by
  unfold groupReadOC InWire.groupRead
  simp only [exB_run, rdRestoreOC_run, expandOC_run]
  rcases InWire.groupAt g i with _ | d <;> rcases digOf? key with _ | root <;> rfl

/-- The budget of retained group `i`: its expansion's `(2 + depth) · count`. -/
def inB (g : StageGeom) (i : ℕ) : ℕ :=
  match InWire.groupAt g i with
  | some d => (2 + d.columns.depth) * d.columns.count
  | none => 0

theorem groupReadOC_bounded (tag : MTag) (g : StageGeom) (i : ℕ) (key raw : List UInt8) :
    (groupReadOC (L := L) tag g i key raw).Bounded (inB g i) := by
  unfold groupReadOC inB
  rcases InWire.groupAt g i with _ | d
  · trivial
  · rcases digOf? key with _ | root
    · trivial
    · exact rdRestoreOC_bounded d.clear (InWire.groupBound d) _ _ (fun w => expandOC_bounded tag d.columns root w) raw

/-- **`decode_joint_in`** (`decodeJointIn`) with each opening an oracle computation. -/
def decodeJointInOC (g : StageGeom) (geomOk : Bool) (pfx limit segTrailer : ℕ)
    (opOC : ℕ → List UInt8 → List UInt8 → OC (QB L) Dig (Except String (List UInt8 × List UInt8)))
    (incoming binding start : Dig) (bytes : List UInt8) : OC (QB L) Dig (Except String (StageSeg × Dig × Dig)) :=
  if geomOk = false then .ret (.error "joint endpoint geometry does not match installed stage") else
  if limit < bytes.length then .ret (.error "joint endpoint exceeds its geometry") else
  exB (ZK60.J.Blk.rdJHeader (ZK60.J.blocks + 2) 0 binding start bytes) fun hr =>
  exB (jTake 32 hr.2) fun p0 =>
  exB (jDigOf p0.1) fun jroot =>
  exB (jTake (pfx - ZK60.J.Blk.runHeader) p0.2) fun p1 =>
  exB (jTake 32 p1.1) fun pa =>
  exB (jTake 32 pa.2) fun ph =>
  exB (jTake 32 ph.2) fun pm =>
  exBO (jDecOpensOC opOC 0 [pm.1, pa.1, ph.1, incoming.toList] p1.2) fun po =>
  .ret (jTake segTrailer po.2 >>= fun pt =>
    if pt.2 ≠ [] then .error "trailing joint endpoint bytes" else
    decodeStage g binding start (bytes.take ZK60.J.Blk.runHeader ++ (p1.1 ++ (po.1 ++ pt.1))) >>= fun r =>
    .ok (r.1, jroot, r.2))

theorem decodeJointInOC_run (G : QB L → Dig) (g : StageGeom) (geomOk : Bool) (pfx limit segTrailer : ℕ)
    (opOC : ℕ → List UInt8 → List UInt8 → OC (QB L) Dig (Except String (List UInt8 × List UInt8)))
    (incoming binding start : Dig) (bytes : List UInt8) :
    (decodeJointInOC g geomOk pfx limit segTrailer opOC incoming binding start bytes).run G
      = decodeJointIn g geomOk pfx limit segTrailer (fun i k r => (opOC i k r).run G) incoming binding start
        bytes := by
  unfold decodeJointInOC decodeJointIn
  split_ifs
  · rfl
  · rfl
  · simp only [exB_run, exBO_run, jDecOpensOC_run, ocRun_ret]

theorem decodeJointInOC_bounded (g : StageGeom) (geomOk : Bool) (pfx limit segTrailer : ℕ)
    (opOC : ℕ → List UInt8 → List UInt8 → OC (QB L) Dig (Except String (List UInt8 × List UInt8))) (b : ℕ → ℕ)
    (hb : ∀ i k r, (opOC i k r).Bounded (b i)) (incoming binding start : Dig) (bytes : List UInt8) :
    (decodeJointInOC g geomOk pfx limit segTrailer opOC incoming binding start bytes).Bounded
      (∑ j ∈ Finset.range 4, b j) := by
  unfold decodeJointInOC
  split_ifs
  · trivial
  · trivial
  · refine exB_bounded _ _ _ fun hr => exB_bounded _ _ _ fun p0 => exB_bounded _ _ _ fun jroot =>
      exB_bounded _ _ _ fun p1 => exB_bounded _ _ _ fun pa => exB_bounded _ _ _ fun ph =>
      exB_bounded _ _ _ fun pm => ?_
    have := exBO_bounded (L := L) _ (fun po : List UInt8 × List UInt8 =>
      (OC.ret (jTake segTrailer po.2 >>= fun pt =>
        if pt.2 ≠ [] then .error "trailing joint endpoint bytes" else
        decodeStage g binding start (bytes.take ZK60.J.Blk.runHeader ++ (p1.1 ++ (po.1 ++ pt.1))) >>= fun r =>
        .ok (r.1, jroot, r.2)) : OC (QB L) Dig (Except String (StageSeg × Dig × Dig)))) _ 0
      (jDecOpensOC_bounded opOC b hb 0 [pm.1, pa.1, ph.1, incoming.toList] p1.2) (fun _ => trivial)
    simpa using this

/-- **The installed IN-C decoder as an oracle computation** (`InWire.decodeInstalledJInBytes`): `decodeJointInOC` at
the installed geometry, prefix, limit and trailer, each retained group restored by `groupReadOC`. -/
def decInOCg (tag : MTag) (g : StageGeom) (incoming : Dig) (bytes : List UInt8) (binding start : Dig) :
    OC (QB L) Dig (Option (StageSeg × Dig × Dig)) :=
  (decodeJointInOC g (InWire.jInWireGeomOk g) (InWire.jInWirePrefix g) (InWire.jInWireLimit g) 32
    (groupReadOC tag g) incoming binding start bytes).bind fun r => .ret r.toOption

theorem decInOCg_run (G : QB L → Dig) (tag : MTag) (g : StageGeom) (incoming : Dig) (bytes : List UInt8)
    (binding start : Dig) :
    (decInOCg tag g incoming bytes binding start).run G
      = InWire.decodeInstalledJInBytes (liftH G) tag g incoming bytes binding start := by
  unfold decInOCg InWire.decodeInstalledJInBytes InWire.decodeInstalledJIn
  rw [OC.run_bind, decodeJointInOC_run]
  simp only [groupReadOC_run, ocRun_ret]

variable {PublicBlock : Type}

/-- **The installed record's `decodeIn` as an oracle computation.** -/
def decInOC (V : PublicInstance PublicBlock) (bytes : List UInt8) (binding start : Dig) :
    OC (QB L) Dig (Option (StageSeg × Dig × Dig)) :=
  decInOCg V.maskTag (InWire.jInStageGeom V.input) V.tokenRoot bytes binding start

/-- **The run equation**: the installed field, exactly. -/
theorem decInOC_run (G : QB L → Dig) (V : PublicInstance PublicBlock) (bytes : List UInt8) (binding start : Dig) :
    (decInOC V bytes binding start).run G = (runStepsPub (liftH G) V).decodeIn bytes binding start := by
  rw [runStepsPub_decodeIn]
  exact decInOCg_run G _ _ _ bytes binding start

/-- **The budget**: the four retained groups' expansions. -/
theorem decInOC_bounded (V : PublicInstance PublicBlock) (bytes : List UInt8) (binding start : Dig) :
    (decInOC (L := L) V bytes binding start).Bounded
      (∑ j ∈ Finset.range 4, inB (InWire.jInStageGeom V.input) j) :=
  bind_ret_bounded (decodeJointInOC_bounded _ _ _ _ _ _ _ (groupReadOC_bounded _ _) _ _ _ bytes) _

/-- The model's segment shape, read off a decoder result (`JIncShaped`, decided classically). -/
noncomputable def shapeIn (Vi : IncV) (p : ZK60.ProtocolClassify.RtPart)
    (r : Except String (StageSeg × Dig × Dig)) : Option (JInSeg Vi p × Dig × Dig) :=
  match r with
  | .ok (seg, root, e) =>
    haveI := Classical.propDecidable (JIncShaped Vi p seg)
    if h : JIncShaped Vi p seg then some (⟨seg, h⟩, root, e) else none
  | .error _ => none

theorem shapeIn_ok (Vi : IncV) (p : ZK60.ProtocolClassify.RtPart) (seg : StageSeg) (root e : Dig)
    (h : JIncShaped Vi p seg) : shapeIn Vi p (.ok (seg, root, e)) = some (⟨seg, h⟩, root, e) := by
  unfold shapeIn
  dsimp only
  exact dif_pos h

/-- **The SHAPED IN-C decoder** (the model's `jDecIn`, segment type `JInSeg`) with its openings asked. -/
noncomputable def jDecInOC (Vi : IncV) (p : ZK60.ProtocolClassify.RtPart) (Gs : StageGeom) (geomOk : Bool)
    (pfx limit segTrailer : ℕ)
    (opOC : ℕ → List UInt8 → List UInt8 → OC (QB L) Dig (Except String (List UInt8 × List UInt8)))
    (incoming : Dig) (bytes : List UInt8) (binding start : Dig) : OC (QB L) Dig (Option (JInSeg Vi p × Dig × Dig)) :=
  (decodeJointInOC Gs geomOk pfx limit segTrailer opOC incoming binding start bytes).bind fun r =>
    .ret (shapeIn Vi p r)

/-- **The shaped decoder's run equation**: the model's `jDecIn` at the opening reader `fun i k r => (opOC i k r).run
G` (the shape by `decodeJointIn_shaped` at the contract `Ic`). -/
theorem jDecInOC_run (G : QB L → Dig) (Vi : IncV) (p : ZK60.ProtocolClassify.RtPart) (Gs : StageGeom)
    (Ic : ZK60.ProtocolClassify.RtInc L (fun _ : Unit => Vi) (fun _ => Gs) p) (geomOk : Bool)
    (pfx limit segTrailer : ℕ)
    (opOC : ℕ → List UInt8 → List UInt8 → OC (QB L) Dig (Except String (List UInt8 × List UInt8)))
    (incoming : Dig) (bytes : List UInt8) (binding start : Dig) :
    (jDecInOC Vi p Gs geomOk pfx limit segTrailer opOC incoming bytes binding start).run G
      = jDecIn Vi p Gs Ic geomOk pfx limit segTrailer (fun i k r => (opOC i k r).run G) incoming bytes binding
        start := by
  unfold jDecInOC jDecIn
  rw [OC.run_bind, decodeJointInOC_run, ocRun_ret]
  split
  · rename_i seg root e hd
    exact (congrArg (shapeIn Vi p) hd).trans (shapeIn_ok Vi p seg root e
      (decodeJointIn_shaped Vi p Gs Ic geomOk pfx limit segTrailer _ incoming binding start bytes seg root e hd))
  · rename_i err hd
    rw [hd]
    rfl

theorem jDecInOC_bounded (Vi : IncV) (p : ZK60.ProtocolClassify.RtPart) (Gs : StageGeom) (geomOk : Bool)
    (pfx limit segTrailer : ℕ)
    (opOC : ℕ → List UInt8 → List UInt8 → OC (QB L) Dig (Except String (List UInt8 × List UInt8))) (b : ℕ → ℕ)
    (hb : ∀ i k r, (opOC i k r).Bounded (b i)) (incoming : Dig) (bytes : List UInt8) (binding start : Dig) :
    (jDecInOC Vi p Gs geomOk pfx limit segTrailer opOC incoming bytes binding start).Bounded
      (∑ j ∈ Finset.range 4, b j) :=
  bind_ret_bounded (decodeJointInOC_bounded _ _ _ _ _ _ b hb _ _ _ bytes) _

end In

/-! ## 3. OUT-C: `decode_joint_out` with its three restored groups asked -/

section Out

variable {L : ℕ}

/-- **`OutWire.jOutRetainedRead`** with the group's expansion an oracle computation. -/
def jOutRetainedReadOC (g : StageGeom)
    (expOC : ℕ → List UInt8 → List UInt8 → OC (QB L) Dig (Except String (List UInt8)))
    (i : ℕ) (key raw : List UInt8) : OC (QB L) Dig (Except String (List UInt8 × List UInt8)) :=
  match i with
  | 0 => rdRestoreOC (2 * g.g.maskVec * 16)
      (OutWire.jOutColumnsLimit g.g.maskChecks g.g.mRows g.g.maskPath) (expOC 0 key) raw
  | 1 => rdRestoreOC ((g.g.aGroups + 1) * g.g.blk.vec * 16)
      (OutWire.jOutColumnsLimit g.g.blk.checks g.g.aRows g.g.blk.path) (expOC 1 key) raw
  | 2 => rdRestoreOC ((g.g.hGroups + 1) * g.g.blk.vec * 16)
      (OutWire.jOutColumnsLimit g.g.blk.checks g.g.hRows g.g.blk.path) (expOC 2 key) raw
  | _ + 3 => .ret (.error "unexpected OUT-C retained group")

theorem jOutRetainedReadOC_run (G : QB L → Dig) (g : StageGeom)
    (expOC : ℕ → List UInt8 → List UInt8 → OC (QB L) Dig (Except String (List UInt8))) (i : ℕ) (key raw : List UInt8) :
    (jOutRetainedReadOC g expOC i key raw).run G
      = OutWire.jOutRetainedRead g (fun i key w => (expOC i key w).run G) i key raw := by
  rcases i with _ | _ | _ | i
  · exact rdRestoreOC_run G _ _ _ raw
  · exact rdRestoreOC_run G _ _ _ raw
  · exact rdRestoreOC_run G _ _ _ raw
  · rfl

/-- **`RetainedFrontier.expandOut`** as an oracle computation (`expandOC` at the group's columns and root). -/
def expandOutOC (tag : MTag) (g : StageGeom) (i : ℕ) (key compact : List UInt8) :
    OC (QB L) Dig (Except String (List UInt8)) :=
  exB (match RetainedFrontier.outColumns g i with
    | some d => .ok d
    | none => .error "unexpected OUT-C retained group") fun d =>
  exB (match digOf? key with
    | some root => .ok root
    | none => .error "invalid retained root extent") fun root =>
  expandOC tag d root compact

theorem expandOutOC_run (G : QB L → Dig) (tag : MTag) (g : StageGeom) (i : ℕ) (key compact : List UInt8) :
    (expandOutOC tag g i key compact).run G = RetainedFrontier.expandOut (liftH G) tag g i key compact := by
  unfold expandOutOC RetainedFrontier.expandOut
  simp only [exB_run, expandOC_run]
  rcases RetainedFrontier.outColumns g i with _ | d <;> rcases digOf? key with _ | root <;> rfl

/-- The budget of OUT-C's retained group `i`: its expansion's `(2 + depth) · count`. -/
def outB (g : StageGeom) (i : ℕ) : ℕ :=
  match RetainedFrontier.outColumns g i with
  | some d => (2 + d.depth) * d.count
  | none => 0

theorem expandOutOC_bounded (tag : MTag) (g : StageGeom) (i : ℕ) (key compact : List UInt8) :
    (expandOutOC (L := L) tag g i key compact).Bounded (outB g i) := by
  unfold expandOutOC outB
  rcases RetainedFrontier.outColumns g i with _ | d
  · trivial
  · rcases digOf? key with _ | root
    · trivial
    · exact expandOC_bounded tag d root compact

theorem jOutRetainedReadOC_bounded (tag : MTag) (g : StageGeom) (i : ℕ) (key raw : List UInt8) :
    (jOutRetainedReadOC (L := L) g (expandOutOC tag g) i key raw).Bounded (outB g i) := by
  rcases i with _ | _ | _ | i
  · exact rdRestoreOC_bounded _ _ _ _ (fun w => expandOutOC_bounded tag g 0 key w) raw
  · exact rdRestoreOC_bounded _ _ _ _ (fun w => expandOutOC_bounded tag g 1 key w) raw
  · exact rdRestoreOC_bounded _ _ _ _ (fun w => expandOutOC_bounded tag g 2 key w) raw
  · trivial

/-- **`decodeJOutEndpoint`** with each opening an oracle computation. -/
def decodeJOutEndpointOC {Proof : Type} (g : StageGeom) (geomOk : Bool) (pfx limit jointSize segTrailer : ℕ)
    (opOC : ℕ → List UInt8 → List UInt8 → OC (QB L) Dig (Except String (List UInt8 × List UInt8)))
    (proofDec : List UInt8 → Except String Proof) (binding start : Dig) (bytes : List UInt8) :
    OC (QB L) Dig (Except String (StageSeg × Proof × Dig)) :=
  if geomOk = false then .ret (.error "joint endpoint geometry does not match installed stage") else
  if limit < bytes.length then .ret (.error "joint endpoint exceeds its geometry") else
  exB (ZK60.J.Blk.rdJHeader (blocks + 2) outIndex binding start bytes) fun hr =>
  exB (jTake (pfx - ZK60.J.Blk.runHeader) hr.2) fun body =>
  exB (jTake 32 body.1) fun pa =>
  exB (jTake 32 pa.2) fun ph =>
  exB (jTake 32 ph.2) fun pm =>
  exBO (jDecOpensOC opOC 0 [pm.1, pa.1, ph.1] body.2) fun po =>
  .ret (jTake jointSize po.2 >>= fun att =>
    proofDec att.1 >>= fun proof =>
    jTake segTrailer att.2 >>= fun pt =>
    if pt.2 ≠ [] then .error "trailing joint endpoint bytes" else
    decodeStage g binding start (bytes.take ZK60.J.Blk.runHeader ++ (body.1 ++ (po.1 ++ pt.1))) >>= fun r =>
    .ok (r.1, proof, r.2))

theorem decodeJOutEndpointOC_run {Proof : Type} (G : QB L → Dig) (g : StageGeom) (geomOk : Bool)
    (pfx limit jointSize segTrailer : ℕ)
    (opOC : ℕ → List UInt8 → List UInt8 → OC (QB L) Dig (Except String (List UInt8 × List UInt8)))
    (proofDec : List UInt8 → Except String Proof) (binding start : Dig) (bytes : List UInt8) :
    (decodeJOutEndpointOC g geomOk pfx limit jointSize segTrailer opOC proofDec binding start bytes).run G
      = OutWire.decodeJOutEndpoint g geomOk pfx limit jointSize segTrailer (fun i k r => (opOC i k r).run G)
        proofDec binding start bytes := by
  unfold decodeJOutEndpointOC OutWire.decodeJOutEndpoint
  split_ifs
  · rfl
  · rfl
  · simp only [exB_run, exBO_run, jDecOpensOC_run, ocRun_ret]

theorem decodeJOutEndpointOC_bounded {Proof : Type} (g : StageGeom) (geomOk : Bool)
    (pfx limit jointSize segTrailer : ℕ)
    (opOC : ℕ → List UInt8 → List UInt8 → OC (QB L) Dig (Except String (List UInt8 × List UInt8))) (b : ℕ → ℕ)
    (hb : ∀ i k r, (opOC i k r).Bounded (b i)) (proofDec : List UInt8 → Except String Proof)
    (binding start : Dig) (bytes : List UInt8) :
    (decodeJOutEndpointOC g geomOk pfx limit jointSize segTrailer opOC proofDec binding start bytes).Bounded
      (∑ j ∈ Finset.range 3, b j) := by
  unfold decodeJOutEndpointOC
  split_ifs
  · trivial
  · trivial
  · refine exB_bounded _ _ _ fun hr => exB_bounded _ _ _ fun body => exB_bounded _ _ _ fun pa =>
      exB_bounded _ _ _ fun ph => exB_bounded _ _ _ fun pm => ?_
    have := exBO_bounded (L := L) _ (fun po : List UInt8 × List UInt8 =>
      (OC.ret (jTake jointSize po.2 >>= fun att =>
        proofDec att.1 >>= fun proof =>
        jTake segTrailer att.2 >>= fun pt =>
        if pt.2 ≠ [] then .error "trailing joint endpoint bytes" else
        decodeStage g binding start (bytes.take ZK60.J.Blk.runHeader ++ (body.1 ++ (po.1 ++ pt.1))) >>= fun r =>
        .ok (r.1, proof, r.2)) : OC (QB L) Dig (Except String (StageSeg × Proof × Dig)))) _ 0
      (jDecOpensOC_bounded opOC b hb 0 [pm.1, pa.1, ph.1] body.2) (fun _ => trivial)
    simpa using this

variable {PublicBlock : Type}

/-- The installed OUT-C stage geometry. -/
def gOut (V : PublicInstance PublicBlock) : StageGeom :=
  OutWire.jOutStageGeom V.output.pub V.output.geo.bLogN V.output.blk

/-- **The installed record's `decodeOut` as an oracle computation** (`OutWire.decodeJointOut` with
`expandOutOC`). -/
def decOutOC (V : PublicInstance PublicBlock) (bytes : List UInt8) (binding start : Dig) :
    OC (QB L) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)) :=
  (decodeJOutEndpointOC (gOut V) (OutWire.jOutWireGeomOk (gOut V)) (OutWire.jOutWirePrefix (gOut V))
    (OutWire.jOutWireLimit (gOut V) OutWire.shield3bOutJointGeo)
    (ZK60.B6b.TowerExec.jointWireLen OutWire.shield3bOutJointGeo) 32
    (jOutRetainedReadOC (gOut V) (expandOutOC V.maskTag (gOut V)))
    (decodeJAttachment OutWire.shield3bOutJointGeo) binding start bytes).bind fun r => .ret r.toOption

/-- **The run equation**: the installed field, exactly. -/
theorem decOutOC_run (G : QB L → Dig) (V : PublicInstance PublicBlock) (bytes : List UInt8) (binding start : Dig) :
    (decOutOC V bytes binding start).run G = (runStepsPub (liftH G) V).decodeOut bytes binding start := by
  rw [runStepsPub_decodeOut]
  unfold decOutOC OutWire.decodeJointOut
  rw [OC.run_bind, decodeJOutEndpointOC_run]
  simp only [jOutRetainedReadOC_run, expandOutOC_run, ocRun_ret]
  rfl

/-- **The budget**: the three retained groups' expansions. -/
theorem decOutOC_bounded (V : PublicInstance PublicBlock) (bytes : List UInt8) (binding start : Dig) :
    (decOutOC (L := L) V bytes binding start).Bounded (∑ j ∈ Finset.range 3, outB (gOut V) j) :=
  bind_ret_bounded (decodeJOutEndpointOC_bounded _ _ _ _ _ _ _ (outB (gOut V))
    (jOutRetainedReadOC_bounded V.maskTag (gOut V)) _ _ _ bytes) _

end Out

/-! ## Non-vacuity -/

section NonVac

/-- An opening reader asking one query (the 32-byte zero message), consuming nothing. -/
def op1 : ℕ → List UInt8 → List UInt8 → OC (QB 64) Dig (Except String (List UInt8 × List UInt8)) :=
  fun _ _ raw => .ask (none, ⟨List.replicate 32 0, by simp⟩) fun _ => .ret (.ok ([], raw))

/-- **The openings loop asks once per key**: on two keys, not bounded by `1`. -/
theorem jDecOpensOC_asks2 : ¬ (jDecOpensOC op1 0 [[], []] []).Bounded 1 := by
  intro h
  simp only [jDecOpensOC, exBO, exB, op1, OC.bind, OC.Bounded] at h
  exact h zeroDig

/-- The component's non-vacuity (gate convention): the openings loop with a one-query reader on two keys is bounded
by `2` and not by `1`. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := True
  honestAccepts _ := (jDecOpensOC op1 0 [[], []] []).Bounded 2 ∧ ¬ (jDecOpensOC op1 0 [[], []] []).Bounded 1

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := by
  refine ⟨(), trivial, ?_, jDecOpensOC_asks2⟩
  have := jDecOpensOC_bounded op1 (fun _ => 1) (fun _ _ _ _ => trivial) 0 [[], []] []
  simpa using this

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.DecIO
