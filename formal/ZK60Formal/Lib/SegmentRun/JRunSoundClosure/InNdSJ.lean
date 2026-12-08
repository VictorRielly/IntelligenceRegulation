/-
Profile J v2 (D109), the far case's counts at the salted leaf: **the IN-C decoder at a leaf rule as an oracle
computation, and its query budget at S by closed evaluation**.

At a leaf rule the installed IN-C decoder (`LeafRuleRun.decodeInstalledJInBytesR lr`) restores its four retained
groups with `LeafRuleRun.groupReadR lr`, whose frontier expansion is `LeafRuleProver.expandR lr`. With the leaf asked
by a `QLTree.LeafOC lr L` (`bd` queries per leaf; `bd = 1` at `lrV2OC`, `2` at `lrV1OC`):

* `groupReadOCR` (`groupReadOCR_run`: `= groupReadR lr (liftH G) …`), `inBR` (`(bd + depth) · count`),
  `groupReadOCR_bounded`;
* `decInOCgR` (`decInOCgR_run`: `= decodeInstalledJInBytesR lr (liftH G) …`), `decInOCgR_bounded`;
* **`decInJS`** (the SHAPED decoder `DecIO.jDecInOC` at `groupReadOCR`), **`decInJS_run`** (its run is
  `DecIO.shapeIn` of `decodeInstalledJInR lr (liftH G) …`), **`decInJS_bounded`** (`∑_{j<4} inBR bd`).

The counts at S's IN-C verifier `LeafRuleExec.shdP_incVR` (a structure update of `shdP_incV` changing only the three
opening checks; every count reads the unchanged fields):

* `rcIncPart_congr`, **`rcIncPart_R`** (`rcIncPart (shdP_incVR lr …) = rcIncPart (shdP_incV …)`), `jInStageGeom_R`;
* **`jIncLen_S`** (`602`), **`jIncSqs_S`**, **`jIncSq_S`** (FarAdSJ's `hsqs`, `hsq`, `hlen` at S);
* **`jInNd_S`**: `∑_{j<4} inBR 1 (jInStageGeom (shdP_incVR lrV2 …)) j = 14,080` (one leaf query per column instead of
  two: `15,104 − 4·256`); **`jInNd_S_le`**: `≤ 15,104`, v1's evaluation (`FarDepJ.jInNd_J`), so the far fold at
  `qa + 15,719` (`FarDepJ`) covers S unchanged;
* `jInNd_R_v1`: at `bd = 2` the same sum IS v1's `15,104` (the evaluation is v1's, per field).

No premise. Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at `bd = 1` S's budget is `14,080` for every IN-C public
input; failure control `fxNdS_bd2`: at `bd = 2` it is `15,104 ≠ 14,080` (the leaf's query count is load-bearing).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FarDepJ
import ZK60Formal.Lib.SegmentRun.JPrivacy.QLFront
import ZK60Formal.Lib.SegmentRun.JPrivacy.LeafRuleRun
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.InNdSJ

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.ProtocolClassify ZK60.J
open ZK60.J.Run (jIncPart decodeJointIn JInSeg)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (LeafOC lrV2OC lrV1OC)
open ZK60.Lib.SegmentRun.JPrivacy.QLFront (expandOCR expandOCR_run expandOCR_bounded)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule lrV2 shdP_incVR incVAtR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRun (groupReadR decodeInstalledJInR decodeInstalledJInBytesR)
open ZK60.Lib.SegmentRun.JRunSoundClosure.DecIO (exB exB_run exB_bounded ocRun_ret decodeJointInOC
  decodeJointInOC_run decodeJointInOC_bounded jDecInOC shapeIn inB)
open ZK60.Lib.SegmentRun.JRunSoundClosure.DecOC (rdRestoreOC rdRestoreOC_run rdRestoreOC_bounded bind_ret_bounded)

/-! ## 1. The IN-C decoder at a leaf rule, by queries -/

section Dec

variable {lr : LeafRule} {L : ℕ} (lo : LeafOC lr L)

/-- **`groupReadR lr` by queries**: the group, the root, then the retained restore with `expandOCR`. -/
def groupReadOCR (tag : MTag) (g : StageGeom) (i : ℕ) (key raw : List UInt8) :
    OC (QB L) Dig (Except String (List UInt8 × List UInt8)) :=
  exB (match InWire.groupAt g i with
    | some d => .ok d
    | none => .error "unexpected IN-C retained group") fun d =>
  exB (match digOf? key with
    | some root => .ok root
    | none => .error "invalid retained root extent") fun root =>
  rdRestoreOC d.clear (InWire.groupBound d) (expandOCR lo tag d.columns root) raw

theorem groupReadOCR_run (G : QB L → Dig) (tag : MTag) (g : StageGeom) (i : ℕ) (key raw : List UInt8) :
    (groupReadOCR lo tag g i key raw).run G = groupReadR lr (liftH G) tag g i key raw := by
  unfold groupReadOCR groupReadR
  simp only [exB_run, rdRestoreOC_run, expandOCR_run]
  rcases InWire.groupAt g i with _ | d <;> rcases digOf? key with _ | root <;> rfl

/-- The budget of retained group `i` at a leaf of `bd` queries: `(bd + depth) · count`. -/
def inBR (bd : ℕ) (g : StageGeom) (i : ℕ) : ℕ :=
  match InWire.groupAt g i with
  | some d => (bd + d.columns.depth) * d.columns.count
  | none => 0

theorem groupReadOCR_bounded (tag : MTag) (g : StageGeom) (i : ℕ) (key raw : List UInt8) :
    (groupReadOCR lo tag g i key raw).Bounded (inBR lo.bd g i) := by
  unfold groupReadOCR inBR
  rcases InWire.groupAt g i with _ | d
  · trivial
  · rcases digOf? key with _ | root
    · trivial
    · exact rdRestoreOC_bounded d.clear (InWire.groupBound d) _ _
        (fun w => expandOCR_bounded lo tag d.columns root w) raw

/-- **`decodeInstalledJInBytesR lr` by queries.** -/
def decInOCgR (tag : MTag) (g : StageGeom) (incoming : Dig) (bytes : List UInt8) (binding start : Dig) :
    OC (QB L) Dig (Option (StageSeg × Dig × Dig)) :=
  (decodeJointInOC g (InWire.jInWireGeomOk g) (InWire.jInWirePrefix g) (InWire.jInWireLimit g) 32
    (groupReadOCR lo tag g) incoming binding start bytes).bind fun r => .ret r.toOption

theorem decInOCgR_run (G : QB L → Dig) (tag : MTag) (g : StageGeom) (incoming : Dig) (bytes : List UInt8)
    (binding start : Dig) :
    (decInOCgR lo tag g incoming bytes binding start).run G
      = decodeInstalledJInBytesR lr (liftH G) tag g incoming bytes binding start := by
  unfold decInOCgR decodeInstalledJInBytesR decodeInstalledJInR
  rw [OC.run_bind, decodeJointInOC_run]
  simp only [groupReadOCR_run, ocRun_ret]

theorem decInOCgR_bounded (tag : MTag) (g : StageGeom) (incoming : Dig) (bytes : List UInt8) (binding start : Dig) :
    (decInOCgR lo tag g incoming bytes binding start).Bounded (∑ j ∈ Finset.range 4, inBR lo.bd g j) :=
  bind_ret_bounded (decodeJointInOC_bounded _ _ _ _ _ _ _ (groupReadOCR_bounded lo tag g) _ _ _ bytes) _

/-- **The shaped IN-C decoder at a leaf rule** (the model's segment type `JInSeg`), by queries. -/
noncomputable def decInJS (Vi : IncV) (p : RtPart) (tag : MTag) (g : StageGeom) (incoming : Dig) :
    List UInt8 → Dig → Dig → OC (QB L) Dig (Option (JInSeg Vi p × Dig × Dig)) :=
  jDecInOC Vi p g (InWire.jInWireGeomOk g) (InWire.jInWirePrefix g) (InWire.jInWireLimit g) 32
    (groupReadOCR lo tag g) incoming

/-- **Its run**: the shape of the leaf-rule decoder's answer at `liftH G`. -/
theorem decInJS_run (G : QB L → Dig) (Vi : IncV) (p : RtPart) (tag : MTag) (g : StageGeom) (incoming : Dig)
    (bytes : List UInt8) (binding start : Dig) :
    (decInJS lo Vi p tag g incoming bytes binding start).run G
      = shapeIn Vi p (decodeInstalledJInR lr (liftH G) tag g incoming binding start bytes) := by
  unfold decInJS jDecInOC decodeInstalledJInR
  rw [OC.run_bind, decodeJointInOC_run, ocRun_ret]
  simp only [groupReadOCR_run]

/-- **Its budget**: the four retained groups' expansions at the leaf's query count. -/
theorem decInJS_bounded (Vi : IncV) (p : RtPart) (tag : MTag) (g : StageGeom) (incoming : Dig) (bytes : List UInt8)
    (binding start : Dig) :
    (decInJS lo Vi p tag g incoming bytes binding start).Bounded (∑ j ∈ Finset.range 4, inBR lo.bd g j) :=
  bind_ret_bounded (decodeJointInOC_bounded _ _ _ _ _ _ _ (groupReadOCR_bounded lo tag g) _ _ _ bytes) _

end Dec

/-! ## 2. The counts at S -/

section Counts

/-- **`rcIncPart` reads only the public numbers, the geometry, the block dimension and the draws.** -/
theorem rcIncPart_congr (V V' : IncV) (hpub : V.pub = V'.pub) (hgeo : V.geo = V'.geo) (hblk : V.blk = V'.blk)
    (hd : (V.bp rcCx0).draws = (V'.bp rcCx0).draws) (q eq : ℕ) : rcIncPart V q eq = rcIncPart V' q eq := by
  unfold rcIncPart
  rw [ZK60.Exec.Link.shapeLen_eq, ZK60.Exec.Link.shapeLen_eq, ZK60.Exec.Link.shapeSq_eq, ZK60.Exec.Link.shapeSq_eq, hd]
  simp only [IncV.lay, IncV.geom, hpub, hgeo, hblk]

section Fields

variable (lr : LeafRule) (tag : MTag) (pub : IncPub) (geo : IncGeo) (blk ed : ZK60.Exec.Block.Dim) (a b c d : ℕ)

theorem incVAtR_pub : (incVAtR lr tag pub geo blk ed a b c d).pub = pub := rfl
theorem incVAtR_geo : (incVAtR lr tag pub geo blk ed a b c d).geo = geo := rfl
theorem incVAtR_blk : (incVAtR lr tag pub geo blk ed a b c d).blk = blk := rfl
theorem incVAtR_ed : (incVAtR lr tag pub geo blk ed a b c d).ed = ed := rfl
theorem incVAt_pub : (incVAt tag pub geo blk ed a b c d).pub = pub := rfl
theorem incVAt_geo : (incVAt tag pub geo blk ed a b c d).geo = geo := rfl
theorem incVAt_blk : (incVAt tag pub geo blk ed a b c d).blk = blk := rfl
theorem incVAt_ed : (incVAt tag pub geo blk ed a b c d).ed = ed := rfl

/-- The draws of a stage verifier's slot schedule are its public numbers' draws. -/
theorem bp_draws (V : IncV) (cx : IncCtx) : (V.bp cx).draws = incDraws V.pub := rfl

/-- **The twin's profile is v1's** (abstract arguments). -/
theorem rcIncPart_incVAtR (q eq : ℕ) :
    rcIncPart (incVAtR lr tag pub geo blk ed a b c d) q eq = rcIncPart (incVAt tag pub geo blk ed a b c d) q eq := by
  refine rcIncPart_congr _ _ ((incVAtR_pub lr tag pub geo blk ed a b c d).trans (incVAt_pub tag pub geo blk ed a b c d).symm)
    ((incVAtR_geo lr tag pub geo blk ed a b c d).trans (incVAt_geo tag pub geo blk ed a b c d).symm)
    ((incVAtR_blk lr tag pub geo blk ed a b c d).trans (incVAt_blk tag pub geo blk ed a b c d).symm) ?_ q eq
  rw [bp_draws, bp_draws, incVAtR_pub, incVAt_pub]

/-- **The twin's wire geometry is v1's** (abstract arguments). -/
theorem jInStageGeom_incVAtR :
    InWire.jInStageGeom (incVAtR lr tag pub geo blk ed a b c d)
      = InWire.jInStageGeom (incVAt tag pub geo blk ed a b c d) := by
  unfold InWire.jInStageGeom IncV.geom IncV.lay
  rw [incVAtR_pub, incVAtR_geo, incVAtR_blk, incVAtR_ed, incVAt_pub, incVAt_geo, incVAt_blk, incVAt_ed]

end Fields

variable (lr : LeafRule) (tag : MTag) (Rp : ClassifyRunPublicP shieldS0) (embDigest : Dig)
  (embFold : List Fp2 → List Fp2) (bInRow : ℕ)

/-- **S's IN-C profile is v1's.** -/
theorem rcIncPart_R (q eq : ℕ) :
    rcIncPart (shdP_incVR lr tag Rp embDigest embFold bInRow) q eq
      = rcIncPart (shdP_incV tag Rp embDigest embFold bInRow) q eq := by
  rw [shdP_incVR, shdP_incV]
  exact rcIncPart_incVAtR lr tag _ _ _ _ 2 3 256 256 q eq

/-- **S's IN-C wire geometry is v1's.** -/
theorem jInStageGeom_R :
    InWire.jInStageGeom (shdP_incVR lr tag Rp embDigest embFold bInRow)
      = InWire.jInStageGeom (shdP_incV tag Rp embDigest embFold bInRow) := by
  rw [shdP_incVR, shdP_incV]
  exact jInStageGeom_incVAtR lr tag _ _ _ _ 2 3 256 256

/-- **IN-C's operation count at S: `602`** (v1's). -/
theorem jIncLen_S : (jIncPart (rcIncPart (shdP_incVR lr tag Rp embDigest embFold bInRow) 256 256)).len = 602 := by
  rw [rcIncPart_R]
  exact InLenJ.jIncLen_J tag Rp embDigest embFold bInRow

/-- IN-C's squeeze runs at S are positive and at most `2^61` (v1's). -/
theorem jIncSqs_S : ∀ n ∈ (jIncPart (rcIncPart (shdP_incVR lr tag Rp embDigest embFold bInRow) 256 256)).sqs,
    0 < n ∧ n ≤ 2 ^ 61 := by
  rw [rcIncPart_R]
  exact FarDepJ.jIncSqs_J tag Rp embDigest embFold bInRow

/-- IN-C's squeeze count at S is below `2^64` (v1's). -/
theorem jIncSq_S : (jIncPart (rcIncPart (shdP_incVR lr tag Rp embDigest embFold bInRow) 256 256)).sq < 2 ^ 64 := by
  rw [rcIncPart_R]
  exact FarDepJ.jIncSq_J tag Rp embDigest embFold bInRow

/-- At a leaf of `bd = 2` queries the budget is `inB`'s, summed over the four groups (abstract geometry). -/
theorem inBR_two_sum (g : StageGeom) :
    ∑ j ∈ Finset.range 4, inBR 2 g j = ∑ j ∈ Finset.range 4, inB g j :=
  Finset.sum_congr rfl fun _ _ => rfl

/-- **At `bd = 2` S's budget is v1's `15,104`** (the per-field evaluation). -/
theorem jInNd_R_v1 :
    ∑ j ∈ Finset.range 4, inBR 2 (InWire.jInStageGeom (shdP_incVR lr tag Rp embDigest embFold bInRow)) j = 15104 := by
  rw [inBR_two_sum, jInStageGeom_R]
  exact FarDepJ.jInNd_J tag Rp embDigest embFold bInRow

/-- **THE IN-C DECODER'S QUERY BUDGET AT S: `14,080`** (one leaf query per restored column). -/
theorem jInNd_S :
    ∑ j ∈ Finset.range 4, inBR 1 (InWire.jInStageGeom (shdP_incVR lr tag Rp embDigest embFold bInRow)) j = 14080 := by
  rw [jInStageGeom_R]
  have hblk : (shdP_incV tag Rp embDigest embFold bInRow).geom.blk = shdP_stgDim := rfl
  have hmp : (shdP_incV tag Rp embDigest embFold bInRow).geom.maskPath = 12 := rfl
  have hmc : (shdP_incV tag Rp embDigest embFold bInRow).geom.maskChecks = 256 := rfl
  have hed : (shdP_incV tag Rp embDigest embFold bInRow).ed = shdP_epDim := rfl
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, inBR, InWire.groupAt, InWire.jInStageGeom, hblk, hmp, hmc,
    hed, shdP_stgDim, shdP_epDim]

/-- **S's budget is at most v1's `15,104`**: the far fold at `qa + 15,719` covers S. -/
theorem jInNd_S_le :
    ∑ j ∈ Finset.range 4, inBR 1 (InWire.jInStageGeom (shdP_incVR lr tag Rp embDigest embFold bInRow)) j ≤ 15104 := by
  rw [jInNd_S]
  norm_num

/-- **The shaped decoder at S's verifier asks at most `14,080` queries** (`lrV2OC`, any public input). -/
theorem decInJS_bounded_S {L : ℕ} (Vi : IncV) (p : RtPart) (tg : MTag) (incoming : Dig) (bytes : List UInt8)
    (binding start : Dig) :
    (decInJS (lrV2OC (L := L)) Vi p tg (InWire.jInStageGeom (shdP_incVR lrV2 tag Rp embDigest embFold bInRow))
      incoming bytes binding start).Bounded 14080 := by
  have h := decInJS_bounded (lrV2OC (L := L)) Vi p tg
    (InWire.jInStageGeom (shdP_incVR lrV2 tag Rp embDigest embFold bInRow)) incoming bytes binding start
  have hbd : (lrV2OC (L := L)).bd = 1 := rfl
  rw [hbd, jInNd_S] at h
  exact h

end Counts

/-! ## Non-vacuity -/

/-- The four groups' counts at a leaf of `bd` queries, at S's numbers (`M`: depth `12`; `A`, `H`: `14`; the endpoint:
`11`; `256` columns each). -/
def fxNdS (bd : ℕ) : ℕ := (bd + 12) * 256 + (bd + 14) * 256 + (bd + 14) * 256 + (bd + 11) * 256

theorem fxNdS_bd1 : fxNdS 1 = 14080 := by decide

/-- **Failure control**: at a two-query leaf the budget is v1's `15,104`, not S's. -/
theorem fxNdS_bd2 : fxNdS 2 = 15104 ∧ fxNdS 2 ≠ 14080 := by decide

/-- The concrete sum at S's verifier is `fxNdS` at the leaf's count. -/
theorem jInNd_S_fx (tag : MTag) (Rp : ClassifyRunPublicP shieldS0) (embDigest : Dig) (embFold : List Fp2 → List Fp2)
    (bInRow : ℕ) :
    ∑ j ∈ Finset.range 4, inBR 1 (InWire.jInStageGeom (shdP_incVR lrV2 tag Rp embDigest embFold bInRow)) j = fxNdS 1 := by
  rw [jInNd_S, fxNdS_bd1]

noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises bd := bd = (lrV2OC (L := 64)).bd
  honestAccepts bd := fxNdS bd = 14080 ∧ ∀ (tag : MTag) (Rp : ClassifyRunPublicP shieldS0) (embDigest : Dig)
    (embFold : List Fp2 → List Fp2) (bInRow : ℕ),
      ∑ j ∈ Finset.range 4, inBR bd (InWire.jInStageGeom (shdP_incVR lrV2 tag Rp embDigest embFold bInRow)) j
        = fxNdS bd

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(1 : ℕ), rfl, fxNdS_bd1, jInNd_S_fx⟩

end ZK60.Lib.SegmentRun.JRunSoundClosure.InNdSJ
