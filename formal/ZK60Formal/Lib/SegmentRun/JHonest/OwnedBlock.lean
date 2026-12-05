/-
The J middle frame uses the block's native auth transcript, two selected
slot pairs, retained M opening and one compact A/H tower. All four
return values come from the same block-local run.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.OwnedEndpoints
import ZK60Formal.Lib.SegmentRun.JHonest.WireRun

set_option autoImplicit false

namespace ZK60.Lib.SegmentRun.JHonest.OwnedBlock

open ZK60.Exec ZK60.Exec.Block ZK60.J ZK60.J.Blk ZK60.J.Run
open ZK60.HonestClassify (SlotData)
open ZK60.Exec.StageV (atLog)

structure Roots where
  a : Dig
  m : Dig
  h : Fp2 × Fp2 × Fp2 → Dig

/-- Source-local honest opening backends. For A/H this consumes the
actual checked value lists, not a pair of unrelated claims. -/
structure Openers (SrcC : Type) where
  mask : Dig → List Block.MaskFunctional → Tr → Except String Block.MaskOpening
  tower : (Fp2 × Fp2 × Fp2) → Dig → Dig → SrcC → List Fp2 → List Fp2 → Tr → Except String (List UInt8)

private def liftLocal {α : Type} (what : String) : Except Unit α → Except String α
  | .ok a => .ok a
  | .error _ => .error what

private def asCore (a h m : Dig) : Core :=
  ⟨a, h, m, [], ⟨[], [], []⟩, emptyOZ, emptyOZ⟩

/-- Split the LogUp balance exactly once from the end of H. The
compact opening sees the same ordered claim values as `towerStep`. -/
def openingInput {SrcC : Type} (eval : List Block.ZClaim → List Block.ZClaim → Block.ZClaim → Option SrcC)
    (csA csH : List Block.ZClaim) : Except String (SrcC × List Fp2 × List Fp2) := do
  let (hs, balance) ← match splitLast csH with
    | some arg => .ok arg
    | none => .error "joint block missing LogUp balance"
  if !balanceOk balance then .error "joint block nonzero or pointed LogUp balance" else
    let src ← match eval csA hs balance with
      | some src => .ok src
      | none => .error "joint block source claims refused"
    .ok (src, csA.map Block.ZClaim.value, hs.map Block.ZClaim.value ++ [Fp2.zero])

/-- The native J block loop supplies the claim census, slots, and
opening functional list from exactly the same pair owner. Frame tags
are computed by the separate writer from the pre-stage and post-tower
transcripts, so this callback starts after the block digest absorb. -/
def prove {Source SrcC FP : Type} (H : HIn → Dig) (J : Fin blocks → JParams SrcC FP)
    (roots : Fin blocks → Roots) (openers : Fin blocks → Openers SrcC)
    (data : (k : Fin blocks) → (s : ℕ) → Fp2 →
      SlotData (atLog (J k).P (J k).P.endpointLogN)) : WireRun.LocalBlock Source := fun k before => do
  let v := J k
  let ro := roots k
  if !v.revision2 then .error "joint block requires revision /2" else
    let _ ← v.P.preChecks
    if !v.towerOk then .error "joint block tower configuration refused" else
    let skim := asCore ro.a ro.a ro.m
    let (bga, _) := jBga H v skim before.transcript
    let core := asCore ro.a (ro.h bga) ro.m
    let beforeSlots := jHdr H v core before.transcript
    let st : OwnedSchedule.SlotCursor :=
      ⟨[], {}, [], beforeSlots, before.owner.pairs, before.joint.census⟩
    let (slots, state) ← liftLocal "joint block owned slot failed" (OwnedSchedule.proveLoop H v.P
      (fun _ => v.P.endpointLogN) (selected k.val) (data k) before.owner.sourceSeal.prepared
      (.block k.val) bga.1 bga.2.1 bga.2.2 v.P.geom.slots.length 0 st)
    let native ← jBlockSlots H v k.val { core with slots := slots } before.transcript
    let state ← OwnedEndpoints.readSlots state native.2
    let acc := state.acc
    let fs := acc.fs ++ acc.hostFs
    if fs.length ≠ v.P.nFunctionals then .error "joint block functional count" else
    let maskProof ← (openers k).mask core.maskRoot fs state.tr
    let _ ← pathsDepth "M" v.P.maskPath 0 maskProof.columns
    let afterMask ← v.P.maskVerify H core.maskRoot fs maskProof state.tr
    let csA := acc.claims.a
    let csH := acc.claims.h ++ [v.P.logupSumClaim]
    let (src, va, vh) ← openingInput v.srcEval csA csH
    let towerBytes ← (openers k).tower bga core.aRoot core.hRoot src va vh afterMask
    let ending ← match towerStep H v core.aRoot core.hRoot csA csH towerBytes afterMask with
      | some t => .ok t
      | none => .error "joint block compact opening did not verify"
    if !acc.claims.inp.isEmpty || !acc.claims.out.isEmpty then
      .error "joint block has an unhandled boundary claim"
    else
      .ok (⟨core.aRoot, core.hRoot, core.maskRoot, slots, maskProof, towerBytes⟩,
        state.pairs, state.census, ending)

private def fixture (nativeZero : Bool) : Except String (ℕ × List Fp2 × List Fp2) :=
  let a : Block.ZClaim := ⟨[], Fp2.one⟩
  let h : Block.ZClaim := ⟨[], Fp2.fromBase (Fp.new 3)⟩
  openingInput (fun ca ch _ => some (ca.length + ch.length)) [a] [h, ⟨[], if nativeZero then Fp2.zero else Fp2.one⟩]

theorem compactClaims_fixture :
    fixture true = .ok (2, [Fp2.one], [Fp2.fromBase (Fp.new 3), Fp2.zero]) ∧
    fixture false = .error "joint block nonzero or pointed LogUp balance" := by decide

def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Bool
  premises x := x = true
  honestAccepts x := fixture x = .ok (2, [Fp2.one], [Fp2.fromBase (Fp.new 3), Fp2.zero])

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := ⟨true, rfl, compactClaims_fixture.1⟩

end ZK60.Lib.SegmentRun.JHonest.OwnedBlock
