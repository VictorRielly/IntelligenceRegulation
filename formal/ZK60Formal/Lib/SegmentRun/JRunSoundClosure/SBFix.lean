/-
Profile J v2 (D109), the J7 bundle at S, part 1 fixture: **S's block verifier accepts a concrete block**.

`SBVer.jBlockVerifyG` is J6's block verifier with the later chain a parameter; S runs it at the rule-`lrV2` later
chain `LeafRuleExec.laterChainR lrV2 H`. This file gives a small concrete block on which that verifier, run to the
end (the /2 flag, the pre-checks, the legacy openings, `M`'s path depth, the tower flag, the header and the slot loop,
the functional count, `M`, the compact tower: the wire decode, the bind on the clone, the first rung, the W2 → W3 and
W3 → BASE replays, BASE, the terminal absorb, the leftover IO check), ACCEPTS, and the same block with the tower flag
off refuses.

The fixture (oracle `toyH`, incoming transcript keyed by `toyDig 1`):
* the circuit layer is empty: no slot, no functional, a mask check that returns its transcript, an empty `M` opening,
  empty legacy A/H openings, the LogUp identity `0` with no part (so the balance check holds);
* the first rung is a toy (D89 keeps it abstract): its decoder accepts the empty first opening, its replay returns a
  fixed W2 batch (rows 1, width 1, zero weight, zero target, the zero-draw policy on);
* the later geometry is degenerate: W2, W3, W4 of one row, widths 1, 2, 3, no pads, no opened column, code log 0 (so
  `generatorWeights`' cell bound `width + 2·pads + 1 ≤ next rows · next width` holds at both transitions and no Merkle
  column is read); the wire is the magic, a zero length, and the 192 zero bytes `rdTail` decodes with nothing left;
  every target is `0`, so BASE's claim check `maskTarget + λ·target = ⟨weights, msg⟩` holds with a zero mask target
  and a zero message.

* **`fx_accepts`**: `(jBlockVerifyG toyH (laterChainR lrV2 toyH) (fxJ true) 0 fxCore (some fxBytes) fxTr).isSome`;
* **`fx_refuses`**: the same with `fxJ false` (the tower flag `towerOk` off) is `none`;
* **`fx_tail_refuses`**: the same with one trailing byte appended to the wire is `none` (the decoder leaves a byte);
* `nonVacuitySpec`, `nonVacuity`: the accepting run and the flag control on one fixture.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBVer

set_option autoImplicit false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SBFix

open ZK60.Exec
open ZK60.Exec.Block
open ZK60.J.Blk
open ZK60.B6b.TowerExec (BlockCfg FirstBlock Role LaterGeo Batch Shp towerMagic)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2 laterChainR toyH toyDig)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBVer (jBlockVerifyG)

/-! ## 1. The fixture -/

/-- An empty geometry: no slot, no terminal. -/
def fxGeom : Geom where
  slots := []
  terms := []
  maskVec := 0
  maskChecks := 0
  maskDom := 0
  maskPath := 0
  mRows := 0
  blk := ⟨0, 0, 0, 0⟩
  aGroups := 0
  aRows := 0
  hGroups := 0
  hRows := 0
  ceiling := 0

/-- The LogUp identity: value `0`, no part. -/
def fxLogup : Block.ZClaim := ⟨[], Fp2.zero⟩

/-- The circuit layer: no slot, no functional, `M`'s check returns its transcript. -/
def fxP : BlockParams where
  geom := fxGeom
  logCols := 0
  endpointLogN := 0
  aRows := 0
  hRows := 0
  aPath := 0
  hPath := 0
  maskPath := 0
  preChecks := .ok ()
  kind := fun _ => .priv
  name := fun _ => ""
  draws := fun _ => 0
  define := fun _ _ _ => .error "no slot"
  nFunctionals := 0
  logupSumClaim := fxLogup
  maskVerify := fun _ _ _ _ t => .ok t
  checkOpening := fun _ _ _ _ => .ok ()
  pcsVerify := fun _ _ _ _ _ t => .ok t

/-- A degenerate rung shape: one row, the given role and width, no pads, no opened column, code log 0. -/
def fxShp (r : Role) (w : ℕ) : Shp := ⟨r, 1, w, 0, 0, 0⟩

/-- The later geometry: W2, W3, W4 of widths 1, 2, 3. -/
def fxGeo : LaterGeo := ⟨fxShp .w2 1, fxShp .w3 2, fxShp .w4 3⟩

/-- The tower's constants (the zero-draw policy on). -/
def fxCfg : BlockCfg := ⟨fxGeo, true, toyDig 4, 0⟩

/-- The first rung's W2 batch. -/
def fxB2 : Batch := ⟨1, 1, [Fp2.zero], Fp2.zero, Tr.newKeyed toyH [] (some (toyDig 3)), true⟩

/-- The toy first rung (abstract, D89): any first opening decodes, the replay returns `fxB2`. -/
def fxFirst : FirstBlock Unit := ⟨fun _ _ _ => some (), fun _ => toyDig 2, fun _ _ _ _ _ => some fxB2⟩

/-- A compact source's absorbed shape. -/
def fxSrc : SrcShape := ⟨1, 0, 1, 0, 0⟩

/-- **J's parameters, the tower flag `tow`.** -/
def fxJ (tow : Bool) : JParams Unit Unit where
  P := fxP
  revision2 := true
  srcA := fxSrc
  srcH := fxSrc
  towerOk := tow
  srcEval := fun _ _ _ => some ()
  cfg := fxCfg
  tags := fun _ => MTag.legacy
  first := fun _ => fxFirst

/-- Empty legacy opening. -/
def fxOpen : Block.OpeningZk := ⟨[], [], []⟩

/-- **The block's core**: no slot, empty openings. -/
def fxCore : Core := ⟨toyDig 5, toyDig 6, toyDig 7, [], ⟨[], [], []⟩, fxOpen, fxOpen⟩

/-- **The tower wire**: the magic, a zero `u32` length (an empty first opening), then the tail: two later rungs of
`32 + 16` zero bytes (a root, a zero U sum, no round, no column) and BASE's `32 + 16 + 3·16` zero bytes (a root, a
zero mask target, a zero message of width 3, no pad, no column). -/
def fxBytes : List UInt8 := towerMagic ++ List.replicate 4 0 ++ List.replicate 192 0

/-- The incoming transcript (keyed: the bind needs a key). -/
def fxTr : Tr := Tr.newKeyed toyH [] (some (toyDig 1))

/-! ## 2. Acceptance and the controls -/

/-- **S's block verifier accepts the fixture.** -/
theorem fx_accepts :
    (jBlockVerifyG toyH (laterChainR lrV2 toyH) (fxJ true) 0 fxCore (some fxBytes) fxTr).isSome = true := by
  decide +kernel

/-- **Control: the tower flag off, the verifier refuses.** -/
theorem fx_refuses :
    jBlockVerifyG toyH (laterChainR lrV2 toyH) (fxJ false) 0 fxCore (some fxBytes) fxTr = none := by
  decide +kernel

/-- **Control: one trailing wire byte, the verifier refuses** (the decoder must consume every byte). -/
theorem fx_tail_refuses :
    jBlockVerifyG toyH (laterChainR lrV2 toyH) (fxJ true) 0 fxCore (some (fxBytes ++ [0])) fxTr = none := by
  decide +kernel

/-! ## 3. Non-vacuity -/

/-- The fixture is the tower flag; at `true` S's block verifier accepts, and with the flag flipped it refuses. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Bool
  premises tow := tow = true
  honestAccepts tow :=
    (jBlockVerifyG toyH (laterChainR lrV2 toyH) (fxJ tow) 0 fxCore (some fxBytes) fxTr).isSome = true
      ∧ jBlockVerifyG toyH (laterChainR lrV2 toyH) (fxJ (!tow)) 0 fxCore (some fxBytes) fxTr = none

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨true, rfl, fx_accepts, fx_refuses⟩

end ZK60.Lib.SegmentRun.JRunSoundClosure.SBFix
