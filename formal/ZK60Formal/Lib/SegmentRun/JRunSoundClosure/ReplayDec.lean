/-
D102 step 7, lane J7 CLOSURE (profile J, `w16b6j-dev-v1`), the replay R1b: **the frame decoder premise `hdec`
(`JcDec`) DISCHARGED for the constructed block provers.**

Block `k`'s prover is the run adversary followed by the replay `jcRep … k` (`Replay.lean`). Its output core is either
the replay's default `o0` (a segment or a decode missing) or a frame the run's frame decoder accepted (`jcRep_core`).
With the decoder `jDecFrame` at J's installed geometry, every accepted frame's core is canonical and of the block's
shape (`jDecode_spec`, `jcDecFrame_canon_shape`); the default carries NO operations, so it fails block `k`'s acceptance,
whose header must have `hdrLen > 0` operations. Hence `JcDec key domain k (bi k)` holds for every block whose prover
is so constructed (`jcDec_of_rep`), at J's installed parameters (`jcDec_inst`: `jPk_hgt`, `jPk_noLegacy`, and the
header length `Rt.hdrLen … k ≥ 4`).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the replay fixture of `Replay.lean` (`ncJcRep`) outputs the decoded core
(`ncJcRep_core`, the `jcRep_core` alternative realised by the decoder's frame); failure fixture `ncDflt_not_acc`: the
default output (no operations) has header length `0`, so it meets no positive header length.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.Replay
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.ReplayDec

open ZK60.Sound
open ZK60.Exec
open ZK60.Exec.Block
open ZK60.J.Blk
open ZK60.J
open ZK60.J.Run
open ZK60.Lib.SegmentRun.JRunSoundClosure.Blocks
open ZK60.Lib.SegmentRun.JRunSoundClosure.Adv
open ZK60.Lib.SegmentRun.JRunSoundClosure.Replay
open ZK60.B6b.TowerExec (FirstBlock Role)
open ZK60.Circuit (GF)

/-! ## 1. The replay's output core -/

section Core

variable {L : ℕ} {Bytes InSeg : Type}

/-- **The replay's output is its default or a frame the decoder accepted** (at block `k`). -/
theorem jcRep_core (domain : List UInt8) (key : Option Dig) (hdr : List Op) (inOps : InSeg → List Op) (inLen : ℕ)
    (stmtD0 : Dig → Dig) (bdig0 : ℕ → Dig) (st0 pos0 : Tr → Dig) (decIn0 : Bytes → Dig → Dig → Option (InSeg × Dig × Dig))
    (decF : ℕ → Bytes → Dig → Dig → Option ((Core × Option (List UInt8)) × Dig))
    (blkOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (List Op × Tr)) (o0 : JOut) (k : ℕ)
    (Pc : Core → Prop) (hdc : ∀ raw b p fr fin, decF k raw b p = some (fr, fin) → Pc fr.1)
    (segs : List Bytes) (G : QB L → Dig) :
    (jcRep domain key hdr inOps inLen stmtD0 bdig0 st0 pos0 decIn0 decF blkOC o0 k segs).run G = o0
      ∨ Pc ((jcRep domain key hdr inOps inLen stmtD0 bdig0 st0 pos0 decIn0 decF blkOC o0 k segs).run G).2 := by
  simp only [jcRep, OC.run_bind]
  split
  · left; rfl
  · split
    · left; rfl
    · simp only [OC.run_bind]
      split
      · left; rfl
      · split
        · left; rfl
        · rename_i e he
          right
          exact hdc _ _ _ e.1 e.2 he

/-- **J's frame decoder accepts only canonical cores of the block's shape** (`jDecode_spec`). -/
theorem jcDecFrame_canon_shape (P : ℕ → BlockParams) (lim mLim : ℕ → Except String ℕ)
    (expand : Dig → List UInt8 → Except String (List UInt8)) (maxTower : ℕ)
    (hgt : ∀ k, (P k).geom.slots.length = (P k).geom.terms.length) (hnl : ∀ k, NoLegacy (P k).geom)
    (k : ℕ) (raw : List UInt8) (b p : Dig) (fr : Core × Option (List UInt8)) (fin : Dig)
    (h : jDecFrame (fun k => (P k).geom) lim mLim expand maxTower k raw b p = some (fr, fin)) :
    CoreCanon fr.1 ∧ CoreShape (P k).geom fr.1 := by
  unfold jDecFrame at h
  split at h
  · rename_i f e hd
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨(jDecode_spec (hgt k) (hnl k) hd).1, (jDecode_spec (hgt k) (hnl k) hd).2.1⟩
  · cases h

end Core

/-! ## 2. `hdec` for a constructed block prover -/

section Dec

variable {K : Type} [Field K] [Algebra GF K] {L : ℕ}
variable {S : ZK60.Block.BlockShape} {Ct Cw Cg Cj Cd Cf : Type}
variable {SrcC FP InSeg : Type} {Lay : ZK60.Layout.W16Layout S Ct Cw Cg Cj Cd Cf}

/-- **`hdec` DISCHARGED for a block prover built from the replay**: with the frame decoder `jDecFrame` at geometries
`P`, the block's parameters `P k`, a default output with no operations and a positive header length, block `k`'s
prover output is, on block `k`'s acceptance, canonical and of the block's shape. -/
theorem jcDec_of_rep (key : Option Dig) (domain : List UInt8) (k : ℕ) (bi : BlkInst K L SrcC FP S Lay)
    (Adv : OC (QB L) Dig (List (List UInt8))) (hdr : List Op) (inOps : InSeg → List Op) (inLen : ℕ)
    (stmtD0 : Dig → Dig) (bdig0 : ℕ → Dig) (st0 pos0 : Tr → Dig)
    (decIn0 : List UInt8 → Dig → Dig → Option (InSeg × Dig × Dig))
    (P : ℕ → BlockParams) (lim mLim : ℕ → Except String ℕ) (expand : Dig → List UInt8 → Except String (List UInt8))
    (maxTower : ℕ) (hgt : ∀ k, (P k).geom.slots.length = (P k).geom.terms.length) (hnl : ∀ k, NoLegacy (P k).geom)
    (blkOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (List Op × Tr)) (o0 : JOut)
    (hbiA : bi.A = jcProver Adv (jcRep domain key hdr inOps inLen stmtD0 bdig0 st0 pos0 decIn0
      (jDecFrame (fun k => (P k).geom) lim mLim expand maxTower) blkOC o0 k))
    (hP : bi.jp.P = P k) (ho0 : o0.1.1 = []) (hpos : 0 < bi.hdrLen) :
    JcDec key domain k bi := by
  intro G hacc
  rw [hbiA, jcProver_run] at hacc ⊢
  rw [hP]
  rcases jcRep_core domain key hdr inOps inLen stmtD0 bdig0 st0 pos0 decIn0 _ blkOC o0 k
      (fun c => CoreCanon c ∧ CoreShape (P k).geom c)
      (fun raw b p fr fin h => jcDecFrame_canon_shape P lim mLim expand maxTower hgt hnl k raw b p fr fin h)
      (Adv.run G) G with h | h
  · exfalso
    have hl := hacc.1
    rw [h, ho0] at hl
    simp at hl
    omega
  · exact h

/-- **`hdec` at J's installed parameters**: the constructed prover of block `k` (the decoder `jDecFrame` at `jPk`,
`jPk_hgt`, `jPk_noLegacy`), any header length of the form `Rt.hdrLen bl k` (at least `4`: `bind_root`'s two and
block `k`'s `pb-run-*` two). -/
theorem jcDec_inst {Bytes InS OutSeg Blk WideClaims JointProof : Type}
    {E : (QB L → Dig) → Entry (jSig SrcC Bytes InS OutSeg Blk WideClaims JointProof)}
    {R : (QB L → Dig) → RunSteps (jSig SrcC Bytes InS OutSeg Blk WideClaims JointProof)}
    {I : (QB L → Dig) → StageSteps (jSig SrcC Bytes InS OutSeg Blk WideClaims JointProof)}
    (key : Option Dig) (domain : List UInt8) (Rt : JRt key domain L E R I) (bl : ℕ → ℕ)
    (tag : MTag) (ioIn ioOut : ℕ) (checkOpening : (HIn → Dig) → Cm → List Block.ZClaim → Tr → Except String Unit)
    (Rp : ZK60.RunShape.ClassifyRunPublicP ZK60.RunShape.Shield.shieldS0)
    (srcEval : ℕ → List Block.ZClaim → List Block.ZClaim → Block.ZClaim → Option SrcC) (tags : Role → MTag)
    (kOpen : Dig) (nttLog : ℕ) (first : SrcC → FirstBlock FP) (k : ℕ) (bi : BlkInst K L SrcC FP S Lay)
    (Adv : OC (QB L) Dig (List (List UInt8))) (hdr : List Op) (inOps : InSeg → List Op) (inLen : ℕ)
    (stmtD0 : Dig → Dig) (bdig0 : ℕ → Dig) (st0 pos0 : Tr → Dig)
    (decIn0 : List UInt8 → Dig → Dig → Option (InSeg × Dig × Dig))
    (lim mLim : ℕ → Except String ℕ) (expand : Dig → List UInt8 → Except String (List UInt8)) (maxTower : ℕ)
    (blkOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (List Op × Tr)) (o0 : JOut)
    (hbiA : bi.A = jcProver Adv (jcRep domain key hdr inOps inLen stmtD0 bdig0 st0 pos0 decIn0
      (jDecFrame (fun k => (jPk tag ioIn ioOut checkOpening Rp k).geom) lim mLim expand maxTower) blkOC o0 k))
    (hjp : bi.jp = jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first k)
    (hhl : bi.hdrLen = Rt.hdrLen bl k) (ho0 : o0.1.1 = []) :
    JcDec key domain k bi :=
  jcDec_of_rep key domain k bi Adv hdr inOps inLen stmtD0 bdig0 st0 pos0 decIn0
    (jPk tag ioIn ioOut checkOpening Rp) lim mLim expand maxTower
    (jPk_hgt tag ioIn ioOut checkOpening Rp) (jPk_noLegacy tag ioIn ioOut checkOpening Rp) blkOC o0 hbiA
    (by rw [hjp]; rfl) ho0 (by rw [hhl, JRt.hdrLen]; omega)

end Dec

/-! ## 3. Non-vacuity -/

section NonVac

/-- The fixture replay's output core is the decoded frame's (`jcRep_core`'s second alternative). -/
theorem ncJcRep_core (fr : Core × Option (List UInt8)) (o0 : JOut) (G : QB 64 → Dig) :
    ((ncJcRep fr o0 [[], []]).run G).2 = fr.1 := by
  rw [ncJcRep_run]

/-- **Failure fixture**: the default output with no operations has header length `0`: it meets no positive header
length (block acceptance's first conjunct). -/
theorem ncDflt_not_acc (o0 : JOut) (ho0 : o0.1.1 = []) (n : ℕ) (hn : 0 < n) : o0.1.1.length ≠ n := by
  rw [ho0]
  simp only [List.length_nil]
  omega

/-- The component's non-vacuity (gate convention): the fixture replay's core is the decoded frame's, and a default
output with no operations meets no positive header length. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := (Core × Option (List UInt8)) × JOut
  premises x := x.2.1.1 = []
  honestAccepts x := (∀ G : QB 64 → Dig, ((ncJcRep x.1 x.2 [[], []]).run G).2 = x.1.1) ∧ x.2.1.1.length ≠ 4

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨((ncCore, none), (([], none), ncCore)), rfl, ncJcRep_core _ _, ncDflt_not_acc _ rfl 4 (by omega)⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.ReplayDec
