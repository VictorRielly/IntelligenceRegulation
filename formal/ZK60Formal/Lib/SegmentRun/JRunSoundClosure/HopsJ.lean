/-
D102 step 7, lane J7 closure, item (E): **`FinJ4.jcCsIO4_run`'s `hopsA` at J's single pass `vOCJs`**.

`jcCsIO4_run` takes block `k`'s prover to be the run prover `runP Adv vOCJs …` projected by `projOut o0 k`, and asks
(`hopsA`) that on every trace at `G` the projection's operations begin with the run's operations before block `k`
(`Rt.preOps mS T k`). **`jcHopsAJ`** proves it at the installed record (`WireVerifyH.jRtI`, `mS := fun _ => 23`):
`VInJ.vOCJ_proj` makes the projection the replay `RepOC.jcRepOC … k`, whose value on a trace is
`Rt.preOps mS T k ++ jStageOps k (Rt.bdig G k)` (`RepOC.jcRepOC_runH` with `BrVJ.jcBlkRep_iR`), so `rest` is block
`k`'s stage absorbs. Premises: `hJ` (the installed blocks are `jInstJ …`, as in `BrVJ.jcBrV`; `BrVJ.shieldPublic_jInstJ`
gives it at `shieldPublic`), `hhf`, `hL20`. No premise carries a conclusion.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the projection of a one-entry output at `k = 0` begins with the entry's
prefix (`fxHops_ok`); failure fixture `fxHops_fail`: at `k = 1`, past the output, the projection is the default `o0`
(no operations), which does not begin with a nonempty prefix, so the value equation `vOCJ_proj` for `k < blocks` is
what carries `hopsA`. No probability bound here.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BrVJ
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.HopsJ

open ZK60
open ZK60.Sound
open ZK60.Exec
open ZK60.Exec.Block
open ZK60.Exec.StageV
open ZK60.J.Blk
open ZK60.J
open ZK60.J.Run
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JRunSoundClosure.Blocks
open ZK60.Lib.SegmentRun.JRunSoundClosure.Adv
open ZK60.Lib.SegmentRun.JRunSoundClosure.Replay
open ZK60.Lib.SegmentRun.JRunSoundClosure.BlkRep
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunBlk
open ZK60.Lib.SegmentRun.JRunSoundClosure.InstGeo
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Base
open ZK60.Lib.SegmentRun.JRunSoundClosure.RepInstG
open ZK60.Lib.SegmentRun.JRunSoundClosure.RepInstP
open ZK60.Lib.SegmentRun.JRunSoundClosure.RepOC (jcRepOC jcRepOC_runH)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VSing (projOut)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VInJ (blkOCJ decInJ vOCJ_proj iR_pos iR_decodeIn iR_decodeFrame)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinJ (vOCJs)
open ZK60.Lib.SegmentRun.JRunSoundClosure.PosOC (posOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.DecOC (decFrameOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ExpandJ (jcFirstOCJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SigAd (gIn)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RelInst (iR iI iJT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WireVerifyH (iEH entryAt jRtI)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AsmInst (runP)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BrVJ (jcBlkRep_iR)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.WireVerify (PublicInstance Layout)
open ZK60.Lib.SegmentRun.JHonest.TowerBackend (blockFirstGeometry)
open ZK60.ProtocolClassify (RtPart RtInc ClsHdrW ClsStmt clsHdrOf)
open ZK60.B6b.TowerExec (BlockCfg FirstBlock Role BlockSrc FirstRungP)

section Hops

variable {L : ℕ} {PB : Type} {p : RtPart}

/-- **`hopsA` AT J'S SINGLE PASS** (`FinJ4.jcCsIO4_run`'s premise at `W := runP Adv vOCJs …`, `f k := projOut o0 k`,
`Rt := jRtI …`, `mS := fun _ => 23`): on every trace at `G`, block `k`'s projection of the run prover's output begins
with the run's operations before block `k`; the rest is block `k`'s stage absorbs. -/
theorem jcHopsAJ {Hdr : Type} (key : Option Dig) (domain : List UInt8) (hw : Hdr → ClsHdrW) (s : ClsStmt Hdr)
    (hhf : 64 + ((hw s.hdr).shape.length + (hw s.hdr).params.length + (hw s.hdr).chunk.length + 84) ≤ L)
    (hL20 : 2 ^ 20 ≤ L) (V : PublicInstance PB) (Ic : RtInc L (fun _ : Unit => V.input) (fun _ => gIn V) p)
    (cx0 : IncCtx) (base : Entry (Layout PB))
    (tag : MTag) (ioIn ioOut : ℕ) (checkOpening : (HIn → Dig) → Cm → List Block.ZClaim → Tr → Except String Unit)
    (Rp : ZK60.RunShape.ClassifyRunPublicP ZK60.RunShape.Shield.shieldS0)
    (srcEval : ℕ → List Block.ZClaim → List Block.ZClaim → Block.ZClaim → Option BlockSrc)
    (first0 : BlockSrc → FirstBlock FirstRungP)
    (hJ : V.blocksAt = jInstJ tag ioIn ioOut checkOpening Rp srcEval V.tags V.blockKey V.nttLog first0)
    (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut) (Adv : OC (QB L) Dig (List (List UInt8))) :
    ∀ (G : QB L → Dig) (T : JTrace (iEH (entryAt base domain key hw s)) (iR V Ic) (iI (L := L) (Vi := V.input) (p := p) V)
        (iJT (L := L) (Vi := V.input) (p := p) V)
        (jInstJ tag ioIn ioOut checkOpening Rp srcEval V.tags V.blockKey V.nttLog first0) V.tags
        (jCfgV2 V.blockKey V.nttLog)
        ((jcFirstOCJ (L := L) V.tags (blockFirstGeometry V.blockKey V.nttLog) V.blockKey V.nttLog true).fH (liftH G))
        blocks (fun G => Adv.run G) G),
      ∀ k < ZK60.J.blocks, ∃ rest : List Op,
        (projOut o0 k ((runP Adv (vOCJs domain key (clsHdrOf hw s) V.input p cx0 V
          (jInstJ tag ioIn ioOut checkOpening Rp srcEval V.tags V.blockKey V.nttLog first0)
          (jcNBJ tag ioIn ioOut checkOpening Rp srcEval V.tags V.blockKey V.nttLog first0) d0 V.tags
          (jCfgV2 V.blockKey V.nttLog)
          (jcFirstOCJ V.tags (blockFirstGeometry V.blockKey V.nttLog) V.blockKey V.nttLog true) o0)).run G)).1.1
          = (jRtI key domain hw s hhf hL20 V Ic cx0 base).preOps (fun _ => 23) T k ++ rest := by
  intro G T k hk
  have hV : JGeomJ V tag ioIn ioOut checkOpening Rp := fun k => by rw [hJ]; rfl
  have h := jcRepOC_runH (JT := iJT (L := L) (Vi := V.input) (p := p) V) (l := blocks) (segs := fun G => Adv.run G)
    (jRtI key domain hw s hhf hL20 V Ic cx0 base) (fun _ => 23) G V.stmtDigest rfl V.blockDigest rfl
    Tr.state rfl posOC (iR_pos V Ic G) (decInJ V.input p V) (iR_decodeIn V Ic G) (fun j r b q => decFrameOC V j r b q)
    (iR_decodeFrame V Ic G) _
    (jcBlkRep_iR V Ic tag ioIn ioOut checkOpening Rp srcEval V.tags V.blockKey V.nttLog first0 hV
      (jcFirstOCJ V.tags (blockFirstGeometry V.blockKey V.nttLog) V.blockKey V.nttLog true) d0)
    o0 T k hk
  refine ⟨jStageOps k ((jRtI key domain hw s hhf hL20 V Ic cx0 base).bdig G k), ?_⟩
  rw [runP, OC.run_bind, FinJ.vOCJs, vOCJ_proj G domain key (clsHdrOf hw s) V.input p cx0 V _ o0 (Adv.run G) k hk]
  exact congrArg (fun x => x.1.1) h

end Hops

/-! ## Non-vacuity -/

section NonVac

open ZK60.Lib.SegmentRun.JRunSoundClosure.Replay (ncCore)

/-- **Witness**: block `0`'s projection of a one-entry output begins with the entry's prefix. -/
theorem fxHops_ok (pre : List Op) :
    ∃ rest : List Op, (projOut (Oo := Unit) (([], none), ncCore) 0 ([((pre ++ [.squeeze], none), ncCore)], none)).1.1
      = pre ++ rest :=
  ⟨[.squeeze], rfl⟩

/-- **Failure fixture**: past the output (`k = 1`), the projection is the default (no operations), which does not
begin with the nonempty prefix `[squeeze]`. -/
theorem fxHops_fail :
    ¬ ∃ rest : List Op, (projOut (Oo := Unit) (([], none), ncCore) 1 ([(([.squeeze], none), ncCore)], none)).1.1
      = [.squeeze] ++ rest := by
  rintro ⟨rest, h⟩
  exact List.cons_ne_nil _ _ h.symm

/-- The component's non-vacuity (gate convention): the prefix holds where the value equation applies
(`fxHops_ok`) and fails past it (`fxHops_fail`). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := List Op
  premises _ := True
  honestAccepts pre :=
    (∃ rest : List Op, (projOut (Oo := Unit) (([], none), ncCore) 0 ([((pre ++ [.squeeze], none), ncCore)], none)).1.1
      = pre ++ rest)
    ∧ ¬ ∃ rest : List Op, (projOut (Oo := Unit) (([], none), ncCore) 1 ([(([.squeeze], none), ncCore)], none)).1.1
      = [.squeeze] ++ rest

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨[], trivial, fxHops_ok [], fxHops_fail⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.HopsJ
