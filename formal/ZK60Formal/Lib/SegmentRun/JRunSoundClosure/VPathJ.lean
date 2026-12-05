/-
D102 step 7, lane J7 closure, item 3: **the guarded path at the installed record reaches the uncapped block.**

On `VSingG.PathF` at the installed frame decoder (`DecOC.decFrameOC V`, the position tag `posOC`), the frame is one
the model decoder `jDecFrame` at `jPk`'s geometry accepts (`RepInstP.jDecRef_pubJ`, premise `JGeomJ`, which HOLDS at
`shieldPublic P R` by `RepInstP.shieldPublic_geomJ`), so the installed block computation asks every operation of its
block (`BlkFull.jcInstS_full`): the form the guarded `hB` of `VSingG.vSingOCG_trp` is discharged from at J.

* **`pathF_jDec`**: `PathF` at the installed decoder gives `jDecFrame … = some (fr, fin)` at block `j`'s expansion
  `RetainedFrontier.expand (liftH G) V.maskTag (maskColumns g_j)`;
* **`pathF_full`**: then the installed block computation (cap `jcNBJ`, twin source part `jcSrcOCs`, any terminal
  part) has the value and the log of its uncapped twin `jcBlkOCF`, at every transcript.

No premise added beyond `JGeomJ` (instance data, discharged at `shieldPublic`) and `BlkFull`'s `hd0`. Non-vacuity
(`nonVacuitySpec`, `nonVacuity`): `JGeomJ` holds at every `shieldPublic P R` (`fxGeom`), and the guard is not met by
a refusing decoder (`VSingG.fxPath_fail`, restated as `fxNoPath`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.VSingG
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.VInJ
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.VPathJ

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.B6b.TowerExec (BlockCfg FirstBlock Role BlockSrc)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.BlockWire (blockTowerCap maskColumns retainedMaskExtent)
open ZK60.Lib.SegmentRun.JHonest.WireVerify (PublicInstance PublicRunData shieldPublic)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Replay
open ZK60.Lib.SegmentRun.JRunSoundClosure.BlkRep (jcBlkOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SrcSkip (jcSrcOCs)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunBlk (jcNBJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BlkFull (jcBlkOCF jcInstS_full)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RepInstP (JGeomJ jDecRef_pubJ shieldPublic_geomJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.PosOC (posOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.DecOC (decFrameOC decFrameOC_run)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VSingG (PathF fxPath_fail)

section Path

variable {L : ℕ} {PB : Type}
variable (tag : MTag) (ioIn ioOut : ℕ) (checkOpening : (HIn → Dig) → Cm → List Block.ZClaim → Tr → Except String Unit)
  (Rp : ZK60.RunShape.ClassifyRunPublicP ZK60.RunShape.Shield.shieldS0)

/-- **The guarded path at the installed decoder is an accepted model decode** at block `j`'s expansion. -/
theorem pathF_jDec (V : PublicInstance PB) (hV : JGeomJ V tag ioIn ioOut checkOpening Rp) (G : QB L → Dig) (b : Dig)
    (segs : List (List UInt8)) (j : ℕ) (raw : List UInt8) (p : Dig) (fr : Core × Option (List UInt8)) (fin : Dig)
    (t : Tr) (h : PathF (fun j r b q => decFrameOC (L := L) V j r b q) posOC b segs G j raw p fr fin t) :
    jDecFrame (fun k => (jPk tag ioIn ioOut checkOpening Rp k).geom)
      (fun k => jLimit (V.blocksAt k).P.geom blocks (k + 1) (V.blocksAt k).revision2 blockTowerCap)
      (fun k => retainedMaskExtent (V.blocksAt k).P.geom)
      (RetainedFrontier.expand (liftH G) V.maskTag (maskColumns (V.blocksAt j).P.geom)) blockTowerCap j raw b p
      = some (fr, fin) := by
  have h3 := h.2.2
  rw [decFrameOC_run] at h3
  exact jDecRef_pubJ (L := L) V tag ioIn ioOut checkOpening Rp hV G j raw b p _ h3

/-- **On the guarded path the installed block computation is uncapped** (value and log of `jcBlkOCF`). -/
theorem pathF_full {SrcC FP : Type} (srcEval : ℕ → List Block.ZClaim → List Block.ZClaim → Block.ZClaim → Option SrcC)
    (tags : Role → MTag) (kOpen : Dig) (nttLog : ℕ) (first : SrcC → FirstBlock FP)
    (V : PublicInstance PB) (hV : JGeomJ V tag ioIn ioOut checkOpening Rp) (bdig0 : ℕ → Dig)
    (d0 : SrcC × List Fp2 × List Fp2) (j : ℕ)
    (hd0 : d0.2.1.length = sumFrom (jCntA j) 0 (jPk tag ioIn ioOut checkOpening Rp j).geom.slots.length
      ∧ d0.2.2.length = sumFrom (jCntH j) 0 (jPk tag ioIn ioOut checkOpening Rp j).geom.slots.length + 1)
    (termOC : ℕ → Core × Option (List UInt8) → SrcC × List Fp2 × List Fp2 → Tr → OC (QB L) Dig Tr)
    (G : QB L → Dig) (b : Dig) (segs : List (List UInt8)) (raw : List UInt8) (p : Dig)
    (fr : Core × Option (List UInt8)) (fin : Dig) (t t' : Tr)
    (h : PathF (fun j r b q => decFrameOC (L := L) V j r b q) posOC b segs G j raw p fr fin t) :
    (jcBlkOC (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first) (fun _ => 23) bdig0
        (jcNBJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first)
        (jcSrcOCs (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first)
          (jcNBJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first) d0) termOC j fr t').runLog G
      = (jcBlkOCF (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first) (fun _ => 23) bdig0
        (jcSrcOCs (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first)
          (jcNBJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first) d0) termOC j fr t').runLog G :=
  jcInstS_full tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first _ _ _ blockTowerCap bdig0 d0 j hd0 termOC
    raw b p fr fin (pathF_jDec tag ioIn ioOut checkOpening Rp V hV G b segs j raw p fr fin t h) t' G

end Path

/-! ## Non-vacuity -/

section NonVac

variable {PB : Type}

/-- `JGeomJ` holds at the installed public instance. -/
theorem fxGeom (P : NativeWiring.ShieldInstance) (R : PublicRunData PB) :
    JGeomJ (shieldPublic P R) P.stageTag P.ioIn P.ioOut P.checkOpening P.statement :=
  shieldPublic_geomJ P R

/-- A refusing decoder meets no guarded path. -/
theorem fxNoPath (G : QB 64 → Dig) (t : Tr) :
    ¬ PathF (Bytes := List UInt8) (fun _ _ _ _ => (.ret none : OC (QB 64) Dig _)) (fun _ => .ret zeroDig) zeroDig
      [[], []] G 0 [] zeroDig VSing.fxFr zeroDig t :=
  fxPath_fail G t [] zeroDig VSing.fxFr zeroDig

/-- The component's non-vacuity (gate convention). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := (QB 64 → Dig) × Tr
  premises _ := True
  honestAccepts x := ¬ PathF (Bytes := List UInt8) (fun _ _ _ _ => (.ret none : OC (QB 64) Dig _))
    (fun _ => .ret zeroDig) zeroDig [[], []] x.1 0 [] zeroDig VSing.fxFr zeroDig x.2

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(fun _ => zeroDig, PosOC.tr0), trivial, fxNoPath _ _⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.VPathJ
