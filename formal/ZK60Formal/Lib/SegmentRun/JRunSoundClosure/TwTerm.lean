/-
FINDING 21 (a), the tower operation record, part 3: **the terminal part and the block computation recording the block's
tower operations**, generic in the Merkle leaf (the authenticator `au`, `TwRung.AuOC`).

* `FirstOCT`: a `BridgeH.Base.FirstOC` with a twin of its replay, `repT`, and the one tie `repT_prj : prj (repT …) =
  rep …` (same value `repT_fst`, same log `repT_log`); **`jcFirstOCT`**: J's installed first rung
  (`BridgeH.First.jcFirstOC`) with `repT := jcFirstReplayOCT jcAuthOC`;
* `jcTermTowerOCHT` / `jcTermOCHT` (twins of `jcTermTowerOCH` / `jcTermOCH`): the wire decode, the bind on the run
  transcript and the plan digest touch no tower transcript (`wLift`, empty record); the record is the first rung's
  replay's, then the later chain's; **`prj_jcTermTowerOCHT`**, **`prj_jcTermOCHT`** at `jcAuthOC`;
* `jcBlkOCT` (twin of `BlkRep.jcBlkOC` at a recording terminal part; the block's run-transcript operations are its
  value, as before; the record is the terminal part's), **`prj_jcBlkOCT`**; at J **`blkOCJT`**, **`prj_blkOCJT`**:
  the projection IS `VInJ.blkOCJ` at `jcFirstOC`.

No premise. Non-vacuity (`nonVacuitySpec`, `nonVacuity`): over the cap (one A value, cap `0`) the twin terminal part
answers the incoming transcript with the empty record and no query; failure fixture: the start of the first rung's
twin records its five absorbs (`TwPrim.jcFirstT0OCT_rec`), so the record of a replay that starts is not empty.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.TwRung
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.VInJ
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.TwTerm

open ZK60.Sound
open ZK60.Exec
open ZK60.Exec.Block
open ZK60.J.Blk
open ZK60.J
open ZK60.J.Run
open ZK60.B6b.TowerExec
open ZK60.Lib.SegmentRun.JRunSoundClosure.Replay
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermPrim
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermReplay
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermBase
open ZK60.Lib.SegmentRun.JRunSoundClosure.BlkRep (jcBlkOC jcPreOps)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SrcSkip (jcSrcOCs)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Base
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.First (jcFirstOC FirstExpandOC jcFirstT0Ops)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VInJ (blkOCJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwPrim
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwRung

/-! ## 1. A first rung with a recording replay -/

section First

/-- **A first rung whose replay has a twin**: `repT` makes the replay's queries and records the operations it applies
to the tower transcript; its projection is the replay. -/
structure FirstOCT (L : ℕ) (SrcC FP : Type) extends FirstOC L SrcC FP where
  repT : SrcC → Dig → List Fp2 → Dig → Dig → FP → OC (QB L) Dig (Option Batch × List Op)
  repT_prj : ∀ (sc : SrcC) (cx : Dig) (ws : List Fp2) (a h : Dig) (fp : FP), prj (repT sc cx ws a h fp) = rep sc cx ws a h fp

variable {L : ℕ} {SrcC FP : Type}

/-- The twin replay's value is the replay's. -/
theorem FirstOCT.repT_fst (F : FirstOCT L SrcC FP) (G : QB L → Dig) (sc : SrcC) (cx : Dig) (ws : List Fp2)
    (a h : Dig) (fp : FP) : ((F.repT sc cx ws a h fp).run G).1 = (F.rep sc cx ws a h fp).run G :=
  run_of_prj G _ _ (F.repT_prj sc cx ws a h fp)

/-- The twin replay's log is the replay's. -/
theorem FirstOCT.repT_log (F : FirstOCT L SrcC FP) (G : QB L → Dig) (sc : SrcC) (cx : Dig) (ws : List Fp2)
    (a h : Dig) (fp : FP) : ((F.repT sc cx ws a h fp).runLog G).2 = ((F.rep sc cx ws a h fp).runLog G).2 :=
  log_of_prj G _ _ (F.repT_prj sc cx ws a h fp)

/-- **J's installed first rung with its recording replay.** -/
def jcFirstOCT (tags : Role → MTag) (G : FirstGeo) (kOpen : Dig) (nttLog : ℕ) (allowZero : Bool)
    (E : FirstExpandOC L) : FirstOCT L BlockSrc FirstRungP where
  toFirstOC := jcFirstOC tags G kOpen nttLog allowZero E
  repT src cx ws a h p := jcFirstReplayOCT jcAuthOC tags G kOpen nttLog allowZero src cx ws a h p
  repT_prj src cx ws a h p := prj_jcFirstReplayOCT tags G kOpen nttLog allowZero src cx ws a h p

end First

/-! ## 2. The terminal part -/

section Term

variable {L : ℕ} {SrcC FP : Type}

/-- **The twin of `jcTermTowerOCH`** at `au`: the record is the first rung's replay's, then the later chain's. -/
def jcTermTowerOCHT (au : AuOC L) (tags : Role → MTag) (cfg : BlockCfg) (F : FirstOCT L SrcC FP) (sc : SrcC)
    (outer : Tr) (aRoot hRoot : Dig) (va vh : List Fp2) (bytes : List UInt8) : OC (QB L) Dig (Option Tr × List Op) :=
  wOBind (wLift (jcDecTowerOC cfg.later (F.dec sc aRoot hRoot) bytes)) fun d =>
    wOBind (wLift (jcBindBlockOC cfg.kOpen outer aRoot hRoot va vh cfg.allowZero)) fun r =>
      wBind (wLift (jcContextOC cfg.kOpen cfg.later r.2.1)) fun cx =>
        wOBind (F.repT sc cx r.2.2 aRoot hRoot d.1) fun b2 =>
          jcLaterChainOCT au tags cfg.nttLog cfg.later (F.w2 sc d.1) b2 d.2

theorem prj_jcTermTowerOCHT (tags : Role → MTag) (cfg : BlockCfg) (F : FirstOCT L SrcC FP) (sc : SrcC)
    (outer : Tr) (aRoot hRoot : Dig) (va vh : List Fp2) (bytes : List UInt8) :
    prj (jcTermTowerOCHT jcAuthOC tags cfg F sc outer aRoot hRoot va vh bytes)
      = jcTermTowerOCH tags cfg F.toFirstOC sc outer aRoot hRoot va vh bytes := by
  simp only [jcTermTowerOCHT, jcTermTowerOCH, prj_wOBind, prj_wBind, prj_wLift, F.repT_prj, prj_jcLaterChainOCT]

/-- **The twin of `jcTermOCH`** at `au`: over the cap, the incoming transcript and the empty record. -/
def jcTermOCHT (au : AuOC L) (tags : Role → MTag) (cfg : BlockCfg) (F : FirstOCT L SrcC FP) (nB : ℕ → ℕ) (j : ℕ)
    (fr : Core × Option (List UInt8)) (sc : SrcC × List Fp2 × List Fp2) (tM : Tr) : OC (QB L) Dig (Tr × List Op) :=
  if sc.2.1.length + sc.2.2.length ≤ nB j then
    wBind (jcTermTowerOCHT au tags cfg F sc.1 tM fr.1.aRoot fr.1.hRoot sc.2.1 sc.2.2 (fr.2.getD [])) fun o =>
      wRet (o.getD tM)
  else wRet tM

theorem prj_jcTermOCHT (tags : Role → MTag) (cfg : BlockCfg) (F : FirstOCT L SrcC FP) (nB : ℕ → ℕ) (j : ℕ)
    (fr : Core × Option (List UInt8)) (sc : SrcC × List Fp2 × List Fp2) (tM : Tr) :
    prj (jcTermOCHT jcAuthOC tags cfg F nB j fr sc tM) = jcTermOCH tags cfg F.toFirstOC nB j fr sc tM := by
  unfold jcTermOCHT jcTermOCH
  split_ifs
  · rw [prj_wBind, prj_jcTermTowerOCHT]
    rfl
  · rfl

end Term

/-! ## 3. The block computation -/

section Blk

variable {L : ℕ} {SrcC FP : Type}

/-- **The twin of `jcBlkOC`** at a recording terminal part: the value is `jcBlkOC`'s (the block's run operations and
the transcript after them), the record the terminal part's. -/
def jcBlkOCT (J : ℕ → JParams SrcC FP) (mS : ℕ → ℕ) (bdig0 : ℕ → Dig) (nB : ℕ → ℕ)
    (srcOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (SrcC × List Fp2 × List Fp2))
    (termOCT : ℕ → Core × Option (List UInt8) → SrcC × List Fp2 × List Fp2 → Tr → OC (QB L) Dig (Tr × List Op))
    (j : ℕ) (fr : Core × Option (List UInt8)) (t : Tr) : OC (QB L) Dig ((List Op × Tr) × List Op) :=
  wBind (wLift (jcOpsN 2 t (jStageOps j (bdig0 j)))) fun t0 =>
    wBind (wLift (srcOC j fr t0)) fun sc =>
      wBind (wLift (jcOpsN (nB j) t0 (jcPreOps J mS j fr))) fun tM =>
        wBind (termOCT j fr sc tM) fun term =>
          wBind (wLift (jcOpsN (nB j) tM (jTowerOps fr.1.aRoot fr.1.hRoot sc.2.1 sc.2.2 term))) fun t' =>
            wRet (jStageOps j (bdig0 j) ++ (jcPreOps J mS j fr ++ jTowerOps fr.1.aRoot fr.1.hRoot sc.2.1 sc.2.2 term),
              t')

theorem prj_jcBlkOCT (J : ℕ → JParams SrcC FP) (mS : ℕ → ℕ) (bdig0 : ℕ → Dig) (nB : ℕ → ℕ)
    (srcOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (SrcC × List Fp2 × List Fp2))
    (termOCT : ℕ → Core × Option (List UInt8) → SrcC × List Fp2 × List Fp2 → Tr → OC (QB L) Dig (Tr × List Op))
    (termOC : ℕ → Core × Option (List UInt8) → SrcC × List Fp2 × List Fp2 → Tr → OC (QB L) Dig Tr)
    (hT : ∀ j fr sc t, prj (termOCT j fr sc t) = termOC j fr sc t)
    (j : ℕ) (fr : Core × Option (List UInt8)) (t : Tr) :
    prj (jcBlkOCT J mS bdig0 nB srcOC termOCT j fr t) = jcBlkOC J mS bdig0 nB srcOC termOC j fr t := by
  simp only [jcBlkOCT, jcBlkOC, prj_wBind, prj_wLift, prj_wRet, hT]

/-- **J's block computation recording the block's tower operations** (`VInJ.blkOCJ`'s twin) at `au`. -/
noncomputable def blkOCJT (au : AuOC L) (J : ℕ → JParams BlockSrc FP) (bdig0 : ℕ → Dig) (nB : ℕ → ℕ)
    (d0 : BlockSrc × List Fp2 × List Fp2) (tags : Role → MTag) (cfg : BlockCfg) (F : FirstOCT L BlockSrc FP) :
    ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig ((List Op × Tr) × List Op) :=
  jcBlkOCT J (fun _ => 23) bdig0 nB (jcSrcOCs J nB d0) (jcTermOCHT au tags cfg F nB)

/-- **At `jcAuthOC` its projection is `blkOCJ`** (an equation of oracle computations). -/
theorem prj_blkOCJT (J : ℕ → JParams BlockSrc FP) (bdig0 : ℕ → Dig) (nB : ℕ → ℕ)
    (d0 : BlockSrc × List Fp2 × List Fp2) (tags : Role → MTag) (cfg : BlockCfg) (F : FirstOCT L BlockSrc FP)
    (j : ℕ) (fr : Core × Option (List UInt8)) (t : Tr) :
    prj (blkOCJT jcAuthOC J bdig0 nB d0 tags cfg F j fr t) = blkOCJ J bdig0 nB d0 tags cfg F.toFirstOC j fr t :=
  prj_jcBlkOCT J _ bdig0 nB _ _ _ (fun j fr sc t => prj_jcTermOCHT tags cfg F nB j fr sc t) j fr t

end Blk

/-! ## Non-vacuity -/

section NonVac

/-- The pure first rung of `BlkRep.ncJP` with its replay recorded as `[]`. -/
def ncFT : FirstOCT 256 Unit Unit where
  toFirstOC := FirstOC.ofPure (fun _ : Unit => BlkRep.ncJP.first ())
  repT sc cx ws a h fp := wLift ((FirstOC.ofPure (L := 256) (fun _ : Unit => BlkRep.ncJP.first ())).rep
    sc cx ws a h fp)
  repT_prj _ _ _ _ _ _ := prj_wLift _

/-- **Over the cap the twin terminal part answers the incoming transcript with the empty record and no query.** -/
theorem ncTermT_capped (cfg : BlockCfg) (fr : Core × Option (List UInt8)) (x : Fp2) (tM : Tr) (G : QB 256 → Dig) :
    (jcTermOCHT (L := 256) jcAuthOC (fun _ => MTag.legacy) cfg ncFT (fun _ => 0) 0 fr ((), [x], []) tM).run G
      = (tM, [])
    ∧ (jcTermOCHT (L := 256) jcAuthOC (fun _ => MTag.legacy) cfg ncFT (fun _ => 0) 0 fr ((), [x], []) tM).Bounded 0 := by
  have h : ¬ ([x].length + ([] : List Fp2).length ≤ 0) := by simp
  unfold jcTermOCHT
  rw [ite_eq_right_of_eq_false _ _ (eq_false h)]
  exact ⟨rfl, trivial⟩

/-- The component's non-vacuity (gate convention): over the cap the twin terminal part answers the incoming
transcript with the empty record; a first-rung twin that starts records its five absorbs (not empty). -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := BlockCfg × Fp2 × Tr × FirstGeo
  premises x := 0 < (jcFirstT0Ops x.2.2.2 zeroDig).length
  honestAccepts x := (∀ G : QB 256 → Dig, (jcTermOCHT (L := 256) jcAuthOC (fun _ => MTag.legacy) x.1 ncFT
      (fun _ => 0) 0 (ncCore, none) ((), [x.2.1], []) x.2.2.1).run G = (x.2.2.1, []))
    ∧ (∀ G : QB 256 → Dig, ((jcFirstT0OCT (L := 256) zeroDig x.2.2.2 zeroDig).run G).2 ≠ [])

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := by
  refine ⟨(BlkRep.ncJP.cfg, Fp2.zero, ⟨zeroDig, 0, none⟩, BridgeH.First.ncFirstGeo), Nat.succ_pos _,
    fun G => (ncTermT_capped _ _ _ _ G).1, fun G => ?_⟩
  rw [jcFirstT0OCT_rec]
  exact List.cons_ne_nil _ _

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.TwTerm
