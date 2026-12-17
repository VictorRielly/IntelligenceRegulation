/-
Profile J v2 (D109), D105's own-query route (3), step (b'), condition 1 of the coordinator's ruling on FINDING 28: **on
every accepting run of S, IN-C's shape-checking twin has the same log and value as S's IN-C stage prover.**

An accepted J run at S is a `RunTrace` of S's actual run objects: the entry `iEH … (entryAt base cfg.domain cfg.key cfg.hw
s)`, the rule-`lrV2` run record `FamLJ.iRL lrV2 (cfg.pubAt s) (FarDepSJ.icsDS hL20 cfg s)` and the stage steps
`RelInst.iI (cfg.pubAt s)`. Its fields give: the transcript after the header (`htr0`, `jHdr_start`), segment 0
(`hraw0`), the decode by queries (`hdecIn` through `FarDepSJ.iRL_state`, `iRL_pos`, `iRL_decodeIn`: `decOS` after
`posOC`), and IN-C's acceptance (`hinC`, `stagePub_inC`), which gives the shape (`RepTwI.okS_of_acc`).

* **`sInRepTS_agree_trace`**: `(sInRepTS … segs).runLog G = (sInRepS … segs).runLog G` on every such trace.

Named premises: `hL20`. None carries a conclusion.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `RepTwI`'s fixture: agreement when the shape check holds, and when it fails
the twin asks one query while the stage prover asks four (the check is load-bearing).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RepTwI
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.WireVerifyH
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FamLJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RelInst
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.RepTwIT

open ZK60 ZK60.Exec ZK60.ProtocolClassify ZK60.J ZK60.J.Run
open ZK60.Lib.SegmentRun.JHonest.WireVerify (PublicInstance Layout)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SigAd (SigJ gIn)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (viDS pDS decOS icsDS iRL_state iRL_pos iRL_decodeIn)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FamLJ (iRL)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RelInst (iI)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WireVerifyH (iEH entryAt stagePub_inC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.PosOC (posOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RepTwI (sInRepS sInRepTS okS_of_acc sInRepTS_agree fxIn fxTwPos fxDec fxTwG
  sInRep sInRepT fx_tw_log fx_rep_log fx_agree)
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (lrV2OC)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)

section AtS

variable {Hdr PB Θ : Type} {R : ClassifyRunPublicP shieldS0} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
  (cfg : JDeployedConfigS Hdr PB Θ R) (s : ClsStmt Hdr)

/-- **CONDITION 1 AT S, IN-C**: on every accepted run (a `RunTrace` of S's entry, run record and stage steps), the
twin and S's IN-C stage prover have the same log and value. -/
theorem sInRepTS_agree_trace (base : Entry (Layout PB)) {B : BlockSteps (SigJ PB (viDS cfg) (pDS cfg))}
    {BT : ZK60.B6b.BlockTowerIface (SigJ PB (viDS cfg) (pDS cfg)).TS (SigJ PB (viDS cfg) (pDS cfg)).CS
      (SigJ PB (viDS cfg) (pDS cfg)).Dig (SigJ PB (viDS cfg) (pDS cfg)).SrcClaims
      (SigJ PB (viDS cfg) (pDS cfg)).TowerProof}
    {JTw : ZK60.B6b.TowerIface (SigJ PB (viDS cfg) (pDS cfg)).TS (SigJ PB (viDS cfg) (pDS cfg)).CS
      (SigJ PB (viDS cfg) (pDS cfg)).Dig (SigJ PB (viDS cfg) (pDS cfg)).WideClaims
      (SigJ PB (viDS cfg) (pDS cfg)).JointProof}
    {l : ℕ} {segs : List (List UInt8)} (G : QB Lq → Dig)
    (T : ZK60.J.RunTrace (iEH (Vi := viDS cfg) (p := pDS cfg) (entryAt base cfg.domain cfg.key cfg.hw s) G)
      (iRL lrV2 (cfg.pubAt s) (icsDS hL20 cfg s) G) B (iI (Vi := viDS cfg) (p := pDS cfg) (cfg.pubAt s) G) BT JTw l
      segs) :
    (sInRepTS Lq cfg s segs).runLog G = (sInRepS Lq cfg s segs).runLog G := by
  have ht0 : T.tr0 = runOps (liftH G) (Tr.newKeyed (liftH G) cfg.domain cfg.key) (clsHdrOf cfg.hw s) :=
    jHdr_start cfg.domain cfg.key cfg.hw s (liftH G) T.tr0 T.htr0
  have hdec := T.hdecIn
  rw [iRL_decodeIn (lrV2OC (L := Lq))] at hdec
  have hd : (decOS Lq cfg s T.raw0 (runOps (liftH G) (Tr.newKeyed (liftH G) cfg.domain cfg.key) (clsHdrOf cfg.hw s)).state
      ((posOC (runOps (liftH G) (Tr.newKeyed (liftH G) cfg.domain cfg.key) (clsHdrOf cfg.hw s))).run G)).run G
      = some (T.inSeg, T.root, T.end0) := by
    rw [← ht0]
    rw [iRL_state, iRL_pos] at hdec
    exact hdec
  have hok := okS_of_acc Lq cfg s hL20 (liftH G) T.inSeg _ _ _ _ (stagePub_inC (V := cfg.pubAt s) T.hinC)
  exact sInRepTS_agree Lq cfg s G segs T.raw0 T.hraw0 (T.inSeg, T.root, T.end0) hd hok

end AtS

/-! ## Non-vacuity -/

/-- The component's non-vacuity (gate convention), on `RepTwI`'s fixture: with the shape check holding the twin agrees
with the stage prover; with it failing the twin asks one query and the stage prover four. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := ¬ (fun _ : Unit => False) () ∧ (fun _ : Unit => True) ()
  honestAccepts _ :=
    (sInRepT (L := 2 ^ 20) [] none [] fxIn 1 id Tr.state fxTwPos fxDec [] (fun _ => True) [] [()]).runLog fxTwG
      = (sInRep (L := 2 ^ 20) [] none [] fxIn 1 id Tr.state fxTwPos fxDec [] [()]).runLog fxTwG
    ∧ ((sInRepT (L := 2 ^ 20) [] none [] fxIn 1 id Tr.state fxTwPos fxDec [] (fun _ => False) [] [()]).runLog
        fxTwG).2.length
      ≠ ((sInRep (L := 2 ^ 20) [] none [] fxIn 1 id Tr.state fxTwPos fxDec [] [()]).runLog fxTwG).2.length

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), ⟨fun h => h, trivial⟩, fx_agree, by rw [fx_tw_log, fx_rep_log]; decide⟩

end ZK60.Lib.SegmentRun.JRunSoundClosure.RepTwIT
