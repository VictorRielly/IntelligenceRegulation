/-
Profile J (`w16b6j-dev-v1`), the far case at an ADAPTIVELY CHOSEN statement, at a record whose position tag and IN-C
decoder read the oracle (the deployed record; FINDING 20): **`Pr[RunAcc at the prover's statement ∧ ¬ CloseInJ at
that statement and the prover's own log] ≤ FarDecJ.jfxEpsFarD q`**.

The run families are indexed by the statement (`Es s`, `Rs s`, `Is s`) and read at the prover's statement
`(A.run G).1`, as `AdaptRelJ.aE` / `aR` / `aI` do. The far case's three events are evaluated at ONE adaptive prover,
`jfaTwA`: the prover, then IN-C's deployed replay twin `FarDecJ.jfaRep` at the header, statement digest and decoder of
the statement it chose, returning that statement with the twin's output. No union over statements is taken: at each
oracle the cover of `FarCovJ.jfx_far_cover` is applied at the statement read there, and the events' bounds
(`FarDecJ.jfa_xfail_t`, the kinds at `2^-115` / `2^-126`) hold for every prover.

* `jfaInOps`, `jfaTw`, `jfaTwA`, `jfaTwA_bounded`, **`jfaTwA_run`**, **`jfaTwA_log`** (the twin's log is the common
  replay's, at the frames-only prover `EvJointA.advF A` and the empty decoder, then a tail: `OwnLogJ.own_closeInJ`'s
  form);
* **`jfa_far_pt`**: the pointwise cover (acceptance at the prover's statement and not close at its own log ⇒ the
  extraction event, or one of the two kinds, at `jfaTwA`);
* **`jfa_far_adapt`**: the bound.

Named premises (none carries a conclusion): the schedule `Rt s` per statement with its header `clsHdrOf hw s`
(`hhdr`), statement digest `sd s` (`hsd`) and IN-C operations (`hin`, `hinLen`); the IN-C step's bridge to
`jIncVerify` at `Vi` and `s.inRoot` (`hinC`; at the deployed record `WireVerifyH.stagePub_inC` with
`(cfg.pubAt s).input = Vi`, `(cfg.pubAt s).tokenRoot = s.inRoot`, both `rfl`); the record's state, position tag and
decoder as oracle computations (`hst`, `hpos`, `hdi`: `VInJ.iR_state`, `iR_pos`, `iR_decodeIn`) with their budgets
`nP`, `nD`; the decoder's canonicity (`hcan`); IN-C's profile numerics (`hsqs`, `hsq`, `hlen`) and contract `I0`
(`hRr`, `hIX`, `hfX`, `hnC`); `KeySep tag key`, `143 ≤ L`; the query count.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `FarDecJ`'s (the bound below `1`; the old charge's failure fixture);
this file proves no new probability bound beyond `FarDecJ`'s and `FarCovJ`'s (it composes them at one prover).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FarDecJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.EvJointA
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.VLogF
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.FarAdJ

open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound ZK60.ProtocolClassify Code
open ZK60.Exec.StageV (IncV OutcV StageGeom IncCtx incHeadDraws StageSeg incCtx)
open ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.B6b.TowerExec (BlockCfg FirstBlock Role)
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JRunSoundClosure.Adv
open ZK60.Lib.SegmentRun.JRunSoundClosure.Replay
open ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.ProfI
open ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.XI
open ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.ClmI (jso_posI)
open ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.BndI (jso_hdr_abs1)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.RunRd (jcsr_bind_fit)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarXCJ
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarCovJ
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarTightJ (jfxKB_t)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDecJ
open ZK60.Lib.SegmentRun.JRunSoundClosure.OwnLogJ (own_closeInJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.StgClJ (CloseInJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Pfx (jcPreR jcLg4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.EvJointA (advF advF_run)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VLogF (runLog_bindRet)
open ZK60.HonestShield (KeySep)
open ZK60.Circuit (gP GF)
open scoped ENNReal

/-! ## 1. The adaptive twin -/

section Tw

variable {L : ℕ} {Hdr : Type} (Vi : IncV) (p : RtPart) (cx0 : IncCtx) (domain : List UInt8) (key : Option Dig)
  (hw : Hdr → ClsHdrW) (sd : ClsStmt Hdr → Dig → Dig) (posO : Tr → OC (QB L) Dig Dig)
  (decO : ClsStmt Hdr → List UInt8 → Dig → Dig → OC (QB L) Dig (Option (JInSeg Vi p × Dig × Dig)))

/-- IN-C's operations on a decoded segment. -/
def jfaInOps (seg : JInSeg Vi p) : List Op := stpsOps (rtPartStps (jIncPart p) (jIncData Vi cx0 seg.1))

/-- **The twin at the prover's output**: IN-C's deployed replay twin at the chosen statement, the statement returned. -/
def jfaTw (o : ClsStmt Hdr × List (List UInt8)) : OC (QB L) Dig (ClsStmt Hdr × (List Op × Option (JInSeg Vi p))) :=
  (jfaRep domain key (clsHdrOf hw o.1) (jfaInOps Vi p cx0) (jIncPart p).len (sd o.1) posO (decO o.1) o.2).bind
    fun r => .ret (o.1, r)

/-- **The adaptive twin prover.** -/
def jfaTwA (A : OC (QB L) Dig (ClsStmt Hdr × List (List UInt8))) :
    OC (QB L) Dig (ClsStmt Hdr × (List Op × Option (JInSeg Vi p))) :=
  A.bind (jfaTw Vi p cx0 domain key hw sd posO decO)

theorem jfaTwA_bounded (nP nD : ℕ) (hP : ∀ t, (posO t).Bounded nP) (hD : ∀ s r b x, (decO s r b x).Bounded nD)
    (A : OC (QB L) Dig (ClsStmt Hdr × List (List UInt8))) (qa : ℕ) (hA : A.Bounded qa) :
    (jfaTwA Vi p cx0 domain key hw sd posO decO A).Bounded
      (qa + (1 + (8 + (nP + (nD + (2 + (jIncPart p).len)))) + 0)) := by
  refine OC.Bounded.bind hA fun o => ?_
  exact OC.Bounded.bind (jfaRep_bounded domain key (clsHdrOf hw o.1) (jfaInOps Vi p cx0) (jIncPart p).len (sd o.1)
    posO (decO o.1) nP nD hP (hD o.1) o.2) fun _ => trivial

/-- **The adaptive twin on a decoded segment** of the frames at the statement it chose. -/
theorem jfaTwA_run (A : OC (QB L) Dig (ClsStmt Hdr × List (List UInt8))) (G : QB L → Dig) (raw0 : List UInt8)
    (tr0 : Tr) (seg : JInSeg Vi p) (root e : Dig) (hraw : (A.run G).2[0]? = some raw0)
    (htr : runOps (liftH G) (Tr.newKeyed (liftH G) domain key) (clsHdrOf hw (A.run G).1) = tr0)
    (hdec : (decO (A.run G).1 raw0 tr0.state ((posO tr0).run G)).run G = some (seg, root, e)) :
    (jfaTwA Vi p cx0 domain key hw sd posO decO A).run G
      = ((A.run G).1, (clsHdrOf hw (A.run G).1 ++ jBindOps (sd (A.run G).1 tr0.state) root ++ jfaInOps Vi p cx0 seg,
          some seg)) := by
  rw [jfaTwA, OC.run_bind, jfaTw, OC.run_bind,
    jfaRep_run domain key (clsHdrOf hw (A.run G).1) (jfaInOps Vi p cx0) (jIncPart p).len (sd (A.run G).1) posO
      (decO (A.run G).1) G (A.run G).2 raw0 tr0 seg root e hraw htr hdec]
  rfl

/-- **The adaptive twin's log is the common replay's** (frames-only prover, empty decoder) **then a tail.** -/
theorem jfaTwA_log (A : OC (QB L) Dig (ClsStmt Hdr × List (List UInt8))) (G : QB L → Dig) (st0 pos0 : Tr → Dig) :
    ∃ Rx, ((jfaTwA Vi p cx0 domain key hw sd posO decO A).runLog G).2
      = jcLg4 domain key (clsHdrOf hw (A.run G).1) (sd (A.run G).1) st0 pos0
          (fun _ _ _ => (none : Option (JInSeg Vi p × Dig × Dig))) (advF A) G ++ Rx := by
  refine ⟨((jfaTail (clsHdrOf hw (A.run G).1) (jfaInOps Vi p cx0) (jIncPart p).len (sd (A.run G).1) posO
    (decO (A.run G).1) (A.run G).2 ((jOpsOC ((jcNewOC (L := L) domain key).run G) (clsHdrOf hw (A.run G).1)).run
      G)).runLog G).2, ?_⟩
  rw [jfaTwA, OC.runLog_bind]
  unfold jfaTw
  rw [runLog_bindRet,
    jfaRep_log domain key (clsHdrOf hw (A.run G).1) (jfaInOps Vi p cx0) (jIncPart p).len (sd (A.run G).1) posO
      (decO (A.run G).1) st0 pos0 (A.run G).2 G]
  unfold jcLg4
  rw [OC.runLog_bind, advF_run]
  unfold advF
  rw [runLog_bindRet, List.append_assoc]

end Tw

/-! ## 2. The pointwise cover and the bound -/

section Far

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] {L : ℕ}
variable {SrcC OutSeg Blk WideClaims JointProof : Type} {Hdr : Type}

/-- The endpoint opening of the twin's output. -/
def jfaEp {Vi : IncV} {p : RtPart} (o : ClsStmt Hdr × (List Op × Option (JInSeg Vi p))) : Block.OpeningZk :=
  jsoEpI (fun x : JInSeg Vi p => x.1.closes.headD ZK60.Exec.StageV.IncV.ozk0) o.2

/-- **THE FAR CASE'S POINTWISE COVER AT AN ADAPTIVE STATEMENT.** -/
theorem jfa_far_pt (U : K) (hU : U ^ 2 = algebraMap GF K 7)
    (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L) (hL20 : 2 ^ 20 ≤ L)
    (hL64 : L < 2 ^ 64) (tag : MTag) (h64 : 64 ≤ L)
    (Vi : IncV) (Gs : StageGeom) (p : RtPart) (I0 : RtInc L (fun _ : Unit => Vi) (fun _ => Gs) p) (cx0 : IncCtx)
    (hRr : I0.pX.rows = 6) (hIX : RkPcsAt U tag ogEp I0.pX) (hfX : 8 * I0.pX.rows ≤ L)
    (hw : Hdr → ClsHdrW)
    (Es : ClsStmt Hdr → (QB L → Dig) → Entry (jSig SrcC (List UInt8) (JInSeg Vi p) OutSeg Blk WideClaims JointProof))
    (Rs : ClsStmt Hdr → (QB L → Dig) → RunSteps (jSig SrcC (List UInt8) (JInSeg Vi p) OutSeg Blk WideClaims JointProof))
    (Is : ClsStmt Hdr → (QB L → Dig) → StageSteps (jSig SrcC (List UInt8) (JInSeg Vi p) OutSeg Blk WideClaims JointProof))
    (Rt : ∀ s, JRt key domain L (Es s) (Rs s) (Is s)) (hhdr : ∀ s, (Rt s).hdr = clsHdrOf hw s)
    (sd : ClsStmt Hdr → Dig → Dig) (hsd : ∀ s G, (Rt s).stmtD G = sd s)
    (hinC : ∀ s G seg t t' recs pend br, (Is s G).inC seg t = some (t', recs, pend, br) →
      jIncVerify (liftH G) Vi s.inRoot seg.1 t = .ok ((recs, pend), t'))
    (posO : Tr → OC (QB L) Dig Dig) (hpos : ∀ s G t, (Rs s G).pos t = (posO t).run G)
    (decO : ClsStmt Hdr → List UInt8 → Dig → Dig → OC (QB L) Dig (Option (JInSeg Vi p × Dig × Dig)))
    (hdi : ∀ s G r b x, (Rs s G).decodeIn r b x = (decO s r b x).run G) (hst : ∀ s G, (Rs s G).state = Tr.state)
    (hcan : ∀ s G r b x y, (Rs s G).decodeIn r b x = some y →
      Block.CoreCanon y.1.1.core ∧ ∀ z ∈ y.1.1.closes, Block.HidingCanon z)
    (hv : (jsoPfI 10 0 p).Valid) (hsep : KeySep tag key) (h143 : 143 ≤ L)
    {B : (QB L → Dig) → BlockSteps (jSig SrcC (List UInt8) (JInSeg Vi p) OutSeg Blk WideClaims JointProof)}
    {BT : (QB L → Dig) → ZK60.B6b.BlockTowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig
      (jSig SrcC (List UInt8) (JInSeg Vi p) OutSeg Blk WideClaims JointProof).SrcClaims
      (jSig SrcC (List UInt8) (JInSeg Vi p) OutSeg Blk WideClaims JointProof).TowerProof}
    {JT : (QB L → Dig) → ZK60.B6b.TowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig WideClaims JointProof} {l : ℕ}
    (A : OC (QB L) Dig (ClsStmt Hdr × List (List UInt8))) (G : QB L → Dig)
    (hacc : RunAcc (fun G => Es (A.run G).1 G) (fun G => Rs (A.run G).1 G) B (fun G => Is (A.run G).1 G) BT JT l
      (fun G => (A.run G).2) G)
    (hnc : ¬ CloseInJ Hdr tag L h64 key domain hs hL (A.run G).1 (A.runLog G).2) :
    jfaEvXC tag h64 key domain hs hL abRdIn jfaEp (fun o => o.1.inRoot)
        (jfaTwA Vi p cx0 domain key hw sd posO decO A) G
      ∨ (jfxKA U hbij tag L h64 hL64 key domain hs hL 10 0 p hv
          (fun o : ClsStmt Hdr × (List Op × Option (JInSeg Vi p)) => o.2.1) I0.nIn).Ev
          (jfaTwA Vi p cx0 domain key hw sd posO decO A) G
      ∨ (jfxKB U hbij tag L h64 hL64 key domain hs hL 10 0 p hv
          (fun o : ClsStmt Hdr × (List Op × Option (JInSeg Vi p)) => o.2.1) I0.nIn).Ev
          (jfaTwA Vi p cx0 domain key hw sd posO decO A) G := by
  obtain ⟨T⟩ := ZK60.J.accept_trace _ _ _ _ _ _ _ _ hacc
  by_cases hXE : jfaEvXC tag h64 key domain hs hL abRdIn jfaEp (fun o => o.1.inRoot)
      (jfaTwA Vi p cx0 domain key hw sd posO decO A) G
  · exact Or.inl hXE
  refine Or.inr ?_
  -- the header, the bind and IN-C's acceptance
  have htr0 : runOps (liftH G) (Tr.newKeyed (liftH G) domain key) (clsHdrOf hw (A.run G).1) = T.tr0 := by
    rw [← hhdr]
    exact ((Rt (A.run G).1).hstart G T.tr0 T.htr0).symm
  have hbind : (Rs (A.run G).1 G).bindRoot ((Rs (A.run G).1 G).state T.tr0) T.root T.tr0
      = runOps (liftH G) (Tr.newKeyed (liftH G) domain key)
          (clsHdrOf hw (A.run G).1 ++ jBindOps (sd (A.run G).1 T.tr0.state) T.root) := by
    rw [(Rt (A.run G).1).hbind G, hsd, hst, runOps_append, htr0]
  have hacc0 : jIncVerify (liftH G) Vi (A.run G).1.inRoot T.inSeg.1
      (runOps (liftH G) (Tr.newKeyed (liftH G) domain key)
        (clsHdrOf hw (A.run G).1 ++ jBindOps (sd (A.run G).1 T.tr0.state) T.root))
      = .ok ((T.inRecs, T.pending), T.tr1) := by
    rw [← hbind]
    exact hinC _ G _ _ _ _ _ _ T.hinC
  obtain ⟨-, hpok⟩ := jInc_ops (liftH G) Vi L hL20 p Gs I0 cx0 (A.run G).1.inRoot T.inSeg.1 _ _ _ _ T.inSeg.2 hacc0
  have hg : RtGood L (jsoPfI 10 0 p)
      (clsHdrOf hw (A.run G).1 ++ jBindOps (sd (A.run G).1 T.tr0.state) T.root, [jIncData Vi cx0 T.inSeg.1]) := by
    refine ⟨?_, ?_, ?_, List.Forall₂.cons hpok List.Forall₂.nil⟩
    · show (clsHdrOf hw (A.run G).1 ++ jBindOps _ _).length = 10
      rw [List.length_append]
      rfl
    · show sqN (clsHdrOf hw (A.run G).1 ++ jBindOps _ _) = 0
      rw [sqN_append]
      rfl
    · intro op hop
      rcases List.mem_append.mp hop with h | h
      · rw [← hhdr] at h
        exact (Rt (A.run G).1).hhdrFit op h
      · exact jcsr_bind_fit _ _ hL20 op h
  -- the twin's run
  have hdec : (decO (A.run G).1 T.raw0 T.tr0.state ((posO T.tr0).run G)).run G = some (T.inSeg, T.root, T.end0) := by
    have h := T.hdecIn
    rw [hdi, hst, hpos] at h
    exact h
  have htw := jfaTwA_run Vi p cx0 domain key hw sd posO decO A G T.raw0 T.tr0 T.inSeg T.root T.end0 T.hraw0 htr0 hdec
  have hops : (fun o : ClsStmt Hdr × (List Op × Option (JInSeg Vi p)) => o.2.1)
      ((jfaTwA Vi p cx0 domain key hw sd posO decO A).run G)
      = (clsHdrOf hw (A.run G).1 ++ jBindOps (sd (A.run G).1 T.tr0.state) T.root)
        ++ stpsOps (rtPartStps (jIncPart p) (jIncData Vi cx0 T.inSeg.1)) ++ [] := by
    rw [htw, List.append_nil]
    rfl
  have hout : ((jfaTwA Vi p cx0 domain key hw sd posO decO A).run G).2.2 = some T.inSeg := by
    rw [htw]
  have hroot : ((jfaTwA Vi p cx0 domain key hw sd posO decO A).run G).1.inRoot = (A.run G).1.inRoot := by
    rw [htw]
  have hep : jfaEp ((jfaTwA Vi p cx0 domain key hw sd posO decO A).run G)
      = T.inSeg.1.closes.headD ZK60.Exec.StageV.IncV.ozk0 :=
    jsoEpI_some _ _ T.inSeg hout
  -- the endpoint root at header position `1`
  have hpre0 := I0.hpre () cx0
  obtain ⟨-, -, -, -, hpX, -⟩ := jso_posI 10 0 p (incHeadDraws Vi.pub) (by omega)
  have habsX : (Block.absAt ((rtTr key domain L (jsoPfI 10 0 p)
      (jsoRdI L 10 0 p (fun o : ClsStmt Hdr × (List Op × Option (JInSeg Vi p)) => o.2.1)) G
      ((jfaTwA Vi p cx0 domain key hw sd posO decO A).run G)).take ((jsoPfI 10 0 p).off 0
          + ((jsoPfI 10 0 p).part 0).oX)) 1).bind abRdIn = some (A.run G).1.inRoot := by
    rw [ssh_absAt_take _ _ 1 hpX, jso_rtTr_I L 10 0 p key domain
      (fun o : ClsStmt Hdr × (List Op × Option (JInSeg Vi p)) => o.2.1) G
      ((jfaTwA Vi p cx0 domain key hw sd posO decO A).run G) _ _ _ hops hg, List.append_assoc,
      jso_hdr_abs1, Option.bind_some, abRdIn_expMsg]
  -- both extractions outside the event
  have hX' : ¬ JfxEvXC tag L h64 key domain hs hL abRdIn (A.run G).1.inRoot jfaEp
      (jfaTwA Vi p cx0 domain key hw sd posO decO A) G := by
    have h := jfa_not_fix tag h64 key domain hs hL abRdIn jfaEp (fun o => o.1.inRoot) _ G hXE
    rw [hroot] at h
    exact h
  have hxM := jfx_xokM tag L h64 key domain hs hL abRdIn (A.run G).1.inRoot jfaEp
    (jfaTwA Vi p cx0 domain key hw sd posO decO A) G hX' (rkAt ogEp I0.pX.rows 1) (by norm_num [rkAt, ogEp])
    (by norm_num [rkAt, ogEp]) hfX _ habsX
  have hxC := jfx_xokC tag L h64 key domain hs hL abRdIn (A.run G).1.inRoot jfaEp
    (jfaTwA Vi p cx0 domain key hw sd posO decO A) G hX' (rkAt ogEp I0.pX.rows 1) (by norm_num [rkAt, ogEp])
    (by norm_num [rkAt, ogEp]) hfX _ habsX
  rw [hep] at hxM hxC
  -- not close at the twin's log
  have hnc' : ¬ CloseInJ Hdr tag L h64 key domain hs hL (A.run G).1
      ((jfaTwA Vi p cx0 domain key hw sd posO decO A).runLog G).2 := by
    obtain ⟨Rx, hRx⟩ := jfaTwA_log Vi p cx0 domain key hw sd posO decO A G Tr.state (fun _ => zeroDig)
    intro hc
    refine hnc ?_
    have h := (own_closeInJ tag h64 key domain hs hL hsep h143 hw (A.run G).1 (sd (A.run G).1) Tr.state
      (fun _ => zeroDig) (fun _ _ _ => (none : Option (JInSeg Vi p × Dig × Dig))) (advF A) G _ Rx hRx).mp hc
    unfold advF at h
    rw [runLog_bindRet] at h
    exact h
  have hcn := hcan (A.run G).1 G _ _ _ _ T.hdecIn
  exact jfx_far_cover U hU hbij tag L h64 hL64 key domain hs hL Vi Gs p I0 hIX hRr cx0 (A.run G).1 10 0 hv
    (fun o : ClsStmt Hdr × (List Op × Option (JInSeg Vi p)) => o.2.1) _ G _ T.inSeg.1 [] hops hg T.inRecs T.pending
    T.tr1 hacc0 T.inSeg.2 hcn.1 hcn.2 habsX hxM hxC hnc'

/-- **THE FAR CASE AT AN ADAPTIVELY CHOSEN STATEMENT, AT THE PROVER'S OWN LOG**: at most `jfxEpsFarD q` for a
`qa`-query prover and `q ≥ qa + 1 + 8 + nP + nD + 2 + |IN-C|`. -/
theorem jfa_far_adapt (U : K) (hU : U ^ 2 = algebraMap GF K 7) (hK : Fintype.card K = gP ^ 2)
    (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L) (hL20 : 2 ^ 20 ≤ L)
    (hL64 : L < 2 ^ 64) (tag : MTag) (h64 : 64 ≤ L)
    (Vi : IncV) (Gs : StageGeom) (p : RtPart) (I0 : RtInc L (fun _ : Unit => Vi) (fun _ => Gs) p) (cx0 : IncCtx)
    (hRr : I0.pX.rows = 6) (hIX : RkPcsAt U tag ogEp I0.pX) (hfX : 8 * I0.pX.rows ≤ L) (hnC : I0.nIn + 6 ≤ 2 ^ 61)
    (hw : Hdr → ClsHdrW)
    (Es : ClsStmt Hdr → (QB L → Dig) → Entry (jSig SrcC (List UInt8) (JInSeg Vi p) OutSeg Blk WideClaims JointProof))
    (Rs : ClsStmt Hdr → (QB L → Dig) → RunSteps (jSig SrcC (List UInt8) (JInSeg Vi p) OutSeg Blk WideClaims JointProof))
    (Is : ClsStmt Hdr → (QB L → Dig) → StageSteps (jSig SrcC (List UInt8) (JInSeg Vi p) OutSeg Blk WideClaims JointProof))
    (Rt : ∀ s, JRt key domain L (Es s) (Rs s) (Is s)) (hhdr : ∀ s, (Rt s).hdr = clsHdrOf hw s)
    (sd : ClsStmt Hdr → Dig → Dig) (hsd : ∀ s G, (Rt s).stmtD G = sd s)
    (hinC : ∀ s G seg t t' recs pend br, (Is s G).inC seg t = some (t', recs, pend, br) →
      jIncVerify (liftH G) Vi s.inRoot seg.1 t = .ok ((recs, pend), t'))
    (posO : Tr → OC (QB L) Dig Dig) (nP : ℕ) (hPB : ∀ t, (posO t).Bounded nP)
    (hpos : ∀ s G t, (Rs s G).pos t = (posO t).run G)
    (decO : ClsStmt Hdr → List UInt8 → Dig → Dig → OC (QB L) Dig (Option (JInSeg Vi p × Dig × Dig)))
    (nD : ℕ) (hDB : ∀ s r b x, (decO s r b x).Bounded nD)
    (hdi : ∀ s G r b x, (Rs s G).decodeIn r b x = (decO s r b x).run G) (hst : ∀ s G, (Rs s G).state = Tr.state)
    (hcan : ∀ s G r b x y, (Rs s G).decodeIn r b x = some y →
      Block.CoreCanon y.1.1.core ∧ ∀ z ∈ y.1.1.closes, Block.HidingCanon z)
    (hsqs : ∀ n ∈ (jIncPart p).sqs, 0 < n ∧ n ≤ 2 ^ 61) (hsq : (jIncPart p).sq < 2 ^ 64)
    (hlen : 10 + (jIncPart p).len ≤ 2 ^ 21) (hsep : KeySep tag key) (h143 : 143 ≤ L)
    {B : (QB L → Dig) → BlockSteps (jSig SrcC (List UInt8) (JInSeg Vi p) OutSeg Blk WideClaims JointProof)}
    {BT : (QB L → Dig) → ZK60.B6b.BlockTowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig
      (jSig SrcC (List UInt8) (JInSeg Vi p) OutSeg Blk WideClaims JointProof).SrcClaims
      (jSig SrcC (List UInt8) (JInSeg Vi p) OutSeg Blk WideClaims JointProof).TowerProof}
    {JT : (QB L → Dig) → ZK60.B6b.TowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig WideClaims JointProof} {l : ℕ}
    (A : OC (QB L) Dig (ClsStmt Hdr × List (List UInt8))) (qa : ℕ) (hA : A.Bounded qa)
    (q : ℕ) (hq : qa + (1 + (8 + (nP + (nD + (2 + (jIncPart p).len))))) ≤ q) (hq102 : q + 1 ≤ 2 ^ 102) :
    prH (fun G => RunAcc (fun G => Es (A.run G).1 G) (fun G => Rs (A.run G).1 G) B (fun G => Is (A.run G).1 G) BT JT
        l (fun G => (A.run G).2) G
      ∧ ¬ CloseInJ Hdr tag L h64 key domain hs hL (A.run G).1 (A.runLog G).2)
      ≤ jfxEpsFarD q := by
  have hv : (jsoPfI 10 0 p).Valid :=
    jsoPfI_valid 10 0 p (by norm_num) hsqs (by rw [Nat.zero_add]; exact hsq) hlen
  have hTw : (jfaTwA Vi p cx0 domain key hw sd posO decO A).Bounded q :=
    ZK60.OC.Bounded.mono (jfaTwA_bounded Vi p cx0 domain key hw sd posO decO nP nD hPB hDB A qa hA) (by omega)
  have bXE := jfa_xfail_t tag h64 key domain hs hL abRdIn jfaEp (fun o => o.1.inRoot) q hq102 _ hTw
  have bA := jfxKA_t115 U hbij tag L h64 hL64 key domain hs hL 10 0 p hv
    (fun o : ClsStmt Hdr × (List Op × Option (JInSeg Vi p)) => o.2.1) I0.nIn hK hnC q hq102 _ hTw
  have bB := jfxKB_t U hbij tag L h64 hL64 key domain hs hL 10 0 p hv
    (fun o : ClsStmt Hdr × (List Op × Option (JInSeg Vi p)) => o.2.1) I0.nIn q hq102 _ hTw
  refine le_trans (prH_mono ?_) (((prH_or_le _ _).trans (add_le_add bXE ((prH_or_le _ _).trans
    (add_le_add bA bB)))).trans_eq (jfxEpsFarD_split q))
  intro G hG
  exact jfa_far_pt U hU hbij key domain hs hL hL20 hL64 tag h64 Vi Gs p I0 cx0 hRr hIX hfX hw Es Rs Is Rt hhdr sd hsd
    hinC posO hpos decO hdi hst hcan hv hsep h143 A G hG.1 hG.2

end Far

/-! ## Non-vacuity -/

/-- `FarDecJ`'s. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := FarDecJ.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := FarDecJ.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.FarAdJ
