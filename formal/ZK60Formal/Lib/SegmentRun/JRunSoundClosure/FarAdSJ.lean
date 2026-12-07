/-
Profile J v2 (D109), the far case at an ADAPTIVELY CHOSEN statement at the salted leaf, generic in the statement-indexed
record families (the reduction lane's item 2): **`Pr[RunAcc at the prover's statement ∧ ¬ CloseInJS at that statement
and the prover's own log] ≤ FarDecJ.jfxEpsFarD q`**, the twin of `FarAdJ.jfa_far_adapt` at S.

The adaptive twin prover `FarAdJ.jfaTwA` (the prover, then IN-C's deployed replay at the statement it chose) is leaf-free
and reused as is; at S only the events and the IN-C contract change:

* **`jfa_far_ptS`** (pointwise): acceptance at the prover's statement and `¬ CloseInJS` at its own log give the salted
  extraction event `FarTSJ.jfaEvXCS`, or S's kind `OpXCSJ.jfxKAS` or `jfxKBS`, at `jfaTwA`. IN-C's contract is
  `RtIncLJ.RtIncL lrV2` (`jInc_opsR`), its endpoint verifier's numbers `OpXCSJ.RkPcsAtL`; the checked salted extraction
  outside the event is `EvXCSJ.jfx_xokCS` (no unchecked twin needed, `AliveSJ`); the own-log step is
  `OwnLogSJ.own_closeInJS`; the cover is `OpXCSJ.jfx_far_coverS`.
* **`jfa_far_adaptS`**: the bound `jfxEpsFarD q` (`FarTSJ.jfa_xfailS_t`, `jfxKAS_t115`, `jfxKBS_t`), for a `qa`-query
  prover and `q ≥ qa + 1 + 8 + nP + nD + 2 + |IN-C|`: v1's deployed constant.

Named premises (none carries a conclusion): `FarAdJ.jfa_far_adapt`'s, with `I0 : RtIncL lrV2 …`,
`hIX : RkPcsAtL U tag lrV2 ogEp I0.pX` (at S: `OpXCSJ.shdP_IinR_pX`) and the salted leaf's fit `32 + 8·6 ≤ L` in place of
`8 · rows ≤ L`.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `FarTSJ`'s (the three tight bounds at `q = 2^64` sum below `1`; the crude
first-kind charge is strictly larger); this file proves no new probability bound beyond `FarTSJ`'s (it composes them at
one prover).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FarAdJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FarTSJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.OwnLogSJ
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.FarAdSJ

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
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDecJ (jfxEpsFarD jfxEpsFarD_split)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarAdJ (jfaTwA jfaTwA_bounded jfaTwA_run jfaTwA_log jfaEp jfaInOps)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarTSJ (jfaEvXCS jfa_xfailS_t jfa_not_fixS jfxKAS_t115 jfxKBS_t)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OpXCSJ (RkPcsAtL jfxKAS jfxKBS jfx_far_coverS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.EvXCSJ (JfxEvXCS jfx_xokCS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RtIncLJ (RtIncL jInc_opsR)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OwnLogSJ (own_closeInJS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SaltEpxJ (CloseInJS)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Pfx (jcPreR jcLg4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.EvJointA (advF advF_run)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VLogF (runLog_bindRet)
open ZK60.HonestShield (KeySep)
open ZK60.Circuit (gP GF)
open scoped ENNReal

section Far

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] {L : ℕ}
variable {SrcC OutSeg Blk WideClaims JointProof : Type} {Hdr : Type}

/-- **THE FAR CASE'S POINTWISE COVER AT AN ADAPTIVE STATEMENT.** -/
theorem jfa_far_ptS (U : K) (hU : U ^ 2 = algebraMap GF K 7)
    (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L) (hL20 : 2 ^ 20 ≤ L)
    (hL64 : L < 2 ^ 64) (tag : MTag) (h64 : 64 ≤ L)
    (Vi : IncV) (Gs : StageGeom) (p : RtPart) (I0 : RtIncL lrV2 L (fun _ : Unit => Vi) (fun _ => Gs) p) (cx0 : IncCtx)
    (hRr : I0.pX.rows = 6) (hIX : RkPcsAtL U tag lrV2 ogEp I0.pX) (hr6 : 32 + 8 * 6 ≤ L)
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
    (hnc : ¬ CloseInJS Hdr tag L h64 hr6 key domain hs hL (A.run G).1 (A.runLog G).2) :
    jfaEvXCS tag L 6 h64 hr6 key domain hs hL abRdIn jfaEp (fun o => o.1.inRoot)
        (jfaTwA Vi p cx0 domain key hw sd posO decO A) G
      ∨ (jfxKAS U hbij tag L h64 hL64 key domain hs hL hr6 10 0 p hv
          (fun o : ClsStmt Hdr × (List Op × Option (JInSeg Vi p)) => o.2.1) I0.nIn).Ev
          (jfaTwA Vi p cx0 domain key hw sd posO decO A) G
      ∨ (jfxKBS U hbij tag L h64 hL64 key domain hs hL hr6 10 0 p hv
          (fun o : ClsStmt Hdr × (List Op × Option (JInSeg Vi p)) => o.2.1) I0.nIn).Ev
          (jfaTwA Vi p cx0 domain key hw sd posO decO A) G := by
  obtain ⟨T⟩ := ZK60.J.accept_trace _ _ _ _ _ _ _ _ hacc
  by_cases hXE : jfaEvXCS tag L 6 h64 hr6 key domain hs hL abRdIn jfaEp (fun o => o.1.inRoot)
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
  obtain ⟨-, hpok⟩ := jInc_opsR lrV2 (liftH G) Vi L hL20 p Gs I0 cx0 (A.run G).1.inRoot T.inSeg.1 _ _ _ _ T.inSeg.2 hacc0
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
  -- the checked salted extraction outside the event
  have hX' : ¬ JfxEvXCS tag L 6 h64 hr6 key domain hs hL abRdIn (A.run G).1.inRoot jfaEp
      (jfaTwA Vi p cx0 domain key hw sd posO decO A) G := by
    have h := jfa_not_fixS tag L 6 h64 hr6 key domain hs hL abRdIn jfaEp (fun o => o.1.inRoot) _ G hXE
    rw [hroot] at h
    exact h
  have hxC := jfx_xokCS tag L 6 h64 hr6 key domain hs hL abRdIn (A.run G).1.inRoot jfaEp
    (jfaTwA Vi p cx0 domain key hw sd posO decO A) G (rkAt ogEp 6 1) (by norm_num [rkAt, ogEp]) hX'
    (by norm_num [rkAt, ogEp]) (by norm_num [rkAt, ogEp]) _ habsX
  rw [hep] at hxC
  -- not close at the twin's log
  have hnc' : ¬ CloseInJS Hdr tag L h64 hr6 key domain hs hL (A.run G).1
      ((jfaTwA Vi p cx0 domain key hw sd posO decO A).runLog G).2 := by
    obtain ⟨Rx, hRx⟩ := jfaTwA_log Vi p cx0 domain key hw sd posO decO A G Tr.state (fun _ => zeroDig)
    intro hc
    refine hnc ?_
    have h := (own_closeInJS tag h64 key domain hs hL hsep h143 hr6 hw (A.run G).1 (sd (A.run G).1) Tr.state
      (fun _ => zeroDig) (fun _ _ _ => (none : Option (JInSeg Vi p × Dig × Dig))) (advF A) G _ Rx hRx).mp hc
    unfold advF at h
    rw [runLog_bindRet] at h
    exact h
  have hcn := hcan (A.run G).1 G _ _ _ _ T.hdecIn
  exact jfx_far_coverS U hU hbij tag L h64 hL64 key domain hs hL Vi Gs p I0 hIX hRr hr6 cx0 (A.run G).1 10 0 hv
    (fun o : ClsStmt Hdr × (List Op × Option (JInSeg Vi p)) => o.2.1) _ G _ T.inSeg.1 [] hops hg T.inRecs T.pending
    T.tr1 hacc0 T.inSeg.2 hcn.1 hcn.2 habsX hxC hnc'

/-- **THE FAR CASE AT AN ADAPTIVELY CHOSEN STATEMENT, AT THE PROVER'S OWN LOG**: at most `jfxEpsFarD q` for a
`qa`-query prover and `q ≥ qa + 1 + 8 + nP + nD + 2 + |IN-C|`. -/
theorem jfa_far_adaptS (U : K) (hU : U ^ 2 = algebraMap GF K 7) (hK : Fintype.card K = gP ^ 2)
    (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L) (hL20 : 2 ^ 20 ≤ L)
    (hL64 : L < 2 ^ 64) (tag : MTag) (h64 : 64 ≤ L)
    (Vi : IncV) (Gs : StageGeom) (p : RtPart) (I0 : RtIncL lrV2 L (fun _ : Unit => Vi) (fun _ => Gs) p) (cx0 : IncCtx)
    (hRr : I0.pX.rows = 6) (hIX : RkPcsAtL U tag lrV2 ogEp I0.pX) (hr6 : 32 + 8 * 6 ≤ L) (hnC : I0.nIn + 6 ≤ 2 ^ 61)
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
      ∧ ¬ CloseInJS Hdr tag L h64 hr6 key domain hs hL (A.run G).1 (A.runLog G).2)
      ≤ jfxEpsFarD q := by
  have hv : (jsoPfI 10 0 p).Valid :=
    jsoPfI_valid 10 0 p (by norm_num) hsqs (by rw [Nat.zero_add]; exact hsq) hlen
  have hTw : (jfaTwA Vi p cx0 domain key hw sd posO decO A).Bounded q :=
    ZK60.OC.Bounded.mono (jfaTwA_bounded Vi p cx0 domain key hw sd posO decO nP nD hPB hDB A qa hA) (by omega)
  have bXE := jfa_xfailS_t tag L 6 h64 hr6 key domain hs hL abRdIn jfaEp (fun o => o.1.inRoot) q hq102 _ hTw
  have bA := jfxKAS_t115 U hbij tag L h64 hL64 key domain hs hL hr6 10 0 p hv
    (fun o : ClsStmt Hdr × (List Op × Option (JInSeg Vi p)) => o.2.1) I0.nIn hK hnC q hq102 _ hTw
  have bB := jfxKBS_t U hbij tag L h64 hL64 key domain hs hL hr6 10 0 p hv
    (fun o : ClsStmt Hdr × (List Op × Option (JInSeg Vi p)) => o.2.1) I0.nIn q hq102 _ hTw
  refine le_trans (prH_mono ?_) (((prH_or_le _ _).trans (add_le_add bXE ((prH_or_le _ _).trans
    (add_le_add bA bB)))).trans_eq (jfxEpsFarD_split q))
  intro G hG
  exact jfa_far_ptS U hU hbij key domain hs hL hL20 hL64 tag h64 Vi Gs p I0 cx0 hRr hIX hr6 hw Es Rs Is Rt hhdr sd hsd
    hinC posO hpos decO hdi hst hcan hv hsep h143 A G hG.1 hG.2

end Far

/-! ## Non-vacuity -/

/-- `FarTSJ`'s. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := FarTSJ.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := FarTSJ.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.FarAdSJ
