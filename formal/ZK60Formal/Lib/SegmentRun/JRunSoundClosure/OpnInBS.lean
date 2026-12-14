/-
Profile J v2 (D109), D105's own-query route (3), step (c), item 1 piece 4 (`OpnIS`) part (C): **IN-C's opening event at
the window prover is rare** (`OpnIS.JcsOpenBndInG` at S's objects read at each oracle's statement, the bound
`SWTruS.xinSdS_bound` takes as `hopen`; the S twin of `StageOpen.BndI.jso_bndI` at the window prover).

The window prover `(SWInCS.ApSS …).bind (ret ∘ f)` runs the adversary, then `vOCS`, an `inPreD` at the same prefix as
S's IN-C replay `RepTwI.sInRepS`; on an accepted run its log is the replay's log followed by more queries
(`SBX.inPreD_split`, `SBX.vOCS_eqD`), and the replay's log absorbs every absorb of IN-C's profile transcript
(`OpnICg.inPreD_absIn`). So the two logs cut alike at that transcript and at every opening root:

* §1 `rcPcsAtR_stage` (one-sided: the rule-`lr` record's own fields), `rcIncAtR_pA_stage`, `rcIncAtR_pH_stage`,
  **`shdP_IinR_pA`**, **`shdP_IinR_pH`** (S's IN-C `A`, `H` at the stage geometry);
* §2 `decS_trace`, `pre0T_S`, `RPS` / `RXS` (the IN-C replay at the prover's statement, without / with its segment),
  **`logS_ext`** (on an accepted run: the window prover's log extends the replay's, the replay's log absorbs IN-C's
  transcript, the replay outputs the run's prefix and block `0`'s stage absorbs);
* §3 S's kinds data `DIS` and **`DIS_valid`**, the kinds `KBS`, `KMS`, `KAS`, the events `XAS`, `XHS`, `XMS`, `XXS`
  (`OpnXS.XOpS` at the replay with its segment) and `KEvS` (`BndTwS.bndInS`'s event); **`opnIC_mem`** (the opening
  event lies in those seven: the cover `OpnCvS.jso_coverIS` and the good case `OpnClS.jso_clmIS` at the window
  prover, the extraction facts moved from the replay's log by `OpnICg.rhXOkS_app` & co, the kinds' facts moved to the
  replay by `OpnICg.kr_dm_cutEq` / `kr_al_cutEq`); **`epsInS`**, **`jcsOpenBndInS`**: `Pr ≤ epsInS … qa` = four
  `u126 (qa + qRIS) 2` terms and three `bndB K qa qRIS 2` terms (`FixNXS3`'s IN-C accounting).

Named inputs, none a conclusion: the public facts `hL20`, `hL64`, `hs`, `hL`, `hhf`, `hK`, `hv` (IN-C's profile is
valid: `jsoPfI_valid` from `FinASJ`'s `hsqs`, `hsq`, `hlen`), `hp` (`JHdrPinS`), the decoder's canonicity `hcan`
(`FinalCSJ3`'s), the window system's `hopsA` (as in `SWInCS.hcInSd_S`), the adversary's budget `hA`, `hq`. Every "at
S" object is S's: `cxS`, `epSS`, `icsDS`, `viDS`, `pDS`, `decOS`, `sInRepS`, `vOCS`; no v1 record meets a rule-`lr`
one in a defeq check. The constant does not move (`FixNXS3.fixNX3_le`).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): each extraction term is below `1` at `q = 2^64`; at S's deployed
configuration the contract's row counts are `41`, `76`, the mask part `4`, and `A` has the stage geometry; failure
control: a one-absorb trace that the empty log does not absorb breaks `AbsIn`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.OpnICg
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWTruS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.OpnCvS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.OpnClS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FarAdSJ
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.OpnInBS

open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound ZK60.ProtocolClassify
open ZK60.Exec.StageV (IncV IncPub IncGeo StageGeom IncCtx incHeadDraws StageSeg)
open ZK60.Circuit (GF gP)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.ProfI
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec
open ZK60.Lib.SegmentRun.JRunSoundClosure.RtIncLJ
open ZK60.Lib.SegmentRun.JRunSoundClosure.OpXCSJ (RkPcsAtL shdP_IinR_pX)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (viDS pDS icsDS)
open scoped ENNReal

/-! ## 1. S's IN-C openings `A` and `H` at the stage geometry -/

section Geo

variable {K : Type} [Field K] [Algebra GF K] (U : K) (tag : MTag)

/-- **The rule-`lr` opening verifier at the stage geometry meets `RkPcsAtL ogStage`** (one-sided: `rcPcsAt_stage`'s
proof read on `rcPcsAtR`'s own fields, no v1 record involved). -/
theorem rcPcsAtR_stage {ι : Type} (lr : LeafRule)
    (V : ι → (HIn → Dig) → Dig → List Block.ZClaim → Block.OpeningZk → Tr → Except String Tr) (logN rows : ℕ)
    (hV : ∀ (i : ι) (H : HIn → Dig) (root : Dig) (cl : List Block.ZClaim) (o : Block.OpeningZk) (t : Tr),
      V i H root cl o t = ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec.pcsAtR lr tag logN 2 256 H root rows cl o t)
    (hq : 0 < 256) (h15 : 2 ^ logN + 256 ≤ 2 ^ 15) (hl : logN = 12) :
    RkPcsAtL U tag lr ogStage (ZK60.Lib.SegmentRun.JRunSoundClosure.PcsOkLJ.rcPcsAtR lr V tag logN 2 256 rows hV hq h15) := by
  subst hl
  exact
    { hQ := rfl
      hN := by
        show 2 ^ 12 * 2 ^ 2 = 2 ^ 14
        norm_num
      hlc := rfl
      hlc' := rfl
      hpt := rfl
      hspec := by
        show ColEncSpec U (RWL (K := K) 12) 256 (cosetPt (rootFp 14)) (colEncLag (rootFp 12) (2 ^ 12) 256)
        rw [RWL_of_le 12 (by norm_num)]
        exact colEncLag_spec U (Nat.two_pow_pos 12) (by norm_num) (pow_dvd_pow 2 (by norm_num : 12 ≤ 14)) rfl
          (by norm_num) _ _ (rootFp_isPrimitiveRoot (by norm_num)) (rootFp_isPrimitiveRoot (by norm_num))
      htag := rfl }

/-- **S's IN-C `A` verifier has the stage geometry** (`rcIncAtR`'s `A` is `rcPcsAtR` at `pub.lt = 12`). -/
theorem rcIncAtR_pA_stage {Hdr : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (lf : LeafRule) (pub : IncPub) (geo : IncGeo)
    (blk ed : Block.Dim) (elr eq total : ℕ) (hq : 0 < 256) (heq : 0 < eq) (h15 : 2 ^ pub.lt + 256 ≤ 2 ^ 15)
    (he15 : 2 ^ pub.epLogN + eq ≤ 2 ^ 15) (hlt : pub.lt = 12) :
    RkPcsAtL U tag lf ogStage (rcIncAtR (Hdr := Hdr) lf Lq hL20 tag pub geo blk ed 2 elr 256 eq total hq heq h15 he15).pA :=
  rcPcsAtR_stage U tag lf _ _ _ (fun _ _ _ _ _ _ => rfl) hq h15 hlt

/-- **S's IN-C `H` verifier has the stage geometry.** -/
theorem rcIncAtR_pH_stage {Hdr : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (lf : LeafRule) (pub : IncPub) (geo : IncGeo)
    (blk ed : Block.Dim) (elr eq total : ℕ) (hq : 0 < 256) (heq : 0 < eq) (h15 : 2 ^ pub.lt + 256 ≤ 2 ^ 15)
    (he15 : 2 ^ pub.epLogN + eq ≤ 2 ^ 15) (hlt : pub.lt = 12) :
    RkPcsAtL U tag lf ogStage (rcIncAtR (Hdr := Hdr) lf Lq hL20 tag pub geo blk ed 2 elr 256 eq total hq heq h15 he15).pH :=
  rcPcsAtR_stage U tag lf _ _ _ (fun _ _ _ _ _ _ => rfl) hq h15 hlt

/-- **At S's IN-C contract** (`shdP_IinR`): `A`. -/
theorem shdP_IinR_pA {Hdr : Type} (lf : LeafRule) (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (Rp : ClassifyRunPublicP shieldS0) (embDigest : Dig) (embFold : List Fp2 → List Fp2) (bInRow : ℕ) :
    RkPcsAtL U tag lf ogStage (shdP_IinR (Hdr := Hdr) lf Lq hL20 tag Rp embDigest embFold bInRow).pA :=
  rcIncAtR_pA_stage (Hdr := Hdr) U tag Lq hL20 lf (shdP_incPub Rp embDigest embFold) (shdP_incGeo bInRow) shdP_stgDim
    shdP_epDim 3 256 28 (by norm_num) (by norm_num) (by show 2 ^ 12 + 256 ≤ 2 ^ 15; norm_num)
    (by show 2 ^ 8 + 256 ≤ 2 ^ 15; norm_num) rfl

/-- **At S's IN-C contract** (`shdP_IinR`): `H`. -/
theorem shdP_IinR_pH {Hdr : Type} (lf : LeafRule) (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (Rp : ClassifyRunPublicP shieldS0) (embDigest : Dig) (embFold : List Fp2 → List Fp2) (bInRow : ℕ) :
    RkPcsAtL U tag lf ogStage (shdP_IinR (Hdr := Hdr) lf Lq hL20 tag Rp embDigest embFold bInRow).pH :=
  rcIncAtR_pH_stage (Hdr := Hdr) U tag Lq hL20 lf (shdP_incPub Rp embDigest embFold) (shdP_incGeo bInRow) shdP_stgDim
    shdP_epDim 3 256 28 (by norm_num) (by norm_num) (by show 2 ^ 12 + 256 ≤ 2 ^ 15; norm_num)
    (by show 2 ^ 8 + 256 ≤ 2 ^ 15; norm_num) rfl

end Geo

/-! ## 2. The window prover's log extends the IN-C replay's, which absorbs IN-C's trace -/

section Log

open ZK60.Lib.SegmentRun.JRunSoundClosure.SBX (inPreD inPreD_split vOCS_eqD)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHBr (vOCS OutS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RepTwI (sInRepS stgInS okS_of_acc)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OpnXS (sInRepXS sInRepXS_trace bindX_log)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BndTwS (atStmt)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (decOS iRL_decodeIn iRL_pos iRL_state)
open ZK60.Lib.SegmentRun.JRunSoundClosure.PosOC (posOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VInJ (inOpsJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinASJ (sES sRS sBS sIS sBTS sJTS aF aSg)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AdaptDeployedJ (aProj)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinalSJ (AdvS sOfA)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWInCS (RtSS RtSS_hdr ApSS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWTr (bindPreT pre0T jInHead_opsT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VLogF (runLog_bindRet)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OpnICg (AbsIn absIn_mono inPreD_absIn)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (lrV2OC)
open ZK60.Exec.StageV (StageSeg)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.B6b.TowerExec (BlockSrc)

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (R : ClassifyRunPublicP shieldS0)
  (cfg : JDeployedConfigS Hdr PB Θ R)
  (hhf : ∀ s : ClsStmt Hdr, 64 + ((cfg.hw s.hdr).shape.length + (cfg.hw s.hdr).params.length
    + (cfg.hw s.hdr).chunk.length + 84) ≤ Lq)
  (hs : decodeLink (startMsg cfg.domain) = none) (hL : (startMsg cfg.domain).length ≤ Lq)

/-- The run trace at the families read at the prover's statement. -/
abbrev TrIS (s0 : ClsStmt Hdr) (A : AdvS Hdr Lq) (G : QB Lq → Dig) : Type :=
  ZK60.J.RunTrace (sES (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G) G)
    (sRS cfg (icsDS hL20 cfg) (sOfA Lq s0 A G) G) (sBS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G) G)
    (sIS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G) G)
    (sBTS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G) G)
    (sJTS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G) G) blocks (aSg (aProj s0 A) G)

include hhf in
/-- **The decode at the trace is the pass's decoder's run** at the header's transcript. -/
theorem decS_trace (s0 : ClsStmt Hdr) (A : AdvS Hdr Lq) (G : QB Lq → Dig) (T : TrIS Lq hL20 R cfg s0 A G) :
    T.tr0 = runOps (liftH G) (Tr.newKeyed (liftH G) cfg.domain cfg.key) (clsHdrOf cfg.hw (sOfA Lq s0 A G))
      ∧ (decOS Lq cfg (sOfA Lq s0 A G) T.raw0
          (Tr.state (runOps (liftH G) (Tr.newKeyed (liftH G) cfg.domain cfg.key) (clsHdrOf cfg.hw (sOfA Lq s0 A G))))
          ((posOC (runOps (liftH G) (Tr.newKeyed (liftH G) cfg.domain cfg.key)
            (clsHdrOf cfg.hw (sOfA Lq s0 A G)))).run G)).run G = some (T.inSeg, T.root, T.end0) := by
  have htr0 : T.tr0 = runOps (liftH G) (Tr.newKeyed (liftH G) cfg.domain cfg.key) (clsHdrOf cfg.hw (sOfA Lq s0 A G)) :=
    (RtSS Lq hL20 R cfg hhf (sOfA Lq s0 A G)).hstart G T.tr0 T.htr0
  refine ⟨htr0, ?_⟩
  have e1 := iRL_decodeIn lrV2OC (cfg.pubAt (sOfA Lq s0 A G)) (icsDS hL20 cfg (sOfA Lq s0 A G)) G T.raw0
    (Tr.state T.tr0) ((posOC T.tr0).run G)
  have e2 := iRL_pos (cfg.pubAt (sOfA Lq s0 A G)) (icsDS hL20 cfg (sOfA Lq s0 A G)) G T.tr0
  have h := T.hdecIn
  rw [← htr0]
  exact (e1.symm.trans (by rw [← e2]; exact h))

include hhf in
/-- **The bind prefix and IN-C's operations at the trace are the pass's**: `pre0T` at S's schedule is the header, the
`bind_root` absorbs at the header transcript's state and the decoded root, and IN-C's operations. -/
theorem pre0T_S (s0 : ClsStmt Hdr) (A : AdvS Hdr Lq) (G : QB Lq → Dig) (T : TrIS Lq hL20 R cfg s0 A G) :
    pre0T (RtSS Lq hL20 R cfg hhf (sOfA Lq s0 A G)) T
      = clsHdrOf cfg.hw (sOfA Lq s0 A G) ++ (jBindOps ((cfg.pubAt (sOfA Lq s0 A G)).stmtDigest
          (Tr.state (runOps (liftH G) (Tr.newKeyed (liftH G) cfg.domain cfg.key) (clsHdrOf cfg.hw (sOfA Lq s0 A G)))))
          T.root ++ inOpsJ (viDS cfg) (pDS cfg) rcCx0 T.inSeg) := by
  rw [← (decS_trace Lq hL20 R cfg hhf s0 A G T).1]
  show (clsHdrOf cfg.hw (sOfA Lq s0 A G) ++ _) ++ _ = _
  rw [List.append_assoc]
  rfl

/-- The IN-C replay at the prover's statement (`BndTwS.bndInS`'s stage prover). -/
noncomputable abbrev RPS (s0 : ClsStmt Hdr) (A : AdvS Hdr Lq) : OC (QB Lq) Dig (List Op) :=
  (aProj s0 A).bind (atStmt (sInRepS Lq cfg))

/-- The IN-C replay with its segment and statement in the output (`OpnXS.sInRepXS`). -/
noncomputable abbrev RXS (s0 : ClsStmt Hdr) (A : AdvS Hdr Lq) :
    OC (QB Lq) Dig (List Op × Option (JInSeg (viDS cfg) (pDS cfg)) × ClsStmt Hdr) :=
  (aProj s0 A).bind (atStmt (sInRepXS Lq cfg))

include hhf in
/-- **ON AN ACCEPTED RUN, THE WINDOW PROVER'S LOG EXTENDS THE IN-C REPLAY'S, WHICH ABSORBS IN-C'S TRACE**, and the
replay outputs the run's prefix before block `0` followed by block `0`'s stage absorbs. -/
theorem logS_ext (hL64 : Lq < 2 ^ 64) (sJ0 : ClsStmt Hdr)
    (decOut : ClsStmt Hdr → List UInt8 → Dig → Dig →
      OC (QB Lq) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
    (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut) (s0 : ClsStmt Hdr) (A : AdvS Hdr Lq) {β' : Type}
    (f : OutS → β') (G : QB Lq → Dig) (T : TrIS Lq hL20 R cfg s0 A G) :
    (∃ X, (((ApSS Lq R cfg sJ0 decOut d0 o0 s0 A).bind (fun a => OC.ret (f a))).runLog G).2
        = ((RPS Lq R cfg s0 A).runLog G).2 ++ X)
      ∧ AbsIn (Block.absOfC (chainEncB cfg.key cfg.domain hs Lq hL))
          (opTrace (liftH G) (Tr.newKeyed (liftH G) cfg.domain cfg.key)
            (pre0T (RtSS Lq hL20 R cfg hhf (sOfA Lq s0 A G)) T)) ((RPS Lq R cfg s0 A).runLog G).2
      ∧ (RPS Lq R cfg s0 A).run G = pre0T (RtSS Lq hL20 R cfg hhf (sOfA Lq s0 A G)) T ++ stgInS cfg (sOfA Lq s0 A G) := by
  have h99 : 99 ≤ Lq := le_trans (by norm_num) hL20
  obtain ⟨htr0, hdec⟩ := decS_trace Lq hL20 R cfg hhf s0 A G T
  have hraw : ((aProj s0 A).run G).2[0]? = some T.raw0 := T.hraw0
  obtain ⟨C, x, -, hsp⟩ := inPreD_split cfg.key cfg.domain hs hL h99 (clsHdrOf cfg.hw (sOfA Lq s0 A G))
    (inOpsJ (viDS cfg) (pDS cfg) rcCx0) (jIncPart (pDS cfg)).len (cfg.pubAt (sOfA Lq s0 A G)).stmtDigest Tr.state
    posOC (decOS Lq cfg (sOfA Lq s0 A G)) ((aProj s0 A).run G).2 G T.raw0 hraw _ hdec
  obtain ⟨dV, cV, hV⟩ := vOCS_eqD Lq cfg sJ0 decOut d0 o0 ((aProj s0 A).run G)
  have hR := hsp _ ([] : List Op) (fun _ _ x => .ret (x.2 ++ stgInS cfg (sOfA Lq s0 A G)))
  have hW := hsp _ dV cV
  have eR : atStmt (sInRepS Lq cfg) ((aProj s0 A).run G) = inPreD cfg.domain cfg.key
      (clsHdrOf cfg.hw (sOfA Lq s0 A G)) (inOpsJ (viDS cfg) (pDS cfg) rcCx0) (jIncPart (pDS cfg)).len
      (cfg.pubAt (sOfA Lq s0 A G)).stmtDigest Tr.state posOC (decOS Lq cfg (sOfA Lq s0 A G)) ((aProj s0 A).run G).2
      ([] : List Op) (fun _ _ x => .ret (x.2 ++ stgInS cfg (sOfA Lq s0 A G))) := rfl
  have hsO : ((aProj s0 A).run G).1 = sOfA Lq s0 A G := rfl
  have hRlog : ((RPS Lq R cfg s0 A).runLog G).2 = ((aProj s0 A).runLog G).2 ++ C := by
    rw [OC.runLog_bind, eR, hR.1]
    simp [OC.runLog]
  -- the replay's prefix facts on the decoded segment
  have hfI := (RtSS Lq hL20 R cfg hhf (sOfA Lq s0 A G)).hin G T.inSeg _ T.tr1 T.inRecs T.pending none T.hinC
  refine ⟨⟨((cV (runOps (liftH G) (Tr.newKeyed (liftH G) cfg.domain cfg.key) (clsHdrOf cfg.hw (sOfA Lq s0 A G)))
      (T.inSeg, T.root, T.end0) x).runLog G).2, ?_⟩, ?_, ?_⟩
  · rw [runLog_bindRet, OC.runLog_bind, hV, hsO, hW.1, hRlog, List.append_assoc]
  · rw [hRlog, pre0T_S Lq hL20 R cfg hhf s0 A G T]
    have hab := inPreD_absIn cfg.domain cfg.key (clsHdrOf cfg.hw (sOfA Lq s0 A G)) (inOpsJ (viDS cfg) (pDS cfg) rcCx0)
      (jIncPart (pDS cfg)).len (cfg.pubAt (sOfA Lq s0 A G)).stmtDigest Tr.state posOC (decOS Lq cfg (sOfA Lq s0 A G))
      hs hL hL64 ((aProj s0 A).run G).2 ([] : List Op) (fun _ _ x => .ret (x.2 ++ stgInS cfg (sOfA Lq s0 A G))) G
      T.raw0 hraw _ hdec (RtSS Lq hL20 R cfg hhf (sOfA Lq s0 A G)).hhdrFit ?_ hfI.2.1
    · rw [hR.1] at hab
      refine absIn_mono _ _ _ _ (fun e he => ?_) hab
      simp only [OC.runLog, List.append_nil] at he
      exact List.mem_append_right _ he
    · intro op hop
      rcases List.mem_append.mp hop with h | h
      · exact ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.RunRd.jcsr_bind_fit _ _ hL20 op h
      · exact hfI.2.2 op h
  · rw [OC.run_bind, eR, ZK60.Lib.SegmentRun.JRunSoundClosure.OpnICg.inPreD_runE _ _ _ _ _ _ _ _ _ _ _ _ G T.raw0 hraw _ hdec,
      pre0T_S Lq hL20 R cfg hhf s0 A G T]
    simp [OC.run, List.append_assoc]

end Log

/-! ## 3. IN-C's opening event at the window prover lies in seven events -/

section Bnd

open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHBr (OutS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RepTwI (sInRepS stgInS okS_of_acc)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OpnXS (XOpS xOpS_u126 xokS_AH xokS_M xokS_X sInRepXS sInRepXS_trace
  sInRepXS_bounded bindX_log RhXOkS RhXMOkS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BndTwS (atStmt qRIS bndInS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FDoomK (bndB)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (decOS JHdrPinS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinASJ (sES sRS sBS sIS sBTS sJTS aF aSg)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AdaptDeployedJ (aProj aProj_bounded)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinalSJ (AdvS sOfA ClA)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWInCS (RtSS RtSS_hdr ApSS epSS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWTr (bindPreT pre0T jInHead_opsT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWExt (cxS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWOpen (JcsOpenInOkG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OpnIS (jcsOpenEvInG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OpnDS (jsoDIS jso_DIS_valid)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OpnCvS (jso_coverIS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OpnClS (jso_clmIS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OpnIcS (jso_inc_opAS jso_inc_opHS jso_inc_MS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.ClmI (jso_posI)
open ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.BndI (jso_hdr_abs1)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OpnICg (AbsIn cutEq_of_absIn kr_dm_cutEq kr_al_cutEq rhXOkS_app
  rhXMOkS_app rhXOkCS_app)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS le64_of_le20S shdP_hrS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AliveSJ (RhXOkCS)
open ZK60.Exec.StageV (StageSeg)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JPrivacy.InstalledReceiptLaw (JFrames)
open ZK60.B6b.TowerExec (BlockSrc)

/-- The decoded segment's `A` root. -/
def rtA {Vi : IncV} {p : RtPart} {S : Type} (o : List Op × Option (JInSeg Vi p) × S) : Option Dig :=
  o.2.1.map fun x => x.1.core.aRoot
/-- The decoded segment's `A` columns. -/
def clA {Vi : IncV} {p : RtPart} {S : Type} (o : List Op × Option (JInSeg Vi p) × S) : List Block.Column :=
  (o.2.1.map fun x => x.1.core.aOpen.columns).getD []
/-- The decoded segment's `H` root. -/
def rtH {Vi : IncV} {p : RtPart} {S : Type} (o : List Op × Option (JInSeg Vi p) × S) : Option Dig :=
  o.2.1.map fun x => x.1.core.hRoot
/-- The decoded segment's `H` columns. -/
def clH {Vi : IncV} {p : RtPart} {S : Type} (o : List Op × Option (JInSeg Vi p) × S) : List Block.Column :=
  (o.2.1.map fun x => x.1.core.hOpen.columns).getD []
/-- The decoded segment's mask root. -/
def rtM {Vi : IncV} {p : RtPart} {S : Type} (o : List Op × Option (JInSeg Vi p) × S) : Option Dig :=
  o.2.1.map fun x => x.1.core.maskRoot
/-- The decoded segment's mask columns. -/
def clM {Vi : IncV} {p : RtPart} {S : Type} (o : List Op × Option (JInSeg Vi p) × S) : List Block.Column :=
  (o.2.1.map fun x => x.1.core.maskOpen.columns).getD []
/-- The statement's input root (the endpoint's root). -/
def rtX {Vi : IncV} {p : RtPart} {Hdr : Type} (o : List Op × Option (JInSeg Vi p) × ClsStmt Hdr) : Option Dig :=
  some o.2.2.inRoot
/-- The decoded segment's endpoint columns. -/
def clX {Vi : IncV} {p : RtPart} {S : Type} (o : List Op × Option (JInSeg Vi p) × S) : List Block.Column :=
  (o.2.1.map fun x => (x.1.closes.headD ZK60.Exec.StageV.IncV.ozk0).columns).getD []

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (R : ClassifyRunPublicP shieldS0)
  (cfg : JDeployedConfigS Hdr PB Θ R)
  (hhf : ∀ s : ClsStmt Hdr, 64 + ((cfg.hw s.hdr).shape.length + (cfg.hw s.hdr).params.length
    + (cfg.hw s.hdr).chunk.length + 84) ≤ Lq)
  (hs : decodeLink (startMsg cfg.domain) = none) (hL : (startMsg cfg.domain).length ≤ Lq)
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]

theorem rowsA_S (s : ClsStmt Hdr) : (icsDS hL20 cfg s).pA.rows = 41 :=
  (shdP_incLay_nums cfg.P₀.statement cfg.P₀.embeddingDigest cfg.P₀.embeddingFold).1

theorem rowsH_S (s : ClsStmt Hdr) : (icsDS hL20 cfg s).pH.rows = 76 :=
  (shdP_incLay_nums cfg.P₀.statement cfg.P₀.embeddingDigest cfg.P₀.embeddingFold).2.1

theorem nF_S : (viDS cfg).lay.nFunctionals = 8 :=
  (shdP_incLay_nums cfg.P₀.statement cfg.P₀.embeddingDigest cfg.P₀.embeddingFold).2.2.1

theorem pS_S : (pDS cfg).S = 4 := rfl

theorem hrA_S (s : ClsStmt Hdr) : 32 + 8 * (icsDS hL20 cfg s).pA.rows ≤ Lq := by
  rw [rowsA_S Lq hL20 R cfg s]; exact le_trans (by norm_num) hL20

theorem hrH_S (s : ClsStmt Hdr) : 32 + 8 * (icsDS hL20 cfg s).pH.rows ≤ Lq := by
  rw [rowsH_S Lq hL20 R cfg s]; exact le_trans (by norm_num) hL20

theorem hrX_S (s : ClsStmt Hdr) : 32 + 8 * (icsDS hL20 cfg s).pX.rows ≤ Lq := by
  show 32 + 8 * 6 ≤ Lq; exact le_trans (by norm_num) hL20

include hL20 in
theorem hrM_S : 32 + 8 * (2 * (pDS cfg).S + 4) ≤ Lq := by
  rw [pS_S]; exact le_trans (by norm_num) hL20

/-- **Acceptance at a statement's families is acceptance at the families read at the prover's statement** (the converse
direction of `SWInCS.runAcc_aF`, stated generically so no concrete family meets a whnf). -/
theorem runAcc_aF_of {Hdr' : Type} {L : ℕ} {Sg : ZK60.J.Sig} (fE : ClsStmt Hdr' → (QB L → Dig) → ZK60.J.Entry Sg)
    (fR : ClsStmt Hdr' → (QB L → Dig) → ZK60.J.RunSteps Sg) (fB : ClsStmt Hdr' → (QB L → Dig) → ZK60.J.BlockSteps Sg)
    (fI : ClsStmt Hdr' → (QB L → Dig) → ZK60.J.StageSteps Sg)
    (fBT : ClsStmt Hdr' → (QB L → Dig) → ZK60.B6b.BlockTowerIface Sg.TS Sg.CS Sg.Dig Sg.SrcClaims Sg.TowerProof)
    (fJT : ClsStmt Hdr' → (QB L → Dig) → ZK60.B6b.TowerIface Sg.TS Sg.CS Sg.Dig Sg.WideClaims Sg.JointProof)
    (P : OC (QB L) Dig (ClsStmt Hdr' × JFrames)) (l : ℕ) (segs : (QB L → Dig) → List Sg.Bytes) (G : QB L → Dig)
    (h : RunAcc (fE (P.run G).1) (fR (P.run G).1) (fB (P.run G).1) (fI (P.run G).1) (fBT (P.run G).1) (fJT (P.run G).1)
      l segs G) :
    RunAcc (aF fE P) (aF fR P) (aF fB P) (aF fI P) (aF fBT P) (aF fJT P) l segs G := h

/-- **S's IN-C kinds data** (`OpnDS.jsoDIS` at S's contract read at the fixed statement `sJ0`: every field but the
stage geometry is the same at every statement). -/
noncomputable abbrev DIS (U : K) (sJ0 : ClsStmt Hdr) :=
  jsoDIS U cfg.P₀.stageTag Lq (le64_of_le20S hL20) cfg.key cfg.domain hs hL (viDS cfg) 10 0 (pDS cfg)
    (incHeadDraws (viDS cfg).pub) (viDS cfg).lay.nFunctionals (icsDS hL20 cfg sJ0).pA.rows
    (icsDS hL20 cfg sJ0).pH.rows (icsDS hL20 cfg sJ0).pX.rows (icsDS hL20 cfg sJ0).nA (icsDS hL20 cfg sJ0).nH
    (icsDS hL20 cfg sJ0).nIn (hrX_S Lq hL20 R cfg sJ0)

/-- **It is valid** (`OpnDS.jso_DIS_valid` with S's opening geometries). -/
theorem DIS_valid (U : K) (hK : Fintype.card K = gP ^ 2) (hv : (jsoPfI 10 0 (pDS cfg)).Valid) (sJ0 : ClsStmt Hdr) :
    (DIS Lq hL20 R cfg hs hL U sJ0).Valid (Block.absOfC (chainEncB cfg.key cfg.domain hs Lq hL)) (jsoPfI 10 0 (pDS cfg)) :=
  jso_DIS_valid U cfg.P₀.stageTag Lq (le64_of_le20S hL20) cfg.key cfg.domain hs hL (viDS cfg) (ZK60.Lib.SegmentRun.JRunSoundClosure.SigAd.gIn (cfg.pubAt sJ0)) 10 0
    (pDS cfg) (incHeadDraws (viDS cfg).pub) (viDS cfg).lay.nFunctionals (icsDS hL20 cfg sJ0)
    (shdP_IinR_pA U cfg.P₀.stageTag (Hdr := Unit) lrV2 Lq hL20 cfg.P₀.statement cfg.P₀.embeddingDigest
      cfg.P₀.embeddingFold cfg.P₀.inRow)
    (shdP_IinR_pH U cfg.P₀.stageTag (Hdr := Unit) lrV2 Lq hL20 cfg.P₀.statement cfg.P₀.embeddingDigest
      cfg.P₀.embeddingFold cfg.P₀.inRow)
    (shdP_IinR_pX U cfg.P₀.stageTag (Hdr := Unit) lrV2 Lq hL20 cfg.P₀.statement cfg.P₀.embeddingDigest
      cfg.P₀.embeddingFold cfg.P₀.inRow)
    _ hv hK (by rw [nF_S, pS_S]; norm_num)

/-- **S's IN-C `opB` kind** at an output reader `ops` (`rtKB` at IN-C's one-part profile and S's kinds data). -/
noncomputable abbrev KBS (hL64 : Lq < 2 ^ 64) (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (hK : Fintype.card K = gP ^ 2) (hv : (jsoPfI 10 0 (pDS cfg)).Valid) (sJ0 : ClsStmt Hdr) {α : Type}
    (ops : α → List Op) :=
  rtKB cfg.key cfg.domain hs Lq hL (jsoPfI 10 0 (pDS cfg)) (jsoRdI Lq 10 0 (pDS cfg) ops) hL64 hv U hbij
    (DIS Lq hL20 R cfg hs hL U sJ0) (DIS_valid Lq hL20 R cfg hs hL U hK hv sJ0)

/-- **S's IN-C `M` kind.** -/
noncomputable abbrev KMS (hL64 : Lq < 2 ^ 64) (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (hK : Fintype.card K = gP ^ 2) (hv : (jsoPfI 10 0 (pDS cfg)).Valid) (sJ0 : ClsStmt Hdr) {α : Type}
    (ops : α → List Op) :=
  rtKM cfg.key cfg.domain hs Lq hL (jsoPfI 10 0 (pDS cfg)) (jsoRdI Lq 10 0 (pDS cfg) ops) hL64 hv U hbij
    (DIS Lq hL20 R cfg hs hL U sJ0) (DIS_valid Lq hL20 R cfg hs hL U hK hv sJ0)

/-- **S's IN-C `opA` kind.** -/
noncomputable abbrev KAS (hL64 : Lq < 2 ^ 64) (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (hK : Fintype.card K = gP ^ 2) (hv : (jsoPfI 10 0 (pDS cfg)).Valid) (sJ0 : ClsStmt Hdr) {α : Type}
    (ops : α → List Op) :=
  rtKA cfg.key cfg.domain hs Lq hL (jsoPfI 10 0 (pDS cfg)) (jsoRdI Lq 10 0 (pDS cfg) ops) hL64 hv U hbij
    (DIS Lq hL20 R cfg hs hL U sJ0) (DIS_valid Lq hL20 R cfg hs hL U hK hv sJ0)

/-- A kind's event at the IN-C replay on S's accepted runs (`BndTwS.bndInS`'s event). -/
def KEvS (s0 : ClsStmt Hdr) (A : AdvS Hdr Lq)
    (Kd : KindRun (rtTr cfg.key cfg.domain Lq (jsoPfI 10 0 (pDS cfg)) (jsoRdI Lq 10 0 (pDS cfg) id))) :
    (QB Lq → Dig) → Prop := fun G =>
  RunAcc (aF (sES (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A)) (aF (sRS cfg (icsDS hL20 cfg)) (aProj s0 A))
      (aF (sBS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A))
      (aF (sIS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A))
      (aF (sBTS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A))
      (aF (sJTS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A)) blocks (fun G => ((aProj s0 A).run G).2) G
    ∧ Kd.toFirstKind.Ev (RPS Lq R cfg s0 A) G

/-- `A`'s salted extraction event at the IN-C replay with its segment. -/
def XAS (s0 : ClsStmt Hdr) (A : AdvS Hdr Lq) (sJ0 : ClsStmt Hdr) : (QB Lq → Dig) → Prop :=
  XOpS cfg.P₀.stageTag Lq (icsDS hL20 cfg sJ0).pA.rows (le64_of_le20S hL20) (hrA_S Lq hL20 R cfg sJ0)
    (absD (chainEncB cfg.key cfg.domain hs Lq hL)) rtA clA (RXS Lq R cfg s0 A)

/-- `H`'s salted extraction event. -/
def XHS (s0 : ClsStmt Hdr) (A : AdvS Hdr Lq) (sJ0 : ClsStmt Hdr) : (QB Lq → Dig) → Prop :=
  XOpS cfg.P₀.stageTag Lq (icsDS hL20 cfg sJ0).pH.rows (le64_of_le20S hL20) (hrH_S Lq hL20 R cfg sJ0)
    (absD (chainEncB cfg.key cfg.domain hs Lq hL)) rtH clH (RXS Lq R cfg s0 A)

/-- The mask's salted extraction event. -/
def XMS (s0 : ClsStmt Hdr) (A : AdvS Hdr Lq) : (QB Lq → Dig) → Prop :=
  XOpS cfg.P₀.stageTag Lq (2 * (pDS cfg).S + 4) (le64_of_le20S hL20) (hrM_S Lq hL20 R cfg)
    (absD (chainEncB cfg.key cfg.domain hs Lq hL)) rtM clM (RXS Lq R cfg s0 A)

/-- The input endpoint's salted extraction event. -/
def XXS (s0 : ClsStmt Hdr) (A : AdvS Hdr Lq) (sJ0 : ClsStmt Hdr) : (QB Lq → Dig) → Prop :=
  XOpS cfg.P₀.stageTag Lq (icsDS hL20 cfg sJ0).pX.rows (le64_of_le20S hL20) (hrX_S Lq hL20 R cfg sJ0)
    (absMOf Lq cfg.key cfg.domain hs hL abRdIn) rtX clX (RXS Lq R cfg s0 A)

include hhf in
/-- **IN-C'S OPENING EVENT AT THE WINDOW PROVER LIES IN SEVEN EVENTS**: on every oracle where S's run accepts at the
families read at the prover's statement and IN-C's opening facts at `cxS` and `epSS` fail at the window prover's log
and transcript, one of the four salted extraction events of the IN-C replay with its segment (`A`, `H`, `M`, the
input endpoint) holds, or one of the three opening kinds (`opB`, `M`, `opA`) has its event at the IN-C replay on an
accepted run. -/
theorem opnIC_mem (hL64 : Lq < 2 ^ 64) (U : K) (hU : U ^ 2 = algebraMap GF K 7)
    (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (hK : Fintype.card K = gP ^ 2)
    (hv : (jsoPfI 10 0 (pDS cfg)).Valid) (sJ0 : ClsStmt Hdr)
    (decOut : ClsStmt Hdr → List UInt8 → Dig → Dig →
      OC (QB Lq) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
    (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut) (s0 : ClsStmt Hdr) (A : AdvS Hdr Lq)
    (hcan : ∀ (s : ClsStmt Hdr) (G : QB Lq → Dig) r b x y, (decOS Lq cfg s r b x).run G = some y →
      Block.CoreCanon y.1.1.core ∧ ∀ z ∈ y.1.1.closes, Block.HidingCanon z)
    {β' : Type} (f : OutS → β') (ops : β' → List Op) (G : QB Lq → Dig)
    (hopsA : ∀ (T : TrIS Lq hL20 R cfg s0 A G), ∃ rest : List Op, (∀ op ∈ rest, op.len ≤ Lq) ∧
        ops (((ApSS Lq R cfg sJ0 decOut d0 o0 s0 A).bind (fun a => OC.ret (f a))).run G)
          = pre0T (RtSS Lq hL20 R cfg hhf (sOfA Lq s0 A G)) T ++ rest)
    (hG : jcsOpenEvInG U (cxS cfg.P₀.stageTag Lq (le64_of_le20S hL20)) (epSS Lq hL20 R cfg hs hL U) cfg.key cfg.domain
      hs hL (ClA Lq hL20 R cfg hs hL s0 A) (viDS cfg) ((RtSS Lq hL20 R cfg hhf (sOfA Lq s0 A G)).hdr.length + 4)
      ogStage.lc ogStage.h ogStage.Q ogStage.e 41 (icsDS hL20 cfg sJ0).pH.rows (pDS cfg).S
      (sES (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G)) (sRS cfg (icsDS hL20 cfg) (sOfA Lq s0 A G))
      (sBS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G))
      (sIS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G))
      (sBTS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G))
      (sJTS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G)) blocks (aSg (aProj s0 A))
      ((ApSS Lq R cfg sJ0 decOut d0 o0 s0 A).bind (fun a => OC.ret (f a))) ops G) :
    XAS Lq hL20 R cfg hs hL s0 A sJ0 G ∨ XHS Lq hL20 R cfg hs hL s0 A sJ0 G ∨ XMS Lq hL20 R cfg hs hL s0 A G
      ∨ XXS Lq hL20 R cfg hs hL s0 A sJ0 G
      ∨ KEvS Lq hL20 R cfg s0 A (KBS Lq hL20 R cfg hs hL hL64 U hbij hK hv sJ0 id) G
      ∨ KEvS Lq hL20 R cfg s0 A (KMS Lq hL20 R cfg hs hL hL64 U hbij hK hv sJ0 id) G
      ∨ KEvS Lq hL20 R cfg s0 A (KAS Lq hL20 R cfg hs hL hL64 U hbij hK hv sJ0 id) G := by
  obtain ⟨hacc, -, hnot⟩ := hG
  obtain ⟨T⟩ := ZK60.J.accept_trace _ _ _ _ _ _ _ _ hacc
  -- the window prover's log, the replay's absorbs and output
  obtain ⟨⟨X, hlogW⟩, habsR, hrunR⟩ := logS_ext Lq hL20 R cfg hhf hs hL hL64 sJ0 decOut d0 o0 s0 A f G T
  obtain ⟨rest, -, hopsE⟩ := hopsA T
  have hops : ops (((ApSS Lq R cfg sJ0 decOut d0 o0 s0 A).bind (fun a => OC.ret (f a))).run G)
      = bindPreT (RtSS Lq hL20 R cfg hhf (sOfA Lq s0 A G)) T
        ++ stpsOps (rtPartStps (jIncPart (pDS cfg)) (jIncData (viDS cfg) rcCx0 T.inSeg.1)) ++ rest := hopsE
  -- IN-C's acceptance at the bind prefix, its shape and the profile's goodness
  have hacc0 : jIncVerify (liftH G) (viDS cfg) (sOfA Lq s0 A G).inRoot T.inSeg.1
      (runOps (liftH G) (Tr.newKeyed (liftH G) cfg.domain cfg.key) (bindPreT (RtSS Lq hL20 R cfg hhf (sOfA Lq s0 A G)) T))
      = .ok ((T.inRecs, T.pending), T.tr1) := by
    have h1 := ZK60.Lib.SegmentRun.JRunSoundClosure.WireVerifyH.stagePub_inC (H := liftH G)
      (V := cfg.pubAt (sOfA Lq s0 A G)) T.hinC
    rw [← jInHead_opsT (RtSS Lq hL20 R cfg hhf (sOfA Lq s0 A G)) T]
    exact h1
  have hpok := okS_of_acc Lq cfg (sOfA Lq s0 A G) hL20 (liftH G) T.inSeg _ _ _ _ hacc0
  have hg : RtGood Lq (jsoPfI 10 0 (pDS cfg))
      (bindPreT (RtSS Lq hL20 R cfg hhf (sOfA Lq s0 A G)) T, [jIncData (viDS cfg) rcCx0 T.inSeg.1]) := by
    refine ⟨?_, ?_, ?_, List.Forall₂.cons hpok List.Forall₂.nil⟩
    · show (clsHdrOf cfg.hw (sOfA Lq s0 A G) ++ jBindOps _ _).length = 10
      rw [List.length_append]
      rfl
    · show sqN (clsHdrOf cfg.hw (sOfA Lq s0 A G) ++ jBindOps _ _) = 0
      rw [sqN_append]
      rfl
    · intro op hop
      rcases List.mem_append.mp hop with h | h
      · exact (RtSS Lq hL20 R cfg hhf (sOfA Lq s0 A G)).hhdrFit op h
      · exact ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.RunRd.jcsr_bind_fit _ _ hL20 op h
  have hcn := hcan (sOfA Lq s0 A G) G _ _ _ _ (decS_trace Lq hL20 R cfg hhf s0 A G T).2
  -- the profile's transcript at the window prover and at the replay
  have hτW := jso_rtTr_I Lq 10 0 (pDS cfg) cfg.key cfg.domain ops G
    (((ApSS Lq R cfg sJ0 decOut d0 o0 s0 A).bind (fun a => OC.ret (f a))).run G) _ _ rest hops hg
  have hopsR : (id : List Op → List Op) ((RPS Lq R cfg s0 A).run G)
      = bindPreT (RtSS Lq hL20 R cfg hhf (sOfA Lq s0 A G)) T
        ++ stpsOps (rtPartStps (jIncPart (pDS cfg)) (jIncData (viDS cfg) rcCx0 T.inSeg.1))
        ++ stgInS cfg (sOfA Lq s0 A G) := hrunR
  have hτR := jso_rtTr_I Lq 10 0 (pDS cfg) cfg.key cfg.domain (id : List Op → List Op) G ((RPS Lq R cfg s0 A).run G) _ _
    _ hopsR hg
  -- roots read at the profile's transcript are absorbed in the replay's log
  have hroot : ∀ (n i : ℕ) (r : List UInt8), i < n →
      Block.absAt ((rtTr cfg.key cfg.domain Lq (jsoPfI 10 0 (pDS cfg)) (jsoRdI Lq 10 0 (pDS cfg) ops) G
        (((ApSS Lq R cfg sJ0 decOut d0 o0 s0 A).bind (fun a => OC.ret (f a))).run G)).take n) i = some r →
      ∃ e ∈ ((RPS Lq R cfg s0 A).runLog G).2,
        Block.absOfC (chainEncB cfg.key cfg.domain hs Lq hL) e.1 = some r := by
    intro n i r hi h
    rw [ssh_absAt_take _ _ _ hi, hτW] at h
    exact habsR i r h
  have hpre0 := (icsDS hL20 cfg sJ0).hpre () rcCx0
  obtain ⟨-, hpA, hpH, hpM, hpX, -⟩ := jso_posI 10 0 (pDS cfg) (incHeadDraws (viDS cfg).pub) (by omega)
  -- the replay with its segment outputs the run's segment and statement
  have hout : ((RXS Lq R cfg s0 A).run G).2 = (some T.inSeg, sOfA Lq s0 A G) := by
    rw [OC.run_bind]
    exact sInRepXS_trace Lq cfg hL20 (sOfA Lq s0 A G) cfg.baseEntry G T
  have hlogX : ((RXS Lq R cfg s0 A).runLog G).2 = ((RPS Lq R cfg s0 A).runLog G).2 := bindX_log Lq cfg (aProj s0 A) G
  by_cases hXA : XAS Lq hL20 R cfg hs hL s0 A sJ0 G
  · exact Or.inl hXA
  by_cases hXH : XHS Lq hL20 R cfg hs hL s0 A sJ0 G
  · exact Or.inr (Or.inl hXH)
  by_cases hXM : XMS Lq hL20 R cfg hs hL s0 A G
  · exact Or.inr (Or.inr (Or.inl hXM))
  by_cases hXX : XXS Lq hL20 R cfg hs hL s0 A sJ0 G
  · exact Or.inr (Or.inr (Or.inr (Or.inl hXX)))
  refine Or.inr (Or.inr (Or.inr (Or.inr ?_)))
  -- the four extraction facts at the replay's log, moved to the window prover's
  have hrtA : rtA ((RXS Lq R cfg s0 A).run G) = some T.inSeg.1.core.aRoot := by simp only [rtA, hout, Option.map_some]
  have hclA : clA ((RXS Lq R cfg s0 A).run G) = T.inSeg.1.core.aOpen.columns := by
    simp only [clA, hout, Option.map_some, Option.getD_some]
  have hrtH : rtH ((RXS Lq R cfg s0 A).run G) = some T.inSeg.1.core.hRoot := by simp only [rtH, hout, Option.map_some]
  have hclH : clH ((RXS Lq R cfg s0 A).run G) = T.inSeg.1.core.hOpen.columns := by
    simp only [clH, hout, Option.map_some, Option.getD_some]
  have hrtM : rtM ((RXS Lq R cfg s0 A).run G) = some T.inSeg.1.core.maskRoot := by simp only [rtM, hout, Option.map_some]
  have hclM : clM ((RXS Lq R cfg s0 A).run G) = T.inSeg.1.core.maskOpen.columns := by
    simp only [clM, hout, Option.map_some, Option.getD_some]
  have hrtX : rtX ((RXS Lq R cfg s0 A).run G) = some (sOfA Lq s0 A G).inRoot := by simp only [rtX, hout]
  have hclX : clX ((RXS Lq R cfg s0 A).run G) = (T.inSeg.1.closes.headD ZK60.Exec.StageV.IncV.ozk0).columns := by
    simp only [clX, hout, Option.map_some, Option.getD_some]
  have hIA := shdP_IinR_pA U cfg.P₀.stageTag (Hdr := Unit) lrV2 Lq hL20 cfg.P₀.statement cfg.P₀.embeddingDigest
    cfg.P₀.embeddingFold cfg.P₀.inRow
  have hIH := shdP_IinR_pH U cfg.P₀.stageTag (Hdr := Unit) lrV2 Lq hL20 cfg.P₀.statement cfg.P₀.embeddingDigest
    cfg.P₀.embeddingFold cfg.P₀.inRow
  have hIX := shdP_IinR_pX U cfg.P₀.stageTag (Hdr := Unit) lrV2 Lq hL20 cfg.P₀.statement cfg.P₀.embeddingDigest
    cfg.P₀.embeddingFold cfg.P₀.inRow
  have habA := (jso_inc_opAS U cfg.P₀.stageTag (le64_of_le20S hL20) cfg.key cfg.domain hs hL (viDS cfg)
    (ZK60.Lib.SegmentRun.JRunSoundClosure.SigAd.gIn (cfg.pubAt sJ0)) (pDS cfg) (icsDS hL20 cfg sJ0) hIA rcCx0
    (sOfA Lq s0 A G).inRoot 10 0 hv ops G _ _ T.inSeg.1 rest hops hg _ _ _ hacc0 T.inSeg.2 hcn.1
    ((((ApSS Lq R cfg sJ0 decOut d0 o0 s0 A).bind (fun a => OC.ret (f a))).runLog G).2)).1
  have habH := (jso_inc_opHS U cfg.P₀.stageTag (le64_of_le20S hL20) cfg.key cfg.domain hs hL (viDS cfg)
    (ZK60.Lib.SegmentRun.JRunSoundClosure.SigAd.gIn (cfg.pubAt sJ0)) (pDS cfg) (icsDS hL20 cfg sJ0) hIH rcCx0
    (sOfA Lq s0 A G).inRoot 10 0 hv ops G _ _ T.inSeg.1 rest hops hg _ _ _ hacc0 T.inSeg.2 hcn.1
    ((((ApSS Lq R cfg sJ0 decOut d0 o0 s0 A).bind (fun a => OC.ret (f a))).runLog G).2)).1
  obtain ⟨-, -, -, habM, -⟩ := jso_inc_MS cfg.P₀.stageTag (le64_of_le20S hL20) cfg.key cfg.domain hs hL (viDS cfg)
    (ZK60.Lib.SegmentRun.JRunSoundClosure.SigAd.gIn (cfg.pubAt sJ0)) (pDS cfg) (icsDS hL20 cfg sJ0) rfl
    (viDS cfg).lay.nFunctionals rfl rcCx0 (sOfA Lq s0 A G).inRoot 10 0 hv ops G _ _ T.inSeg.1 rest hops hg _ _ _ hacc0
    T.inSeg.2 hcn.1 ((((ApSS Lq R cfg sJ0 decOut d0 o0 s0 A).bind (fun a => OC.ret (f a))).runLog G).2)
  have hPA := hroot _ _ _ hpA habA
  have hPH := hroot _ _ _ (by omega) habH
  have hPM := hroot _ _ _ hpM habM
  -- `A`, `H`, `M`, endpoint facts at the window prover's log
  have hxA : ∀ hd : List (TItem × Dig), Block.absAt hd (10 + 2) = some T.inSeg.1.core.aRoot.toList →
      RhXOkS cfg.P₀.stageTag Lq (le64_of_le20S hL20) cfg.key cfg.domain hs hL
        (rkAt ogStage (icsDS hL20 cfg sJ0).pA.rows (10 + 2))
        ((((ApSS Lq R cfg sJ0 decOut d0 o0 s0 A).bind (fun a => OC.ret (f a))).runLog G).2) G hd
        T.inSeg.1.core.aOpen T.inSeg.1.core.aRoot := by
    intro hd habs
    rw [hlogW]
    refine rhXOkS_app cfg.P₀.stageTag (le64_of_le20S hL20) cfg.key cfg.domain hs hL _ _ X G hd _ _ habs hPA ?_
    rw [← hlogX]
    exact xokS_AH cfg.P₀.stageTag Lq (le64_of_le20S hL20) cfg.key cfg.domain hs hL (icsDS hL20 cfg sJ0).pA.rows
      (hrA_S Lq hL20 R cfg sJ0) rtA clA (RXS Lq R cfg s0 A) G _ rfl _ _ hXA hrtA hclA (by norm_num [rkAt, ogStage])
      (by norm_num [rkAt, ogStage]) hd habs
  have hxH : ∀ hd : List (TItem × Dig),
      Block.absAt hd (10 + (2 + (4 + incHeadDraws (viDS cfg).pub))) = some T.inSeg.1.core.hRoot.toList →
      RhXOkS cfg.P₀.stageTag Lq (le64_of_le20S hL20) cfg.key cfg.domain hs hL
        (rkAt ogStage (icsDS hL20 cfg sJ0).pH.rows (10 + (2 + (4 + incHeadDraws (viDS cfg).pub))))
        ((((ApSS Lq R cfg sJ0 decOut d0 o0 s0 A).bind (fun a => OC.ret (f a))).runLog G).2) G hd
        T.inSeg.1.core.hOpen T.inSeg.1.core.hRoot := by
    intro hd habs
    rw [hlogW]
    refine rhXOkS_app cfg.P₀.stageTag (le64_of_le20S hL20) cfg.key cfg.domain hs hL _ _ X G hd _ _ habs hPH ?_
    rw [← hlogX]
    exact xokS_AH cfg.P₀.stageTag Lq (le64_of_le20S hL20) cfg.key cfg.domain hs hL (icsDS hL20 cfg sJ0).pH.rows
      (hrH_S Lq hL20 R cfg sJ0) rtH clH (RXS Lq R cfg s0 A) G _ rfl _ _ hXH hrtH hclH (by norm_num [rkAt, ogStage])
      (by norm_num [rkAt, ogStage]) hd habs
  have hxM : ∀ (hd : List (TItem × Dig)) (tM tA : Tr) fs,
      MaskOkL lrV2 (liftH G) cfg.P₀.stageTag (rootFp 9) (rootFp 12) T.inSeg.1.core.maskRoot (pDS cfg).S fs
        (toMO T.inSeg.1.core.maskOpen) tM tA →
      Block.absAt hd (10 + (2 + 3)) = some T.inSeg.1.core.maskRoot.toList →
      RhXMOkS cfg.P₀.stageTag Lq (le64_of_le20S hL20) cfg.key cfg.domain hs hL (pDS cfg).S (10 + (2 + 3))
        ((((ApSS Lq R cfg sJ0 decOut d0 o0 s0 A).bind (fun a => OC.ret (f a))).runLog G).2) G hd tM
        T.inSeg.1.core.maskOpen := by
    intro hd tM tA fs hok habs
    rw [hlogW]
    refine rhXMOkS_app cfg.P₀.stageTag (le64_of_le20S hL20) cfg.key cfg.domain hs hL _ _ _ X G hd tM _ _ habs hPM ?_
    rw [← hlogX]
    exact xokS_M cfg.P₀.stageTag Lq (le64_of_le20S hL20) cfg.key cfg.domain hs hL (pDS cfg).S (hrM_S Lq hL20 R cfg)
      rtM clM (RXS Lq R cfg s0 A) G _ _ hXM hrtM hclM _ hd tM tA fs hok habs
  -- the endpoint: its root is the statement's input root, absorbed in the header's message at position `1`
  have habs1 : Block.absAt ((rtTr cfg.key cfg.domain Lq (jsoPfI 10 0 (pDS cfg)) (jsoRdI Lq 10 0 (pDS cfg) ops) G
      (((ApSS Lq R cfg sJ0 decOut d0 o0 s0 A).bind (fun a => OC.ret (f a))).run G)).take
        ((jsoPfI 10 0 (pDS cfg)).off 0 + ((jsoPfI 10 0 (pDS cfg)).part 0).oX)) 1
      = some (abExpMsg (cfg.hw (sOfA Lq s0 A G).hdr).inDig (sOfA Lq s0 A G).inRoot) := by
    rw [ssh_absAt_take _ _ 1 hpX, hτW]
    show Block.absAt (opTrace (liftH G) (Tr.newKeyed (liftH G) cfg.domain cfg.key)
      ((clsHdrOf cfg.hw (sOfA Lq s0 A G) ++ jBindOps _ _) ++ _)) 1 = _
    rw [List.append_assoc, jso_hdr_abs1]
  have hPX : ∃ e ∈ ((RPS Lq R cfg s0 A).runLog G).2,
      absMOf Lq cfg.key cfg.domain hs hL abRdIn e.1 = some (sOfA Lq s0 A G).inRoot := by
    obtain ⟨e, he, h⟩ := hroot _ 1 _ hpX habs1
    refine ⟨e, he, ?_⟩
    unfold absMOf
    rw [h, Option.bind_some, abRdIn_expMsg]
  have habsX : (Block.absAt ((rtTr cfg.key cfg.domain Lq (jsoPfI 10 0 (pDS cfg)) (jsoRdI Lq 10 0 (pDS cfg) ops) G
      (((ApSS Lq R cfg sJ0 decOut d0 o0 s0 A).bind (fun a => OC.ret (f a))).run G)).take
        ((jsoPfI 10 0 (pDS cfg)).off 0 + ((jsoPfI 10 0 (pDS cfg)).part 0).oX)) 1).bind abRdIn
      = some (sOfA Lq s0 A G).inRoot := by
    rw [habs1, Option.bind_some, abRdIn_expMsg]
  have hxX : RhXOkCS cfg.P₀.stageTag Lq (le64_of_le20S hL20) cfg.key cfg.domain hs hL abRdIn
      (rkAt ogEp (icsDS hL20 cfg sJ0).pX.rows 1) (hrX_S Lq hL20 R cfg sJ0)
      ((((ApSS Lq R cfg sJ0 decOut d0 o0 s0 A).bind (fun a => OC.ret (f a))).runLog G).2) G
      ((rtTr cfg.key cfg.domain Lq (jsoPfI 10 0 (pDS cfg)) (jsoRdI Lq 10 0 (pDS cfg) ops) G
        (((ApSS Lq R cfg sJ0 decOut d0 o0 s0 A).bind (fun a => OC.ret (f a))).run G)).take
          ((jsoPfI 10 0 (pDS cfg)).off 0 + ((jsoPfI 10 0 (pDS cfg)).part 0).oX))
      (T.inSeg.1.closes.headD ZK60.Exec.StageV.IncV.ozk0) (sOfA Lq s0 A G).inRoot := by
    rw [hlogW]
    refine rhXOkCS_app cfg.P₀.stageTag (le64_of_le20S hL20) cfg.key cfg.domain hs hL abRdIn _ _ _ X G _ _ _ habsX
      hPX ?_
    rw [← hlogX]
    exact xokS_X cfg.P₀.stageTag Lq (le64_of_le20S hL20) cfg.key cfg.domain hs hL (icsDS hL20 cfg sJ0).pX.rows
      (hrX_S Lq hL20 R cfg sJ0) abRdIn rtX clX (RXS Lq R cfg s0 A) G _ rfl _ _ hXX hrtX hclX
      (by norm_num [rkAt, ogEp]) (by norm_num [rkAt, ogEp]) _ habsX
  -- the cover at the window prover
  have hD := DIS_valid Lq hL20 R cfg hs hL U hK hv sJ0
  have hcov := jso_coverIS U hU hbij cfg.P₀.stageTag (le64_of_le20S hL20) hL64 cfg.key cfg.domain hs hL (viDS cfg)
    (ZK60.Lib.SegmentRun.JRunSoundClosure.SigAd.gIn (cfg.pubAt sJ0)) (pDS cfg) (icsDS hL20 cfg sJ0)
    (hrX_S Lq hL20 R cfg sJ0) (viDS cfg).lay.nFunctionals rcCx0 (sOfA Lq s0 A G).inRoot 10 0 hv hD ops G _ _
    T.inSeg.1 rest hops hg _ _ _ hacc0 T.inSeg.2 hcn.1
    ((((ApSS Lq R cfg sJ0 decOut d0 o0 s0 A).bind (fun a => OC.ret (f a))).runLog G).2) hIA hIH hIX hcn.2 rfl rfl
    hxA hxH hxX hxM
  -- the logs cut alike at the profile's transcript
  have hcut : CutEq (Block.absOfC (chainEncB cfg.key cfg.domain hs Lq hL))
      (opTrace (liftH G) (Tr.newKeyed (liftH G) cfg.domain cfg.key)
        (bindPreT (RtSS Lq hL20 R cfg hhf (sOfA Lq s0 A G)) T
          ++ stpsOps (rtPartStps (jIncPart (pDS cfg)) (jIncData (viDS cfg) rcCx0 T.inSeg.1))))
      ((((ApSS Lq R cfg sJ0 decOut d0 o0 s0 A).bind (fun a => OC.ret (f a))).runLog G).2)
      ((RPS Lq R cfg s0 A).runLog G).2 := by
    rw [hlogW]
    exact cutEq_of_absIn _ _ _ X habsR
  have hAF := (runAcc_aF_of (sES (Vi := viDS cfg) (prt := pDS cfg) cfg) (sRS cfg (icsDS hL20 cfg))
      (sBS (Vi := viDS cfg) (prt := pDS cfg) cfg) (sIS (Vi := viDS cfg) (prt := pDS cfg) cfg)
      (sBTS (Vi := viDS cfg) (prt := pDS cfg) cfg) (sJTS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A) blocks
      (fun G => ((aProj s0 A).run G).2) G hacc)
  rcases hcov with hB | hM | hA | ⟨hnM, hnA⟩
  · rw [hτW] at hB
    have hd := kr_dm_cutEq (KBS Lq hL20 R cfg hs hL hL64 U hbij hK hv sJ0 id) _ _ _ _ hcut hB.1
    have ha := kr_al_cutEq (KBS Lq hL20 R cfg hs hL hL64 U hbij hK hv sJ0 id) _ _ _ _ hcut hB.2
    refine Or.inl ⟨hAF, (KBS Lq hL20 R cfg hs hL hL64 U hbij hK hv sJ0 id).ev_of_parts _ G ?_ ?_⟩
    · rw [hτR]
      exact hd
    · rw [hτR]
      exact ha
  · rw [hτW] at hM
    have hd := kr_dm_cutEq (KMS Lq hL20 R cfg hs hL hL64 U hbij hK hv sJ0 id) _ _ _ _ hcut hM.1
    have ha := kr_al_cutEq (KMS Lq hL20 R cfg hs hL hL64 U hbij hK hv sJ0 id) _ _ _ _ hcut hM.2
    refine Or.inr (Or.inl ⟨hAF, (KMS Lq hL20 R cfg hs hL hL64 U hbij hK hv sJ0 id).ev_of_parts _ G ?_ ?_⟩)
    · rw [hτR]
      exact hd
    · rw [hτR]
      exact ha
  · rw [hτW] at hA
    have hd := kr_dm_cutEq (KAS Lq hL20 R cfg hs hL hL64 U hbij hK hv sJ0 id) _ _ _ _ hcut hA.1
    have ha := kr_al_cutEq (KAS Lq hL20 R cfg hs hL hL64 U hbij hK hv sJ0 id) _ _ _ _ hcut hA.2
    refine Or.inr (Or.inr ⟨hAF, (KAS Lq hL20 R cfg hs hL hL64 U hbij hK hv sJ0 id).ev_of_parts _ G ?_ ?_⟩)
    · rw [hτR]
      exact hd
    · rw [hτR]
      exact ha
  · exfalso
    have hclm := jso_clmIS U hU hbij cfg.P₀.stageTag (le64_of_le20S hL20) hL64 cfg.key cfg.domain hs hL (viDS cfg)
      (ZK60.Lib.SegmentRun.JRunSoundClosure.SigAd.gIn (cfg.pubAt sJ0)) (pDS cfg) (icsDS hL20 cfg sJ0)
      (hrX_S Lq hL20 R cfg sJ0) (viDS cfg).lay.nFunctionals rcCx0 (sOfA Lq s0 A G).inRoot 10 0 hv hD ops G _ _
      T.inSeg.1 rest hops hg _ _ _ hacc0 T.inSeg.2 hcn.1
      ((((ApSS Lq R cfg sJ0 decOut d0 o0 s0 A).bind (fun a => OC.ret (f a))).runLog G).2)
      (ZK60.Lib.SegmentRun.JRunSoundClosure.SWNum.hmI_S cfg) rfl (shdP_hrS (Hdr := Hdr) cfg.P₀.stageTag hL20)
      hIA hIH hIX hcn.2 rfl rfl hxA hxH hxX hxM hnM hnA
    rw [rowsA_S Lq hL20 R cfg sJ0] at hclm
    apply hnot
    rw [RtSS_hdr Lq hL20 R cfg hhf]
    exact hclm

/-- **(C)'s bound** at an adversary of `qa` queries: four salted extraction terms at the IN-C replay with its segment
(`qa + qRIS` queries) and the three opening kinds' own-query terms (`BndTwS.bndInS`). -/
noncomputable def epsInS (hL64 : Lq < 2 ^ 64) (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (hK : Fintype.card K = gP ^ 2) (hv : (jsoPfI 10 0 (pDS cfg)).Valid) (sJ0 : ClsStmt Hdr) (qa : ℕ) : ℝ≥0∞ :=
  u126 (qa + qRIS cfg) 2 + (u126 (qa + qRIS cfg) 2 + (u126 (qa + qRIS cfg) 2 + (u126 (qa + qRIS cfg) 2
    + (bndB (KBS Lq hL20 R cfg hs hL hL64 U hbij hK hv sJ0 id).toFirstKind qa (qRIS cfg) 2
      + (bndB (KMS Lq hL20 R cfg hs hL hL64 U hbij hK hv sJ0 id).toFirstKind qa (qRIS cfg) 2
        + bndB (KAS Lq hL20 R cfg hs hL hL64 U hbij hK hv sJ0 id).toFirstKind qa (qRIS cfg) 2)))))

include hhf in
/-- **(C): IN-C'S OPENING EVENT AT THE WINDOW PROVER IS RARE** (`OpnIS.JcsOpenBndInG` at S's objects read at each
oracle's statement, the window prover `(ApSS …).bind (ret ∘ f)`, header length `|hdr| + 4`, `rA = 41`,
`rH = (icsDS hL20 cfg sJ0).pH.rows`, `S = (pDS cfg).S`): `Pr ≤ epsInS … qa`, for an adversary of `qa` queries with
`qa + qRIS + 1 ≤ 2^102`. Inputs: the public facts (`hL64`, `hK`, `hv`, `hp`), the decoder's canonicity `hcan`
(`FinalCSJ3`'s) and the window system's `hopsA` (as in `SWInCS.hcInSd_S`). This is the bound `SWTruS.xinSdS_bound`
takes as `hopen`. -/
theorem jcsOpenBndInS (hL64 : Lq < 2 ^ 64) (U : K) (hU : U ^ 2 = algebraMap GF K 7)
    (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (hK : Fintype.card K = gP ^ 2)
    (hv : (jsoPfI 10 0 (pDS cfg)).Valid) (hp : JHdrPinS cfg.hw) (sJ0 : ClsStmt Hdr)
    (decOut : ClsStmt Hdr → List UInt8 → Dig → Dig →
      OC (QB Lq) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
    (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut) (s0 : ClsStmt Hdr) (A : AdvS Hdr Lq)
    (hcan : ∀ (s : ClsStmt Hdr) (G : QB Lq → Dig) r b x y, (decOS Lq cfg s r b x).run G = some y →
      Block.CoreCanon y.1.1.core ∧ ∀ z ∈ y.1.1.closes, Block.HidingCanon z)
    {β' : Type} (f : OutS → β') (ops : β' → List Op)
    (hopsA : ∀ (G : QB Lq → Dig) (T : TrIS Lq hL20 R cfg s0 A G), ∃ rest : List Op, (∀ op ∈ rest, op.len ≤ Lq) ∧
        ops (((ApSS Lq R cfg sJ0 decOut d0 o0 s0 A).bind (fun a => OC.ret (f a))).run G)
          = pre0T (RtSS Lq hL20 R cfg hhf (sOfA Lq s0 A G)) T ++ rest)
    (qa : ℕ) (hA : A.Bounded qa) (hq : qa + qRIS cfg + 1 ≤ 2 ^ 102) :
    prH (fun G => jcsOpenEvInG U (cxS cfg.P₀.stageTag Lq (le64_of_le20S hL20)) (epSS Lq hL20 R cfg hs hL U) cfg.key
      cfg.domain hs hL (ClA Lq hL20 R cfg hs hL s0 A) (viDS cfg)
      ((RtSS Lq hL20 R cfg hhf (sOfA Lq s0 A G)).hdr.length + 4) ogStage.lc ogStage.h ogStage.Q ogStage.e 41
      (icsDS hL20 cfg sJ0).pH.rows (pDS cfg).S
      (sES (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G)) (sRS cfg (icsDS hL20 cfg) (sOfA Lq s0 A G))
      (sBS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G))
      (sIS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G))
      (sBTS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G))
      (sJTS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G)) blocks (aSg (aProj s0 A))
      ((ApSS Lq R cfg sJ0 decOut d0 o0 s0 A).bind (fun a => OC.ret (f a))) ops G)
      ≤ epsInS Lq hL20 R cfg hs hL hL64 U hbij hK hv sJ0 qa := by
  have hP := aProj_bounded s0 hA
  have hRX : (RXS Lq R cfg s0 A).Bounded (qa + qRIS cfg) :=
    hP.bind (k := atStmt (sInRepXS Lq cfg)) (fun b => sInRepXS_bounded Lq cfg b.1 b.2)
  have hq' : qa + qRIS cfg + 1 ≤ 2 ^ 102 := hq
  have bA := xOpS_u126 cfg.P₀.stageTag Lq _ (le64_of_le20S hL20) (hrA_S Lq hL20 R cfg sJ0)
    (absD (chainEncB cfg.key cfg.domain hs Lq hL)) rtA clA (qa + qRIS cfg) hq' (RXS Lq R cfg s0 A) hRX
  have bH := xOpS_u126 cfg.P₀.stageTag Lq _ (le64_of_le20S hL20) (hrH_S Lq hL20 R cfg sJ0)
    (absD (chainEncB cfg.key cfg.domain hs Lq hL)) rtH clH (qa + qRIS cfg) hq' (RXS Lq R cfg s0 A) hRX
  have bM := xOpS_u126 cfg.P₀.stageTag Lq _ (le64_of_le20S hL20) (hrM_S Lq hL20 R cfg)
    (absD (chainEncB cfg.key cfg.domain hs Lq hL)) rtM clM (qa + qRIS cfg) hq' (RXS Lq R cfg s0 A) hRX
  have bX := xOpS_u126 cfg.P₀.stageTag Lq _ (le64_of_le20S hL20) (hrX_S Lq hL20 R cfg sJ0)
    (absMOf Lq cfg.key cfg.domain hs hL abRdIn) rtX clX (qa + qRIS cfg) hq' (RXS Lq R cfg s0 A) hRX
  have kB : prH (KEvS Lq hL20 R cfg s0 A (KBS Lq hL20 R cfg hs hL hL64 U hbij hK hv sJ0 id))
      ≤ bndB (KBS Lq hL20 R cfg hs hL hL64 U hbij hK hv sJ0 id).toFirstKind qa (qRIS cfg) 2 :=
    bndInS Lq hL20 cfg hp hs hL _ rfl (B := aF (sBS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A))
      (BT := aF (sBTS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A))
      (JT := aF (sJTS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A)) (l := blocks) (aProj s0 A) qa hP
  have kM : prH (KEvS Lq hL20 R cfg s0 A (KMS Lq hL20 R cfg hs hL hL64 U hbij hK hv sJ0 id))
      ≤ bndB (KMS Lq hL20 R cfg hs hL hL64 U hbij hK hv sJ0 id).toFirstKind qa (qRIS cfg) 2 :=
    bndInS Lq hL20 cfg hp hs hL _ rfl (B := aF (sBS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A))
      (BT := aF (sBTS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A))
      (JT := aF (sJTS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A)) (l := blocks) (aProj s0 A) qa hP
  have kA : prH (KEvS Lq hL20 R cfg s0 A (KAS Lq hL20 R cfg hs hL hL64 U hbij hK hv sJ0 id))
      ≤ bndB (KAS Lq hL20 R cfg hs hL hL64 U hbij hK hv sJ0 id).toFirstKind qa (qRIS cfg) 2 :=
    bndInS Lq hL20 cfg hp hs hL _ rfl (B := aF (sBS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A))
      (BT := aF (sBTS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A))
      (JT := aF (sJTS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A)) (l := blocks) (aProj s0 A) qa hP
  have h7 := (prH_or_le _ _).trans (add_le_add kM kA)
  have h6 := (prH_or_le _ _).trans (add_le_add kB h7)
  have h5 := (prH_or_le _ _).trans (add_le_add bX h6)
  have h4 := (prH_or_le _ _).trans (add_le_add bM h5)
  have h3 := (prH_or_le _ _).trans (add_le_add bH h4)
  have h2 := (prH_or_le _ _).trans (add_le_add bA h3)
  refine le_trans (prH_mono ?_) h2
  intro G hG
  exact opnIC_mem Lq hL20 R cfg hhf hs hL hL64 U hU hbij hK hv sJ0 decOut d0 o0 s0 A hcan f ops G (hopsA G) hG

end Bnd

/-! ## 4. Non-vacuity -/

section NonVac

open ZK60.Lib.SegmentRun.JRunSoundClosure.SWTr (fxCfgS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OpnICg (AbsIn absIn_fail)

/-- Premises (failure control): a trace with one absorb that no query of the empty log absorbs breaks `AbsIn` (the
transfer premise is not automatic). Honest: each salted extraction term evaluates below `1` at `q = 2^64`, and at S's
deployed configuration (`SWTr.fxCfgS`) the IN-C contract's row counts are `41`, `76` and its mask part `4` at every
statement, and its `A` opening has the stage geometry (`shdP_IinR_pA`). -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ClsStmt Unit
  premises _ := ¬ AbsIn (L := 64) (fun _ => some []) [(TItem.absorb [] [], zeroDig)] []
  honestAccepts s := u126 (2 ^ 64) 2 < 1
    ∧ (icsDS (L := 2 ^ 20) le_rfl fxCfgS s).pA.rows = 41 ∧ (icsDS (L := 2 ^ 20) le_rfl fxCfgS s).pH.rows = 76
    ∧ (pDS fxCfgS).S = 4
    ∧ RkPcsAtL (0 : GF) fxCfgS.P₀.stageTag lrV2 ogStage (icsDS (L := 2 ^ 20) le_rfl fxCfgS s).pA

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨⟨(), zeroDig, 0⟩, absIn_fail,
    ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.Kinds.jso_u126_lt_one 2 (by norm_num),
    rowsA_S (2 ^ 20) le_rfl _ fxCfgS _, rowsH_S (2 ^ 20) le_rfl _ fxCfgS _, pS_S _ fxCfgS,
    shdP_IinR_pA (0 : GF) fxCfgS.P₀.stageTag (Hdr := Unit) lrV2 (2 ^ 20) le_rfl fxCfgS.P₀.statement
      fxCfgS.P₀.embeddingDigest fxCfgS.P₀.embeddingFold fxCfgS.P₀.inRow⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.OpnInBS
