/-
Profile J v2 (D109), the S bundle's item 4 (IN-C covers), part 18: **IN-C's slots + define window's cover with the
closeness per oracle, at a generic stage family, column extractor, input endpoint, block stage and block tower**
(the twins of `CBOpen.CbInX` and `StgClJ.cbInSd_coverC`).

* **`CbInXG`**: IN-C's union window side event at the window prover: the run accepts, J's census is true of the matrix
  read from the prover's log, the closeness predicate `Cl` holds, and IN-C's opening failure at the extractor
  (`SWOpen.StInOpenFailG xE epX`) holds at the prover's log and transcript (`CBOpen.CbInX` at `xE`, `epX`, `Cl`;
  at S: `xE := SWExt.cxS …`, `epX := SWEp.endpointClaimS …`, `Cl` the salted closeness `SaltEpxJ.CloseInJS`);
* **`cbInSd_coverT`**: `StgClJ.cbInSd_coverC` at any stage family `I` with `hIv`, any block stage `B` and tower `BT`
  (the trace of `ZK60.J.RunTrace`, `SWTr.pre0T`), extractor `xE` and input endpoint (`epX`, `XI`, `hepX`, `hepL`,
  `tokX`), with the token-word pin `hXIp` stated under the closeness (at S: `SWEp.hXIS_at_pre0`): under `Cl G`, an
  accepted run with a true census at the window log, a refused `jcsInRel` at `tokX` and no IN-C LogUp event give the
  window event of the slots + define window, or `CbInXG`. Proof: `StgClJ.cbInSd_coverC`'s, through
  `SWCvLT.stInSDCoverT`.

Named premises: `cbInSd_coverC`'s, plus `hIv` and the input endpoint's (`epX`, `XI`, `hepX`, `hepL`, `tokX`, `hXIp`),
all facts of the instance (at S discharged by `SWInC.sIS_inC`, `SWEp.endpointClaimS_spec`, `endpointClaimS_loc`,
`hXIS_at_pre0`); none carries a conclusion. No probability bound here (the side event's bound is the openings' term).

* **`CbInXG_v1`**: at v1's extractor `cxV1`, endpoint `RunEp.endpointClaim`, closeness `CloseIn` and stage family,
  `CbInXG` is `CBOpen.CbInX`.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`), at S's objects (`fxCbS`: `cxS`, `SWEp.endpointClaimS`, `CloseInJS`, S's
deployed IN-C verifier and run schedule `SWTr.fxRtS`): `hIv` holds at S's stage family, and S's side event is empty at a
prover that asks no query (`fx_cbS_ret`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWCvLT
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.StgClJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWEp
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SWStg

open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound ZK60.TokenRun ZK60.Assembly ZK60.StageX
open ZK60.ProtocolClassify ZK60.Exec.StageV ZK60.Exec.StageCheck
open ZK60.Circuit (GF gP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.J ZK60.J.Run ZK60.J.Blk ZK60.Exec.Block
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages (jcsInRel jcsEv jcsPix0)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (Wins runF ChainEncF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt (stepsF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF forestJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinCvSt (wLog)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinStL (IsStSDWin EvStLkJ EvStSDJ stSDPlug_ev)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinStJ (stDef_ws stDef_wk)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBHdrJ (wRunJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBIO (jcXW)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBStg (cbIn_hok cbX_ret)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWExt
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWLam
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWOpen
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWTr (pre0T)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWCvLT (stInSDCoverT)
open ZK60.Lib.SegmentRun.JTowerSound.BindEvJ (evWin)
open ZK60.B6b.TowerExec (BlockCfg FirstBlock Role)
open Code
open scoped ENNReal

section InC

variable {K : Type} [Field K] [Algebra GF K] [Fintype K] [DecidableEq K] {L : ℕ}
variable {SrcC FP Blk WideClaims JointProof : Type}

/-- **IN-C's union window's side event at the window prover, generic** (`CBOpen.CbInX` at the extractor `xE`, the input
endpoint semantics `epX`, the closeness predicate `Cl`, the block stage `B` and tower `BT`). -/
def CbInXG (U : K) (xE : ColEx L) (epX : StgVw L → Block.ZClaim → K) (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L) (Cl : (QB L → Dig) → Prop)
    (Vi : IncV) (p : RtPart) (n0 rA rH S : ℕ)
    (xJ : List (QB L × Dig) → Option (List UInt8) → ℕ → K)
    (E : (QB L → Dig) → Entry (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof))
    (R : (QB L → Dig) → RunSteps (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof))
    (B : (QB L → Dig) → BlockSteps (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof))
    (I : (QB L → Dig) → StageSteps (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof))
    (BT : (QB L → Dig) → ZK60.B6b.BlockTowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig (SrcC × List Fp2 × List Fp2)
      (List UInt8))
    (JT : (QB L → Dig) → ZK60.B6b.TowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig WideClaims JointProof)
    (l : ℕ) (segs : (QB L → Dig) → List (List UInt8)) (Rt : JRt key domain L E R I)
    {β : Type} (A : OC (QB L) Dig β) (ops : β → List Op) (G : QB L → Dig) : Prop :=
  RunAcc E R B I BT JT l segs G
    ∧ CensusOK E R B I BT JT l segs U jcsEv (jcXr xJ (Block.absOfC (chainEncB key domain hs L hL)) (wLog A) E R segs) G
    ∧ Cl G
    ∧ StInOpenFailG U xE epX key domain hs hL Vi n0 (Rt.hdr.length + 4) rA rH S
      (jCsIOI U jcsEv xJ Rt.rootPos epX) G (A.runLog G).2
      (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (ops (A.run G)))

/-- **`hcInSd` UNDER THE RUN RULE, CLOSENESS PER ORACLE, GENERIC** (`StgClJ.cbInSd_coverC` at any stage family, block
stage and tower, extractor and input endpoint). -/
theorem cbInSd_coverT (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (hL20 : 2 ^ 20 ≤ L) (hL64 : L < 2 ^ 64) (U : K)
    (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (hU : U ^ 2 = algebraMap GF K 7) (xE : ColEx L)
    (Rp : ZK60.RunShape.ClassifyRunPublicP shieldS0) (hPV : Rp.inp.Valid) (P0 : Block.BlockParams) (Vi : IncV)
    (p : RtPart) (cx0 : IncCtx)
    (Epad : Fin Rp.inp.V → (Fin 12 → Bool) → GF)
    (hE : ∀ (j : Fin Rp.inp.V) (i : shieldS0.Wid), Epad j (msbBits 12 i.val) = (Rp.inp.emb j i : GF))
    (n0 rA rH S : ℕ) (hrA : rA = 41)
    (xJ : List (QB L × Dig) → Option (List UInt8) → ℕ → K)
    (E : (QB L → Dig) → Entry (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof))
    (R : (QB L → Dig) → RunSteps (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof))
    (B : (QB L → Dig) → BlockSteps (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof))
    (I : (QB L → Dig) → StageSteps (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof))
    (BT : (QB L → Dig) → ZK60.B6b.BlockTowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig (SrcC × List Fp2 × List Fp2)
      (List UInt8))
    (JT : (QB L → Dig) → ZK60.B6b.TowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig WideClaims JointProof)
    (l : ℕ) (segs : (QB L → Dig) → List (List UInt8))
    (hIv : ∀ G seg t t' recs pend br, (I G).inC seg t = some (t', recs, pend, br) →
      ∃ e, jIncVerify (liftH G) Vi e seg.1 t = .ok ((recs, pend), t'))
    (Rt : JRt key domain L E R I)
    (hin : ∀ seg : JInSeg Vi p, Rt.inOps seg
      = stpsOps (ZK60.ProtocolClassify.rtPartStps (jIncPart p) (jIncData Vi cx0 seg.1)))
    (hm : incHeadDraws Vi.pub = 15)
    (hP : ∀ ch, StgSame P0 (Vi.bp (incCtx Vi.pub ch)))
    (hgt : ∀ ch, (Vi.bp (incCtx Vi.pub ch)).geom.slots.length = (Vi.bp (incCtx Vi.pub ch)).geom.terms.length)
    (hgeomS : ∀ ch k, k < (Vi.bp (incCtx Vi.pub ch)).geom.slots.length →
      1 ≤ (Block.slotShape (Vi.bp (incCtx Vi.pub ch)) k).2.2
      ∧ 56 + 16 * ((Block.slotShape (Vi.bp (incCtx Vi.pub ch)) k).2.2 + 1) ≤ L
      ∧ 55 + 16 * Block.slotTerms (Vi.bp (incCtx Vi.pub ch)) k ≤ L)
    (hhost : ∀ ch k hist dr df, (Vi.bp (incCtx Vi.pub ch)).define k hist dr = .ok df →
      df.hosted = (stgHostIn k).map (fun x => (x.1, dr.getD x.2 Fp2.zero)))
    (h3 : 3 < P0.geom.slots.length) (hd0 : 0 < P0.draws 0) (hd1 : 0 < P0.draws 1) (hd2 : 0 < P0.draws 2)
    (hN : ∀ k, k < P0.geom.slots.length → 0 < stgN P0 k ∧ stgN P0 k * (Block.slotShape P0 k).2.2 + 2 ≤ 512)
    (hN64 : ∀ k, k < P0.geom.slots.length → stgN P0 k < 64)
    (hti : Vi.pub.tiLog = 12) (hvoc : Vi.pub.vocLog = 17) (htB : Vi.pub.tBits = 7) (hbIn : Vi.pub.bInLog = 19)
    (hGb : Vi.geo.bLogN = 14) (hlt : Vi.pub.lt ≤ ogStage.lc) (hlt12 : Vi.pub.lt = 12)
    (hlc : ∀ cx, 0 < (Vi.bp cx).logCols)
    (hbos : Vi.pub.bos < 2 ^ 63) (hkap : ∀ t, Vi.pub.kappa t < 2 ^ 63)
    (hns : Vi.pub.numSpecial = Rp.inp.ns) (hVV : Rp.inp.V = 131072)
    (hEmb : ∀ rEmb : List Fp2, rEmb.length = 12 → (∀ a ∈ rEmb, a.Canon) → ∀ v : Fin Rp.inp.V,
      ((Vi.pub.embFold rEmb).getD v Fp2.zero).toK U
        = mleAt (fun c => algebraMap GF K (Epad v c)) (fun c : Fin 12 => (rEmb.getD c Fp2.zero).toK U))
    (hvP : Vi.pub.v = Rp.inp.V) (hV : Rp.inp.V ≤ 2 ^ 17) (htok : Vi.pub.tokens = 128)
    (hcq : ∀ t : shieldS0.Tok, Vi.pub.ctlQ t.val = decide (ctlPos Rp.inp t = 1))
    (hbosP : Vi.pub.bos = Rp.inp.bos) (hTP : ∀ t : shieldS0.Tok, Vi.pub.isTemplate t.val = Rp.inp.isT t)
    (hkP : ∀ t : shieldS0.Tok, Vi.pub.kappa t.val = Rp.inp.kap t)
    (hep : Vi.pub.epLogN = 8) (hpow : 2 ^ clog2 Vi.pub.inEpWords = Vi.pub.inEpWords)
    (hlw8 : clog2 Vi.pub.inEpWords = 8)
    (hn0 : n0 ≤ Rt.hdr.length + 4 + 20) (eI : ℕ)
    (Rk : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] {ι : Type} (st : ι → QB L)
    (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none) (hk : Ks key)
    (off : Option Dig → UInt64) (hoff : off key = 0) (cIn : ℕ) (tl : List ℕ) (h64c : cIn + 1091 < 2 ^ 64)
    (hW : ∀ k, 0 < wRunJ cIn tl k) (hW64 : ∀ k, wRunJ cIn tl k ≤ 2 ^ 64)
    (s1 s2 emax : ℕ) (hs1 : s1 < Rt.hdr.length + 4 + (7 + 15)) (h2 : s2 ≤ Rt.hdr.length + 4 + (7 + 15))
    -- the input endpoint (at S: `SWEp.endpointClaimS`, `epUxVS … 6`, `FinalSJ.tokA`)
    (epX : StgVw L → Block.ZClaim → K) (XI : StgVw L → Fin 6 → Fin (2 ^ 8 + 256) → K)
    (hepX : ∀ v z, epX v z = claimSem U 6 8 256 (XI v) z) (hepL : ∀ n, 1 < n → VwLoc n epX)
    (tokX : (QB L → Dig) → shieldS0.Tok → GF) (Cl : (QB L → Dig) → Prop)
    {W α β : Type} {Wd : Wins W ι (ItF Rk Ks L) (QB L) Dig α} (Ap : OC (QB L) Dig α) (f : α → β)
    (ops : β → List Op) (w : W)
    -- the token words are the endpoint matrix's entries after the run's prefix, under the closeness (at S:
    -- `SWEp.hXIS_at_pre0` under `CloseInJS`)
    (hXIp : ∀ G (T : ZK60.J.RunTrace (E G) (R G) (B G) (I G) (BT G) (JT G) l (segs G)) (rest : List Op), Cl G →
      ∀ (t : shieldS0.Tok) (hr : t.val / 2 ^ 8 < 6) (hc : t.val % 2 ^ 8 < 2 ^ 8 + 256),
        XI (stgVw (Exec.Block.absOfC (chainEncB key domain hs L hL)) (wLog (Ap.bind (fun a => OC.ret (f a))) G)
          (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (pre0T Rt T ++ rest)))
          ⟨t.val / 2 ^ 8, hr⟩ ⟨t.val % 2 ^ 8, hc⟩ = algebraMap GF K (tokX G t))
    (hwd : IsStSDWin U Rk Ks st key hk domain hs hL off 0 (wRunJ cIn tl) P0 15 (Rt.hdr.length + 4) stgHostIn
      (sshΦICG U hbij xE P0 Vi n0 (Rt.hdr.length + 4) 15 ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH
        (jCsIOI U jcsEv xJ Rt.rootPos epX))
      sshDgI
      (stgFstICG U hbij xE P0 (vdWin Vi) n0 (Rt.hdr.length + 4) 15 ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH
        S (jCsIOI U jcsEv xJ Rt.rootPos epX)) s1 emax Wd Ap f ops w)
    (chs : α → List (ι × List (ItF Rk Ks L)))
    (hcanT : ∀ G (T : ZK60.J.RunTrace (E G) (R G) (B G) (I G) (BT G) (JT G) l (segs G)),
      Block.CoreCanon T.inSeg.1.core)
    (hopsA : ∀ G (T : ZK60.J.RunTrace (E G) (R G) (B G) (I G) (BT G) (JT G) l (segs G)),
      ∃ rest : List Op, (∀ op ∈ rest, op.len ≤ L) ∧ ops ((Ap.bind (fun a => OC.ret (f a))).run G) = pre0T Rt T ++ rest)
    (hsqA : ∀ G, sqN (ops ((Ap.bind (fun a => OC.ret (f a))).run G)) ≤ cIn + 822)
    (hlabA : ∀ G lb x, Op.absorb lb x ∈ ops ((Ap.bind (fun a => OC.ret (f a))).run G) → Rk lb = false) :
    ∀ G, Cl G →
      RunAcc E R B I BT JT l segs G →
      CensusOK E R B I BT JT l segs U jcsEv (jcXW xJ (Exec.Block.absOfC (chainEncB key domain hs L hL)) Ap E R segs) G →
      ¬ jcsInRel Rp (Exec.Block.Join.W16.piB K) jcsPix0 tokX
        (jcXr xJ (Exec.Block.absOfC (chainEncB key domain hs L hL)) (wLog (Ap.bind (fun a => OC.ret (f a)))) E R
          segs) G →
      ¬ EvStLkJ U Rk key domain hs hL 0 (wRunJ cIn tl) (fun ch => Vi.bp (incCtx Vi.pub ch)) 15 (Rt.hdr.length + 4)
        (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero)) eI
        (jcsi_ΛIG U xE Rp.inp Vi.pub Epad (Rt.hdr.length + 4) xJ Rt.rootPos) s2
        (Ap.bind (fun a => OC.ret (f a))) ops G →
      evWin (forestJ Rk Ks L st hinj hst) (stepsF Rk Ks L off (wRunJ cIn tl) hW hW64) Wd Ap chs w G
        ∨ CbInXG U xE epX key domain hs hL Cl Vi p n0 rA rH S xJ E R B I BT JT l segs Rt
          (Ap.bind (fun a => OC.ret (f a))) ops G := by
  intro G hcl hacc hcen hnot hnl
  obtain ⟨T⟩ := ZK60.J.accept_trace _ _ _ _ _ _ _ _ hacc
  obtain ⟨rest, hrest, hops⟩ := hopsA G T
  have hok : StpOK (fun c => wRunJ cIn tl (c + 0)) 0
      (opsStps (ops ((Ap.bind (fun a => OC.ret (f a))).run G))) := cbIn_hok cIn tl _ (hsqA G) h64c
  have hX := cbX_ret xJ (Exec.Block.absOfC (chainEncB key domain hs L hL)) Ap f E R segs
  rcases stInSDCoverT key domain hs hL hL20 U hbij hU xE Rp hPV P0 Vi p cx0 Epad hE n0 rA rH S hrA xJ hIv Rt
    hin hm hP hgt (fun ch k hk' => (hgeomS ch k hk').1) h3 hd0 hd1 hd2 hN hN64 hti hvoc htB hbIn hGb hlt hlt12 hlc
    hbos hkap hns hVV hEmb hvP hV htok hcq hbosP hTP hkP hep hpow hlw8 hn0 eI Rk 0 (wRunJ cIn tl) s1 s2
    (Nat.le_of_lt hs1) h2 (Ap.bind (fun a => OC.ret (f a))) ops T (hcanT G T) rest hrest hops hok (hlabA G)
    epX XI hepX hepL tokX (hXIp G T rest hcl) hnot hnl with h | h
  · left
    unfold evWin
    exact stSDPlug_ev (hinj := hinj) (hst := hst) (hW := hW) (hW64 := hW64) hU hL64 (by omega) hoff hP hgt hgeomS
      hhost (stDef_ws P0 15 (Rt.hdr.length + 4) _ _ _ s1 hs1) (stDef_wk P0 15 (Rt.hdr.length + 4) s1 hs1) hwd chs G h
  · right
    refine ⟨hacc, ?_, hcl, h⟩
    rw [hX]
    exact hcen

end InC

/-! ## 3. At v1 the side event is `CBOpen.CbInX` -/

section V1

variable {K : Type} [Field K] [Algebra GF K] [Fintype K] [DecidableEq K] {L : ℕ}
variable {SrcC FP Blk WideClaims JointProof : Type}

open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.RunEp (endpointClaim)

/-- **`CbInXG` at v1's extractor, endpoint semantics, closeness, stage family, block stage and tower is
`CBOpen.CbInX`** (through `SWOpen.stInOpenFailG_v1`). -/
theorem CbInXG_v1 (U : K) (tag : MTag) (h64 : 64 ≤ L) (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L) {Hdr : Type} (s : ClsStmt Hdr)
    (Vi : IncV) (p : RtPart) (epRoot : Dig) (Vo : OutcV) (n0 rA rH S : ℕ)
    (xJ : List (QB L × Dig) → Option (List UInt8) → ℕ → K)
    (E : (QB L → Dig) → Entry (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof))
    (R : (QB L → Dig) → RunSteps (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof))
    (JT : (QB L → Dig) → ZK60.B6b.TowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig WideClaims JointProof)
    (J : ℕ → JParams SrcC FP) (tags : Role → MTag) (cfg : BlockCfg) (fH : (HIn → Dig) → SrcC → FirstBlock FP)
    (l : ℕ) (segs : (QB L → Dig) → List (List UInt8))
    (Rt : JRt key domain L E R (fun G => jStageStepsS (liftH G) Vi p epRoot Vo))
    {β : Type} (A : OC (QB L) Dig β) (ops : β → List Op) (G : QB L → Dig) :
    CbInXG U (cxV1 tag L h64) (endpointClaim tag L h64 key domain hs hL U) key domain hs hL
        (fun G => let C := shdP_cin Hdr tag
          let eo := epxOps tag L h64 key domain hs hL abRdIn 11 6 (N := 2 ^ 11) (A.runLog G).2 s
          CloseIn (LinearMap.range (encLin (Q := C.Q) C.pts C.form)) 768 (exX eo) (exU eo))
        Vi p n0 rA rH S xJ E R (fun G => jBlockSteps (liftH G) J) (fun G => jStageStepsS (liftH G) Vi p epRoot Vo)
        (fun G => jBlockTower (liftH G) tags cfg (fH (liftH G))) JT l segs Rt A ops G
      = CBOpen.CbInX U tag h64 key domain hs hL s Vi p epRoot Vo n0 rA rH S xJ E R JT J tags cfg fH l segs Rt A ops
        G := by
  unfold CbInXG CBOpen.CbInX
  rw [stInOpenFailG_v1]

end V1

/-! ## 4. Non-vacuity at S's objects -/

section NonVacS

open ZK60.ProtocolClassify (ClsStmt)
open ZK60.B6b.TowerExec (BlockSrc SiteJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SigAd (SigJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWTr (fxCfgS fxRtS fx_hsS fx_hLS fx_hIvS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWEp (endpointClaimS fx_h64S fx_hrSS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (viDS pDS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RelInst (iI)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SaltEpxJ (CloseInJS fx_closeInJS_nil)

/-- **The side event at S's objects**: `CbInXG` at the salted extractor `cxS`, S's input endpoint `endpointClaimS`,
the salted closeness `CloseInJS` at the prover's log, S's deployed IN-C verifier and profile and S's run schedule
`SWTr.fxRtS` (query bound `2^20`), at any block stage, tower and prover. -/
def fxCbS (tag : MTag) (U : GF) (s : ClsStmt Unit) (n0 rA rH S : ℕ)
    (xJ : List (QB (2 ^ 20) × Dig) → Option (List UInt8) → ℕ → GF)
    (B : (QB (2 ^ 20) → Dig) → BlockSteps (SigJ Dig (viDS fxCfgS) (pDS fxCfgS)))
    (BT : (QB (2 ^ 20) → Dig) → ZK60.B6b.BlockTowerIface Tr (BlockSrc × Dig × List Fp2 × Tr) Dig
      (BlockSrc × List Fp2 × List Fp2) (List UInt8))
    (JT : (QB (2 ^ 20) → Dig) → ZK60.B6b.TowerIface Tr (BlockSrc × Dig × List Fp2 × Tr) Dig (List SiteJ) (List UInt8))
    (l : ℕ) (segs : (QB (2 ^ 20) → Dig) → List (List UInt8)) {α : Type} (A : OC (QB (2 ^ 20)) Dig α)
    (ops : α → List Op) (G : QB (2 ^ 20) → Dig) : Prop :=
  CbInXG U (cxS tag (2 ^ 20) fx_h64S)
    (endpointClaimS tag (2 ^ 20) fx_h64S fxCfgS.key fxCfgS.domain fx_hsS fx_hLS fx_hrSS U) fxCfgS.key
    fxCfgS.domain fx_hsS fx_hLS
    (fun G => CloseInJS Unit tag (2 ^ 20) fx_h64S fx_hrSS fxCfgS.key fxCfgS.domain fx_hsS fx_hLS s (wLog A G))
    (viDS fxCfgS) (pDS fxCfgS) n0 rA rH S xJ _ _ B _ BT JT l segs (fxRtS s) A ops G

/-- **Failure control at S**: a prover that asks no query never lands in S's side event (its log is empty, and
`CloseInJS` fails at the empty log), so the event charges only the prover's own openings. -/
theorem fx_cbS_ret (tag : MTag) (U : GF) (s : ClsStmt Unit) (n0 rA rH S : ℕ)
    (xJ : List (QB (2 ^ 20) × Dig) → Option (List UInt8) → ℕ → GF)
    (B : (QB (2 ^ 20) → Dig) → BlockSteps (SigJ Dig (viDS fxCfgS) (pDS fxCfgS)))
    (BT : (QB (2 ^ 20) → Dig) → ZK60.B6b.BlockTowerIface Tr (BlockSrc × Dig × List Fp2 × Tr) Dig
      (BlockSrc × List Fp2 × List Fp2) (List UInt8))
    (JT : (QB (2 ^ 20) → Dig) → ZK60.B6b.TowerIface Tr (BlockSrc × Dig × List Fp2 × Tr) Dig (List SiteJ) (List UInt8))
    (l : ℕ) (segs : (QB (2 ^ 20) → Dig) → List (List UInt8)) (G : QB (2 ^ 20) → Dig) :
    ¬ fxCbS tag U s n0 rA rH S xJ B BT JT l segs (OC.ret () : OC (QB (2 ^ 20)) Dig Unit) (fun _ => []) G := by
  rintro ⟨-, -, hcl, -⟩
  exact fx_closeInJS_nil tag (2 ^ 20) fx_h64S fxCfgS.key fxCfgS.domain fx_hsS fx_hLS Unit fx_hrSS s hcl

/-- Premises: `hIv` at S's stage family (the cover's stage premise at S's objects). Honest (failure control): S's side
event is empty at a prover that asks no query, at every stage header, block stage and tower (`fx_cbS_ret`). -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ClsStmt Unit
  premises s := ∀ (G : QB (2 ^ 20) → Dig) seg t t' recs pend br,
      (iI (Vi := viDS fxCfgS) (p := pDS fxCfgS) (L := 2 ^ 20) (fxCfgS.pubAt s) G).inC seg t
        = some (t', recs, pend, br) →
      ∃ e, jIncVerify (liftH G) (viDS fxCfgS) e seg.1 t = .ok ((recs, pend), t')
  honestAccepts s := ∀ (tag : MTag) (U : GF) (n0 rA rH S : ℕ)
    (xJ : List (QB (2 ^ 20) × Dig) → Option (List UInt8) → ℕ → GF)
    (B : (QB (2 ^ 20) → Dig) → BlockSteps (SigJ Dig (viDS fxCfgS) (pDS fxCfgS)))
    (BT : (QB (2 ^ 20) → Dig) → ZK60.B6b.BlockTowerIface Tr (BlockSrc × Dig × List Fp2 × Tr) Dig
      (BlockSrc × List Fp2 × List Fp2) (List UInt8))
    (JT : (QB (2 ^ 20) → Dig) → ZK60.B6b.TowerIface Tr (BlockSrc × Dig × List Fp2 × Tr) Dig (List SiteJ) (List UInt8))
    (l : ℕ) (segs : (QB (2 ^ 20) → Dig) → List (List UInt8)) (G : QB (2 ^ 20) → Dig),
    ¬ fxCbS tag U s n0 rA rH S xJ B BT JT l segs (OC.ret () : OC (QB (2 ^ 20)) Dig Unit) (fun _ => []) G

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨⟨(), zeroDig, 0⟩, fx_hIvS _, fun tag U => fx_cbS_ret tag U _⟩

end NonVacS

end ZK60.Lib.SegmentRun.JRunSoundClosure.SWStg
