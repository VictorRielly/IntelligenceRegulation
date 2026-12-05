/-
D102 step 7, J7 closure B (item 2, the stage windows under the run rule): **IN-C's two windows and the census window
at the run rule `CBHdrJ.wRunJ cIn tl` (offset `0`), in the shape `FinJH.jrun_JH` names** (`hcInLk`, `hcInSd`,
`hcCen`).

IN-C's operations come before every wide run of the run rule (block `0`'s `M` counter is `cIn + 822`), so the window
cores' stage plug-ins (`WinStL`, generic in the step rule `Wf` and its offset `o`) apply at `Wf := wRunJ cIn tl`,
`o := 0` unchanged; their one rule-dependent premise, the step parse `hok`, holds by `cbIn_hok`:

* **`cbIn_hok`**: operations with at most `cIn + 822` squeezes are well stepped under the run rule from counter `0`
  (`CBHdr.hdr_stpOK` with no earlier block);
* `cbX_ret`: J's matrix read at the window prover `Ap.bind (ret ∘ f)`'s log is `CBIO.jcXW` at the run prover `Ap`
  (the two logs are equal, `CBKind.cbRet_log`);
* **`cbStLk_cover`** (`hcInLk`, and OUT-C's `hcOutLk` once OUT-C's window exists): a stage LogUp window's event
  `WinStL.EvStLkJ` at the window prover is `BindEvJ.evWin` of the window (`WinStL.stLkPlug_ev`), side event none;
* **`cbInSd_cover`** (`hcInSd`): on an accepted run with J's census true of `jcXW … Ap`, a refused IN-C relation
  without the LogUp window's event gives `evWin` of IN-C's slots + define window (`WinCvStL.stInSDCover`, then
  `WinStL.stSDPlug_ev`) or the side event `CBOpen.CbInX` (bounded by `CBOpen.cbIn_open_bound`);
* the census window (`IsCenWin`: never escaped, no range, cap `0`): its plug-ins `cen_round`, `cen_stab`, `cen_cov`,
  `cen_e`, and **`cbCen_cover`** (`hcCen`, side event `CenX`: the run accepts and the census fails, i.e. J's joint
  tower's failure, whose bound is the joint tower's (`Adv.jrun_knowledge_oc`'s `hFirstJ` / `hLaterJ` form)).

Named premises (none carries a conclusion): `WinCvStL.stInSDCover`'s instance premises unchanged; at every oracle the
window prover's operations are J's through IN-C followed by a tail within `L` (`hopsA`, the closure lane's replay value
equation at block `0`'s projection), IN-C's core canonical (`hcanT`), at most `cIn + 822` squeezes (`hsqA`), no rekey
label (`hlabA`), `CloseIn` at the window log (`hcl`, ruling (c)); the window data `IsStLkWin` / `IsStSDWin`; the
define-hosting map `hhost`, slot geometry within `L` (`hgeomS`), `s1 < H + 22`, `s2 ≤ H + 22`.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the run rule is `1` at counter `0` for every `cIn` (`fx_hok`: one squeeze
is well stepped) and the census window's event is empty (`fx_cen`); failure fixture `fx_hok_fail`: at `cIn = 0` the
run rule is `48` at block `0`'s row run (counter `823`), so `823 + 1` single squeezes are NOT well stepped: the squeeze
bound `hsqA` is load-bearing. No new probability bound (the side events' bounds are `CBOpen`'s).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.CBOpen
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.CBIO
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.CBKind
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.CBHdrJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.WinCvStL
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.WinStJ
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.CBStg

open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound ZK60.TokenRun ZK60.Assembly ZK60.StageX
open ZK60.ProtocolClassify ZK60.Exec.StageV ZK60.Exec.StageCheck
open ZK60.Circuit (GF gP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.J ZK60.J.Run ZK60.J.Blk ZK60.Exec.Block
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages (jcsInRel jcsEv jcsPix0)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.RunEp (endpointClaim)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.InCSat (jcsi_ΛI)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (Wins runF ChainEncF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt (stepsF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF forestJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinCvSt (wLog)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinStL (IsStLkWin IsStSDWin EvStLkJ EvStSDJ stLkPlug_ev stSDPlug_ev)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinStJ (stDef_ws stDef_wk)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinCvStL (stInSDCover)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBRun (wRun pfxJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBHdr (BOk hdr_stpOK)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBHdrJ (gsJ wRunJ pfxJ_J)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBIO (jcXW jcLgW)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBKind (cbRet_log)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBOpen (CbInX)
open ZK60.Lib.SegmentRun.JTowerSound.BindEvJ (evWin)
open ZK60.B6b.TowerExec (BlockCfg FirstBlock Role)
open Code
open scoped ENNReal

/-! ## 1. IN-C's step parse under the run rule, and the matrix at the window prover -/

section Hok

/-- **IN-C IS WELL STEPPED UNDER THE RUN RULE**: operations with at most `cIn + 822` squeezes (block `0`'s first gap)
parse into single steps from counter `0` (`CBHdr.hdr_stpOK` with no earlier block). -/
theorem cbIn_hok (cIn : ℕ) (tl : List ℕ) (q : List Op) (hq : sqN q ≤ cIn + 822) (h64 : cIn + 1091 < 2 ^ 64) :
    StpOK (fun c => wRunJ cIn tl (c + 0)) 0 (opsStps q) := by
  have hb : BOk 156 (gsJ cIn) [] := ⟨Nat.zero_le _, fun i hi => absurd hi (by simp)⟩
  have h := hdr_stpOK 23 156 (gsJ cIn) tl (by norm_num) [] hb (by rw [List.length_nil, CBHdrJ.gsJ_length]; norm_num) q hq
    (by rw [List.length_nil, pfxJ_J cIn 1 (by norm_num)]; simpa using h64)
  rw [List.flatMap_nil, List.nil_append] at h
  exact h

variable {L : ℕ}

/-- **J's matrix read at the window prover `Ap.bind (ret ∘ f)` is `CBIO.jcXW` at `Ap`** (equal logs). -/
theorem cbX_ret {K α β : Type} {SrcC Bytes InSeg OutSeg Blk WideClaims JointProof : Type}
    (xJ : List (QB L × Dig) → Option (List UInt8) → ℕ → K) (absOf : QB L → Option (List UInt8))
    (Ap : OC (QB L) Dig α) (f : α → β)
    (E : (QB L → Dig) → ZK60.J.Entry (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof))
    (R : (QB L → Dig) → ZK60.J.RunSteps (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof))
    (segs : (QB L → Dig) → List Bytes) :
    jcXr xJ absOf (wLog (Ap.bind (fun a => OC.ret (f a)))) E R segs = jcXW xJ absOf Ap E R segs := by
  have h : wLog (Ap.bind (fun a => OC.ret (f a))) = jcLgW Ap := funext (fun G => cbRet_log Ap f G)
  rw [h]
  rfl

end Hok

/-! ## 2. The stage LogUp windows' cover -/

section Lk

variable {K : Type} [Field K] [Algebra GF K] (U : K) (R : List UInt8 → Bool) (Ks : Option Dig → Prop)
  [DecidablePred Ks] {L : ℕ}
variable {ι : Type} (st : ι → QB L) (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none)
  (kS : Option Dig) (hk : Ks kS) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
  (hL : (startMsg domain).length ≤ L) (off : Option Dig → UInt64) (o : UInt64) (Wf : UInt64 → ℕ)
  (hW : ∀ k, 0 < Wf k) (hW64 : ∀ k, Wf k ≤ 2 ^ 64) (Pof : List Fp2 → Block.BlockParams)
  (m hdrLen : ℕ) (bgaOf : List Fp2 → Fp2 × Fp2 × Fp2) (e : ℕ) (Λ : StgVw L → List (List UInt8 × K) → Prop)
  (s0 emax : ℕ)

/-- **A STAGE LOGUP WINDOW'S COVER** (`hcInLk`; OUT-C's `hcOutLk` once its window exists): the LogUp window's event
`EvStLkJ` at the window prover `Ap.bind (ret ∘ f)` is `evWin` of the window on the run prover `Ap`; any side event
`Xw` (at J: `False`). -/
theorem cbStLk_cover (hL64 : L < 2 ^ 64) (hoff : off kS = o) (hws : s0 < hdrLen + 4) {W α β : Type}
    {Wd : Wins W ι (ItF R Ks L) (QB L) Dig α} {Ap : OC (QB L) Dig α} {f : α → β} {ops : β → List Op} {w : W}
    (hw : IsStLkWin U R Ks st kS hk domain hs hL off o Wf m hdrLen e Λ s0 emax Wd Ap f ops w)
    (chs : α → List (ι × List (ItF R Ks L))) (Pre Xw : (QB L → Dig) → Prop) :
    ∀ G, Pre G → EvStLkJ U R kS domain hs hL o Wf Pof m hdrLen bgaOf e Λ s0 (Ap.bind (fun a => OC.ret (f a))) ops G →
      evWin (forestJ R Ks L st hinj hst) (stepsF R Ks L off Wf hW hW64) Wd Ap chs w G ∨ Xw G := by
  intro G _ hev
  left
  unfold evWin
  exact stLkPlug_ev (hinj := hinj) (hst := hst) (hW := hW) (hW64 := hW64) hL64 hoff hws hw chs G hev

end Lk

/-! ## 3. IN-C's slots + define window's cover -/

section InC

variable {K : Type} [Field K] [Algebra GF K] [Fintype K] [DecidableEq K] {L : ℕ}
variable {SrcC FP Blk WideClaims JointProof : Type} {Hdr : Type}

local notation "CinJu" tag => epTokenCommit (St := ClsStmt Hdr) 6 1 shdP_epPos_injective shdP_epPlace
    (epxMsg 6 1 shdP_epPlace shdP_epPos) (epxMsg_place 6 1 shdP_epPlace shdP_epPos shdP_epPlace_injective)
    EpxSalt.pads EpxSalt.salts EpxSalt.paths (ClsStmt.inRoot (Hdr := Hdr)) tag

/-- **`hcInSd` UNDER THE RUN RULE**: on an accepted run with J's census true of `jcXW … Ap` (the matrix read at the run
prover's log), a refused IN-C relation (read at the window prover `Ap.bind (ret ∘ f)`'s log) without the LogUp window's
event gives `evWin` of IN-C's slots + define window `w` on the run prover, or the side event `CBOpen.CbInX` at the
window prover. The step rule is `wRunJ cIn tl` at offset `0`. -/
theorem cbInSd_cover (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (hL20 : 2 ^ 20 ≤ L) (hL64 : L < 2 ^ 64) (U : K)
    (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (hU : U ^ 2 = algebraMap GF K 7) (tag : MTag) (h64 : 64 ≤ L)
    (Rp : ZK60.RunShape.ClassifyRunPublicP shieldS0) (hPV : Rp.inp.Valid) (P0 : Block.BlockParams) (Vi : IncV)
    (p : RtPart) (cx0 : IncCtx) (epRoot : Dig) (Vo : OutcV)
    (Epad : Fin Rp.inp.V → (Fin 12 → Bool) → GF)
    (hE : ∀ (j : Fin Rp.inp.V) (i : shieldS0.Wid), Epad j (msbBits 12 i.val) = (Rp.inp.emb j i : GF))
    (n0 rA rH S : ℕ) (hrA : rA = 41)
    (xJ : List (QB L × Dig) → Option (List UInt8) → ℕ → K)
    (E : (QB L → Dig) → Entry (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof))
    (R : (QB L → Dig) → RunSteps (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof))
    (JT : (QB L → Dig) → ZK60.B6b.TowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig WideClaims JointProof)
    (J : ℕ → JParams SrcC FP) (tags : Role → MTag) (cfg : BlockCfg) (fH : (HIn → Dig) → SrcC → FirstBlock FP)
    (l : ℕ) (segs : (QB L → Dig) → List (List UInt8))
    (Rt : JRt key domain L E R (fun G => jStageStepsS (liftH G) Vi p epRoot Vo))
    (hw : Hdr → ClsHdrW) (s : ClsStmt Hdr) (hhdr : Rt.hdr = clsHdrOf hw s)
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
    {W α β : Type} {Wd : Wins W ι (ItF Rk Ks L) (QB L) Dig α} (Ap : OC (QB L) Dig α) (f : α → β)
    (ops : β → List Op) (w : W) (mS : ℕ → ℕ)
    (hwd : IsStSDWin U Rk Ks st key hk domain hs hL off 0 (wRunJ cIn tl) P0 15 (Rt.hdr.length + 4) stgHostIn
      (sshΦIC U hbij tag h64 P0 Vi n0 (Rt.hdr.length + 4) 15 ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH
        (jCsIOI U jcsEv xJ Rt.rootPos (endpointClaim tag L h64 key domain hs hL U)))
      sshDgI
      (stgFstIC U hbij tag h64 P0 (vdWin Vi) n0 (Rt.hdr.length + 4) 15 ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH
        S (jCsIOI U jcsEv xJ Rt.rootPos (endpointClaim tag L h64 key domain hs hL U))) s1 emax Wd Ap f ops w)
    (chs : α → List (ι × List (ItF Rk Ks L)))
    (hcanT : ∀ G (T : JTrace E R (fun G => jStageStepsS (liftH G) Vi p epRoot Vo) JT J tags cfg (fH (liftH G)) l
      segs G), Block.CoreCanon T.inSeg.1.core)
    (hopsA : ∀ G (T : JTrace E R (fun G => jStageStepsS (liftH G) Vi p epRoot Vo) JT J tags cfg (fH (liftH G)) l
      segs G), ∃ rest : List Op, (∀ op ∈ rest, op.len ≤ L)
        ∧ ops ((Ap.bind (fun a => OC.ret (f a))).run G) = Rt.preOps mS T 0 ++ rest)
    (hsqA : ∀ G, sqN (ops ((Ap.bind (fun a => OC.ret (f a))).run G)) ≤ cIn + 822)
    (hlabA : ∀ G lb x, Op.absorb lb x ∈ ops ((Ap.bind (fun a => OC.ret (f a))).run G) → Rk lb = false)
    (hcl : ∀ G, let C := shdP_cin Hdr tag
           let ops := epxOps tag L h64 key domain hs hL abRdIn 11 6 (N := 2 ^ 11)
             (wLog (Ap.bind (fun a => OC.ret (f a))) G) s
           CloseIn (LinearMap.range (encLin (Q := C.Q) C.pts C.form)) 768 (exX ops) (exU ops)) :
    ∀ G, RunAcc E R (fun G => jBlockSteps (liftH G) J) (fun G => jStageStepsS (liftH G) Vi p epRoot Vo)
        (fun G => jBlockTower (liftH G) tags cfg (fH (liftH G))) JT l segs G →
      CensusOK E R (fun G => jBlockSteps (liftH G) J) (fun G => jStageStepsS (liftH G) Vi p epRoot Vo)
        (fun G => jBlockTower (liftH G) tags cfg (fH (liftH G))) JT l segs U jcsEv
        (jcXW xJ (Exec.Block.absOfC (chainEncB key domain hs L hL)) Ap E R segs) G →
      ¬ jcsInRel Rp (Exec.Block.Join.W16.piB K) jcsPix0
        (fun G t => ((CinJu tag).decodeIn
          (fun j => epxAt tag L h64 key domain hs hL abRdIn 11 6 s.inRoot
            (wLog (Ap.bind (fun a => OC.ret (f a))) G) j.val) 768).1
          ((CinJu tag).place (shdP_epPos t).1) (shdP_epPos t).2)
        (jcXr xJ (Exec.Block.absOfC (chainEncB key domain hs L hL)) (wLog (Ap.bind (fun a => OC.ret (f a)))) E R
          segs) G →
      ¬ EvStLkJ U Rk key domain hs hL 0 (wRunJ cIn tl) (fun ch => Vi.bp (incCtx Vi.pub ch)) 15 (Rt.hdr.length + 4)
        (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero)) eI
        (jcsi_ΛI U tag h64 Rp.inp Vi.pub Epad (Rt.hdr.length + 4) xJ Rt.rootPos) s2
        (Ap.bind (fun a => OC.ret (f a))) ops G →
      evWin (forestJ Rk Ks L st hinj hst) (stepsF Rk Ks L off (wRunJ cIn tl) hW hW64) Wd Ap chs w G
        ∨ CbInX U tag h64 key domain hs hL s Vi p epRoot Vo n0 rA rH S xJ E R JT J tags cfg fH l segs Rt
          (Ap.bind (fun a => OC.ret (f a))) ops G := by
  intro G hacc hcen hnot hnl
  obtain ⟨T⟩ := ZK60.J.accept_trace _ _ _ _ _ _ _ _ hacc
  obtain ⟨rest, hrest, hops⟩ := hopsA G T
  have hok : StpOK (fun c => wRunJ cIn tl (c + 0)) 0
      (opsStps (ops ((Ap.bind (fun a => OC.ret (f a))).run G))) := cbIn_hok cIn tl _ (hsqA G) h64c
  have hX := cbX_ret xJ (Exec.Block.absOfC (chainEncB key domain hs L hL)) Ap f E R segs
  rcases stInSDCover key domain hs hL hL20 U hbij hU tag h64 Rp hPV P0 Vi p cx0 epRoot Vo Epad hE n0 rA rH S hrA xJ
    Rt hw s hhdr hin hm hP hgt (fun ch k hk' => (hgeomS ch k hk').1) h3 hd0 hd1 hd2 hN hN64 hti hvoc htB hbIn hGb
    hlt hlt12 hlc hbos hkap hns hVV hEmb hvP hV htok hcq hbosP hTP hkP hep hpow hlw8 hn0 eI Rk 0 (wRunJ cIn tl) s1
    s2 (Nat.le_of_lt hs1) h2 (Ap.bind (fun a => OC.ret (f a))) ops mS T (hcanT G T) rest hrest hops hok (hlabA G)
    (hcl G) hnot hnl with h | h
  · left
    unfold evWin
    exact stSDPlug_ev (hinj := hinj) (hst := hst) (hW := hW) (hW64 := hW64) hU hL64 (by omega) hoff hP hgt hgeomS
      hhost (stDef_ws P0 15 (Rt.hdr.length + 4) _ _ _ s1 hs1) (stDef_wk P0 15 (Rt.hdr.length + 4) s1 hs1) hwd chs G h
  · right
    refine ⟨hacc, ?_, hcl G, h⟩
    rw [hX]
    exact hcen

end InC

/-! ## 4. The census window -/

section Cen

variable {W ι It Q D α : Type}

/-- **Window `w` IS the census window** (data equations only): never escaped (its state always holds), no range, no
heads, cap `0`. The census's failure is the side event `Xw` of the census window. -/
structure IsCenWin (Wd : Wins W ι It Q D α) (w : W) : Prop where
  St_eq : Wd.St w = fun _ _ => True
  inW_eq : Wd.inW w = fun _ => False
  s_eq : Wd.s w = 0
  heads_eq : Wd.heads w = fun _ => []
  e_eq : Wd.e w = fun _ _ => 0

variable {Wd : Wins W ι It Q D α} {w : W}

/-- `hround` at the census window (its state never fails). -/
theorem cen_round (hw : IsCenWin Wd w) (P : List (Q × D)) (τ : List (It × D)) (h : ¬ Wd.St w P τ) : False := by
  rw [hw.St_eq] at h
  exact h trivial

/-- `hstab` at the census window. -/
theorem cen_stab (hw : IsCenWin Wd w) (P P' : List (Q × D)) (τ : List (It × D)) :
    Wd.St w P τ ↔ Wd.St w P' τ := by
  rw [hw.St_eq]

/-- `hcov` at the census window (no heads). -/
theorem cen_cov (hw : IsCenWin Wd w) (a : α) (pre : List It) (it : It) (post : List It)
    (h : Wd.heads w a = pre ++ it :: post) : False := by
  rw [hw.heads_eq] at h
  simp at h

/-- The census window's cap is `0`. -/
theorem cen_e (hw : IsCenWin Wd w) (τ : List (It × D)) (it : It) : Wd.e w τ it ≤ 0 := by
  rw [hw.e_eq]

/-- The census window is in no step's range (so `hdis` / `eF` never see it). -/
theorem cen_inW (hw : IsCenWin Wd w) (its : List It) : ¬ Wd.inW w its := by
  rw [hw.inW_eq]
  exact id

variable (C : ChainEncF ι It Q D) (Stp : Steps It) (A : OC Q D α) (chs : α → List (ι × List It))

/-- The census window's event is empty. -/
theorem cen_ev (hw : IsCenWin Wd w) (G : Q → D) : ¬ evWin C Stp Wd A chs w G := by
  intro h
  unfold evWin at h
  rw [hw.St_eq] at h
  exact h.1 trivial

/-- **`hcCen`**: the census's failure on an accepted run is the census window's side event `Acc ∧ ¬ Cen` (any
acceptance `Acc`, any census predicate `Cen`). -/
theorem cbCen_cover (Acc Cen : (Q → D) → Prop) :
    ∀ G, Acc G → Acc G → ¬ Cen G → evWin C Stp Wd A chs w G ∨ (Acc G ∧ ¬ Cen G) :=
  fun _ h _ hn => Or.inr ⟨h, hn⟩

end Cen

/-! ## Non-vacuity -/

section NonVac

/-- One squeeze is well stepped under the run rule at every `cIn` (the premise `hsqA` is satisfiable). -/
theorem fx_hok (cIn : ℕ) (h64 : cIn + 1091 < 2 ^ 64) :
    StpOK (fun c => wRunJ cIn [] (c + 0)) 0 (opsStps [Op.squeeze]) :=
  cbIn_hok cIn [] [Op.squeeze] (by simp [sqN]) h64

/-- **Failure fixture**: at `cIn = 0` the run rule is `48` at block `0`'s row run (counter `823`), so
`824` single squeezes are not well stepped: the squeeze bound `hsqA` is load-bearing. -/
theorem fx_hok_fail : wRunJ 0 [] (UInt64.ofNat 823 + 0) = 48 := by
  rw [UInt64.add_zero]
  unfold wRunJ
  rw [CBRun.wRun_blk 23 156 (gsJ 0) [] (by norm_num) 0 (by decide) _ (by rw [pfxJ_J 0 0 (by norm_num)]; norm_num)
    (by rw [CBHdrJ.cMJ_J 0 0 (by norm_num)]; norm_num) (by norm_num), CBHdrJ.cMJ_J 0 0 (by norm_num)]
  rfl

/-- The census window family at a unit window type. -/
def fxCenWd : Wins Unit Unit Unit Unit Unit Unit where
  root _ := ()
  inW _ _ := False
  St _ _ _ := True
  s _ := 0
  heads _ _ := []
  e _ _ _ := 0

theorem fxCen_is : IsCenWin fxCenWd () := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The component's non-vacuity (gate convention): the run rule's single-squeeze parse, the census window inhabited;
failure: the run rule is `48` inside block `0`'s row run. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := StpOK (fun c => wRunJ 0 [] (c + 0)) 0 (opsStps [Op.squeeze]) ∧ IsCenWin fxCenWd ()
  honestAccepts _ := wRunJ 0 [] (UInt64.ofNat 823 + 0) = 48 ∧ wRunJ 0 [] (UInt64.ofNat 823 + 0) ≠ 1

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), ⟨fx_hok 0 (by norm_num), fxCen_is⟩, fx_hok_fail, by rw [fx_hok_fail]; decide⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.CBStg
