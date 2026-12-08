/-
Profile J v2 (D109), the S bundle's item 4 (IN-C covers), part 21: **the zero cover at S's salted input endpoint**
(the twin of `ZeroClJ.cbInSd_coverZ`).

* **`cbInSd_coverZS`**: `SWStg.cbInSd_coverT`'s shape at S's endpoint (`SWEp.endpointClaimS`, `epUxVS … 6`) with the
  refused stage relation replaced by the refused salted zero condition `JEpLinkSU.ZeroInJS` at the window log: the
  non-zero word past the tokens dooms IN-C (`SWZd.jz_doom_runT`), and the doom lands in the slots + define window
  event or in `SWStg.CbInXG` through `SWCvD.stInSDCoverD`. With `SWStg.cbInSd_coverT` at the same endpoint, these are
  the two covers `SWInC.hcInSd_A` combines into the bundle's `hcInSd` at `FinalSJ.InSatA`.

Named premises: `cbInSd_coverT`'s, minus `tokX`, `hXIp` and the six the zero doom does not read (`hPV`, `hE`, `hd0`,
`hbosP`, `hTP`, `hkP`), plus the statement `s` and the header identity `hhdr`
(`Rt.hdr = clsHdrOf hw s`, `rfl` at `FarDepSJ.jRtIVL`); none carries a conclusion. No CloseIn premise is used by the
doom (the closeness `Cl` only enters the side event).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`), at S's run schedule (`SWTr.fxRtS`): `hIv` and `hhdr` hold; the start
bound holds at `33`, not at `34`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWStg
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWZd
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWCvD
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SWZc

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
open ZK60.Lib.SegmentRun.JTowerSound.BindEvJ (evWin)
open ZK60.B6b.TowerExec (BlockCfg FirstBlock Role)
open Code
open scoped ENNReal
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWStg (CbInXG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWCvD (stInSDCoverD)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWZd (jz_doom_runT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWEp (epUxVS endpointClaimS endpointClaimS_spec endpointClaimS_loc)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.RunDoom (jcsfF0)
open ZK60.Lib.SegmentRun.JPrivacy.JEpLinkU (jZero)
open ZK60.Lib.SegmentRun.JPrivacy.JEpLinkSU (jOpsS ZeroInJS)

section InC

variable {K : Type} [Field K] [Algebra GF K] [Fintype K] [DecidableEq K] {L : ℕ}
variable {SrcC FP Blk WideClaims JointProof : Type}

/-- **THE ZERO COVER AT S'S SALTED ENDPOINT, CLOSENESS PER ORACLE** (`ZeroClJ.cbInSd_coverZ`'s twin at any stage
family, block stage and tower and extractor, at the salted input endpoint): under `Cl G`, an accepted run with a true
census at the window log, a refused salted zero condition `ZeroInJS` at the window log and no IN-C LogUp event give the
slots + define window's event or `CbInXG` (the same side event as `cbInSd_coverT`'s). -/
theorem cbInSd_coverZS (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (hL20 : 2 ^ 20 ≤ L) (hL64 : L < 2 ^ 64) (U : K)
    (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (hU : U ^ 2 = algebraMap GF K 7) (tag : MTag) (h64 : 64 ≤ L) (hrS : 32 + 8 * 6 ≤ L) (xE : ColEx L)
    (Rp : ZK60.RunShape.ClassifyRunPublicP shieldS0) (P0 : Block.BlockParams) (Vi : IncV)
    (p : RtPart) (cx0 : IncCtx)
    (Epad : Fin Rp.inp.V → (Fin 12 → Bool) → GF)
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
    (Rt : JRt key domain L E R I) {Hdr : Type} (hw : Hdr → ClsHdrW) (s : ClsStmt Hdr) (hhdr : Rt.hdr = clsHdrOf hw s)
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
    (h3 : 3 < P0.geom.slots.length) (hd1 : 0 < P0.draws 1) (hd2 : 0 < P0.draws 2)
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
    (hep : Vi.pub.epLogN = 8) (hpow : 2 ^ clog2 Vi.pub.inEpWords = Vi.pub.inEpWords)
    (hlw8 : clog2 Vi.pub.inEpWords = 8)
    (hn0 : n0 ≤ Rt.hdr.length + 4 + 20) (eI : ℕ)
    (Rk : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] {ι : Type} (st : ι → QB L)
    (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none) (hk : Ks key)
    (off : Option Dig → UInt64) (hoff : off key = 0) (cIn : ℕ) (tl : List ℕ) (h64c : cIn + 1091 < 2 ^ 64)
    (hW : ∀ k, 0 < wRunJ cIn tl k) (hW64 : ∀ k, wRunJ cIn tl k ≤ 2 ^ 64)
    (s1 s2 emax : ℕ) (hs1 : s1 < Rt.hdr.length + 4 + (7 + 15)) (h2 : s2 ≤ Rt.hdr.length + 4 + (7 + 15))
    (Cl : (QB L → Dig) → Prop)
    {W α β : Type} {Wd : Wins W ι (ItF Rk Ks L) (QB L) Dig α} (Ap : OC (QB L) Dig α) (f : α → β)
    (ops : β → List Op) (w : W)
    (hwd : IsStSDWin U Rk Ks st key hk domain hs hL off 0 (wRunJ cIn tl) P0 15 (Rt.hdr.length + 4) stgHostIn
      (sshΦICG U hbij xE P0 Vi n0 (Rt.hdr.length + 4) 15 ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH
        (jCsIOI U jcsEv xJ Rt.rootPos (endpointClaimS tag L h64 key domain hs hL hrS U)))
      sshDgI
      (stgFstICG U hbij xE P0 (vdWin Vi) n0 (Rt.hdr.length + 4) 15 ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH
        S (jCsIOI U jcsEv xJ Rt.rootPos (endpointClaimS tag L h64 key domain hs hL hrS U))) s1 emax Wd Ap f ops w)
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
      ¬ ZeroInJS Hdr tag L h64 hrS key domain hs hL s (wLog (Ap.bind (fun a => OC.ret (f a))) G) →
      ¬ EvStLkJ U Rk key domain hs hL 0 (wRunJ cIn tl) (fun ch => Vi.bp (incCtx Vi.pub ch)) 15 (Rt.hdr.length + 4)
        (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero)) eI
        (jcsi_ΛIG U xE Rp.inp Vi.pub Epad (Rt.hdr.length + 4) xJ Rt.rootPos) s2
        (Ap.bind (fun a => OC.ret (f a))) ops G →
      evWin (forestJ Rk Ks L st hinj hst) (stepsF Rk Ks L off (wRunJ cIn tl) hW hW64) Wd Ap chs w G
        ∨ CbInXG U xE (endpointClaimS tag L h64 key domain hs hL hrS U) key domain hs hL Cl Vi p n0 rA rH S xJ E R B I BT JT l segs Rt
          (Ap.bind (fun a => OC.ret (f a))) ops G := by
  intro G hcl hacc hcen hnot hnl
  obtain ⟨T⟩ := ZK60.J.accept_trace _ _ _ _ _ _ _ _ hacc
  obtain ⟨rest, hrest, hops⟩ := hopsA G T
  have hok : StpOK (fun c => wRunJ cIn tl (c + 0)) 0
      (opsStps (ops ((Ap.bind (fun a => OC.ret (f a))).run G))) := cbIn_hok cIn tl _ (hsqA G) h64c
  have hX := cbX_ret xJ (Exec.Block.absOfC (chainEncB key domain hs L hL)) Ap f E R segs
  obtain ⟨k, i, hnt, hnz⟩ : ∃ (k : Fin 1) (i : Fin (2 ^ 8)), (¬ ∃ t, shdP_epPos t = (k, i)) ∧
      ((shdP_cin Hdr tag).decodeIn
        (jOpsS Hdr tag L h64 hrS key domain hs hL (wLog (Ap.bind (fun a => OC.ret (f a))) G) s) 768).1
        ((shdP_cin Hdr tag).place k) i ≠ 0 := by
    by_contra hn
    apply hnot
    unfold ZeroInJS jZero
    intro k i hk
    by_contra h0
    exact hn ⟨k, i, hk, h0⟩
  have hRD := jz_doom_runT key domain hs hL hL20 U hbij hU tag h64 hrS xE Rp P0 Vi p cx0 Epad n0 rA rH xJ hIv Rt hw s
    hhdr hin hm hP hgt (fun ch k hk' => (hgeomS ch k hk').1) h3.le hlt htok hep hpow hlw8 (fun _ => [])
    (jcsfF0 U P0 (fun _ => [])) eI (wLog (Ap.bind (fun a => OC.ret (f a)))) T (hcanT G T) rest hrest k i hnt hnz
  rcases stInSDCoverD key domain hs hL hL20 U hbij hU xE Rp P0 Vi p Epad n0 rA rH S hrA xJ Rt
    hP hgt (fun ch k hk' => (hgeomS ch k hk').1) h3 hd1 hd2 hN hN64 hti hvoc htB hbIn hGb hlt hlt12 hlc
    hbos hkap hns hVV hEmb hvP hV htok hcq hn0 eI Rk 0 (wRunJ cIn tl) s1 s2
    (Nat.le_of_lt hs1) h2 (Ap.bind (fun a => OC.ret (f a))) ops T rest hrest hops hok (hlabA G)
    (endpointClaimS tag L h64 key domain hs hL hrS U) (epUxVS tag L h64 key domain hs hL 6 hrS)
    (endpointClaimS_spec tag L h64 key domain hs hL hrS U)
    (fun _ hn => endpointClaimS_loc tag L h64 key domain hs hL hrS U hn) hRD hnl with h | h
  · left
    unfold evWin
    exact stSDPlug_ev (hinj := hinj) (hst := hst) (hW := hW) (hW64 := hW64) hU hL64 (by omega) hoff hP hgt hgeomS
      hhost (stDef_ws P0 15 (Rt.hdr.length + 4) _ _ _ s1 hs1) (stDef_wk P0 15 (Rt.hdr.length + 4) s1 hs1) hwd chs G h
  · right
    refine ⟨hacc, ?_, hcl, h⟩
    rw [hX]
    exact hcen

end InC

/-! ## Non-vacuity at S's run schedule -/

section NonVacS

open ZK60.ProtocolClassify (ClsStmt)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWTr (fxCfgS fxRtS fx_hIvS fxRtS_hdr fxRtS_inLen)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (viDS pDS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RelInst (iI)

/-- **Fixture at S's schedule**: the zero cover's slots + define start bound `s1 < Rt.hdr.length + 4 + (7 + 15)` holds at
`33` and fails at `34` (S's header `8`). -/
theorem fx_s1S (s : ClsStmt Unit) :
    33 < (fxRtS s).hdr.length + 4 + (7 + 15) ∧ ¬ 34 < (fxRtS s).hdr.length + 4 + (7 + 15) := by
  rw [fxRtS_hdr]; norm_num

/-- Premises: `hIv` at S's stage family and `hhdr` at S's run schedule. Honest: the zero cover's start bound holds at
`33` and fails at `34`. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ClsStmt Unit
  premises s := (∀ (G : QB (2 ^ 20) → Dig) seg t t' recs pend br,
      (iI (Vi := viDS fxCfgS) (p := pDS fxCfgS) (L := 2 ^ 20) (fxCfgS.pubAt s) G).inC seg t
        = some (t', recs, pend, br) →
      ∃ e, jIncVerify (liftH G) (viDS fxCfgS) e seg.1 t = .ok ((recs, pend), t'))
    ∧ (fxRtS s).hdr = clsHdrOf fxCfgS.hw s
  honestAccepts s := 33 < (fxRtS s).hdr.length + 4 + (7 + 15) ∧ ¬ 34 < (fxRtS s).hdr.length + 4 + (7 + 15)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨⟨(), zeroDig, 0⟩, ⟨fx_hIvS _, rfl⟩, fx_s1S _⟩

end NonVacS

end ZK60.Lib.SegmentRun.JRunSoundClosure.SWZc
