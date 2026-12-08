/-
Profile J v2 (D109), the S bundle's item 4 (IN-C covers), part 16: **IN-C's union cover at ANY block stage and block
tower** (the trace-generic twin of `SWCvU`).

* **`stInUCoverT`**: `SWCvU.stInUCoverT` with the trace `T : RunTrace (E G) (R G) Bk (I G) BT (JT G) l (segs G)` at any
  block stage and tower and the run's prefix `SWTr.pre0T Rt T` (S's trace is `SBTrace.JTraceG` at `laterChainR lrV2`).
  Proof unchanged except for `SWTr.jcsp_fit0T`.

Premises: `SWCvU`'s, none added. Non-vacuity (`nonVacuitySpec`, `nonVacuity`), at S's run schedule (`SWTr.fxRtS`):
`hIv` holds at S's stage family; the start bound holds at `612`, not at `613`; the stage header sits at `12`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWRdT
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWCvU
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.WinCvStU

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SWCvUT

open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound ZK60.TokenRun ZK60.Assembly ZK60.StageX
open ZK60.ProtocolClassify ZK60.Exec.StageV ZK60.Exec.StageCheck
open ZK60.Circuit (GF gP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.J ZK60.J.Run ZK60.J.Blk ZK60.Exec.Block
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages (jcsInRel jcsOutRel jcsEv jcsPix0)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.RunPv (jcsp_fit0)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.RunDoom (jcsfF0 jcsf_doom2)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.RunSl (jcsf_slotStart_of)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinCvSt (wLog stFullOps_fit)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinStU (EvStUJ StUSl StUDf StULk)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinCv (noRekey)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWExt
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWTr (bindPreT pre0T jInHead_opsT jcsr_hXT jcsp_fit0T)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWLam
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWOpen
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWRun
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWRdT
open ZK60.B6b.TowerExec (BlockCfg FirstBlock Role)
open Code

/-! ## 1. IN-C's union cover -/

section InC

variable {K : Type} [Field K] [Algebra GF K] [Fintype K] [DecidableEq K] {L : ℕ}
variable {SrcC FP Blk WideClaims JointProof : Type}

/-- **IN-C'S UNION COVER AT A GENERIC STAGE FAMILY, EXTRACTOR AND INPUT ENDPOINT** (`WinCvStU.stInUCover` with the
stage family `I` / `hIv` of `SWRd.jcsr_inc_rdT`, the extractor `xE`, the endpoint semantics `epX` / `XI` / `hepX` /
`hepL`, the token words `tokX` and the endpoint read `hXI` at the window view as parameters; v1's `CloseIn` premise and
`jcsr_inc_doom_run_cl` replaced by `hXI` and `SWRd.jcsr_inc_doom_runT`): on a trace `T` of J's accepted run, at a window prover `A` whose stage operations are J's
operations up to IN-C's end followed by `rest` (`hops`), a refused `jcsInRel` at J's census matrix over the window log
(given the endpoint read `hXI` at the window view) gives IN-C's union window event `EvStUJ` (slots `stgFstICG …` hosted by `stgHostIn`), or IN-C's
opening failure at the window log. -/
theorem stInUCoverT (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (hL20 : 2 ^ 20 ≤ L) (U : K)
    (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (hU : U ^ 2 = algebraMap GF K 7) (xE : ColEx L)
    (Rp : ZK60.RunShape.ClassifyRunPublicP shieldS0) (hPV : Rp.inp.Valid) (P0 : Block.BlockParams) (Vi : IncV)
    (p : RtPart) (cx0 : IncCtx)
    (Epad : Fin Rp.inp.V → (Fin 12 → Bool) → GF)
    (hE : ∀ (j : Fin Rp.inp.V) (i : shieldS0.Wid), Epad j (msbBits 12 i.val) = (Rp.inp.emb j i : GF))
    (n0 rA rH S : ℕ) (hrA : rA = 41)
    (xJ : List (QB L × Dig) → Option (List UInt8) → ℕ → K)
    {E : (QB L → Dig) → Entry (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof)}
    {R : (QB L → Dig) → RunSteps (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof)}
    {JT : (QB L → Dig) → ZK60.B6b.TowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig WideClaims JointProof}
    {l : ℕ}
    {segs : (QB L → Dig) → List (List UInt8)}
    {Bk : BlockSteps (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof)}
    {BT : ZK60.B6b.BlockTowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig (SrcC × List Fp2 × List Fp2) (List UInt8)}
    {I : (QB L → Dig) → StageSteps (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof)}
    (hIv : ∀ G seg t t' recs pend br, (I G).inC seg t = some (t', recs, pend, br) →
      ∃ e, jIncVerify (liftH G) Vi e seg.1 t = .ok ((recs, pend), t'))
    (Rt : JRt key domain L E R I)
    (hin : ∀ seg : JInSeg Vi p, Rt.inOps seg
      = stpsOps (ZK60.ProtocolClassify.rtPartStps (jIncPart p) (jIncData Vi cx0 seg.1)))
    (hm : incHeadDraws Vi.pub = 15)
    (hP : ∀ ch, StgSame P0 (Vi.bp (incCtx Vi.pub ch)))
    (hgt : ∀ ch, (Vi.bp (incCtx Vi.pub ch)).geom.slots.length = (Vi.bp (incCtx Vi.pub ch)).geom.terms.length)
    (hgeom : ∀ ch k, k < (Vi.bp (incCtx Vi.pub ch)).geom.slots.length →
      1 ≤ (Block.slotShape (Vi.bp (incCtx Vi.pub ch)) k).2.2)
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
    -- the window (rekey predicate, the run key's offset and forest rule, start) and its prover
    (Rk : List UInt8 → Bool) (o : UInt64) (Wf : UInt64 → ℕ) (s0 : ℕ) {β : Type} (A : OC (QB L) Dig β)
    (ops : β → List Op) {G : QB L → Dig}
    (T : ZK60.J.RunTrace (E G) (R G) Bk (I G) BT (JT G) l (segs G))
    (hcan : Block.CoreCanon T.inSeg.1.core) (rest : List Op) (hrest : ∀ op ∈ rest, op.len ≤ L)
    (hops : ops (A.run G) = pre0T Rt T ++ rest)
    (hok : Link.StpOK (fun c => Wf (c + o)) 0 (Link.opsStps (ops (A.run G))))
    (hlab : ∀ lb x, Op.absorb lb x ∈ ops (A.run G) → Rk lb = false)
    (hs0 : s0 ≤ Rt.hdr.length + (2 + Rt.inLen))
    -- the input endpoint: its semantics `epX`, matrix `XI` and token words `tokX` (v1: `RunEp.endpointClaim`,
    -- `epUxV … 6`, the decoded input commitment; at S the salted reader), local below every bound `1 < n`
    (epX : StgVw L → Block.ZClaim → K) (XI : StgVw L → Fin 6 → Fin (2 ^ 8 + 256) → K)
    (hepX : ∀ v z, epX v z = claimSem U 6 8 256 (XI v) z) (hepL : ∀ n, 1 < n → VwLoc n epX)
    (tokX : (QB L → Dig) → shieldS0.Tok → GF)
    -- the token words are the endpoint matrix's entries at the window view (v1: `RunEp.hXI_at_stage_prefix` under
    -- `CloseIn`; at S from `SaltEpxJ.CloseInJS`)
    (hXI : ∀ (t : shieldS0.Tok) (hr : t.val / 2 ^ 8 < 6) (hc : t.val % 2 ^ 8 < 2 ^ 8 + 256),
      XI (stgVw (Exec.Block.absOfC (chainEncB key domain hs L hL)) (wLog A G)
        (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (pre0T Rt T ++ rest)))
        ⟨t.val / 2 ^ 8, hr⟩ ⟨t.val % 2 ^ 8, hc⟩ = algebraMap GF K (tokX G t))
    (hnot : ¬ jcsInRel Rp (Exec.Block.Join.W16.piB K) jcsPix0 tokX
      (jcXr xJ (Exec.Block.absOfC (chainEncB key domain hs L hL)) (wLog A) E R segs) G) :
    EvStUJ U Rk key domain hs hL o Wf P0 (fun ch => Vi.bp (incCtx Vi.pub ch)) 15 (Rt.hdr.length + 4)
      (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero)) stgHostIn
      (sshΦICG U hbij xE P0 Vi n0 (Rt.hdr.length + 4) 15 ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH
        (jCsIOI U jcsEv xJ Rt.rootPos epX))
      sshDgI eI (jcsi_ΛIG U xE Rp.inp Vi.pub Epad (Rt.hdr.length + 4) xJ Rt.rootPos)
      (stgFstICG U hbij xE P0 (vdWin Vi) n0 (Rt.hdr.length + 4) 15 ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH
        S (jCsIOI U jcsEv xJ Rt.rootPos epX)) s0 A ops G
    ∨ StInOpenFailG U xE epX key domain hs hL Vi n0 (Rt.hdr.length + 4) rA rH S
      (jCsIOI U jcsEv xJ Rt.rootPos epX) G (A.runLog G).2
      (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (ops (A.run G))) := by
  subst hrA
  have hsl : 3 ≤ P0.geom.slots.length := h3.le
  have hIOl : VwLoc (Rt.hdr.length + 4 + (7 + 15)) (jCsIOI U jcsEv xJ Rt.rootPos
      epX) :=
    vwLoc_jCsIOI U jcsEv xJ Rt.rootPos _ (by show Rt.hdr.length + 1 < _; omega) _
      (hepL _ (by omega))
  obtain ⟨⟨ch, rs, hrd⟩, hdoom⟩ := jcsr_inc_doom_runT key domain hs hL hL20 U hbij hU xE Rp hPV P0 Vi p cx0 Epad hE
    n0 41 rH 6 rfl (by norm_num) xJ hIv Rt hin hm epX (hepL _ (by omega)) XI hepX hP hgt hgeom hsl hd0 hd1 hd2 hti hvoc
    htB hbIn hGb hlt hlc hbos hkap hns hVV hEmb hvP hV htok hcq hbosP hTP hkP hep hpow hlw8 (fun _ => [])
    (jcsfF0 U P0 (fun _ => [])) eI (wLog A) T hcan rest hrest tokX hXI hnot
  obtain ⟨hfit0, hlen0⟩ := jcsp_fit0T hL20 Rt T
  by_cases hOT : JcsOpenInOkG U xE epX key domain hs hL Vi (Rt.hdr.length + 4) ogStage.lc ogStage.h ogStage.Q
      ogStage.e 41 rH S G (A.runLog G).2 (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (ops (A.run G)))
    ∧ StgTrueAtC U key domain (fun ch => Vi.bp (incCtx Vi.pub ch)) 15 (Rt.hdr.length + 4)
      (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero)) (Block.absOfC (chainEncB key domain hs L hL))
      (fun v ch => ((vdWin Vi) (v.2.take n0)).bp (incCtx ((vdWin Vi) (v.2.take n0)).pub ch))
      (fun v k => incElog ((vdWin Vi) (v.2.take n0)).pub ((vdWin Vi) (v.2.take n0)).geo.bLogN k)
      (stgCsvG U xE ogStage.lc ogStage.h ogStage.Q ogStage.e 41 rH (Rt.hdr.length + 4)
        (Rt.hdr.length + 4 + 4 + 15) (jCsIOI U jcsEv xJ Rt.rootPos epX))
      (stgMsvG U xE S (Rt.hdr.length + 4 + 3)) G (A.runLog G).2
      (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (ops (A.run G)))
  swap
  · exact Or.inr hOT
  obtain ⟨hok', htrue⟩ := hOT
  refine Or.inl ⟨hok, ?_, noRekey Rk 0 _ hlab, ?_, ?_⟩
  · rw [hops]
    intro op hop
    rcases List.mem_append.mp hop with h | h
    · exact hfit0 op (List.mem_append_left _ h)
    · exact hrest op h
  · have h2 : (jStageOps 0 (Rt.bdig G 0)).length = 2 := by simp [jStageOps]
    rw [hops, List.length_append]
    rw [List.length_append, h2] at hlen0
    omega
  rw [hops] at hok' htrue ⊢
  have hterm := jcspi_inc_termAtG U hbij hU xE key domain (Block.absOfC (chainEncB key domain hs L hL)) P0 Vi n0
    (Rt.hdr.length + 4) ogStage.lc ogStage.h ogStage.Q ogStage.e 41 rH S _ G _ _ hP hgeom hN
    (fun v cm z a => by
      cases cm with
      | inp =>
        show epX v _ = epX v _
        rw [hepX, hepX]
        rfl
      | _ => rfl) htrue
  -- the slot branch, or every slot starts alive
  by_cases hslot : StgSlotStartAt U key domain P0 (fun ch => Vi.bp (incCtx Vi.pub ch)) 15 (Rt.hdr.length + 4)
      (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero)) stgHostIn (Block.absOfC (chainEncB key domain hs L hL))
      (stgFstICG U hbij xE P0 (vdWin Vi) n0 (Rt.hdr.length + 4) 15 ogStage.lc ogStage.h ogStage.Q ogStage.e 41 rH
        S (jCsIOI U jcsEv xJ Rt.rootPos epX)) G (A.runLog G).2
      (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (pre0T Rt T ++ rest))
  swap
  · refine Or.inl ⟨?_, hterm⟩
    by_contra hne
    exact hslot (jcsf_slotStart_of U key domain P0 _ 15 _ _ _ _ _ G _ _ hne)
  have hDV := jcspi_inc_defAtG U hbij hU xE key domain (Block.absOfC (chainEncB key domain hs L hL)) P0 Vi n0
    (Rt.hdr.length + 4) ogStage.lc ogStage.h ogStage.Q ogStage.e 41 rH S _ G _ _ hP hgt hgeom hN hN64 hIOl hslot htrue
  -- the doom: a doomed define draw, or a doomed LogUp run
  rcases jcsf_doom2 U key domain P0 (fun ch => Vi.bp (incCtx Vi.pub ch)) 15 (Rt.hdr.length + 4)
    (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero)) (fun _ => []) _ _ sshDgI eI _ G _ _ hdoom _ _ ch rs hrd with hd | hd
  · exact Or.inr (Or.inl ⟨⟨_, _, ch, rs, hrd, hd⟩, hDV⟩)
  by_cases hal : ∀ hdr core ch rs, StgRd key domain L (fun ch => Vi.bp (incCtx Vi.pub ch)) 15 (Rt.hdr.length + 4)
      (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero)) G
      (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (pre0T Rt T ++ rest)) hdr core ch rs →
      ∀ k ∈ stgDrawing P0, (stgDefSqV P0 15 (Rt.hdr.length + 4) (Block.absOfC (chainEncB key domain hs L hL))
        (sshΦICG U hbij xE P0 Vi n0 (Rt.hdr.length + 4) 15 ogStage.lc ogStage.h ogStage.Q ogStage.e 41 rH
          (jCsIOI U jcsEv xJ Rt.rootPos epX)) sshDgI k).St
        (A.runLog G).2
        (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key)
          (hdr ++ StageFS.stageRootOps (Vi.bp (incCtx Vi.pub ch)) core 15
            ++ Block.fullOps (Vi.bp (incCtx Vi.pub ch)) 0 (core.slots.take k))) []
  swap
  · refine Or.inr (Or.inl ⟨?_, hDV⟩)
    by_contra hne
    apply hal
    intro hdr core ch rs hr k hk
    by_contra hn
    exact hne ⟨hdr, core, ch, rs, hr, k, hk, hn⟩
  have hLV := jcspi_inc_lkAtG U xE Rp.inp Vi.pub Epad (Rt.hdr.length + 4) rH (Rt.hdr.length + 4 + 4 + 15) xJ
    Rt.rootPos (by show Rt.hdr.length + 1 < _; omega) hvP hV htok hcq key domain (fun ch => Vi.bp (incCtx Vi.pub ch))
    (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero)) (Block.absOfC (chainEncB key domain hs L hL)) G _ _
    (jcsci_inc_qtAtG U hbij hU key domain hs hL xE Rp.inp P0 Vi Epad n0 (Rt.hdr.length + 4) rH xJ Rt.rootPos
      epX XI hepX hIOl (by omega) hP hgt hgeom hsl hd1 hd2 hti hvoc htB hbIn hGb hlt hlc hbos hkap hns hVV hEmb
      hvP hV htok hcq G _ _ hal)
    (jcsci_inc_sumG U hbij hU key domain hs hL xE P0 Vi n0 (Rt.hdr.length + 4) 41 rH S _ hIOl hP
      hgt hgeom h3 hN hN64 hGb hti hvoc hlt12 (fun _ => hlt) hlc G _ _ epX hok' hslot htrue)
  exact Or.inr (Or.inr ⟨⟨_, _, ch, rs, hrd, hd⟩, hLV⟩)

end InC

/-! ## Non-vacuity at S's run schedule -/

section NonVacS

open ZK60.ProtocolClassify (ClsStmt)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWTr (fxCfgS fxRtS fx_hIvS fxRtS_hdr fxRtS_inLen)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (viDS pDS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RelInst (iI)

/-- **Fixture at S's schedule**: the union cover's start bound `s0 ≤ Rt.hdr.length + (2 + Rt.inLen)` holds at `612` and
fails at `613` (S's header `8`, IN-C `602`), and its stage header position is `12`. -/
theorem fx_startS (s : ClsStmt Unit) :
    (fxRtS s).hdr.length + 4 = 12 ∧ 612 ≤ (fxRtS s).hdr.length + (2 + (fxRtS s).inLen)
      ∧ ¬ 613 ≤ (fxRtS s).hdr.length + (2 + (fxRtS s).inLen) := by
  rw [fxRtS_hdr, fxRtS_inLen]; norm_num

/-- Premises: `hIv` at S's stage family. Honest: at S's run schedule the union cover's window starts up to `612` and its
stage header sits at `12` (control: `613` is past IN-C's end), and both stage union caps are below `1`. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ClsStmt Unit
  premises s := ∀ (G : QB (2 ^ 20) → Dig) seg t t' recs pend br,
      (iI (Vi := viDS fxCfgS) (p := pDS fxCfgS) (L := 2 ^ 20) (fxCfgS.pubAt s) G).inC seg t
        = some (t', recs, pend, br) →
      ∃ e, jIncVerify (liftH G) (viDS fxCfgS) e seg.1 t = .ok ((recs, pend), t')
  honestAccepts s := ((fxRtS s).hdr.length + 4 = 12 ∧ 612 ≤ (fxRtS s).hdr.length + (2 + (fxRtS s).inLen)
      ∧ ¬ 613 ≤ (fxRtS s).hdr.length + (2 + (fxRtS s).inLen))
    ∧ ((3 : ℕ) : ENNReal) * WinSc.scEps (2 ^ 19) < 1

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨⟨(), zeroDig, 0⟩, fx_hIvS _, fx_startS _, WinStU.stUCap_lt_one.1⟩

end NonVacS

end ZK60.Lib.SegmentRun.JRunSoundClosure.SWCvUT
