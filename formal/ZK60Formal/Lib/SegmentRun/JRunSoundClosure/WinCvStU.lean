/-
D102 step 7, lane J7 WINDOW CORES (profile J, `w16b6j-dev-v1`), piece W25: **the stage covers for the union window**
(IN-C, OUT-C; the ruling on FINDING 6, option (b')), in the closure lane's shape (`hacc : Acc → ¬ GoodW w → Ev w ∨ Xw w`):
a refused stage relation at the window prover's log `WinCvSt.wLog A G` lands in the union window's event
`WinStU.EvStUJ`, or in the side event, the stage's OPENING FAILURE at that log.

The case split is `Stages.ComposeI.jcsci_inc_bound`'s / `Stages.ComposeO.jcsc_outc_bound`'s, at the window prover's log
and the stage trace of its operations (never at the four-cut log `jcLg4` or its replay `pos0`/`st0`):

* the opening facts (`OpenEv.JcsOpenInOk` / `JcsOpenOutOk`) or the opened claims' truth (`StgTrueAtC` / `StgTrueAt`)
  fail → the side event `StInOpenFail` / `StOutOpenFail`;
* else `StgTermAtV` (`PerInC.jcspi_inc_termAt` / `PerOutO.jcspd_outc_termAt`); a slot starting from a false claim
  (`¬ StgSlotStartAt`) → the slot branch `WinStU.StUSl` (schedule `0`);
* else `StgDefAtV` (`jcspi_inc_defAt` / `jcspd_outc_defAt`); the reading's doom at the slot polynomial `jcsfF0`
  (`RunEp.jcsr_inc_doom_run_cl` / `RunRd.jcsr_outc_doom_run`, `RunDoom.jcsf_doom2`) is a doomed define draw → the
  define branch `StUDf` (schedule `1`), or a doomed LogUp run: if some define draw is doomed at some reading → `StUDf`;
  else every define state is alive, so `StgLkAtV` (`jcspi_inc_lkAt` with `ComposeI.jcsci_inc_qtAt` and `jcsci_inc_sum`;
  OUT-C `shd_hLO_of_slotsT` with `ComposeO.jcsc_outc_slots` and `jcsc_outc_sum`) → the LogUp branch `StULk`
  (schedule `2`).

* `StInOpenFail`, `StOutOpenFail` (the side events: `¬ (opening facts ∧ opened claims true)` at the window log);
* **`stInUCover`** (IN-C), **`stOutUCover`** (OUT-C).

Named premises (none carries a conclusion): `WinCvSt.stInCover`'s / `stOutCover`'s (instance facts, `CloseIn` at the
window log, the canonical cores, `hops` the window prover's operations, `hok`, `hlab`, `hs0`, OUT-C's `hO`, `hgeomL`)
WITHOUT their per-outcome premises `hDV`, `hLV`, `hTV` (now derived per branch); and the instance facts
`ComposeI.jcsci_inc_bound` / `ComposeO.jcsc_outc_bound` add (`3 < |slots|` / `7 < |slots|`, the slot sizes `hN`,
`hN64`, `lt = 12`, IN-C's `n0 ≤ |hdr| + 4 + 20`, OUT-C's `ltab`, `O.llo`, `O.ldo`, `O.ltab`, `n0 ≤ hdrO + 8`, and
`hpos8 : Rt.rootPos < hdrO + 8`, the root position before OUT-C's header end, which `ComposeO` derives from
`JRt.rootPos` and J's operation count).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the doom conjuncts of the slot branch `StUSl` and of the LogUp branch
`StULk` have members at concrete instances (`RunSl.jcsf_sl_doom_fix`: a slot doomed before its first round;
`RunFS.jcsf_lk_doom_fix`: IN-C's LogUp state doomed at every log and header), and both stage union caps at J are below
`1` (`WinStU.stUCap_lt_one`). No new probability bound (the union window's round bound is `WinStU.stUPlug_round`, its
fixture `WinStU.nonVacuity`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.WinStU
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.WinCvSt
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.Stages.ComposeI

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.WinCvStU

open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound ZK60.TokenRun ZK60.Assembly ZK60.StageX
open ZK60.ProtocolClassify ZK60.Exec.StageV ZK60.Exec.StageCheck
open ZK60.Circuit (GF gP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.J ZK60.J.Run ZK60.J.Blk ZK60.Exec.Block
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages (jcsInRel jcsOutRel jcsEv jcsPix0)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.RunEp (endpointClaim endpointClaim_loc jcsr_inc_doom_run_cl)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.InCSat (jcsi_ΛI)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.RunPv (jcsp_fit0)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.RunRd (jcsr_outc_doom_run)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.RunDoom (jcsfF0 jcsf_doom2)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.RunSl (jcsf_slotStart_of)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.PerInC (jcspi_inc_defAt jcspi_inc_termAt jcspi_inc_lkAt)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.PerOutO (jcspd_outc_defAt jcspd_outc_termAt jcspd_ioo_value)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.OpenEv (JcsOpenInOk JcsOpenOutOk)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.ComposeI (jcsci_inc_qtAt jcsci_inc_sum)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.ComposeO (jcsc_outc_slots jcsc_outc_sum)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinCvSt (wLog stFullOps_fit)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinStU (EvStUJ StUSl StUDf StULk)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinCv (noRekey)
open ZK60.B6b.TowerExec (BlockCfg FirstBlock Role)
open Code

/-! ## 1. The side events -/

section Side

variable {K : Type} [Field K] [Algebra GF K] {L : ℕ}

/-- **IN-C's opening failure at a log and trace** (the union window's side event): IN-C's opening facts
(`JcsOpenInOk`) and the opened claims' truth (`StgTrueAtC`, at IN-C's view-read parameters) do not both hold. -/
def StInOpenFail (U : K) (tag : MTag) (h64 : 64 ≤ L) (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L) (Vi : IncV)
    (n0 hdrLen rA rH S : ℕ) (csIO : StgVw L → Block.Cm → Block.ZClaim → K) (G : QB L → Dig)
    (Lg : List (QB L × Dig)) (τ : List (TItem × Dig)) : Prop :=
  ¬ (JcsOpenInOk U tag h64 key domain hs hL Vi hdrLen ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH S G Lg τ
    ∧ StgTrueAtC U key domain (fun ch => Vi.bp (incCtx Vi.pub ch)) 15 hdrLen (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero))
      (Block.absOfC (chainEncB key domain hs L hL))
      (fun v ch => ((vdWin Vi) (v.2.take n0)).bp (incCtx ((vdWin Vi) (v.2.take n0)).pub ch))
      (fun v k => incElog ((vdWin Vi) (v.2.take n0)).pub ((vdWin Vi) (v.2.take n0)).geo.bLogN k)
      (stgCsv U tag h64 ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH hdrLen (hdrLen + 4 + 15) csIO)
      (stgMsv U tag h64 S (hdrLen + 3)) G Lg τ)

/-- **OUT-C's opening failure at a log and trace** (the union window's side event): OUT-C's opening facts
(`JcsOpenOutOk`) and the opened claims' truth (`StgTrueAt`) do not both hold. -/
def StOutOpenFail (U : K) (tag : MTag) (h64 : 64 ≤ L) (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L) (Vo : OutcV)
    (n0 hdrLen rA rH S : ℕ) (csIO : StgVw L → Block.Cm → Block.ZClaim → K) (G : QB L → Dig)
    (Lg : List (QB L × Dig)) (τ : List (TItem × Dig)) : Prop :=
  ¬ (JcsOpenOutOk U tag h64 key domain hs hL Vo hdrLen ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH S G Lg τ
    ∧ StgTrueAt U key domain (fun _ => Vo.bp) 2 hdrLen OutcV.bga (Block.absOfC (chainEncB key domain hs L hL))
      (fun v _ => ((vdWout (fun _ => Vo)) (v.2.take n0)).bp)
      (stgCsv U tag h64 ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH hdrLen (hdrLen + 4 + 2) csIO)
      (stgMsv U tag h64 S (hdrLen + 3)) G Lg τ)

end Side

/-! ## 2. IN-C's cover -/

section InC

variable {K : Type} [Field K] [Algebra GF K] [Fintype K] [DecidableEq K] {L : ℕ}
variable {SrcC FP Blk WideClaims JointProof : Type} {Hdr : Type}

local notation "CinJu" tag => epTokenCommit (St := ClsStmt Hdr) 6 1 shdP_epPos_injective shdP_epPlace
    (epxMsg 6 1 shdP_epPlace shdP_epPos) (epxMsg_place 6 1 shdP_epPlace shdP_epPos shdP_epPlace_injective)
    EpxSalt.pads EpxSalt.salts EpxSalt.paths (ClsStmt.inRoot (Hdr := Hdr)) tag

/-- **IN-C'S UNION COVER**: on a trace `T` of J's accepted run, at a window prover `A` whose stage operations are J's
operations up to IN-C's end followed by `rest` (`hops`), a refused `jcsInRel` at J's census matrix over the window log
(under `CloseIn` there) gives IN-C's union window event `EvStUJ` (slots `stgFstIC …` hosted by `stgHostIn`), or IN-C's
opening failure at the window log. -/
theorem stInUCover (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (hL20 : 2 ^ 20 ≤ L) (U : K)
    (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (hU : U ^ 2 = algebraMap GF K 7) (tag : MTag) (h64 : 64 ≤ L)
    (Rp : ZK60.RunShape.ClassifyRunPublicP shieldS0) (hPV : Rp.inp.Valid) (P0 : Block.BlockParams) (Vi : IncV)
    (p : RtPart) (cx0 : IncCtx) (epRoot : Dig) (Vo : OutcV)
    (Epad : Fin Rp.inp.V → (Fin 12 → Bool) → GF)
    (hE : ∀ (j : Fin Rp.inp.V) (i : shieldS0.Wid), Epad j (msbBits 12 i.val) = (Rp.inp.emb j i : GF))
    (n0 rA rH S : ℕ) (hrA : rA = 41)
    (xJ : List (QB L × Dig) → Option (List UInt8) → ℕ → K)
    {E : (QB L → Dig) → Entry (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof)}
    {R : (QB L → Dig) → RunSteps (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof)}
    {JT : (QB L → Dig) → ZK60.B6b.TowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig WideClaims JointProof}
    {J : ℕ → JParams SrcC FP} {tags : Role → MTag} {cfg : BlockCfg} {first : SrcC → FirstBlock FP} {l : ℕ}
    {segs : (QB L → Dig) → List (List UInt8)}
    (Rt : JRt key domain L E R (fun G => jStageStepsS (liftH G) Vi p epRoot Vo))
    (hw : Hdr → ClsHdrW) (s : ClsStmt Hdr) (hhdr : Rt.hdr = clsHdrOf hw s)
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
    (ops : β → List Op) (mS : ℕ → ℕ) {G : QB L → Dig}
    (T : JTrace E R (fun G => jStageStepsS (liftH G) Vi p epRoot Vo) JT J tags cfg first l segs G)
    (hcan : Block.CoreCanon T.inSeg.1.core) (rest : List Op) (hrest : ∀ op ∈ rest, op.len ≤ L)
    (hops : ops (A.run G) = Rt.preOps mS T 0 ++ rest)
    (hok : Link.StpOK (fun c => Wf (c + o)) 0 (Link.opsStps (ops (A.run G))))
    (hlab : ∀ lb x, Op.absorb lb x ∈ ops (A.run G) → Rk lb = false)
    (hs0 : s0 ≤ Rt.hdr.length + (2 + Rt.inLen))
    (hcl : let C := shdP_cin Hdr tag
           let ops := epxOps tag L h64 key domain hs hL abRdIn 11 6 (N := 2 ^ 11) (wLog A G) s
           CloseIn (LinearMap.range (encLin (Q := C.Q) C.pts C.form)) 768 (exX ops) (exU ops))
    (hnot : ¬ jcsInRel Rp (Exec.Block.Join.W16.piB K) jcsPix0
      (fun G t => ((CinJu tag).decodeIn
        (fun j => epxAt tag L h64 key domain hs hL abRdIn 11 6 s.inRoot (wLog A G) j.val) 768).1
        ((CinJu tag).place (shdP_epPos t).1) (shdP_epPos t).2)
      (jcXr xJ (Exec.Block.absOfC (chainEncB key domain hs L hL)) (wLog A) E R segs) G) :
    EvStUJ U Rk key domain hs hL o Wf P0 (fun ch => Vi.bp (incCtx Vi.pub ch)) 15 (Rt.hdr.length + 4)
      (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero)) stgHostIn
      (sshΦIC U hbij tag h64 P0 Vi n0 (Rt.hdr.length + 4) 15 ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH
        (jCsIOI U jcsEv xJ Rt.rootPos (endpointClaim tag L h64 key domain hs hL U)))
      sshDgI eI (jcsi_ΛI U tag h64 Rp.inp Vi.pub Epad (Rt.hdr.length + 4) xJ Rt.rootPos)
      (stgFstIC U hbij tag h64 P0 (vdWin Vi) n0 (Rt.hdr.length + 4) 15 ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH
        S (jCsIOI U jcsEv xJ Rt.rootPos (endpointClaim tag L h64 key domain hs hL U))) s0 A ops G
    ∨ StInOpenFail U tag h64 key domain hs hL Vi n0 (Rt.hdr.length + 4) rA rH S
      (jCsIOI U jcsEv xJ Rt.rootPos (endpointClaim tag L h64 key domain hs hL U)) G (A.runLog G).2
      (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (ops (A.run G))) := by
  subst hrA
  have hsl : 3 ≤ P0.geom.slots.length := h3.le
  have hIOl : VwLoc (Rt.hdr.length + 4 + (7 + 15)) (jCsIOI U jcsEv xJ Rt.rootPos
      (endpointClaim tag L h64 key domain hs hL U)) :=
    vwLoc_jCsIOI U jcsEv xJ Rt.rootPos _ (by show Rt.hdr.length + 1 < _; omega) _
      (endpointClaim_loc tag L h64 key domain hs hL U (by omega))
  obtain ⟨⟨ch, rs, hrd⟩, hdoom⟩ := jcsr_inc_doom_run_cl key domain hs hL hL20 U hbij hU tag h64 Rp hPV P0 Vi p cx0
    epRoot Vo Epad hE n0 41 rH rfl xJ Rt hw s hhdr hin hm hP hgt hgeom hsl hd0 hd1 hd2 hti hvoc htB hbIn hGb hlt hlc
    hbos hkap hns hVV hEmb hvP hV htok hcq hbosP hTP hkP hep hpow hlw8 (fun _ => []) (jcsfF0 U P0 (fun _ => [])) eI
    (wLog A) mS T hcan rest hrest hcl hnot
  obtain ⟨hfit0, hlen0⟩ := jcsp_fit0 hL20 Rt mS T
  by_cases hOT : JcsOpenInOk U tag h64 key domain hs hL Vi (Rt.hdr.length + 4) ogStage.lc ogStage.h ogStage.Q
      ogStage.e 41 rH S G (A.runLog G).2 (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (ops (A.run G)))
    ∧ StgTrueAtC U key domain (fun ch => Vi.bp (incCtx Vi.pub ch)) 15 (Rt.hdr.length + 4)
      (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero)) (Block.absOfC (chainEncB key domain hs L hL))
      (fun v ch => ((vdWin Vi) (v.2.take n0)).bp (incCtx ((vdWin Vi) (v.2.take n0)).pub ch))
      (fun v k => incElog ((vdWin Vi) (v.2.take n0)).pub ((vdWin Vi) (v.2.take n0)).geo.bLogN k)
      (stgCsv U tag h64 ogStage.lc ogStage.h ogStage.Q ogStage.e 41 rH (Rt.hdr.length + 4)
        (Rt.hdr.length + 4 + 4 + 15) (jCsIOI U jcsEv xJ Rt.rootPos (endpointClaim tag L h64 key domain hs hL U)))
      (stgMsv U tag h64 S (Rt.hdr.length + 4 + 3)) G (A.runLog G).2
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
  have hterm := jcspi_inc_termAt U hbij hU tag h64 key domain (Block.absOfC (chainEncB key domain hs L hL)) P0 Vi n0
    (Rt.hdr.length + 4) ogStage.lc ogStage.h ogStage.Q ogStage.e 41 rH S _ G _ _ hP hgeom hN
    (fun v cm z a => by cases cm <;> rfl) htrue
  -- the slot branch, or every slot starts alive
  by_cases hslot : StgSlotStartAt U key domain P0 (fun ch => Vi.bp (incCtx Vi.pub ch)) 15 (Rt.hdr.length + 4)
      (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero)) stgHostIn (Block.absOfC (chainEncB key domain hs L hL))
      (stgFstIC U hbij tag h64 P0 (vdWin Vi) n0 (Rt.hdr.length + 4) 15 ogStage.lc ogStage.h ogStage.Q ogStage.e 41 rH
        S (jCsIOI U jcsEv xJ Rt.rootPos (endpointClaim tag L h64 key domain hs hL U))) G (A.runLog G).2
      (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (Rt.preOps mS T 0 ++ rest))
  swap
  · refine Or.inl ⟨?_, hterm⟩
    by_contra hne
    exact hslot (jcsf_slotStart_of U key domain P0 _ 15 _ _ _ _ _ G _ _ hne)
  have hDV := jcspi_inc_defAt U hbij hU tag h64 key domain (Block.absOfC (chainEncB key domain hs L hL)) P0 Vi n0
    (Rt.hdr.length + 4) ogStage.lc ogStage.h ogStage.Q ogStage.e 41 rH S _ G _ _ hP hgt hgeom hN hN64 hIOl hslot htrue
  -- the doom: a doomed define draw, or a doomed LogUp run
  rcases jcsf_doom2 U key domain P0 (fun ch => Vi.bp (incCtx Vi.pub ch)) 15 (Rt.hdr.length + 4)
    (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero)) (fun _ => []) _ _ sshDgI eI _ G _ _ hdoom _ _ ch rs hrd with hd | hd
  · exact Or.inr (Or.inl ⟨⟨_, _, ch, rs, hrd, hd⟩, hDV⟩)
  by_cases hal : ∀ hdr core ch rs, StgRd key domain L (fun ch => Vi.bp (incCtx Vi.pub ch)) 15 (Rt.hdr.length + 4)
      (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero)) G
      (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (Rt.preOps mS T 0 ++ rest)) hdr core ch rs →
      ∀ k ∈ stgDrawing P0, (stgDefSqV P0 15 (Rt.hdr.length + 4) (Block.absOfC (chainEncB key domain hs L hL))
        (sshΦIC U hbij tag h64 P0 Vi n0 (Rt.hdr.length + 4) 15 ogStage.lc ogStage.h ogStage.Q ogStage.e 41 rH
          (jCsIOI U jcsEv xJ Rt.rootPos (endpointClaim tag L h64 key domain hs hL U))) sshDgI k).St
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
  have hLV := jcspi_inc_lkAt U tag h64 Rp.inp Vi.pub Epad (Rt.hdr.length + 4) rH (Rt.hdr.length + 4 + 4 + 15) xJ
    Rt.rootPos (by show Rt.hdr.length + 1 < _; omega) hvP hV htok hcq key domain (fun ch => Vi.bp (incCtx Vi.pub ch))
    (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero)) (Block.absOfC (chainEncB key domain hs L hL)) G _ _
    (jcsci_inc_qtAt U hbij hU key domain hs hL tag h64 Rp.inp P0 Vi Epad n0 (Rt.hdr.length + 4) rH xJ Rt.rootPos
      hIOl (by omega) hP hgt hgeom hsl hd1 hd2 hti hvoc htB hbIn hGb hlt hlc hbos hkap hns hVV hEmb
      hvP hV htok hcq G _ _ hal)
    (jcsci_inc_sum U hbij hU key domain hs hL tag h64 P0 Vi n0 (Rt.hdr.length + 4) 41 rH S _ hIOl hP
      hgt hgeom h3 hN hN64 hGb hti hvoc hlt12 (fun _ => hlt) hlc G _ _ hok' hslot htrue)
  exact Or.inr (Or.inr ⟨⟨_, _, ch, rs, hrd, hd⟩, hLV⟩)

end InC

/-! ## 3. OUT-C's cover -/

section OutC

variable {K : Type} [Field K] [Algebra GF K] [Fintype K] [DecidableEq K] {L : ℕ}
variable {SrcC FP Blk WideClaims JointProof Bytes : Type}

/-- **OUT-C'S UNION COVER**: on a trace `T` of J's accepted run reaching OUT-C's head after `hdrO` operations (`hO`), at a
window prover `A` whose stage operations are J's operations through the blocks, OUT-C's frame, head, slots and `rest`
(`hops`), a refused `jcsOutRel` at J's census matrix over the window log gives OUT-C's union window event `EvStUJ` (slots
`stgFstO …` hosted by `stgHostOut P0`), or OUT-C's opening failure at the window log. -/
theorem stOutUCover (U : K) (tag : MTag) (h64 : 64 ≤ L)
    (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (hU : U ^ 2 = algebraMap GF K 7)
    (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (hL20 : 2 ^ 20 ≤ L) (O : OutcPub)
    (P0 : Block.BlockParams) (Vi : IncV) (p : RtPart) (epRoot : Dig) (Vo : OutcV) (b n0 rA rH S e : ℕ)
    (xJ : List (QB L × Dig) → Option (List UInt8) → ℕ → K)
    (hrA : rA = 76)
    (hP : StgSame P0 Vo.bp) (hgt : Vo.bp.geom.slots.length = Vo.bp.geom.terms.length)
    (hgeomO : ∀ k, k < Vo.bp.geom.slots.length → 1 ≤ (Block.slotShape Vo.bp k).2.2)
    (h7 : 7 < P0.geom.slots.length)
    (hN : ∀ k, k < P0.geom.slots.length → 0 < stgN P0 k ∧ stgN P0 k * (Block.slotShape P0 k).2.2 + 2 ≤ 512)
    (hN64 : ∀ k, k < P0.geom.slots.length → stgN P0 k < 64)
    (hGb : Vo.geo.bLogN = 14) (hOL : outcLay Vo.pub 14 = outcLay O 14)
    (hllo : Vo.pub.llo = 12) (hldo : Vo.pub.ldo = 12) (hltab : Vo.pub.ltab = 12) (hdB : Vo.pub.dBits = 12)
    (hlift : Vo.pub.lift = 0) (htB : Vo.pub.tBits = 7) (hbo : Vo.pub.bOutLog = 19)
    (hdPad : Vo.pub.dPad = 4096) (hlt : Vo.pub.lt ≤ ogStage.lc) (hlt12 : Vo.pub.lt = 12) (hlc : 0 < Vo.bp.logCols)
    (hOllo : O.llo = 12) (hOldo : O.ldo = 12) (hOltab : O.ltab = 12) (hOlt : O.lt = 12)
    (Rp : ZK60.RunShape.ClassifyRunPublicP shieldS0) (hPv : Rp.out.Valid)
    (hb : b ≤ 1)
    (hverd : Vo.pub.verdict = b) (hrowR : Vo.pub.verdictRow = Rp.row.val)
    (hcc : Vo.pub.c = Rp.out.c) (hlim : Vo.pub.limbs = Rp.out.limbs) (hdd : Vo.pub.d = shieldS0.d)
    (hwl : shieldS0.d ≤ Vo.pub.wDelta.length)
    (hwD : ∀ i : Fin shieldS0.d, Vo.pub.wDelta.getD i.val 0 = Rp.out.wΔ i)
    (hg0 : Rp.out.g0 = Vo.pub.g0) (hcn : Rp.out.cn = Vo.pub.cn) (htn : Rp.out.tn = Vo.pub.tn)
    (hceps : Vo.pub.ceps = Rp.out.ceps)
    {E : (QB L → Dig) → Entry (jSig SrcC Bytes (JInSeg Vi p) StageSeg Blk WideClaims JointProof)}
    {R : (QB L → Dig) → RunSteps (jSig SrcC Bytes (JInSeg Vi p) StageSeg Blk WideClaims JointProof)}
    {JT : (QB L → Dig) → ZK60.B6b.TowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig WideClaims JointProof}
    {J : ℕ → JParams SrcC FP} {tags : Role → MTag} {cfg : BlockCfg} {first : SrcC → FirstBlock FP} {l : ℕ}
    {segs : (QB L → Dig) → List Bytes}
    (Rt : JRt key domain L E R (fun G => jStageStepsS (liftH G) Vi p epRoot Vo)) (mtag : ℕ → MTag) (mS : ℕ → ℕ)
    (hPm : ∀ k, (J k).P.maskVerify = maskField (mtag k) (mS k))
    (hgeom : ∀ k i, i < (J k).P.geom.slots.length → 1 ≤ (slotShape (J k).P i).2.2)
    (hdecS : ∀ (G : QB L → Dig) k raw b p (fr : Core × Option (List UInt8)) fin,
      (R G).decodeFrame k raw b p = some (fr, fin) → fr.1.slots.length = (J k).P.geom.slots.length
        ∧ ∀ i sp, fr.1.slots[i]? = some sp → sp.rounds.length = (slotShape (J k).P i).1 + (slotShape (J k).P i).2.1)
    -- OUT-C's slot geometry within `L`
    (hgeomL : ∀ k, k < Vo.bp.geom.slots.length → 56 + 16 * ((Block.slotShape Vo.bp k).2.2 + 1) ≤ L
      ∧ 55 + 16 * Block.slotTerms Vo.bp k ≤ L)
    -- the window (rekey predicate, the run key's offset and forest rule, header length, start) and its prover
    (Rk : List UInt8 → Bool) (o : UInt64) (Wf : UInt64 → ℕ) (hdrO s0 : ℕ) {β : Type} (A : OC (QB L) Dig β)
    (ops : β → List Op) {G : QB L → Dig}
    (hn0 : n0 ≤ hdrO + 8) (hpos8 : Rt.rootPos < hdrO + 8)
    (T : JTrace E R (fun G => jStageStepsS (liftH G) Vi p epRoot Vo) JT J tags cfg first l segs G)
    (hfitB : ∀ j (hj : j < ZK60.J.blocks), ∀ op ∈ jBlkOps (liftH G) J tags cfg first mS (T.blk j hj), op.len ≤ L)
    (hcanO : Block.CoreCanon T.outSeg.core) (hshO : StageFS.SlotsShape Vo.bp.geom T.outSeg.core)
    (rest : List Op) (hrest : ∀ op ∈ rest, op.len ≤ L)
    (hO : (Rt.preOps mS T ZK60.J.blocks).length + 2 = hdrO)
    (hops : ops (A.run G) = Rt.preOps mS T ZK60.J.blocks ++ rtOutcFrame Vo.stageIndex Vo.pub.wDigest
      ++ StageFS.stageRootOps Vo.bp T.outSeg.core 2 ++ Block.fullOps Vo.bp 0 T.outSeg.core.slots ++ rest)
    (hok : Link.StpOK (fun c => Wf (c + o)) 0 (Link.opsStps (ops (A.run G))))
    (hlab : ∀ lb x, Op.absorb lb x ∈ ops (A.run G) → Rk lb = false)
    (hs0 : s0 ≤ hdrO)
    (hnot : ¬ jcsOutRel Rp (Exec.Block.Join.W16.piB K) jcsPix0 b
      (jcXr xJ (Block.absOfC (chainEncB key domain hs L hL)) (wLog A) E R segs) G) :
    EvStUJ U Rk key domain hs hL o Wf P0 (fun _ => Vo.bp) 2 hdrO OutcV.bga (stgHostOut P0)
      (sshΦO U hbij tag h64 P0 (fun _ => Vo) n0 hdrO ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH
        (jCsIOO U jcsEv xJ Rt.rootPos))
      sshDgO e (shd_ΛO U tag h64 O hdrO)
      (stgFstO U hbij tag h64 P0 (vdWout (fun _ => Vo)) n0 hdrO ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH S
        (jCsIOO U jcsEv xJ Rt.rootPos)) s0 A ops G
    ∨ StOutOpenFail U tag h64 key domain hs hL Vo n0 hdrO rA rH S (jCsIOO U jcsEv xJ Rt.rootPos) G (A.runLog G).2
      (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (ops (A.run G))) := by
  subst hrA
  have hL81 : 81 ≤ L := le_trans (by norm_num) hL20
  have hsl : 7 ≤ P0.geom.slots.length := h7.le
  have hIOl : VwLoc (hdrO + (7 + 2)) (jCsIOO U jcsEv xJ Rt.rootPos) :=
    vwLoc_jCsIOO U jcsEv xJ Rt.rootPos _ (by omega)
  have hhost := stg_hhOut (fun (_ : Unit) (_ : ℕ) => Vo) P0 (fun _ _ => hP) () 0
  obtain ⟨⟨ch, rs, hrd⟩, hdoom⟩ := jcsr_outc_doom_run U tag h64 hbij hU key domain hL20
    (Block.absOfC (chainEncB key domain hs L hL)) O P0 Vi p epRoot Vo b n0 76 rH e xJ (fun _ => [])
    (jcsfF0 U P0 (fun _ => [])) rfl hP hgt hgeomO hsl hGb hOL hllo hldo hdB hlift htB hbo hdPad hlt hlc hOlt Rp hPv hb
    hverd hrowR hcc hlim hdd hwl hwD hg0 hcn htn hceps Rt mtag mS hPm hgeom hdecS (wLog A) T hfitB hcanO hshO rest
    hrest hnot
  rw [hO] at hrd hdoom
  have hhfit := hrd.2.1
  have hhlen := hrd.1
  by_cases hOT : JcsOpenOutOk U tag h64 key domain hs hL Vo hdrO ogStage.lc ogStage.h ogStage.Q ogStage.e 76 rH S G
      (A.runLog G).2 (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (ops (A.run G)))
    ∧ StgTrueAt U key domain (fun _ => Vo.bp) 2 hdrO OutcV.bga (Block.absOfC (chainEncB key domain hs L hL))
      (fun v _ => ((vdWout (fun _ => Vo)) (v.2.take n0)).bp)
      (stgCsv U tag h64 ogStage.lc ogStage.h ogStage.Q ogStage.e 76 rH hdrO (hdrO + 4 + 2)
        (jCsIOO U jcsEv xJ Rt.rootPos))
      (stgMsv U tag h64 S (hdrO + 3)) G (A.runLog G).2
      (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (ops (A.run G)))
  swap
  · exact Or.inr hOT
  obtain ⟨hok', htrue⟩ := hOT
  refine Or.inl ⟨hok, ?_, noRekey Rk 0 _ hlab, ?_, ?_⟩
  · rw [hops]
    intro op hop
    simp only [List.mem_append] at hop
    rcases hop with (((h | h) | h) | h) | h
    · exact hhfit op (List.mem_append_left _ h)
    · exact hhfit op (List.mem_append_right _ h)
    · exact StageFS.stageRootOps_len Vo.bp T.outSeg.core 2 L hL81 op h
    · exact stFullOps_fit Vo.bp T.outSeg.core hL81 hgt hshO hgeomL op h
    · exact hrest op h
  · rw [hops]
    simp only [List.length_append] at hhlen ⊢
    omega
  rw [hops] at hok' htrue ⊢
  have hterm := jcspd_outc_termAt U hbij hU tag h64 key domain (Block.absOfC (chainEncB key domain hs L hL)) P0 Vo n0
    hdrO ogStage.lc ogStage.h ogStage.Q ogStage.e 76 rH S (jCsIOO U jcsEv xJ Rt.rootPos) G _ _ hP hgeomO hN
    (jcspd_ioo_value jcsEv xJ Rt.rootPos U) htrue
  -- the slot branch, or every slot starts alive
  by_cases hslot : StgSlotStartAt U key domain P0 (fun _ => Vo.bp) 2 hdrO OutcV.bga (stgHostOut P0)
      (Block.absOfC (chainEncB key domain hs L hL))
      (stgFstO U hbij tag h64 P0 (vdWout (fun _ => Vo)) n0 hdrO ogStage.lc ogStage.h ogStage.Q ogStage.e 76 rH S
        (jCsIOO U jcsEv xJ Rt.rootPos)) G (A.runLog G).2
      (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key)
        (Rt.preOps mS T ZK60.J.blocks ++ rtOutcFrame Vo.stageIndex Vo.pub.wDigest
          ++ StageFS.stageRootOps Vo.bp T.outSeg.core 2 ++ Block.fullOps Vo.bp 0 T.outSeg.core.slots ++ rest))
  swap
  · refine Or.inl ⟨?_, hterm⟩
    by_contra hne
    exact hslot (jcsf_slotStart_of U key domain P0 _ 2 _ _ _ _ _ G _ _ hne)
  have hDV := jcspd_outc_defAt U hbij hU tag h64 key domain (Block.absOfC (chainEncB key domain hs L hL)) P0 Vo n0
    hdrO ogStage.lc ogStage.h ogStage.Q ogStage.e 76 rH S (jCsIOO U jcsEv xJ Rt.rootPos) G _ _ hP hgt hgeomO hhost hN
    hN64 hIOl hslot htrue hok'.2.1
  -- the doom: a doomed define draw, or a doomed LogUp run
  rcases jcsf_doom2 U key domain P0 (fun _ => Vo.bp) 2 hdrO OutcV.bga (fun _ => []) _ _ sshDgO e _ G _ _ hdoom _ _ ch
    rs hrd with hd | hd
  · exact Or.inr (Or.inl ⟨⟨_, _, ch, rs, hrd, hd⟩, hDV⟩)
  by_cases hal : ∀ hdr core ch rs, StgRd key domain L (fun _ => Vo.bp) 2 hdrO OutcV.bga G
      (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key)
        (Rt.preOps mS T ZK60.J.blocks ++ rtOutcFrame Vo.stageIndex Vo.pub.wDigest
          ++ StageFS.stageRootOps Vo.bp T.outSeg.core 2 ++ Block.fullOps Vo.bp 0 T.outSeg.core.slots ++ rest))
        hdr core ch rs →
      ∀ k ∈ stgDrawing P0, (stgDefSqV P0 2 hdrO (Block.absOfC (chainEncB key domain hs L hL))
        (sshΦO U hbij tag h64 P0 (fun _ => Vo) n0 hdrO ogStage.lc ogStage.h ogStage.Q ogStage.e 76 rH
          (jCsIOO U jcsEv xJ Rt.rootPos)) sshDgO k).St
        (A.runLog G).2
        (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key)
          (hdr ++ StageFS.stageRootOps Vo.bp core 2 ++ Block.fullOps Vo.bp 0 (core.slots.take k))) []
  swap
  · refine Or.inr (Or.inl ⟨?_, hDV⟩)
    by_contra hne
    apply hal
    intro hdr core ch rs hr k hk
    by_contra hn
    exact hne ⟨hdr, core, ch, rs, hr, k, hk, hn⟩
  have hLV := shd_hLO_of_slotsT U tag h64 O hdrO hdrO (by omega) rH (hdrO + 4 + 2) key domain (fun _ => Vo.bp)
    OutcV.bga (Block.absOfC (chainEncB key domain hs L hL)) G _ _
    (jcsc_outc_slots U hbij hU key domain (Block.absOfC (chainEncB key domain hs L hL)) tag h64 O P0 Vo n0 hdrO rH
      (jCsIOO U jcsEv xJ Rt.rootPos) hIOl (by omega) hP hgt hgeomO hsl hGb hOL hllo hldo hltab hlt hlc G _ _ hal)
    (jcsc_outc_sum U hbij hU key domain hs hL tag h64 O P0 Vo n0 hdrO rH S (jCsIOO U jcsEv xJ Rt.rootPos) hIOl hP hgt
      hgeomO h7 hN hN64 hGb hOL hlt12 hlc hOllo hOldo hOltab hOlt G _ _ hok' hslot htrue)
  exact Or.inr (Or.inr ⟨⟨_, _, ch, rs, hrd, hd⟩, hLV⟩)

end OutC

/-! ## Non-vacuity -/

section NonVac

open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.RunSl (jcsf_sl_doom_fix)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.RunFS (jcsf_lk_doom_fix)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.InCSat (jcsiFixI)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.OutC (jcsoRp)

/-- The component's non-vacuity (gate convention): the doom conjuncts of the slot branch `StUSl` and of the LogUp branch
`StULk` have members at concrete instances (a slot over `GF` whose sumcheck state fails before its first round,
`jcsf_sl_doom_fix`; IN-C's LogUp state `stgLkSqV 15 0 (2^19) … (jcsi_ΛI …)`, doomed at every log and header,
`jcsf_lk_doom_fix`), and both stage union caps at J the covered events are charged against are below `1`
(`WinStU.stUCap_lt_one`). -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := List (QB 64 × Dig) × List (TItem × Dig)
  premises x := ¬ (stgLkSqV 15 0 (2 ^ 19) (fun _ => none)
      (jcsi_ΛI (K := GF) 0 MTag.legacy le_rfl (jcsoRp 1).inp jcsiFixI (fun _ _ => 0) 0 (fun _ _ _ => 1) 0)).St
      x.1 x.2 []
    ∧ ¬ (slotSub (0 : GF) ⟨0, 1, 1, fun _ => (fun _ => (1 : GF), Fp2.zero)⟩ 0).St x.2 []
  honestAccepts _ := ((3 : ℕ) : ENNReal) * WinSc.scEps (2 ^ 19) < 1 ∧ ((3 : ℕ) : ENNReal) * WinSc.scEps (2 ^ 16) < 1

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨([], []), ⟨jcsf_lk_doom_fix 15 0 (2 ^ 19) [] [], jcsf_sl_doom_fix []⟩, WinStU.stUCap_lt_one⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.WinCvStU
