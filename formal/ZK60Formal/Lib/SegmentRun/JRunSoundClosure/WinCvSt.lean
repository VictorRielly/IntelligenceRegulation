/-
D102 step 7, lane J7 WINDOW CORES (profile J, `w16b6j-dev-v1`), piece W20: **the stage covers** (IN-C, OUT-C) in the
closure lane's shape (`RelInstR.run_sound_coverR`: `hacc : Acc → ¬ GoodW w → Ev w ∨ Xw w`), landing in the stage
window's event `WinStS.EvStSJ` (one window per stage, `WinStS.IsStSWin`). No side event.

The stage windows sit on J's run root (`Tr.newKeyed domain key`): the stage readings of `Stages.RunRd` /
`Stages.RunEp` are readings of J's operations from that root. A stage cover takes ONE trace `T` of J's accepted run
(`ZK60.J.accept_trace`) and the window prover `A` whose stage operations `ops (A.run G)` are J's operations up to the
stage's end followed by a tail (`hops`, the replay's run equation at the closure lane's prover), and the stage's refused
relation at the window prover's log `wLog A G`:

* `wLog` (a prover's log family as a NAMED constant: a `fun G => …` log inside the token-word reading makes the
  kernel's check of the stage lemmas exceed 32 GiB, `Stages.RunPv.jcsPvLog`'s note);
* `stFullOps_fit`: a stage core of the schedule's slot shapes with slot geometry within `L` has all its slot
  operations within `L` (`ProtocolClassify.stg_slots_alive`'s fit step, stated alone);
* **`stInCover`**: IN-C. A refused `jcsInRel` at J's census matrix `jcXr` over the window log, under `CloseIn` of the
  input commitment's openings on that log (ruling (c)), gives `EvStSJ` at IN-C's window data (`hdrLen = |hdr| + 4`,
  `m = 15`, `Φ = sshΦIC … (jCsIOI … endpointClaim)`, `dg = sshDgI`, `Λ = jcsi_ΛI …`): the reading and the doom are
  `RunEp.jcsr_inc_doom_run_cl`; the operations' fit and count are `RunPv.jcsp_fit0`; no rekey label by `WinCv.noRekey`;
* **`stOutCover`**: OUT-C. A refused `jcsOutRel` (verdict bound `b ≤ 1`) gives `EvStSJ` at OUT-C's window data
  (`hdrLen = hdrO`, the header length J's run reaches at OUT-C, `m = 2`, `Φ = sshΦO …`, `dg = sshDgO`,
  `Λ = shd_ΛO … hdrO`): the reading and the doom are `RunRd.jcsr_outc_doom_run`; the fit from the reading's header,
  `StageFS.stageRootOps_len` and `stFullOps_fit`.

Named premises (none carries a conclusion): those of `jcsr_inc_doom_run_cl` / `jcsr_outc_doom_run` unchanged (instance
facts, `CloseIn`, the decoder's canonical cores `hcan`, `hcanO`, `hshO`, `hfitB`, `b ≤ 1`); at `G`: `hops` (the window
prover's stage operations are J's, the closure lane's replay run equation), `hok` (J's operations are well stepped under
the forest rule at the run key's offset, `Link.StpOK`), `hlab` (no absorb label of them is a rekey label), `hs0` (the
window's start is inside the stage header), OUT-C's `hO` (J's operation count before OUT-C's head is `hdrO`, a fixed
count at J's fixed shapes) and `hgeomL` (OUT-C's slot geometry within `L`); the stage's per-outcome facts `hDV`, `hLV`,
`hTV` (`StgDefAtV`, `StgLkAtV`, `StgTermAtV` over the window log; the same facts `Stages.RunPv.jcsp_inc_bound` keeps
in its event: they need IN-C's / OUT-C's `A`/`H`/`M` opening soundness on J, W16R2's `ssh_AHAtI` / `ssh_run_M`).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the window log is the prover's own log (`wLog_query`: a one-query prover
`OC.ask q OC.ret` logs exactly `[(q, G q)]`), and the failure fixture `wLog_ret`: the pure prover logs nothing, so a stage
event at a prover that asks no query has no window reading to land in. No new probability bound (the stage window's
round bound is `WinStS.stSPlug_round`, fixture `WinStS.nonVacuity`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.WinStS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.WinCv
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.Stages.RunPv
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.WinCvSt

open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound
open ZK60.Circuit (gP GF)

/-! ## 1. The window prover's log and the stage slots' fit -/

section Gen

variable {L : ℕ}

/-- **A prover's log family**, a named constant (`Stages.RunPv.jcsPvLog`'s reason). -/
def wLog {β : Type} (A : OC (QB L) Dig β) : (QB L → Dig) → List (QB L × Dig) := fun G => (A.runLog G).2

/-- **A stage core of the schedule's slot shapes has its slot operations within `L`** (slot geometry within `L`). -/
theorem stFullOps_fit (P : Block.BlockParams) (core : Block.Core) (hL81 : 81 ≤ L)
    (hgt : P.geom.slots.length = P.geom.terms.length) (hsh : StageFS.SlotsShape P.geom core)
    (hgeomL : ∀ k, k < P.geom.slots.length → 56 + 16 * ((Block.slotShape P k).2.2 + 1) ≤ L
      ∧ 55 + 16 * Block.slotTerms P k ≤ L) :
    ∀ op ∈ Block.fullOps P 0 core.slots, op.len ≤ L := by
  have hslen : core.slots.length = P.geom.slots.length := hsh.1
  refine Block.fullOps_fit P L 0 core.slots (fun i q hq => ?_)
  have hi : i < P.geom.slots.length := by rw [← hslen]; exact (List.getElem?_eq_some_iff.mp hq).1
  obtain ⟨s, hs'⟩ : ∃ s, P.geom.slots[i]? = some s := ⟨_, List.getElem?_eq_getElem hi⟩
  obtain ⟨tt, htt⟩ : ∃ tt, P.geom.terms[i]? = some tt := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨-, h2, h3⟩ := hsh.2 i q s tt hq hs' htt
  have e1 : Block.slotShape P i = s := by
    rw [Block.slotShape, List.getD_eq_getElem?_getD, hs', Option.getD_some]
  have e2 : Block.slotTerms P i = tt := by
    rw [Block.slotTerms, List.getD_eq_getElem?_getD, htt, Option.getD_some]
  obtain ⟨hLr, hLt⟩ := hgeomL i hi
  have hrl : ∀ r ∈ q.rounds, r.length = (Block.slotShape P i).2.2 + 1 := by
    rw [e1]
    exact h2
  have htl : q.terms.length = Block.slotTerms P i := by
    rw [e2]
    exact h3
  exact ⟨Block.slotPreOps_len P (0 + i) q L hL81, scOps_len L _ hLr q.rounds hrl, Block.termOp_len q _ L htl hLt⟩

end Gen

/-! ## 2. IN-C's cover -/

section InC

open ZK60.TokenRun ZK60.Assembly ZK60.StageX
open ZK60.ProtocolClassify ZK60.Exec.StageV ZK60.Exec.StageCheck
open ZK60.RunShape.Shield (shieldS0)
open Code
open ZK60.J ZK60.J.Run ZK60.J.Blk ZK60.Exec.Block
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.InCSat (jcsi_ΛI)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages (jcsInRel jcsEv jcsPix0)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.RunEp (endpointClaim jcsr_inc_doom_run_cl)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.RunPv (jcsp_fit0)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinStS (EvStSJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinCv (noRekey)
open ZK60.B6b.TowerExec (BlockCfg FirstBlock Role)

variable {K : Type} [Field K] [Algebra GF K] [Fintype K] [DecidableEq K] {L : ℕ}
variable {SrcC FP Blk WideClaims JointProof : Type} {Hdr : Type}

local notation "CinJw" tag => epTokenCommit (St := ClsStmt Hdr) 6 1 shdP_epPos_injective shdP_epPlace
    (epxMsg 6 1 shdP_epPlace shdP_epPos) (epxMsg_place 6 1 shdP_epPlace shdP_epPos shdP_epPlace_injective)
    EpxSalt.pads EpxSalt.salts EpxSalt.paths (ClsStmt.inRoot (Hdr := Hdr)) tag

/-- **IN-C'S COVER**: on a trace `T` of J's accepted run, at a window prover `A` whose stage operations are J's
operations up to IN-C's end followed by `rest` (`hops`), a refused `jcsInRel` at J's census matrix over the window log
(under `CloseIn` there) gives IN-C's window event `EvStSJ` (with the per-outcome facts `hDV`, `hLV`, `hTV`). -/
theorem stInCover (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (hL20 : 2 ^ 20 ≤ L) (U : K)
    (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (hU : U ^ 2 = algebraMap GF K 7) (tag : MTag) (h64 : 64 ≤ L)
    (Rp : ZK60.RunShape.ClassifyRunPublicP shieldS0) (hPV : Rp.inp.Valid) (P0 : Block.BlockParams) (Vi : IncV)
    (p : RtPart) (cx0 : IncCtx) (epRoot : Dig) (Vo : OutcV)
    (Epad : Fin Rp.inp.V → (Fin 12 → Bool) → GF)
    (hE : ∀ (j : Fin Rp.inp.V) (i : shieldS0.Wid), Epad j (msbBits 12 i.val) = (Rp.inp.emb j i : GF))
    (n0 rA rH : ℕ) (hrA : rA = 41)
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
    (hsl : 3 ≤ P0.geom.slots.length) (hd0 : 0 < P0.draws 0) (hd1 : 0 < P0.draws 1) (hd2 : 0 < P0.draws 2)
    (hti : Vi.pub.tiLog = 12) (hvoc : Vi.pub.vocLog = 17) (htB : Vi.pub.tBits = 7) (hbIn : Vi.pub.bInLog = 19)
    (hGb : Vi.geo.bLogN = 14) (hlt : Vi.pub.lt ≤ ogStage.lc) (hlc : ∀ cx, 0 < (Vi.bp cx).logCols)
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
    (hostOf : ℕ → List (ℕ × ℕ)) (F : StgVw L → (k : ℕ) → StageFS.SeenS → (Fin (stgN P0 k) → K) → K) (eI : ℕ)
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
      (fun G t => ((CinJw tag).decodeIn
        (fun j => epxAt tag L h64 key domain hs hL abRdIn 11 6 s.inRoot (wLog A G) j.val) 768).1
        ((CinJw tag).place (shdP_epPos t).1) (shdP_epPos t).2)
      (jcXr xJ (Exec.Block.absOfC (chainEncB key domain hs L hL)) (wLog A) E R segs) G)
    (hDV : StgDefAtV U key domain P0 (fun ch => Vi.bp (incCtx Vi.pub ch)) 15 (Rt.hdr.length + 4)
      (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero)) (Block.absOfC (chainEncB key domain hs L hL))
      (sshΦIC U hbij tag h64 P0 Vi n0 (Rt.hdr.length + 4) 15 ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH
        (jCsIOI U jcsEv xJ Rt.rootPos (endpointClaim tag L h64 key domain hs hL U))) G
      (A.runLog G).2 (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (ops (A.run G))))
    (hLV : StgLkAtV U key domain (fun ch => Vi.bp (incCtx Vi.pub ch)) 15 (Rt.hdr.length + 4)
      (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero)) (Block.absOfC (chainEncB key domain hs L hL))
      (jcsi_ΛI U tag h64 Rp.inp Vi.pub Epad (Rt.hdr.length + 4) xJ Rt.rootPos) G
      (A.runLog G).2 (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (ops (A.run G))))
    (hTV : StgTermAtV U key domain P0 (fun ch => Vi.bp (incCtx Vi.pub ch)) 15 (Rt.hdr.length + 4)
      (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero)) (Block.absOfC (chainEncB key domain hs L hL)) F G
      (A.runLog G).2 (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (ops (A.run G)))) :
    EvStSJ U Rk key domain hs hL o Wf P0 (fun ch => Vi.bp (incCtx Vi.pub ch)) 15 (Rt.hdr.length + 4)
      (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero)) hostOf
      (sshΦIC U hbij tag h64 P0 Vi n0 (Rt.hdr.length + 4) 15 ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH
        (jCsIOI U jcsEv xJ Rt.rootPos (endpointClaim tag L h64 key domain hs hL U)))
      sshDgI eI (jcsi_ΛI U tag h64 Rp.inp Vi.pub Epad (Rt.hdr.length + 4) xJ Rt.rootPos) F s0 A ops G := by
  obtain ⟨⟨ch, rs, hrd⟩, hdoom⟩ := jcsr_inc_doom_run_cl key domain hs hL hL20 U hbij hU tag h64 Rp hPV P0 Vi p cx0
    epRoot Vo Epad hE n0 rA rH hrA xJ Rt hw s hhdr hin hm hP hgt hgeom hsl hd0 hd1 hd2 hti hvoc htB hbIn hGb hlt hlc
    hbos hkap hns hVV hEmb hvP hV htok hcq hbosP hTP hkP hep hpow hlw8 hostOf F eI (wLog A) mS T hcan rest hrest hcl
    hnot
  obtain ⟨hfit0, hlen0⟩ := jcsp_fit0 hL20 Rt mS T
  unfold EvStSJ
  refine ⟨hok, ?_, noRekey Rk 0 _ hlab, ?_, ?_, ?_, hDV, hLV, hTV⟩
  · rw [hops]
    intro op hop
    rcases List.mem_append.mp hop with h | h
    · exact hfit0 op (List.mem_append_left _ h)
    · exact hrest op h
  · have h2 : (jStageOps 0 (Rt.bdig G 0)).length = 2 := by simp [jStageOps]
    rw [hops, List.length_append]
    rw [List.length_append, h2] at hlen0
    omega
  · rw [hops]
    exact ⟨_, _, ch, rs, hrd⟩
  · rw [hops]
    exact hdoom

end InC

/-! ## 3. OUT-C's cover -/

section OutC

open ZK60.ProtocolClassify ZK60.Exec.StageCheck
open ZK60.Exec.StageV
open ZK60.RunShape.Shield (shieldS0)
open ZK60.J ZK60.J.Run ZK60.J.Blk ZK60.Exec.Block
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages (jcsOutRel jcsEv jcsPix0)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.RunRd (jcsr_outc_doom_run)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinStS (EvStSJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinCv (noRekey)
open ZK60.B6b.TowerExec (BlockCfg FirstBlock Role)

variable {K : Type} [Field K] [Algebra GF K] [DecidableEq K] {L : ℕ}
variable {SrcC FP Blk WideClaims JointProof Bytes : Type}

/-- **OUT-C'S COVER**: on a trace `T` of J's accepted run reaching OUT-C's head after `hdrO` operations (`hO`), at a
window prover `A` whose stage operations are J's operations through the blocks, OUT-C's frame, head, slots and `rest`
(`hops`), a refused `jcsOutRel` at J's census matrix over the window log gives OUT-C's window event `EvStSJ` (with the
per-outcome facts `hDV`, `hLV`, `hTV`). -/
theorem stOutCover (U : K) (tag : MTag) (h64 : 64 ≤ L)
    (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (hU : U ^ 2 = algebraMap GF K 7)
    (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (hL20 : 2 ^ 20 ≤ L) (O : OutcPub)
    (P0 : Block.BlockParams) (Vi : IncV) (p : RtPart) (epRoot : Dig) (Vo : OutcV) (b n0 rA rH e : ℕ)
    (xJ : List (QB L × Dig) → Option (List UInt8) → ℕ → K)
    (hostOf : ℕ → List (ℕ × ℕ)) (Fst : StgVw L → (k : ℕ) → StageFS.SeenS → (Fin (stgN P0 k) → K) → K)
    (hrA : rA = 76)
    (hP : StgSame P0 Vo.bp) (hgt : Vo.bp.geom.slots.length = Vo.bp.geom.terms.length)
    (hgeomO : ∀ k, k < Vo.bp.geom.slots.length → 1 ≤ (Block.slotShape Vo.bp k).2.2)
    (hsl : 7 ≤ P0.geom.slots.length)
    (hGb : Vo.geo.bLogN = 14) (hOL : outcLay Vo.pub 14 = outcLay O 14)
    (hllo : Vo.pub.llo = 12) (hldo : Vo.pub.ldo = 12) (hdB : Vo.pub.dBits = 12)
    (hlift : Vo.pub.lift = 0) (htB : Vo.pub.tBits = 7) (hbo : Vo.pub.bOutLog = 19)
    (hdPad : Vo.pub.dPad = 4096) (hlt : Vo.pub.lt ≤ ogStage.lc) (hlc : 0 < Vo.bp.logCols)
    (hOlt : O.lt = 12)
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
      (jcXr xJ (Block.absOfC (chainEncB key domain hs L hL)) (wLog A) E R segs) G)
    (hDV : StgDefAtV U key domain P0 (fun _ => Vo.bp) 2 hdrO OutcV.bga (Block.absOfC (chainEncB key domain hs L hL))
      (sshΦO U hbij tag h64 P0 (fun _ => Vo) n0 hdrO ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH
        (jCsIOO U jcsEv xJ Rt.rootPos)) G
      (A.runLog G).2 (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (ops (A.run G))))
    (hLV : StgLkAtV U key domain (fun _ => Vo.bp) 2 hdrO OutcV.bga (Block.absOfC (chainEncB key domain hs L hL))
      (shd_ΛO U tag h64 O hdrO) G
      (A.runLog G).2 (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (ops (A.run G))))
    (hTV : StgTermAtV U key domain P0 (fun _ => Vo.bp) 2 hdrO OutcV.bga (Block.absOfC (chainEncB key domain hs L hL))
      Fst G (A.runLog G).2 (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (ops (A.run G)))) :
    EvStSJ U Rk key domain hs hL o Wf P0 (fun _ => Vo.bp) 2 hdrO OutcV.bga hostOf
      (sshΦO U hbij tag h64 P0 (fun _ => Vo) n0 hdrO ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH
        (jCsIOO U jcsEv xJ Rt.rootPos))
      sshDgO e (shd_ΛO U tag h64 O hdrO) Fst s0 A ops G := by
  obtain ⟨⟨ch, rs, hrd⟩, hdoom⟩ := jcsr_outc_doom_run U tag h64 hbij hU key domain hL20
    (Block.absOfC (chainEncB key domain hs L hL)) O P0 Vi p epRoot Vo b n0 rA rH e xJ hostOf Fst hrA hP hgt hgeomO hsl
    hGb hOL hllo hldo hdB hlift htB hbo hdPad hlt hlc hOlt Rp hPv hb hverd hrowR hcc hlim hdd hwl hwD hg0 hcn htn
    hceps Rt mtag mS hPm hgeom hdecS (wLog A) T hfitB hcanO hshO rest hrest hnot
  rw [hO] at hrd hdoom
  have hL81 : 81 ≤ L := le_trans (by norm_num) hL20
  have hhfit := hrd.2.1
  have hhlen := hrd.1
  unfold EvStSJ
  refine ⟨hok, ?_, noRekey Rk 0 _ hlab, ?_, ?_, ?_, hDV, hLV, hTV⟩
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
  · rw [hops]
    exact ⟨_, _, ch, rs, hrd⟩
  · rw [hops]
    exact hdoom

end OutC

/-! ## Non-vacuity -/

section NonVac

/-- **The window log is the prover's own log**: a one-query prover logs exactly its query and the answer. -/
theorem wLog_query {L : ℕ} (q : QB L) (G : QB L → Dig) : wLog (OC.ask q (fun d => OC.ret d)) G = [(q, G q)] := rfl

/-- **Failure fixture**: the pure prover logs nothing (no reading of a stage is on its log). -/
theorem wLog_ret {L : ℕ} (G : QB L → Dig) : wLog (L := L) (OC.ret (0 : ℕ)) G = [] := rfl

/-- The component's non-vacuity (gate convention): at `L = 64` and the zero oracle, a one-query prover's window log
is non-empty and the pure prover's is empty. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := QB 64
  premises _ := True
  honestAccepts q := wLog (OC.ask q (fun d => OC.ret d)) (fun _ => zeroDig) ≠ [] ∧ wLog (L := 64) (OC.ret (0 : ℕ)) (fun _ => zeroDig) = []

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(none, ⟨[], by decide⟩), trivial, by rw [wLog_query]; exact List.cons_ne_nil _ _, wLog_ret _⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.WinCvSt
