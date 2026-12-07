/-
Profile J v2 (D109), the J7 bundle at S, session 5: **the matrix pin `hX`** (the bundle's matrix is the census table
`FinalCSJ2.XfS … PreOC A` of the reduction lane's replay `PreOC`; the block IO claims read J's matrix `jcXW xJ …` from
the run prover's log). This file fixes the SHAPE of `PreOC` (a replay sharing `vOCS`'s prefix) and the reading `xJ`,
and proves `hX` on every accepted run, for every continuation of the replay.

* `cutAt_cons'`, **`cutAt_cutAt`**: a cut at a stronger absorb reader, then at a weaker one, is the weaker cut.
* **`absAny_of_absOfC`**: a query the run's chain encoding reads as an absorb of `x` is, under any label, an absorb of
  `digOf? x`.
* `inPreD` (`VSing.inPre` with the decoded IN-C segment passed on; `inPre_eqD`, `rfl`), **`inPreD_split`**: once
  segment 0 decodes, every `inPreD` has the same log prefix `C` (the fresh transcript, the header, the position tag,
  the IN-C decoder, `bind_root` and IN-C's operations), whatever its continuation, and `C` asks the root absorb.
* `xJF`, `rdg`, **`xJB`** (the reading `xJ`: the census table at the any-label cut, at the root bytes), `xJS_eq`.
* **`PreOCS kc`**: the replay `PreOC` at S, `inPreD` at `vOCS`'s arguments (so `vOCS` and `PreOCS kc` share the
  prefix, `vOCS_eqD`), returning `(tr, root, wc, fr)` with the root THE DECODED ROOT and `(tr, wc, fr)` from the
  continuation `kc` (the reduction lane's: the census facts `hPreM`/`hPreW`/`hPre_no_trace`/`qPre` are about `kc`).
* **`hX_S`**: on every accepted run at S's families, `xJS U tg h64 hr (P.bind (PreOCS kc)) G = jcXW (xJB U tg h64 hr)
  (absOfC …) (P.bind (vOCS …)) … G`; at `P := aProj s0 A` its left side is `FinalCSJ2.XfS … (PreOCS kc) A G` (`rfl`).

No premise carries a conclusion; no probability bound; the constant is untouched.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the cut composition on a concrete log (`sbx_cut`: the weak reader cuts
before the strong one's absorb) and its failure control (`sbx_cut_fail`: without the implication premise the
composition differs).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBVdS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FinalCSJ2
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SBX

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.ProtocolClassify
open ZK60.J ZK60.J.Blk ZK60.J.Run
open ZK60.B6b ZK60.B6b.TowerExec
open ZK60.Lib.SegmentRun
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JRunSoundClosure.Replay (jcNewOC jcNewOC_run jcOpsN)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Pfx (jOpsOC_append4 absOfC_absorbMsg4 jOpsOC_bind_mem runOps_key4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VSing (inPre)
open ZK60.Lib.SegmentRun.JTowerSound.LaterFamJ (absAny)
open ZK60.Lib.SegmentRun.JTowerSound.FirstJointJ (sJ)
open ZK60.Lib.SegmentRun.JTowerSound.FirstJointJCov (jointSrcFlat)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CenFirstA (rootX)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CenFirstAS (xJS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CenSrcSJ (jointSrcVS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBIO (jcXW jcLgW)
open ZK60.Circuit (GF)

/-! ## 1. Cuts at two absorb readers -/

section Cut

variable {Q D β γ : Type} [DecidableEq β] [DecidableEq γ]

theorem cutAt_cons' (absOf : Q → Option β) (r : β) (a : Q × D) (l : List (Q × D)) :
    cutAt absOf r (a :: l) = if absOf a.1 = some r then [] else a :: cutAt absOf r l := by
  unfold cutAt
  by_cases h : absOf a.1 = some r
  · simp [List.findIdx_cons, isAbsAt, h]
  · simp [List.findIdx_cons, isAbsAt, h]

/-- **A cut at a stronger reader, then at a weaker one, is the weaker cut.** -/
theorem cutAt_cutAt (p : Q → Option β) (q : Q → Option γ) (r : β) (r' : γ)
    (himp : ∀ y, q y = some r' → p y = some r) : ∀ lg : List (Q × D), cutAt p r (cutAt q r' lg) = cutAt p r lg
  | [] => by simp [cutAt]
  | a :: l => by
    rw [cutAt_cons' q, cutAt_cons' p]
    by_cases hq : q a.1 = some r'
    · rw [if_pos hq, if_pos (himp _ hq)]
      simp [cutAt]
    · rw [if_neg hq, cutAt_cons' p, cutAt_cutAt p q r r' himp l]

end Cut

/-! ## 2. The run's chain reader and the any-label reader -/

section Abs

variable {L : ℕ} (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
  (hL : (startMsg domain).length ≤ L)

/-- **An absorb on the run's chain is an absorb under some label.** -/
theorem absAny_of_absOfC (y : QB L) (x : List UInt8) (h : absOfC (chainEncB key domain hs L hL) y = some x) :
    absAny y = digOf? x := by
  unfold absOfC at h
  unfold absAny
  change (match (if y.1 = key then
      match decodeLink y.2.1 with
      | none => none
      | some p => if h : p.2.1.len ≤ L then some (p.1, (⟨p.2.1, p.2.2, h⟩ : ItB L)) else none
    else none) with
    | some (_, it) => match it.1 with
      | .absorb _ x => some x
      | .squeeze _ => none
    | none => none) = some x at h
  by_cases hk : y.1 = key
  · rw [if_pos hk] at h
    rcases hd : decodeLink y.2.1 with _ | ⟨d, ⟨it, hok⟩⟩
    · rw [hd] at h
      cases h
    · rw [hd] at h
      dsimp only at h
      split_ifs at h with hlen
      cases it with
      | absorb l x' =>
        simp only [Option.some.injEq] at h
        subst h
        rfl
      | squeeze c => cases h
  · rw [if_neg hk] at h
    cases h

/-- At a digest's bytes. -/
theorem absAny_of_absOfC_dig (y : QB L) (r : Dig) (h : absOfC (chainEncB key domain hs L hL) y = some r.toList) :
    absAny y = some r := by
  rw [absAny_of_absOfC key domain hs hL y _ h, digOf?_toList]

end Abs

/-! ## 3. The pass's prefix with the decoded IN-C segment passed on -/

section Pre

variable {L : ℕ} {Bytes InSeg : Type}

/-- **`VSing.inPre` with the decoded segment passed on** to the continuation. -/
def inPreD {β : Type} (domain : List UInt8) (key : Option Dig) (hdr : List Op) (inOps : InSeg → List Op) (inLen : ℕ)
    (stmtD0 : Dig → Dig) (st0 : Tr → Dig) (posC : Tr → OC (QB L) Dig Dig)
    (decInC : Bytes → Dig → Dig → OC (QB L) Dig (Option (InSeg × Dig × Dig))) (segs : List Bytes) (dflt : β)
    (cont : Tr → InSeg × Dig × Dig → Tr × List Op → OC (QB L) Dig β) : OC (QB L) Dig β :=
  (jcNewOC domain key).bind fun tn => (jOpsOC tn hdr).bind fun t0 =>
    match segs[0]? with
    | none => .ret dflt
    | some raw0 => (posC t0).bind fun p0 => (decInC raw0 (st0 t0) p0).bind fun od =>
      match od with
      | none => .ret dflt
      | some d =>
        (jcOpsN (2 + inLen) t0 (jBindOps (stmtD0 (st0 t0)) d.2.1 ++ inOps d.1)).bind fun t1 =>
          cont t0 d (t1, hdr ++ jBindOps (stmtD0 (st0 t0)) d.2.1 ++ inOps d.1)

theorem inPre_eqD {β : Type} (domain : List UInt8) (key : Option Dig) (hdr : List Op) (inOps : InSeg → List Op)
    (inLen : ℕ) (stmtD0 : Dig → Dig) (st0 : Tr → Dig) (posC : Tr → OC (QB L) Dig Dig)
    (decInC : Bytes → Dig → Dig → OC (QB L) Dig (Option (InSeg × Dig × Dig))) (segs : List Bytes) (dflt : β)
    (cont : Tr → Tr × List Op → OC (QB L) Dig β) :
    inPre domain key hdr inOps inLen stmtD0 st0 posC decInC segs dflt cont
      = inPreD domain key hdr inOps inLen stmtD0 st0 posC decInC segs dflt (fun t0 _ x => cont t0 x) := rfl

/-- **The common prefix**: once segment 0 decodes (to `d`), every `inPreD` (any default, any continuation) has the log
`C ++ (continuation's log)` and the continuation's value, with the same `C` and the same continuation input; `C` asks
`bind_root`'s absorb of the decoded root. -/
theorem inPreD_split (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (h99 : 99 ≤ L) (hdr : List Op) (inOps : InSeg → List Op) (inLen : ℕ)
    (stmtD0 : Dig → Dig) (st0 : Tr → Dig) (posC : Tr → OC (QB L) Dig Dig)
    (decInC : Bytes → Dig → Dig → OC (QB L) Dig (Option (InSeg × Dig × Dig))) (segs : List Bytes)
    (G : QB L → Dig) (raw0 : Bytes) (h0 : segs[0]? = some raw0) (d : InSeg × Dig × Dig)
    (hd : (decInC raw0 (st0 (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) hdr))
      ((posC (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) hdr)).run G)).run G = some d) :
    ∃ (C : List (QB L × Dig)) (x : Tr × List Op),
      (∃ e ∈ C, absOfC (chainEncB key domain hs L hL) e.1 = some d.2.1.toList) ∧
      ∀ (β : Type) (dflt : β) (cont : Tr → InSeg × Dig × Dig → Tr × List Op → OC (QB L) Dig β),
        ((inPreD domain key hdr inOps inLen stmtD0 st0 posC decInC segs dflt cont).runLog G).2
            = C ++ ((cont (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) hdr) d x).runLog G).2 ∧
          (inPreD domain key hdr inOps inLen stmtD0 st0 posC decInC segs dflt cont).run G
            = (cont (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) hdr) d x).run G := by
  set t0 := runOps (liftH G) (Tr.newKeyed (liftH G) domain key) hdr with ht0
  set ops := jBindOps (stmtD0 (st0 t0)) d.2.1 ++ inOps d.1 with hops
  refine ⟨((jcNewOC (L := L) domain key).runLog G).2
      ++ (((jOpsOC (L := L) (Tr.newKeyed (liftH G) domain key) hdr).runLog G).2
      ++ (((posC t0).runLog G).2 ++ (((decInC raw0 (st0 t0) ((posC t0).run G)).runLog G).2
      ++ ((jcOpsN (L := L) (2 + inLen) t0 ops).runLog G).2))),
    ((jcOpsN (L := L) (2 + inLen) t0 ops).run G, hdr ++ jBindOps (stmtD0 (st0 t0)) d.2.1 ++ inOps d.1), ?_, ?_⟩
  · -- the root absorb is in the `bind_root` part of the capped IN-C replay
    have htk : List.take (2 + inLen) ops = jBindOps (stmtD0 (st0 t0)) d.2.1 ++ List.take inLen (inOps d.1) := by
      rw [hops, show 2 + inLen = inLen + 1 + 1 by omega]
      rfl
    obtain ⟨e, he, hk, st, hy⟩ := jOpsOC_bind_mem G t0 (stmtD0 (st0 t0)) d.2.1 h99
    refine ⟨e, ?_, ?_⟩
    · have hm : e ∈ ((jcOpsN (L := L) (2 + inLen) t0 ops).runLog G).2 := by
        unfold jcOpsN
        rw [htk, jOpsOC_append4, OC.runLog_bind]
        exact List.mem_append_left _ he
      simp only [List.mem_append]
      exact Or.inr (Or.inr (Or.inr (Or.inr hm)))
    · refine absOfC_absorbMsg4 key domain hs hL e.1 st labJRoot d.2.1.toList ?_ hy
        ⟨by simp [labJRoot], by simp⟩ (by simpa [labJRoot] using h99)
      rw [hk, ht0, runOps_key4]
      rfl
  · intro β dflt cont
    have hnew : (jcNewOC (L := L) domain key).run G = Tr.newKeyed (liftH G) domain key := jcNewOC_run domain key G
    have hops0 : (jOpsOC (L := L) (Tr.newKeyed (liftH G) domain key) hdr).run G = t0 := by
      rw [ht0]; exact jOpsOC_run G _ hdr
    constructor
    · unfold inPreD
      rw [OC.runLog_bind, hnew, OC.runLog_bind, hops0]
      simp only [h0]
      rw [OC.runLog_bind, OC.runLog_bind, hd]
      simp only
      rw [OC.runLog_bind]
      simp only [List.append_assoc]
      rfl
    · unfold inPreD
      rw [OC.run_bind, hnew, OC.run_bind, hops0]
      simp only [h0]
      rw [OC.run_bind, OC.run_bind, hd]
      simp only
      rw [OC.run_bind]

end Pre

/-! ## 4. The reading `xJ` and the replay `PreOC` at S; `hX` -/

section AtS

open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2)
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (lrV2OC)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.InstalledReceiptLaw (JFrames)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHBr (vOCS rtSJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinASJ (sES sRS sBS sIS sBTS sJTS aF aSg)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (viDS pDS icsDS decOS iRL_pos iRL_decodeIn)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VInJ (inOpsJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.PosOC (posOC)

variable {K : Type} [Field K] [Algebra GF K]

/-- The census table at a log cut at a root (any-label cut). -/
noncomputable def xJF {L : ℕ} (U : K) (tags : Role → MTag) (h64 : 64 ≤ L) (hr : 32 + 8 * sJ.lanes ≤ L)
    (lg : List (QB L × Dig)) (r : Dig) : ℕ → K :=
  jointSrcFlat U (jointSrcVS (K := K) tags L h64 hr (cutAt absAny r lg) r)

/-- Root bytes as a digest (`zeroDig` when absent or not 32 bytes). -/
def rdg (rb : Option (List UInt8)) : Dig :=
  match rb with
  | some x => (digOf? x).getD zeroDig
  | none => zeroDig

/-- **THE READING `xJ` OF THE BLOCK INSTANCES AT S**: the census table at the any-label cut of the given log at the
root bytes. -/
noncomputable def xJB {L : ℕ} (U : K) (tags : Role → MTag) (h64 : 64 ≤ L) (hr : 32 + 8 * sJ.lanes ≤ L) :
    List (QB L × Dig) → Option (List UInt8) → ℕ → K :=
  fun lg rb => xJF U tags h64 hr lg (rdg rb)

theorem xJS_eq {L : ℕ} (U : K) (tags : Role → MTag) (h64 : 64 ≤ L) (hr : 32 + 8 * sJ.lanes ≤ L)
    (M : OC (QB L) Dig (Option (Tr × Dig × List SiteJ × LaterP))) (G : QB L → Dig) :
    xJS U tags h64 hr M G = xJF U tags h64 hr (M.runLog G).2 (rootX (M.run G)) := rfl

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) {R : ClassifyRunPublicP shieldS0}
  (cfg : JDeployedConfigS Hdr PB Θ R)

/-- **THE REPLAY `PreOC` AT S**: `vOCS`'s prefix (header, IN-C decode, `bind_root`, IN-C's operations), then the
continuation `kc` (the census replay: transcript, wide claims, joint frame), returning the DECODED root. -/
noncomputable def PreOCS
    (kc : ClsStmt Hdr × JFrames → Tr → JInSeg (viDS cfg) (pDS cfg) × Dig × Dig → Tr × List Op →
      OC (QB Lq) Dig (Tr × List SiteJ × LaterP))
    (b : ClsStmt Hdr × JFrames) : OC (QB Lq) Dig (Option (Tr × Dig × List SiteJ × LaterP)) :=
  inPreD cfg.domain cfg.key (clsHdrOf cfg.hw b.1) (inOpsJ (viDS cfg) (pDS cfg) rcCx0) (jIncPart (pDS cfg)).len
    (cfg.pubAt b.1).stmtDigest Tr.state posOC (decOS Lq cfg b.1) b.2 none
    (fun t0 d x => (kc b t0 d x).bind fun z => .ret (some (z.1, d.2.1, z.2.1, z.2.2)))

variable (sJ0 : ClsStmt Hdr)
  (decOut : ClsStmt Hdr → List UInt8 → Dig → Dig → OC (QB Lq) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
  (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut)

/-- **`vOCS` is an `inPreD` at the same prefix arguments.** -/
theorem vOCS_eqD (b : ClsStmt Hdr × JFrames) :
    ∃ (dflt : SBHBr.OutS) (cont : Tr → JInSeg (viDS cfg) (pDS cfg) × Dig × Dig → Tr × List Op →
        OC (QB Lq) Dig SBHBr.OutS),
      vOCS Lq cfg sJ0 decOut d0 o0 b = inPreD cfg.domain cfg.key (clsHdrOf cfg.hw b.1)
        (inOpsJ (viDS cfg) (pDS cfg) rcCx0) (jIncPart (pDS cfg)).len (cfg.pubAt b.1).stmtDigest Tr.state posOC
        (decOS Lq cfg b.1) b.2 dflt cont := by
  obtain ⟨dflt, cont, h⟩ : ∃ (dflt : SBHBr.OutS) (cont : Tr → Tr × List Op → OC (QB Lq) Dig SBHBr.OutS),
      vOCS Lq cfg sJ0 decOut d0 o0 b = inPre cfg.domain cfg.key (clsHdrOf cfg.hw b.1)
        (inOpsJ (viDS cfg) (pDS cfg) rcCx0) (jIncPart (pDS cfg)).len (cfg.pubAt b.1).stmtDigest Tr.state posOC
        (decOS Lq cfg b.1) b.2 dflt cont := by
    unfold vOCS VSingT.vOCJsTG VSingT.vSingOCT
    exact ⟨_, _, rfl⟩
  exact ⟨dflt, fun t0 _ x => cont t0 x, h.trans (inPre_eqD _ _ _ _ _ _ _ _ _ _ _ _)⟩

variable (hhf : ∀ s : ClsStmt Hdr, 64 + ((cfg.hw s.hdr).shape.length + (cfg.hw s.hdr).params.length
    + (cfg.hw s.hdr).chunk.length + 84) ≤ Lq)

include hhf in
/-- **`hX` AT S**: on every accepted run at S's families read at the prover's statement, the census table of the
replay `PreOCS kc` (any continuation) equals J's matrix read from the run prover's log by `xJB`. -/
theorem hX_S (kc : ClsStmt Hdr × JFrames → Tr → JInSeg (viDS cfg) (pDS cfg) × Dig × Dig → Tr × List Op →
      OC (QB Lq) Dig (Tr × List SiteJ × LaterP))
    (P : OC (QB Lq) Dig (ClsStmt Hdr × JFrames)) (U : K) (tags : Role → MTag) (h64 : 64 ≤ Lq)
    (hr : 32 + 8 * sJ.lanes ≤ Lq) (hs : decodeLink (startMsg cfg.domain) = none)
    (hL : (startMsg cfg.domain).length ≤ Lq) (G : QB Lq → Dig)
    (hacc : RunAcc (aF (sES (Vi := viDS cfg) (prt := pDS cfg) cfg) P) (aF (sRS cfg (icsDS hL20 cfg)) P)
        (aF (sBS (Vi := viDS cfg) (prt := pDS cfg) cfg) P) (aF (sIS (Vi := viDS cfg) (prt := pDS cfg) cfg) P)
        (aF (sBTS (Vi := viDS cfg) (prt := pDS cfg) cfg) P) (aF (sJTS (Vi := viDS cfg) (prt := pDS cfg) cfg) P) blocks
        (aSg P) G) :
    xJS U tags h64 hr (P.bind (PreOCS Lq cfg kc)) G
      = jcXW (xJB U tags h64 hr) (absOfC (chainEncB cfg.key cfg.domain hs Lq hL))
          (P.bind (vOCS Lq cfg sJ0 decOut d0 o0)) (aF (sES (Vi := viDS cfg) (prt := pDS cfg) cfg) P)
          (aF (sRS cfg (icsDS hL20 cfg)) P) (aSg P) G := by
  obtain ⟨T⟩ := ZK60.J.accept_trace _ _ _ _ _ _ _ _ hacc
  have h99 : 99 ≤ Lq := le_trans (by norm_num) hL20
  -- the run's start transcript is the pass's
  have htr0 : T.tr0 = runOps (liftH G) (Tr.newKeyed (liftH G) cfg.domain cfg.key) (clsHdrOf cfg.hw (P.run G).1) :=
    (rtSJ Lq hL20 cfg hhf (P.run G).1).hstart G T.tr0 T.htr0
  -- the run's IN-C decode is the pass's decoder's run
  have hdec : (decOS Lq cfg (P.run G).1 T.raw0 (Tr.state T.tr0) ((posOC T.tr0).run G)).run G
      = some (T.inSeg, T.root, T.end0) := by
    have e1 := iRL_decodeIn lrV2OC (cfg.pubAt (P.run G).1) (icsDS hL20 cfg (P.run G).1) G T.raw0 (Tr.state T.tr0)
      ((posOC T.tr0).run G)
    have e2 := iRL_pos (cfg.pubAt (P.run G).1) (icsDS hL20 cfg (P.run G).1) G T.tr0
    have h := T.hdecIn
    exact (e1.symm.trans (by rw [← e2]; exact h))
  rw [htr0] at hdec
  have hraw : (P.run G).2[0]? = some T.raw0 := T.hraw0
  obtain ⟨C, x, ⟨e, heC, habs⟩, hsp⟩ := inPreD_split cfg.key cfg.domain hs hL h99 (clsHdrOf cfg.hw (P.run G).1)
    (inOpsJ (viDS cfg) (pDS cfg) rcCx0) (jIncPart (pDS cfg)).len (cfg.pubAt (P.run G).1).stmtDigest Tr.state posOC
    (decOS Lq cfg (P.run G).1) (P.run G).2 G T.raw0 hraw _ hdec
  obtain ⟨dV, cV, hV⟩ := vOCS_eqD Lq cfg sJ0 decOut d0 o0 (P.run G)
  have hpre := hsp _ none (fun t0 d x => (kc (P.run G) t0 d x).bind fun z => .ret (some (z.1, d.2.1, z.2.1, z.2.2)))
  have hvv := hsp _ dV cV
  -- the root
  have hroot : rootX ((P.bind (PreOCS Lq cfg kc)).run G) = T.root := by
    rw [OC.run_bind]
    show rootX ((inPreD _ _ _ _ _ _ _ _ _ _ _ _).run G) = _
    rw [hpre.2, OC.run_bind]
    rfl
  have hJr : jcRoot ((aF (sES (Vi := viDS cfg) (prt := pDS cfg) cfg) P) G) ((aF (sRS cfg (icsDS hL20 cfg)) P) G)
      (aSg P G) zeroDig = T.root := (jcRoot_trace T zeroDig).symm
  have hmem : ∃ e' ∈ (P.runLog G).2 ++ C, absAny e'.1 = some T.root :=
    ⟨e, List.mem_append_right _ heC, absAny_of_absOfC_dig cfg.key cfg.domain hs hL e.1 T.root habs⟩
  -- the two cuts end inside the common prefix
  have hcP : cutAt absAny T.root ((P.bind (PreOCS Lq cfg kc)).runLog G).2 = cutAt absAny T.root ((P.runLog G).2 ++ C) := by
    rw [OC.runLog_bind]
    show cutAt absAny T.root ((P.runLog G).2 ++ ((inPreD _ _ _ _ _ _ _ _ _ _ _ _).runLog G).2) = _
    rw [hpre.1, ← List.append_assoc, cutAt_append _ _ _ _ hmem]
  have hcV : cutAt absAny T.root ((P.bind (vOCS Lq cfg sJ0 decOut d0 o0)).runLog G).2
      = cutAt absAny T.root ((P.runLog G).2 ++ C) := by
    rw [OC.runLog_bind, hV, hvv.1, ← List.append_assoc, cutAt_append _ _ _ _ hmem]
  have hrdg : rdg (some T.root.toList) = T.root := by simp [rdg, digOf?_toList]
  rw [xJS_eq, hroot]
  show xJF U tags h64 hr _ T.root = xJB U tags h64 hr (Block.cutO (absOfC (chainEncB cfg.key cfg.domain hs Lq hL))
    (some (jcRoot ((aF (sES (Vi := viDS cfg) (prt := pDS cfg) cfg) P) G) ((aF (sRS cfg (icsDS hL20 cfg)) P) G)
      (aSg P G) zeroDig).toList) (jcLgW (P.bind (vOCS Lq cfg sJ0 decOut d0 o0)) G))
    (some (jcRoot ((aF (sES (Vi := viDS cfg) (prt := pDS cfg) cfg) P) G) ((aF (sRS cfg (icsDS hL20 cfg)) P) G)
      (aSg P G) zeroDig).toList)
  rw [hJr]
  unfold xJB
  rw [hrdg]
  show xJF U tags h64 hr _ T.root = xJF U tags h64 hr (cutAt _ T.root.toList (jcLgW _ G)) T.root
  unfold xJF jcLgW
  rw [cutAt_cutAt absAny (absOfC (chainEncB cfg.key cfg.domain hs Lq hL)) T.root T.root.toList
    (fun y hy => absAny_of_absOfC_dig cfg.key cfg.domain hs hL y T.root hy), hcP, hcV]

open ZK60.Lib.SegmentRun.JRunSoundClosure.AdaptDeployedJ (aProj)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinalSJ (AdvS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinalCSJ (fit64S fitRS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinalCSJ2 (XfS tgS)

include hhf in
/-- **`hX` AT THE BUNDLE'S MATRIX `XfS … (PreOCS kc) A`** (the bundle's `X` of `FinalCSJ3`), with the block instances'
reading `xJ := xJB U (tgS cfg) (fit64S hL20) (fitRS hL20)`: the named input `hX` of `SBVdS.vdSS3` at
`P := aProj s0 A`. -/
theorem hX_XfS (kc : ClsStmt Hdr × JFrames → Tr → JInSeg (viDS cfg) (pDS cfg) × Dig × Dig → Tr × List Op →
      OC (QB Lq) Dig (Tr × List SiteJ × LaterP))
    (U : K) (s0 : ClsStmt Hdr) (A : AdvS Hdr Lq) (hs : decodeLink (startMsg cfg.domain) = none)
    (hL : (startMsg cfg.domain).length ≤ Lq) (G : QB Lq → Dig)
    (hacc : RunAcc (aF (sES (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A))
        (aF (sRS cfg (icsDS hL20 cfg)) (aProj s0 A))
        (aF (sBS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A))
        (aF (sIS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A))
        (aF (sBTS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A))
        (aF (sJTS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A)) blocks (aSg (aProj s0 A)) G) :
    XfS Lq hL20 R cfg U (PreOCS Lq cfg kc) s0 A G
      = jcXW (xJB U (tgS cfg) (fit64S hL20) (fitRS hL20)) (absOfC (chainEncB cfg.key cfg.domain hs Lq hL))
          ((aProj s0 A).bind (vOCS Lq cfg sJ0 decOut d0 o0)) (aF (sES (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A))
          (aF (sRS cfg (icsDS hL20 cfg)) (aProj s0 A)) (aSg (aProj s0 A)) G :=
  hX_S Lq hL20 cfg sJ0 decOut d0 o0 hhf kc (aProj s0 A) U (tgS cfg) (fit64S hL20) (fitRS hL20) hs hL G hacc

end AtS

/-! ## 5. Non-vacuity -/

section NV

/-- The strong reader: `2` reads as an absorb of `1`. -/
def sbxQ : ℕ → Option ℕ := fun y => if y = 2 then some 1 else none
/-- The weak reader: `1` and `2` read as absorbs of `0`. -/
def sbxP : ℕ → Option ℕ := fun y => if y = 1 ∨ y = 2 then some 0 else none
/-- A reader that does not follow from `sbxQ`. -/
def sbxP2 : ℕ → Option ℕ := fun y => if y = 3 then some 0 else none

theorem sbx_imp : ∀ y, sbxQ y = some 1 → sbxP y = some 0 := by
  intro y h
  unfold sbxQ at h
  unfold sbxP
  split_ifs at h with hy
  · simp [hy]

/-- The composition at a concrete log: the weak reader cuts at the first entry. -/
theorem sbx_cut :
    cutAt sbxP 0 (cutAt sbxQ 1 [((1 : ℕ), ()), (2, ()), (3, ())]) = [] ∧
      cutAt sbxP 0 [((1 : ℕ), ()), (2, ()), (3, ())] = [] :=
  ⟨by rw [cutAt_cutAt sbxP sbxQ 0 1 sbx_imp]; decide, by decide⟩

/-- **Failure control**: without the implication, the composition is not the weak cut (`[] ≠` the whole cut). -/
theorem sbx_cut_fail :
    cutAt sbxP2 0 (cutAt sbxQ 1 [((1 : ℕ), ()), (2, ()), (3, ())]) ≠ cutAt sbxP2 0 [((1 : ℕ), ()), (2, ()), (3, ())] := by
  decide

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := ∀ y, sbxQ y = some 1 → sbxP y = some 0
  honestAccepts _ := cutAt sbxP 0 (cutAt sbxQ 1 [((1 : ℕ), ()), (2, ()), (3, ())])
    = cutAt sbxP 0 [((1 : ℕ), ()), (2, ()), (3, ())]

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), sbx_imp, cutAt_cutAt sbxP sbxQ 0 1 sbx_imp _⟩

end NV

end ZK60.Lib.SegmentRun.JRunSoundClosure.SBX
