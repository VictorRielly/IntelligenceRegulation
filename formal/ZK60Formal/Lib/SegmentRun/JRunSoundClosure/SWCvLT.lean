/-
Profile J v2 (D109), the S bundle's item 4 (IN-C covers), part 17: **IN-C's split covers at ANY block stage and block
tower** (the trace-generic twins of `SWCvL`).

* **`stInSCoverT`**, **`stInSDCoverT`**: `SWCvL.stInSCoverT` / `stInSDCoverT` with the trace at any block stage and
  tower and the prefix `SWTr.pre0T Rt T`.

Premises: `SWCvL`'s, none added. Non-vacuity (`nonVacuitySpec`, `nonVacuity`), at S's run schedule (`SWTr.fxRtS`):
`hIv` holds at S's stage family; the split start bound holds at `34`, not at `35`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWCvUT
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWCvL
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.WinCvStL

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SWCvLT

open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound ZK60.TokenRun ZK60.Assembly ZK60.StageX
open ZK60.ProtocolClassify ZK60.Exec.StageV ZK60.Exec.StageCheck
open ZK60.Circuit (GF gP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.J ZK60.J.Run ZK60.J.Blk ZK60.Exec.Block
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages (jcsInRel jcsOutRel jcsEv jcsPix0)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinCvSt (wLog)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinStU (EvStUJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinStL (EvStSDJ EvStLkJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinCvStL (evStU_split)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWExt
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWTr (bindPreT pre0T jInHead_opsT jcsr_hXT jcsp_fit0T)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWLam
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWOpen
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWCvUT
open ZK60.B6b.TowerExec (BlockCfg FirstBlock Role)
open Code

/-! ## 1. IN-C's split covers -/

section InC

variable {K : Type} [Field K] [Algebra GF K] [Fintype K] [DecidableEq K] {L : ℕ}
variable {SrcC FP Blk WideClaims JointProof : Type}

/-- **IN-C'S SPLIT COVER AT A GENERIC STAGE FAMILY, EXTRACTOR AND INPUT ENDPOINT** (`WinCvStL.stInSCover`'s twin
over `SWCvU.stInUCoverT`): under `stInUCoverT`'s premises (without its start), a refused `jcsInRel` at J's census
matrix over the window log gives IN-C's slots + define union window event at `s1`, its LogUp window event at `s2`, or
IN-C's opening failure at the window log (stage header `Rt.hdr.length + 4`, `m = 15`). -/
theorem stInSCoverT (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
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
    -- the windows (rekey predicate, the run key's offset and forest rule, the two starts) and their prover
    (Rk : List UInt8 → Bool) (o : UInt64) (Wf : UInt64 → ℕ) (s1 s2 : ℕ)
    (h1 : s1 ≤ Rt.hdr.length + 4 + (7 + 15)) (h2 : s2 ≤ Rt.hdr.length + 4 + (7 + 15))
    {β : Type} (A : OC (QB L) Dig β)
    (ops : β → List Op) {G : QB L → Dig}
    (T : ZK60.J.RunTrace (E G) (R G) Bk (I G) BT (JT G) l (segs G))
    (hcan : Block.CoreCanon T.inSeg.1.core) (rest : List Op) (hrest : ∀ op ∈ rest, op.len ≤ L)
    (hops : ops (A.run G) = pre0T Rt T ++ rest)
    (hok : Link.StpOK (fun c => Wf (c + o)) 0 (Link.opsStps (ops (A.run G))))
    (hlab : ∀ lb x, Op.absorb lb x ∈ ops (A.run G) → Rk lb = false)
    (epX : StgVw L → Block.ZClaim → K) (XI : StgVw L → Fin 6 → Fin (2 ^ 8 + 256) → K)
    (hepX : ∀ v z, epX v z = claimSem U 6 8 256 (XI v) z) (hepL : ∀ n, 1 < n → VwLoc n epX)
    (tokX : (QB L → Dig) → shieldS0.Tok → GF)
    (hXI : ∀ (t : shieldS0.Tok) (hr : t.val / 2 ^ 8 < 6) (hc : t.val % 2 ^ 8 < 2 ^ 8 + 256),
      XI (stgVw (Exec.Block.absOfC (chainEncB key domain hs L hL)) (wLog A G)
        (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (pre0T Rt T ++ rest)))
        ⟨t.val / 2 ^ 8, hr⟩ ⟨t.val % 2 ^ 8, hc⟩ = algebraMap GF K (tokX G t))
    (hnot : ¬ jcsInRel Rp (Exec.Block.Join.W16.piB K) jcsPix0 tokX
      (jcXr xJ (Exec.Block.absOfC (chainEncB key domain hs L hL)) (wLog A) E R segs) G) :
    EvStSDJ U Rk key domain hs hL o Wf P0 (fun ch => Vi.bp (incCtx Vi.pub ch)) 15 (Rt.hdr.length + 4)
      (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero)) stgHostIn
      (sshΦICG U hbij xE P0 Vi n0 (Rt.hdr.length + 4) 15 ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH
        (jCsIOI U jcsEv xJ Rt.rootPos epX))
      sshDgI
      (stgFstICG U hbij xE P0 (vdWin Vi) n0 (Rt.hdr.length + 4) 15 ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH
        S (jCsIOI U jcsEv xJ Rt.rootPos epX)) s1 A ops G
    ∨ EvStLkJ U Rk key domain hs hL o Wf (fun ch => Vi.bp (incCtx Vi.pub ch)) 15 (Rt.hdr.length + 4)
      (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero)) eI
      (jcsi_ΛIG U xE Rp.inp Vi.pub Epad (Rt.hdr.length + 4) xJ Rt.rootPos) s2 A ops G
    ∨ StInOpenFailG U xE epX key domain hs hL Vi n0 (Rt.hdr.length + 4) rA rH S
      (jCsIOI U jcsEv xJ Rt.rootPos epX) G (A.runLog G).2
      (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (ops (A.run G))) := by
  rcases stInUCoverT key domain hs hL hL20 U hbij hU xE Rp hPV P0 Vi p cx0 Epad hE n0 rA rH S hrA xJ hIv Rt
    hin hm hP hgt hgeom h3 hd0 hd1 hd2 hN hN64 hti hvoc htB hbIn hGb hlt hlt12 hlc hbos hkap hns hVV hEmb hvP
    hV htok hcq hbosP hTP hkP hep hpow hlw8 hn0 eI Rk o Wf 0 A ops T hcan rest hrest hops hok hlab (Nat.zero_le _)
    epX XI hepX hepL tokX hXI hnot with hev | hx
  · exact (evStU_split U Rk key domain hs hL o Wf P0 _ 15 _ _ stgHostIn _ sshDgI eI _ _ 0 s1 s2 h1 h2 A ops G
      hev).elim Or.inl (fun h => Or.inr (Or.inl h))
  · exact Or.inr (Or.inr hx)

/-- **THE `sd` WINDOW'S COVER AT IN-C, AT A GENERIC STAGE FAMILY, EXTRACTOR AND INPUT ENDPOINT** (`WinCvStL.stInSDCover`'s
twin) (the closure lane's `hacc` for `jwGood (stage, sd) := ¬ (Ref ∧ ¬ EvStLkJ)`): a
refused `jcsInRel` without the LogUp window's event gives the union window's event or the opening failure. -/
theorem stInSDCoverT (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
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
    (Rk : List UInt8 → Bool) (o : UInt64) (Wf : UInt64 → ℕ) (s1 s2 : ℕ)
    (h1 : s1 ≤ Rt.hdr.length + 4 + (7 + 15)) (h2 : s2 ≤ Rt.hdr.length + 4 + (7 + 15))
    {β : Type} (A : OC (QB L) Dig β)
    (ops : β → List Op) {G : QB L → Dig}
    (T : ZK60.J.RunTrace (E G) (R G) Bk (I G) BT (JT G) l (segs G))
    (hcan : Block.CoreCanon T.inSeg.1.core) (rest : List Op) (hrest : ∀ op ∈ rest, op.len ≤ L)
    (hops : ops (A.run G) = pre0T Rt T ++ rest)
    (hok : Link.StpOK (fun c => Wf (c + o)) 0 (Link.opsStps (ops (A.run G))))
    (hlab : ∀ lb x, Op.absorb lb x ∈ ops (A.run G) → Rk lb = false)
    (epX : StgVw L → Block.ZClaim → K) (XI : StgVw L → Fin 6 → Fin (2 ^ 8 + 256) → K)
    (hepX : ∀ v z, epX v z = claimSem U 6 8 256 (XI v) z) (hepL : ∀ n, 1 < n → VwLoc n epX)
    (tokX : (QB L → Dig) → shieldS0.Tok → GF)
    (hXI : ∀ (t : shieldS0.Tok) (hr : t.val / 2 ^ 8 < 6) (hc : t.val % 2 ^ 8 < 2 ^ 8 + 256),
      XI (stgVw (Exec.Block.absOfC (chainEncB key domain hs L hL)) (wLog A G)
        (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (pre0T Rt T ++ rest)))
        ⟨t.val / 2 ^ 8, hr⟩ ⟨t.val % 2 ^ 8, hc⟩ = algebraMap GF K (tokX G t))
    (hnot : ¬ jcsInRel Rp (Exec.Block.Join.W16.piB K) jcsPix0 tokX
      (jcXr xJ (Exec.Block.absOfC (chainEncB key domain hs L hL)) (wLog A) E R segs) G)
    (hnl : ¬ EvStLkJ U Rk key domain hs hL o Wf (fun ch => Vi.bp (incCtx Vi.pub ch)) 15 (Rt.hdr.length + 4)
      (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero)) eI
      (jcsi_ΛIG U xE Rp.inp Vi.pub Epad (Rt.hdr.length + 4) xJ Rt.rootPos) s2 A ops G) :
    EvStSDJ U Rk key domain hs hL o Wf P0 (fun ch => Vi.bp (incCtx Vi.pub ch)) 15 (Rt.hdr.length + 4)
      (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero)) stgHostIn
      (sshΦICG U hbij xE P0 Vi n0 (Rt.hdr.length + 4) 15 ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH
        (jCsIOI U jcsEv xJ Rt.rootPos epX))
      sshDgI
      (stgFstICG U hbij xE P0 (vdWin Vi) n0 (Rt.hdr.length + 4) 15 ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH
        S (jCsIOI U jcsEv xJ Rt.rootPos epX)) s1 A ops G
    ∨ StInOpenFailG U xE epX key domain hs hL Vi n0 (Rt.hdr.length + 4) rA rH S
      (jCsIOI U jcsEv xJ Rt.rootPos epX) G (A.runLog G).2
      (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (ops (A.run G))) := by
  rcases stInSCoverT key domain hs hL hL20 U hbij hU xE Rp hPV P0 Vi p cx0 Epad hE n0 rA rH S hrA xJ hIv Rt
    hin hm hP hgt hgeom h3 hd0 hd1 hd2 hN hN64 hti hvoc htB hbIn hGb hlt hlt12 hlc hbos hkap hns hVV hEmb hvP
    hV htok hcq hbosP hTP hkP hep hpow hlw8 hn0 eI Rk o Wf s1 s2 h1 h2 A ops T hcan rest hrest hops hok hlab epX XI hepX hepL tokX hXI hnot with h | h | h
  · exact Or.inl h
  · exact absurd h hnl
  · exact Or.inr h

end InC

/-! ## Non-vacuity at S's run schedule -/

section NonVacS

open ZK60.ProtocolClassify (ClsStmt)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWTr (fxCfgS fxRtS fx_hIvS fxRtS_hdr fxRtS_inLen)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (viDS pDS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RelInst (iI)

/-- **Fixture at S's schedule**: the split windows' start bound `s ≤ Rt.hdr.length + 4 + (7 + 15)` holds at `34` and
fails at `35` (S's header `8`). -/
theorem fx_splitS (s : ClsStmt Unit) :
    34 ≤ (fxRtS s).hdr.length + 4 + (7 + 15) ∧ ¬ 35 ≤ (fxRtS s).hdr.length + 4 + (7 + 15) := by
  rw [fxRtS_hdr]; norm_num

/-- Premises: `hIv` at S's stage family. Honest: at S's run schedule the split windows start up to `34` (control: `35`
is past the bound), and both stage union caps are below `1`. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ClsStmt Unit
  premises s := ∀ (G : QB (2 ^ 20) → Dig) seg t t' recs pend br,
      (iI (Vi := viDS fxCfgS) (p := pDS fxCfgS) (L := 2 ^ 20) (fxCfgS.pubAt s) G).inC seg t
        = some (t', recs, pend, br) →
      ∃ e, jIncVerify (liftH G) (viDS fxCfgS) e seg.1 t = .ok ((recs, pend), t')
  honestAccepts s := (34 ≤ (fxRtS s).hdr.length + 4 + (7 + 15) ∧ ¬ 35 ≤ (fxRtS s).hdr.length + 4 + (7 + 15))
    ∧ ((3 : ℕ) : ENNReal) * WinSc.scEps (2 ^ 19) < 1

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨⟨(), zeroDig, 0⟩, fx_hIvS _, fx_splitS _, WinStU.stUCap_lt_one.1⟩

end NonVacS

end ZK60.Lib.SegmentRun.JRunSoundClosure.SWCvLT
