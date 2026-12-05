/-
D102 step 7, lane J7 WINDOW CORES (profile J, `w16b6j-dev-v1`), piece W28: **the split stage covers** (IN-C, OUT-C; the
ruling on FINDING 7, option (a)): a refused stage relation at the window prover's log lands in the stage's slots + define
draws union window (`WinStL.EvStSDJ`, start `s1`), in its LogUp window (`WinStL.EvStLkJ`, start `s2`), or in the stage's
opening failure (`WinCvStU.StInOpenFail` / `StOutOpenFail`), the covers of W25 split unchanged:

* `stRd_len` (a reading of a stage covers its header and head: `hdrLen + (7 + m)` entries);
* **`evStU_split`**: W24's three-branch event `WinStU.EvStUJ` (any start) is the union window's event at any
  `s1 ≤ hdrLen + (7 + m)` or the LogUp window's event at any `s2 ≤ hdrLen + (7 + m)` (the start's length side condition
  is re-derived from the branch's own reading);
* **`stInSCover`** / **`stOutSCover`**: `WinCvStU.stInUCover` / `stOutUCover` at the start `0` (so their premise `hs0`
  is met by `Nat.zero_le`) followed by `evStU_split`;
* the per-window form for the closure lane's twin of `RelInst.jwGood` (`JStW`, two windows per stage):
  `jwGood (stage, sd) := ¬ (Ref ∧ ¬ EvStLkJ)` and `jwGood (stage, lk) := ¬ (Ref ∧ EvStLkJ)`, with `Ref` the refused
  stage relation; **`stSplit_good`** (the two narrowed predicates give `¬ Ref`, a pure case split), **`stInSDCover`** /
  **`stOutSDCover`** (`Ref ∧ ¬ EvStLkJ` gives the union window's event or the opening failure: the `sd` window's `hacc`
  with `Xw` = the opening failure); the `lk` window's `hacc` is `Ref ∧ EvStLkJ → EvStLkJ` (no side event).

Named premises (none carries a conclusion): exactly `stInUCover`'s / `stOutUCover`'s WITHOUT the start `s0` and `hs0`,
plus the two starts' bounds `s1 ≤ hdrLen + (7 + m)` and `s2 ≤ hdrLen + (7 + m)` (positional; at J IN-C `s1 = hdrLen + 20`,
`s2 = hdrLen + 1` with `hdrLen + (7 + 15)`, OUT-C `s1 = hdrLen + 8`, `s2 = hdrLen + 1` with `hdrLen + (7 + 2)`).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `stSplit_good` at `Ref := False`, `Lk := False`; the narrowed `sd`
predicate holds at `Ref := True`, `Lk := True` while `Ref` holds, so the `lk` window is necessary (`stSplit_fail`); and
the LogUp and slot doom conjuncts have members (`RunFS.jcsf_lk_doom_fix`, `RunSl.jcsf_sl_doom_fix`). No probability bound.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.WinStL
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.WinCvStU

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.WinCvStL

open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound ZK60.TokenRun ZK60.Assembly ZK60.StageX
open ZK60.ProtocolClassify ZK60.Exec.StageV ZK60.Exec.StageCheck
open ZK60.Circuit (GF gP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.J ZK60.J.Run ZK60.J.Blk ZK60.Exec.Block
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages (jcsInRel jcsOutRel jcsEv jcsPix0)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.RunEp (endpointClaim)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.InCSat (jcsi_ΛI)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinCvSt (wLog)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinStU (EvStUJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinStL (EvStSDJ EvStLkJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinCvStU (StInOpenFail StOutOpenFail stInUCover stOutUCover)
open ZK60.B6b.TowerExec (BlockCfg FirstBlock Role)
open Code

/-! ## 1. The split of the union event -/

section Split

variable {K : Type} [Field K] [Algebra GF K] {L : ℕ}

/-- **A reading of a stage covers its header and head**: `hdrLen + (7 + m)` entries. -/
theorem stRd_len (key : Option Dig) (domain : List UInt8) (Pof : List Fp2 → Block.BlockParams) (m hdrLen : ℕ)
    (bgaOf : List Fp2 → Fp2 × Fp2 × Fp2) (G : QB L → Dig) (τ : List (TItem × Dig)) (hdr : List Op)
    (core : Block.Core) (ch : List Fp2) (rs : List Block.SlotRec)
    (hrd : StgRd key domain L Pof m hdrLen bgaOf G τ hdr core ch rs) : hdrLen + (7 + m) ≤ τ.length := by
  obtain ⟨hhl, -, -, -, -, T, -, hτ⟩ := hrd
  rw [hτ, Block.opTrace_length]
  simp only [List.length_append, StageFS.stageRootOps_length, hhl]
  omega

/-- The two narrowed good predicates give the stage relation (a pure case split). -/
theorem stSplit_good {Ref Lk : Prop} (hsd : ¬ (Ref ∧ ¬ Lk)) (hlk : ¬ (Ref ∧ Lk)) : ¬ Ref :=
  fun h => hlk ⟨h, by_contra fun hn => hsd ⟨h, hn⟩⟩

variable (U : K) (R : List UInt8 → Bool) (kS : Option Dig) (domain : List UInt8)
  (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L) (o : UInt64) (Wf : UInt64 → ℕ)
  (P0 : Block.BlockParams) (Pof : List Fp2 → Block.BlockParams) (m hdrLen : ℕ) (bgaOf : List Fp2 → Fp2 × Fp2 × Fp2)
  (hostOf : ℕ → List (ℕ × ℕ))
  (Φ : StgVw L → (k : ℕ) → List Fp2 × List (List Fp2) → (Fin (P0.draws k) → K) → K) (dg : ℕ → ℕ) (e : ℕ)
  (Λ : StgVw L → List (List UInt8 × K) → Prop) (F : StgVw L → (k : ℕ) → StageFS.SeenS → (Fin (stgN P0 k) → K) → K)

/-- **THE UNION EVENT SPLITS INTO THE TWO STAGE WINDOWS' EVENTS**: W24's three-branch event at any start `s0` is the
slots + define union window's event at `s1` (slot or define branch) or the LogUp window's event at `s2` (LogUp branch),
for any starts within the stage's header and head (the length side condition from the branch's reading). -/
theorem evStU_split (s0 s1 s2 : ℕ) (h1 : s1 ≤ hdrLen + (7 + m)) (h2 : s2 ≤ hdrLen + (7 + m))
    {β : Type} (A : OC (QB L) Dig β) (ops : β → List Op) (G : QB L → Dig)
    (hev : EvStUJ U R kS domain hs hL o Wf P0 Pof m hdrLen bgaOf hostOf Φ dg e Λ F s0 A ops G) :
    EvStSDJ U R kS domain hs hL o Wf P0 Pof m hdrLen bgaOf hostOf Φ dg F s1 A ops G
      ∨ EvStLkJ U R kS domain hs hL o Wf Pof m hdrLen bgaOf e Λ s2 A ops G := by
  obtain ⟨hok, hfit, hnr, -, hbr⟩ := hev
  have hlen : ∀ hdr core ch rs, StgRd kS domain L Pof m hdrLen bgaOf G
      (opTrace (liftH G) (Tr.newKeyed (liftH G) domain kS) (ops (A.run G))) hdr core ch rs →
      hdrLen + (7 + m) ≤ (ops (A.run G)).length := by
    intro hdr core ch rs hrd
    have h := stRd_len kS domain Pof m hdrLen bgaOf G _ hdr core ch rs hrd
    rwa [Block.opTrace_length] at h
  rcases hbr with ⟨hS, hT⟩ | ⟨hD, hDV⟩ | ⟨hK, hLV⟩
  · refine Or.inl ⟨hok, hfit, hnr, ?_, Or.inl ⟨hS, hT⟩⟩
    obtain ⟨hdr, core, ch, rs, hrd, -⟩ := hS
    exact le_trans h1 (hlen hdr core ch rs hrd)
  · refine Or.inl ⟨hok, hfit, hnr, ?_, Or.inr ⟨hD, hDV⟩⟩
    obtain ⟨hdr, core, ch, rs, hrd, -⟩ := hD
    exact le_trans h1 (hlen hdr core ch rs hrd)
  · refine Or.inr ⟨hok, hfit, hnr, ?_, hK, hLV⟩
    obtain ⟨hdr, core, ch, rs, hrd, -⟩ := hK
    exact le_trans h2 (hlen hdr core ch rs hrd)

end Split

/-! ## 2. IN-C's split cover -/

section InC

variable {K : Type} [Field K] [Algebra GF K] [Fintype K] [DecidableEq K] {L : ℕ}
variable {SrcC FP Blk WideClaims JointProof : Type} {Hdr : Type}

local notation "CinJu" tag => epTokenCommit (St := ClsStmt Hdr) 6 1 shdP_epPos_injective shdP_epPlace
    (epxMsg 6 1 shdP_epPlace shdP_epPos) (epxMsg_place 6 1 shdP_epPlace shdP_epPos shdP_epPlace_injective)
    EpxSalt.pads EpxSalt.salts EpxSalt.paths (ClsStmt.inRoot (Hdr := Hdr)) tag

/-- **IN-C'S SPLIT COVER**: under `WinCvStU.stInUCover`'s premises (without its start), a refused `jcsInRel` at J's census
matrix over the window log gives IN-C's slots + define union window event at `s1`, its LogUp window event at `s2`, or
IN-C's opening failure at the window log (stage header `Rt.hdr.length + 4`, `m = 15`). -/
theorem stInSCover (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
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
    -- the windows (rekey predicate, the run key's offset and forest rule, the two starts) and their prover
    (Rk : List UInt8 → Bool) (o : UInt64) (Wf : UInt64 → ℕ) (s1 s2 : ℕ)
    (h1 : s1 ≤ Rt.hdr.length + 4 + (7 + 15)) (h2 : s2 ≤ Rt.hdr.length + 4 + (7 + 15))
    {β : Type} (A : OC (QB L) Dig β)
    (ops : β → List Op) (mS : ℕ → ℕ) {G : QB L → Dig}
    (T : JTrace E R (fun G => jStageStepsS (liftH G) Vi p epRoot Vo) JT J tags cfg first l segs G)
    (hcan : Block.CoreCanon T.inSeg.1.core) (rest : List Op) (hrest : ∀ op ∈ rest, op.len ≤ L)
    (hops : ops (A.run G) = Rt.preOps mS T 0 ++ rest)
    (hok : Link.StpOK (fun c => Wf (c + o)) 0 (Link.opsStps (ops (A.run G))))
    (hlab : ∀ lb x, Op.absorb lb x ∈ ops (A.run G) → Rk lb = false)
    (hcl : let C := shdP_cin Hdr tag
           let ops := epxOps tag L h64 key domain hs hL abRdIn 11 6 (N := 2 ^ 11) (wLog A G) s
           CloseIn (LinearMap.range (encLin (Q := C.Q) C.pts C.form)) 768 (exX ops) (exU ops))
    (hnot : ¬ jcsInRel Rp (Exec.Block.Join.W16.piB K) jcsPix0
      (fun G t => ((CinJu tag).decodeIn
        (fun j => epxAt tag L h64 key domain hs hL abRdIn 11 6 s.inRoot (wLog A G) j.val) 768).1
        ((CinJu tag).place (shdP_epPos t).1) (shdP_epPos t).2)
      (jcXr xJ (Exec.Block.absOfC (chainEncB key domain hs L hL)) (wLog A) E R segs) G) :
    EvStSDJ U Rk key domain hs hL o Wf P0 (fun ch => Vi.bp (incCtx Vi.pub ch)) 15 (Rt.hdr.length + 4)
      (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero)) stgHostIn
      (sshΦIC U hbij tag h64 P0 Vi n0 (Rt.hdr.length + 4) 15 ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH
        (jCsIOI U jcsEv xJ Rt.rootPos (endpointClaim tag L h64 key domain hs hL U)))
      sshDgI
      (stgFstIC U hbij tag h64 P0 (vdWin Vi) n0 (Rt.hdr.length + 4) 15 ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH
        S (jCsIOI U jcsEv xJ Rt.rootPos (endpointClaim tag L h64 key domain hs hL U))) s1 A ops G
    ∨ EvStLkJ U Rk key domain hs hL o Wf (fun ch => Vi.bp (incCtx Vi.pub ch)) 15 (Rt.hdr.length + 4)
      (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero)) eI
      (jcsi_ΛI U tag h64 Rp.inp Vi.pub Epad (Rt.hdr.length + 4) xJ Rt.rootPos) s2 A ops G
    ∨ StInOpenFail U tag h64 key domain hs hL Vi n0 (Rt.hdr.length + 4) rA rH S
      (jCsIOI U jcsEv xJ Rt.rootPos (endpointClaim tag L h64 key domain hs hL U)) G (A.runLog G).2
      (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (ops (A.run G))) := by
  rcases stInUCover key domain hs hL hL20 U hbij hU tag h64 Rp hPV P0 Vi p cx0 epRoot Vo Epad hE n0 rA rH S hrA xJ Rt
    hw s hhdr hin hm hP hgt hgeom h3 hd0 hd1 hd2 hN hN64 hti hvoc htB hbIn hGb hlt hlt12 hlc hbos hkap hns hVV hEmb hvP
    hV htok hcq hbosP hTP hkP hep hpow hlw8 hn0 eI Rk o Wf 0 A ops mS T hcan rest hrest hops hok hlab (Nat.zero_le _)
    hcl hnot with hev | hx
  · exact (evStU_split U Rk key domain hs hL o Wf P0 _ 15 _ _ stgHostIn _ sshDgI eI _ _ 0 s1 s2 h1 h2 A ops G
      hev).elim Or.inl (fun h => Or.inr (Or.inl h))
  · exact Or.inr (Or.inr hx)

/-- **THE `sd` WINDOW'S COVER AT IN-C** (the closure lane's `hacc` for `jwGood (stage, sd) := ¬ (Ref ∧ ¬ EvStLkJ)`): a
refused `jcsInRel` without the LogUp window's event gives the union window's event or the opening failure. -/
theorem stInSDCover (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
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
    (Rk : List UInt8 → Bool) (o : UInt64) (Wf : UInt64 → ℕ) (s1 s2 : ℕ)
    (h1 : s1 ≤ Rt.hdr.length + 4 + (7 + 15)) (h2 : s2 ≤ Rt.hdr.length + 4 + (7 + 15))
    {β : Type} (A : OC (QB L) Dig β)
    (ops : β → List Op) (mS : ℕ → ℕ) {G : QB L → Dig}
    (T : JTrace E R (fun G => jStageStepsS (liftH G) Vi p epRoot Vo) JT J tags cfg first l segs G)
    (hcan : Block.CoreCanon T.inSeg.1.core) (rest : List Op) (hrest : ∀ op ∈ rest, op.len ≤ L)
    (hops : ops (A.run G) = Rt.preOps mS T 0 ++ rest)
    (hok : Link.StpOK (fun c => Wf (c + o)) 0 (Link.opsStps (ops (A.run G))))
    (hlab : ∀ lb x, Op.absorb lb x ∈ ops (A.run G) → Rk lb = false)
    (hcl : let C := shdP_cin Hdr tag
           let ops := epxOps tag L h64 key domain hs hL abRdIn 11 6 (N := 2 ^ 11) (wLog A G) s
           CloseIn (LinearMap.range (encLin (Q := C.Q) C.pts C.form)) 768 (exX ops) (exU ops))
    (hnot : ¬ jcsInRel Rp (Exec.Block.Join.W16.piB K) jcsPix0
      (fun G t => ((CinJu tag).decodeIn
        (fun j => epxAt tag L h64 key domain hs hL abRdIn 11 6 s.inRoot (wLog A G) j.val) 768).1
        ((CinJu tag).place (shdP_epPos t).1) (shdP_epPos t).2)
      (jcXr xJ (Exec.Block.absOfC (chainEncB key domain hs L hL)) (wLog A) E R segs) G)
    (hnl : ¬ EvStLkJ U Rk key domain hs hL o Wf (fun ch => Vi.bp (incCtx Vi.pub ch)) 15 (Rt.hdr.length + 4)
      (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero)) eI
      (jcsi_ΛI U tag h64 Rp.inp Vi.pub Epad (Rt.hdr.length + 4) xJ Rt.rootPos) s2 A ops G) :
    EvStSDJ U Rk key domain hs hL o Wf P0 (fun ch => Vi.bp (incCtx Vi.pub ch)) 15 (Rt.hdr.length + 4)
      (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero)) stgHostIn
      (sshΦIC U hbij tag h64 P0 Vi n0 (Rt.hdr.length + 4) 15 ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH
        (jCsIOI U jcsEv xJ Rt.rootPos (endpointClaim tag L h64 key domain hs hL U)))
      sshDgI
      (stgFstIC U hbij tag h64 P0 (vdWin Vi) n0 (Rt.hdr.length + 4) 15 ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH
        S (jCsIOI U jcsEv xJ Rt.rootPos (endpointClaim tag L h64 key domain hs hL U))) s1 A ops G
    ∨ StInOpenFail U tag h64 key domain hs hL Vi n0 (Rt.hdr.length + 4) rA rH S
      (jCsIOI U jcsEv xJ Rt.rootPos (endpointClaim tag L h64 key domain hs hL U)) G (A.runLog G).2
      (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (ops (A.run G))) := by
  rcases stInSCover key domain hs hL hL20 U hbij hU tag h64 Rp hPV P0 Vi p cx0 epRoot Vo Epad hE n0 rA rH S hrA xJ Rt
    hw s hhdr hin hm hP hgt hgeom h3 hd0 hd1 hd2 hN hN64 hti hvoc htB hbIn hGb hlt hlt12 hlc hbos hkap hns hVV hEmb hvP
    hV htok hcq hbosP hTP hkP hep hpow hlw8 hn0 eI Rk o Wf s1 s2 h1 h2 A ops mS T hcan rest hrest hops hok hlab hcl
    hnot with h | h | h
  · exact Or.inl h
  · exact absurd h hnl
  · exact Or.inr h

end InC

/-! ## 3. OUT-C's split cover -/

section OutC

variable {K : Type} [Field K] [Algebra GF K] [Fintype K] [DecidableEq K] {L : ℕ}
variable {SrcC FP Blk WideClaims JointProof Bytes : Type}

/-- **OUT-C'S SPLIT COVER**: under `WinCvStU.stOutUCover`'s premises (without its start), a refused `jcsOutRel` at J's
census matrix over the window log gives OUT-C's slots + define union window event at `s1`, its LogUp window event at
`s2`, or OUT-C's opening failure at the window log (stage header `hdrO`, `m = 2`). -/
theorem stOutSCover (U : K) (tag : MTag) (h64 : 64 ≤ L)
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
    (hgeomL : ∀ k, k < Vo.bp.geom.slots.length → 56 + 16 * ((Block.slotShape Vo.bp k).2.2 + 1) ≤ L
      ∧ 55 + 16 * Block.slotTerms Vo.bp k ≤ L)
    (Rk : List UInt8 → Bool) (o : UInt64) (Wf : UInt64 → ℕ) (hdrO s1 s2 : ℕ)
    (h1 : s1 ≤ hdrO + (7 + 2)) (h2 : s2 ≤ hdrO + (7 + 2)) {β : Type} (A : OC (QB L) Dig β)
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
    (hnot : ¬ jcsOutRel Rp (Exec.Block.Join.W16.piB K) jcsPix0 b
      (jcXr xJ (Block.absOfC (chainEncB key domain hs L hL)) (wLog A) E R segs) G) :
    EvStSDJ U Rk key domain hs hL o Wf P0 (fun _ => Vo.bp) 2 hdrO OutcV.bga (stgHostOut P0)
      (sshΦO U hbij tag h64 P0 (fun _ => Vo) n0 hdrO ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH
        (jCsIOO U jcsEv xJ Rt.rootPos))
      sshDgO
      (stgFstO U hbij tag h64 P0 (vdWout (fun _ => Vo)) n0 hdrO ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH S
        (jCsIOO U jcsEv xJ Rt.rootPos)) s1 A ops G
    ∨ EvStLkJ U Rk key domain hs hL o Wf (fun _ => Vo.bp) 2 hdrO OutcV.bga e (shd_ΛO U tag h64 O hdrO) s2 A ops G
    ∨ StOutOpenFail U tag h64 key domain hs hL Vo n0 hdrO rA rH S (jCsIOO U jcsEv xJ Rt.rootPos) G (A.runLog G).2
      (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (ops (A.run G))) := by
  rcases stOutUCover U tag h64 hbij hU key domain hs hL hL20 O P0 Vi p epRoot Vo b n0 rA rH S e xJ hrA hP hgt hgeomO h7
    hN hN64 hGb hOL hllo hldo hltab hdB hlift htB hbo hdPad hlt hlt12 hlc hOllo hOldo hOltab hOlt Rp hPv hb hverd hrowR
    hcc hlim hdd hwl hwD hg0 hcn htn hceps Rt mtag mS hPm hgeom hdecS hgeomL Rk o Wf hdrO 0 A ops hn0 hpos8 T hfitB
    hcanO hshO rest hrest hO hops hok hlab (Nat.zero_le _) hnot with hev | hx
  · exact (evStU_split U Rk key domain hs hL o Wf P0 _ 2 hdrO OutcV.bga (stgHostOut P0) _ sshDgO e _ _ 0 s1 s2 h1 h2
      A ops G hev).elim Or.inl (fun h => Or.inr (Or.inl h))
  · exact Or.inr (Or.inr hx)

/-- **THE `sd` WINDOW'S COVER AT OUT-C** (the closure lane's `hacc` for `jwGood (stage, sd) := ¬ (Ref ∧ ¬ EvStLkJ)`): a
refused `jcsOutRel` without the LogUp window's event gives the union window's event or the opening failure. -/
theorem stOutSDCover (U : K) (tag : MTag) (h64 : 64 ≤ L)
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
    (hgeomL : ∀ k, k < Vo.bp.geom.slots.length → 56 + 16 * ((Block.slotShape Vo.bp k).2.2 + 1) ≤ L
      ∧ 55 + 16 * Block.slotTerms Vo.bp k ≤ L)
    (Rk : List UInt8 → Bool) (o : UInt64) (Wf : UInt64 → ℕ) (hdrO s1 s2 : ℕ)
    (h1 : s1 ≤ hdrO + (7 + 2)) (h2 : s2 ≤ hdrO + (7 + 2)) {β : Type} (A : OC (QB L) Dig β)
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
    (hnot : ¬ jcsOutRel Rp (Exec.Block.Join.W16.piB K) jcsPix0 b
      (jcXr xJ (Block.absOfC (chainEncB key domain hs L hL)) (wLog A) E R segs) G)
    (hnl : ¬ EvStLkJ U Rk key domain hs hL o Wf (fun _ => Vo.bp) 2 hdrO OutcV.bga e (shd_ΛO U tag h64 O hdrO) s2 A ops
      G) :
    EvStSDJ U Rk key domain hs hL o Wf P0 (fun _ => Vo.bp) 2 hdrO OutcV.bga (stgHostOut P0)
      (sshΦO U hbij tag h64 P0 (fun _ => Vo) n0 hdrO ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH
        (jCsIOO U jcsEv xJ Rt.rootPos))
      sshDgO
      (stgFstO U hbij tag h64 P0 (vdWout (fun _ => Vo)) n0 hdrO ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH S
        (jCsIOO U jcsEv xJ Rt.rootPos)) s1 A ops G
    ∨ StOutOpenFail U tag h64 key domain hs hL Vo n0 hdrO rA rH S (jCsIOO U jcsEv xJ Rt.rootPos) G (A.runLog G).2
      (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (ops (A.run G))) := by
  rcases stOutSCover U tag h64 hbij hU key domain hs hL hL20 O P0 Vi p epRoot Vo b n0 rA rH S e xJ hrA hP hgt hgeomO h7
    hN hN64 hGb hOL hllo hldo hltab hdB hlift htB hbo hdPad hlt hlt12 hlc hOllo hOldo hOltab hOlt Rp hPv hb hverd hrowR
    hcc hlim hdd hwl hwD hg0 hcn htn hceps Rt mtag mS hPm hgeom hdecS hgeomL Rk o Wf hdrO s1 s2 h1 h2 A ops hn0 hpos8 T
    hfitB hcanO hshO rest hrest hO hops hok hlab hnot with h | h | h
  · exact Or.inl h
  · exact absurd h hnl
  · exact Or.inr h

end OutC

/-! ## Non-vacuity -/

section NonVac

open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.RunSl (jcsf_sl_doom_fix)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.RunFS (jcsf_lk_doom_fix)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.InCSat (jcsiFixI)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.OutC (jcsoRp)

/-- **Failure fixture**: without the `lk` window (the narrowed `sd` predicate alone), `Ref := True`, `Lk := True` meet
the `sd` predicate while the stage relation is refused. -/
theorem stSplit_fail : ¬ (True ∧ ¬ True) ∧ True := ⟨fun h => h.2 trivial, trivial⟩

/-- The component's non-vacuity (gate convention): `stSplit_good` holds at `Ref := False`, `Lk := False` (premises
met); the failure fixture `stSplit_fail` (the `lk` window is needed); the LogUp and slot doom conjuncts of the two
windows' events have members (`jcsf_lk_doom_fix`: IN-C's LogUp state doomed at every log and header;
`jcsf_sl_doom_fix`: a slot doomed before its first round). -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Prop × Prop × (List (QB 64 × Dig) × List (TItem × Dig))
  premises x := ¬ (x.1 ∧ ¬ x.2.1) ∧ ¬ (x.1 ∧ x.2.1)
  honestAccepts x := ¬ x.1 ∧ (¬ (True ∧ ¬ True) ∧ True)
    ∧ ¬ (stgLkSqV 15 0 (2 ^ 19) (fun _ => none)
      (jcsi_ΛI (K := GF) 0 MTag.legacy le_rfl (jcsoRp 1).inp jcsiFixI (fun _ _ => 0) 0 (fun _ _ _ => 1) 0)).St
      x.2.2.1 x.2.2.2 []
    ∧ ¬ (slotSub (0 : GF) ⟨0, 1, 1, fun _ => (fun _ => (1 : GF), Fp2.zero)⟩ 0).St x.2.2.2 []

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(False, False, ([], [])), ⟨fun h => h.1, fun h => h.1⟩, stSplit_good (Lk := False) (fun h => h.1) (fun h => h.1),
    stSplit_fail, jcsf_lk_doom_fix 15 0 (2 ^ 19) [] [], jcsf_sl_doom_fix []⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.WinCvStL
