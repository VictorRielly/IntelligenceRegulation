/-
Hosted code-functional correspondence at the original public slot positions.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.SolB1DMaskCode
import ZK60Formal.Lib.SegmentRun.JPrivacy.ZkSD2Asm
import ZK60Formal.RunStgAlgHost

set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 600000

namespace ZK60.Lib.SegmentRun.JPrivacy.SolB1DHostCode

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.HonestShield ZK60.ZKHonest ZK60.ZKW16
open ZK60.J ZK60.J.Run
open ZK60.Circuit (GF)
open ZK60.ProtocolClassify
open ZK60.HonestClassify (ofK ofK_canon toK_ofK slotN)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DMaskCode

/-- Canonical native coefficients are exactly their field-value representatives. -/
theorem host_word_roundtrip (a : Fp2) (ha : a.Canon) :
    ofK shdP_U shdP_hbij (a.toK shdP_U) = a :=
  Fp2.toK_injective shdP_U shdP_hU (ofK_canon shdP_U shdP_hbij _) ha (toK_ofK shdP_U shdP_hbij _)

/-- A canonical hosted list with the specified field values is the existing
D2 hosted list, including its order and repeated indices. -/
theorem host_words_spec (seg : Fin 28) (nu : ShdHostCoeffs shdP_K) (t : Fin (shdSegNS seg))
    (df : SlotDef)
    (hcan : ∀ hk ∈ df.hosted, hk.2.Canon)
    (hval : df.hosted.map (fun hk => (hk.1,hk.2.toK shdP_U)) =
      (shdSegHosts nu seg t).map (fun hk => (hk.1.val,hk.2))) :
    df.hosted = (ZkSD2Code.specDfs seg nu t).hosted := by
  have h := congrArg (List.map (fun hk : ℕ × shdP_K => (hk.1,ofK shdP_U shdP_hbij hk.2))) hval
  rw [List.map_map,List.map_map] at h
  have hr : df.hosted.map (fun hk => (hk.1,ofK shdP_U shdP_hbij (hk.2.toK shdP_U))) = df.hosted := by
    calc
      df.hosted.map (fun hk => (hk.1,ofK shdP_U shdP_hbij (hk.2.toK shdP_U))) = df.hosted.map id := List.map_congr_left fun hk hm =>
        Prod.ext rfl (host_word_roundtrip hk.2 (hcan hk hm))
      _ = df.hosted := List.map_id _
  exact hr.symm.trans h

/-- Geometry and native hosted-list identities give the full raw code-term
identity. The preceding-slot challenge lookup is preserved explicitly. -/
theorem hosted_spec_terms (seg : Fin 28) (nu : ShdHostCoeffs shdP_K) (P : BlockParams)
    (c : ℕ → Fp2) (rho : ℕ → List Fp2) (df : ℕ → SlotDef)
    (cc : Fin (shdSegNS seg) → Fp2) (rr : Fin (shdSegNS seg) → List Fp2)
    (hkind : ∀ t : Fin (shdSegNS seg), P.kind t.val = ZkSD2Code.slotKindOf (shdSegKind seg t))
    (hshape : ∀ t : Fin (shdSegNS seg),
      (slotShape P t.val).1 + (slotShape P t.val).2.1 = (shdP_L2Spec seg).n t + 1 ∧
        (slotShape P t.val).2.2 = (shdP_L2Spec seg).d t)
    (hc : ∀ t : Fin (shdSegNS seg), c t.val = cc t)
    (hr : ∀ t : Fin (shdSegNS seg), rho t.val = rr t)
    (hh : ∀ t : Fin (shdSegNS seg), shdSegKind seg t = .host →
      (df t.val).hosted = (ZkSD2Code.specDfs seg nu t).hosted) :
    let d := maskPrefixData P c rho df (shdSegNS seg)
    d.2.1 ++ d.2.2 = ZkSD2Code.specTerms seg nu cc rr := by
  change (List.range (shdSegNS seg)).flatMap (mainTerms P c rho) ++
    (List.range (shdSegNS seg)).filterMap (maskHostTerms P c df) = _
  unfold ZkSD2Code.specTerms
  rw [← code_finRange_vals (shdSegNS seg)]
  simp only [List.flatMap_map,List.filterMap_map,Function.comp_def]
  have hk (t : Fin (shdSegNS seg)) : P.kind t.val = (ZkSD2Code.specBP seg).kind t.val := by
    rw [hkind,ZkSD2Code.specBP_kind]
    cases shdSegKind seg t <;> rfl
  apply congrArg₂ List.append
  · apply List.flatMap_congr
    intro t _
    simp only [mainTerms,hk t,ZkSD2Code.specBP_slotShape,Nat.add_zero]
    rw [(hshape t).1,(hshape t).2,hc t,hr t]
    rfl
  · apply List.filterMap_congr
    intro t _
    by_cases ht : shdSegKind seg t = .host
    · have hp : P.kind t.val = .host := by rw [hkind,ht]; rfl
      have hb : (ZkSD2Code.specBP seg).kind t.val = .host := by rw [ZkSD2Code.specBP_kind,ht]
      simp only [maskHostTerms,hp,hb,ZkSD2Code.specBP_slotShape,Nat.add_zero]
      rw [(hshape t).1,(hshape t).2,hc t,hh t ht]
      apply congrArg (fun tail : CodeTerm => some ((t.val,
        (Cfs.sumWeights ((shdP_L2Spec seg).n t + 1) ((shdP_L2Spec seg).d t)).map (fun w => w.mul (cc t))) :: tail))
      apply List.map_congr_left
      intro h hm
      change h ∈ (shdSegHosts nu seg t).map (fun p => (p.1.val,ofK shdP_U shdP_hbij p.2)) at hm
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hm
      have hpt := ZkSD2Code.shdSegHosts_lt nu seg t p hp
      have he : (if p.1.val < t.val then c p.1.val else Fp2.zero) =
          (if h : p.1.val < shdSegNS seg then cc ⟨p.1.val,h⟩ else Fp2.zero) := by
        rw [ite_eq_left hpt,dite_eq_left p.1.isLt,hc p.1]
      rw [he,(hshape p.1).1,(hshape p.1).2,ZkSD2Code.specBP_slotShape]
      simp only [Nat.add_zero]
    · cases hki : shdSegKind seg t with
      | standalone => simp only [maskHostTerms,hkind t,ZkSD2Code.slotKindOf,ZkSD2Code.specBP_kind,hki]
      | priv => simp only [maskHostTerms,hkind t,ZkSD2Code.slotKindOf,ZkSD2Code.specBP_kind,hki]
      | host => exact (ht hki).elim

/-- The installed OUT-C definition returns exactly the two native hosted
coefficients prescribed by its fixed schedule. -/
theorem output_native_host_list (V : OutcV) (P0 : BlockParams) (hs : StgSame V.bp P0)
    (s e : ℕ) (hist : Hist) (dr : List Fp2) (df : SlotDef)
    (hd : (atLog V.bp e).define s hist dr = .ok df) :
    df.hosted = (stgHostOut P0 s).map (fun x => (x.1,dr.getD x.2 Fp2.zero)) := by
  have hh : P0.draws = outcDraws V.pub := hs.1.symm.trans rfl
  change V.bp.define s hist dr = .ok df at hd
  rw [sah_outcBp_define] at hd
  exact sah_outcDefine V.pub V.geo P0 hh s hist dr df hd

open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2OutF (outBp outB0 outChU outDfU)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2IncF (incCfg)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2Def (DefOk loopDf_spec slotDr)
open ZK60.Lib.SegmentRun.JPrivacy.QLTopB (cCfg)

variable {Hdr PB Theta : Type} {R : ClassifyRunPublicP shieldS0} (cfg : JDeployedConfigS Hdr PB Theta R) (vd : ℕ)

/-- Host coefficients read from the original fixed public answer positions. -/
noncomputable def answerHosts (u : ℕ → Dig) : ShdHostCoeffs shdP_K :=
  ⟨ZkSD2BlkH.νBlkOf cfg u,ZkSD2OutF.νOut2Of u,ZkSD2OutF.νOut4Of u⟩

/-- OUT-C CFS challenges use the exact original fixed schedule. -/
theorem output_code_cs (u : ℕ → Dig) (t : Fin (shdSegNS ⟨27,by decide⟩)) :
    codeCs (outBp cfg vd) u outB0 t.val = ZkSD2Rd.segCs u ⟨27,by decide⟩ t := by
  have hs : StgSame (outBp cfg vd) cCfg.output.bp := B1StageRunIn.shieldConfigR_outc_stgSame _
  change challengeFp2Of (u (outB0 + slotsFixedLen (outBp cfg vd) 0 t.val + (outBp cfg vd).draws t.val + 1)) =
    challengeFp2Of (u (outB0 + slotsFixedLen cCfg.output.bp 0 t.val + cCfg.output.bp.draws t.val + 1))
  rw [slotsFixedLen_of_stgSame hs,hs.1]

/-- OUT-C sumcheck draws are D2's exact segment challenge vectors. -/
theorem output_code_rhos (u : ℕ → Dig) (t : Fin (shdSegNS ⟨27,by decide⟩)) :
    codeRhos (outBp cfg vd) u outB0 t.val = ZkSD2Rd.segRhos u ⟨27,by decide⟩ t :=
  (slot_rhos_atLog (outBp cfg vd) (outBp cfg vd).endpointLogN u _ _).symm.trans
    (SolB1DEpReads.output_rhos_seg R cfg vd u t)

/-- The actual OUT-C definitions have D2's canonical hosted lists.
Success of each define is derived from acceptance by the final caller. -/
theorem output_hosted_spec (u : ℕ → Dig)
    (hdef : ∀ j, j < 8 → DefOk (outBp cfg vd) (fun _ => (outBp cfg vd).endpointLogN) u
      (OutcV.bga (outChU u)).1 (OutcV.bga (outChU u)).2.1 (OutcV.bga (outChU u)).2.2 [] outB0 0 j)
    (t : Fin (shdSegNS ⟨27,by decide⟩)) (ht : shdSegKind ⟨27,by decide⟩ t = .host) :
    (outDfU cfg vd u t.val).hosted = (ZkSD2Code.specDfs ⟨27,by decide⟩ (answerHosts cfg u) t).hosted := by
  have hd := loopDf_spec (hdef t.val t.isLt)
  simp only [Nat.zero_add] at hd
  have hl := output_native_host_list (incCfg cfg vd).output cCfg.output.bp
    (B1StageRunIn.shieldConfigR_outc_stgSame _) t.val (outBp cfg vd).endpointLogN
    (ZkSD2OutF.outHistU cfg vd u t.val) (slotDr (outBp cfg vd) u (outB0 + slotsFixedLen (outBp cfg vd) 0 t.val) t.val)
    (outDfU cfg vd u t.val) hd
  apply host_words_spec
  · intro hk hm
    rw [hl] at hm
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hm
    exact Fp2.canon_getD (ZkSD2IncF.slotDr_canon _ _ _ _) _
  · rw [hl]
    rcases ZkSD2OutF.out_kind_host t ht with h2 | h4
    · have he : t = ⟨2,by decide⟩ := Fin.ext h2
      subst t
      rw [(ZkSD2OutF.out_hosts (answerHosts cfg u) ⟨2,by decide⟩).1 rfl]
      change [(1,((slotDr (outBp cfg vd) u (outB0 + slotsFixedLen (outBp cfg vd) 0 2) 2).getD 5 Fp2.zero).toK shdP_U)] =
        [(1,ZkSD2OutF.νOut2Of u)]
      rw [ZkSD2OutF.outDr_fixed cfg vd u 2]
      rfl
    · have he : t = ⟨4,by decide⟩ := Fin.ext h4
      subst t
      rw [(ZkSD2OutF.out_hosts (answerHosts cfg u) ⟨4,by decide⟩).2 rfl]
      change [(3,((slotDr (outBp cfg vd) u (outB0 + slotsFixedLen (outBp cfg vd) 0 4) 4).getD 14 Fp2.zero).toK shdP_U)] =
        [(3,ZkSD2OutF.νOut4Of u)]
      rw [ZkSD2OutF.outDr_fixed cfg vd u 4]
      rfl

/-- All original OUT-C mask functionals, including both host contributions,
are exactly the existing D2 specFs at the original challenge positions. -/
theorem output_code_spec (u : ℕ → Dig)
    (hdef : ∀ j, j < 8 → DefOk (outBp cfg vd) (fun _ => (outBp cfg vd).endpointLogN) u
      (OutcV.bga (outChU u)).1 (OutcV.bga (outChU u)).2.1 (OutcV.bga (outChU u)).2.2 [] outB0 0 j) :
    (maskCodeFs (outBp cfg vd) (fun _ => (outBp cfg vd).endpointLogN) u
      (OutcV.bga (outChU u)).1 (OutcV.bga (outChU u)).2.1 (OutcV.bga (outChU u)).2.2 outB0 8).map Block.MaskFunctional.terms =
      (ZkSD2Code.specFs ⟨27,by decide⟩ (answerHosts cfg u) (ZkSD2Rd.segCs u ⟨27,by decide⟩)
        (ZkSD2Rd.segRhos u ⟨27,by decide⟩)).map Block.MaskFunctional.terms := by
  rw [maskCodeFs_terms,ZkSD2Code.specFs_terms]
  apply hosted_spec_terms ⟨27,by decide⟩ (answerHosts cfg u) (outBp cfg vd)
    (codeCs (outBp cfg vd) u outB0) (codeRhos (outBp cfg vd) u outB0)
    (codeDfs (outBp cfg vd) (fun _ => (outBp cfg vd).endpointLogN) u
      (OutcV.bga (outChU u)).1 (OutcV.bga (outChU u)).2.1 (OutcV.bga (outChU u)).2.2 outB0)
    (ZkSD2Rd.segCs u ⟨27,by decide⟩) (ZkSD2Rd.segRhos u ⟨27,by decide⟩)
  · intro t
    fin_cases t <;> rfl
  · intro t
    exact ⟨ZkSD2OutF.outN_eq (B1RunProg.dInstStatic cfg vd) _ t,ZkSD2OutF.outD_eq (B1RunProg.dInstStatic cfg vd) t⟩
  · exact output_code_cs cfg vd u
  · exact output_code_rhos cfg vd u
  · exact output_hosted_spec cfg vd u hdef

open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge (JFullSaltedCoins)
open ZK60.Lib.SegmentRun.JPrivacy.Level1View (JJointFirstRung JJointTailChain JBlkFirstRung JBlkTailChain)
variable {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}

open ZK60.RunShape.ShieldU1 (ShieldU1Run)
open ZK60.Lib.SegmentRun.JPrivacy.B1RunProg (JAdmInput dInstStatic dSampleStatic verdictOf mkStartState jOutBase)
open ZK60.Lib.SegmentRun.JPrivacy.B1ShapeIndep (jAccepts jOutOpenBase)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DRunCuts (headAt)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DTotalReaders (readerReference readerReference_ok readerReference_verdict)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRun (shieldConfigR)

variable {L : ℕ} (hL : 2 ^ 20 ≤ L) (hR : ShieldU1Run R) (hW : ∀ b ∈ R.blks, b.pub.Valid)
  (hIn : R.inp.Valid) (hOut : R.out.Valid)
  (hdom : (startMsg cfg.domain).length ≤ L)
  (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ L)
  (dBase : ShieldSample.Draws) (hx0 : Nonempty (JAdmInput R)) (v : Fin Schedule.jZKShape.pts → Dig)
  (ha : jAccepts L hL R hR hW hIn hOut cfg hdom hsh dBase hx0 rJ tJ rB tB v)
  (hc : Nonempty (ShieldProtocolBridge.AdmissibleFor R vd))

/-- The actual public reference output functionals equal D2 specFs, with
all membership, head, geometry and slot-position premises discharged. -/
theorem reference_output_spec :
    let r := readerReference hL R hR hW hIn hOut cfg hdom hsh dBase hx0 v vd ha hc
    (r.outCur.acc.fs ++ r.outCur.acc.hostFs).map Block.MaskFunctional.terms =
      (ZkSD2Code.specFs ⟨27,by decide⟩ (answerHosts cfg (extend v)) (ZkSD2Rd.segCs (extend v) ⟨27,by decide⟩)
        (ZkSD2Rd.segRhos (extend v) ⟨27,by decide⟩)).map Block.MaskFunctional.terms := by
  intro r
  have he := readerReference_ok hL R hR hW hIn hOut cfg hdom hsh dBase hx0 v vd ha hc
  let C := shieldConfigR lrV2 (dInstStatic cfg (verdictOf r.input))
  let smp := dSampleStatic R hR hW hIn hOut cfg dBase r.input r.coins
  obtain ⟨so,hso⟩ := he.2.2.2.2.2.2.1
  have hi := output_prefix_code hL C (B1StageRunIn.shieldConfigR_outc_stgSame (dInstStatic cfg (verdictOf r.input)))
    r.coins smp true r.ends.stages.block.1 (fun _ => zeroDig) (extend v) jOutBase r.ends.output he.2.2.1 so r.outCur hso
  have hh := (SolB1DEpReads.reference_heads hL R hR hW hIn hOut cfg hdom hsh dBase hx0 v vd ha hc).2
  have hv := readerReference_verdict hL R hR hW hIn hOut cfg hdom hsh dBase hx0 v vd ha hc
  have hC : C = ZkSD2IncF.incCfg cfg vd := congrArg (fun vr => shieldConfigR lrV2 (dInstStatic cfg vr)) hv
  have hn : maskCodeFs C.output.bp (fun _ => C.output.bp.endpointLogN) (extend v)
      (OutcV.bga r.ends.output.am.2.2.1).1 (OutcV.bga r.ends.output.am.2.2.1).2.1 (OutcV.bga r.ends.output.am.2.2.1).2.2 outB0 8 =
      maskCodeFs (outBp cfg vd) (fun _ => (outBp cfg vd).endpointLogN) (extend v)
        (OutcV.bga (outChU (extend v))).1 (OutcV.bga (outChU (extend v))).2.1 (OutcV.bga (outChU (extend v))).2.2 outB0 8 := by
    rw [hC,hh]
  have hdefs := (ZkSD2OutF.out_premises_of_jAccepts L hL hR hW hIn hOut cfg hdom hsh dBase hx0
    rJ tJ rB tB v ha vd (Classical.choice hc)).2
  exact hi.trans ((congrArg (List.map Block.MaskFunctional.terms) hn).trans (output_code_spec cfg vd (extend v) hdefs))

/-- The actual reference native output M public data is D2's complete
public record, including every weight, pad, row coefficient and sample. -/
theorem reference_output_public :
    let r := readerReference hL R hR hW hIn hOut cfg hdom hsh dBase hx0 v vd ha hc
    SolB1DMProof.maskPub256 ⟨27,by decide⟩ (r.outCur.acc.fs ++ r.outCur.acc.hostFs) (extend v) jOutOpenBase =
      (ZkSD2Rd.pubOfAcc L hL R hR hW hIn hOut cfg hdom hsh dBase hx0 v ha ⟨27,by decide⟩ (answerHosts cfg (extend v))).P := by
  intro r
  have hterms := reference_output_spec cfg vd hL hR hW hIn hOut hdom hsh dBase hx0 v ha hc
  have hm := ZkSD2Fun.mPub256_congr_terms ⟨27,by decide⟩ _ _ (code_termsK_congr _ _ hterms)
    (ZkSD2Rd.segTheta (extend v) ⟨27,by decide⟩) (ZkSD2Rd.segRs (extend v) ⟨27,by decide⟩)
    (ZkSD2Rd.segIdx (extend v) ⟨27,by decide⟩)
  exact (mask_public_segment ⟨27,by decide⟩ _ (extend v)).trans hm


/-- At every evaluated admissible input and original native coin, the
actual output mask public record is D2's existing public specification.
The reference input, metadata and code-term correspondence are internal. -/
theorem actual_output_public (y : ShieldProtocolBridge.AdmissibleFor R vd)
    (cs : JFullSaltedCoins rJ tJ rB tB) (e : SolB1DGlobalParts.Ends)
    (he : SolB1DGlobalParts.EndsOk hL R hR hW hIn hOut cfg hdom hsh dBase
      (SolB1DGlobalParts.asAdm y) cs (fun _ => zeroDig) (extend v) e) :
    let ci := SolB1DTotalReaders.runOutputCursor e
    SolB1DMProof.maskPub256 ⟨27,by decide⟩ (ci.acc.fs ++ ci.acc.hostFs) (extend v) jOutOpenBase =
      (ZkSD2Rd.pubOfAcc L hL R hR hW hIn hOut cfg hdom hsh dBase hx0 v ha ⟨27,by decide⟩ (answerHosts cfg (extend v))).P := by
  intro ci
  let hc : Nonempty (ShieldProtocolBridge.AdmissibleFor R vd) := ⟨y⟩
  let r := readerReference hL R hR hW hIn hOut cfg hdom hsh dBase hx0 v vd ha hc
  have hr := readerReference_ok hL R hR hW hIn hOut cfg hdom hsh dBase hx0 v vd ha hc
  have hv : verdictOf (SolB1DGlobalParts.asAdm y) = verdictOf r.input :=
    (SolB1DGlobalParts.verdict_asAdm y).trans (readerReference_verdict hL R hR hW hIn hOut cfg hdom hsh dBase hx0 v vd ha hc).symm
  have hcur := SolB1DMaskTerms.ends_mask_cursor_data hL R hR hW hIn hOut cfg hdom hsh dBase
    (SolB1DGlobalParts.asAdm y) r.input hv cs r.coins (fun _ => zeroDig) (extend v) e r.ends he hr
  have ht := SolB1DMaskTerms.cursor_mask_terms hcur.2
  have hm := ZkSD2Fun.mPub256_congr_terms ⟨27,by decide⟩ _ _ (code_termsK_congr _ _ ht)
    (ZkSD2Rd.segTheta (extend v) ⟨27,by decide⟩) (ZkSD2Rd.segRs (extend v) ⟨27,by decide⟩)
    (ZkSD2Rd.segIdx (extend v) ⟨27,by decide⟩)
  have hp := reference_output_public cfg vd hL hR hW hIn hOut hdom hsh dBase hx0 v ha hc
  exact (mask_public_segment ⟨27,by decide⟩ _ (extend v)).trans
    (hm.trans ((mask_public_segment ⟨27,by decide⟩ _ (extend v)).symm.trans hp))


/-- The complete native output M auxiliary view uses D2's exact public
record at the original mask coins, not only matching individual weights. -/
theorem actual_output_nativeView (y : ShieldProtocolBridge.AdmissibleFor R vd)
    (cs : JFullSaltedCoins rJ tJ rB tB) (e : SolB1DGlobalParts.Ends)
    (he : SolB1DGlobalParts.EndsOk hL R hR hW hIn hOut cfg hdom hsh dBase
      (SolB1DGlobalParts.asAdm y) cs (fun _ => zeroDig) (extend v) e) :
    let ci := SolB1DTotalReaders.runOutputCursor e
    let c := cs.1.2 ⟨27,by decide⟩
    SolB1DMProof.nativeMaskView ⟨27,by decide⟩ c (ci.acc.fs ++ ci.acc.hostFs) (extend v) jOutOpenBase =
      Hiding.mOpenView (7 : GF) (ZkSD2Rd.pubOfAcc L hL R hR hW hIn hOut cfg hdom hsh dBase hx0 v ha ⟨27,by decide⟩ (answerHosts cfg (extend v))).P
        (by norm_num) (segMaskW ⟨27,by decide⟩ c.1.1) c.1.2 := by
  intro ci c
  have hp := actual_output_public cfg vd hL hR hW hIn hOut hdom hsh dBase hx0 v ha y cs e he
  exact congrArg (fun P : Hiding.MOpenPub GF 512 8 256 256 =>
    Hiding.mOpenView (7 : GF) P (by norm_num) (segMaskW ⟨27,by decide⟩ c.1.1) c.1.2) hp

/-- The ORIGINAL full output mask opening is reconstructed with D2's
public record and the original mask coins, salts and cached paths. -/
theorem actual_output_mask_opening (y : ShieldProtocolBridge.AdmissibleFor R vd)
    (cs : JFullSaltedCoins rJ tJ rB tB) (e : SolB1DGlobalParts.Ends)
    (he : SolB1DGlobalParts.EndsOk hL R hR hW hIn hOut cfg hdom hsh dBase
      (SolB1DGlobalParts.asAdm y) cs (fun _ => zeroDig) (extend v) e) :
    let c := cs.1.2 ⟨27,by decide⟩
    e.outOpen.maskProof = SolB1DMProof.openMask256 8 (ZkSD2Rd.segIdx (extend v) ⟨27,by decide⟩)
      (levelsOfV (extend v) 12 (jOutBase + B1TowerSuffix.treePtLen (.inl .outA)))
      (Hiding.mOpenView (7 : GF) (ZkSD2Rd.pubOfAcc L hL R hR hW hIn hOut cfg hdom hsh dBase hx0 v ha ⟨27,by decide⟩ (answerHosts cfg (extend v))).P
        (by norm_num) (segMaskW ⟨27,by decide⟩ c.1.1) c.1.2) c.2 := by
  intro c
  have hm := (SolB1DMProof.ends_native_masks hL R hR hW hIn hOut cfg hdom hsh dBase
    (SolB1DGlobalParts.asAdm y) cs (fun _ => zeroDig) (extend v) e he).2
  have hv := actual_output_nativeView cfg vd hL hR hW hIn hOut hdom hsh dBase hx0 v ha y cs e he
  dsimp only [SolB1DTotalReaders.runOutputCursor] at hv
  have hi : SolB1DMProof.maskIndices (extend v) jOutOpenBase 8 = ZkSD2Rd.segIdx (extend v) ⟨27,by decide⟩ :=
    mask_indices_segment (extend v) ⟨27,by decide⟩
  rw [hv,hi] at hm
  exact hm


/-- A genuine OUT-C host at slot 2, with its earlier slot 1. -/
def hostCodeNVDf (a : Fp2) : SlotDef := ⟨[],fun _ => Fp2.zero,[(1,a)]⟩
noncomputable def hostCodeNVNu (a : Fp2) : ShdHostCoeffs shdP_K := ⟨fun _ _ _ => 0,a.toK shdP_U,0⟩

noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Fp2
  premises a := a.Canon ∧ a ≠ Fp2.zero
  honestAccepts a := (hostCodeNVDf a).hosted =
    (ZkSD2Code.specDfs ⟨27,by decide⟩ (hostCodeNVNu a) ⟨2,by decide⟩).hosted ∧
    (hostCodeNVDf a).hosted ≠ [(3,a)]

/-- This fixture exercises the actual hosted-list correspondence. -/
theorem host_code_nv (a : Fp2) (ha : a.Canon) :
    (hostCodeNVDf a).hosted = (ZkSD2Code.specDfs ⟨27,by decide⟩ (hostCodeNVNu a) ⟨2,by decide⟩).hosted := by
  apply host_words_spec
  · intro hk hm
    change hk ∈ [(1,a)] at hm
    rw [List.mem_singleton] at hm
    subst hk
    exact ha
  · rw [(ZkSD2OutF.out_hosts (hostCodeNVNu a) ⟨2,by decide⟩).1 rfl]
    rfl

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨Fp2.one,⟨Fp2.canon_one,by decide⟩,host_code_nv Fp2.one Fp2.canon_one,by decide⟩

/-- Moving the earlier-slot index changes the native hosted list. -/
theorem nonVacuity_discriminates : (hostCodeNVDf Fp2.one).hosted ≠ [(3,Fp2.one)] := by decide

end ZK60.Lib.SegmentRun.JPrivacy.SolB1DHostCode
