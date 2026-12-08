/-
Profile J v2 (D109), the reduction lane, NoTraceC part 11: **the block tower verifier at `NTq`**, NTX's `tower` field
at S over the source claims the block step passes, and **all fourteen fields of `NoTrB.NTXB` at `XsS`**.

The tower (`QLFirstW.towerVerifyOC` at S's leaf) decodes its wire (Merkle queries only, never `47` bytes), binds the
block on the run transcript (four absorbs, the draws, then a fresh anchor under `some K_open` and three absorbs), asks
the plan digest (a fresh transcript under `some K_open`), the first rung (its own fresh transcript under `some K_open`),
the later chain (continuing the first rung's batch transcript) and absorbs the terminal on the run transcript. Every
absorb fits: the bind's two value absorbs carry `16·|va|` and `16·|vh|` bytes, and on every `sc` the block step passes
`|va| + |vh| = nT` (`QLVerifyC.vSourceClaims_len`); BASE's message and pads are length-checked first. Every fresh
domain decodes as no link (`ForestJT`), and `K_open` is not the joint key (`NoTrJk.keySepJS`).

* `firstDecodeOC_nl`, `bindOps_ok`, `anchorOps_ok`, `ctxOps_ok`, `bindBlockOC_trpN`, `contextOC_trpN`,
  `absTermOC_trpN`, **`towerVerifyOC_trpN`** (any block configuration whose `K_open` is not `kJ` and whose BASE fits);
* at S: `srcClaims_lenS` (an `sc` the block step passes has `nT` values), `blockKey_ne_joint`, `towerFitS`,
  **`xsS_tower`** (NTX's `tower` field over the passed `sc`, the fourteenth), **`ntxBS`** (`NTXB (NTq kJ) (TrOK kJ)
  (XsS Lq cfg s) (BpS Lq cfg s)` at `kJ = cfg.P₀.jointKey`, every field).

Inputs: `Lq < 2^64` and `2^20 ≤ Lq` (both public). No premise carries a conclusion. No probability bound; the constant
is untouched.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the anchor counter's absorb meets `OpOK` at `2^20`; failure control: an
absorb labelled `joint-classifier-term-point` does not (the label clause is load-bearing).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RedTwP
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.NoTrB
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RedKT
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.RedTwS

open ZK60 ZK60.Sound ZK60.Exec ZK60.J ZK60.J.Run ZK60.ProtocolClassify
open ZK60.J.Blk (jCfgV2 laterV2)
open ZK60.B6b ZK60.B6b.TowerExec
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.WireVerify (PublicInstance)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (lrV2OC)
open ZK60.Lib.SegmentRun.JPrivacy.QLVAcc (pureB)
open ZK60.Lib.SegmentRun.JPrivacy.QLVerify (vPureB)
open ZK60.Lib.SegmentRun.JPrivacy.QLVerifyC (vSourceClaims_len)
open ZK60.Lib.SegmentRun.JPrivacy.QLBlockC (nT)
open ZK60.Lib.SegmentRun.JPrivacy.QLFront (expandOCR)
open ZK60.Lib.SegmentRun.JPrivacy.QLFirstW (firstDecodeOC towerVerifyOC)
open ZK60.Lib.SegmentRun.JPrivacy.QLJoint (absTermOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Replay (jcNewOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermPrim (jcBindBlockOC jcContextOC jcDrawFieldsOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermReplay (jcOBind)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Base (jcDecTowerOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermPos (bindOps anchorOps ctxOps jcBindBlockOC_eq jcContextOC_eq
  repP_drawFields jcDecTowerOC_allQ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.KeysQ (AllQ allQ_bind allQ_mono)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJT (anchorDom anchorDom_hs anchorDom_len planDom planDom_hs
  planDom_len)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SigAd (SigJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RelInst (iB)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (viDS pDS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.XsS (XsS PbS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.KcS (BpS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.NoTrG
open ZK60.Lib.SegmentRun.JRunSoundClosure.NoTrD (NL expandOCR_nl)
open ZK60.Lib.SegmentRun.JRunSoundClosure.NoTrB (NTXB)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RedTwP

/-! ## 1. The tower's pieces -/

section Pieces

variable {L : ℕ}

theorem firstDecodeOC_nl (tags : Role → MTag) (G : FirstGeo) (aRoot hRoot : Dig) (bytes : List UInt8) :
    AllQ (NL (L := L)) (firstDecodeOC (lrV2OC (L := L)) tags G aRoot hRoot bytes) := by
  unfold firstDecodeOC
  split
  · trivial
  · refine allQ_bind (expandOCR_nl _ _ _ _) fun aRes => ?_
    split
    · trivial
    · refine allQ_bind (expandOCR_nl _ _ _ _) fun hRes => ?_
      split
      · trivial
      · trivial

variable (hL20 : 2 ^ 20 ≤ L)
include hL20

theorem bindOps_ok (aRoot hRoot : Dig) (va vh : List Fp2) (hv : 71 + 16 * (va.length + vh.length) ≤ L) :
    ∀ op ∈ bindOps aRoot hRoot va vh, OpOK L op := by
  intro op hop
  simp only [bindOps, List.mem_cons, List.mem_nil_iff, or_false] at hop
  rcases hop with rfl | rfl | rfl | rfl
  · exact absOKs hL20 _ _ (by decide +kernel) (by decide +kernel) (by rw [NoTrP.digLenN]; omega)
  · exact absOKs hL20 _ _ (by decide +kernel) (by decide +kernel) (by rw [NoTrP.digLenN]; omega)
  · refine NoTrP.opOK_abs _ _ (by decide +kernel) ?_
    rw [fp2Bytes_len]
    have : (ascii "b6b-source-bat-a-values").length = 23 := by decide +kernel
    omega
  · refine NoTrP.opOK_abs _ _ (by decide +kernel) ?_
    rw [fp2Bytes_len]
    have : (ascii "b6b-source-bat-h-values").length = 23 := by decide +kernel
    omega

theorem anchorOps_ok (key : Dig) (t : Tr) : ∀ op ∈ anchorOps key t, OpOK L op := by
  intro op hop
  simp only [anchorOps, List.mem_cons, List.mem_nil_iff, or_false] at hop
  rcases hop with rfl | rfl | rfl
  · exact absOKs hL20 _ _ (by decide +kernel) (by decide +kernel) (by rw [NoTrP.digLenN]; omega)
  · exact absOKs hL20 _ _ (by decide +kernel) (by decide +kernel) (by rw [NoTrP.digLenN]; omega)
  · exact absOKs hL20 _ _ (by decide +kernel) (by decide +kernel) (by rw [le64_length]; omega)

theorem ctxOps_ok (Gm : LaterGeo) (parent : Dig) : ∀ op ∈ ctxOps Gm parent, OpOK L op := by
  intro op hop
  simp only [ctxOps, List.mem_cons, List.mem_nil_iff, or_false] at hop
  rcases hop with rfl | rfl | rfl
  · exact absOKs hL20 _ _ (by decide +kernel) (by decide +kernel) (by rw [NoTrP.digLenN]; omega)
  · exact absOKs hL20 _ _ (by decide +kernel) (by decide +kernel) (by rw [shpBytes_len]; omega)
  · exact absOKs hL20 _ _ (by decide +kernel) (by decide +kernel) (by rw [shpBytes_len]; omega)

variable {kJ : Dig} (hL64 : L < 2 ^ 64) {F : Lg L → Prop} (hF : AppM F)
include hL64 hF

/-- **THE BLOCK'S BIND**: from `TrOK` of the run transcript, its queries meet `NTq` (the anchor's fresh start under
`some K_open`); an accepted bind returns a run transcript meeting `TrOK`. -/
theorem bindBlockOC_trpN (kO : Dig) (hkO : kO ≠ kJ) (outer : Tr) (aRoot hRoot : Dig) (va vh : List Fp2)
    (hv : 71 + 16 * (va.length + vh.length) ≤ L) (z : Bool) :
    TrpN kJ (fun lg => F lg ∧ TrOK kJ lg outer) (jcBindBlockOC kO outer aRoot hRoot va vh z)
      (fun lg o => F lg ∧ ∀ r, o = some r → TrOK kJ lg r.1) := by
  have h47 : 47 ≤ L := by omega
  rcases hk : outer.key with _ | key
  · unfold jcBindBlockOC
    rw [hk]
    exact trpN_ret none fun lg h => ⟨h.1, fun _ hr => by cases hr⟩
  · rw [jcBindBlockOC_eq kO outer key hk]
    refine trpN_bind (jOps_trpN hL64 h47 hF _ outer (bindOps_ok hL20 aRoot hRoot va vh hv)) fun t4 => ?_
    refine trpN_bind (trpN_repPO hL64 h47 hF (fun G' => repP_drawFields G' t4 _ z) (opOK_rep hL20 _)) fun o => ?_
    rcases o with _ | ⟨ws, t⟩
    · exact trpN_ret none fun lg h => ⟨h.1, fun _ hr => by cases hr⟩
    · refine trpN_mono (Pre := fun lg => F lg ∧ TrOK kJ lg t) ?_ (fun lg h => ⟨h.1, h.2 _ rfl⟩) (fun _ _ h => h)
      have hL : (startMsg (ascii "b6b-source-bat-outer-anchor")).length ≤ L := by
        have := anchorDom_len; unfold anchorDom at this; omega
      refine trpN_bind (jcNewOC_trp (appTr (kJ := kJ) hL64 hL20 hF t) _ _ anchorDom_hs hL (fun k hk' => by cases hk'; exact hkO))
        fun a0 => ?_
      refine trpN_bind (trpN_mono (jOps_trpN hL64 h47 (appTr (kJ := kJ) hL64 hL20 hF t) _ a0 (anchorOps_ok hL20 key t))
        (fun _ h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)) fun a3 => ?_
      exact trpN_ret _ fun lg h => ⟨h.1.1, fun r hr => by cases hr; exact h.1.2⟩

/-- **THE PLAN DIGEST** (a fresh transcript under `some K_open` and three absorbs) keeps every frame. -/
theorem contextOC_trpN (kO : Dig) (hkO : kO ≠ kJ) (Gm : LaterGeo) (parent : Dig) :
    TrpN kJ F (jcContextOC kO Gm parent) (fun lg _ => F lg) := by
  have h47 : 47 ≤ L := by omega
  rw [jcContextOC_eq]
  have hL : (startMsg (ascii "b6b-native-tower-plan")).length ≤ L := by
    have := planDom_len; unfold planDom at this; omega
  refine trpN_bind (jcNewOC_trp hF _ _ planDom_hs hL (fun k hk' => by cases hk'; exact hkO)) fun t0 => ?_
  refine trpN_bind (trpN_mono (jOps_trpN hL64 h47 hF _ t0 (ctxOps_ok hL20 Gm parent)) (fun _ h => ⟨h.1, h.2.1⟩)
    (fun _ _ h => h)) fun t3 => ?_
  exact trpN_ret _ fun lg h => h.1

/-- **The terminal's absorbs on the run transcript.** -/
theorem absTermOC_trpN (parent terminal : Tr) :
    TrpN kJ (fun lg => F lg ∧ TrOK kJ lg parent) (absTermOC parent terminal) (fun lg t => F lg ∧ TrOK kJ lg t) := by
  unfold absTermOC
  refine jOps_trpN hL64 (by omega) hF _ parent ?_
  intro op hop
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hop
  rcases hop with rfl | rfl
  · exact absOKs hL20 _ _ (by decide +kernel) (by decide +kernel) (by rw [NoTrP.digLenN]; omega)
  · exact absOKs hL20 _ _ (by decide +kernel) (by decide +kernel) (by rw [le64_length]; omega)

/-- **THE BLOCK TOWER VERIFIER AT S'S LEAF**: from `TrOK` of the run transcript its queries meet `NTq`; an accepted
check returns a run transcript meeting `TrOK` (any configuration whose `K_open` is not `kJ` and whose BASE fits). -/
theorem towerVerifyOC_trpN (tags : Role → MTag) (G : FirstGeo) (C : BlockCfg) (hkO : C.kOpen ≠ kJ)
    (hW : 71 + 16 * C.later.w4.width ≤ L) (hP : 68 + 16 * C.later.w4.pads ≤ L) (src : BlockSrc) (outer : Tr)
    (aRoot hRoot : Dig) (va vh : List Fp2) (hv : 71 + 16 * (va.length + vh.length) ≤ L) (bytes : List UInt8) :
    TrpN kJ (fun lg => F lg ∧ TrOK kJ lg outer)
      (towerVerifyOC (lrV2OC (L := L)) tags G C src outer aRoot hRoot va vh bytes)
      (fun lg o => F lg ∧ ∀ t', o = some t' → TrOK kJ lg t') := by
  have hN : ∀ lg, F lg → F lg ∧ ∀ t' : Tr, (none : Option Tr) = some t' → TrOK kJ lg t' :=
    fun lg h => ⟨h, fun _ hb => by cases hb⟩
  unfold towerVerifyOC
  refine trpN_jcOBind (trpN_nl (appTr (kJ := kJ) hL64 hL20 hF outer)
    (jcDecTowerOC_allQ _ _ (fun x => firstDecodeOC_nl tags G aRoot hRoot x) bytes)) (fun lg h => hN lg h.1)
    fun d => ?_
  refine trpN_jcOBind (bindBlockOC_trpN hL20 hL64 hF C.kOpen hkO outer aRoot hRoot va vh hv C.allowZero)
    (fun lg h => hN lg h.1) fun r => ?_
  refine trpN_mono (Pre := fun lg => F lg ∧ TrOK kJ lg r.1) ?_ (fun lg h => ⟨h.1, h.2 _ rfl⟩) (fun _ _ h => h)
  have hFr := appTr (kJ := kJ) hL64 hL20 hF r.1
  refine trpN_bind (contextOC_trpN hL20 hL64 hFr C.kOpen hkO C.later r.2.1) fun cx => ?_
  refine trpN_jcOBind (firstReplayOC_trpN hL64 hL20 hFr tags G C.kOpen hkO C.nttLog C.allowZero src cx r.2.2
    aRoot hRoot d.1) (fun lg h => hN lg h.1.1) fun b2 => ?_
  refine trpN_mono (Pre := fun lg => (F lg ∧ TrOK kJ lg r.1) ∧ TrOK kJ lg b2.tr) ?_
    (fun lg h => ⟨h.1, h.2 _ rfl⟩) (fun _ _ h => h)
  refine trpN_jcOBind (laterChainOC_trpN hL64 hL20 hFr tags C.nttLog C.later hW hP d.1.w2Root b2 d.2)
    (fun lg h => hN lg h.1.1) fun term => ?_
  refine trpN_mono (Pre := fun lg => F lg ∧ TrOK kJ lg r.1) ?_ (fun lg h => h.1) (fun _ _ h => h)
  refine trpN_bind (absTermOC_trpN hL20 hL64 hF r.1 term) fun t => ?_
  exact trpN_ret _ fun lg h => ⟨h.1, fun t' ht => by cases ht; exact h.2⟩

end Pieces

/-! ## 2. At S -/

section AtS

variable {Hdr PB Θ : Type} (Lq : ℕ) {R : ClassifyRunPublicP shieldS0} (cfg : JDeployedConfigS Hdr PB Θ R)

/-- **A source-claim triple the block step passes at S has `nT` values** (`siteClaims` checks each count). -/
theorem srcClaims_lenS (s : ClsStmt Hdr) (k : ℕ) (ac hc : List Block.ZClaim) (sc : BlockSrc × List Fp2 × List Fp2)
    (hsc : (BpS Lq cfg s).sourceClaims k ac hc = some sc) : sc.2.1.length + sc.2.2.length = nT := by
  have e : (BpS Lq cfg s).sourceClaims k ac hc = jSourceClaims ((cfg.pubAt s).blocksAt k) ac hc := rfl
  rw [e] at hsc
  unfold jSourceClaims at hsc
  rw [show ((cfg.pubAt s).blocksAt k).srcEval = BlockSources.mapShieldClaims from rfl] at hsc
  exact vSourceClaims_len (PublicBlock := PB) (PbS cfg) k ac hc sc hsc

/-- S's `K_open` is not the joint key (`NoTrJk.keySepJS`). -/
theorem blockKey_ne_joint (s : ClsStmt Hdr) : (cfg.pubAt s).blockKey ≠ cfg.P₀.jointKey := fun h =>
  RedKT.twK_ne_joint cfg s _ (Or.inl rfl) (by rw [h])

/-- The bind's values fit at `2^20 ≤ Lq`. -/
theorem towerFitS (hL20 : 2 ^ 20 ≤ Lq) : 71 + 16 * nT ≤ Lq :=
  le_trans (by decide +kernel) hL20

/-- **NTX's `tower` field AT `XsS`** (NoTraceC, the fourteenth), over the source claims the block step passes. -/
theorem xsS_tower (hL64 : Lq < 2 ^ 64) (hL20 : 2 ^ 20 ≤ Lq) (s : ClsStmt Hdr) :
    ∀ F, AppM F → ∀ k ac hc sc, (BpS Lq cfg s).sourceClaims k ac hc = some sc → ∀ a h pf t,
      TrpN cfg.P₀.jointKey (fun lg => F lg ∧ TrOK cfg.P₀.jointKey lg t) ((XsS Lq cfg s).tower a h sc pf t)
        (fun lg o => F lg ∧ ∀ t', o = some t' → TrOK cfg.P₀.jointKey lg t') := by
  intro F hF k ac hc sc hsc a h pf t
  have hn := srcClaims_lenS Lq cfg s k ac hc sc hsc
  have hw : 71 + 16 * laterV2.w4.width ≤ Lq := le_trans (by decide +kernel) hL20
  have hp : 68 + 16 * laterV2.w4.pads ≤ Lq := le_trans (by decide +kernel) hL20
  exact towerVerifyOC_trpN hL20 hL64 hF (cfg.pubAt s).tags _ (jCfgV2 (cfg.pubAt s).blockKey (cfg.pubAt s).nttLog)
    (blockKey_ne_joint cfg s) hw hp sc.1 t a h sc.2.1 sc.2.2 (by rw [hn]; exact towerFitS Lq hL20) pf

/-- **ALL FOURTEEN FIELDS OF `NoTrB.NTXB` AT `XsS`** (NoTraceC's `hX` at S, `kJ = cfg.P₀.jointKey`). -/
theorem ntxBS (hL64 : Lq < 2 ^ 64) (hL20 : 2 ^ 20 ≤ Lq) (s : ClsStmt Hdr) :
    NTXB (NTq cfg.P₀.jointKey) (TrOK cfg.P₀.jointKey) (XsS Lq cfg s) (BpS Lq cfg s) where
  pos := NoTrP.xsS_pos Lq cfg (by omega) _ s
  bindRoot := NoTrP.xsS_bindRoot Lq cfg hL64 hL20 _ s
  decodeFrame := NoTrD.xsS_decodeFrame Lq cfg _ s
  absorbStage := NoTrP.xsS_absorbStage Lq cfg hL64 hL20 _ s
  decodeOut := NoTrD.xsS_decodeOut Lq cfg _ s
  absorbA := NoTrP.xsS_absorbA Lq cfg hL64 hL20 _ s
  absorbM := NoTrP.xsS_absorbM Lq cfg hL64 hL20 _ s
  challenges := NoTrP.xsS_challenges Lq cfg hL20 _ s
  absorbH := NoTrP.xsS_absorbH Lq cfg hL64 hL20 _ s
  slots := RedSl.xsS_slots Lq cfg hL64 hL20 _ s
  maskVerify := NoTrM.xsS_maskVerify Lq cfg hL64 hL20 _ s
  tower := xsS_tower Lq cfg hL64 hL20 s
  inC := RedSt.xsS_inC Lq cfg hL64 hL20 _ s
  outC := RedSt.xsS_outC Lq cfg hL64 hL20 _ s

end AtS

/-! ## 3. Non-vacuity -/

section NonVac

theorem fx_okTw : OpOK (2 ^ 20) (.absorb (ascii "b6b-outer-counter") (le64 0)) :=
  absOKs le_rfl _ _ (by decide +kernel) (by decide +kernel) (by rw [le64_length]; omega)

theorem fx_okTw_fail : ¬ OpOK (2 ^ 20) (.absorb (ascii "joint-classifier-term-point") []) :=
  fun h => h.2 _ _ rfl (Or.inr rfl)

/-- Honest: the anchor counter's absorb meets `OpOK` at `2^20`; control: an absorb with a trailing bind label does
not. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := True
  honestAccepts _ := OpOK (2 ^ 20) (.absorb (ascii "b6b-outer-counter") (le64 0)) ∧
    ¬ OpOK (2 ^ 20) (.absorb (ascii "joint-classifier-term-point") [])

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := ⟨(), trivial, fx_okTw, fx_okTw_fail⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.RedTwS
