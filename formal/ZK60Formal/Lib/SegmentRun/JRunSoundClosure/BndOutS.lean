/-
Profile J v2 (D109), D105's own-query route (3), step (c), the probability step for OUT-C: **OUT-C's padded twin at S
asks at most `qROS = 1,353,577` queries, and OUT-C's kinds' event at S's OUT-C stage prover, read at the prover's own
statement, is within one `bndB K qa qROS 56` term**.

* generic: **`gBlk_bounded`** (the guarded block asks at most `jcBlkOC`'s budget), **`gStep_bounded`**,
  **`gLoop_bounded`** (`n` steps of a uniform budget), **`sOutRepT_bounded`** (the padded twin: the fresh transcript,
  the header, IN-C's position tag, decoder and operations, the loop, OUT-C's position tag and decoder);
* at S: **`gBlkS_bounded`** (`47,742`, `QCntS.qbS_eq`), `qROS`, **`qROS_eq`** (the sum), `qROS_pre` (`qROS` is the
  recording pass's count `QCntS.qPreS`), **`sOutRepTS_bounded`** (every statement, block statement, profile counts,
  segment list), `hlS_const`, `hqS_const` (OUT-C's profile counts do not depend on the statement);
* **`bndOutS`** (OUT-C at S): for every kind at OUT-C's profile `jsoPfI (hlS cfg s0) (hqS cfg s0) (pOS cfg)` on the
  code's chain and every prover `P` of at most `qa` queries, `Pr[RunAcc at S's families read at P's statement ∧ K.Ev
  (P.bind (atStmt (S's OUT-C stage prover)))] ≤ bndB K qa qROS 56` (agreement on accepted runs:
  `OutShS.sOutRepTS_agree_traceS` on the trace of the run at the prover's statement; `hoff`: `OutTwS.sOutRepTS_hoff`
  with `OutPadS.hP0S`, `OutPadS.hpsOS`).

Named premises: `hs`, `hL` (domain facts), `hhf` (header fit, public: `FarDepSJ.hhf_of_pinS`), `hC` (the kind's chain
encoding is the code's), `hL20`. None carries a conclusion.

Constant: the collision terms are charged at the twin's query bound; `qROS = 1,353,577` replaces the OUT-C offset
`1,241,905` of `FixNXS.fixNX_le` (`+32·111,672 = 3,573,504` units), restated in `FixNXS2`.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at `GLoopS`'s fixture one live step over a present segment is within
the budget `gStep_bounded` gives (`2`: the position tag's two queries); failure control: it is not within `1`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BndTwS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.OutPadS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.OutShS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.QCntS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.DecOutS
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.BndOutS

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Link ZK60.Exec.Block ZK60.ProtocolClassify ZK60.B6b.TowerExec
open ZK60.J ZK60.J.Blk ZK60.J.Run
open ZK60.Lib.SegmentRun.JRunSoundClosure.FDoomK (bndB)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Replay (jcOpsN_bounded)
open ZK60.Lib.SegmentRun.JRunSoundClosure.GBlkS (gBlk gBlkS termS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.GLoopS (gStep gLoop lfxDec lfxPos lfxBlk fx_step_len)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OutTwS (sOutRepT sOutRepS sOutRepTS sOutRepTS_hoff)
open ZK60.Lib.SegmentRun.JRunSoundClosure.QCntS (inPreD_bounded termBA termOCHTA_bounded qbS_eq frameS_eq preLenS
  qPreS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BndTwS (atStmt prob_le_twinStmt)
open scoped ENNReal

/-! ## 1. Generic budgets of the guarded block, loop and twin -/

section Gen

variable {L : ℕ}

/-- **The guarded block asks at most `jcBlkOC`'s budget**: the two absorbs, the source part, the frame, the terminal
part, the tower. -/
theorem gBlk_bounded {SrcC FP : Type} (J : ℕ → JParams SrcC FP) (mS : ℕ → ℕ) (bdig0 : ℕ → Dig) (nB : ℕ → ℕ)
    (srcOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (SrcC × List Fp2 × List Fp2))
    (termOC : ℕ → Core × Option (List UInt8) → SrcC × List Fp2 × List Fp2 → Tr → OC (QB L) Dig Tr)
    (qs qt : ℕ → ℕ) (hqs : ∀ j fr t, (srcOC j fr t).Bounded (qs j))
    (hqt : ∀ j fr sc t, (termOC j fr sc t).Bounded (qt j))
    (p1 : Bool) (p2 : SrcC × List Fp2 × List Fp2 → Bool) (j : ℕ) (fr : Core × Option (List UInt8)) (t : Tr) :
    (gBlk J mS bdig0 nB srcOC termOC p1 p2 j fr t).Bounded (2 + (qs j + (nB j + (qt j + (nB j + 0))))) := by
  unfold gBlk
  split_ifs with h1
  · refine OC.Bounded.bind (jcOpsN_bounded _ _ _) fun t0 => OC.Bounded.bind (hqs j fr t0) fun sc =>
      OC.Bounded.bind (jcOpsN_bounded _ _ _) fun tM => ?_
    split_ifs with h2
    · exact OC.Bounded.bind (hqt j fr sc tM) fun _ =>
        OC.Bounded.bind (jcOpsN_bounded _ _ _) fun _ => (trivial : OC.Bounded (.ret _) 0)
    · trivial
  · trivial

variable {Bytes : Type}
  (decFC : ℕ → Bytes → Dig → Dig → OC (QB L) Dig (Option ((Core × Option (List UInt8)) × Dig)))
  (posC : Tr → OC (QB L) Dig Dig) (b : Dig)
  (gb : ℕ → Core × Option (List UInt8) → Tr → List Op → OC (QB L) Dig ((List Op × Tr) × Bool))
  (segs : List Bytes)

/-- **One guarded step asks at most** the position tag's, the frame decoder's and the guarded block's budgets. -/
theorem gStep_bounded (bP bF bG : ℕ) (hP : ∀ t, (posC t).Bounded bP) (hF : ∀ j r b p, (decFC j r b p).Bounded bF)
    (hG : ∀ j fr t a, (gb j fr t a).Bounded bG) (j : ℕ) (y : (Tr × List Op) × Bool) :
    (gStep decFC posC b gb segs j y).Bounded (bP + (bF + (bG + 0))) := by
  unfold gStep
  split_ifs
  · rcases segs[j + 1]? with _ | raw
    · trivial
    · refine OC.Bounded.bind (hP _) fun p => OC.Bounded.bind (hF j raw b p) fun od => ?_
      rcases od with _ | d
      · trivial
      · exact OC.Bounded.bind (hG j d.1 y.1.1 y.1.2) fun _ => (trivial : OC.Bounded (.ret _) 0)
  · trivial

/-- **The guarded loop through `n` blocks asks at most `n·c`** for a uniform step budget `c`. -/
theorem gLoop_bounded (c : ℕ) (hS : ∀ j y, (gStep decFC posC b gb segs j y).Bounded c)
    (x : (Tr × List Op) × Bool) : ∀ n, (gLoop decFC posC b gb segs x n).Bounded (n * c)
  | 0 => trivial
  | n + 1 => by
    show ((gLoop decFC posC b gb segs x n).bind (gStep decFC posC b gb segs n)).Bounded ((n + 1) * c)
    rw [Nat.succ_mul]
    exact OC.Bounded.bind (gLoop_bounded c hS x n) fun y => hS n y

variable {InSeg O : Type} (domain : List UInt8) (key : Option Dig) (hdr : List Op) (inOps : InSeg → List Op)
  (inLen : ℕ) (stmtD0 : Dig → Dig) (st0 : Tr → Dig)
  (decInC : Bytes → Dig → Dig → OC (QB L) Dig (Option (InSeg × Dig × Dig)))
  (decOC : Bytes → Dig → Dig → OC (QB L) Dig (Option O)) (outD : O → RtData) (pO : RtPart) (nb : ℕ)
  (hl hq : ℕ) (okI : InSeg → Prop)

/-- **The padded twin asks at most** the fresh transcript, the header, IN-C's position tag, decoder and `2 + inLen`
operations, the `nb` guarded steps, OUT-C's position tag and decoder. -/
theorem sOutRepT_bounded (bP bI bF bG bO : ℕ) (hP : ∀ t, (posC t).Bounded bP)
    (hI : ∀ r b p, (decInC r b p).Bounded bI) (hF : ∀ j r b p, (decFC j r b p).Bounded bF)
    (hG : ∀ j fr t a, (gb j fr t a).Bounded bG) (hO : ∀ r b p, (decOC r b p).Bounded bO) :
    (sOutRepT domain key hdr inOps inLen stmtD0 st0 posC decInC decFC decOC outD pO nb hl hq okI gb segs).Bounded
      (1 + (hdr.length + (bP + ((bI + 0) + ((2 + inLen) + (nb * (bP + (bF + (bG + 0))) + (bP + (bO + 0)))))))) := by
  unfold sOutRepT
  refine inPreD_bounded domain key hdr inOps inLen stmtD0 st0 posC _ segs _ _ bP (bI + 0)
    (nb * (bP + (bF + (bG + 0))) + (bP + (bO + 0))) hP
    (fun r b p => OC.Bounded.bind (hI r b p) fun _ => (trivial : OC.Bounded (.ret _) 0)) (fun t0 _ x => ?_)
  refine OC.Bounded.bind (gLoop_bounded decFC posC (st0 t0) gb segs _
    (fun j y => gStep_bounded decFC posC (st0 t0) gb segs bP bF bG hP hF hG j y) (x, true) nb) fun y => ?_
  rcases segs[nb + 1]? with _ | raw
  · trivial
  · exact OC.Bounded.bind (hP _) fun p => OC.Bounded.bind (hO raw _ p) fun _ => (trivial : OC.Bounded (.ret _) 0)

end Gen

/-! ## 2. S's OUT-C twin's query bound -/

section AtS

open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (lrV2OC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBAuS (firstOCTA decFrameOCA decFrameOCA_bounded)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBInst (jpS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHBr (nBS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SrcSkip (jcSrcOCs jcSrcOCs_bounded)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SrcRep (jcSlotsB)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (viDS pDS decOS decOS_bounded)
open ZK60.Lib.SegmentRun.JRunSoundClosure.PosOC (posOC posOC_bounded)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VInJ (inOpsJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RepTwI (okS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.DecOutS (decOutS decOutS_bounded)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OutCntS (hlS hqS)

variable {Hdr PB Θ : Type} {R : ClassifyRunPublicP shieldS0} (Lq : ℕ) (cfg : JDeployedConfigS Hdr PB Θ R)

/-- **S's guarded block asks at most `47,742` queries** (S's per-block replay, `QCntS.qbS_eq`), whatever its flags. -/
theorem gBlkS_bounded (sJ s : ClsStmt Hdr) (d0 : BlockSrc × List Fp2 × List Fp2) (p1 : Bool)
    (p2 : BlockSrc × List Fp2 × List Fp2 → Bool) (j : ℕ) (fr : Core × Option (List UInt8)) (t : Tr) :
    (gBlkS Lq cfg sJ s d0 p1 p2 j fr t).Bounded 47742 := by
  refine (gBlk_bounded (jpS cfg sJ) (fun _ => 23) (cfg.pubAt s).blockDigest (nBS cfg sJ)
    (jcSrcOCs (jpS cfg sJ) (nBS cfg sJ) d0) (termS Lq cfg sJ s)
    (fun j => 16 + jcSlotsB (jpS cfg sJ j).P 0 (nBS cfg sJ j))
    (termBA (lrV2OC (L := Lq)).bd (jCfgV2 (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog)
      (firstOCTA (lrV2OC (L := Lq)) (cfg.pubAt s)).toFirstOC (nBS cfg sJ))
    (fun j fr t => jcSrcOCs_bounded (jpS cfg sJ) (nBS cfg sJ) d0 j fr t)
    (fun j fr sc t => termOCHTA_bounded lrV2OC (cfg.pubAt sJ).tags
      (jCfgV2 (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog) (firstOCTA lrV2OC (cfg.pubAt s)) (nBS cfg sJ) j fr sc t)
    p1 p2 j fr t).mono (le_of_eq ?_)
  exact qbS_eq cfg sJ (cfg.pubAt s) (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog j

/-- **S's OUT-C twin's query budget** (statement-free). -/
def qROS : ℕ := 1353577

/-- `qROS` is the sum: the fresh transcript, the header's `8`, IN-C's position tag `2`, decoder `14,080` and `2 + 602`
operations, the 26 guarded steps (`2 + 3,328 + 47,742` each), OUT-C's position tag `2` and decoder `11,008`. -/
theorem qROS_eq : 1 + (8 + (2 + ((14080 + 0) + ((2 + 602) + (26 * (2 + (3328 + (47742 + 0))) + (2 + (11008 + 0)))))))
    = qROS := rfl

/-- **`qROS` is the recording pass's count** `QCntS.qPreS` (the twin asks what the pass asks, at most). -/
theorem qROS_pre : qROS = qPreS := rfl

/-- **S'S OUT-C TWIN ASKS AT MOST `qROS` QUERIES**, at every block statement, statement, default source, part,
profile counts and segment list. -/
theorem sOutRepTS_bounded (sJ s : ClsStmt Hdr) (d0 : BlockSrc × List Fp2 × List Fp2) (pO : RtPart) (hl hq : ℕ)
    (segs : List (List UInt8)) : (sOutRepTS Lq cfg sJ s d0 pO hl hq segs).Bounded qROS := by
  unfold sOutRepTS
  refine (sOutRepT_bounded (decFrameOCA (lrV2OC (L := Lq)) (cfg.pubAt s)) posOC
    (fun j fr t asked => gBlkS Lq cfg sJ s d0 (OutTwS.f1S Lq cfg hl hq sJ s asked j fr)
      (OutTwS.f2S Lq cfg hl hq sJ s asked j fr) j fr t) segs cfg.domain cfg.key (clsHdrOf cfg.hw s)
    (inOpsJ (viDS cfg) (pDS cfg) rcCx0) (jIncPart (pDS cfg)).len (cfg.pubAt s).stmtDigest Tr.state (decOS Lq cfg s)
    (decOutS Lq cfg s) (fun o => rtOutcData (cfg.pubAt s).output o.1) pO 26 hl hq (okS Lq cfg) 2 14080 3328 47742 11008
    (fun t => posOC_bounded t) (fun r b p => decOS_bounded Lq cfg s r b p)
    (fun j r b p => (decFrameOCA_bounded lrV2OC (cfg.pubAt s) j r b p).mono (le_of_eq (frameS_eq cfg s j)))
    (fun j fr t a => gBlkS_bounded Lq cfg sJ s d0 _ _ j fr t) (fun r b p => decOutS_bounded Lq cfg s r b p)).mono
    (le_of_eq ?_)
  rw [(preLenS cfg s).1, (preLenS cfg s).2]
  exact qROS_eq

/-- OUT-C's profile operation count at S does not depend on the statement. -/
theorem hlS_const (s s' : ClsStmt Hdr) : hlS cfg s = hlS cfg s' := by
  unfold hlS nBS
  rw [SBPar.jpS_const cfg s s']

/-- OUT-C's profile squeeze count at S does not depend on the statement. -/
theorem hqS_const (s s' : ClsStmt Hdr) : hqS cfg s = hqS cfg s' := by
  unfold hqS
  rw [SBPar.jpS_const cfg s s']

end AtS

/-! ## 3. OUT-C's probability step at S, at the prover's own statement -/

section OutS

open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (viDS pDS icsDS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinASJ (sES sRS sBS sIS sBTS sJTS aF aSg)
open ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.ProfI (jsoPfI jsoRdI)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OutCntS (hlS hqS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OutShS (pOS sOutRepTS_agree_traceS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OutPadS (hP0S hpsOS)

variable {Hdr PB Θ : Type} {R : ClassifyRunPublicP shieldS0} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
  (cfg : JDeployedConfigS Hdr PB Θ R)

/-- **OUT-C'S PROBABILITY STEP AT S, AT THE PROVER'S OWN STATEMENT**: for every kind at OUT-C's profile at S on the
code's chain and every prover `P` of at most `qa` queries, S's run accepting at the families read at `P`'s statement
and the kind's event at `P` followed by S's OUT-C stage prover at `P`'s statement have probability at most
`bndB K qa qROS 56` (one term). -/
theorem bndOutS (hs : decodeLink (startMsg cfg.domain) = none) (hL : (startMsg cfg.domain).length ≤ Lq)
    (hhf : ∀ s : ClsStmt Hdr, 64 + ((cfg.hw s.hdr).shape.length + (cfg.hw s.hdr).params.length
      + (cfg.hw s.hdr).chunk.length + 84) ≤ Lq)
    (s0 : ClsStmt Hdr) (d0 : BlockSrc × List Fp2 × List Fp2)
    (K : KindRun (rtTr cfg.key cfg.domain Lq (jsoPfI (hlS cfg s0) (hqS cfg s0) (pOS cfg))
      (jsoRdI Lq (hlS cfg s0) (hqS cfg s0) (pOS cfg) id)))
    (hC : K.RC.C = chainEncB cfg.key cfg.domain hs Lq hL) {l : ℕ}
    (P : OC (QB Lq) Dig (ClsStmt Hdr × List (List UInt8))) (qa : ℕ) (hP : P.Bounded qa) :
    prH (fun G => RunAcc (aF (sES (Vi := viDS cfg) (prt := pDS cfg) cfg) P) (aF (sRS cfg (icsDS hL20 cfg)) P)
        (aF (sBS (Vi := viDS cfg) (prt := pDS cfg) cfg) P) (aF (sIS (Vi := viDS cfg) (prt := pDS cfg) cfg) P)
        (aF (sBTS (Vi := viDS cfg) (prt := pDS cfg) cfg) P) (aF (sJTS (Vi := viDS cfg) (prt := pDS cfg) cfg) P) l
        (aSg P) G
      ∧ K.toFirstKind.Ev (P.bind (atStmt fun s => sOutRepS Lq cfg s s d0 (pOS cfg))) G)
      ≤ bndB K.toFirstKind qa qROS 56 := by
  refine prob_le_twinStmt K.toFirstKind P (fun s => sOutRepS Lq cfg s s d0 (pOS cfg))
    (fun s => sOutRepTS Lq cfg s s d0 (pOS cfg) (hlS cfg s0) (hqS cfg s0)) _ (fun G hG => ?_) qa hP qROS
    (fun s x => sOutRepTS_bounded Lq cfg s s d0 (pOS cfg) _ _ x) 56
    (fun s A' H => sOutRepTS_hoff Lq cfg hL20 hs hL s s d0 (pOS cfg) (hlS cfg s0) (hqS cfg s0)
      (hP0S Lq cfg s0 s (hhf s)) (hpsOS cfg) K hC A' H)
  obtain ⟨T⟩ := ZK60.J.accept_trace _ _ _ _ _ _ _ _ hG
  have h := sOutRepTS_agree_traceS Lq hL20 cfg hhf (sJ := (P.run G).1) (s := (P.run G).1) (l := l) (segs := aSg P)
    (G := G) d0 T
  rw [hlS_const cfg (P.run G).1 s0, hqS_const cfg (P.run G).1 s0] at h
  exact h.symm

end OutS

/-! ## Non-vacuity -/

section NonVac

/-- **The fixture's live step is within `gStep_bounded`'s budget `2`** (the position tag's two queries). -/
theorem fx_step_bd : (gStep lfxDec lfxPos zeroDig lfxBlk [(), ()] 0 ((⟨zeroDig, 0, none⟩, []), true)).Bounded 2 :=
  gStep_bounded lfxDec lfxPos zeroDig lfxBlk [(), ()] 2 0 0 (fun _ _ _ => trivial) (fun _ _ _ _ => trivial)
    (fun _ _ _ _ => trivial) 0 _

/-- **Failure control**: it is not within `1` (its log has the two queries). -/
theorem fx_step_not_bd1 :
    ¬ (gStep lfxDec lfxPos zeroDig lfxBlk [(), ()] 0 ((⟨zeroDig, 0, none⟩, []), true)).Bounded 1 := fun h => by
  have h1 := OC.runLog_length_le (fun _ => zeroDig) _ 1 h
  rw [fx_step_len] at h1
  omega

/-- The component's non-vacuity: one live guarded step over a present segment is within the budget the generic lemma
gives, and not within one less. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := List Unit
  premises segs := segs = [(), ()]
  honestAccepts segs := (gStep lfxDec lfxPos zeroDig lfxBlk segs 0 ((⟨zeroDig, 0, none⟩, []), true)).Bounded 2
    ∧ ¬ (gStep lfxDec lfxPos zeroDig lfxBlk segs 0 ((⟨zeroDig, 0, none⟩, []), true)).Bounded 1

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨[(), ()], rfl, fx_step_bd, fx_step_not_bd1⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.BndOutS
