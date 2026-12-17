/-
Profile J (`w16b6j-dev-v1`), the far case AT THE DEPLOYED RECORD: **`FarAdJ.jfa_far_adapt` instantiated at the
deployed configuration**, with every count evaluated in Lean.

* `jInNd_J`: **the IN-C decoder's query budget at J is `15,104`** by closed evaluation: the four retained groups'
  frontier expansions `(2 + 12)·256` (`M`), `(2 + 14)·256` (`A`), `(2 + 14)·256` (`H`), `(2 + 11)·256` (the endpoint);
  `jIncSqs_J`, `jIncSq_J`: IN-C's squeeze runs at J (`FarAdJ`'s `hsqs`, `hsq`);
* `rtIncG` (an IN-C contract read at another stage geometry with the same `g` and `closes`), `icsD` (**J's IN-C
  contract at the deployed decoder geometry `gIn (cfg.pubAt s)`**, from W16R2's `shdP_Iin`), `icsD_pX`
  (`RkPcsAt … ogEp`, `rcIncAt_pX_ep`);
* `jRtIV`: `WireVerifyH.jRtI` with the IN-C verifier named (`V.input = Vi`);
* **`jfa_far_dep`**: at the deployed configuration `cfg`, for every `qa`-query prover `A` choosing its statement,
  `Pr[the deployed receipt verifier accepts at the prover's statement ∧ ¬ CloseInJ at that statement and the
  prover's own log] ≤ jfxEpsFarD (qa + 15,719)` (`1 + 8 + 2 + 15,104 + 2 + 602`);
* `jfxEpsFarD_J`: `jfxEpsFarD (qa + 15,719) = qa·8,220·u + 129,218,400·u`; **`margins_farD`**: with the J7 run's
  `7,034,763,766` / `43,425,172` the constant is `7,163,982,166 ≤ 2^33` (about `2^-95.26`) and the per-query
  term leaves `225,002,064` units under `2^28`.

Named premises (none carries a conclusion; all public): `KeySep cfg.P₀.stageTag cfg.key`; the header fits `hhf`; the
IN-C decoder's canonicity `hcan` (accepted public premise); the field `K`, `U`; the `L` and domain facts.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the far bound at `q = 2^64` is below `1` and the margins hold;
failure fixture `fxNd_old_over`: at the old `2^-110` charge (`65,543` per `(q + 1)`) the deployed replay's constant
passes `2^33`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FarAdJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.AdaptDeployedJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.VInJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.InLenJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FoldGenJ
import ZK60Formal.RunOpenGeoStage
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepJ

open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound ZK60.ProtocolClassify Code
open ZK60.Exec.StageV
open ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.WireVerify (Layout PublicInstance)
open ZK60.Lib.SegmentRun.JPrivacy.WireVerifyHEndpointBridge (JDeployedConfig)
open ZK60.Lib.SegmentRun.JPrivacy.InstalledReceiptLaw (JFrames)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SigAd (SigJ gIn)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RelInst (iR iB iI iBT iJT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WireVerifyH (iEH entryAt stagePub_inC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AdaptRelJ (aE aR aB aI aBT aJT aSegs aAcc aRunAcc_of_acc)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AdaptDeployedJ (aProj eAt aProj_bounded)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VInJ (decInJ iR_state iR_pos iR_decodeIn)
open ZK60.Lib.SegmentRun.JRunSoundClosure.PosOC (posOC posOC_bounded)
open ZK60.Lib.SegmentRun.JRunSoundClosure.DecIO (inB jDecInOC_bounded groupReadOC_bounded)
open ZK60.Lib.SegmentRun.JRunSoundClosure.InLenJ (jIncLen_J)
open ZK60.Lib.SegmentRun.JRunSoundClosure.StgClJ (CloseInJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDecJ (jfxEpsFarD jfxEpsFarD_eq fxFarD_lt_one)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarAdJ (jfa_far_adapt)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VLogF (runLog_bindRet)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJ (uJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FoldGenJ (u126_units)
open ZK60.HonestShield (KeySep)
open ZK60.Circuit (gP GF)
open scoped ENNReal

/-! ## 1. The counts at J -/

section Counts

variable (tag : MTag) (Rp : ClassifyRunPublicP shieldS0) (embDigest : Dig) (embFold : List Fp2 → List Fp2)
  (bInRow : ℕ)

/-- **THE IN-C DECODER'S QUERY BUDGET AT J: `15,104`** (the four retained groups' frontier expansions). -/
theorem jInNd_J :
    ∑ j ∈ Finset.range 4, inB (InWire.jInStageGeom (shdP_incV tag Rp embDigest embFold bInRow)) j = 15104 := by
  have hblk : (shdP_incV tag Rp embDigest embFold bInRow).geom.blk = shdP_stgDim := rfl
  have hmp : (shdP_incV tag Rp embDigest embFold bInRow).geom.maskPath = 12 := rfl
  have hmc : (shdP_incV tag Rp embDigest embFold bInRow).geom.maskChecks = 256 := rfl
  have hed : (shdP_incV tag Rp embDigest embFold bInRow).ed = shdP_epDim := rfl
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, inB, InWire.groupAt, InWire.jInStageGeom, hblk, hmp, hmc,
    hed, shdP_stgDim, shdP_epDim]

/-- IN-C's squeeze runs at J are positive and at most `2^61`. -/
theorem jIncSqs_J : ∀ n ∈ (jIncPart (rcIncPart (shdP_incV tag Rp embDigest embFold bInRow) 256 256)).sqs,
    0 < n ∧ n ≤ 2 ^ 61 := by
  have hA : (shdP_incV tag Rp embDigest embFold bInRow).lay.aRows = 41 := (shdP_incLay_nums Rp embDigest embFold).1
  have hH : (shdP_incV tag Rp embDigest embFold bInRow).lay.hRows = 76 := (shdP_incLay_nums Rp embDigest embFold).2.1
  have hX : (shdP_incV tag Rp embDigest embFold bInRow).geo.epRows = 6 := rfl
  intro n hn
  simp only [RtPart.sqs, jIncPart, rcIncPart, List.mem_append, List.mem_replicate, List.mem_cons,
    List.not_mem_nil, or_false] at hn
  rcases hn with ⟨-, rfl⟩ | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (try simp only [hA, hH, hX]) <;> norm_num

/-- IN-C's squeeze count at J is below `2^64`. -/
theorem jIncSq_J : (jIncPart (rcIncPart (shdP_incV tag Rp embDigest embFold bInRow) 256 256)).sq < 2 ^ 64 := by
  obtain ⟨hti, hvoc, hep, -, hhd⟩ := shdP_incPub_logs Rp embDigest embFold
  obtain ⟨haR, hhR, -, -⟩ := shdP_incLay_nums Rp embDigest embFold
  have hep8 : clog2 (shdP_incPub Rp embDigest embFold).inEpWords = 8 := by rw [hep, shdP_clog2_256]
  have hd : ((shdP_incV tag Rp embDigest embFold bInRow).bp rcCx0).draws
      = incDraws (shdP_incPub Rp embDigest embFold) := rfl
  have hsl : shapeSq ((shdP_incV tag Rp embDigest embFold bInRow).bp rcCx0) 0
      (shdP_incV tag Rp embDigest embFold bInRow).geom.slots < 2 ^ 20 := by
    rw [InLenJ.jInc_slots_J]
    simp only [shapeSq, hd, incDraws, hep8, hti, hvoc]
    norm_num
  have hhd' : incHeadDraws (shdP_incV tag Rp embDigest embFold bInRow).pub = 15 := hhd
  have haR' : (shdP_incV tag Rp embDigest embFold bInRow).lay.aRows = 41 := haR
  have hhR' : (shdP_incV tag Rp embDigest embFold bInRow).lay.hRows = 76 := hhR
  have hep' : (shdP_incV tag Rp embDigest embFold bInRow).geo.epRows = 6 := rfl
  simp only [RtPart.sq, jIncPart, rcIncPart, hhd', haR', hhR', hep']
  omega

end Counts

/-! ## 2. J's IN-C contract at the deployed decoder geometry, the run schedule -/

section Contract

variable {L : ℕ}

/-- **An IN-C contract read at another stage geometry with the same `g` and `closes`.** -/
def rtIncG {Vi : IncV} {Gs : StageGeom} {p : RtPart} (I : RtInc L (fun _ : Unit => Vi) (fun _ => Gs) p)
    (Gs' : StageGeom) (hg : Gs'.g = Gs.g) (hc : Gs'.closes = Gs.closes) :
    RtInc L (fun _ : Unit => Vi) (fun _ => Gs') p :=
  { I with
    hgeo := fun hd => hg.trans (I.hgeo hd)
    hclose := fun hd => by rw [hc]; exact I.hclose hd }

variable {Hdr PB Θ : Type} {R : ClassifyRunPublicP shieldS0}

/-- J's IN-C verifier at the deployed configuration. -/
abbrev viD (cfg : JDeployedConfig Hdr PB Θ R) : IncV :=
  shdP_incV cfg.P₀.stageTag cfg.P₀.statement cfg.P₀.embeddingDigest cfg.P₀.embeddingFold cfg.P₀.inRow

/-- J's IN-C profile at the deployed configuration. -/
abbrev pD (cfg : JDeployedConfig Hdr PB Θ R) : RtPart := rcIncPart (viD cfg) 256 256

theorem pubAt_input (cfg : JDeployedConfig Hdr PB Θ R) (s : ClsStmt Hdr) : (cfg.pubAt s).input = viD cfg := rfl

/-- **J's IN-C contract at the deployed decoder geometry** (W16R2's `shdP_Iin`, read at `gIn (cfg.pubAt s)`). -/
noncomputable def icsD (hL20 : 2 ^ 20 ≤ L) (cfg : JDeployedConfig Hdr PB Θ R) (s : ClsStmt Hdr) :
    RtInc L (fun _ : Unit => viD cfg) (fun _ => gIn (cfg.pubAt s)) (pD cfg) :=
  rtIncG (shdP_Iin (Hdr := Unit) L hL20 cfg.P₀.stageTag cfg.P₀.statement cfg.P₀.embeddingDigest
    cfg.P₀.embeddingFold cfg.P₀.inRow) (gIn (cfg.pubAt s)) rfl rfl

theorem icsD_pX {K : Type} [Field K] [Algebra GF K] (U : K) (hL20 : 2 ^ 20 ≤ L)
    (cfg : JDeployedConfig Hdr PB Θ R) (s : ClsStmt Hdr) :
    RkPcsAt U cfg.P₀.stageTag ogEp (icsD hL20 cfg s).pX :=
  rcIncAt_pX_ep (Hdr := Unit) U cfg.P₀.stageTag L hL20
    (shdP_incPub cfg.P₀.statement cfg.P₀.embeddingDigest cfg.P₀.embeddingFold) (shdP_incGeo cfg.P₀.inRow)
    shdP_stgDim shdP_epDim 2 256 28 (by norm_num) (by norm_num) (by show 2 ^ 12 + 256 ≤ 2 ^ 15; norm_num)
    (by show 2 ^ 8 + 256 ≤ 2 ^ 15; norm_num) rfl

theorem icsD_rows (hL20 : 2 ^ 20 ≤ L) (cfg : JDeployedConfig Hdr PB Θ R) (s : ClsStmt Hdr) :
    (icsD hL20 cfg s).pX.rows = 6 := rfl

theorem icsD_nIn (hL20 : 2 ^ 20 ≤ L) (cfg : JDeployedConfig Hdr PB Θ R) (s : ClsStmt Hdr) :
    (icsD hL20 cfg s).nIn = 1 := rfl

theorem jInNd_D (cfg : JDeployedConfig Hdr PB Θ R) (s : ClsStmt Hdr) :
    ∑ j ∈ Finset.range 4, inB (gIn (cfg.pubAt s)) j = 15104 :=
  jInNd_J cfg.P₀.stageTag cfg.P₀.statement cfg.P₀.embeddingDigest cfg.P₀.embeddingFold cfg.P₀.inRow

end Contract

section Sched

variable {PB : Type} {p : RtPart} {L : ℕ}

/-- **`WireVerifyH.jRtI` with the IN-C verifier named** (`V.input = Vi`). -/
def jRtIV {Hdr : Type} (key : Option Dig) (domain : List UInt8) (hw : Hdr → ClsHdrW) (s : ClsStmt Hdr)
    (hhf : 64 + ((hw s.hdr).shape.length + (hw s.hdr).params.length + (hw s.hdr).chunk.length + 84) ≤ L)
    (hL20 : 2 ^ 20 ≤ L) (V : PublicInstance PB) (Vi : IncV) (hVi : V.input = Vi)
    (Ic : RtInc L (fun _ : Unit => Vi) (fun _ => gIn V) p) (cx0 : IncCtx) (base : Entry (Layout PB)) :
    JRt key domain L (iEH (Vi := Vi) (p := p) (entryAt base domain key hw s)) (iR V Ic) (iI V) where
  hdr := clsHdrOf hw s
  hstart G tr0 h := jHdr_start domain key hw s (liftH G) tr0 h
  hhdrFit := jHdr_fit hw s L hhf
  stmtD _ := V.stmtDigest
  hbind G b root t := jBindRootC_ops (liftH G) V.stmtDigest b root t
  inOps seg := ZK60.Exec.Link.stpsOps (ZK60.ProtocolClassify.rtPartStps (jIncPart p) (jIncData Vi cx0 seg.1))
  inLen := (jIncPart p).len
  hin G seg t t' recs pend br h := by
    have hv := stagePub_inC (H := liftH G) (V := V) h
    rw [hVi] at hv
    obtain ⟨e, hok⟩ := jInc_ops (liftH G) Vi L hL20 p (gIn V) Ic cx0 V.tokenRoot seg.1 t recs pend t' seg.2 hv
    obtain ⟨h1, -, hA, hH, hX, hfit⟩ := hok
    exact ⟨e, ZK60.ProtocolClassify.rtPartStps_length _ _ h1 hA hH hX, hfit⟩
  bdig _ := V.blockDigest
  hstage G k t := jStageAbsC_ops (liftH G) V.blockDigest k t

end Sched

/-! ## 3. The far case at the deployed configuration -/

section Far

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]
variable {Hdr PB Θ : Type} {R : ClassifyRunPublicP shieldS0}

/-- **THE FAR CASE AT THE DEPLOYED CONFIGURATION**: for a `qa`-query prover choosing its statement, acceptance of the
deployed receipt verifier at that statement while IN-C's input is not close at the prover's own log has probability
at most `jfxEpsFarD (qa + 15,719)`. -/
theorem jfa_far_dep (U : K) (hU : U ^ 2 = algebraMap GF K 7) (hK : Fintype.card K = gP ^ 2)
    (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) (hL64 : Lq < 2 ^ 64)
    (h64 : 64 ≤ Lq) (h143 : 143 ≤ Lq) (cfg : JDeployedConfig Hdr PB Θ R)
    (hs : decodeLink (startMsg cfg.domain) = none) (hL : (startMsg cfg.domain).length ≤ Lq)
    (hhf : ∀ s : ClsStmt Hdr, 64 + ((cfg.hw s.hdr).shape.length + (cfg.hw s.hdr).params.length
      + (cfg.hw s.hdr).chunk.length + 84) ≤ Lq)
    (hcan : ∀ (s : ClsStmt Hdr) (G : QB Lq → Dig) r b x y,
      (decInJ (L := Lq) (viD cfg) (pD cfg) (cfg.pubAt s) r b x).run G = some y →
        Block.CoreCanon y.1.1.core ∧ ∀ z ∈ y.1.1.closes, Block.HidingCanon z)
    (hsep : KeySep cfg.P₀.stageTag cfg.key)
    (s0 : ClsStmt Hdr) (A : OC (QB Lq) Dig (Option (ClsStmt Hdr) × Except Unit JFrames)) (qa : ℕ)
    (hA : A.Bounded qa) (hqa : qa < 2 ^ 100) :
    prH (fun G => aAcc cfg.pubAt (eAt cfg) (aProj s0 A) G
      ∧ ¬ CloseInJ Hdr cfg.P₀.stageTag Lq h64 cfg.key cfg.domain hs hL ((aProj s0 A).run G).1 (A.runLog G).2)
      ≤ jfxEpsFarD (qa + 15719) := by
  have hb := jfa_far_adapt U hU hK hbij cfg.key cfg.domain hs hL hL20 hL64 cfg.P₀.stageTag h64
    (viD cfg) (gIn (cfg.pubAt s0)) (pD cfg) (icsD hL20 cfg s0) rcCx0 (icsD_rows hL20 cfg s0) (icsD_pX U hL20 cfg s0)
    (by rw [icsD_rows]; omega) (by rw [icsD_nIn]; norm_num) cfg.hw
    (fun s => iEH (Vi := viD cfg) (p := pD cfg) (eAt cfg s)) (fun s => iR (cfg.pubAt s) (icsD hL20 cfg s))
    (fun s => iI (Vi := viD cfg) (p := pD cfg) (cfg.pubAt s))
    (fun s => jRtIV cfg.key cfg.domain cfg.hw s (hhf s) hL20 (cfg.pubAt s) (viD cfg) (pubAt_input cfg s)
      (icsD hL20 cfg s) rcCx0 cfg.baseEntry)
    (fun _ => rfl) (fun s => (cfg.pubAt s).stmtDigest) (fun _ _ => rfl)
    (fun s G seg t t' recs pend br h => by
      have hv := stagePub_inC (H := liftH G) (V := cfg.pubAt s) h
      exact hv)
    posOC 2 (fun t => posOC_bounded t) (fun s G t => congrFun (iR_pos (cfg.pubAt s) (icsD hL20 cfg s) G) t)
    (fun s => decInJ (viD cfg) (pD cfg) (cfg.pubAt s)) 15104
    (fun s r b x => by
      have h : (decInJ (L := Lq) (viD cfg) (pD cfg) (cfg.pubAt s) r b x).Bounded
          (∑ j ∈ Finset.range 4, inB (gIn (cfg.pubAt s)) j) :=
        jDecInOC_bounded (viD cfg) (pD cfg) (gIn (cfg.pubAt s)) _ _ _ _ _
          (inB (gIn (cfg.pubAt s))) (groupReadOC_bounded (cfg.pubAt s).maskTag (gIn (cfg.pubAt s))) _ r b x
      rw [jInNd_D cfg s] at h
      exact h)
    (fun s G r b x => congrFun (congrFun (congrFun (iR_decodeIn (cfg.pubAt s) (icsD hL20 cfg s) G) r) b) x)
    (fun s G => iR_state (cfg.pubAt s) (icsD hL20 cfg s) G)
    (fun s G r b x y h => by
      rw [iR_decodeIn] at h
      exact hcan s G r b x y h)
    (jIncSqs_J _ _ _ _ _) (jIncSq_J _ _ _ _ _) (by rw [jIncLen_J]; norm_num) hsep h143
    (B := aB (Vi := viD cfg) (p := pD cfg) cfg.pubAt (aProj s0 A))
    (BT := aBT (Vi := viD cfg) (p := pD cfg) cfg.pubAt (aProj s0 A))
    (JT := aJT (Vi := viD cfg) (p := pD cfg) cfg.pubAt (aProj s0 A)) (l := blocks)
    (aProj s0 A) qa (aProj_bounded s0 hA) (qa + 15719) (by rw [jIncLen_J]) (by omega)
  refine le_trans (prH_mono ?_) hb
  intro G hG
  have hlog : ((aProj s0 A).runLog G).2 = (A.runLog G).2 := by
    unfold aProj
    exact runLog_bindRet G A _
  refine ⟨aRunAcc_of_acc cfg.pubAt (eAt cfg) (icsD hL20 cfg) (aProj s0 A) G hG.1, ?_⟩
  rw [hlog]
  exact hG.2

end Far

/-! ## 4. The far term in units and its margins -/

/-- **The deployed far term in units** (`u = 2^-128`): `(qa + 15,720)·8,220·u`. -/
theorem jfxEpsFarD_J (qa : ℕ) :
    jfxEpsFarD (qa + 15719) = (qa : ℝ≥0∞) * (8220 : ℝ≥0∞) * uJ + (129218400 : ℝ≥0∞) * uJ := by
  rw [jfxEpsFarD_eq, u126_units]
  push_cast
  ring

/-- **The deployed far case fits**: with the J7 run's constant `7,034,763,766` and per-query `43,425,172`, the
constant is `7,163,982,166 ≤ 2^33` and the per-query term leaves `225,002,064` units under `2^28`. -/
theorem margins_farD : 7034763766 + 129218400 ≤ 2 ^ 33 ∧ 43425172 + 8220 + 225002064 ≤ 2 ^ 28 := by norm_num

/-- **Failure fixture**: at the old `2^-110` first-round charge (`65,543` per `(q + 1)`, four units each) the deployed
replay's `15,720` puts the constant over `2^33`. -/
theorem fxNd_old_over : ¬ (7034763766 + 15720 * (4 * 65543) ≤ 2 ^ 33) := by norm_num

/-! ## Non-vacuity -/

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises n := n = 15720 ∧ ¬ (7034763766 + n * (4 * 65543) ≤ 2 ^ 33)
  honestAccepts n := jfxEpsFarD (2 ^ 64) < 1 ∧ 7034763766 + n * (4 * 2055) ≤ 2 ^ 33

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(15720 : ℕ), ⟨rfl, fxNd_old_over⟩, fxFarD_lt_one, by norm_num⟩

end ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepJ
