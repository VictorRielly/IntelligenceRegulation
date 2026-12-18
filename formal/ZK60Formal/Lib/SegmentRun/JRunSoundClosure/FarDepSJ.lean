/-
Profile J v2 (D109), the reduction lane: **`FinASJ.FarFactsS` constructed at S's deployed configuration**, the far
case's public facts, with every count evaluated and the key separation and header fits read from the pinned constants.

* `viDS`, `pDS`: S's IN-C verifier and profile at a deployed v2 configuration; `pubAt_inputS` (`rfl`);
* `rtIncGL` (an IN-C contract at a leaf rule read at another stage geometry with the same `g` and `closes`),
  **`icsDS`** (**S's deployed IN-C contract**, `RtIncLJ.shdP_IinR` read at `gIn (cfg.pubAt s)`: the `Ics` every S
  bundle uses);
* `iRL_state`, `iRL_pos`, **`iRL_decodeIn`** (the rule-`lr` record's IN-C decoder is `InNdSJ.decInJS`'s run at any
  query realisation of the leaf rule); `decOS`, `decOS_bounded` (`14,080` queries);
* **`jRtIVL`**: `FarDepJ.jRtIV` at the rule-`lr` record (`hin` by `RtIncLJ.jInc_opsR`);
* `shdP_K_card`; **`keySepS`**: `KeySep` from the configuration's pinned v2 keys (no premise);
* `JHdrPinS` (every header's words fit the production header family's byte lengths, D113 (2)), `hdrLensS`,
  `hdrFamMaxS`, `pinLensS`, `pinS_of_exported` (the exported header words meet the pin), **`hhf_of_pinS`**; the
  exported run domain: `hsDomS`, `startLenDomS`, `hs_of_domS`, `hL_of_domS`;
* **`farFactsS_dep`**: `FarFactsS` at `Vi := viDS cfg`, `prt := pDS cfg`, `Ics := icsDS hL20 cfg`, from
  `Lq < 2^64`, the header fits `hhf` and the IN-C decoder's canonicity `hcan` only. Count:
  `1 + 8 + 2 + 14,080 + 2 + 602 = 14,695 ≤ 15,719`; **`farFactsS_pin`**: the same from the exported run domain and
  the header pin `JHdrPinS`, leaving `Lq < 2^64` and `hcan`.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at `Lq = 2^20` the exported header fits, the count holds and the pinned
v2 stage tag is key-separated from the pinned run key. Failure control `fx_keySep_fails`: a run key equal to the stage
column key is not key-separated; `fx_hdr_over`: the exported header does not fit `Lq = 2^11`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FinASJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.InNdSJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.OpXCSJ
import ZK60Formal.Lib.SegmentRun.JPrivacy.JDeployedConstsJ
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ

open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound ZK60.ProtocolClassify Code
open ZK60.Exec.StageV
open ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.WireVerify (Layout PublicInstance)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule lrV2 shdP_incVR)
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (LeafOC lrV2OC)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2Keys (jV2StageTag jV2StageTranscript jV2StageColumn)
open ZK60.Lib.SegmentRun.JPrivacy.JDeployedConstsJ (jHdrShapeBytes jHdrParamsBytes jHdrChunkBytes jRunDomainBytes
  jHdrFamShapeLenMax jHdrFamParamsLenMax jHdrFamChunkLenMax)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RtIncLJ (RtIncL shdP_IinR jInc_opsR)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SigAd (SigJ gIn)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RelInst (iI)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WireVerifyH (iEH entryAt stagePub_inC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FamLJ (iRL jDecInIL jDecInL_shapeIn)
open ZK60.Lib.SegmentRun.JRunSoundClosure.PosOC (posOC posOC_bounded posOC_run)
open ZK60.Lib.SegmentRun.JRunSoundClosure.InNdSJ (decInJS decInJS_run decInJS_bounded_S jIncLen_S jIncSqs_S jIncSq_S)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinASJ (FarFactsS)
open ZK60.HonestShield (KeySep)
open ZK60.Circuit (gP GF)

/-! ## 1. S's IN-C verifier, profile and contract at the deployed configuration -/

section Contract

variable {Hdr PB Θ : Type} {R : ClassifyRunPublicP shieldS0}

/-- S's IN-C verifier at the deployed configuration. -/
abbrev viDS (cfg : JDeployedConfigS Hdr PB Θ R) : IncV :=
  shdP_incVR lrV2 cfg.P₀.stageTag cfg.P₀.statement cfg.P₀.embeddingDigest cfg.P₀.embeddingFold cfg.P₀.inRow

/-- S's IN-C profile at the deployed configuration. -/
abbrev pDS (cfg : JDeployedConfigS Hdr PB Θ R) : RtPart := rcIncPart (viDS cfg) 256 256

theorem pubAt_inputS (cfg : JDeployedConfigS Hdr PB Θ R) (s : ClsStmt Hdr) : (cfg.pubAt s).input = viDS cfg := rfl

/-- **An IN-C contract at a leaf rule read at another stage geometry with the same `g` and `closes`.** -/
def rtIncGL {lr : LeafRule} {L : ℕ} {Vi : IncV} {Gs : StageGeom} {p : RtPart}
    (I : RtIncL lr L (fun _ : Unit => Vi) (fun _ => Gs) p)
    (Gs' : StageGeom) (hg : Gs'.g = Gs.g) (hc : Gs'.closes = Gs.closes) :
    RtIncL lr L (fun _ : Unit => Vi) (fun _ => Gs') p :=
  { I with
    hgeo := fun hd => hg.trans (I.hgeo hd)
    hclose := fun hd => by rw [hc]; exact I.hclose hd }

/-- **S'S DEPLOYED IN-C CONTRACT** (`RtIncLJ.shdP_IinR` at rule `lrV2`, read at `gIn (cfg.pubAt s)`): the `Ics` of
the final theorem and of every S bundle. -/
noncomputable def icsDS {L : ℕ} (hL20 : 2 ^ 20 ≤ L) (cfg : JDeployedConfigS Hdr PB Θ R) (s : ClsStmt Hdr) :
    RtIncL lrV2 L (fun _ : Unit => viDS cfg) (fun _ => gIn (cfg.pubAt s)) (pDS cfg) :=
  rtIncGL (shdP_IinR (Hdr := Unit) lrV2 L hL20 cfg.P₀.stageTag cfg.P₀.statement cfg.P₀.embeddingDigest
    cfg.P₀.embeddingFold cfg.P₀.inRow) (gIn (cfg.pubAt s)) rfl rfl

theorem icsDS_nIn {L : ℕ} (hL20 : 2 ^ 20 ≤ L) (cfg : JDeployedConfigS Hdr PB Θ R) (s : ClsStmt Hdr) :
    (icsDS hL20 cfg s).nIn = 1 := rfl

end Contract

/-! ## 2. The rule-`lr` record: state, position tag, IN-C decoder by queries -/

section Rec

variable {lr : LeafRule} {L : ℕ} {PB : Type} {Vi : IncV} {p : RtPart}

theorem iRL_state (V : PublicInstance PB) (Ic : RtIncL lr L (fun _ : Unit => Vi) (fun _ => gIn V) p)
    (G : QB L → Dig) : (iRL lr V Ic G).state = Tr.state := rfl

theorem iRL_pos (V : PublicInstance PB) (Ic : RtIncL lr L (fun _ : Unit => Vi) (fun _ => gIn V) p)
    (G : QB L → Dig) (t : Tr) : (iRL lr V Ic G).pos t = (posOC t).run G :=
  (posOC_run G t).symm

/-- **The rule-`lr` record's IN-C decoder is `InNdSJ.decInJS`'s run**, at any query realisation `lo` of the rule. -/
theorem iRL_decodeIn (lo : LeafOC lr L) (V : PublicInstance PB)
    (Ic : RtIncL lr L (fun _ : Unit => Vi) (fun _ => gIn V) p) (G : QB L → Dig) (r : List UInt8) (b x : Dig) :
    (iRL lr V Ic G).decodeIn r b x = (decInJS lo Vi p V.maskTag (gIn V) V.tokenRoot r b x).run G := by
  rw [decInJS_run]
  show jDecInIL lr (liftH G) V Ic r b x = _
  unfold jDecInIL
  rw [jDecInL_shapeIn]
  rfl

end Rec

section Dec

variable {Hdr PB Θ : Type} {R : ClassifyRunPublicP shieldS0}

/-- S's IN-C decoder at a statement, by queries (`lrV2OC`: one query per leaf). -/
noncomputable def decOS (Lq : ℕ) (cfg : JDeployedConfigS Hdr PB Θ R) (s : ClsStmt Hdr) :
    List UInt8 → Dig → Dig → OC (QB Lq) Dig (Option (JInSeg (viDS cfg) (pDS cfg) × Dig × Dig)) :=
  decInJS (lrV2OC (L := Lq)) (viDS cfg) (pDS cfg) (cfg.pubAt s).maskTag (gIn (cfg.pubAt s)) (cfg.pubAt s).tokenRoot

/-- **S's IN-C decoder asks at most `14,080` queries.** -/
theorem decOS_bounded (Lq : ℕ) (cfg : JDeployedConfigS Hdr PB Θ R) (s : ClsStmt Hdr) (r : List UInt8) (b x : Dig) :
    (decOS Lq cfg s r b x).Bounded 14080 :=
  decInJS_bounded_S cfg.P₀.stageTag cfg.P₀.statement cfg.P₀.embeddingDigest cfg.P₀.embeddingFold cfg.P₀.inRow
    (viDS cfg) (pDS cfg) (cfg.pubAt s).maskTag (cfg.pubAt s).tokenRoot r b x

end Dec

/-! ## 3. The run schedule at the rule-`lr` record -/

section Sched

variable {PB : Type} {p : RtPart} {L : ℕ}

/-- **`FarDepJ.jRtIV` at the rule-`lr` record** (`hin` by `RtIncLJ.jInc_opsR`). -/
def jRtIVL (lr : LeafRule) {Hdr : Type} (key : Option Dig) (domain : List UInt8) (hw : Hdr → ClsHdrW)
    (s : ClsStmt Hdr)
    (hhf : 64 + ((hw s.hdr).shape.length + (hw s.hdr).params.length + (hw s.hdr).chunk.length + 84) ≤ L)
    (hL20 : 2 ^ 20 ≤ L) (V : PublicInstance PB) (Vi : IncV) (hVi : V.input = Vi)
    (Ic : RtIncL lr L (fun _ : Unit => Vi) (fun _ => gIn V) p) (cx0 : IncCtx) (base : Entry (Layout PB)) :
    JRt key domain L (iEH (Vi := Vi) (p := p) (entryAt base domain key hw s)) (iRL lr V Ic) (iI V) where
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
    obtain ⟨e, hok⟩ := jInc_opsR lr (liftH G) Vi L hL20 p (gIn V) Ic cx0 V.tokenRoot seg.1 t recs pend t' seg.2 hv
    obtain ⟨h1, -, hA, hH, hX, hfit⟩ := hok
    exact ⟨e, ZK60.ProtocolClassify.rtPartStps_length _ _ h1 hA hH hX, hfit⟩
  bdig _ := V.blockDigest
  hstage G k t := jStageAbsC_ops (liftH G) V.blockDigest k t

end Sched

/-! ## 4. The public facts from the pinned constants -/

/-- The concrete field `GF[u]/(u² - 7)` has `p²` elements. -/
theorem shdP_K_card : Fintype.card shdP_K = gP ^ 2 := by
  rw [Fintype.card_eq_nat_card, ← Nat.card_congr (Equiv.ofBijective _ shdP_hbij), Nat.card_prod, Nat.card_zmod,
    pow_two]

section Pins

variable {Hdr PB Θ : Type} {R : ClassifyRunPublicP shieldS0}

/-- **`KeySep` AT S, FROM THE PINNED V2 KEYS** (`JDeployedConfigS.hkeys`): no premise. -/
theorem keySepS (cfg : JDeployedConfigS Hdr PB Θ R) : KeySep cfg.P₀.stageTag cfg.key := by
  rw [cfg.hkeys.stageTag, cfg.hkeys.key]
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- **Every request header's words fit the production header family's byte lengths** (D113 (2)): at every header the
shape word has at most `jHdrFamShapeLenMax` (`88`) bytes, the parameter line at most `jHdrFamParamsLenMax` (`2,472`)
and the chunk word at most `jHdrFamChunkLenMax` (`56`). Every production request header meets it (the three policies,
every `n`, every chunk: `HdrFamS.pinS_of_fam`), the exported one included (`pinS_of_exported`). Its users read only
these upper bounds: the eight header absorbs and the header block fit `Lq ≥ 2^20`. -/
def JHdrPinS (hw : Hdr → ClsHdrW) : Prop :=
  ∀ h, (hw h).shape.length ≤ jHdrFamShapeLenMax ∧ (hw h).params.length ≤ jHdrFamParamsLenMax
    ∧ (hw h).chunk.length ≤ jHdrFamChunkLenMax

/-- The exported header lengths: `88`, `2,469`, `56`. -/
theorem hdrLensS : jHdrShapeBytes.length = 88 ∧ jHdrParamsBytes.length = 2469 ∧ jHdrChunkBytes.length = 56 := by
  decide +kernel

/-- The header family's largest word lengths: `88`, `2,472`, `56`. -/
theorem hdrFamMaxS : jHdrFamShapeLenMax = 88 ∧ jHdrFamParamsLenMax = 2472 ∧ jHdrFamChunkLenMax = 56 :=
  ⟨rfl, rfl, rfl⟩

/-- **The pin's bounds at one header**: `|shape| ≤ 88`, `|params| ≤ 2,472`, `|chunk| ≤ 56`. -/
theorem pinLensS {hw : Hdr → ClsHdrW} (hp : JHdrPinS hw) (h : Hdr) :
    (hw h).shape.length ≤ 88 ∧ (hw h).params.length ≤ 2472 ∧ (hw h).chunk.length ≤ 56 := by
  obtain ⟨h1, h2, h3⟩ := hp h
  obtain ⟨m1, m2, m3⟩ := hdrFamMaxS
  rw [m1] at h1
  rw [m2] at h2
  rw [m3] at h3
  exact ⟨h1, h2, h3⟩

/-- **The exported header words meet the pin**: a header map whose words are the exported ones (`JDeployedConstsJ`)
at every header satisfies `JHdrPinS` (`88 ≤ 88`, `2,469 ≤ 2,472`, `56 ≤ 56`). -/
theorem pinS_of_exported (hw : Hdr → ClsHdrW)
    (hx : ∀ h, (hw h).shape = jHdrShapeBytes ∧ (hw h).params = jHdrParamsBytes ∧ (hw h).chunk = jHdrChunkBytes) :
    JHdrPinS hw := by
  intro h
  obtain ⟨h1, h2, h3⟩ := hx h
  obtain ⟨l1, l2, l3⟩ := hdrLensS
  obtain ⟨m1, m2, m3⟩ := hdrFamMaxS
  rw [h1, h2, h3, l1, l2, l3, m1, m2, m3]
  exact ⟨le_rfl, by norm_num, le_rfl⟩

/-- **The header fits from the pin**: `64 + (88 + 2,472 + 56 + 84) = 2,764 ≤ 2^20 ≤ Lq`. -/
theorem hhf_of_pinS {Lq : ℕ} (hw : Hdr → ClsHdrW) (hp : JHdrPinS hw) (hL20 : 2 ^ 20 ≤ Lq) (s : ClsStmt Hdr) :
    64 + ((hw s.hdr).shape.length + (hw s.hdr).params.length + (hw s.hdr).chunk.length + 84) ≤ Lq := by
  obtain ⟨h1, h2, h3⟩ := pinLensS hp s.hdr
  omega

/-- The exported run domain gives a start message that is not a link (`decodeLink … = none`). -/
theorem hsDomS : decodeLink (startMsg jRunDomainBytes) = none := by decide +kernel

/-- The exported run domain's start message has `86` bytes in the model (`"hashline-v1/" ‖ domain`). -/
theorem startLenDomS : (startMsg jRunDomainBytes).length = 86 := by decide +kernel

theorem hs_of_domS {domain : List UInt8} (hdom : domain = jRunDomainBytes) : decodeLink (startMsg domain) = none := by
  rw [hdom]; exact hsDomS

theorem hL_of_domS {domain : List UInt8} {Lq : ℕ} (hdom : domain = jRunDomainBytes) (hL20 : 2 ^ 20 ≤ Lq) :
    (startMsg domain).length ≤ Lq := by
  rw [hdom, startLenDomS]; omega

end Pins

/-! ## 5. `FarFactsS` at S's deployed configuration -/

section Far

variable {Hdr PB Θ : Type}

/-- **THE FAR CASE'S PUBLIC FACTS AT S**: `FinASJ.FarFactsS` at S's deployed IN-C verifier, profile and contract
(`icsDS`), from `Lq < 2^64`, the header fits `hhf` and the IN-C decoder's canonicity `hcan`. Every count is
evaluated (`14,080` decoder queries, `602` IN-C operations, total `14,695 ≤ 15,719`); `KeySep` is `keySepS`. -/
noncomputable def farFactsS_dep (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (hL64 : Lq < 2 ^ 64)
    (R : ClassifyRunPublicP shieldS0) (cfg : JDeployedConfigS Hdr PB Θ R)
    (hs : decodeLink (startMsg cfg.domain) = none) (hL : (startMsg cfg.domain).length ≤ Lq)
    (hhf : ∀ s : ClsStmt Hdr, 64 + ((cfg.hw s.hdr).shape.length + (cfg.hw s.hdr).params.length
      + (cfg.hw s.hdr).chunk.length + 84) ≤ Lq)
    (hcan : ∀ (s : ClsStmt Hdr) (G : QB Lq → Dig) r b x y, (decOS Lq cfg s r b x).run G = some y →
      Block.CoreCanon y.1.1.core ∧ ∀ z ∈ y.1.1.closes, Block.HidingCanon z) :
    FarFactsS (Vi := viDS cfg) (prt := pDS cfg) Lq R cfg (icsDS hL20 cfg) hs hL where
  K := shdP_K
  U := shdP_U
  hU := shdP_hU
  hK := shdP_K_card
  hbij := shdP_hbij
  hL64 := hL64
  Gs := rcIncGeom (viDS cfg) 28
  I0 := shdP_IinR (Hdr := Unit) lrV2 Lq hL20 cfg.P₀.stageTag cfg.P₀.statement cfg.P₀.embeddingDigest
    cfg.P₀.embeddingFold cfg.P₀.inRow
  cx0 := rcCx0
  hRr := rfl
  hIX := OpXCSJ.shdP_IinR_pX (Hdr := Unit) shdP_U cfg.P₀.stageTag lrV2 Lq hL20 cfg.P₀.statement
    cfg.P₀.embeddingDigest cfg.P₀.embeddingFold cfg.P₀.inRow
  hnC := by show 1 + 6 ≤ 2 ^ 61; norm_num
  Rt s := jRtIVL lrV2 cfg.key cfg.domain cfg.hw s (hhf s) hL20 (cfg.pubAt s) (viDS cfg) (pubAt_inputS cfg s)
    (icsDS hL20 cfg s) rcCx0 cfg.baseEntry
  hhdr _ := rfl
  sd s := (cfg.pubAt s).stmtDigest
  hsd _ _ := rfl
  hinC s G _ _ _ _ _ _ h := stagePub_inC (H := liftH G) (V := cfg.pubAt s) h
  posO := posOC
  nP := 2
  hPB t := posOC_bounded t
  hpos s G t := iRL_pos (cfg.pubAt s) (icsDS hL20 cfg s) G t
  decO := decOS Lq cfg
  nD := 14080
  hDB s r b x := decOS_bounded Lq cfg s r b x
  hdi s G r b x := iRL_decodeIn lrV2OC (cfg.pubAt s) (icsDS hL20 cfg s) G r b x
  hst _ _ := rfl
  hcan s G r b x y h :=
    hcan s G r b x y ((iRL_decodeIn lrV2OC (cfg.pubAt s) (icsDS hL20 cfg s) G r b x).symm.trans h)
  hsqs := jIncSqs_S lrV2 cfg.P₀.stageTag cfg.P₀.statement cfg.P₀.embeddingDigest cfg.P₀.embeddingFold cfg.P₀.inRow
  hsq := jIncSq_S lrV2 cfg.P₀.stageTag cfg.P₀.statement cfg.P₀.embeddingDigest cfg.P₀.embeddingFold cfg.P₀.inRow
  hlen := by
    rw [jIncLen_S lrV2 cfg.P₀.stageTag cfg.P₀.statement cfg.P₀.embeddingDigest cfg.P₀.embeddingFold cfg.P₀.inRow]
    norm_num
  hsep := keySepS cfg
  hcount := by
    show 1 + (8 + (2 + (14080 + (2 + (jIncPart (pDS cfg)).len)))) ≤ 15719
    rw [jIncLen_S lrV2 cfg.P₀.stageTag cfg.P₀.statement cfg.P₀.embeddingDigest cfg.P₀.embeddingFold cfg.P₀.inRow]
    norm_num

/-- **`FarFactsS` at S from the pinned export**: the run domain is the exported one and the header words meet the
header pin `JHdrPinS` (`JDeployedConstsJ`); the remaining public premises are `Lq < 2^64` and the IN-C decoder's
canonicity `hcan`. -/
noncomputable def farFactsS_pin (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (hL64 : Lq < 2 ^ 64)
    (R : ClassifyRunPublicP shieldS0) (cfg : JDeployedConfigS Hdr PB Θ R)
    (hdom : cfg.domain = jRunDomainBytes) (hp : JHdrPinS cfg.hw)
    (hcan : ∀ (s : ClsStmt Hdr) (G : QB Lq → Dig) r b x y, (decOS Lq cfg s r b x).run G = some y →
      Block.CoreCanon y.1.1.core ∧ ∀ z ∈ y.1.1.closes, Block.HidingCanon z) :
    FarFactsS (Vi := viDS cfg) (prt := pDS cfg) Lq R cfg (icsDS hL20 cfg) (hs_of_domS hdom) (hL_of_domS hdom hL20) :=
  farFactsS_dep Lq hL20 hL64 R cfg (hs_of_domS hdom) (hL_of_domS hdom hL20) (hhf_of_pinS cfg.hw hp hL20) hcan

end Far

/-! ## Non-vacuity -/

/-- The component's non-vacuity: at `Lq = 2^20` the exported header fits, the far count holds at S's evaluated
numbers, and the pinned v2 stage tag is key-separated from the pinned run key. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises Lq := Lq = 2 ^ 20
  honestAccepts Lq := 64 + (jHdrShapeBytes.length + jHdrParamsBytes.length + jHdrChunkBytes.length + 84) ≤ Lq
    ∧ 1 + (8 + (2 + (14080 + (2 + 602)))) ≤ 15719 ∧ KeySep jV2StageTag (some jV2StageTranscript)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := by
  refine ⟨(2 ^ 20 : ℕ), rfl, ?_, by norm_num, ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩⟩
  obtain ⟨l1, l2, l3⟩ := hdrLensS
  rw [l1, l2, l3]
  norm_num

/-- **Failure control**: a run key equal to the stage column key is not key-separated. -/
theorem fx_keySep_fails : ¬ KeySep jV2StageTag (some jV2StageColumn) := fun h => h.col_ne_key rfl

/-- **Failure control**: the exported header does not fit `Lq = 2^11`. -/
theorem fx_hdr_over :
    ¬ (64 + (jHdrShapeBytes.length + jHdrParamsBytes.length + jHdrChunkBytes.length + 84) ≤ 2 ^ 11) := by
  obtain ⟨l1, l2, l3⟩ := hdrLensS
  rw [l1, l2, l3]
  norm_num

end ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ
