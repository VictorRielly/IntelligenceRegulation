/-
Profile J v2 (D109), D105's own-query route (3), step (b') for OUT-C (the coordinator's ruling on the reduction lane's
FINDING 28, correction 28a): **S's block-frame decoder and S's OUT-C decoder ask only at the stage tag's Merkle keys, so
none of their queries is a link of the run's chain.**

OUT-C's stage prover at S decodes every block's frame (`SBAuS.decFrameOCA` at the salted leaf `lrV2OC`) and OUT-C's
segment (`DecOutS.decOutS`) by queries. For the multi-block account (`PosCh.keys_trpC`) their queries must be keyed
outside the run key. Generic in the leaf computation `lo` (any leaf asking only at the tag's keys):

* the privacy lane's by-query readers: `ebind_keysQ`, `qvBnd_keysQ`, `qvRestore_keysQ`, `outReadOC_keysQ`,
  `expandOutOCR_keysQ`, `decOpensOC_keysQ`, `decJOutOC_keysQ`, **`decodeOutOC_keysQ`** (the leaf-rule OUT-C decoder);
* **`decodeJBlockOCA_keysQ`**, **`decFrameOCA_keysQ`** (the leaf-rule block-frame decoder);
* `tagK_ne` (a key-separated tag's keys are not the run key);
* at S's objects (`lrV2OC`, `cfg.pubAt s`, the stage tag `cfg.P₀.stageTag`): **`decFrS_keysQ`**,
  **`decOutS_keysQ`**, **`stageK_ne`** (`FarDepSJ.keySepS`), and **`decFrS_ldec_none`**, **`decOutS_ldec_none`**.

Named premises: none beyond the configuration. No probability bound; the constant is untouched.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at the pinned v2 keys the stage tag's keys are not the run key
(`KeyDecS.fx_sep` through `tagK_ne`: the leaf key differs from the run key), while the run key itself is a key of the
run (failure control: `tagK_ne`'s conclusion fails at a tag whose leaf key IS the run key, `fx_tagK_fail`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.KeyDecS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.DecOutS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBAuS
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.KeyFrS

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.ProtocolClassify ZK60.J
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.WireVerify (PublicInstance)
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (LeafOC lrV2OC)
open ZK60.Lib.SegmentRun.JPrivacy.QLBase (ebind)
open ZK60.Lib.SegmentRun.JPrivacy.QLVDec (RdOC qvBnd qvLift qvRestore outReadOC expandOutOCR decOpensOC decJOutOC
  decodeOutOC)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule lrV2)
open ZK60.Lib.SegmentRun.JRunSoundClosure.KeysQ (AllQ allQ_bind allQ_log KQ TagK bindRet_keysQ jDecodeOC_keysQ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.KeyDecS (expandOCR_keysQ lrV2OC_keysQ ldec_none_of_tag)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBAuS (decodeJBlockOCA decFrameOCA)
open ZK60.Lib.SegmentRun.JRunSoundClosure.DecOutS (decOutS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (keySepS)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)

/-! ## 1. The by-query readers ask where their parts ask -/

section Gen

variable {L : ℕ} {α β ε : Type} {p : QB L → Prop}

theorem ebind_keysQ {A : OC (QB L) Dig (Except ε α)} {k : α → OC (QB L) Dig (Except ε β)} (hA : AllQ p A)
    (hk : ∀ a, AllQ p (k a)) : AllQ p (ebind A k) := by
  unfold ebind
  refine allQ_bind hA fun e => ?_
  rcases e with x | a
  · trivial
  · exact hk a

theorem qvBnd_keysQ {r : RdOC L α} {f : α → RdOC L β} (hr : ∀ bs, AllQ p (r bs)) (hf : ∀ a rest, AllQ p (f a rest))
    (bs : List UInt8) : AllQ p (qvBnd r f bs) := by
  unfold qvBnd
  refine allQ_bind (hr bs) fun x => ?_
  rcases x with e | ⟨a, rest⟩
  · trivial
  · exact hf a rest

theorem qvRestore_keysQ (clear : ℕ) (limit : Except String ℕ)
    (eOC : List UInt8 → OC (QB L) Dig (Except String (List UInt8))) (hE : ∀ w, AllQ p (eOC w)) (bs : List UInt8) :
    AllQ p (qvRestore clear limit eOC bs) := by
  unfold qvRestore
  rcases limit with e | lim
  · trivial
  · refine qvBnd_keysQ (fun _ => ?_) (fun c _ => ?_) bs
    · trivial
    refine qvBnd_keysQ (fun _ => ?_) (fun n _ => ?_) _
    · trivial
    refine qvBnd_keysQ (fun _ => ?_) (fun _ _ => ?_) _
    · trivial
    refine qvBnd_keysQ (fun _ => ?_) (fun w rest => ?_) _
    · trivial
    exact allQ_bind (hE w) fun _ => trivial

theorem outReadOC_keysQ (g : StageGeom)
    (eOC : ℕ → List UInt8 → List UInt8 → OC (QB L) Dig (Except String (List UInt8))) (hE : ∀ i k w, AllQ p (eOC i k w))
    (i : ℕ) (key raw : List UInt8) : AllQ p (outReadOC g eOC i key raw) := by
  match i with
  | 0 => exact qvRestore_keysQ _ _ _ (hE 0 key) raw
  | 1 => exact qvRestore_keysQ _ _ _ (hE 1 key) raw
  | 2 => exact qvRestore_keysQ _ _ _ (hE 2 key) raw
  | n + 3 => trivial

theorem decOpensOC_keysQ
    (opOC : ℕ → List UInt8 → List UInt8 → OC (QB L) Dig (Except String (List UInt8 × List UInt8)))
    (hop : ∀ i k r, AllQ p (opOC i k r)) :
    ∀ (i : ℕ) (ks : List (List UInt8)) (raw : List UInt8), AllQ p (decOpensOC opOC i ks raw)
  | _, [], _ => trivial
  | i, k :: ks, raw => by
    rw [decOpensOC]
    exact ebind_keysQ (hop i k raw) fun q => ebind_keysQ (decOpensOC_keysQ opOC hop (i + 1) ks q.2) fun _ => trivial

theorem decJOutOC_keysQ {Proof : Type} (g : StageGeom) (geomOk : Bool) (pfx limit jointSize segTrailer : ℕ)
    (opOC : ℕ → List UInt8 → List UInt8 → OC (QB L) Dig (Except String (List UInt8 × List UInt8)))
    (hop : ∀ i k r, AllQ p (opOC i k r)) (proofDec : List UInt8 → Except String Proof) (binding start : Dig)
    (bytes : List UInt8) :
    AllQ p (decJOutOC g geomOk pfx limit jointSize segTrailer opOC proofDec binding start bytes) := by
  unfold decJOutOC
  split_ifs
  · trivial
  · trivial
  · exact ebind_keysQ trivial fun _ => ebind_keysQ trivial fun _ => ebind_keysQ trivial fun _ =>
      ebind_keysQ trivial fun _ => ebind_keysQ trivial fun _ =>
        ebind_keysQ (decOpensOC_keysQ opOC hop 0 _ _) fun _ => trivial

end Gen

section Leaf

variable {L : ℕ} {lr : LeafRule} (lo : LeafOC lr L) (hlo : ∀ tag s b, AllQ (KQ (L := L) (TagK tag)) (lo.oc tag s b))
include hlo

theorem expandOutOCR_keysQ (tag : MTag) (g : StageGeom) (i : ℕ) (key compact : List UInt8) :
    AllQ (KQ (L := L) (TagK tag)) (expandOutOCR lo tag g i key compact) := by
  unfold expandOutOCR
  split
  · trivial
  · split
    · trivial
    · exact expandOCR_keysQ lo hlo tag _ _ compact

/-- **The leaf-rule OUT-C decoder by queries asks only at the tag's keys.** -/
theorem decodeOutOC_keysQ (tag : MTag) (g : StageGeom) (J : ZK60.B6b.TowerExec.JointGeo) (bytes : List UInt8) (binding start : Dig) :
    AllQ (KQ (L := L) (TagK tag)) (decodeOutOC lo tag g J bytes binding start) := by
  unfold decodeOutOC
  exact allQ_bind (decJOutOC_keysQ _ _ _ _ _ _ _
    (fun i k r => outReadOC_keysQ g _ (fun i k w => expandOutOCR_keysQ lo hlo tag g i k w) i k r) _ _ _ bytes)
    fun _ => trivial

theorem decodeJBlockOCA_keysQ (tag : MTag) (g : Geom) (rev2 : Bool) (k : Fin blocks) (binding start : Dig)
    (bytes : List UInt8) : AllQ (KQ (L := L) (TagK tag)) (decodeJBlockOCA lo tag g rev2 k binding start bytes) :=
  jDecodeOC_keysQ _ _ _ _ _ _ _ _ _ (fun m w => expandOCR_keysQ lo hlo tag _ m w) bytes

/-- **The leaf-rule block-frame decoder by queries asks only at the mask tag's keys.** -/
theorem decFrameOCA_keysQ {PublicBlock : Type} (V : PublicInstance PublicBlock) (k : ℕ) (bytes : List UInt8)
    (binding start : Dig) : AllQ (KQ (L := L) (TagK V.maskTag)) (decFrameOCA lo V k bytes binding start) := by
  unfold decFrameOCA
  split_ifs with hl hk
  · exact bindRet_keysQ (decodeJBlockOCA_keysQ lo hlo V.maskTag _ _ _ binding start bytes) _
  · trivial
  · trivial

end Leaf

/-- **A key-separated tag's keys are not the run key.** -/
theorem tagK_ne (tag : MTag) (key : Option Dig) (hsep : ZK60.HonestShield.KeySep tag key) :
    ∀ k, TagK tag k → k ≠ key := by
  rintro k (rfl | rfl | rfl)
  · exact hsep.col_ne_key
  · exact hsep.leaf_ne_key
  · exact hsep.node_ne_key

/-! ## 2. At S -/

section AtS

variable {Hdr PB Θ : Type} {R : ClassifyRunPublicP shieldS0} (Lq : ℕ) (cfg : JDeployedConfigS Hdr PB Θ R)

/-- **S's block-frame decoder asks only at the stage tag's keys.** -/
theorem decFrS_keysQ (s : ClsStmt Hdr) (k : ℕ) (r : List UInt8) (b x : Dig) :
    AllQ (KQ (L := Lq) (TagK cfg.P₀.stageTag)) (decFrameOCA (lrV2OC (L := Lq)) (cfg.pubAt s) k r b x) :=
  decFrameOCA_keysQ (lrV2OC (L := Lq)) (fun tag s b => lrV2OC_keysQ tag s b) (cfg.pubAt s) k r b x

/-- **S's OUT-C decoder asks only at the stage tag's keys.** -/
theorem decOutS_keysQ (s : ClsStmt Hdr) (r : List UInt8) (b x : Dig) :
    AllQ (KQ (L := Lq) (TagK cfg.P₀.stageTag)) (decOutS Lq cfg s r b x) :=
  decodeOutOC_keysQ (lrV2OC (L := Lq)) (fun tag s b => lrV2OC_keysQ tag s b) _ _ _ r b x

/-- **The stage tag's keys are not the run key at S** (`FarDepSJ.keySepS`). -/
theorem stageK_ne : ∀ k, TagK cfg.P₀.stageTag k → k ≠ cfg.key := tagK_ne _ _ (keySepS cfg)

/-- **No query of S's block-frame decoder is a link of the run's chain.** -/
theorem decFrS_ldec_none (hs : decodeLink (startMsg cfg.domain) = none) (hL : (startMsg cfg.domain).length ≤ Lq)
    (G : QB Lq → Dig) (s : ClsStmt Hdr) (k : ℕ) (r : List UInt8) (b x : Dig) :
    ∀ e ∈ ((decFrameOCA (lrV2OC (L := Lq)) (cfg.pubAt s) k r b x).runLog G).2,
      (chainEncB cfg.key cfg.domain hs Lq hL).ldec e.1 = none :=
  fun e he => ldec_none_of_tag cfg.P₀.stageTag cfg.key (keySepS cfg) cfg.domain hs hL e.1
    (allQ_log G (decFrS_keysQ Lq cfg s k r b x) e he)

/-- **No query of S's OUT-C decoder is a link of the run's chain.** -/
theorem decOutS_ldec_none (hs : decodeLink (startMsg cfg.domain) = none) (hL : (startMsg cfg.domain).length ≤ Lq)
    (G : QB Lq → Dig) (s : ClsStmt Hdr) (r : List UInt8) (b x : Dig) :
    ∀ e ∈ ((decOutS Lq cfg s r b x).runLog G).2, (chainEncB cfg.key cfg.domain hs Lq hL).ldec e.1 = none :=
  fun e he => ldec_none_of_tag cfg.P₀.stageTag cfg.key (keySepS cfg) cfg.domain hs hL e.1
    (allQ_log G (decOutS_keysQ Lq cfg s r b x) e he)

end AtS

/-! ## 3. Non-vacuity -/

section Fix

open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2Keys (jV2StageTag jV2StageTranscript)

/-- **Failure control**: at a tag whose leaf key IS the run key, the leaf key is a tag key equal to the run key. -/
theorem fx_tagK_fail : ¬ ∀ k, TagK (⟨none, some jV2StageTranscript, none⟩ : MTag) k → k ≠ some jV2StageTranscript :=
  fun h => h _ (Or.inr (Or.inl rfl)) rfl

/-- The component's non-vacuity (gate convention): the pinned v2 stage tag is separated from the run key, so its leaf
key is not the run key (`tagK_ne`); at a tag whose leaf key is the run key the conclusion fails (failure control). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := ZK60.HonestShield.KeySep jV2StageTag (some jV2StageTranscript)
  honestAccepts _ := (∀ k, TagK jV2StageTag k → k ≠ some jV2StageTranscript)
    ∧ ¬ ∀ k, TagK (⟨none, some jV2StageTranscript, none⟩ : MTag) k → k ≠ some jV2StageTranscript

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), ZK60.Lib.SegmentRun.JRunSoundClosure.KeyDecS.fx_sep,
    tagK_ne _ _ ZK60.Lib.SegmentRun.JRunSoundClosure.KeyDecS.fx_sep, fx_tagK_fail⟩

end Fix

end ZK60.Lib.SegmentRun.JRunSoundClosure.KeyFrS
