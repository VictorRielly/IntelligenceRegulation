/-
Profile J v2 (D109), D105's own-query route (3), step (b') (the coordinator's ruling on the reduction lane's FINDING 28,
correction 28a): **S's IN-C decoder by queries asks only at the stage tag's Merkle keys, so none of its queries is a
link of the run's chain; the position tag asks two run-key queries.**

At S the stage provers decode by queries (`SBX.inPreD`: the position tag `posOC`, then `FarDepSJ.decOS`). For the
first-doom count at the prover `A.bind R` (`FDoomK.prob_le_bind`, `RepChI.hoff_kind`) the decoder's queries must be no
links of the code's chain (`chainEncB.ldec = none`, which needs a key other than the run key), and the position tag's
queries are counted.

* `hq_keysQ` (one hash input, at its key), **`lrV2OC_keysQ`** (S's one-query leaf asks at the tag's leaf key);
* generic in the leaf computation `lo` (any leaf asking only at the tag's keys): `payloadLeafOC_keysQ`,
  `readInitOC_keysQ`, `readParentsOC_keysQ`, `readLevelOC_keysQ`, `readLevelsOC_keysQ`, **`expandOCR_keysQ`** (the
  retained frontier's expansion by queries), `groupReadOCR_keysQ`, **`decInJS_keysQ`** (the leaf-rule IN-C decoder);
* at S: **`decOS_keysQ`** (S's IN-C decoder asks only at the stage tag's keys), **`decOS_ldec_none`** (none of its
  queries is a link of the code's chain at the run key: `FarDepSJ.keySepS`);
* **`posOC_log_length`**: the position tag logs at most two entries.

Named premises: none beyond the configuration. No probability bound; the constant is untouched.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the stage tag is separated from the run key at the pinned v2 keys
(`FarDepSJ.keySepS` at a configuration's pins, decided on the literals), so the chain's `ldec` refuses a query at the
stage tag's leaf key (`fx_ldec_leaf`); failure control: a query at the run key whose bytes decode as a link IS a link
(`fx_ldec_link`), so the key condition is load-bearing.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FarDepSJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.KeysQ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.PosOC
import ZK60Formal.Lib.SegmentRun.JPrivacy.QLFront
import Batteries.Tactic.OpenPrivate
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.KeyDecS

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.ProtocolClassify ZK60.J
open ZK60.J.Run (jIncPart JInSeg)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.RetainedFrontier (Columns)
open ZK60.Lib.SegmentRun.JHonest.RetainedFrontierOC (liftHashOC)
open ZK60.Lib.SegmentRun.JPrivacy.QLBase (hq)
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (LeafOC lrV2OC)
open ZK60.Lib.SegmentRun.JPrivacy.QLFront (payloadLeafOC readInitOC readParentsOC readLevelOC readLevelsOC expandOCR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule lrV2)
open ZK60.Lib.SegmentRun.JRunSoundClosure.KeysQ (AllQ allQ_bind allQ_mono allQ_log KQ TagK liftHashOC_keysQ exB_keysQ
  rdRestoreOC_keysQ jDecInOC_keysQ bindRet_keysQ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.DecIO (exB)
open ZK60.Lib.SegmentRun.JRunSoundClosure.InNdSJ (groupReadOCR decInJS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (viDS pDS decOS keySepS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.PosOC (posOC)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open private Records Nodes from ZK60Formal.Lib.SegmentRun.JHonest.RetainedFrontier

/-! ## 1. The leaf and the frontier expansion ask at the tag's keys -/

section Exp

variable {L : ℕ}

theorem hq_keysQ (K : Option Dig → Prop) (q : HIn) (hk : K q.key) : AllQ (KQ (L := L) K) (hq (L := L) q) :=
  liftHashOC_keysQ K q hk

/-- **S's one-query leaf asks at the tag's leaf key.** -/
theorem lrV2OC_keysQ (tag : MTag) (s : Dig) (b : List UInt8) :
    AllQ (KQ (L := L) (TagK tag)) ((lrV2OC (L := L)).oc tag s b) :=
  hq_keysQ (TagK tag) _ (Or.inr (Or.inl rfl))

variable {lr : LeafRule} (lo : LeafOC lr L) (hlo : ∀ tag s b, AllQ (KQ (L := L) (TagK tag)) (lo.oc tag s b))
include hlo

theorem payloadLeafOC_keysQ (tag : MTag) (D : Columns) (payload : List UInt8) :
    AllQ (KQ (L := L) (TagK tag)) (payloadLeafOC lo tag D payload) := by
  unfold payloadLeafOC
  split
  · trivial
  · split
    · trivial
    · split
      · exact allQ_bind (hlo _ _ _) fun _ => trivial
      · trivial

theorem readInitOC_keysQ (tag : MTag) (D : Columns) :
    ∀ (sel : List ℕ) (acc : Records × Nodes × List UInt8), AllQ (KQ (L := L) (TagK tag)) (readInitOC lo tag D sel acc)
  | [], _ => trivial
  | i :: is, acc => by
    unfold readInitOC
    split
    · trivial
    · refine allQ_bind (payloadLeafOC_keysQ lo hlo tag D _) fun r => ?_
      split
      · trivial
      · exact readInitOC_keysQ tag D is _

omit hlo in
theorem readParentsOC_keysQ (tag : MTag) (level : ℕ) :
    ∀ (parents : List ℕ) (tree : Nodes), AllQ (KQ (L := L) (TagK tag)) (readParentsOC (L := L) tag level parents tree)
  | [], _ => trivial
  | i :: is, tree => by
    unfold readParentsOC
    split
    · trivial
    · split
      · trivial
      · exact allQ_bind (hq_keysQ (TagK tag) _ (Or.inr (Or.inr rfl))) fun _ => readParentsOC_keysQ tag level is _

omit hlo in
theorem readLevelOC_keysQ (tag : MTag) (lvl : ℕ) (acc : List ℕ × Nodes × List UInt8) :
    AllQ (KQ (L := L) (TagK tag)) (readLevelOC (L := L) tag lvl acc) := by
  unfold readLevelOC
  split
  · trivial
  · exact allQ_bind (readParentsOC_keysQ tag lvl _ _) fun r => by split <;> trivial

omit hlo in
theorem readLevelsOC_keysQ (tag : MTag) :
    ∀ (lvls : List ℕ) (acc : List ℕ × Nodes × List UInt8), AllQ (KQ (L := L) (TagK tag)) (readLevelsOC (L := L) tag lvls acc)
  | [], _ => trivial
  | lvl :: lvls, acc => by
    unfold readLevelsOC
    exact allQ_bind (readLevelOC_keysQ tag lvl acc) fun r => by
      split
      · trivial
      · exact readLevelsOC_keysQ tag lvls _

/-- **The retained frontier's expansion by queries asks only at the tag's keys.** -/
theorem expandOCR_keysQ (tag : MTag) (D : Columns) (root : Dig) (wire : List UInt8) :
    AllQ (KQ (L := L) (TagK tag)) (expandOCR lo tag D root wire) := by
  unfold expandOCR
  split
  · trivial
  · split
    · trivial
    · refine allQ_bind (readInitOC_keysQ lo hlo tag D _ _) fun r => ?_
      split
      · trivial
      · refine allQ_bind (readLevelsOC_keysQ tag _ _) fun r2 => ?_
        split <;> trivial

theorem groupReadOCR_keysQ (tag : MTag) (g : StageGeom) (i : ℕ) (key raw : List UInt8) :
    AllQ (KQ (L := L) (TagK tag)) (groupReadOCR lo tag g i key raw) := by
  unfold groupReadOCR
  exact exB_keysQ _ _ fun d => exB_keysQ _ _ fun root =>
    rdRestoreOC_keysQ _ _ _ (fun w => expandOCR_keysQ lo hlo tag d.columns root w) raw

/-- **The leaf-rule IN-C decoder by queries asks only at the tag's keys.** -/
theorem decInJS_keysQ (Vi : IncV) (p : RtPart) (tag : MTag) (g : StageGeom) (incoming : Dig) (bytes : List UInt8)
    (binding start : Dig) : AllQ (KQ (L := L) (TagK tag)) (decInJS lo Vi p tag g incoming bytes binding start) := by
  unfold decInJS
  exact jDecInOC_keysQ Vi p g _ _ _ _ _ (fun i k r => groupReadOCR_keysQ lo hlo tag g i k r) incoming bytes binding start

end Exp

/-! ## 2. At S: the decoder's queries are no links; the position tag asks two -/

section AtS

variable {Hdr PB Θ : Type} {R : ClassifyRunPublicP shieldS0}

/-- **S's IN-C decoder asks only at the stage tag's keys.** -/
theorem decOS_keysQ (Lq : ℕ) (cfg : JDeployedConfigS Hdr PB Θ R) (s : ClsStmt Hdr) (r : List UInt8) (b x : Dig) :
    AllQ (KQ (L := Lq) (TagK cfg.P₀.stageTag)) (decOS Lq cfg s r b x) :=
  decInJS_keysQ (lrV2OC (L := Lq)) (fun tag s b => lrV2OC_keysQ tag s b) (viDS cfg) (pDS cfg)
    (cfg.pubAt s).maskTag _ _ r b x

/-- A query at one of a key-separated tag's keys is no link of the code's chain at the run key. -/
theorem ldec_none_of_tag {Lq : ℕ} (tag : MTag) (key : Option Dig) (hsep : ZK60.HonestShield.KeySep tag key)
    (domain : List UInt8) (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ Lq)
    (z : QB Lq) (hz : KQ (TagK tag) z) : (chainEncB key domain hs Lq hL).ldec z = none := by
  have hne : z.1 ≠ key := by
    rcases hz with h | h | h
    · rw [h]; exact hsep.col_ne_key
    · rw [h]; exact hsep.leaf_ne_key
    · rw [h]; exact hsep.node_ne_key
  simp [chainEncB, hne]

/-- **No query of S's IN-C decoder is a link of the run's chain** (at every oracle, every entry of its log). -/
theorem decOS_ldec_none (Lq : ℕ) (cfg : JDeployedConfigS Hdr PB Θ R) (s : ClsStmt Hdr)
    (hs : decodeLink (startMsg cfg.domain) = none) (hL : (startMsg cfg.domain).length ≤ Lq) (G : QB Lq → Dig)
    (r : List UInt8) (b x : Dig) :
    ∀ e ∈ ((decOS Lq cfg s r b x).runLog G).2, (chainEncB cfg.key cfg.domain hs Lq hL).ldec e.1 = none :=
  fun e he => ldec_none_of_tag cfg.P₀.stageTag cfg.key (keySepS cfg) cfg.domain hs hL e.1
    (allQ_log G (decOS_keysQ Lq cfg s r b x) e he)

/-- **The position tag logs at most two entries.** -/
theorem posOC_log_length {L : ℕ} (G : QB L → Dig) (t : Tr) : ((posOC (L := L) t).runLog G).2.length ≤ 2 :=
  OC.runLog_length_le G _ 2 (ZK60.Lib.SegmentRun.JRunSoundClosure.PosOC.posOC_bounded t)

end AtS

/-! ## 3. Non-vacuity -/

section Fix

open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2Keys (jV2StageTag jV2StageTranscript)

/-- The stage tag at the pinned v2 keys is separated from the run key (decided on the literals). -/
theorem fx_sep : ZK60.HonestShield.KeySep jV2StageTag (some jV2StageTranscript) :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- A query at the stage tag's leaf key is no link of the chain at the run key. -/
theorem fx_ldec_leaf (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ 256) (m : {l : List UInt8 // l.length ≤ 256}) :
    (chainEncB (some jV2StageTranscript) domain hs 256 hL).ldec (jV2StageTag.leaf, m) = none :=
  ldec_none_of_tag jV2StageTag _ fx_sep domain hs hL _ (Or.inr (Or.inl rfl))

/-- **Failure control**: a link at the run key IS decoded (the key condition is load-bearing). -/
theorem fx_ldec_link (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ 256) (d : Dig) (it : ItB 256) :
    (chainEncB (some jV2StageTranscript) domain hs 256 hL).ldec
      ((chainEncB (some jV2StageTranscript) domain hs 256 hL).link d it) ≠ none := by
  rw [(chainEncB (some jV2StageTranscript) domain hs 256 hL).ldec_link]
  exact Option.some_ne_none _

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := ZK60.HonestShield.KeySep jV2StageTag (some jV2StageTranscript)
  honestAccepts _ := (∀ (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
      (hL : (startMsg domain).length ≤ 256) (m : {l : List UInt8 // l.length ≤ 256}),
      (chainEncB (some jV2StageTranscript) domain hs 256 hL).ldec (jV2StageTag.leaf, m) = none)
    ∧ ∀ (domain : List UInt8) (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ 256)
      (d : Dig) (it : ItB 256),
      (chainEncB (some jV2StageTranscript) domain hs 256 hL).ldec
        ((chainEncB (some jV2StageTranscript) domain hs 256 hL).link d it) ≠ none

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), fx_sep, fx_ldec_leaf, fx_ldec_link⟩

end Fix

end ZK60.Lib.SegmentRun.JRunSoundClosure.KeyDecS
