/-
Profile J v2 (D109), the reduction lane, NoTraceC part 5: **no query of S's decoders is 47 bytes long**, so none
decodes as a squeeze (`NoTrG.noSq_of_len`), and the decoders keep every frame at `NoTrG.NTq`.

The decoders ask only Merkle queries: the salted leaf `H(tag.leaf; salt ‖ columns)` with `32 + 8·rows` bytes (the
payload read `rows` field words before the salt, `rdManyFp_len`) and the node `H(tag.node; left ‖ right)` with `64`
bytes. Neither is `47`.

* `NL` (a query whose message is not `47` bytes), `hq_nl`, `rdManyFp_len`;
* the frontier by queries at S's leaf `lrV2OC`: `payloadLeafOC_nl`, `readInitOC_nl`, `readParentsOC_nl`,
  `readLevelOC_nl`, `readLevelsOC_nl`, **`expandOCR_nl`**;
* the readers (generic in the query predicate): `qvJBody_q`, `qvJDecode_q`; at `NL`: `groupReadOCR_nl`,
  **`decInJS_nl`**, `expandOutOCR_nl`, **`decodeOutOC_nl`**, `decodeBlockOC_nl`, **`vDecFrameOC_nl`**;
* at S: **`hdecNT`** (`NoTrS.noTrace_PreOCS`'s `hdec`: S's IN-C decoder `decOS` keeps every frame at `NTq`),
  **`xsS_decodeFrame`**, **`xsS_decodeOut`** (two of `NoTrK.NTX`'s fields at `XsS`).

No premise carries a conclusion. No probability bound; the constant is untouched.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): a 64-byte node query meets `NL`; failure control: a squeeze query
(47 bytes) does not.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.NoTrP
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.KeyDecS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.KeyFrS
import Batteries.Tactic.OpenPrivate
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.NoTrD

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.ProtocolClassify ZK60.J
open ZK60.J.Run (jIncPart JInSeg)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.WireVerify (PublicInstance)
open ZK60.Lib.SegmentRun.JHonest.RetainedFrontier (Columns)
open ZK60.Lib.SegmentRun.JPrivacy.QLBase (hq)
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (lrV2OC)
open ZK60.Lib.SegmentRun.JPrivacy.QLFront (payloadLeafOC readInitOC readParentsOC readLevelOC readLevelsOC expandOCR)
open ZK60.Lib.SegmentRun.JPrivacy.QLVDec (RdOC qvBnd qvLift qvRestore outReadOC expandOutOCR decodeOutOC qvJBody
  qvJDecode decodeBlockOC)
open ZK60.Lib.SegmentRun.JPrivacy.QLVerify (vDecFrameOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.KeysQ (AllQ allQ_bind allQ_mono exB_keysQ rdRestoreOC_keysQ
  jDecInOC_keysQ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.KeyFrS (qvBnd_keysQ qvRestore_keysQ outReadOC_keysQ decJOutOC_keysQ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.DecIO (exB)
open ZK60.Lib.SegmentRun.JRunSoundClosure.InNdSJ (groupReadOCR decInJS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (viDS pDS decOS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.XsS (XsS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.NoTrG
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open private Records Nodes nativeDig from ZK60Formal.Lib.SegmentRun.JHonest.RetainedFrontier

/-! ## 1. Lengths -/

section Len

variable {L : ℕ}

/-- A query whose message is not `47` bytes long. -/
def NL (q : QB L) : Prop := q.2.1.length ≠ 47

theorem noSq_of_nl {q : QB L} (h : NL q) : NoSq q := noSq_of_len h

theorem hq_nl (k : Option Dig) (m : List UInt8) (h : m.length ≠ 47) : AllQ (NL (L := L)) (hq (L := L) ⟨k, m⟩) := by
  unfold hq ZK60.Lib.SegmentRun.JHonest.RetainedFrontierOC.liftHashOC
  split
  · exact ⟨h, fun _ => trivial⟩
  · trivial

/-- **A successful read of `n` field words consumes `8·n` bytes.** -/
theorem rdManyFp_len : ∀ (n : ℕ) (bs : List UInt8) (xs : List Fp) (rest : List UInt8),
    rdMany rdFp n bs = .ok (xs, rest) → bs.length = 8 * n + rest.length
  | 0, bs, xs, rest, h => by
    obtain ⟨-, rfl⟩ := Rd.ret_ok h
    simp
  | n + 1, bs, xs, rest, h => by
    obtain ⟨a, mid, h1, h2⟩ := Rd.bnd_ok h
    obtain ⟨ys, ending, h3, h4⟩ := Rd.bnd_ok h2
    obtain ⟨-, rfl⟩ := Rd.ret_ok h4
    obtain ⟨hb, -⟩ := rdFp_ok h1
    have h8 : a.toBytes.length = 8 := le64_length _
    rw [hb, List.length_append, h8, rdManyFp_len n mid ys rest h3]
    ring

end Len

/-! ## 2. The frontier by queries at S's leaf -/

section Front

variable {L : ℕ}

theorem payloadLeafOC_nl (tag : MTag) (D : Columns) (payload : List UInt8) :
    AllQ (NL (L := L)) (payloadLeafOC (lrV2OC (L := L)) tag D payload) := by
  unfold payloadLeafOC
  rcases h1 : rdMany rdFp D.rows payload with e | ⟨xs, rest⟩
  · trivial
  · dsimp only
    rcases h2 : nativeDig rest with e | ⟨salt, ending⟩
    · trivial
    · dsimp only
      split
      · have hp := rdManyFp_len D.rows payload xs rest h1
        refine allQ_bind (hq_nl _ _ ?_) fun _ => trivial
        rw [List.length_append, NoTrP.digLenN, List.length_take]
        omega
      · trivial

theorem readInitOC_nl (tag : MTag) (D : Columns) :
    ∀ (sel : List ℕ) (acc : Records × Nodes × List UInt8),
      AllQ (NL (L := L)) (readInitOC (lrV2OC (L := L)) tag D sel acc)
  | [], _ => trivial
  | i :: is, acc => by
    unfold readInitOC
    split
    · trivial
    · refine allQ_bind (payloadLeafOC_nl tag D _) fun r => ?_
      split
      · trivial
      · exact readInitOC_nl tag D is _

theorem readParentsOC_nl (tag : MTag) (level : ℕ) :
    ∀ (parents : List ℕ) (tree : Nodes), AllQ (NL (L := L)) (readParentsOC (L := L) tag level parents tree)
  | [], _ => trivial
  | i :: is, tree => by
    unfold readParentsOC
    split
    · trivial
    · split
      · trivial
      · exact allQ_bind (hq_nl _ _ (by rw [List.length_append, NoTrP.digLenN, NoTrP.digLenN]; decide))
          fun _ => readParentsOC_nl tag level is _

theorem readLevelOC_nl (tag : MTag) (lvl : ℕ) (acc : List ℕ × Nodes × List UInt8) :
    AllQ (NL (L := L)) (readLevelOC (L := L) tag lvl acc) := by
  unfold readLevelOC
  split
  · trivial
  · exact allQ_bind (readParentsOC_nl tag lvl _ _) fun r => by split <;> trivial

theorem readLevelsOC_nl (tag : MTag) :
    ∀ (lvls : List ℕ) (acc : List ℕ × Nodes × List UInt8), AllQ (NL (L := L)) (readLevelsOC (L := L) tag lvls acc)
  | [], _ => trivial
  | lvl :: lvls, acc => by
    unfold readLevelsOC
    exact allQ_bind (readLevelOC_nl tag lvl acc) fun r => by
      split
      · trivial
      · exact readLevelsOC_nl tag lvls _

/-- **S's retained frontier expansion asks no `47`-byte query.** -/
theorem expandOCR_nl (tag : MTag) (D : Columns) (root : Dig) (wire : List UInt8) :
    AllQ (NL (L := L)) (expandOCR (lrV2OC (L := L)) tag D root wire) := by
  unfold expandOCR
  split
  · trivial
  · split
    · trivial
    · refine allQ_bind (readInitOC_nl tag D _ _) fun r => ?_
      split
      · trivial
      · refine allQ_bind (readLevelsOC_nl tag _ _) fun r2 => ?_
        split <;> trivial

end Front

/-! ## 3. The decoders -/

section Dec

variable {L : ℕ} {α : Type} {p : QB L → Prop}

theorem qvLift_q {γ : Type} (r : Rd γ) (bs : List UInt8) : AllQ p (qvLift (L := L) r bs) := trivial

theorem qvJBody_q (g : Geom) (total index : ℕ) (bindg start : Dig) (mLimit : Except String ℕ)
    (eOC : Dig → List UInt8 → OC (QB L) Dig (Except String (List UInt8))) (maxTower : ℕ)
    (hE : ∀ m w, AllQ p (eOC m w)) (bs : List UInt8) :
    AllQ p (qvJBody g total index bindg start mLimit eOC maxTower bs) := by
  unfold qvJBody
  exact qvBnd_keysQ (qvLift_q _) (fun _ _ => qvBnd_keysQ (qvLift_q _) (fun _ _ => qvBnd_keysQ (qvLift_q _)
    (fun _ _ => qvBnd_keysQ (qvLift_q _) (fun m _ => qvBnd_keysQ (qvLift_q _) (fun _ _ => qvBnd_keysQ
    (qvBnd_keysQ (qvRestore_keysQ _ _ _ (hE m)) (fun _ _ => qvLift_q _ _))
    (fun _ _ => qvBnd_keysQ (qvLift_q _) (fun _ _ => qvLift_q _ _) _) _) _) _) _) _) bs

theorem qvJDecode_q (g : Geom) (limit : Except String ℕ) (total index : ℕ) (bindg start : Dig)
    (mLimit : Except String ℕ) (eOC : Dig → List UInt8 → OC (QB L) Dig (Except String (List UInt8)))
    (maxTower : ℕ) (hE : ∀ m w, AllQ p (eOC m w)) (bytes : List UInt8) :
    AllQ p (qvJDecode g limit total index bindg start mLimit eOC maxTower bytes) := by
  unfold qvJDecode
  rcases limit with e | lim
  · trivial
  · dsimp only
    split
    · trivial
    · exact allQ_bind (qvJBody_q g total index bindg start mLimit eOC maxTower hE bytes) fun _ => trivial

theorem groupReadOCR_nl (tag : MTag) (g : StageGeom) (i : ℕ) (key raw : List UInt8) :
    AllQ (NL (L := L)) (groupReadOCR (lrV2OC (L := L)) tag g i key raw) := by
  unfold groupReadOCR
  exact exB_keysQ _ _ fun d => exB_keysQ _ _ fun root =>
    rdRestoreOC_keysQ _ _ _ (fun w => expandOCR_nl tag d.columns root w) raw

/-- **S's leaf-rule IN-C decoder asks no `47`-byte query.** -/
theorem decInJS_nl (Vi : IncV) (pt : RtPart) (tag : MTag) (g : StageGeom) (incoming : Dig) (bytes : List UInt8)
    (binding start : Dig) : AllQ (NL (L := L)) (decInJS (lrV2OC (L := L)) Vi pt tag g incoming bytes binding start) := by
  unfold decInJS
  exact jDecInOC_keysQ Vi pt g _ _ _ _ _ (fun i k r => groupReadOCR_nl tag g i k r) incoming bytes binding start

theorem expandOutOCR_nl (tag : MTag) (g : StageGeom) (i : ℕ) (key compact : List UInt8) :
    AllQ (NL (L := L)) (expandOutOCR (lrV2OC (L := L)) tag g i key compact) := by
  unfold expandOutOCR
  split
  · trivial
  · split
    · trivial
    · exact expandOCR_nl tag _ _ compact

/-- **S's leaf-rule OUT-C decoder asks no `47`-byte query.** -/
theorem decodeOutOC_nl (tag : MTag) (g : StageGeom) (J : ZK60.B6b.TowerExec.JointGeo) (bytes : List UInt8)
    (binding start : Dig) : AllQ (NL (L := L)) (decodeOutOC (lrV2OC (L := L)) tag g J bytes binding start) := by
  unfold decodeOutOC
  exact allQ_bind (decJOutOC_keysQ _ _ _ _ _ _ _
    (fun i k r => outReadOC_keysQ g _ (fun i k w => expandOutOCR_nl tag g i k w) i k r) _ _ _ bytes)
    fun _ => trivial

theorem decodeBlockOC_nl (tag : MTag) (g : Geom) (rev2 : Bool) (k : Fin blocks) (binding start : Dig)
    (bytes : List UInt8) : AllQ (NL (L := L)) (decodeBlockOC (lrV2OC (L := L)) tag g rev2 k binding start bytes) := by
  unfold decodeBlockOC
  exact qvJDecode_q _ _ _ _ _ _ _ _ _ (fun m w => expandOCR_nl tag _ m w) bytes

/-- **S's block-frame decoder asks no `47`-byte query.** -/
theorem vDecFrameOC_nl {PB : Type} (V : PublicInstance PB) (Pb : ℕ → BlockParams) (k : ℕ) (bytes : List UInt8)
    (binding start : Dig) : AllQ (NL (L := L)) (vDecFrameOC (lrV2OC (L := L)) V Pb k bytes binding start) := by
  unfold vDecFrameOC
  split_ifs
  · exact allQ_bind (decodeBlockOC_nl _ _ _ _ binding start bytes) fun _ => trivial
  · trivial
  · trivial

end Dec

/-! ## 4. At S -/

section AtS

variable {Hdr PB Θ : Type} (Lq : ℕ) {R : ClassifyRunPublicP shieldS0} (cfg : JDeployedConfigS Hdr PB Θ R)

/-- A computation asking no `47`-byte query keeps every append-monotone frame at `NTq`. -/
theorem trpN_of_nl (kJ : Dig) {β : Type} {x : OC (QB Lq) Dig β} (hx : AllQ (NL (L := Lq)) x) {F : Lg Lq → Prop}
    (hF : AppM F) : TrpN kJ F x (fun lg _ => F lg) :=
  trpN_allQ hF x (allQ_mono (fun _ h => noSq_of_nl h) hx)

/-- **`hdec` AT S** (`NoTrS.noTrace_PreOCS`'s input): S's IN-C decoder keeps every frame at `NTq`. -/
theorem hdecNT (kJ : Dig) :
    ∀ s F, AppM F → ∀ raw st p, TrpN kJ F (decOS Lq cfg s raw st p) (fun lg _ => F lg) :=
  fun _ _ hF _ _ _ => trpN_of_nl Lq kJ (decInJS_nl _ _ _ _ _ _ _ _) hF

/-- **NTX's `decodeFrame` AT `XsS`.** -/
theorem xsS_decodeFrame (kJ : Dig) (s : ClsStmt Hdr) :
    ∀ F, AppM F → ∀ k b d s', TrpN kJ F ((XsS Lq cfg s).decodeFrame k b d s') (fun lg _ => F lg) :=
  fun _ hF _ _ _ _ => trpN_of_nl Lq kJ (vDecFrameOC_nl _ _ _ _ _ _) hF

/-- **NTX's `decodeOut` AT `XsS`.** -/
theorem xsS_decodeOut (kJ : Dig) (s : ClsStmt Hdr) :
    ∀ F, AppM F → ∀ b d s', TrpN kJ F ((XsS Lq cfg s).decodeOut b d s') (fun lg _ => F lg) :=
  fun _ hF _ _ _ => by
    refine trpN_of_nl Lq kJ ?_ hF
    exact allQ_bind (decodeOutOC_nl _ _ _ _ _ _) fun _ => trivial

end AtS

/-! ## 5. Non-vacuity -/

section NonVac

/-- The fixture: a node query (64 bytes) at `L = 64`. -/
def fxNode : QB 64 := (none, ⟨zeroDig.toList ++ zeroDig.toList, by rw [List.length_append, NoTrP.digLenN]⟩)

theorem fx_nl : NL fxNode := by
  show (zeroDig.toList ++ zeroDig.toList).length ≠ 47
  rw [List.length_append, NoTrP.digLenN]
  decide

theorem fx_nl_fail : ¬ NL fxSqN := fun h => h (sqMsg_len zeroDig 0)

/-- Honest: the node query meets `NL`; control: the squeeze query does not. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := True
  honestAccepts _ := NL fxNode ∧ ¬ NL fxSqN

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := ⟨(), trivial, fx_nl, fx_nl_fail⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.NoTrD
