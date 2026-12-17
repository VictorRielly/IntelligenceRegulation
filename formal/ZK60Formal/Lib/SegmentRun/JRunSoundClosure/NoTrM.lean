/-
Profile J v2 (D109), the reduction lane, NoTraceC part 6: **the block mask check at any per-query predicate**, and its
two instances at S: NoTraceC's `NTq` (`NoTrK.NTX`'s `maskVerify` field at `XsS`) and the census key clause (no query
and no output transcript at the joint key).

The mask check (`QLMaskV.maskVerifyOC` at S's leaf `lrV2OC`) asks transcript squeezes and absorbs from its input
transcript, then Merkle queries (a salted column leaf, `32 + 8·|col|` bytes, and path nodes, `64` bytes) under the
tag's leaf and node keys. So it suffices that the transcript steps meet `NoTrW.TrStep` and that every non-`47`-byte
query under a key of the tag meets the predicate (`MerkOK`).

* `MQ tag` (not `47` bytes, a key of `tag`), `jcHOC_mq`, `colBytes_len`, `jcFoldPathOC_mq`, **`mColsOC_mq`**;
* generic transcript primitives: `jcSqOC_trpG`, `jcChVecOC_trpG`, `jcIdxLoopOC_trpG`, `jcChIdxOC_trpG`, `jcAbOC_trpG`;
* **`maskVerifyOC_trpG`**, `maskFieldOC_trpG`, **`xsS_maskVerifyG`** (the `maskVerify` component of `XsS` at any
  `N`, `TI` with `TrStep N TI (OpOK Lq)` and `MerkOK N cfg.P₀.stageTag`);
* the `NTq` instance: `merkOK_ntq`, **`xsS_maskVerify`** (`NTX`'s field, 10 of 14 at `XsS`);
* the key instance: `NK kJ` (`y.1 ≠ some kJ`), `TK kJ` (`t.key ≠ some kJ`), **`trStep_key`**, `merkOK_key`,
  **`xsS_maskVerifyK`**.

No premise carries a conclusion. No probability bound; the constant is untouched.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): a 64-byte node query at the stage tag's node key meets `MQ`; failure
control: the same bytes at the run key do not (the key clause is load-bearing).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.NoTrD
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.NoTrW
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.NoTrJk
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.NoTrM

open ZK60 ZK60.Exec ZK60.ProtocolClassify ZK60.J
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SlotRep (jcSqOC jcChVecOC jcAbOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermPrim (jcChIdxOC jcIdxLoopOC jcFoldPathOC jcHOC)
open ZK60.Lib.SegmentRun.JPrivacy.QLBase (hq)
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (colLeafOC lrV2OC)
open ZK60.Lib.SegmentRun.JPrivacy.QLMaskV (mColsOC maskVerifyOC maskFieldOC)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.KeysQ (AllQ allQ_bind TagK)
open ZK60.Lib.SegmentRun.JRunSoundClosure.XsS (XsS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.NoTrG
open ZK60.Lib.SegmentRun.JRunSoundClosure.NoTrW

/-! ## 1. The Merkle part -/

section Merk

variable {L : ℕ}

/-- A query that is not `47` bytes long, under a key of `tag`. -/
def MQ (tag : MTag) (q : QB L) : Prop := q.2.1.length ≠ 47 ∧ TagK tag q.1

/-- **The Merkle kit**: every non-`47`-byte query under a key of `tag` meets `N` at every log. -/
def MerkOK (N : Lg L → QB L → Prop) (tag : MTag) : Prop := ∀ lg (q : QB L), MQ tag q → N lg q

theorem jcHOC_mq (tag : MTag) (k : Option Dig) (m : List UInt8) (hk : TagK tag k) (h : m.length ≠ 47) :
    AllQ (MQ (L := L) tag) (jcHOC (L := L) ⟨k, m⟩) := by
  unfold jcHOC
  split
  · exact ⟨⟨h, hk⟩, fun _ => trivial⟩
  · trivial

theorem colBytes_len : ∀ col : List Fp, (colBytes col).length = 8 * col.length
  | [] => rfl
  | a :: l => by
    have h1 : (colBytes (a :: l)) = a.toBytes ++ colBytes l := by
      unfold colBytes
      rw [List.flatMap_cons]
    have h8 : a.toBytes.length = 8 := le64_length _
    rw [h1, List.length_append, h8, colBytes_len l, List.length_cons]
    ring

theorem jcFoldPathOC_mq (tag : MTag) :
    ∀ (cur : Dig) (idx : ℕ) (path : List Dig), AllQ (MQ (L := L) tag) (jcFoldPathOC (L := L) tag cur idx path)
  | _, _, [] => trivial
  | cur, idx, sib :: rest => by
    unfold jcFoldPathOC
    refine allQ_bind ?_ fun d => jcFoldPathOC_mq tag d _ rest
    split
    · exact jcHOC_mq tag _ _ (Or.inr (Or.inr rfl)) (by rw [List.length_append, NoTrP.digLenN, NoTrP.digLenN]; decide)
    · exact jcHOC_mq tag _ _ (Or.inr (Or.inr rfl)) (by rw [List.length_append, NoTrP.digLenN, NoTrP.digLenN]; decide)

theorem colLeafOC_mq (tag : MTag) (col : List Fp) (salt : Dig) :
    AllQ (MQ (L := L) tag) (colLeafOC (lrV2OC (L := L)) tag col salt) := by
  show AllQ (MQ (L := L) tag) (hq (L := L) ⟨tag.leaf, salt.toList ++ colBytes col⟩)
  unfold hq ZK60.Lib.SegmentRun.JHonest.RetainedFrontierOC.liftHashOC
  split
  · refine ⟨⟨?_, Or.inr (Or.inl rfl)⟩, fun _ => trivial⟩
    show (salt.toList ++ colBytes col).length ≠ 47
    rw [List.length_append, NoTrP.digLenN, colBytes_len]
    omega
  · trivial

/-- **The mask check's column openings ask only non-`47`-byte queries under the tag's keys.** -/
theorem mColsOC_mq (tag : MTag) (ω512 ω4096 : Fp) (root : Dig) (S : ℕ) (ws : List (List Fp2)) (q prox rs : List Fp2) :
    ∀ (cs : List OCol) (wjs : List ℕ),
      AllQ (MQ (L := L) tag) (mColsOC (lrV2OC (L := L)) tag ω512 ω4096 root S ws q prox rs cs wjs)
  | [], _ => by rw [mColsOC]; trivial
  | _ :: _, [] => by rw [mColsOC]; trivial
  | (j, col, salt, path) :: cs, wj :: wjs => by
    rw [mColsOC]
    split_ifs <;> first
      | trivial
      | exact allQ_bind (colLeafOC_mq tag col salt) fun lf => allQ_bind (jcFoldPathOC_mq tag lf j path) fun r => by
          split_ifs <;> first | trivial | exact mColsOC_mq tag ω512 ω4096 root S ws q prox rs cs wjs

end Merk

/-! ## 2. Transcript primitives at any predicate -/

section Prim

variable {L : ℕ} {N : Lg L → QB L → Prop} {TI : Lg L → Tr → Prop} {Ok : Op → Prop}
  (hS : TrStep N TI Ok) (h47 : 47 ≤ L) {F : Lg L → Prop} (hF : AppM F)
include hS h47 hF

theorem jcSqOC_trpG (t : Tr) :
    TrpG N (fun lg => F lg ∧ TI lg t) (jcSqOC (L := L) t) (fun lg r => F lg ∧ TI lg r.2) := by
  have hfit : (squeezeMsg t.state t.counter).length ≤ L := by rw [sqMsg_len]; exact h47
  unfold jcSqOC
  rw [dif_pos hfit]
  refine trpG_ask _ _ (fun lg h => hS.sqQ lg t hfit h.2) fun o => trpG_ret _ ?_
  rintro lg ⟨lg0, ⟨hF0, ht0⟩, rfl⟩
  exact ⟨hF _ _ hF0, hS.sqN lg0 t hfit o ht0⟩

theorem jcChVecOC_trpG : ∀ (n : ℕ) (t : Tr),
    TrpG N (fun lg => F lg ∧ TI lg t) (jcChVecOC (L := L) t n) (fun lg r => F lg ∧ TI lg r.2)
  | 0, t => trpG_ret _ (fun _ h => h)
  | n + 1, t => by
    unfold jcChVecOC
    refine trpG_bind (jcSqOC_trpG hS h47 hF t) fun r => trpG_bind (jcChVecOC_trpG n r.2) fun rs => ?_
    exact trpG_ret _ (fun _ h => h)

theorem jcIdxLoopOC_trpG (bound : ℕ) : ∀ (fuel : ℕ) (t : Tr) (rem : ℕ) (acc : List ℕ),
    TrpG N (fun lg => F lg ∧ TI lg t) (jcIdxLoopOC (L := L) bound fuel t rem acc) (fun lg r => F lg ∧ TI lg r.2)
  | 0, t, _, _ => trpG_ret _ (fun _ h => h)
  | fuel + 1, t, rem, acc => by
    rw [jcIdxLoopOC]
    split_ifs <;> first
      | exact trpG_ret _ (fun _ h => h)
      | exact trpG_bind (jcSqOC_trpG hS h47 hF t) fun r => trpG_ret _ (fun _ h => h)
      | exact trpG_bind (jcSqOC_trpG hS h47 hF t) fun r => jcIdxLoopOC_trpG bound fuel r.2 _ _

theorem jcChIdxOC_trpG (t : Tr) (n bound : ℕ) :
    TrpG N (fun lg => F lg ∧ TI lg t) (jcChIdxOC (L := L) t n bound)
      (fun lg o => F lg ∧ ∀ v, o = some v → TI lg v.2) := by
  unfold jcChIdxOC
  split_ifs
  · refine trpG_bind (jcIdxLoopOC_trpG hS h47 hF bound n t n []) fun r => trpG_ret _ ?_
    intro lg h
    exact ⟨h.1, fun v hv => by cases hv; exact h.2⟩
  · exact trpG_ret _ (fun lg h => ⟨h.1, fun v hv => by cases hv⟩)

theorem jcAbOC_trpG (t : Tr) (l x : List UInt8) (hok : Ok (.absorb l x)) :
    TrpG N (fun lg => F lg ∧ TI lg t) (jcAbOC (L := L) t l x) (fun lg t' => F lg ∧ TI lg t') := by
  unfold jcAbOC
  refine trpG_mono (jOpsOC_trpG hS h47 hF [.absorb l x] t ?_) (fun _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩)
  intro op hop
  simp only [List.mem_singleton] at hop
  subst hop
  exact hok

end Prim

/-! ## 3. The mask check -/

section Mask

variable {L : ℕ} {N : Lg L → QB L → Prop} {TI : Lg L → Tr → Prop}

theorem opOK_maskQ (hL20 : 2 ^ 20 ≤ L) (v : List Fp2) (hv : v.length = 2 * mMsg) :
    OpOK L (.absorb maskQLabel (v.flatMap Fp2.toBytes)) :=
  NoTrP.opOK_abs _ _ (by decide) (by rw [ZK60.Exec.Link.flatMap_toBytes_len, hv]; simp [maskQLabel, mMsg]; omega)

theorem opOK_maskProx (hL20 : 2 ^ 20 ≤ L) (v : List Fp2) (hv : v.length = 2 * mMsg) :
    OpOK L (.absorb maskProxLabel (v.flatMap Fp2.toBytes)) :=
  NoTrP.opOK_abs _ _ (by decide) (by rw [ZK60.Exec.Link.flatMap_toBytes_len, hv]; simp [maskProxLabel, mMsg]; omega)

/-- **THE MASK CHECK AT ANY PREDICATE**: from a transcript meeting `TI`, its queries meet `N` and an accepted check's
output transcript meets `TI`. -/
theorem maskVerifyOC_trpG (hS : TrStep N TI (OpOK L)) (h47 : 47 ≤ L) (hL20 : 2 ^ 20 ≤ L) (tag : MTag)
    (hM : MerkOK N tag) {F : Lg L → Prop} (hF : AppM F) (ω512 ω4096 : Fp) (root : Dig) (S : ℕ)
    (fs : List MaskFunctional) (op : MaskOpening) (t : Tr) :
    TrpG N (fun lg => F lg ∧ TI lg t) (maskVerifyOC (lrV2OC (L := L)) tag ω512 ω4096 root S fs op t)
      (fun lg e => F lg ∧ ∀ t', e = .ok t' → TI lg t') := by
  unfold maskVerifyOC
  refine trpG_bind (jcSqOC_trpG hS h47 hF t) fun r0 => ?_
  by_cases h1 : op.q.length ≠ 2 * mMsg
  · rw [if_pos h1]
    exact trpG_ret _ (fun lg h => ⟨h.1, fun _ he => by cases he⟩)
  rw [if_neg h1]
  by_cases h2 : ((op.q.getD 0 Fp2.zero).add (op.q.getD mMsg Fp2.zero)).mulBase (Fp.new (UInt64.ofNat mMsg))
      ≠ (combinedWeights S fs (challengeFp2Of r0.1)).2
  · rw [if_pos h2]
    exact trpG_ret _ (fun lg h => ⟨h.1, fun _ he => by cases he⟩)
  rw [if_neg h2]
  · have hq : op.q.length = 2 * mMsg := not_not.mp h1
    refine trpG_bind (jcAbOC_trpG hS h47 hF r0.2 _ _ (opOK_maskQ hL20 op.q hq)) fun t1 => ?_
    refine trpG_bind (jcChVecOC_trpG hS h47 hF _ t1) fun r1 => ?_
    by_cases h3 : op.prox.length ≠ 2 * mMsg
    · rw [if_pos h3]
      exact trpG_ret _ (fun lg h => ⟨h.1, fun _ he => by cases he⟩)
    rw [if_neg h3]
    · have hp : op.prox.length = 2 * mMsg := not_not.mp h3
      refine trpG_bind (jcAbOC_trpG hS h47 hF r1.2 _ _ (opOK_maskProx hL20 op.prox hp)) fun t2 => ?_
      refine trpG_bind (jcChIdxOC_trpG hS h47 hF t2 mQ mDom) fun ci => ?_
      rcases ci with _ | ⟨idx, t5⟩
      · exact trpG_ret _ (fun lg h => ⟨h.1, fun _ he => by cases he⟩)
      · refine trpG_mono (Pre := fun lg => F lg ∧ TI lg t5) ?_ (fun lg h => ⟨h.1, h.2 _ rfl⟩) (fun _ _ h => h)
        dsimp only
        split_ifs with h4
        · exact trpG_ret _ (fun lg h => ⟨h.1, fun _ he => by cases he⟩)
        · have hFI : AppM (fun lg => F lg ∧ TI lg t5) := fun lg l' h => ⟨hF lg l' h.1, hS.mono lg l' t5 h.2⟩
          refine trpG_bind (trpG_allQ (Qp := MQ tag) (fun lg q hq => hM lg q hq) hFI _ (mColsOC_mq tag _ _ _ _ _ _ _ _
            _ _)) fun e => trpG_ret _ ?_
          intro lg h
          refine ⟨h.1, fun t' he => ?_⟩
          rcases e with _ | e
          · simp only [Except.ok.injEq] at he
            subst he
            exact h.2
          · cases he

theorem maskFieldOC_trpG (hS : TrStep N TI (OpOK L)) (h47 : 47 ≤ L) (hL20 : 2 ^ 20 ≤ L) (tag : MTag)
    (hM : MerkOK N tag) {F : Lg L → Prop} (hF : AppM F) (S : ℕ) (root : Dig) (fs : List Block.MaskFunctional)
    (mo : Block.MaskOpening) (t : Tr) :
    TrpG N (fun lg => F lg ∧ TI lg t) (maskFieldOC (lrV2OC (L := L)) tag S root fs mo t)
      (fun lg e => F lg ∧ ∀ t', e = .ok t' → TI lg t') := by
  unfold maskFieldOC
  refine trpG_bind (maskVerifyOC_trpG hS h47 hL20 tag hM hF _ _ root S _ _ t) fun e => trpG_ret _ ?_
  intro lg h
  exact ⟨h.1, fun t' he => h.2 t' ((mapErr_ok _ e t').mp he)⟩

end Mask

/-! ## 4. At S -/

section AtS

variable {Hdr PB Θ : Type} (Lq : ℕ) {R : ClassifyRunPublicP shieldS0} (cfg : JDeployedConfigS Hdr PB Θ R)
  {N : Lg Lq → QB Lq → Prop} {TI : Lg Lq → Tr → Prop}

/-- **`XsS`'s `maskVerify` at any predicate.** -/
theorem xsS_maskVerifyG (hS : TrStep N TI (OpOK Lq)) (h47 : 47 ≤ Lq) (hL20 : 2 ^ 20 ≤ Lq)
    (hM : MerkOK N cfg.P₀.stageTag) (s : ClsStmt Hdr) :
    ∀ F, AppM F → ∀ k fr acc t, TrpG N (fun lg => F lg ∧ TI lg t) ((XsS Lq cfg s).maskVerify k fr acc t)
      (fun lg o => F lg ∧ ∀ t', o = some t' → TI lg t') := by
  intro F hF k fr acc t
  show TrpG N _ (if _ then _ else _) _
  split_ifs
  · refine trpG_bind (maskFieldOC_trpG hS h47 hL20 _ hM hF _ _ _ _ t) fun x => trpG_ret _ ?_
    intro lg h
    refine ⟨h.1, fun t' he => h.2 t' ?_⟩
    rcases x with _ | x
    · cases he
    · cases he
      rfl
  · exact trpG_ret _ (fun lg h => ⟨h.1, fun _ he => by cases he⟩)

/-- The Merkle kit at `NTq`: a non-`47`-byte query decodes as no squeeze. -/
theorem merkOK_ntq (kJ : Dig) (tag : MTag) : MerkOK (L := Lq) (NTq kJ) tag :=
  fun lg _ hq => ntq_of_noSq kJ lg (noSq_of_len hq.1)

/-- **NTX's `maskVerify` AT `XsS`** (NoTraceC). -/
theorem xsS_maskVerify (hL64 : Lq < 2 ^ 64) (hL20 : 2 ^ 20 ≤ Lq) (kJ : Dig) (s : ClsStmt Hdr) :
    ∀ F, AppM F → ∀ k fr acc t, TrpN kJ (fun lg => F lg ∧ TrOK kJ lg t) ((XsS Lq cfg s).maskVerify k fr acc t)
      (fun lg o => F lg ∧ ∀ t', o = some t' → TrOK kJ lg t') :=
  xsS_maskVerifyG Lq cfg (trStep_ntq kJ hL64 (by omega)) (by omega) hL20 (merkOK_ntq Lq kJ _) s

/-- The census key predicate: the query is not at `some kJ`. -/
def NK {L : ℕ} (kJ : Dig) (_ : Lg L) (y : QB L) : Prop := y.1 ≠ some kJ

/-- The census key invariant: the transcript is not keyed `some kJ`. -/
def TK {L : ℕ} (kJ : Dig) (_ : Lg L) (t : Tr) : Prop := t.key ≠ some kJ

/-- **The key clause's transcript step**: every transcript step asks at the transcript's key and keeps it. -/
theorem trStep_key (kJ : Dig) : TrStep (L := Lq) (NK kJ) (TK kJ) (OpOK Lq) where
  mono _ _ _ h := h
  fit _ h := h.1
  absQ _ _ _ _ _ _ h := h
  absN _ _ _ _ _ _ _ h := h
  sqQ _ _ _ h := h
  sqN _ _ _ _ h := h

/-- The Merkle kit at the key clause: the stage tag's keys are not the joint key. -/
theorem merkOK_key : MerkOK (L := Lq) (NK cfg.P₀.jointKey) cfg.P₀.stageTag :=
  fun _ q hq => NoTrJk.tagK_ne_joint cfg q.1 hq.2

/-- **`XsS`'s `maskVerify` AT THE KEY CLAUSE.** -/
theorem xsS_maskVerifyK (hL20 : 2 ^ 20 ≤ Lq) (s : ClsStmt Hdr) :
    ∀ F, AppM F → ∀ k fr acc t, TrpG (NK cfg.P₀.jointKey) (fun lg => F lg ∧ TK cfg.P₀.jointKey lg t)
      ((XsS Lq cfg s).maskVerify k fr acc t) (fun lg o => F lg ∧ ∀ t', o = some t' → TK cfg.P₀.jointKey lg t') :=
  xsS_maskVerifyG Lq cfg (trStep_key Lq cfg.P₀.jointKey) (by omega) hL20 (merkOK_key Lq cfg) s

end AtS

/-! ## 5. Non-vacuity -/

section NonVac

open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2Keys (jV2StageTag jV2StageTranscript)

/-- A node query of the stage tag at `L = 64`. -/
def fxNodeM : QB 64 := (jV2StageTag.node, ⟨zeroDig.toList ++ zeroDig.toList, by rw [List.length_append, NoTrP.digLenN]⟩)

/-- The same bytes at the run key. -/
def fxRunM : QB 64 := (some jV2StageTranscript, ⟨zeroDig.toList ++ zeroDig.toList,
  by rw [List.length_append, NoTrP.digLenN]⟩)

theorem fx_mq : MQ jV2StageTag fxNodeM :=
  ⟨by show (zeroDig.toList ++ zeroDig.toList).length ≠ 47; rw [List.length_append, NoTrP.digLenN]; decide,
    Or.inr (Or.inr rfl)⟩

theorem fx_mq_fail : ¬ MQ jV2StageTag fxRunM := by
  rintro ⟨-, h⟩
  have hs := (NoTrJk.keySepJ_pins.1)
  have hsep : ZK60.HonestShield.KeySep jV2StageTag (some jV2StageTranscript) := by
    exact ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
  exact NoTrJk.tagK_ne_sep _ _ hsep _ h rfl

/-- Honest: a stage-tag node query meets `MQ`; control: the same bytes at the run key do not. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := True
  honestAccepts _ := MQ jV2StageTag fxNodeM ∧ ¬ MQ jV2StageTag fxRunM

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := ⟨(), trivial, fx_mq, fx_mq_fail⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.NoTrM
