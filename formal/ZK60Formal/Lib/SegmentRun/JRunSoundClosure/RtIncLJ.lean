/-
Profile J v2 (D109) at the salted leaf: **stage IN-C's schedule contract, generic in the leaf rule.**

W16R2's IN-C contract `RtInc` asks its three openings to accept only when L10's `PcsOk` holds and its `M` check to be
`maskField`, both at the v1 leaf. At S the IN-C verifier is `LeafRuleExec.incVAtR lr` (`pcsAtR lr`, `maskFieldR lr`).
This file restates the contract and what the far case reads of it, generic in a `LeafRule`, with the originals'
proofs:

* `M`: `MColOkL`, `MaskOkL`, **`maskVerifyR_ok_iff`**, `w16r2MCheckR_ok_iff`, `maskFieldR_transcript`, `rt_mask_trR`;
* `rt_tailR` (a part's tail at `RtPcsL lr` and `maskFieldR lr`);
* **`RtIncL`** (`RtInc` at `RtPcsL lr` and `maskFieldR lr`); **`rcIncOfL`**, **`rcIncAtR`**: the contract BUILT at
  `incVAtR lr` (no premise beyond the tier's numbers);
* **`jInc_opsR`**: J's IN-C transcript contract (`jInc_ops`) at `RtIncL lr`.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the built contract at `incVAtR lrV2` has W16R2's claim counts
`3, 4, 1, 1` (`rcIncAtR_counts`), at J's tier numbers; control: `rcIncAtR` needs `0 < q`, refuted at `q = 0`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.PcsOkLJ
import ZK60Formal.RunCoverStage
import ZK60Formal.JRunInst
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.RtIncLJ

open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound ZK60.ProtocolClassify ZK60.Exec.StageV
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec
open ZK60.Lib.SegmentRun.JRunSoundClosure.PcsOkLJ
open ZK60.Circuit (gP GF)

/-! ## 1. `M` at a leaf rule -/

section Mask

open Polynomial Finset

variable (lr : LeafRule) (H : HIn → Dig) (tag : MTag)

/-- **One column's checks**, as the code runs them. -/
def MColOkL (ω512 ω4096 : Fp) (root : Dig) (S : ℕ) (ws : List (List Fp2)) (q prox rs : List Fp2) (c : OCol)
    (wj : ℕ) : Prop :=
  c.1 = wj ∧ c.2.1.length = 2 * S + 4 ∧ c.2.2.2.length = 12
    ∧ verifyPath H tag root c.1 (colLeafR lr H tag c.2.1 c.2.2.1) c.2.2.2 = true
    ∧ mProdAcc S c.2.1 (mEnc ω512 ws q prox (cosetPt ω4096 c.1)).1 = (mEnc ω512 ws q prox (cosetPt ω4096 c.1)).2.1
    ∧ mProxAcc S c.2.1 rs = (mEnc ω512 ws q prox (cosetPt ω4096 c.1)).2.2

theorem mColsCheckR_cons (ω512 ω4096 : Fp) (root : Dig) (S : ℕ) (ws : List (List Fp2)) (q prox rs : List Fp2)
    (j : ℕ) (col : List Fp) (salt : Dig) (path : List Dig) (cs : List OCol) (wj : ℕ) (wjs : List ℕ) :
    mColsCheckR lr H tag ω512 ω4096 root S ws q prox rs ((j, col, salt, path) :: cs) (wj :: wjs)
      = if j ≠ wj then some (.colIndex j)
        else if col.length ≠ 2 * S + 4 then some (.colLen j)
        else if path.length ≠ 12 then some (.pathLen j)
        else if verifyPath H tag root j (colLeafR lr H tag col salt) path = false then some (.merkle j)
        else
          let e := mEnc ω512 ws q prox (cosetPt ω4096 j)
          if mProdAcc S col e.1 ≠ e.2.1 then some (.product j)
          else if mProxAcc S col rs ≠ e.2.2 then some (.prox j)
          else mColsCheckR lr H tag ω512 ω4096 root S ws q prox rs cs wjs := rfl

theorem mColsCheckR_none_iff (ω512 ω4096 : Fp) (root : Dig) (S : ℕ) (ws : List (List Fp2)) (q prox rs : List Fp2) :
    ∀ (cs : List OCol) (wjs : List ℕ), cs.length = wjs.length →
      (mColsCheckR lr H tag ω512 ω4096 root S ws q prox rs cs wjs = none
        ↔ ∀ k, k < cs.length →
            MColOkL lr H tag ω512 ω4096 root S ws q prox rs (cs.getD k (0, [], zeroDig, [])) (wjs.getD k 0))
  | [], [], _ => ⟨fun _ k hk => absurd hk (Nat.not_lt_zero _), fun _ => rfl⟩
  | (j, col, salt, path) :: cs, wj :: wjs, h => by
    have ih := mColsCheckR_none_iff ω512 ω4096 root S ws q prox rs cs wjs (by simpa using h)
    rw [mColsCheckR_cons]
    by_cases ha : j = wj
    swap
    · rw [ite_eq_left ha]
      simp only [reduceCtorEq, false_iff, not_forall]
      exact ⟨0, by simp, fun h0 => ha (by simpa [MColOkL] using h0.1)⟩
    rw [ite_eq_right (not_not.mpr ha)]
    by_cases hb : col.length = 2 * S + 4
    swap
    · rw [ite_eq_left hb]
      simp only [reduceCtorEq, false_iff, not_forall]
      exact ⟨0, by simp, fun h0 => hb (by simpa [MColOkL] using h0.2.1)⟩
    rw [ite_eq_right (not_not.mpr hb)]
    by_cases hc : path.length = 12
    swap
    · rw [ite_eq_left hc]
      simp only [reduceCtorEq, false_iff, not_forall]
      exact ⟨0, by simp, fun h0 => hc (by simpa [MColOkL] using h0.2.2.1)⟩
    rw [ite_eq_right (not_not.mpr hc)]
    by_cases hd : verifyPath H tag root j (colLeafR lr H tag col salt) path = true
    swap
    · rw [ite_eq_left (by simpa using hd)]
      simp only [reduceCtorEq, false_iff, not_forall]
      exact ⟨0, by simp, fun h0 => hd (by simpa [MColOkL] using h0.2.2.2.1)⟩
    rw [ite_eq_right (by simp [hd])]
    simp only
    by_cases he : mProdAcc S col (mEnc ω512 ws q prox (cosetPt ω4096 j)).1 = (mEnc ω512 ws q prox (cosetPt ω4096 j)).2.1
    swap
    · rw [ite_eq_left he]
      simp only [reduceCtorEq, false_iff, not_forall]
      exact ⟨0, by simp, fun h0 => he (by simpa [MColOkL] using h0.2.2.2.2.1)⟩
    rw [ite_eq_right (not_not.mpr he)]
    by_cases hf : mProxAcc S col rs = (mEnc ω512 ws q prox (cosetPt ω4096 j)).2.2
    swap
    · rw [ite_eq_left hf]
      simp only [reduceCtorEq, false_iff, not_forall]
      exact ⟨0, by simp, fun h0 => hf (by simpa [MColOkL] using h0.2.2.2.2.2)⟩
    rw [ite_eq_right (not_not.mpr hf), ih]
    constructor
    · intro hall k hk
      rcases k with _ | k
      · simpa [MColOkL] using ⟨ha, hb, hc, hd, he, hf⟩
      · simpa using hall k (by simpa using hk)
    · intro hall k hk
      simpa using hall (k + 1) (by simpa using hk)
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

/-- **Everything `mask_verify_tagged` checks**, given the transcript `t` before the call; `t'` the one after. -/
def MaskOkL (ω512 ω4096 : Fp) (root : Dig) (S : ℕ) (fs : List MaskFunctional) (op : MaskOpening) (t t' : Tr) :
    Prop :=
  op.q.length = 2 * mMsg
    ∧ ((op.q.getD 0 Fp2.zero).add (op.q.getD mMsg Fp2.zero)).mulBase (Fp.new (UInt64.ofNat mMsg))
      = (combinedWeights S fs (t.challengeFp2 H).1).2
    ∧ op.prox.length = 2 * mMsg
    ∧ ∃ idx, ((((t.challengeFp2 H).2.absorbFp2 H maskQLabel op.q).challengeFp2Vec H (2 * S + 2)).2.absorbFp2 H
          maskProxLabel op.prox).challengeIndices H mQ mDom = some (idx, t')
      ∧ op.columns.length = idx.length
      ∧ ∀ k, k < op.columns.length →
          MColOkL lr H tag ω512 ω4096 root S (combinedWeights S fs (t.challengeFp2 H).1).1 op.q op.prox
            (((t.challengeFp2 H).2.absorbFp2 H maskQLabel op.q).challengeFp2Vec H (2 * S + 2)).1
            (op.columns.getD k (0, [], zeroDig, [])) (idx.getD k 0)

/-- **The executable `M` verifier accepts EXACTLY when every check holds**, for every hash function. -/
theorem maskVerifyR_ok_iff (ω512 ω4096 : Fp) (root : Dig) (S : ℕ) (fs : List MaskFunctional) (op : MaskOpening)
    (t t' : Tr) :
    maskVerifyR lr H tag ω512 ω4096 root S fs op t = .ok t' ↔ MaskOkL lr H tag ω512 ω4096 root S fs op t t' := by
  unfold maskVerifyR MaskOkL
  simp only
  by_cases h1 : op.q.length = 2 * mMsg
  swap
  · rw [ite_eq_left h1]
    exact ⟨fun h => absurd h (by simp), fun h => absurd h.1 h1⟩
  rw [ite_eq_right (not_not.mpr h1)]
  by_cases h2 : ((op.q.getD 0 Fp2.zero).add (op.q.getD mMsg Fp2.zero)).mulBase (Fp.new (UInt64.ofNat mMsg))
      = (combinedWeights S fs (t.challengeFp2 H).1).2
  swap
  · rw [ite_eq_left h2]
    exact ⟨fun h => absurd h (by simp), fun h => absurd h.2.1 h2⟩
  rw [ite_eq_right (not_not.mpr h2)]
  by_cases h3 : op.prox.length = 2 * mMsg
  swap
  · rw [ite_eq_left h3]
    exact ⟨fun h => absurd h (by simp), fun h => absurd h.2.2.1 h3⟩
  rw [ite_eq_right (not_not.mpr h3)]
  cases hi : ((((t.challengeFp2 H).2.absorbFp2 H maskQLabel op.q).challengeFp2Vec H (2 * S + 2)).2.absorbFp2 H
      maskProxLabel op.prox).challengeIndices H mQ mDom with
  | none => simp [h1, h3]
  | some it =>
    obtain ⟨idx, t5⟩ := it
    simp only [Option.some.injEq, Prod.mk.injEq]
    by_cases h5 : op.columns.length = idx.length
    swap
    · rw [ite_eq_left h5]
      simp only [reduceCtorEq, false_iff, not_and, not_exists]
      intro _ _ _ idx' hidx h5'
      obtain ⟨rfl, -⟩ := hidx
      exact absurd h5' h5
    rw [ite_eq_right (not_not.mpr h5)]
    have hcc := mColsCheckR_none_iff lr H tag ω512 ω4096 root S (combinedWeights S fs (t.challengeFp2 H).1).1 op.q
      op.prox (((t.challengeFp2 H).2.absorbFp2 H maskQLabel op.q).challengeFp2Vec H (2 * S + 2)).1 op.columns idx h5
    cases hc : mColsCheckR lr H tag ω512 ω4096 root S (combinedWeights S fs (t.challengeFp2 H).1).1 op.q op.prox
        (((t.challengeFp2 H).2.absorbFp2 H maskQLabel op.q).challengeFp2Vec H (2 * S + 2)).1 op.columns idx with
    | some e =>
      simp only [reduceCtorEq, false_iff, not_and, not_exists]
      intro _ _ _ idx' hidx _ hall'
      obtain ⟨rfl, -⟩ := hidx
      have := hcc.mpr hall'
      rw [hc] at this
      exact absurd this (by simp)
    | none =>
      simp only [Except.ok.injEq]
      constructor
      · rintro rfl
        exact ⟨h1, h2, h3, idx, ⟨rfl, rfl⟩, h5, hcc.mp hc⟩
      · rintro ⟨-, -, -, idx', ⟨rfl, rfl⟩, -, -⟩
        rfl

theorem w16r2MCheckR_ok_iff (root : Dig) (S : ℕ) (fs : List MaskFunctional) (op : MaskOpening) (t t' : Tr) :
    w16r2MCheckR lr H tag root S fs op t = .ok t' ↔ MaskOkL lr H tag (rootFp 9) (rootFp 12) root S fs op t t' :=
  maskVerifyR_ok_iff lr H tag (rootFp 9) (rootFp 12) root S fs op t t'

end Mask

section MaskT

variable (lr : LeafRule) (tag : MTag)

/-- **`maskField` moves the transcript exactly as L9's `maskTranscript`**: on acceptance, `maskTranscript` (`θ`, `q`'s
absorb, the `2S + 2` row coefficients, the proximity absorb, the indices, the column-index checks) accepts with the
same transcript. -/
theorem maskFieldR_transcript (S : ℕ) (H : HIn → Dig) (root : Dig) (fs : List Block.MaskFunctional)
    (mo : Block.MaskOpening) (t t' : Tr) (h : maskFieldR lr tag S H root fs mo t = .ok t') :
    ∃ th rs idx, Block.maskTranscript H S mQ mDom mo t = .ok (th, rs, idx, t') := by
  rw [maskFieldR, mapErr_ok, w16r2MCheckR_ok_iff] at h
  obtain ⟨_h1, _h2, _h3, idx, hidx, hlen, hcols⟩ := h
  have hl : mo.columns.length = idx.length := by simpa [toMO] using hlen
  have hany0 := zip_any_of_getD (fun c : OCol => c.1) (0, [], zeroDig, []) ((toMO mo).columns) idx hlen
    (fun k hk => (hcols k hk).1)
  have hany : (mo.columns.zip idx).any (fun ci => decide (ci.1.j ≠ ci.2)) = false := by
    have e : (toMO mo).columns = mo.columns.map toOCol := rfl
    rw [e, List.zip_map_left, List.any_map] at hany0
    exact hany0
  have e2 : ((((t.challengeFp2 H).2.absorbFp2 H Block.labMaskQ mo.q).challengeFp2Vec H (2 * S + 2)).2.absorbFp2 H
      Block.labMaskProx mo.prox).challengeIndices H mQ mDom = some (idx, t') := hidx
  refine ⟨(t.challengeFp2 H).1, (((t.challengeFp2 H).2.absorbFp2 H Block.labMaskQ mo.q).challengeFp2Vec H
    (2 * S + 2)).1, idx, ?_⟩
  have hc1 : ¬ (mo.columns.length ≠ idx.length) := fun h => h hl
  have hc2 : ¬ ((mo.columns.zip idx).any (fun ci => decide (ci.1.j ≠ ci.2)) = true) := by
    rw [hany]
    exact Bool.false_ne_true
  unfold Block.maskTranscript
  simp only [e2]
  rw [ite_eq_right hc1, ite_eq_right hc2]

end MaskT

/-! ## 2. A part's tail -/

/-- **An accepted `M` check moves the transcript by `M`'s steps** (L10's field `maskField`), and its two vectors have
at most `2^15` words. -/
theorem rt_mask_trR (lr : LeafRule) (tag : MTag) (S : ℕ) (H : HIn → Dig) (root : Dig) (fs : List Block.MaskFunctional)
    (mo : Block.MaskOpening) (t t' : Tr) (h : maskFieldR lr tag S H root fs mo t = .ok t') :
    t' = runOps H t (stpsOps (mStps S mo)) ∧ mo.q.length ≤ 2 ^ 15 ∧ mo.prox.length ≤ 2 ^ 15 := by
  obtain ⟨th, rs, idx, hmt⟩ := maskFieldR_transcript lr tag S H root fs mo t t' h
  have hrun := (maskTranscript_runOps H S mo t th rs idx t' hmt).2.2.2.1
  have hok : MaskOkL lr H tag (rootFp 9) (rootFp 12) root S (fs.map toMF) (toMO mo) t t' := by
    have h1 := h
    rw [maskFieldR, mapErr_ok, w16r2MCheckR_ok_iff] at h1
    exact h1
  refine ⟨hrun, ?_, ?_⟩
  · have e : mo.q.length = 2 * mMsg := hok.1
    rw [e]
    norm_num [mMsg]
  · have e : mo.prox.length = 2 * mMsg := hok.2.2.1
    rw [e]
    norm_num [mMsg]

/-- **A part's tail**: `M`, then the openings of `A`, of `H` and of the commitment the part closes, each accepted on
the transcript the previous left, with `nA`, `nH`, `nX` claims. The transcript after them is `runOps` of the tail's
steps at those widths, and every operation of the tail fits `Lq ≥ 2^20` bytes. -/
theorem rt_tailR (lr : LeafRule) (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (H : HIn → Dig) (tag : MTag) (S : ℕ) (mroot : Dig)
    (fs : List Block.MaskFunctional) (mo : Block.MaskOpening) {ιA ιH ιX : Type}
    {VA : ιA → (HIn → Dig) → Dig → List Block.ZClaim → Block.OpeningZk → Tr → Except String Tr}
    {VH : ιH → (HIn → Dig) → Dig → List Block.ZClaim → Block.OpeningZk → Tr → Except String Tr}
    {VX : ιX → (HIn → Dig) → Dig → List Block.ZClaim → Block.OpeningZk → Tr → Except String Tr}
    (pA : RtPcsL lr VA) (pH : RtPcsL lr VH) (pX : RtPcsL lr VX) (iA : ιA) (iH : ιH) (iX : ιX) (rA rH rX : Dig)
    (cA cH cX : List Block.ZClaim) (aO hO xO : Block.OpeningZk) (nA nH nX : ℕ) (hcA : cA.length = nA)
    (hcH : cH.length = nH) (hcX : cX.length = nX) (tM tA tH tX t' : Tr)
    (hm : maskFieldR lr tag S H mroot fs mo tM = .ok tA) (ha : VA iA H rA cA aO tA = .ok tH)
    (hh : VH iH H rH cH hO tH = .ok tX) (hx : VX iX H rX cX xO tX = .ok t') :
    t' = runOps H tM (stpsOps (mStps S mo ++ (pcsStps (nA + pA.rows) pA.m aO
        ++ (pcsStps (nH + pH.rows) pH.m hO ++ pcsStps (nX + pX.rows) pX.m xO))))
      ∧ ∀ op ∈ stpsOps (mStps S mo ++ (pcsStps (nA + pA.rows) pA.m aO
        ++ (pcsStps (nH + pH.rows) pH.m hO ++ pcsStps (nX + pX.rows) pX.m xO))), op.len ≤ Lq := by
  obtain ⟨e1, hq, hp⟩ := rt_mask_trR lr tag S H mroot fs mo tM tA hm
  obtain ⟨e2, hvA, hpA⟩ := pA.tr iA H rA cA aO tA tH ha nA hcA
  obtain ⟨e3, hvH, hpH⟩ := pH.tr iH H rH cH hO tH tX hh nH hcH
  obtain ⟨e4, hvX, hpX⟩ := pX.tr iX H rX cX xO tX t' hx nX hcX
  refine ⟨?_, fun op hop => ?_⟩
  · rw [stpsOps_append, stpsOps_append, stpsOps_append, runOps_append, runOps_append, runOps_append, ← e1, ← e2, ← e3]
    exact e4
  · rw [stpsOps_append, stpsOps_append, stpsOps_append] at hop
    rcases List.mem_append.mp hop with h1 | h1
    · exact mStps_fit S mo hq hp Lq hL20 op h1
    · rcases List.mem_append.mp h1 with h2 | h2
      · exact pcsStps_fit _ _ aO hvA hpA Lq hL20 op h2
      · rcases List.mem_append.mp h2 with h3 | h3
        · exact pcsStps_fit _ _ hO hvH hpH Lq hL20 op h3
        · exact pcsStps_fit _ _ xO hvX hpX Lq hL20 op h3

/-! ## 3. The IN-C contract -/

section Inc

variable {Hdr : Type}

/-- **What the schedule needs of stage IN-C's verifier** at the profile's counts `p`: `M`'s field and the three
openings accepting only when `PcsOk` holds; the segment's core geometry the verifier's; one closed commitment (the
input endpoint) of `p.gX` groups; the slots' geometry; the claims' counts on an accepted slot phase of a core with the
geometry's slot count (`hcnt`, guarded as `RtBlk.hcnt` is: lane L39's repair of the gap audit's finding GA-1, without
which the empty core forced every count to `0` and the stage could not accept); and the stage's counts the profile's for
every header (`hpre`, `hpsq`, `hgA`, `hgH`, and the widths). -/
structure RtIncL (lr : LeafRule) (Lq : ℕ) (V : Hdr → IncV) (G : Hdr → StageGeom) (p : RtPart) where
  tag : MTag
  nA : ℕ
  nH : ℕ
  nIn : ℕ
  nOut : ℕ
  pA : RtPcsL lr (fun (hd : Hdr) H root cl o t => (V hd).pcsVerify H .a root cl o t)
  pH : RtPcsL lr (fun (hd : Hdr) H root cl o t => (V hd).pcsVerify H .h root cl o t)
  pX : RtPcsL lr (fun (hd : Hdr) H root cl o t => (V hd).epVerify H root cl o t)
  hPm : ∀ hd, (V hd).maskVerify = maskFieldR lr tag p.S
  hgeo : ∀ hd, (G hd).g = (V hd).geom
  hgt : ∀ hd, (V hd).geom.slots.length = (V hd).geom.terms.length
  hgeomL : ∀ hd cx j, j < (V hd).geom.slots.length → 1 ≤ (Block.slotShape ((V hd).bp cx) j).2.2
    ∧ 56 + 16 * ((Block.slotShape ((V hd).bp cx) j).2.2 + 1) ≤ Lq ∧ 55 + 16 * Block.slotTerms ((V hd).bp cx) j ≤ Lq
  hclose : ∀ hd, ∃ c, (G hd).closes = [c] ∧ c.2.1 = p.gX
  hcnt : ∀ (hd : Hdr) (H : HIn → Dig) (core : Block.Core) (t : Tr) (recs : List Block.SlotRec) (acc : Block.Acc)
    (t4 : Tr), (V hd).slots H core t = .ok (recs, acc, t4) → core.slots.length = (V hd).geom.slots.length →
      acc.claims.a.length = nA ∧ (acc.claims.h ++ [(V hd).lay.logupSumClaim]).length = nH
        ∧ acc.claims.inp.length = nIn ∧ acc.claims.out.length = nOut
  hpre : ∀ hd cx, 12 + incHeadDraws (V hd).pub + shapeLen ((V hd).bp cx) 0 (V hd).geom.slots = p.pre
  hpsq : ∀ hd cx, incHeadDraws (V hd).pub + shapeSq ((V hd).bp cx) 0 (V hd).geom.slots = p.preSq
  hgA : ∀ hd, (V hd).geom.aGroups = p.gA
  hgH : ∀ hd, (V hd).geom.hGroups = p.gH
  hwA : nA + pA.rows = p.wA
  hmA : pA.m = p.mA
  hwH : nH + pH.rows = p.wH
  hmH : pH.m = p.mH
  hwX : nIn + pX.rows = p.wX
  hmX : pX.m = p.mX

/-- **THE REPAIRED `RtInc`, BUILT** for every stage IN-C verifier whose `M` and openings are L10's `maskFieldR lf tag 4`
and L29's `pcsAt` (L32's hypotheses `hVm`, `hVa`, `hVh`, `hVe`; L29's `incVAt` has them by definition), at the tier's
numeric facts (`q, eq > 0`; group vectors of at most `2^15` words). Its claim counts are `3, 4, 1, 1`. -/
def rcIncOfL {Hdr : Type} (lf : LeafRule) (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (V : IncV) (tag : MTag) (lr elr q eq total : ℕ)
    (hVm : V.maskVerify = maskFieldR lf tag 4)
    (hVa : ∀ (H' : HIn → Dig) root cl o t, V.pcsVerify H' Block.Cm.a root cl o t
      = pcsAtR lf tag V.pub.lt lr q H' root V.lay.aRows cl o t)
    (hVh : ∀ (H' : HIn → Dig) root cl o t, V.pcsVerify H' Block.Cm.h root cl o t
      = pcsAtR lf tag V.pub.lt lr q H' root V.lay.hRows cl o t)
    (hVe : ∀ (H' : HIn → Dig) root cl o t, V.epVerify H' root cl o t
      = pcsAtR lf tag V.pub.epLogN elr eq H' root V.geo.epRows cl o t)
    (hq : 0 < q) (heq : 0 < eq) (h15 : 2 ^ V.pub.lt + q ≤ 2 ^ 15) (he15 : 2 ^ V.pub.epLogN + eq ≤ 2 ^ 15) :
    RtIncL lf Lq (fun _ : Hdr => V) (fun _ => rcIncGeom V total) (rcIncPart V q eq) where
  tag := tag
  nA := 3
  nH := 4
  nIn := 1
  nOut := 1
  pA := rcPcsAtR lf _ tag V.pub.lt lr q V.lay.aRows (fun _ H root cl o t => hVa H root cl o t) hq h15
  pH := rcPcsAtR lf _ tag V.pub.lt lr q V.lay.hRows (fun _ H root cl o t => hVh H root cl o t) hq h15
  pX := rcPcsAtR lf _ tag V.pub.epLogN elr eq V.geo.epRows (fun _ H root cl o t => hVe H root cl o t) heq he15
  hPm := fun _ => hVm
  hgeo := fun _ => rfl
  hgt := fun _ => rc_incGeom_gt V
  hgeomL := fun _ cx j hj => by
    obtain ⟨h1, h2, h3⟩ := rc_incBounds V cx j hj
    exact ⟨h1, by omega, by omega⟩
  hclose := fun _ => ⟨_, rfl, rfl⟩
  hcnt := fun _ H core t recs acc t4 h hsh => rc_incSlots_counts H V core t recs acc t4 h hsh
  hpre := fun _ cx =>
    congrArg (fun x => 12 + incHeadDraws V.pub + x) (rc_shapeLen_congr (V.bp cx) (V.bp rcCx0)
      ((rt_incBp_draws V cx).trans (rt_incBp_draws V rcCx0).symm) 0 V.geom.slots)
  hpsq := fun _ cx =>
    congrArg (fun x => incHeadDraws V.pub + x) (rc_shapeSq_congr (V.bp cx) (V.bp rcCx0)
      ((rt_incBp_draws V cx).trans (rt_incBp_draws V rcCx0).symm) 0 V.geom.slots)
  hgA := fun _ => rfl
  hgH := fun _ => rfl
  hwA := rfl
  hmA := rfl
  hwH := rfl
  hmH := rfl
  hwX := rfl
  hmX := rfl

/-- **The repaired `RtInc` at L29's `incVAt` itself** (the verifier L29 checked against the code's corpus). -/
def rcIncAtR {Hdr : Type} (lf : LeafRule) (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (tag : MTag) (pub : IncPub) (geo : IncGeo) (blk ed : Block.Dim)
    (lr elr q eq total : ℕ) (hq : 0 < q) (heq : 0 < eq) (h15 : 2 ^ pub.lt + q ≤ 2 ^ 15)
    (he15 : 2 ^ pub.epLogN + eq ≤ 2 ^ 15) :
    RtIncL lf Lq (fun _ : Hdr => incVAtR lf tag pub geo blk ed lr elr q eq)
      (fun _ => rcIncGeom (incVAtR lf tag pub geo blk ed lr elr q eq) total)
      (rcIncPart (incVAtR lf tag pub geo blk ed lr elr q eq) q eq) :=
  rcIncOfL lf Lq hL20 (incVAtR lf tag pub geo blk ed lr elr q eq) tag lr elr q eq total rfl (fun _ _ _ _ _ => rfl)
    (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) hq heq h15 he15

/-- **S's IN-C contract** (`shdP_Iin` at `shdP_incVR lr`, `L + 2 = 28` segments): built, no premise beyond the
tier's numbers. -/
def shdP_IinR {Hdr : Type} (lf : LeafRule) (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (tag : MTag)
    (Rp : ZK60.RunShape.ClassifyRunPublicP ZK60.RunShape.Shield.shieldS0) (embDigest : Dig)
    (embFold : List Fp2 → List Fp2) (bInRow : ℕ) :
    RtIncL lf Lq (fun _ : Hdr => shdP_incVR lf tag Rp embDigest embFold bInRow)
      (fun _ => rcIncGeom (shdP_incVR lf tag Rp embDigest embFold bInRow) 28)
      (rcIncPart (shdP_incVR lf tag Rp embDigest embFold bInRow) 256 256) :=
  rcIncAtR lf Lq hL20 tag (shdP_incPub Rp embDigest embFold) (shdP_incGeo bInRow) shdP_stgDim shdP_epDim
    2 3 256 256 28 (by norm_num) (by norm_num) (by show 2 ^ 12 + 256 ≤ 2 ^ 15; norm_num)
    (by show 2 ^ 8 + 256 ≤ 2 ^ 15; norm_num)

theorem shdP_IinR_nums {Hdr : Type} (lf : LeafRule) (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (tag : MTag)
    (Rp : ZK60.RunShape.ClassifyRunPublicP ZK60.RunShape.Shield.shieldS0) (embDigest : Dig)
    (embFold : List Fp2 → List Fp2) (bInRow : ℕ) :
    (shdP_IinR (Hdr := Hdr) lf Lq hL20 tag Rp embDigest embFold bInRow).nIn = 1
      ∧ (shdP_IinR (Hdr := Hdr) lf Lq hL20 tag Rp embDigest embFold bInRow).pX.rows = 6
      ∧ (shdP_IinR (Hdr := Hdr) lf Lq hL20 tag Rp embDigest embFold bInRow).tag = tag :=
  ⟨rfl, rfl, rfl⟩

end Inc

/-! ## 4. J's IN-C transcript contract -/

section InC

open ZK60.J.Run

/-- **IN-C'S TRANSCRIPT CONTRACT ON J'S RUN.** For an IN-C verifier with W16R2's schedule contract `RtInc` (its `M`
field, its three openings accepting only when `PcsOk` holds, its geometry and claim counts; built at L29's verifier
by `rcIncAt`): whenever J's IN-C (`jIncVerify`) accepts a segment of the decoder's shape, the transcript moved by
exactly the steps of `jIncPart p` on the data read off the segment, which have the profile's counts and fit `Lq`. -/
theorem jInc_opsR (lr : LeafRule) (H : HIn → Dig) (V : IncV) (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (p : ZK60.ProtocolClassify.RtPart)
    (Gs : StageGeom) (I : RtIncL lr Lq (fun _ : Unit => V) (fun _ => Gs) p) (cx0 : IncCtx)
    (epRoot : Dig) (seg : StageSeg) (t : Tr) (ios : List (ZK60.J.Lane × ZK60.J.TermClaim)) (oc : List Block.ZClaim) (t' : Tr)
    (hsh : JIncShaped V p seg) (h : jIncVerify H V epRoot seg t = .ok ((ios, oc), t')) :
    t' = runOps H t (ZK60.Exec.Link.stpsOps (ZK60.ProtocolClassify.rtPartStps (jIncPart p) (jIncData V cx0 seg)))
      ∧ ZK60.ProtocolClassify.RtPartOk Lq (jIncPart p) (jIncData V cx0 seg) := by
  obtain ⟨-, -, recs, accJ, accW, t4, t5, t6, t7, hW, -, -, -, -, -, -, -, h5, -, h6, -, h7, -, h8, -⟩ :=
    jIncVerify_ok H V epRoot seg t ios oc t' h
  have hs : V.slots H seg.core (jIncFrame H V t) = .ok (recs, accW, t4) := hW
  have hd1 : ∀ cx i, i < seg.core.slots.length → 1 ≤ (Block.slotShape (V.bp cx) i).2.2 :=
    fun cx i hi => (I.hgeomL () cx i (lt_of_lt_of_eq hi hsh.1.1)).1
  have ht4 := ZK60.ProtocolClassify.rt_incSlots_tr H V seg.core (jIncFrame H V t) recs accW t4 hs hd1 cx0
  obtain ⟨hcA, hcH, hcI, -⟩ := I.hcnt () H seg.core (jIncFrame H V t) recs accW t4 hs hsh.1.1
  have hPm : V.maskVerify = maskFieldR lr I.tag p.S := I.hPm ()
  rw [hPm] at h5
  obtain ⟨etail, hfit⟩ := rt_tailR lr Lq hL20 H I.tag p.S seg.core.maskRoot _ seg.core.maskOpen
    I.pA I.pH I.pX () () () seg.core.aRoot seg.core.hRoot epRoot accW.claims.a
    (accW.claims.h ++ [V.lay.logupSumClaim]) accW.claims.inp seg.core.aOpen seg.core.hOpen
    (seg.closes.headD IncV.ozk0) I.nA I.nH I.nIn hcA hcH hcI t4 t5 t6 t7 t' h5 h6 h7 h8
  rw [I.hwA, I.hmA, I.hwH, I.hmH, I.hwX, I.hmX] at etail hfit
  obtain ⟨hl, hq, hf⟩ := ZK60.ProtocolClassify.rt_stagePre Lq hL20 (V.bp cx0) seg.core (incHeadDraws V.pub)
    (jIncFrameOps V) hsh.1 (I.hgt ()) (fun j hj => (I.hgeomL () cx0 j hj).2) (jIncFrameOps_fit V Lq hL20)
  have hpre : t4 = runOps H t (jIncData V cx0 seg).pre := by
    rw [ht4, jIncFrame_ops, ← runOps_append]
    rfl
  have hp1 : 12 + incHeadDraws V.pub + ZK60.Exec.Link.shapeLen (V.bp cx0) 0 (V.bp cx0).geom.slots = p.pre :=
    I.hpre () cx0
  have hp2 : incHeadDraws V.pub + ZK60.Exec.Link.shapeSq (V.bp cx0) 0 (V.bp cx0).geom.slots = p.preSq := I.hpsq () cx0
  have hlen : (jIncData V cx0 seg).pre.length = (jIncPart p).pre := by
    show (jIncFrameOps V ++ (StageFS.stageRootOps (V.bp cx0) seg.core (incHeadDraws V.pub)
      ++ Block.fullOps (V.bp cx0) 0 seg.core.slots)).length = p.pre - 3
    rw [hl]
    simp only [jIncFrameOps, List.length_cons, List.length_nil]
    omega
  have hsq : ZK60.Exec.Link.sqN (jIncData V cx0 seg).pre = (jIncPart p).preSq := by
    show ZK60.Exec.Link.sqN (jIncFrameOps V ++ (StageFS.stageRootOps (V.bp cx0) seg.core (incHeadDraws V.pub)
      ++ Block.fullOps (V.bp cx0) 0 seg.core.slots)) = p.preSq
    rw [hq, jIncFrameOps_sq]
    omega
  exact ZK60.ProtocolClassify.rt_part_of Lq H t t4 t' (jIncPart p) (jIncData V cx0 seg) hpre hlen hsq hf
    (hsh.1.2.2.2.2.2.2.2.1.trans (I.hgA ())) (hsh.1.2.2.2.2.2.2.2.2.1.trans (I.hgH ())) hsh.2 etail hfit

end InC

/-! ## 5. Non-vacuity -/

/-- Non-vacuity: premise `2^20 ≤ Lq` (inhabited at `Lq = 2^20`; refuted at `Lq = 0`, `nv_ctrl`); then S's IN-C contract
is built at `lrV2` with one input claim, six endpoint rows and the run's tag. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises Lq := 2 ^ 20 ≤ Lq
  honestAccepts Lq := ∃ h : 2 ^ 20 ≤ Lq, ∀ (tag : MTag)
    (Rp : ZK60.RunShape.ClassifyRunPublicP ZK60.RunShape.Shield.shieldS0) (ed : Dig) (ef : List Fp2 → List Fp2)
    (bi : ℕ), (shdP_IinR (Hdr := Unit) lrV2 Lq h tag Rp ed ef bi).nIn = 1
      ∧ (shdP_IinR (Hdr := Unit) lrV2 Lq h tag Rp ed ef bi).pX.rows = 6

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(2 ^ 20 : ℕ), le_rfl, le_rfl, fun tag Rp ed ef bi =>
    ⟨(shdP_IinR_nums lrV2 _ le_rfl tag Rp ed ef bi).1, (shdP_IinR_nums lrV2 _ le_rfl tag Rp ed ef bi).2.1⟩⟩

theorem nv_ctrl : ¬ nonVacuitySpec.premises (0 : ℕ) := by
  show ¬ 2 ^ 20 ≤ 0
  norm_num

end ZK60.Lib.SegmentRun.JRunSoundClosure.RtIncLJ
