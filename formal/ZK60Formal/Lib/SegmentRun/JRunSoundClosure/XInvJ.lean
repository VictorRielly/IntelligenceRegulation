/-
Profile J v2 (D109), D105's own-query route (3), step (a'): **extraction invariance**. The openings' kinds read the
prover's log only through their extractors; at S every extractor is tag-checked (the salted leaf, `SaltXJ.sOpenX`), so
a log appended with queries under a key separated from the tag (`KeySep`) gives the same kinds' sub-protocols. At
IN-C's stage prover `jcProver Adv (jcRep … 0)` the replay asks only run-key queries, so IN-C's opening kinds are the
ones read on the ADVERSARY'S OWN log.

* `KInv k f` (a reader of the log ignores appended `k`-keyed queries), **`kInv_cut`** (also after the cut at any
  root's first absorption, under any absorption reader), `AppK` (the same for a column extractor);
* **`cxS_appK`** (S's salted column extractor `SWExt.cxS`), **`exUxS_kInv`** (the checked salted endpoint matrix
  `SaltEpxJ.exUxS`), `uxGc_kInv`, `colsGc_kInv`, `mDataGc_kInv` (the stage readers at a cut, any `AppK` extractor);
* `rkOpenG`, `rkMaskG`, `rkDataG` (W16R2's `rkOpen` / `rkMask` / `rkData` with the column extractor a parameter; at
  v1's extractor the opening's matrix is `rkOpen`'s, `rkOpenG_v1_Ux`), `ebDataGS` (part `0`'s closing opening the
  checked salted endpoint, `AliveSJ.ebOpenS`);
* `KInvD` (every opening matrix and `M`'s data of the kinds data ignore appended `k`-keyed queries);
  **`rkDataG_kInvD`**, **`ebDataGS_kInvD`** (S's kinds-data form meets it at every key separated from the tag);
* `opA_kInv`, `opB_kInv`, `mSub_kInv`; `KInvK`; **`rtKA_kInvK`**, **`rtKB_kInvK`**,
  **`rtKM_kInvK`** (the three opening kinds); `kSched_kInv`, **`kDm_kInv`**, **`kAl_kInv`**;
* `jcRep_zero_keys` (IN-C's replay `jcRep … 0` asks only queries under the run key), **`own_inC_kind`**: at IN-C's
  stage prover, a `k`-invariant kind's doomed-entrant and alive conditions are those on the adversary's own log, and
  so is its `FirstKind` schedule (`own_inC_sched`).

Not covered (FINDING 27 of the lane record): OUT-C's stage replay contains the blocks' replays, whose column
authentications ask salted-leaf and node queries under the blocks' tags; those tags are not pinned and at deployment
are the stage tag, so the deterministic step does not hold there.

Named premises: `KeySep tag k` (decided at J by `KeySepJ.keySep_J`), `KInvD` (a property of the kinds data,
met by S's form `ebDataGS` at the salted extractor, `ebDataGS_kInvD`). None carries a conclusion.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at J's tag and the run key, a salted opening logged in order is extracted
by `cxS`, and still is after appending any run-key log; failure control: appending the opening's own salted-leaf and node
queries (under the tag's keys) to the empty log changes `cxS`'s result from `[]` to the six-word column, so key
separation is load-bearing.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.OwnLogSJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWExt
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.AliveSJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.Replay
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.Adv
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.KeySepJ
import ZK60Formal.RunTrKinds
import ZK60Formal.RunEpBOpen
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.XInvJ

open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound ZK60.ProtocolClassify
open ZK60.J ZK60.J.Run
open ZK60.J.Blk (JOut)
open ZK60.HonestShield (KeySep)
open ZK60.Circuit (gP GF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OwnLogJ (cutAt_append_none jOpsOC_keys jOpsOC_run_key jcNewOC_keys)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OwnLogSJ (NoMQS sOpenX_append noMQS_of_key epxAtS_append_key)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SaltXJ (sOpenX)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SaltEpxJ (epxAtS epxHnS epxHS exUxS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWExt (ColEx cxS cxV1 uxG colsG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AliveSJ (ebOpenS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Replay (jcNewOC jcOpsN jcLoop jcRep)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Adv (jcProver)

/-! ## 1. Readers that ignore appended keyed queries -/

section Inv

variable {L : ℕ}

/-- **A reader of the log ignores appended `k`-keyed queries.** -/
def KInv {β : Type} (k : Option Dig) (f : List (QB L × Dig) → β) : Prop :=
  ∀ P X : List (QB L × Dig), (∀ e ∈ X, e.1.1 = k) → f (P ++ X) = f P

/-- **Also after the cut at a root's first absorption**, under any absorption reader. -/
theorem kInv_cut {β : Type} {k : Option Dig} (absOf : QB L → Option (List UInt8)) (ro : Option (List UInt8))
    {f : List (QB L × Dig) → β} (hf : KInv k f) : KInv k (fun P => f (Block.cutO absOf ro P)) := by
  intro P X hX
  rcases ro with _ | x
  · rfl
  · show f (cutAt absOf x (P ++ X)) = f (cutAt absOf x P)
    by_cases hP : ∃ e ∈ P, absOf e.1 = some x
    · rw [cutAt_append _ _ _ _ hP]
    · rw [cutAt_append_none _ _ _ _ hP]
      have hc : cutAt absOf x P = P := by
        rw [cutAt, (List.findIdx_eq_length.mpr (fun e he => by
          simp only [isAbsAt, decide_eq_false_iff_not]; exact fun hx => hP ⟨e, he, hx⟩)), List.take_length]
      rw [hc]
      exact hf P _ (fun e he => hX e (List.mem_of_mem_take he))

/-- **A column extractor ignores appended `k`-keyed queries** (at every depth, row count, root and position). -/
def AppK (cx : ColEx L) (k : Option Dig) : Prop :=
  ∀ (d rows : ℕ) (P X : List (QB L × Dig)) (rb : Option (List UInt8)) (j : ℕ), (∀ e ∈ X, e.1.1 = k) →
    cx d rows (P ++ X) rb j = cx d rows P rb j

end Inv

/-! ## 2. S's extractors -/

section S

variable (tag : MTag) {L : ℕ} (h64 : 64 ≤ L)

/-- **S's salted column extractor ignores appended queries under a key separated from the tag.** -/
theorem cxS_appK {k : Option Dig} (hsep : KeySep tag k) : AppK (cxS tag L h64) k := by
  intro d rows P X rb j hX
  unfold cxS
  by_cases hr : 32 + 8 * rows ≤ L
  · rw [dif_pos hr, dif_pos hr]
    simp only [sOpenX_append (saltedMerkleEncB tag L rows h64 hr) P X (noMQS_of_key tag h64 hsep rows hr X hX)]
  · rw [dif_neg hr, dif_neg hr]

variable (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
  (hL : (startMsg domain).length ≤ L)

/-- **The checked salted endpoint matrix ignores them too** (`epxAtS_append_key`, at every header). -/
theorem exUxS_kInv {K : Type} [Field K] [Algebra GF K] {k : Option Dig} (hsep : KeySep tag k)
    (rd : List UInt8 → Option Dig) (d i rows N : ℕ) (hr : 32 + 8 * rows ≤ L) :
    KInv k (fun P hdr => exUxS (K := K) tag L h64 key domain hs hL rd d i rows hr (N := N) P hdr) := by
  intro P X hX
  funext hdr
  have e : epxHS tag L h64 key domain hs hL rd d i rows hr (N := N) (P ++ X) hdr
      = epxHS tag L h64 key domain hs hL rd d i rows hr (N := N) P hdr := by
    funext j'
    show epxHnS tag L h64 key domain hs hL rd d i rows hr (P ++ X) hdr j'.val
      = epxHnS tag L h64 key domain hs hL rd d i rows hr P hdr j'.val
    unfold epxHnS
    rcases (Block.absAt hdr i).bind rd with _ | r0
    · rfl
    · exact epxAtS_append_key tag h64 key domain hs hL hsep rd d rows hr r0 P X hX j'.val
  show exUxS (K := K) tag L h64 key domain hs hL rd d i rows hr (N := N) (P ++ X) hdr
    = exUxS (K := K) tag L h64 key domain hs hL rd d i rows hr (N := N) P hdr
  unfold exUxS
  rw [e]

end S

/-! ## 3. The stage readers at a cut, at any `AppK` extractor -/

section Rd

variable {K : Type} [Field K] [Algebra GF K] (U : K) {L : ℕ} (cx : ColEx L) {k : Option Dig}
  (hcx : AppK cx k) (absOf : QB L → Option (List UInt8))

include hcx in
/-- An extracted matrix at a header-indexed cut. -/
theorem uxGc_kInv (d rows i N : ℕ) :
    KInv k (fun P (hdr : List (TItem × Dig)) =>
      uxG (K := K) cx d rows (N := N) (Block.cutO absOf (Block.absAt hdr i) P) (Block.absAt hdr i)) := by
  intro P X hX
  funext hdr
  refine kInv_cut absOf (Block.absAt hdr i) (f := fun c => uxG (K := K) cx d rows (N := N) c (Block.absAt hdr i))
    ?_ P X hX
  intro P' X' hX'
  funext r j
  show algebraMap GF K (((cx d rows (P' ++ X') (Block.absAt hdr i) j).getD r Fp.zero).toGF)
    = algebraMap GF K (((cx d rows P' (Block.absAt hdr i) j).getD r Fp.zero).toGF)
  rw [hcx d rows P' X' (Block.absAt hdr i) j hX']

include hcx in
/-- The extracted mask table at a header-indexed cut. -/
theorem colsGc_kInv (S i : ℕ) :
    KInv k (fun P (hdr : List (TItem × Dig)) =>
      colsG cx S (Block.cutO absOf (Block.absAt hdr i) P) (Block.absAt hdr i)) := by
  intro P X hX
  funext hdr
  refine kInv_cut absOf (Block.absAt hdr i) (f := fun c => colsG cx S c (Block.absAt hdr i)) ?_ P X hX
  intro P' X' hX'
  funext j
  exact hcx 12 (2 * S + 4) P' X' (Block.absAt hdr i) j hX'

include hcx in
/-- `M`'s data at a header-indexed cut. -/
theorem mDataGc_kInv (S nF i : ℕ) (fsr : List (TItem × Dig) → List Block.MaskFunctional) :
    KInv k (fun P (hdr : List (TItem × Dig)) =>
      mDataOf U S nF (fsr hdr) (colsG cx S (Block.cutO absOf (Block.absAt hdr i) P) (Block.absAt hdr i))) := by
  intro P X hX
  funext hdr
  have h := congrFun (colsGc_kInv cx hcx absOf S i P X hX) hdr
  simp only at h
  show mDataOf U S nF (fsr hdr) (colsG cx S (Block.cutO absOf (Block.absAt hdr i) (P ++ X)) (Block.absAt hdr i))
    = mDataOf U S nF (fsr hdr) (colsG cx S (Block.cutO absOf (Block.absAt hdr i) P) (Block.absAt hdr i))
  rw [h]

end Rd

/-! ## 4. W16R2's kinds data with the column extractor a parameter -/

section Data

variable {K : Type} [Field K] [Algebra GF K] (U : K) {Lq : ℕ} (cx : ColEx Lq) (absOf : QB Lq → Option (List UInt8))

/-- **A regular opening of the run at the extractor `cx`** (`rkOpen` with its matrix read by `cx` at the cut at the root
the header absorbs at `g.ipos`). -/
noncomputable def rkOpenG (g : RkGeo) (nC : ℕ) (clr : List (TItem × Dig) → List Block.ZClaim) (vpos : ℕ) :
    RtOpen K Lq where
  h := g.h
  lc := g.lc
  Q := g.Q
  e := g.e
  rows := g.rows
  nC := nC
  mI := g.mI
  hQm := g.hQm
  cl hdr := oclOf U g.rows g.lc g.Q nC (groupZclaims ((clr hdr).map toZClaim) g.rows g.lc)
  Ux P hdr := uxG cx g.h g.rows (Block.cutO absOf (Block.absAt hdr g.ipos) P) (Block.absAt hdr g.ipos)
  vpos := vpos

/-- **`M` at the extractor `cx`** (`rkMask` with the table read by `cx`). -/
noncomputable def rkMaskG (S k mpos : ℕ) (fsr : List (TItem × Dig) → List Block.MaskFunctional) : RtMask K Lq where
  S := S
  k := k
  Dm P hdr := mDataOf U S k (fsr hdr) (colsG cx S (Block.cutO absOf (Block.absAt hdr mpos) P) (Block.absAt hdr mpos))

/-- **THE RUN'S KINDS DATA AT THE EXTRACTOR `cx`** (`rkData`'s readers, every matrix and table read by `cx`). -/
noncomputable def rkDataG (pf : RtProf) (ps : ℕ → RkPart K Lq) (acc : ℕ → List (TItem × Dig) → Block.Acc)
    (lsc : ℕ → Block.ZClaim) (eL : ℕ) : RtKData K Lq where
  sls i := (ps i).sls
  msk i := rkMaskG U cx absOf (ps i).S (ps i).k (ps i).mpos (fun hdr => (acc i hdr).fs ++ (acc i hdr).hostFs)
  opA i := rkOpenG U cx absOf (ps i).gA (ps i).nA (fun hdr => (acc i hdr).claims.a)
    (pf.off i + (pf.part i).oA + ((ps i).nA + (ps i).gA.rows))
  opH i := rkOpenG U cx absOf (ps i).gH (ps i).nH (fun hdr => (acc i hdr).claims.h ++ [lsc i])
    (pf.off i + (pf.part i).oH + ((ps i).nH + (ps i).gH.rows))
  opX i := rkOpenG U cx absOf (ps i).gX (ps i).nX (fun hdr => rkPend acc i hdr ++ (acc i hdr).claims.inp)
    (pf.off i + (pf.part i).oX + ((ps i).nX + (ps i).gX.rows))
  r0 i := (ps i).r0
  r1 i := (ps i).r1
  h0 i := (ps i).h0
  h1 i := (ps i).h1
  lu i := (ps i).lu
  eL := eL

variable (tag : MTag) (h64 : 64 ≤ Lq) (key : Option Dig) (domain : List UInt8)
  (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ Lq)

/-- **At v1's extractor and the chain's absorption reader the opening's matrix is `rkOpen`'s.** -/
theorem rkOpenG_v1_Ux (g : RkGeo) (nC : ℕ) (clr : List (TItem × Dig) → List Block.ZClaim) (vpos : ℕ) :
    (rkOpenG U (cxV1 tag Lq h64) (Block.absOfC (chainEncB key domain hs Lq hL)) g nC clr vpos).Ux
      = (rkOpen U tag Lq h64 key domain hs hL g nC clr vpos).Ux := rfl

/-- **S'S KINDS-DATA FORM**: `rkDataG` with part `0`'s closing opening the checked salted endpoint (`ebOpenS`, read
under `rdx`). -/
noncomputable def ebDataGS (rdx : List UInt8 → Option Dig) (pf : RtProf) (ps : ℕ → RkPart K Lq)
    (acc : ℕ → List (TItem × Dig) → Block.Acc) (lsc : ℕ → Block.ZClaim) (eL : ℕ)
    (hr : 32 + 8 * (ps 0).gX.rows ≤ Lq) : RtKData K Lq :=
  { rkDataG U cx absOf pf ps acc lsc eL with
    opX := fun i => match i with
      | 0 => ebOpenS U tag Lq h64 key domain hs hL rdx (ps 0).gX hr (ps 0).nX
          (fun hdr => rkPend acc 0 hdr ++ (acc 0 hdr).claims.inp)
          (pf.off 0 + (pf.part 0).oX + ((ps 0).nX + (ps 0).gX.rows))
      | i + 1 => (rkDataG U cx absOf pf ps acc lsc eL).opX (i + 1) }

end Data

/-! ## 5. Invariant kinds data, and the opening kinds -/

section Kinds

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] {Lq : ℕ}

/-- **The kinds data's openings and `M` ignore appended `k`-keyed queries.** -/
structure KInvD (D : RtKData K Lq) (k : Option Dig) : Prop where
  opA : ∀ i, KInv k (D.opA i).Ux
  opH : ∀ i, KInv k (D.opH i).Ux
  opX : ∀ i, KInv k (D.opX i).Ux
  msk : ∀ i, KInv k (D.msk i).Dm

section DataInv

variable (U : K) (cx : ColEx Lq) (absOf : QB Lq → Option (List UInt8)) {k : Option Dig}
  (hcx : AppK cx k)

include hcx in
theorem rkOpenG_kInv (g : RkGeo) (nC : ℕ) (clr : List (TItem × Dig) → List Block.ZClaim) (vpos : ℕ) :
    KInv k (rkOpenG U cx absOf g nC clr vpos).Ux :=
  uxGc_kInv cx hcx absOf g.h g.rows g.ipos (2 ^ g.h)

include hcx in
theorem rkMaskG_kInv (S nF mpos : ℕ) (fsr : List (TItem × Dig) → List Block.MaskFunctional) :
    KInv k (rkMaskG U cx absOf S nF mpos fsr).Dm :=
  mDataGc_kInv U cx hcx absOf S nF mpos fsr

include hcx in
/-- **`rkDataG` at an `AppK` extractor is `k`-invariant.** -/
theorem rkDataG_kInvD (pf : RtProf) (ps : ℕ → RkPart K Lq) (acc : ℕ → List (TItem × Dig) → Block.Acc)
    (lsc : ℕ → Block.ZClaim) (eL : ℕ) : KInvD (rkDataG U cx absOf pf ps acc lsc eL) k where
  opA i := uxGc_kInv cx hcx absOf (ps i).gA.h (ps i).gA.rows (ps i).gA.ipos (2 ^ (ps i).gA.h)
  opH i := uxGc_kInv cx hcx absOf (ps i).gH.h (ps i).gH.rows (ps i).gH.ipos (2 ^ (ps i).gH.h)
  opX i := uxGc_kInv cx hcx absOf (ps i).gX.h (ps i).gX.rows (ps i).gX.ipos (2 ^ (ps i).gX.h)
  msk i := mDataGc_kInv U cx hcx absOf (ps i).S (ps i).k (ps i).mpos
    (fun hdr => (acc i hdr).fs ++ (acc i hdr).hostFs)

variable (tag : MTag) (h64 : 64 ≤ Lq) (key : Option Dig) (domain : List UInt8)
  (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ Lq)

include hcx in
/-- **S's kinds-data form is `k`-invariant** at every key separated from the tag. -/
theorem ebDataGS_kInvD (hsep : KeySep tag k) (rdx : List UInt8 → Option Dig) (pf : RtProf) (ps : ℕ → RkPart K Lq)
    (acc : ℕ → List (TItem × Dig) → Block.Acc) (lsc : ℕ → Block.ZClaim) (eL : ℕ)
    (hr : 32 + 8 * (ps 0).gX.rows ≤ Lq) :
    KInvD (ebDataGS U cx absOf tag h64 key domain hs hL rdx pf ps acc lsc eL hr) k where
  opA i := uxGc_kInv cx hcx absOf (ps i).gA.h (ps i).gA.rows (ps i).gA.ipos (2 ^ (ps i).gA.h)
  opH i := uxGc_kInv cx hcx absOf (ps i).gH.h (ps i).gH.rows (ps i).gH.ipos (2 ^ (ps i).gH.h)
  opX i := by
    rcases i with _ | i
    · exact exUxS_kInv tag h64 key domain hs hL hsep rdx (ps 0).gX.h (ps 0).gX.ipos (ps 0).gX.rows
        (2 ^ (ps 0).gX.h) hr
    · exact uxGc_kInv cx hcx absOf (ps (i + 1)).gX.h (ps (i + 1)).gX.rows (ps (i + 1)).gX.ipos
        (2 ^ (ps (i + 1)).gX.h)
  msk i := mDataGc_kInv U cx hcx absOf (ps i).S (ps i).k (ps i).mpos
    (fun hdr => (acc i hdr).fs ++ (acc i hdr).hostFs)

end DataInv

variable (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) {k : Option Dig}

theorem opA_kInv (o : RtOpen K Lq) (h : KInv k o.Ux) (aO : ℕ) : KInv k (o.opA U hbij aO) := by
  intro P X hX
  unfold RtOpen.opA
  rw [h P X hX]

theorem opB_kInv (W : UInt64 → ℕ) (o : RtOpen K Lq) (h : KInv k o.Ux) (aO aB : ℕ) :
    KInv k (o.opB U hbij W aO aB) := by
  intro P X hX
  unfold RtOpen.opB
  rw [h P X hX]

theorem mSub_kInv (m : RtMask K Lq) (h : KInv k m.Dm) (a : ℕ) : KInv k (m.sub U hbij a) := by
  intro P X hX
  unfold RtMask.sub
  rw [h P X hX]

/-- **A kind whose every part's sub-protocols ignore appended `k`-keyed queries.** -/
def KInvK {α : Type} {tr : (QB Lq → Dig) → α → List (TItem × Dig)} (Kd : KindRun tr) (k : Option Dig) :
    Prop :=
  ∀ i, KInv k (Kd.cs i)

variable (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
  (hL : (startMsg domain).length ≤ Lq) {α : Type} (pf : RtProf) (rd : α → List Op × List RtData)
  (hL64 : Lq < 2 ^ 64) (hv : pf.Valid) (D : RtKData K Lq)
  (hD : D.Valid (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) pf)

theorem rtOps_kInv (hDk : KInvD D k) (i : ℕ) : ∀ x ∈ rtOps pf D i, KInv k x.1.Ux := by
  intro x hx
  simp only [rtOps, List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact hDk.opA i
  · exact hDk.opH i
  · exact hDk.opX i

/-- **The openings' first halves' kind is `k`-invariant.** -/
theorem rtKA_kInvK (hDk : KInvD D k) : KInvK (rtKA key domain hs Lq hL pf rd hL64 hv U hbij D hD) k := by
  intro i P X hX
  unfold rtKA rtKind2
  dsimp only
  split
  · show (rtOps pf D i).map (fun x => x.1.opA U hbij x.2.1 (P ++ X))
      = (rtOps pf D i).map (fun x => x.1.opA U hbij x.2.1 P)
    exact List.map_congr_left (fun x hx => opA_kInv U hbij x.1 (rtOps_kInv pf D hDk i x hx) x.2.1 P X hX)
  · rfl

/-- **The openings' second halves' kind is `k`-invariant.** -/
theorem rtKB_kInvK (hDk : KInvD D k) : KInvK (rtKB key domain hs Lq hL pf rd hL64 hv U hbij D hD) k := by
  intro i P X hX
  unfold rtKB rtKind2
  dsimp only
  split
  · show (rtOps pf D i).map (fun x => x.1.opB U hbij (rtW pf.sqs) x.2.1 x.2.2 (P ++ X))
      = (rtOps pf D i).map (fun x => x.1.opB U hbij (rtW pf.sqs) x.2.1 x.2.2 P)
    exact List.map_congr_left (fun x hx =>
      opB_kInv U hbij (rtW pf.sqs) x.1 (rtOps_kInv pf D hDk i x hx) x.2.1 x.2.2 P X hX)
  · rfl

/-- **`M`'s kind is `k`-invariant.** -/
theorem rtKM_kInvK (hDk : KInvD D k) : KInvK (rtKM key domain hs Lq hL pf rd hL64 hv U hbij D hD) k := by
  intro i P X hX
  unfold rtKM rtKind2
  dsimp only
  split
  · show [(D.msk i).sub U hbij (pf.off i + (pf.part i).pre) (P ++ X)]
      = [(D.msk i).sub U hbij (pf.off i + (pf.part i).pre) P]
    rw [mSub_kInv U hbij (D.msk i) (hDk.msk i) _ P X hX]
  · rfl

end Kinds

/-! ## 6. A kind's events and schedule on an appended log -/

section Ev

variable {Lq : ℕ} {α : Type} {tr : (QB Lq → Dig) → α → List (TItem × Dig)} (Kd : KindRun tr) {k : Option Dig}

theorem kSched_kInv (h : KInvK Kd k) : KInv k Kd.sched := by
  intro P X hX
  unfold KindRun.sched
  have e : (fun i => Kd.cs i (P ++ X)) = fun i => Kd.cs i P := funext fun i => h i P X hX
  rw [e]

/-- **The doomed-entrant condition on an appended log is the one on the log.** -/
theorem kDm_kInv (h : KInvK Kd k) (n : ℕ) (P X : List (QB Lq × Dig)) (hX : ∀ e ∈ X, e.1.1 = k)
    (τ : List (TItem × Dig)) : Kd.Dm n (P ++ X) τ ↔ Kd.Dm n P τ := by
  have e : ∀ i, Kd.cs i (P ++ X) = Kd.cs i P := fun i => h i P X hX
  simp only [KindRun.Dm, e]

/-- **The alive condition on an appended log is the one on the log.** -/
theorem kAl_kInv (h : KInvK Kd k) (n : ℕ) (P X : List (QB Lq × Dig)) (hX : ∀ e ∈ X, e.1.1 = k)
    (τ : List (TItem × Dig)) : Kd.Al n (P ++ X) τ ↔ Kd.Al n P τ := by
  have e : ∀ i, Kd.cs i (P ++ X) = Kd.cs i P := fun i => h i P X hX
  simp only [KindRun.Al, e]

end Ev

/-! ## 7. IN-C's stage prover: the replay asks only run-key queries -/

section InC

variable {L : ℕ} {Bytes InSeg : Type}

/-- **IN-C's replay `jcRep … 0` asks only queries under the run key.** -/
theorem jcRep_zero_keys (domain : List UInt8) (key : Option Dig) (hdr : List Op) (inOps : InSeg → List Op)
    (inLen : ℕ) (stmtD0 : Dig → Dig) (bdig0 : ℕ → Dig) (st0 pos0 : Tr → Dig)
    (decIn0 : Bytes → Dig → Dig → Option (InSeg × Dig × Dig))
    (decF : ℕ → Bytes → Dig → Dig → Option ((Block.Core × Option (List UInt8)) × Dig))
    (blkOC : ℕ → Block.Core × Option (List UInt8) → Tr → OC (QB L) Dig (List Op × Tr)) (o0 : JOut)
    (segs : List Bytes) (G : QB L → Dig) :
    ∀ e ∈ ((jcRep domain key hdr inOps inLen stmtD0 bdig0 st0 pos0 decIn0 decF blkOC o0 0 segs).runLog G).2,
      e.1.1 = key := by
  obtain ⟨hN, hNk⟩ := jcNewOC_keys G domain key
  intro e he
  unfold jcRep at he
  rw [OC.runLog_bind, List.mem_append] at he
  rcases he with he | he
  · exact hN e he
  rw [OC.runLog_bind, List.mem_append] at he
  rcases he with he | he
  · rw [jOpsOC_keys G _ hdr e he, hNk]
  have hk0 : ((jOpsOC (L := L) ((jcNewOC (L := L) domain key).run G) hdr).run G).key = key := by
    rw [jOpsOC_run_key, hNk]
  revert he
  generalize (jOpsOC (L := L) ((jcNewOC (L := L) domain key).run G) hdr).run G = t0 at hk0 ⊢
  intro he
  split at he
  · simp [OC.runLog] at he
  · split at he
    · simp [OC.runLog] at he
    · rw [OC.runLog_bind, List.mem_append] at he
      rcases he with he | he
      · rw [jOpsOC_keys G _ _ e he, hk0]
      · rw [OC.runLog_bind, List.mem_append] at he
        rcases he with he | he
        · simp [jcLoop, OC.runLog] at he
        · revert he
          split
          · simp [OC.runLog]
          · split <;> simp [OC.runLog]

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] {α : Type}
  {tr : (QB L → Dig) → α → List (TItem × Dig)}

/-- **AT IN-C'S STAGE PROVER A `key`-INVARIANT KIND READS THE ADVERSARY'S OWN LOG**: its doomed-entrant and alive
conditions on the stage prover's log `jcProver Adv (jcRep … 0)` are those on the adversary's log. -/
theorem own_inC_kind (Kd : KindRun tr) (domain : List UInt8) (key : Option Dig) (hK : KInvK Kd key) (hdr : List Op)
    (inOps : InSeg → List Op) (inLen : ℕ) (stmtD0 : Dig → Dig) (bdig0 : ℕ → Dig) (st0 pos0 : Tr → Dig)
    (decIn0 : List UInt8 → Dig → Dig → Option (InSeg × Dig × Dig))
    (decF : ℕ → List UInt8 → Dig → Dig → Option ((Block.Core × Option (List UInt8)) × Dig))
    (blkOC : ℕ → Block.Core × Option (List UInt8) → Tr → OC (QB L) Dig (List Op × Tr)) (o0 : JOut)
    (Adv : OC (QB L) Dig (List (List UInt8))) (G : QB L → Dig) (n : ℕ) (τ : List (TItem × Dig)) :
    (Kd.Dm n ((jcProver Adv (jcRep domain key hdr inOps inLen stmtD0 bdig0 st0 pos0 decIn0 decF blkOC o0 0)).runLog
        G).2 τ ↔ Kd.Dm n (Adv.runLog G).2 τ)
      ∧ (Kd.Al n ((jcProver Adv (jcRep domain key hdr inOps inLen stmtD0 bdig0 st0 pos0 decIn0 decF blkOC o0 0)).runLog
        G).2 τ ↔ Kd.Al n (Adv.runLog G).2 τ) := by
  have hX := jcRep_zero_keys domain key hdr inOps inLen stmtD0 bdig0 st0 pos0 decIn0 decF blkOC o0 (Adv.run G) G
  unfold jcProver
  rw [OC.runLog_bind]
  exact ⟨kDm_kInv Kd hK n _ _ hX τ, kAl_kInv Kd hK n _ _ hX τ⟩

/-- **The kind's `FirstKind` schedule at IN-C's stage prover is the one on the adversary's own log.** -/
theorem own_inC_sched (Kd : KindRun tr) (domain : List UInt8) (key : Option Dig) (hK : KInvK Kd key)
    (hdr : List Op) (inOps : InSeg → List Op) (inLen : ℕ) (stmtD0 : Dig → Dig) (bdig0 : ℕ → Dig) (st0 pos0 : Tr → Dig)
    (decIn0 : List UInt8 → Dig → Dig → Option (InSeg × Dig × Dig))
    (decF : ℕ → List UInt8 → Dig → Dig → Option ((Block.Core × Option (List UInt8)) × Dig))
    (blkOC : ℕ → Block.Core × Option (List UInt8) → Tr → OC (QB L) Dig (List Op × Tr)) (o0 : JOut)
    (Adv : OC (QB L) Dig (List (List UInt8))) (G : QB L → Dig) :
    Kd.toFirstKind.cs ((jcProver Adv (jcRep domain key hdr inOps inLen stmtD0 bdig0 st0 pos0 decIn0 decF blkOC o0
      0)).runLog G).2 = Kd.toFirstKind.cs (Adv.runLog G).2 := by
  have hX := jcRep_zero_keys domain key hdr inOps inLen stmtD0 bdig0 st0 pos0 decIn0 decF blkOC o0 (Adv.run G) G
  rw [KindRun.toFirstKind_cs]
  unfold jcProver
  rw [OC.runLog_bind]
  exact kSched_kInv Kd hK _ _ hX

end InC

/-! ## 8. Non-vacuity -/

section NonVac

open ZK60.Lib.SegmentRun.JRunSoundClosure.KeySepJ (jMaskTagJ keySep_J jKsJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWExt (cxS_two cxS_nil)

/-- The two queries of a salted opening of depth one, logged in order. -/
def fxLg (h64 : 64 ≤ 2 ^ 20) (hr : 32 + 8 * 6 ≤ 2 ^ 20) (s ℓ sib root : Dig) (c : ColR 6) :
    List (QB (2 ^ 20) × Dig) :=
  [((saltedMerkleEncB jMaskTagJ (2 ^ 20) 6 h64 hr).leafQ s c, ℓ),
    ((saltedMerkleEncB jMaskTagJ (2 ^ 20) 6 h64 hr).nodeQ ℓ sib, root)]

/-- **Honest**: the opening is extracted, and still after any appended `k`-keyed log. -/
theorem fx_keep {k : Option Dig} (hsep : KeySep jMaskTagJ k) (h64 : 64 ≤ 2 ^ 20) (hr : 32 + 8 * 6 ≤ 2 ^ 20)
    (s ℓ sib root : Dig) (c : ColR 6) (hne : ℓ ≠ root) (X : List (QB (2 ^ 20) × Dig)) (hX : ∀ e ∈ X, e.1.1 = k) :
    cxS jMaskTagJ (2 ^ 20) h64 1 6 (fxLg h64 hr s ℓ sib root c ++ X) (some root.toList) 0 = c.1 := by
  rw [cxS_appK jMaskTagJ h64 hsep 1 6 _ X _ 0 hX]
  exact cxS_two jMaskTagJ (2 ^ 20) h64 6 hr s ℓ sib root c hne

/-- **Failure control**: appending the opening's own tag-keyed queries to the empty log changes the result. -/
theorem fx_tagged (h64 : 64 ≤ 2 ^ 20) (hr : 32 + 8 * 6 ≤ 2 ^ 20) (s ℓ sib root : Dig) (c : ColR 6) (hne : ℓ ≠ root) :
    cxS jMaskTagJ (2 ^ 20) h64 1 6 ([] ++ fxLg h64 hr s ℓ sib root c) (some root.toList) 0
      ≠ cxS jMaskTagJ (2 ^ 20) h64 1 6 [] (some root.toList) 0 := by
  rw [List.nil_append, cxS_nil]
  unfold fxLg
  rw [cxS_two jMaskTagJ (2 ^ 20) h64 6 hr s ℓ sib root c hne]
  intro h
  have := c.2
  rw [h] at this
  simp at this

/-- The component's non-vacuity (gate convention): at each of J's transcript keys the key premise holds, a salted
opening is extracted after any appended log under that key; failure control: appended tag-keyed queries change it. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Option Dig
  premises k := k ∈ jKsJ
  honestAccepts k := KeySep jMaskTagJ k
    ∧ (∀ (h64 : 64 ≤ 2 ^ 20) (hr : 32 + 8 * 6 ≤ 2 ^ 20) (s ℓ sib root : Dig) (c : ColR 6), ℓ ≠ root →
        ∀ X : List (QB (2 ^ 20) × Dig), (∀ e ∈ X, e.1.1 = k) →
          cxS jMaskTagJ (2 ^ 20) h64 1 6 (fxLg h64 hr s ℓ sib root c ++ X) (some root.toList) 0 = c.1)
    ∧ (∀ (h64 : 64 ≤ 2 ^ 20) (hr : 32 + 8 * 6 ≤ 2 ^ 20) (s ℓ sib root : Dig) (c : ColR 6), ℓ ≠ root →
        cxS jMaskTagJ (2 ^ 20) h64 1 6 ([] ++ fxLg h64 hr s ℓ sib root c) (some root.toList) 0
          ≠ cxS jMaskTagJ (2 ^ 20) h64 1 6 [] (some root.toList) 0)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(jKsJ.head (by simp [jKsJ])), List.head_mem _,
    keySep_J _ (List.head_mem _),
    fun h64 hr s ℓ sib root c hne X hX => fx_keep (keySep_J _ (List.head_mem _)) h64 hr s ℓ sib root c hne X hX,
    fun h64 hr s ℓ sib root c hne => fx_tagged h64 hr s ℓ sib root c hne⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.XInvJ
