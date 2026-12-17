/-
Profile J v2 (D109), D105's own-query route (3), step (c), item 1 piece 3 (`OpnClS`): **at S, stage IN-C's claims are
true of the salted extracted matrices in the good case: `SWOpen.JcsOpenInOkG` at `cxS` and `SWEp.endpointClaimS`** (the S
twin of `StageOpen.ClmI`).

* §1 generic in the extractor: **`ssh_AHAtG`**, **`ssh_MAtG`** (`ssh_AHAt`, `ssh_MAt` at `stgCsvG cx`, `stgMsvG cx`);
  at S: `wr_rkOpenS_sem`, `wr_rkMaskS_sem`, `ssh_ebOpenS_sem` (no doomed entrant makes the claims true of the salted
  matrices), `wrOSem_ebEpS`, `exUxS_hdr`, `exUxS_cut_self`, `epUxVS_view`;
* §2 at S's IN-C contract `RtIncL lrV2` and kinds data `OpnDS.jsoDIS`: **`jso_clmI_AHS`**, **`jso_clmI_MS`**,
  `jsoCsvES`, **`jso_clmI_EpS`**, **`jso_clmIS`** (`JcsOpenInOkG U (cxS …) (endpointClaimS …) … (hl + 2) ogStage…
  I.pA.rows I.pH.rows p.S`), the `hok` input of `SWTru.jcspi_inc_trueAtCG` (OpnIS (B)).

Added hypotheses (parameter facts, none carries a conclusion): `hm : incHeadDraws Vi.pub = 15`, `hRr : I.pX.rows = 6`,
`hrS : 32 + 8·6 ≤ Lq`, `hr` (the endpoint columns' salted width). The extraction facts enter in the form
`OpnXS.xokS_AH` / `xokS_M` / `xokS_X` deliver them; the no-doom facts are those `OpnCvS.jso_coverIS` leaves in its last
case.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `jsoCsvES` reads `.out` claims as their values, the conclusion
`JcsOpenInOkG` at `cxS` / `endpointClaimS` holds at the empty transcript (`SWOpen.jcsOpenInOkG_nil`); failure control:
the per-window claim fact is refutable (`OpenEv.jcsoe_C_fail`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.OpnCvS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.StageOpen.ClmI
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWOpen
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWEp
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.OpnClS

open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound ZK60.ProtocolClassify
open ZK60.Exec.StageV (IncV StageGeom IncCtx incHeadDraws StageSeg incCtx incElog)
open ZK60.J.Run (jIncPart jIncData JIncShaped)
open ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.ProfI
open ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.ClmI (jso_take_full jso_posI)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.OpenEv (StgClaimsEpS)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec
open ZK60.Lib.SegmentRun.JRunSoundClosure.PcsOkLJ
open ZK60.Lib.SegmentRun.JRunSoundClosure.RtIncLJ
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWExt (ColEx cxS uxG colsG stgCsvG stgMsvG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWOpen (JcsOpenInOkG jcsOpenInOkG_nil)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWEp (epUxVS endpointClaimS exUxS_view)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SaltEpxJ (exUxS epxHS epxHnS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OpXCSJ (RkPcsAtL jfx_inc_opXCS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AliveSJ (RhXOkCS ebOpenS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OpnXS (RhXOkS RhXMOkS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OpnAlS (rkOpenS rkMaskS uxS colsMS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OpnDS (jsoDIS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OpnIcS (jso_inc_opAS jso_inc_opHS jso_inc_MS)
open ZK60.Circuit (gP GF)
open scoped ENNReal

/-! ## 1. Generic in the extractor, and the salted semantics -/

section Gen

variable {K : Type} [Field K] [Algebra GF K] (U : K) {L : ℕ}

/-- **The `A`/`H` part at an extractor** (`ssh_AHAt` at `stgCsvG cx`): from the run's extracted matrices at the opening
windows, when the run's stage reader there has the reading's claims. -/
theorem ssh_AHAtG (cx : ColEx L) (key : Option Dig) (domain : List UInt8) (absOf : QB L → Option (List UInt8))
    (Pof : List Fp2 → Block.BlockParams) (m hdrLen : ℕ)
    (bgaOf : List Fp2 → Fp2 × Fp2 × Fp2) (lc h Q e rA rH aOA aOH : ℕ)
    (csIO : StgVw L → Block.Cm → Block.ZClaim → K) (Racc : List (TItem × Dig) → Block.Acc)
    (G : QB L → Dig) (Lg : List (QB L × Dig)) (τ : List (TItem × Dig))
    (hgt : ∀ ch, (Pof ch).geom.slots.length = (Pof ch).geom.terms.length)
    (hA : hdrLen < aOA) (hH : hdrLen + 4 + m < aOH)
    (hrunA : ∀ z ∈ (Racc (τ.take aOA)).claims.a,
      claimSem U rA lc Q (decodeRows (encGL (K := K) lc h Q) e (uxG (K := K) cx h rA
        (Block.cutO absOf (Block.absAt (τ.take aOA) hdrLen) Lg) (Block.absAt (τ.take aOA) hdrLen))) z = z.value.toK U)
    (hrunH : ∀ z ∈ (Racc (τ.take aOH)).claims.h,
      claimSem U rH lc Q (decodeRows (encGL (K := K) lc h Q) e (uxG (K := K) cx h rH
        (Block.cutO absOf (Block.absAt (τ.take aOH) (hdrLen + 4 + m)) Lg)
        (Block.absAt (τ.take aOH) (hdrLen + 4 + m)))) z = z.value.toK U)
    (hlink : ∀ hdr core ch rs, StgRd key domain L Pof m hdrLen bgaOf G τ hdr core ch rs →
      ∀ acc t', StageFS.stageSlots (liftH G) (Pof ch) m bgaOf core
          (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) hdr) = .ok (ch, rs, acc, t') →
        (Racc (τ.take aOA)).claims.a = acc.claims.a ∧ (Racc (τ.take aOH)).claims.h = acc.claims.h) :
    StgClaimsAH U key domain Pof m hdrLen bgaOf absOf
      (stgCsvG U cx lc h Q e rA rH hdrLen (hdrLen + 4 + m) csIO) G Lg τ := by
  intro hdr core ch rs hrd acc t' hacc k q hq
  obtain ⟨la, lh⟩ := hlink hdr core ch rs hrd acc t' hacc
  obtain ⟨h1, -⟩ := stg_rd_slot key domain Pof m hdrLen bgaOf G τ hdr core ch rs hrd (hgt ch) k q hq
  rw [← h1]
  have hk1 : hdrLen < stgDefPos (Pof ch) m hdrLen k + ((Pof ch).draws k + 3) := by unfold stgDefPos; omega
  have hk2 : hdrLen + 4 + m < stgDefPos (Pof ch) m hdrLen k + ((Pof ch).draws k + 3) := by unfold stgDefPos; omega
  refine ⟨fun z hz => ?_, fun z hz => ?_⟩
  · rw [← la] at hz
    have hv := hrunA z hz
    rw [ssh_absAt_take τ aOA _ hA] at hv
    show claimSem U rA lc Q (decodeRows (encGL (K := K) lc h Q) e (uxG (K := K) cx h rA
        (Block.cutO absOf (Block.absAt (τ.take (stgDefPos (Pof ch) m hdrLen k + ((Pof ch).draws k + 3))) hdrLen) Lg)
        (Block.absAt (τ.take (stgDefPos (Pof ch) m hdrLen k + ((Pof ch).draws k + 3))) hdrLen))) z = _
    rw [ssh_absAt_take τ _ _ hk1]
    exact hv
  · rw [← lh] at hz
    have hv := hrunH z hz
    rw [ssh_absAt_take τ aOH _ hH] at hv
    show claimSem U rH lc Q (decodeRows (encGL (K := K) lc h Q) e (uxG (K := K) cx h rH
        (Block.cutO absOf
          (Block.absAt (τ.take (stgDefPos (Pof ch) m hdrLen k + ((Pof ch).draws k + 3))) (hdrLen + 4 + m)) Lg)
        (Block.absAt (τ.take (stgDefPos (Pof ch) m hdrLen k + ((Pof ch).draws k + 3))) (hdrLen + 4 + m)))) z = _
    rw [ssh_absAt_take τ _ _ hk2]
    exact hv

/-- **The `M` part at an extractor** (`ssh_MAt` at `stgMsvG cx`). -/
theorem ssh_MAtG (cx : ColEx L) (key : Option Dig) (domain : List UInt8) (absOf : QB L → Option (List UInt8))
    (Pof : List Fp2 → Block.BlockParams) (m hdrLen : ℕ)
    (bgaOf : List Fp2 → Fp2 × Fp2 × Fp2) (S mpos aM : ℕ) (Racc : List (TItem × Dig) → Block.Acc)
    (G : QB L → Dig) (Lg : List (QB L × Dig)) (τ : List (TItem × Dig))
    (hgt : ∀ ch, (Pof ch).geom.slots.length = (Pof ch).geom.terms.length)
    (hmpos : mpos = hdrLen + 3) (haM : mpos < aM)
    (hrun : ∀ mf ∈ (Racc (τ.take aM)).fs ++ (Racc (τ.take aM)).hostFs,
      msOfTab U S (colsG cx S (Block.cutO absOf (Block.absAt (τ.take aM) mpos) Lg) (Block.absAt (τ.take aM) mpos))
        mf.terms = mf.value.toK U)
    (hlink : ∀ hdr core ch rs, StgRd key domain L Pof m hdrLen bgaOf G τ hdr core ch rs →
      ∀ acc t', StageFS.stageSlots (liftH G) (Pof ch) m bgaOf core
          (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) hdr) = .ok (ch, rs, acc, t') →
        (Racc (τ.take aM)).fs = acc.fs ∧ (Racc (τ.take aM)).hostFs = acc.hostFs) :
    StgMAt U key domain Pof m hdrLen bgaOf absOf (stgMsvG U cx S (hdrLen + 3)) G Lg τ := by
  intro hdr core ch rs hrd acc t' hacc k q hq mf hmf
  obtain ⟨hf, hh⟩ := hlink hdr core ch rs hrd acc t' hacc
  have hmf' : mf ∈ (Racc (τ.take aM)).fs ++ (Racc (τ.take aM)).hostFs := by rw [hf, hh]; exact hmf
  rw [← hrun mf hmf']
  obtain ⟨h1, -⟩ := stg_rd_slot key domain Pof m hdrLen bgaOf G τ hdr core ch rs hrd (hgt ch) k q hq
  rw [← h1]
  subst hmpos
  have hlt : hdrLen + 3 < stgDefPos (Pof ch) m hdrLen k + ((Pof ch).draws k + 3) := by
    unfold stgDefPos
    omega
  rw [ssh_absAt_take τ aM _ haM]
  show msOfTab U S (colsG cx S (Block.cutO absOf
      (Block.absAt (τ.take (stgDefPos (Pof ch) m hdrLen k + ((Pof ch).draws k + 3))) (hdrLen + 3)) Lg)
      (Block.absAt (τ.take (stgDefPos (Pof ch) m hdrLen k + ((Pof ch).draws k + 3))) (hdrLen + 3))) mf.terms = _
  rw [ssh_absAt_take τ _ _ hlt]

end Gen

section SemS

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (tag : MTag) (Lq : ℕ) (h64 : 64 ≤ Lq)
  (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
  (hL : (startMsg domain).length ≤ Lq)

/-- **An `A`/`H` opening at S whose first half did not enter doomed makes every claim it checks true** of its decoded
salted matrix (`wr_rkOpen_sem` at `rkOpenS`). -/
theorem wr_rkOpenS_sem (g : RkGeo) (nC : ℕ) (clr : List (TItem × Dig) → List Block.ZClaim)
    (vpos : ℕ) (W : UInt64 → ℕ) (aO : ℕ) (lg : List (QB Lq × Dig)) (τ : List (TItem × Dig))
    (hnd : ¬ EntD W ((rkOpenS U tag Lq h64 key domain hs hL g nC clr vpos).opA U hbij aO lg) τ)
    (hle : aO ≤ τ.length) (hpre : tRem W (τ.take aO) = some 0) (hcnt : (clr (τ.take aO)).length = nC) :
    ∀ z ∈ clr (τ.take aO),
      wrOSem U (rkOpenS U tag Lq h64 key domain hs hL g nC clr vpos) lg (τ.take aO) z = z.value.toK U :=
  groupsGood_claimSem U g.rows g.lc g.Q (encGL (K := K) g.lc g.h g.Q) g.e _ (clr (τ.take aO)) nC hcnt
    (wr_opA_good U hbij _ W aO lg τ hnd hle hpre)

/-- **`M` at S whose sub-protocol did not enter doomed makes every functional it checks true** of the salted table
(`wr_rkMask_sem` at `rkMaskS`). -/
theorem wr_rkMaskS_sem (S k mpos : ℕ) (fsr : List (TItem × Dig) → List Block.MaskFunctional)
    (W : UInt64 → ℕ) (a : ℕ) (lg : List (QB Lq × Dig)) (τ : List (TItem × Dig))
    (hnd : ¬ EntD W ((rkMaskS U tag Lq h64 key domain hs hL S k mpos fsr).sub U hbij a lg) τ)
    (hle : a ≤ τ.length) (hpre : tRem W (τ.take a) = some 0) (hk : (fsr (τ.take a)).length = k) :
    ∀ mf ∈ fsr (τ.take a),
      msOfTab U S (colsMS tag Lq h64 key domain hs hL S mpos lg (τ.take a)) mf.terms = mf.value.toK U := by
  have hg : ((rkMaskS U tag Lq h64 key domain hs hL S k mpos fsr).sub U hbij a lg).St (τ.take a) [] := by
    by_contra h
    exact hnd ⟨hle, hpre, h⟩
  exact mGood_mTrue' U S (fsr (τ.take a)) k hk (colsMS tag Lq h64 key domain hs hL S mpos lg (τ.take a)) hg

/-- **Part `0`'s closing opening at S whose first half did not enter doomed makes every claim it checks true** of the
decoded checked salted matrix (`ssh_ebOpen_sem` at `ebOpenS`). -/
theorem ssh_ebOpenS_sem (rdx : List UInt8 → Option Dig) (g : RkGeo) (hr : 32 + 8 * g.rows ≤ Lq) (nC : ℕ)
    (clr : List (TItem × Dig) → List Block.ZClaim) (vpos : ℕ) (W : UInt64 → ℕ) (aO : ℕ) (lg : List (QB Lq × Dig))
    (τ : List (TItem × Dig))
    (hnd : ¬ EntD W ((ebOpenS U tag Lq h64 key domain hs hL rdx g hr nC clr vpos).opA U hbij aO lg) τ)
    (hle : aO ≤ τ.length) (hpre : tRem W (τ.take aO) = some 0) (hcnt : (clr (τ.take aO)).length = nC) :
    ∀ z ∈ clr (τ.take aO),
      wrOSem U (ebOpenS U tag Lq h64 key domain hs hL rdx g hr nC clr vpos) lg (τ.take aO) z = z.value.toK U :=
  groupsGood_claimSem U g.rows g.lc g.Q (encGL (K := K) g.lc g.h g.Q) g.e _ (clr (τ.take aO)) nC hcnt
    (wr_opA_good U hbij _ W aO lg τ hnd hle hpre)

end SemS

section ViewS

variable {K : Type} [Field K] [Algebra GF K] (tag : MTag) (L : ℕ) (h64 : 64 ≤ L) (key : Option Dig)
  (domain : List UInt8) (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)

/-- **Part `0`'s closing opening at S at the endpoint geometry: its claims' semantics** in `epUxVS`'s form. -/
theorem wrOSem_ebEpS (U : K) (g : RkGeo) (R : ℕ) (hg : g = rkAt ogEp R 1) (hr : 32 + 8 * g.rows ≤ L)
    (hrR : 32 + 8 * R ≤ L) (nC : ℕ) (clr : List (TItem × Dig) → List Block.ZClaim) (vpos : ℕ)
    (lg : List (QB L × Dig)) (hdr : List (TItem × Dig)) (z : Block.ZClaim) :
    wrOSem U (ebOpenS U tag L h64 key domain hs hL abRdIn g hr nC clr vpos) lg hdr z
      = claimSem U R 8 256 (decodeRows (encGL (K := K) 8 11 256) 768
          (exUxS (K := K) tag L h64 key domain hs hL abRdIn 11 1 R hrR (N := 2 ^ 11) lg hdr)) z := by
  subst hg
  rfl

/-- **The checked salted matrix reads the header only through its message at the root's position.** -/
theorem exUxS_hdr (rd : List UInt8 → Option Dig) (d i rows N : ℕ) (hr : 32 + 8 * rows ≤ L)
    (Lg : List (QB L × Dig)) (hdr hdr' : List (TItem × Dig)) (h : Block.absAt hdr i = Block.absAt hdr' i) :
    exUxS (K := K) tag L h64 key domain hs hL rd d i rows hr (N := N) Lg hdr
      = exUxS (K := K) tag L h64 key domain hs hL rd d i rows hr (N := N) Lg hdr' := by
  funext row j
  unfold exUxS epxHS epxHnS
  rw [h]

/-- **The checked salted matrix read from the log cut at the header's own message is the whole log's.** -/
theorem exUxS_cut_self (rd : List UInt8 → Option Dig) (d i rows N : ℕ) (hr : 32 + 8 * rows ≤ L)
    (Lg : List (QB L × Dig)) (hdr : List (TItem × Dig)) :
    exUxS (K := K) tag L h64 key domain hs hL rd d i rows hr (N := N)
        (Block.cutO (Block.absOfC (chainEncB key domain hs L hL)) (Block.absAt hdr i) Lg) hdr
      = exUxS (K := K) tag L h64 key domain hs hL rd d i rows hr (N := N) Lg hdr := by
  rcases hx : Block.absAt hdr i with _ | x
  · funext row j
    unfold exUxS epxHS epxHnS
    rw [hx]
    rfl
  · rcases hrd : rd x with _ | r
    · funext row j
      unfold exUxS epxHS epxHnS
      rw [hx, Option.bind_some, hrd]
    · have e := exUxS_view (K := K) tag L h64 key domain hs hL rd d i rows N hr Lg hdr hdr x r hx hx hrd
      rw [hx] at e
      exact e

/-- **`epUxVS` on the view of a log at a header is the decoded checked salted matrix of that log at that header.** -/
theorem epUxVS_view (R : ℕ) (hr : 32 + 8 * R ≤ L) (Lg : List (QB L × Dig)) (hdr : List (TItem × Dig)) :
    epUxVS (K := K) tag L h64 key domain hs hL R hr (stgVw (Block.absOfC (chainEncB key domain hs L hL)) Lg hdr)
      = decodeRows (encGL (K := K) 8 11 256) 768
          (exUxS (K := K) tag L h64 key domain hs hL abRdIn 11 1 R hr (N := 2 ^ 11) Lg hdr) := by
  show decodeRows (encGL (K := K) 8 11 256) 768 (exUxS (K := K) tag L h64 key domain hs hL abRdIn 11 1 R hr
      (N := 2 ^ 11) (Block.cutO (Block.absOfC (chainEncB key domain hs L hL)) (Block.absAt hdr 1) Lg) hdr) = _
  rw [exUxS_cut_self]

end ViewS

/-! ## 2. IN-C's claims at S in the good case -/

section Clm

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K)
  (hU : U ^ 2 = algebraMap GF K 7) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (tag : MTag) {Lq : ℕ}
  (h64 : 64 ≤ Lq) (hL64 : Lq < 2 ^ 64) (key : Option Dig) (domain : List UInt8)
  (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ Lq)
  (Vi : IncV) (Gs : StageGeom) (p : RtPart) (I : RtIncL lrV2 Lq (fun _ : Unit => Vi) (fun _ => Gs) p)
  (hr : 32 + 8 * I.pX.rows ≤ Lq) (kM : ℕ)
  (cx0 : IncCtx) (epRoot : Dig) (hl hq : ℕ) (hv : (jsoPfI hl hq p).Valid)
  (hD : (jsoDIS U tag Lq h64 key domain hs hL Vi hl hq p (incHeadDraws Vi.pub) kM I.pA.rows I.pH.rows I.pX.rows I.nA
    I.nH I.nIn hr).Valid (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) (jsoPfI hl hq p))
  {α : Type} (ops : α → List Op) (G : QB Lq → Dig) (o : α) (hdr0 : List Op) (seg : StageSeg) (rest : List Op)
  (hops : ops o = hdr0 ++ stpsOps (rtPartStps (jIncPart p) (jIncData Vi cx0 seg)) ++ rest)
  (hg : RtGood Lq (jsoPfI hl hq p) (hdr0, [jIncData Vi cx0 seg]))
  (ios : List (ZK60.J.Lane × ZK60.J.TermClaim)) (oc : List Block.ZClaim) (t' : Tr)
  (hacc : ZK60.J.Run.jIncVerify (liftH G) Vi epRoot seg
    (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) hdr0) = .ok ((ios, oc), t'))
  (hsh : JIncShaped Vi p seg) (hcan : Block.CoreCanon seg.core) (lg : List (QB Lq × Dig))

include hops hg hacc hsh hcan in
/-- **AT S, STAGE IN-C'S `A`/`H` CLAIMS AND ITS LOGUP SUM CLAIM, IN THE GOOD CASE** (`ClmI.jso_clmI_AH` at S): with no
doomed `opA` entrant at `OpnDS.jsoDIS` and the salted `A`, `H` extraction facts, every reading's `A` / `H` claims are
true of the decoded `cxS` matrices at the stage's roots (`StgClaimsAH` at `stgCsvG … cxS`), and the `H` opening's
LogUp sum claim is true at the reading's view, on the full stage transcript. -/
theorem jso_clmI_AHS (hm : incHeadDraws Vi.pub = 15) (hIA : RkPcsAtL U tag lrV2 ogStage I.pA)
    (hIH : RkPcsAtL U tag lrV2 ogStage I.pH)
    (hxA : ∀ hd : List (TItem × Dig), Block.absAt hd (hl + 2) = some seg.core.aRoot.toList →
      RhXOkS tag Lq h64 key domain hs hL (rkAt ogStage I.pA.rows (hl + 2)) lg G hd seg.core.aOpen seg.core.aRoot)
    (hxH : ∀ hd : List (TItem × Dig), Block.absAt hd (hl + (2 + (4 + incHeadDraws Vi.pub))) = some seg.core.hRoot.toList →
      RhXOkS tag Lq h64 key domain hs hL (rkAt ogStage I.pH.rows (hl + (2 + (4 + incHeadDraws Vi.pub)))) lg G hd
        seg.core.hOpen seg.core.hRoot)
    (n : ℕ) (hn : (jsoPfI hl hq p).parts.length ≤ n)
    (hA : ¬ (rtKA key domain hs Lq hL (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) hL64 hv U hbij
      (jsoDIS U tag Lq h64 key domain hs hL Vi hl hq p (incHeadDraws Vi.pub) kM I.pA.rows I.pH.rows I.pX.rows I.nA I.nH
        I.nIn hr) hD).Dm n lg (rtTr key domain Lq (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) G o)) :
    StgClaimsAH U key domain (fun ch => Vi.bp (incCtx Vi.pub ch)) 15 (hl + 2) (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero))
        (Exec.Block.absOfC (chainEncB key domain hs Lq hL))
        (stgCsvG U (cxS tag Lq h64) ogStage.lc ogStage.h ogStage.Q ogStage.e I.pA.rows I.pH.rows (hl + 2) (hl + 2 + 4 + 15)
          (fun _ _ _ => 0)) G lg (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (ops o))
      ∧ ∀ hdr core ch rs, StgRd key domain Lq (fun ch => Vi.bp (incCtx Vi.pub ch)) 15 (hl + 2)
          (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero)) G (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (ops o)) hdr
          core ch rs →
        stgCsvG U (cxS tag Lq h64) ogStage.lc ogStage.h ogStage.Q ogStage.e I.pA.rows I.pH.rows (hl + 2) (hl + 2 + 4 + 15)
            (fun _ _ _ => 0) (stgVw (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) lg
              (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (ops o))) .h Vi.lay.logupSumClaim
          = Vi.lay.logupSumClaim.value.toK U := by
  set τP := rtTr key domain Lq (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) G o with hτP
  set τ := opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (ops o) with hτ
  have hlen : ∀ (a : ℕ), (τP.take a).length = a → a ≤ τP.length := by
    intro a h
    rw [List.length_take] at h
    omega
  have htk : ∀ a, a ≤ τP.length → τ.take a = τP.take a :=
    fun a ha => jso_take_full key domain Lq hl hq p ops G o hdr0 _ rest hops hg a ha
  have hpre0 := I.hpre () cx0
  obtain ⟨-, hpA, hpH, -, -, hlA, hlH, -⟩ := jso_posI hl hq p (incHeadDraws Vi.pub) (by omega)
  rw [hm] at hpH
  obtain ⟨habsA, hA'⟩ := jso_inc_opAS U tag h64 key domain hs hL Vi Gs p I hIA cx0 epRoot hl hq hv ops G o hdr0 seg rest
    hops hg ios oc t' hacc hsh hcan lg
  obtain ⟨oA⟩ := hA' (hxA _ habsA)
  obtain ⟨habsH, hH'⟩ := jso_inc_opHS U tag h64 key domain hs hL Vi Gs p I hIH cx0 epRoot hl hq hv ops G o hdr0 seg rest
    hops hg ios oc t' hacc hsh hcan lg
  obtain ⟨oH⟩ := hH' (hxH _ habsH)
  have ndA := wr_ndA key domain hs Lq hL (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) hL64 hv U hbij _ hD n lg τP hA 0
    (by rw [jsoPfI_length]; omega) hn
  have sA := wr_rkOpenS_sem U hbij tag Lq h64 key domain hs hL (rkAt ogStage I.pA.rows (hl + 2)) I.nA
    (fun hdr => (jsoAccI Vi hl p 0 hdr).claims.a) _ (rtW (jsoPfI hl hq p).sqs) _ lg τP
    (ndA _ List.mem_cons_self) (hlen _ oA.hpl) oA.hpre (by have h := oA.hcnt; rw [← oA.hrd] at h; exact h)
  have sH := wr_rkOpenS_sem U hbij tag Lq h64 key domain hs hL
    (rkAt ogStage I.pH.rows (hl + (2 + (4 + incHeadDraws Vi.pub)))) I.nH
    (fun hdr => (jsoAccI Vi hl p 0 hdr).claims.h ++ [Vi.lay.logupSumClaim]) _ (rtW (jsoPfI hl hq p).sqs) _ lg τP
    (ndA _ (List.mem_cons_of_mem _ List.mem_cons_self)) (hlen _ oH.hpl) oH.hpre
    (by have h := oH.hcnt; rw [← oH.hrd] at h; exact h)
  have leA := hlen _ oA.hpl
  have leH := hlen _ oH.hpl
  have eH : hl + 2 + 4 + 15 = hl + (2 + (4 + incHeadDraws Vi.pub)) := by omega
  -- the reader link at both windows
  have hlk : ∀ a, hl + (jIncPart p).pre ≤ a → ∀ hdr core ch rs,
      StgRd key domain Lq (fun ch => Vi.bp (incCtx Vi.pub ch)) 15 (hl + 2) (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero)) G τ
        hdr core ch rs →
      ∀ acc t', StageFS.stageSlots (liftH G) (Vi.bp (incCtx Vi.pub ch)) 15 (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero))
          core (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) hdr) = .ok (ch, rs, acc, t') →
        (jsoAccI Vi hl p 0 (τ.take a)).claims.a = acc.claims.a
          ∧ (jsoAccI Vi hl p 0 (τ.take a)).claims.h = acc.claims.h := by
    intro a ha hdr core ch rs hrd acc t2 hacc2
    have e1 : jsoAccI Vi hl p 0 (τ.take a) = rsAccInc Vi (hl + 2) (τ.take (hl + (jIncPart p).pre)) := by
      show rsAccInc Vi (hl + 2) ((τ.take a).take (hl + (jIncPart p).pre)) = _
      rw [List.take_take, min_eq_left ha]
    rw [e1]
    exact ssh_inc_link_ah key domain Vi 15 (hl + 2) (hl + (jIncPart p).pre) hm G τ hdr core ch rs hrd (I.hgt ())
      (fun cx k hk => (I.hgeomL () cx k hk).1)
      (fun cx => by have h := I.hpre () cx; show hl + (p.pre - 3) = _; omega) acc t2 hacc2
  refine ⟨?_, ?_⟩
  · refine ssh_AHAtG U (cxS tag Lq h64) key domain (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) (fun ch => Vi.bp (incCtx Vi.pub ch)) 15 (hl + 2)
      (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero)) ogStage.lc ogStage.h ogStage.Q ogStage.e I.pA.rows I.pH.rows
      ((jsoPfI hl hq p).off 0 + ((jsoPfI hl hq p).part 0).oA) ((jsoPfI hl hq p).off 0 + ((jsoPfI hl hq p).part 0).oH)
      (fun _ _ _ => 0) (jsoAccI Vi hl p 0) G lg τ (fun _ => I.hgt ()) hpA hpH ?_ ?_ ?_
    · rw [htk _ leA]
      intro z hz
      have hv := sA z hz
      simp only [wrOSem, rkOpenS, uxS] at hv
      exact hv
    · rw [htk _ leH, eH]
      intro z hz
      have hv := sH z (List.mem_append_left _ hz)
      simp only [wrOSem, rkOpenS, uxS] at hv
      exact hv
    · intro hdr core ch rs hrd acc t2 hacc2
      exact ⟨(hlk _ hlA hdr core ch rs hrd acc t2 hacc2).1, (hlk _ hlH hdr core ch rs hrd acc t2 hacc2).2⟩
  · intro hdr core ch rs _
    show claimSem U I.pH.rows ogStage.lc ogStage.Q (decodeRows (encGL (K := K) ogStage.lc ogStage.h ogStage.Q) ogStage.e
      (uxG (K := K) (cxS tag Lq h64) ogStage.h I.pH.rows
        (Block.cutO (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) (Block.absAt τ (hl + 2 + 4 + 15)) lg)
        (Block.absAt τ (hl + 2 + 4 + 15)))) Vi.lay.logupSumClaim = _
    rw [← ssh_absAt_take τ _ _ hpH, htk _ leH, eH]
    have hv := sH Vi.lay.logupSumClaim (List.mem_append_right _ List.mem_cons_self)
    simp only [wrOSem, rkOpenS, uxS] at hv
    exact hv

include hops hg hacc hsh hcan in
/-- **AT S, STAGE IN-C'S `M` FUNCTIONALS, IN THE GOOD CASE** (`ClmI.jso_clmI_M` at S): every reading's functionals are
true of the salted mask table at the stage's `M` root (`StgMAt` at `stgMsvG … cxS`). -/
theorem jso_clmI_MS (hm : incHeadDraws Vi.pub = 15) (htag : I.tag = tag) (hkM : Vi.lay.nFunctionals = kM)
    (hxM : ∀ (hd : List (TItem × Dig)) (tM tA : Tr) (fs : List MaskFunctional),
      MaskOkL lrV2 (liftH G) tag (rootFp 9) (rootFp 12) seg.core.maskRoot p.S fs (toMO seg.core.maskOpen) tM tA →
      Block.absAt hd (hl + (2 + 3)) = some seg.core.maskRoot.toList →
      RhXMOkS tag Lq h64 key domain hs hL p.S (hl + (2 + 3)) lg G hd tM seg.core.maskOpen)
    (n : ℕ) (hn : (jsoPfI hl hq p).parts.length ≤ n)
    (hM : ¬ (rtKM key domain hs Lq hL (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) hL64 hv U hbij
      (jsoDIS U tag Lq h64 key domain hs hL Vi hl hq p (incHeadDraws Vi.pub) kM I.pA.rows I.pH.rows I.pX.rows I.nA I.nH
        I.nIn hr) hD).Dm n lg (rtTr key domain Lq (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) G o)) :
    StgMAt U key domain (fun ch => Vi.bp (incCtx Vi.pub ch)) 15 (hl + 2) (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero))
      (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) (stgMsvG U (cxS tag Lq h64) p.S (hl + 2 + 3)) G lg
      (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (ops o)) := by
  set τP := rtTr key domain Lq (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) G o with hτP
  set τ := opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (ops o) with hτ
  have hlen : ∀ (a : ℕ), (τP.take a).length = a → a ≤ τP.length := by
    intro a h
    rw [List.length_take] at h
    omega
  have hpre0 := I.hpre () cx0
  obtain ⟨hpe, -, -, hpM, -, -, -, -⟩ := jso_posI hl hq p (incHeadDraws Vi.pub) (by omega)
  obtain ⟨tM, tA, fs, habsM, hok, hM'⟩ := jso_inc_MS tag h64 key domain hs hL Vi Gs p I htag kM hkM cx0 epRoot hl hq hv
    ops G o hdr0 seg rest hops hg ios oc t' hacc hsh hcan lg
  obtain ⟨oM⟩ := hM' (hxM _ tM tA _ hok habsM)
  have ndM := wr_ndM key domain hs Lq hL (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) hL64 hv U hbij _ hD n lg τP hM 0
    (by rw [jsoPfI_length]; omega) hn
  have sM := wr_rkMaskS_sem U hbij tag Lq h64 key domain hs hL p.S kM (hl + (2 + 3))
    (fun hdr => (jsoAccI Vi hl p 0 hdr).fs ++ (jsoAccI Vi hl p 0 hdr).hostFs) (rtW (jsoPfI hl hq p).sqs) _ lg τP ndM
    (hlen _ oM.hpl) oM.hpre (by have h := oM.hk; rw [← oM.hrd] at h; exact h)
  have leM := hlen _ oM.hpl
  refine ssh_MAtG U (cxS tag Lq h64) key domain (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) (fun ch => Vi.bp (incCtx Vi.pub ch)) 15 (hl + 2)
    (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero)) p.S (hl + (2 + 3))
    ((jsoPfI hl hq p).off 0 + ((jsoPfI hl hq p).part 0).pre) (jsoAccI Vi hl p 0) G lg τ (fun _ => I.hgt ()) (by omega)
    hpM ?_ ?_
  · rw [jso_take_full key domain Lq hl hq p ops G o hdr0 _ rest hops hg _ leM]
    exact sM
  · intro hdr core ch rs hrd acc t2 hacc2
    have e1 : jsoAccI Vi hl p 0 (τ.take ((jsoPfI hl hq p).off 0 + ((jsoPfI hl hq p).part 0).pre))
        = rsAccInc Vi (hl + 2) (τ.take (hl + (jIncPart p).pre)) := by
      show rsAccInc Vi (hl + 2) ((τ.take ((jsoPfI hl hq p).off 0 + ((jsoPfI hl hq p).part 0).pre)).take
        (hl + (jIncPart p).pre)) = _
      rw [List.take_take, hpe, min_self]
    rw [e1]
    exact ssh_inc_link key domain Vi 15 (hl + 2) (hl + (jIncPart p).pre) hm G τ hdr core ch rs hrd (I.hgt ())
      (fun cx k hk => (I.hgeomL () cx k hk).1)
      (fun cx => by have h := I.hpre () cx; show hl + (p.pre - 3) = _; omega) acc t2 hacc2

/-- **The endpoint claims' semantics at S with the `.out` half met**: `SWEp.endpointClaimS` on `.inp` (and `.a`, `.h`),
the claim's own value on `.out`. -/
noncomputable def jsoCsvES (hrS : 32 + 8 * 6 ≤ Lq) : StgVw Lq → Block.Cm → Block.ZClaim → K
  | _, .out, z => z.value.toK U
  | v, _, z => endpointClaimS tag Lq h64 key domain hs hL hrS U v z

include hops hg hacc hsh hcan in
/-- **AT S, STAGE IN-C'S INPUT-ENDPOINT CLAIMS, IN THE GOOD CASE** (`ClmI.jso_clmI_Ep` at S): every reading's slot
`.inp` claims are true of the decoded checked salted endpoint matrix at the input root (`StgClaimsEpS` at
`SWEp.endpointClaimS`). -/
theorem jso_clmI_EpS (hm : incHeadDraws Vi.pub = 15) (hRr : I.pX.rows = 6) (hrS : 32 + 8 * 6 ≤ Lq) (hIX : RkPcsAtL U tag lrV2 ogEp I.pX)
    (hcanX : ∀ z ∈ seg.closes, Block.HidingCanon z)
    (hxX : RhXOkCS tag Lq h64 key domain hs hL abRdIn (rkAt ogEp I.pX.rows 1) hr lg G
      ((rtTr key domain Lq (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) G o).take
        ((jsoPfI hl hq p).off 0 + ((jsoPfI hl hq p).part 0).oX)) (seg.closes.headD ZK60.Exec.StageV.IncV.ozk0) epRoot)
    (n : ℕ) (hn : (jsoPfI hl hq p).parts.length ≤ n)
    (hA : ¬ (rtKA key domain hs Lq hL (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) hL64 hv U hbij
      (jsoDIS U tag Lq h64 key domain hs hL Vi hl hq p (incHeadDraws Vi.pub) kM I.pA.rows I.pH.rows I.pX.rows I.nA I.nH
        I.nIn hr) hD).Dm n lg (rtTr key domain Lq (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) G o)) :
    StgClaimsEpS U key domain (fun ch => Vi.bp (incCtx Vi.pub ch)) 15 (hl + 2) (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero))
      (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) (fun _ k => incElog Vi.pub Vi.geo.bLogN k)
      (fun v _ z => endpointClaimS tag Lq h64 key domain hs hL hrS U v z) G lg
      (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (ops o)) := by
  set τP := rtTr key domain Lq (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) G o with hτP
  set τ := opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (ops o) with hτ
  have hlen : ∀ (a : ℕ), (τP.take a).length = a → a ≤ τP.length := by
    intro a h
    rw [List.length_take] at h
    omega
  have hpre0 := I.hpre () cx0
  obtain ⟨-, -, -, -, hpX, -, -, hlX⟩ := jso_posI hl hq p (incHeadDraws Vi.pub) (by omega)
  obtain ⟨oX⟩ := jfx_inc_opXCS U tag h64 key domain hs hL Vi Gs p I hIX I.pX.rows rfl hr cx0 epRoot hl hq hv ops G o hdr0 seg rest hops hg
    ios oc t' hacc hsh hcan hcanX lg hxX
  have ndA := wr_ndA key domain hs Lq hL (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) hL64 hv U hbij _ hD n lg τP hA 0
    (by rw [jsoPfI_length]; omega) hn
  have s0 := ssh_ebOpenS_sem U hbij tag Lq h64 key domain hs hL abRdIn (rkAt ogEp I.pX.rows 1) hr I.nIn
    (fun hdr => rkPend (jsoAccI Vi hl p) 0 hdr ++ (jsoAccI Vi hl p 0 hdr).claims.inp) _ (rtW (jsoPfI hl hq p).sqs) _ lg
    τP (ndA _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))) (hlen _ oX.hpl) oX.hpre
    (by have h := oX.hcnt; rw [← oX.hrd] at h; exact h)
  have leX := hlen _ oX.hpl
  have hg0 : rkAt ogEp I.pX.rows 1 = rkAt ogEp 6 1 := by rw [hRr]
  have hIOC : StgClaimsIOC U key domain Vi 15 (hl + 2) (hl + (jIncPart p).pre)
      (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) (jsoCsvES U tag h64 key domain hs hL hrS) G lg τ := by
    intro hdr core ch rs hrd k q hkq
    refine ⟨fun z hz => ?_, fun z _ => rfl⟩
    have hz0 : z ∈ rkPend (jsoAccI Vi hl p) 0 (τP.take ((jsoPfI hl hq p).off 0 + ((jsoPfI hl hq p).part 0).oX))
        ++ (jsoAccI Vi hl p 0 (τP.take ((jsoPfI hl hq p).off 0 + ((jsoPfI hl hq p).part 0).oX))).claims.inp := by
      show z ∈ [] ++ (rsAccInc Vi (hl + 2) ((τP.take ((jsoPfI hl hq p).off 0 + ((jsoPfI hl hq p).part 0).oX)).take
        (hl + (jIncPart p).pre))).claims.inp
      rw [List.take_take, min_eq_left hlX, ← jso_take_full key domain Lq hl hq p ops G o hdr0 _ rest hops hg _
        (le_trans hlX leX)]
      exact List.mem_append_right _ hz
    have hv := s0 z hz0
    rw [wrOSem_ebEpS tag Lq h64 key domain hs hL U _ 6 hg0 hr hrS] at hv
    have habs0 := ssh_rd_absAt key domain (fun ch => Vi.bp (incCtx Vi.pub ch)) 15 (hl + 2)
      (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero)) G τ hdr core ch rs hrd (I.hgt ()) k q hkq 1 (by omega)
    rw [← ssh_absAt_take τ _ 1 hpX, jso_take_full key domain Lq hl hq p ops G o hdr0 _ rest hops hg _ leX] at habs0
    show claimSem U 6 8 256 (epUxVS (K := K) tag Lq h64 key domain hs hL 6 hrS
      (stgVw (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) lg _)) z = _
    rw [epUxVS_view tag Lq h64 key domain hs hL 6 hrS, exUxS_hdr tag Lq h64 key domain hs hL abRdIn 11 1 6 (2 ^ 11) hrS _ _ _ habs0]
    exact hv
  have hios := ssh_iosOfIOC U key domain Vi 15 (hl + 2) (hl + (jIncPart p).pre) hm
    (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) (fun _ k => incElog Vi.pub Vi.geo.bLogN k) (fun _ _ => rfl)
    (jsoCsvES U tag h64 key domain hs hL hrS) G lg τ (I.hgt ()) (fun cx k hk => (I.hgeomL () cx k hk).1)
    (fun cx => by have h := I.hpre () cx; show hl + (p.pre - 3) = _; omega) hIOC
  intro hdr core ch rs hrd k q hkq r df hr' hdf q' hq' hio
  have h := hios hdr core ch rs hrd k q hkq r df hr' hdf q' hq' (Or.inl hio)
  obtain ⟨c, z⟩ := q'
  cases hio
  exact h

include hU hops hg hacc hsh hcan in
/-- **AT S, STAGE IN-C'S OPENING FACTS IN THE GOOD CASE** (`SWOpen.JcsOpenInOkG` at S's extractor `cxS` and endpoint
semantics `SWEp.endpointClaimS`): with no doomed `M` and no doomed `opA` entrant at `OpnDS.jsoDIS` and the four salted
extraction facts, IN-C's `A` / `H` claims, `M` functionals, LogUp sum claim and input-endpoint claims are true of the
salted extracted data on the full stage transcript. -/
theorem jso_clmIS (hm : incHeadDraws Vi.pub = 15) (hRr : I.pX.rows = 6) (hrS : 32 + 8 * 6 ≤ Lq) (hIA : RkPcsAtL U tag lrV2 ogStage I.pA)
    (hIH : RkPcsAtL U tag lrV2 ogStage I.pH) (hIX : RkPcsAtL U tag lrV2 ogEp I.pX)
    (hcanX : ∀ z ∈ seg.closes, Block.HidingCanon z) (htag : I.tag = tag) (hkM : Vi.lay.nFunctionals = kM)
    (hxA : ∀ hd : List (TItem × Dig), Block.absAt hd (hl + 2) = some seg.core.aRoot.toList →
      RhXOkS tag Lq h64 key domain hs hL (rkAt ogStage I.pA.rows (hl + 2)) lg G hd seg.core.aOpen seg.core.aRoot)
    (hxH : ∀ hd : List (TItem × Dig), Block.absAt hd (hl + (2 + (4 + incHeadDraws Vi.pub))) = some seg.core.hRoot.toList →
      RhXOkS tag Lq h64 key domain hs hL (rkAt ogStage I.pH.rows (hl + (2 + (4 + incHeadDraws Vi.pub)))) lg G hd
        seg.core.hOpen seg.core.hRoot)
    (hxX : RhXOkCS tag Lq h64 key domain hs hL abRdIn (rkAt ogEp I.pX.rows 1) hr lg G
      ((rtTr key domain Lq (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) G o).take
        ((jsoPfI hl hq p).off 0 + ((jsoPfI hl hq p).part 0).oX)) (seg.closes.headD ZK60.Exec.StageV.IncV.ozk0) epRoot)
    (hxM : ∀ (hd : List (TItem × Dig)) (tM tA : Tr) (fs : List MaskFunctional),
      MaskOkL lrV2 (liftH G) tag (rootFp 9) (rootFp 12) seg.core.maskRoot p.S fs (toMO seg.core.maskOpen) tM tA →
      Block.absAt hd (hl + (2 + 3)) = some seg.core.maskRoot.toList →
      RhXMOkS tag Lq h64 key domain hs hL p.S (hl + (2 + 3)) lg G hd tM seg.core.maskOpen)
    (hM : ¬ (rtKM key domain hs Lq hL (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) hL64 hv U hbij
      (jsoDIS U tag Lq h64 key domain hs hL Vi hl hq p (incHeadDraws Vi.pub) kM I.pA.rows I.pH.rows I.pX.rows I.nA I.nH
        I.nIn hr) hD).Dm (jsoPfI hl hq p).parts.length lg (rtTr key domain Lq (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) G o))
    (hA : ¬ (rtKA key domain hs Lq hL (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) hL64 hv U hbij
      (jsoDIS U tag Lq h64 key domain hs hL Vi hl hq p (incHeadDraws Vi.pub) kM I.pA.rows I.pH.rows I.pX.rows I.nA I.nH
        I.nIn hr) hD).Dm (jsoPfI hl hq p).parts.length lg (rtTr key domain Lq (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) G o)) :
    JcsOpenInOkG U (cxS tag Lq h64) (endpointClaimS tag Lq h64 key domain hs hL hrS U) key domain hs hL Vi (hl + 2) ogStage.lc ogStage.h ogStage.Q ogStage.e I.pA.rows I.pH.rows p.S
      G lg (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (ops o)) := by
  obtain ⟨hAH, hlsc⟩ := jso_clmI_AHS U hbij tag h64 hL64 key domain hs hL Vi Gs p I hr kM cx0 epRoot hl hq hv hD ops G o
    hdr0 seg rest hops hg ios oc t' hacc hsh hcan lg hm hIA hIH hxA hxH _ le_rfl hA
  exact ⟨⟨hAH, jso_clmI_MS U hbij tag h64 hL64 key domain hs hL Vi Gs p I hr kM cx0 epRoot hl hq hv hD ops G o hdr0 seg rest
      hops hg ios oc t' hacc hsh hcan lg hm htag hkM hxM _ le_rfl hM, hlsc⟩,
    jso_clmI_EpS U hbij tag h64 hL64 key domain hs hL Vi Gs p I hr kM cx0 epRoot hl hq hv hD ops G o hdr0 seg rest hops hg
      ios oc t' hacc hsh hcan lg hm hRr hrS hIX hcanX hxX _ le_rfl hA⟩

end Clm

/-! ## 3. Non-vacuity -/

section NonVac

/-- The component's non-vacuity: `jsoCsvES` reads every `.out` claim as its value; the conclusion `JcsOpenInOkG` at
`cxS` and `endpointClaimS` holds off the readings (the empty transcript); failure control: the per-window `A` fact is
refutable (`OpenEv.jcsoe_C_fail`). -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := ¬ Block.ClaimsTrue (0 : GF) (fun _ _ => 1) { a := [⟨[], Fp2.zero⟩] }
  honestAccepts _ := ∀ (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ 2 ^ 20) (Vi : IncV) (G : QB (2 ^ 20) → Dig) (v : StgVw (2 ^ 20))
    (z : Block.ZClaim),
    jsoCsvES (0 : GF) MTag.legacy (by norm_num) none domain hs hL (by norm_num) v .out z = z.value.toK (0 : GF)
      ∧ JcsOpenInOkG (0 : GF) (cxS MTag.legacy (2 ^ 20) (by norm_num))
        (endpointClaimS MTag.legacy (2 ^ 20) (by norm_num) none domain hs hL (by norm_num) (0 : GF)) none domain hs hL
        Vi 0 0 0 0 0 0 0 0 G [] []

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.OpenEv.jcsoe_C_fail, fun domain hs hL Vi G _ _ =>
    ⟨rfl, jcsOpenInOkG_nil (0 : GF) _ _ none domain hs hL Vi 0 0 0 0 0 0 0 0 G []⟩⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.OpnClS
