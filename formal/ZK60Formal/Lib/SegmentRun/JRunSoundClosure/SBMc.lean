/-
Profile J v2 (D109), the J7 bundle at S, ruling J7b-3 (a), the `M` window core, part 3: **`M`'s cover on J generic in
the later chain, the leaf rule and the column extractor** (twins of `JBlockM.jm_alt`, `jm_sem`, `jm_cover`).

The extraction enters through one named link, `MExtL lr cx tag S … A Xm`: outside an extraction-failure event `Xm`,
every accepted `M` column (index below `mQ`, `2·S + 4` words, a path of length `12`, the leaf check of rule `lr` at
`M`'s root) is the column `cx` extracts at the root's bytes from the prover's log cut at the root's first absorption.
It is a deterministic fact of each instance, proved there:

* **`mExtL_v1`**: at v1 (`lrV1`, `cxV1`, `Xm := JBlockM.EvXJ … 256 12 A`), from `Link.opensV_of_exec` and
  `JBlockM.blockVJ_queries` (`colXJ_of_col`'s argument);
* at S (`lrV2`, `cxS`, the salted extraction failure): the next part.

* **`jm_altG`**: on an acceptance at `JAccWG LC` with `M`'s check `maskFieldR lr`, outside `Xm`, `GMJG ∨ EvMJG`;
* **`jm_semG`**: `GMJG` makes every functional true of `msX` when `msX` reads `SWExt.colsG cx` at the statement's cut;
* **`jm_coverG`**: `∃ acceptance ∧ ¬ MTrue` gives `EvMJG ∨ Xm`.

v1: at `LC := laterChain`, `lr := lrV1`, `cx := cxV1 pr.tag L h64`, `Xm := EvXJ`, the events are `EvMJ` (`SBMj.evMJG_v1`),
the acceptance is `JAccW` (`SBVer.jAccW_eqG`), `maskFieldR lrV1 = maskField` (`LeafRuleV1Eq.maskFieldR_eqV1`), and the link
holds (`mExtL_v1`).

No premise carries a conclusion (`hext` is proved at each instance); no probability bound; the constant is untouched.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `SWExt`'s.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBMj
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SBMc

open ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.J.Blk
open ZK60.Circuit (gP GF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWExt (ColEx cxV1 colsG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBVer (LaterCh JBlockAccG JAccWG)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule maskFieldR colLeafR lrV1)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBMk (maskL_subSt_of_ok')
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBMj
open scoped ENNReal

/-! ## 1. The extraction link -/

section Link

variable {L : ℕ}

/-- **`M`'s extraction link at leaf rule `lr` and extractor `cx`**, outside the event `Xm`. -/
def MExtL (lr : LeafRule) (cx : ColEx L) (tag : MTag) (S : ℕ) (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L) (A : OC (QB L) Dig JOut)
    (Xm : (QB L → Dig) → Prop) : Prop :=
  ∀ G, ¬ Xm G → ∀ j, j < mQ → j < (A.run G).2.maskOpen.columns.length →
    ((A.run G).2.maskOpen.columns.getD j ⟨0, [], zeroDig, []⟩).col.length = 2 * S + 4 →
    ((A.run G).2.maskOpen.columns.getD j ⟨0, [], zeroDig, []⟩).path.length = 12 →
    verifyPath (liftH G) tag (A.run G).2.maskRoot ((A.run G).2.maskOpen.columns.getD j ⟨0, [], zeroDig, []⟩).j
      (colLeafR lr (liftH G) tag ((A.run G).2.maskOpen.columns.getD j ⟨0, [], zeroDig, []⟩).col
        ((A.run G).2.maskOpen.columns.getD j ⟨0, [], zeroDig, []⟩).salt)
      ((A.run G).2.maskOpen.columns.getD j ⟨0, [], zeroDig, []⟩).path = true →
    cx 12 (2 * S + 4) (cutO (absOfC (chainEncB key domain hs L hL)) (some (A.run G).2.maskRoot.toList) (A.runLog G).2)
        (some (A.run G).2.maskRoot.toList) ((A.run G).2.maskOpen.columns.getD j ⟨0, [], zeroDig, []⟩).j
      = ((A.run G).2.maskOpen.columns.getD j ⟨0, [], zeroDig, []⟩).col

/-- **The link at v1**: outside `JBlockM.EvXJ … 256 12 A`, v1's extractor returns every accepted column. -/
theorem mExtL_v1 (tag : MTag) (h64 : 64 ≤ L) (S : ℕ) (hrowsM : 8 * (2 * S + 4) ≤ L) (key : Option Dig)
    (domain : List UInt8) (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)
    (A : OC (QB L) Dig JOut) :
    MExtL lrV1 (cxV1 tag L h64) tag S key domain hs hL A (EvXJ tag L h64 key domain hs hL 256 12 A) := by
  intro G hX j hj hjl hcl hpl hv
  set c := (A.run G).2.maskOpen.columns.getD j ⟨0, [], zeroDig, []⟩ with hc
  have hfit : 8 * c.col.length ≤ L := by rw [hcl]; exact hrowsM
  have hop := Link.opensV_of_exec tag L h64 G 12 (A.run G).2.maskRoot c.j c.col hfit c.salt c.path hpl hv
  have hq := blockVJ_queries tag L h64 256 12 A G _
    (Link.mem_colsV L 256 _ j (by have e : mQ = 256 := rfl; omega) hjl hfit) hpl
  have he : (Link.merkleEncV tag L h64).extractCol (cutAt (absD (chainEncB key domain hs L hL)) (A.run G).2.maskRoot
      (A.runLog G).2) 12 c.j (A.run G).2.maskRoot = some ⟨c.col, hfit⟩ := by
    by_contra hne
    exact hX ⟨_, List.mem_singleton_self _, 12, c.j, ⟨⟨c.col, hfit⟩, c.salt, c.path⟩, hop, hq, hne⟩
  rw [cutAt_absD] at he
  unfold cxV1 Link.colXc
  rw [Option.bind_some, digOf?_toList]
  simp only
  show (Option.map Subtype.val ((Link.merkleEncV tag L h64).extractCol (cutAt (absOfC (chainEncB key domain hs L hL))
    (A.run G).2.maskRoot.toList (A.runLog G).2) 12 c.j (A.run G).2.maskRoot)).getD [] = c.col
  rw [he]
  rfl

end Link

/-! ## 2. The cover -/

section Alt

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K) (hU : U ^ 2 = algebraMap GF K 7)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
variable {L : ℕ} (LC : (HIn → Dig) → LaterCh) (lr : LeafRule) (cx : ColEx L)

omit [DecidableEq K] in
include hU in
/-- **`hexec` for `M` at any later chain, leaf rule and extractor** (twin of `JBlockM.jm_alt`). -/
theorem jm_altG {SrcC FP : Type} {J : JParams SrcC FP} (pr : JMProf J) (hL20 : 2 ^ 20 ≤ L)
    (hL64 : L < 2 ^ 64) (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (k : ℕ) (hPm : J.P.maskVerify = maskFieldR lr pr.tag pr.S)
    (hgt : J.P.geom.slots.length = J.P.geom.terms.length)
    (hgeomL : ∀ j, j < J.P.geom.slots.length → 1 ≤ (slotShape J.P j).2.2
      ∧ 56 + 16 * ((slotShape J.P j).2.2 + 1) ≤ L ∧ 55 + 16 * slotTerms J.P j ≤ L)
    (A : OC (QB L) Dig JOut) (Xm : (QB L → Dig) → Prop) (hext : MExtL lr cx pr.tag pr.S key domain hs hL A Xm)
    (G : QB L → Dig) (bga : Fp2 × Fp2 × Fp2)
    (rs : List SlotRec) (acc : Acc) (hw : JAccWG LC key domain J k pr.hdrLen G (A.run G) bga rs acc)
    (hcs : CoreCanon (A.run G).2 ∧ CoreShape J.P.geom (A.run G).2) (hsq : Link.sqN (A.run G).1.1 = pr.hdrSq)
    (hX : ¬ Xm G) :
    GMJG U pr L cx key domain hs hL A G ∨ EvMJG U hbij pr L cx key domain hs hL A G := by
  by_cases hg : GMJG U pr L cx key domain hs hL A G
  · exact Or.inl hg
  right
  obtain ⟨tM, tA, R⟩ := run_accJG LC pr lr hL20 hL64 key domain hs hL k hPm hgt hgeomL G (A.run G) bga rs acc hw hcs hsq
  have hlen : (A.run G).1.1.length = pr.hdrLen := hw.1.1
  have hroots := rootsAtJ_trace (liftH G) J.srcA J.srcH (A.run G).2 (A.run G).1.1
    (fullOps J.P 0 (A.run G).2.slots) (Tr.newKeyed (liftH G) domain key)
  simp only [rootsAtJ, rootsOf, hlen, Prod.mk.injEq] at hroots
  have habsM : absAt (jSlotTrace J key domain G (A.run G)) (pr.hdrLen + 3 + 3)
      = some (A.run G).2.maskRoot.toList := hroots.2.1
  have hDm : DmJG U pr L cx key domain hs hL (A.runLog G).2 (jSlotTrace J key domain G (A.run G))
      = Link.mDataOf U pr.S J.P.nFunctionals (acc.fs ++ acc.hostFs)
        (colsMG cx key domain hs hL pr.S (pr.hdrLen + 3) (A.runLog G).2 (jSlotTrace J key domain G (A.run G))) := by
    unfold DmJG
    rw [R.rd]
  have hch : chJ pr L key domain hs hL G (A.run G)
      = jSlotTrace J key domain G (A.run G) ++ opTrace (liftH G) tM (Link.stpsOps (Link.mStps pr.S (A.run G).2.maskOpen))
        ++ [] := by
    rw [List.append_nil]
    exact R.chain
  have hcols : ∀ (j : Fin mQ)
      (hj : (Link.idxOf mDom mQ (Link.sqDs (liftH G) (runOps (liftH G) tM
        (Link.stpsOps (Link.mPre pr.S (A.run G).2.maskOpen))) 64)).getD j 0 < 2 ^ 12),
      colsMG cx key domain hs hL pr.S (pr.hdrLen + 3) (A.runLog G).2 (jSlotTrace J key domain G (A.run G))
          ⟨(Link.idxOf mDom mQ (Link.sqDs (liftH G) (runOps (liftH G) tM
            (Link.stpsOps (Link.mPre pr.S (A.run G).2.maskOpen))) 64)).getD j 0, hj⟩
        = ((A.run G).2.maskOpen.columns.getD j ⟨0, [], zeroDig, []⟩).col := by
    intro j hj
    obtain ⟨-, -, -, idx', hidx', hcl', hco'⟩ := R.mok
    have hidxe : idx' = Link.idxOf mDom mQ (Link.sqDs (liftH G) (runOps (liftH G) tM
        (Link.stpsOps (Link.mPre pr.S (A.run G).2.maskOpen))) 64) := by
      rw [Link.runOps_mPre]
      rw [Link.challengeIndices_sqDs (liftH G) mQ mDom _ (by decide) (by decide)] at hidx'
      simp only [Option.some.injEq, Prod.mk.injEq] at hidx'
      exact hidx'.1.symm
    have hjl : (j : ℕ) < (toMO (A.run G).2.maskOpen).columns.length := by
      rw [hcl', hidxe, Link.idxOf_length, Link.sqDs_length]
      have := j.isLt
      have e : mQ = 256 := rfl
      omega
    have hjl' : (j : ℕ) < (A.run G).2.maskOpen.columns.length := by
      have e : (toMO (A.run G).2.maskOpen).columns.length = (A.run G).2.maskOpen.columns.length :=
        List.length_map _
      rw [← e]
      exact hjl
    have hc := hco' j hjl
    rw [Link.getD_toMO] at hc
    have hj1 : ((A.run G).2.maskOpen.columns.getD j ⟨0, [], zeroDig, []⟩).j
        = (Link.idxOf mDom mQ (Link.sqDs (liftH G) (runOps (liftH G) tM
          (Link.stpsOps (Link.mPre pr.S (A.run G).2.maskOpen))) 64)).getD j 0 := by
      rw [← hidxe]
      exact hc.1
    rw [colsMG_root cx key domain hs hL pr.S (pr.hdrLen + 3) _ _ _ habsM]
    show cx 12 (2 * pr.S + 4) _ _ ((Link.idxOf mDom mQ (Link.sqDs (liftH G) (runOps (liftH G) tM
      (Link.stpsOps (Link.mPre pr.S (A.run G).2.maskOpen))) 64)).getD j 0) = _
    rw [← hj1]
    exact hext G hX j j.isLt hjl' hc.2.1 hc.2.2.1 hc.2.2.2.1
  obtain ⟨r1, r2, r3⟩ := maskL_subSt_of_ok' U hU hbij lr (liftH G) pr.tag (A.run G).2.maskRoot pr.S
    (acc.fs ++ acc.hostFs) (A.run G).2.maskOpen hcs.1.2.1 tM tA R.mok pr.W
    (by rw [R.cM]; exact pr.W_r0 _ rfl)
    (by rw [Link.ctr_squeeze _ _ _ R.cM]; exact pr.W_r1 _ rfl)
    (by
      rw [Link.ctr_runOps (liftH G) ((tM.squeeze (liftH G)).2.absorb (liftH G) Block.labMaskQ
        ((A.run G).2.maskOpen.q.flatMap Fp2.toBytes)) _ (pr.cM + 1) (Link.ctr_squeeze (liftH G) tM pr.cM R.cM),
        Link.sqN_replicate]
      exact pr.W_r2 _ (by omega))
    (jSlotTrace J key domain G (A.run G)) [] R.remM J.P.nFunctionals R.nf
    (DmJG U pr L cx key domain hs hL (A.runLog G).2) _ hDm hcols
  rw [R.len] at r1 r2 r3
  refine ⟨⟨by rw [hch]; exact r1, by rw [hch]; exact r2, hg⟩, ?_⟩
  rw [hch]
  exact r3

omit [DecidableEq K] in
/-- **`hsem` for `M` at any later chain, leaf rule and extractor** (twin of `JBlockM.jm_sem`): `GMJG` makes every
functional true of `msX` when `msX` reads `SWExt.colsG cx` at the statement's cut and root. -/
theorem jm_semG {SrcC FP : Type} {J : JParams SrcC FP} (pr : JMProf J) (hL20 : 2 ^ 20 ≤ L)
    (hL64 : L < 2 ^ 64) (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (k : ℕ) (hPm : J.P.maskVerify = maskFieldR lr pr.tag pr.S)
    (hgt : J.P.geom.slots.length = J.P.geom.terms.length)
    (hgeomL : ∀ j, j < J.P.geom.slots.length → 1 ≤ (slotShape J.P j).2.2
      ∧ 56 + 16 * ((slotShape J.P j).2.2 + 1) ≤ L ∧ 55 + 16 * slotTerms J.P j ≤ L)
    (msX : Cuts3 L → RootsO → List (ℕ × List Fp2) → K)
    (hms : ∀ cu rt ts, msX cu rt ts = Link.msOfTab U pr.S (colsG cx pr.S cu.2.1 rt.2.1) ts)
    (A : OC (QB L) Dig JOut) (G : QB L → Dig) (bga : Fp2 × Fp2 × Fp2)
    (rs : List SlotRec) (acc : Acc) (hw : JAccWG LC key domain J k pr.hdrLen G (A.run G) bga rs acc)
    (hcs : CoreCanon (A.run G).2 ∧ CoreShape J.P.geom (A.run G).2) (hsq : Link.sqN (A.run G).1.1 = pr.hdrSq)
    (gm : GMJG U pr L cx key domain hs hL A G) :
    MTrue U (msX (cutsOf key domain hs hL A G) (rootsOf (A.run G).2)) (acc.fs ++ acc.hostFs) := by
  obtain ⟨tM, tA, R⟩ := run_accJG LC pr lr hL20 hL64 key domain hs hL k hPm hgt hgeomL G (A.run G) bga rs acc hw hcs hsq
  have hlen : (A.run G).1.1.length = pr.hdrLen := hw.1.1
  have hroots := rootsAtJ_trace (liftH G) J.srcA J.srcH (A.run G).2 (A.run G).1.1
    (fullOps J.P 0 (A.run G).2.slots) (Tr.newKeyed (liftH G) domain key)
  simp only [rootsAtJ, rootsOf, hlen, Prod.mk.injEq] at hroots
  have habsM : absAt (jSlotTrace J key domain G (A.run G)) (pr.hdrLen + 3 + 3)
      = some (A.run G).2.maskRoot.toList := hroots.2.1
  have htkM : (chJ pr L key domain hs hL G (A.run G)).take pr.aM = jSlotTrace J key domain G (A.run G) := by
    rw [R.chain, List.take_left' R.len]
  have hc' := colsMG_cuts cx key domain hs hL pr.S (pr.hdrLen + 3) A G (jSlotTrace J key domain G (A.run G)) habsM
  unfold GMJG DmJG at gm
  rw [htkM, R.rd, hc'] at gm
  intro mf hmf
  rw [hms]
  exact Link.mGood_mTrue' U pr.S _ J.P.nFunctionals R.nf _ gm mf hmf

omit [DecidableEq K] in
include hU in
/-- **THE PER-KIND COVER FOR `M` AT ANY LATER CHAIN, LEAF RULE AND EXTRACTOR** (twin of `JBlockM.jm_cover`): on an
acceptance at `JAccWG LC` with `M`'s check `maskFieldR lr`, if `M`'s functionals are false of the table `msX` reads
(`SWExt.colsG cx` at the statement's cut), then `EvMJG` or the extraction failure `Xm`. -/
theorem jm_coverG {SrcC FP : Type} {J : JParams SrcC FP} (pr : JMProf J) (hL20 : 2 ^ 20 ≤ L)
    (hL64 : L < 2 ^ 64) (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (k : ℕ) (hPm : J.P.maskVerify = maskFieldR lr pr.tag pr.S)
    (hgt : J.P.geom.slots.length = J.P.geom.terms.length)
    (hgeomL : ∀ j, j < J.P.geom.slots.length → 1 ≤ (slotShape J.P j).2.2
      ∧ 56 + 16 * ((slotShape J.P j).2.2 + 1) ≤ L ∧ 55 + 16 * slotTerms J.P j ≤ L)
    (msX : Cuts3 L → RootsO → List (ℕ × List Fp2) → K)
    (hms : ∀ cu rt ts, msX cu rt ts = Link.msOfTab U pr.S (colsG cx pr.S cu.2.1 rt.2.1) ts)
    (A : OC (QB L) Dig JOut) (Xm : (QB L → Dig) → Prop) (hext : MExtL lr cx pr.tag pr.S key domain hs hL A Xm)
    (hdec : ∀ G : QB L → Dig, JBlockAccG LC key domain J k pr.hdrLen G (A.run G) →
      CoreCanon (A.run G).2 ∧ CoreShape J.P.geom (A.run G).2)
    (hsq : ∀ G : QB L → Dig, JBlockAccG LC key domain J k pr.hdrLen G (A.run G) →
      Link.sqN (A.run G).1.1 = pr.hdrSq) :
    ∀ G, (∃ bga rs acc, JAccWG LC key domain J k pr.hdrLen G (A.run G) bga rs acc
        ∧ ¬ MTrue U (msX (cutsOf key domain hs hL A G) (rootsOf (A.run G).2)) (acc.fs ++ acc.hostFs)) →
      EvMJG U hbij pr L cx key domain hs hL A G ∨ Xm G := by
  rintro G ⟨bga, rs, acc, hw, hnm⟩
  by_cases hX : Xm G
  · exact Or.inr hX
  left
  have hcs := hdec G hw.1
  have hq := hsq G hw.1
  rcases jm_altG U hU hbij LC lr cx pr hL20 hL64 key domain hs hL k hPm hgt hgeomL A Xm hext G bga rs acc hw hcs hq hX
    with gm | em
  · exact absurd (jm_semG U LC lr cx pr hL20 hL64 key domain hs hL k hPm hgt hgeomL msX hms A G bga rs acc hw hcs hq gm)
      hnm
  · exact em

end Alt

/-! ## Non-vacuity -/

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := SWExt.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := SWExt.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.SBMc
