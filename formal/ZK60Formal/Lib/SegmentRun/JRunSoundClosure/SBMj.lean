/-
Profile J v2 (D109), the J7 bundle at S, ruling J7b-3 (a), the `M` window core, part 2: **`M`'s data and chain event
on J's chain, generic in the column extractor, and what an acceptance at any later chain and any leaf rule gives.**

J6's `M` objects (`JBlockM.DmJ`, `GMJ`, `EvMJ`) read `M`'s table through v1's two-query leaf (`Link.colsM`, `colX`).
Here the table is read through a column extractor `cx : SWExt.ColEx L` (S: `SWExt.cxS`), on the same chain (`chJ`, the
same step rule `JMProf.W`: the chain is leaf-free), and the acceptance is `SBVer.JAccWG LC` (any later chain) with `M`'s
check `maskFieldR lr` (any leaf rule; S: `SBPar.jPkR_hPm`).

* **`colsMG`** (the table at the root the header absorbs at `hdrLen + 3`), `colsMG_v1` (`= Link.colsM` at `cxV1`);
* **`DmJG`**, **`GMJG`**, **`EvMJG`**, with `dmJG_v1`, `gMJG_v1`, `evMJG_v1` (`= DmJ`, `GMJ`, `EvMJ` at `cxV1`);
* `colsMG_root`: on a header absorbing the root `r` at `hdrLen + 3`, the table is `cx` at `r`'s bytes and the log cut at
  `r`'s first absorption; `colsMG_cuts`: that is `SWExt.colsG cx` at the statement's cuts (`cutsOf`, `rootsOf`);
* `slotsAccJ_of_jAccWG` (twin of `JBlk.slotsAccJ_of_jAccW`), **`RunAccJL`**, **`run_accJG`** (twins of `RunAccJ`,
  `run_accJ` at `JAccWG LC` and `maskFieldR lr`, with `MaskOkL lr`).

No premise carries a conclusion; no probability bound; the constant is untouched.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `SWExt`'s (the salted extractor reads a column logged in order; on the
empty log it extracts nothing).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBMk
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWExt
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBVer
import ZK60Formal.JBlockM
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SBMj

open ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.J.Blk
open ZK60.Circuit (gP GF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWExt (ColEx cxV1 colsG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBVer (LaterCh JBlockAccG JAccWG)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule maskFieldR)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RtIncLJ (MaskOkL)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBMk (maskOkL_of_field)
open scoped ENNReal

/-! ## 1. `M`'s table at an extractor -/

section Tab

variable {L : ℕ} (cx : ColEx L) (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
  (hL : (startMsg domain).length ≤ L)

/-- **`M`'s extracted table at the extractor `cx`**: the column at each index, for the root the header absorbs at
`hdrLen + 3`, from the log cut at that root's first absorption (`Link.colsM` at `cx`; columns of `2·S + 4` words). -/
noncomputable def colsMG (S hdrLen : ℕ) (log : List (QB L × Dig)) (hdr : List (TItem × Dig)) :
    Fin (2 ^ 12) → List Fp :=
  fun j => cx 12 (2 * S + 4) (cutO (absOfC (chainEncB key domain hs L hL)) (absAt hdr (hdrLen + 3)) log)
    (absAt hdr (hdrLen + 3)) j

theorem colsMG_v1 (tag : MTag) (h64 : 64 ≤ L) (S hdrLen : ℕ) (log : List (QB L × Dig)) (hdr : List (TItem × Dig)) :
    colsMG (cxV1 tag L h64) key domain hs hL S hdrLen log hdr = Link.colsM tag L h64 key domain hs hL hdrLen log hdr := by
  funext j
  unfold colsMG cxV1 Link.colsM Link.colX Link.colXc Link.rootAt
  rfl

/-- On a header absorbing `r` at `hdrLen + 3`, the table is `cx` at `r`'s bytes. -/
theorem colsMG_root (S hdrLen : ℕ) (log : List (QB L × Dig)) (hdr : List (TItem × Dig)) (r : Dig)
    (hr : absAt hdr (hdrLen + 3) = some r.toList) (j : Fin (2 ^ 12)) :
    colsMG cx key domain hs hL S hdrLen log hdr j
      = cx 12 (2 * S + 4) (cutO (absOfC (chainEncB key domain hs L hL)) (some r.toList) log) (some r.toList) j := by
  unfold colsMG
  rw [hr]

/-- On a header absorbing the core's `M` root at `hdrLen + 3`, the table is `SWExt.colsG cx` at the statement's cut and
root (what `msX` reads at S). -/
theorem colsMG_cuts {α : Type} (S hdrLen : ℕ) (A : OC (QB L) Dig (α × Core)) (G : QB L → Dig)
    (hdr : List (TItem × Dig)) (hr : absAt hdr (hdrLen + 3) = some (A.run G).2.maskRoot.toList) :
    colsMG cx key domain hs hL S hdrLen (A.runLog G).2 hdr
      = colsG cx S (cutsOf key domain hs hL A G).2.1 (rootsOf (A.run G).2).2.1 := by
  funext j
  rw [colsMG_root cx key domain hs hL S hdrLen _ hdr _ hr j]
  rfl

end Tab

/-! ## 2. `M`'s data and chain event at an extractor -/

section Kinds

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
variable {SrcC FP : Type} {J : JParams SrcC FP} (pr : JMProf J) (L : ℕ) (cx : ColEx L) (key : Option Dig)
  (domain : List UInt8) (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)

/-- **`M`'s data at its window at the extractor `cx`** (`JBlockM.DmJ` at `cx`). -/
noncomputable def DmJG (log : List (QB L × Dig)) (hdr : List (TItem × Dig)) :
    MData K (Fin (2 ^ 12)) (Fin pr.S) (Fin (2 * pr.S + 2)) J.P.nFunctionals 512 :=
  Link.mDataOf U pr.S J.P.nFunctionals ((tAccRdJ J.P pr.hdrLen hdr).fs ++ (tAccRdJ J.P pr.hdrLen hdr).hostFs)
    (colsMG cx key domain hs hL pr.S (pr.hdrLen + 3) log hdr)

/-- **`M`'s good predicate at the extractor `cx`** (`JBlockM.GMJ` at `cx`). -/
def GMJG (A : OC (QB L) Dig JOut) (G : QB L → Dig) : Prop :=
  MGood (Link.mEtaE (K := K)) (Link.mOmega (K := K)) 1 1024 1023
    (DmJG U pr L cx key domain hs hL (A.runLog G).2 ((chJ pr L key domain hs hL G (A.run G)).take pr.aM)).wt
    (DmJG U pr L cx key domain hs hL (A.runLog G).2 ((chJ pr L key domain hs hL G (A.run G)).take pr.aM)).val
    (DmJG U pr L cx key domain hs hL (A.runLog G).2 ((chJ pr L key domain hs hL G (A.run G)).take pr.aM)).Ub
    (DmJG U pr L cx key domain hs hL (A.runLog G).2 ((chJ pr L key domain hs hL G (A.run G)).take pr.aM)).u
    (DmJG U pr L cx key domain hs hL (A.runLog G).2 ((chJ pr L key domain hs hL G (A.run G)).take pr.aM)).La
    (DmJG U pr L cx key domain hs hL (A.runLog G).2 ((chJ pr L key domain hs hL G (A.run G)).take pr.aM)).Lb

/-- **`M`'s chain event at the extractor `cx`** (`JBlockM.EvMJ` at `cx`; the chain and step rule are v1's). -/
def EvMJG (A : OC (QB L) Dig JOut) (G : QB L → Dig) : Prop :=
  (pr.aM ≤ (chJ pr L key domain hs hL G (A.run G)).length
      ∧ tRem pr.W ((chJ pr L key domain hs hL G (A.run G)).take pr.aM) = some 0
      ∧ ¬ GMJG U pr L cx key domain hs hL A G)
    ∧ subSt pr.W (maskCSubX U (Equiv.ofBijective _ hbij) Link.mEtaE Link.mOmega pr.S pr.aM
        (DmJG U pr L cx key domain hs hL (A.runLog G).2) (Equiv.refl _) (fun _ => False))
      (chJ pr L key domain hs hL G (A.run G))

variable (h64 : 64 ≤ L)

theorem dmJG_v1 : DmJG U pr L (cxV1 pr.tag L h64) key domain hs hL = DmJ U pr L h64 key domain hs hL := by
  funext log hdr
  unfold DmJG DmJ
  rw [colsMG_v1]

theorem gMJG_v1 (A : OC (QB L) Dig JOut) (G : QB L → Dig) :
    GMJG U pr L (cxV1 pr.tag L h64) key domain hs hL A G = GMJ U pr L h64 key domain hs hL A G := by
  unfold GMJG GMJ
  rw [dmJG_v1]

theorem evMJG_v1 (A : OC (QB L) Dig JOut) (G : QB L → Dig) :
    EvMJG U hbij pr L (cxV1 pr.tag L h64) key domain hs hL A G = EvMJ U hbij pr L h64 key domain hs hL A G := by
  unfold EvMJG EvMJ
  rw [gMJG_v1, dmJG_v1]

end Kinds

/-! ## 3. What an acceptance at any later chain and any leaf rule gives -/

section Run

variable {L : ℕ} (LC : (HIn → Dig) → LaterCh)

/-- **An acceptance at the later chains `LC`, on a canonical core of the shape, is `SlotsAccJ`** (twin of
`JBlk.slotsAccJ_of_jAccW`). -/
theorem slotsAccJ_of_jAccWG {SrcC FP : Type} (key : Option Dig) (domain : List UInt8) (J : JParams SrcC FP)
    (k hdrLen : ℕ) (G : QB L → Dig) (out : JOut) (bga : Fp2 × Fp2 × Fp2) (rs : List SlotRec) (acc : Acc)
    (hw : JAccWG LC key domain J k hdrLen G out bga rs acc) (hcs : CoreCanon out.2 ∧ CoreShape J.P.geom out.2) :
    SlotsAccJ key domain J.P J.srcA J.srcH hdrLen G out bga rs acc := by
  obtain ⟨hacc, hbga, t4, t5, bytes, t', hWl, -, -, -, -⟩ := hw
  obtain ⟨hl, hfit, -⟩ := hacc
  subst hbga
  exact ⟨hl, hfit, hcs.1, hcs.2, t4, blockSlotsJ_of (liftH G) J out.2 _ rs acc t4 hWl⟩

/-- **What J's acceptance gives for `M` at leaf rule `lr`** (`JBlockM.RunAccJ` with `MaskOkL lr`). -/
structure RunAccJL {SrcC FP : Type} {J : JParams SrcC FP} (pr : JMProf J) (lr : LeafRule) (L : ℕ)
    (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (o : JOut) (G : QB L → Dig) (acc : Acc) (tM tA : Tr) : Prop where
  chain : chJ pr L key domain hs hL G o
    = jSlotTrace J key domain G o ++ opTrace (liftH G) tM (Link.stpsOps (Link.mStps pr.S o.2.maskOpen))
  len : (jSlotTrace J key domain G o).length = pr.aM
  nf : (acc.fs ++ acc.hostFs).length = J.P.nFunctionals
  mok : MaskOkL lr (liftH G) pr.tag (rootFp 9) (rootFp 12) o.2.maskRoot pr.S ((acc.fs ++ acc.hostFs).map toMF)
    (toMO o.2.maskOpen) tM tA
  cM : tM.counter = UInt64.ofNat pr.cM
  remM : tRem pr.W (jSlotTrace J key domain G o) = some 0
  rd : tAccRdJ J.P pr.hdrLen (jSlotTrace J key domain G o) = acc

/-- **J's acceptance at the later chains `LC` with `M`'s check `maskFieldR lr`** gives `RunAccJL` (twin of
`JBlockM.run_accJ`; the proof is v1's, the mask acceptance read by `SBMk.maskOkL_of_field`). -/
theorem run_accJG {SrcC FP : Type} {J : JParams SrcC FP} (pr : JMProf J) (lr : LeafRule) (hL20 : 2 ^ 20 ≤ L)
    (hL64 : L < 2 ^ 64) (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (k : ℕ) (hPm : J.P.maskVerify = maskFieldR lr pr.tag pr.S)
    (hgt : J.P.geom.slots.length = J.P.geom.terms.length)
    (hgeomL : ∀ j, j < J.P.geom.slots.length → 1 ≤ (slotShape J.P j).2.2
      ∧ 56 + 16 * ((slotShape J.P j).2.2 + 1) ≤ L ∧ 55 + 16 * slotTerms J.P j ≤ L)
    (G : QB L → Dig) (out : JOut) (bga : Fp2 × Fp2 × Fp2) (rs : List SlotRec) (acc : Acc)
    (hw : JAccWG LC key domain J k pr.hdrLen G out bga rs acc) (hcs : CoreCanon out.2 ∧ CoreShape J.P.geom out.2)
    (hsq : Link.sqN out.1.1 = pr.hdrSq) :
    ∃ tM tA, RunAccJL pr lr L key domain hs hL out G acc tM tA := by
  have hsa := slotsAccJ_of_jAccWG LC key domain J k pr.hdrLen G out bga rs acc hw hcs
  obtain ⟨hacc, hbga, t4, t5, bytes, t', hWl, hnf, hmv, -, -⟩ := hw
  obtain ⟨hlen, hfitH, -⟩ := hacc
  obtain ⟨hcan, hshape⟩ := hcs
  have hd1 : ∀ i, i < out.2.slots.length → 1 ≤ (slotShape J.P i).2.2 :=
    fun i hi => (hgeomL i (by rw [← hshape.1]; exact hi)).1
  subst hbga
  have htM : t4 = runOps (liftH G) (Tr.newKeyed (liftH G) domain key) (jAllOps J.P J.srcA J.srcH out) := by
    have := Link.slotsLoop_tr (liftH G) J.P _ _ _ out.2.slots [] 0 {} _ rs acc t4 (fun i hi => by simpa using hd1 i hi)
      hWl
    rw [this, jHdr_eq, jAllOps, runOps_append, runOps_append]
  rw [hPm] at hmv
  have hMok : MaskOkL lr (liftH G) pr.tag (rootFp 9) (rootFp 12) out.2.maskRoot pr.S
      ((acc.fs ++ acc.hostFs).map toMF) (toMO out.2.maskOpen) t4 t5 :=
    maskOkL_of_field lr pr.tag pr.S (liftH G) out.2.maskRoot (acc.fs ++ acc.hostFs) out.2.maskOpen t4 t5 hmv
  obtain ⟨hfl, hfs⟩ := Link.slots_shape J.P ([], out.2) hshape hgt
  have hX0 : (jAllOps J.P J.srcA J.srcH out).length = pr.aM := by
    simp only [jAllOps, List.length_append, hlen, jRootOps_length, Link.fullOps_length, hfl, JMProf.aM]
  have hsqX : Link.sqN (jAllOps J.P J.srcA J.srcH out) = pr.cM := by
    rw [jAllOps, Link.sqN_append, Link.sqN_append, jRootOps_sq, Link.fullOps_sq, hsq, hfs]
    rfl
  have hfit : ∀ op ∈ Link.stpsOps (vSJ pr out), op.len ≤ L := by
    intro op hop
    rcases mem_vSJ_ops pr out op hop with hop | hop
    · exact jAllOps_fit J.P J.srcA J.srcH out L (by omega) hfitH hshape hgt (fun j hj => (hgeomL j hj).2) op hop
    · have hq : out.2.maskOpen.q.length ≤ 2 ^ 15 := by
        have e : out.2.maskOpen.q.length = 2 * mMsg := hMok.1
        rw [e]
        norm_num [mMsg]
      have hp : out.2.maskOpen.prox.length ≤ 2 ^ 15 := by
        have e : out.2.maskOpen.prox.length = 2 * mMsg := hMok.2.2.1
        rw [e]
        norm_num [mMsg]
      exact Link.mStps_fit pr.S _ hq hp L hL20 op hop
  have hlen20 : (Link.stpsOps (vSJ pr out)).length ≤ 2 ^ 20 := by
    have := pr.hlen
    rw [vSJ_ops_length, hX0]
    unfold JMProf.aM
    omega
  have hokv := stpOK_vSJ pr out hsq hfs
  have hch : chJ pr L key domain hs hL G out
      = opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (Link.stpsOps (vSJ pr out)) := by
    unfold chJ
    rw [headsJ_good pr L out ⟨hlen, hsq, hokv, hfit, hlen20⟩]
    exact Link.cChain_stps L pr.W pr.W_pos pr.W_le key domain hs hL hL64 G _ hokv hfit
  rw [vSJ_trace, ← htM] at hch
  have ht0 : (Tr.newKeyed (liftH G) domain key).counter = UInt64.ofNat 0 := rfl
  have hkM : t4.counter = UInt64.ofNat pr.cM := by
    rw [htM, Link.ctr_runOps _ _ _ 0 ht0, Nat.zero_add, hsqX]
  have hokX : Link.StpOK pr.W (UInt64.ofNat 0) (Link.opsStps (jAllOps J.P J.srcA J.srcH out)) :=
    Link.stpOK_opsStps pr.W 0 _ (fun j hj => by rw [Nat.zero_add]; exact pr.W_lt j (by omega))
  have hpreM : tRem pr.W (jSlotTrace J key domain G out) = some 0 := by
    have := Link.tRem_opTrace_stps_nil pr.W (liftH G) _ (Tr.newKeyed (liftH G) domain key) hokX
    rwa [Link.stpsOps_opsStps] at this
  have hXl : (jSlotTrace J key domain G out).length = pr.aM := by
    unfold jSlotTrace
    rw [opTrace_length]
    exact hX0
  have hrd := tAccRdJ_slotTrace J pr.hdrLen key domain (fun j hj => (hgeomL j hj).1) G out _ rs acc hsa
  exact ⟨t4, t5, ⟨hch, hXl, hnf, hMok, hkM, hpreM, hrd⟩⟩

end Run

/-! ## Non-vacuity -/

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := SWExt.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := SWExt.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.SBMj
