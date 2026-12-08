/-
Profile J v2 (D109), the J7 bundle at S, ruling J7b-3 (a), the `Sc` / `Rel` / `Lk` / `IO` window cores at any later
chain and leaf rule (twins of `WinCvR.goodOJ_acc`, `defCover`, `relCover`, `ioCover`, `lkCover`, `WinCvH.hlpCover`,
`relHCover`, `lkLCover`, `WinCvS.scCover`).

The v1 cores read the acceptance `JAccW` (v1's later chain) and take `hPm : maskVerify = maskField`, but they use
`hPm` ONLY through `goodOJ_acc` (the chain parse `run_accJ`), and the acceptance only through `slotsAccJ_of_jAccW`,
`goodOJ_acc` and the slot loop's run. They never read the mask table. So the twins hold at `SBVer.JAccWG LC` (any
later chain) with `hPm : maskVerify = maskFieldR lr tag S` (any leaf rule; S: `SBPar.jPkR_hPm`), with NO extractor
work: `SBMj.run_accJG` and `SBMj.slotsAccJ_of_jAccWG` replace the two v1 lemmas. Their conclusions are v1's window
events (`WinCvR.EvDefF`, `EvLkF`, `WinCvS.EvScF`), which never read the acceptance, so v1's plug-ins apply unchanged.

* **`goodOJ_accG`**;
* **`AccTJG`** (`AccTJ` at `JAccWG LC`; `accTJ_eqG`: v1's is the instance `laterChain`, `rfl`), **`EvHlpJG`**
  (`evHlpJ_eqG`, `rfl`);
* **`defCoverG`**, **`relCoverG`**, **`ioCoverG`**, **`lkCoverG`**, **`hlpCoverG`**, **`relHCoverG`**,
  **`lkLCoverG`**, **`scCoverG`** at J6's events `SBVer.evRelG LC`, `evIOG LC`, `evLkG LC`, `evScG LC`.

Named premises: the v1 cores' (`hgt`, `hgeomL`, `hdec`, `hsq` at `JBlockAccG LC`, `hlab`, J6's per-outcome facts at
`AccTJG LC`), `hPm` at `maskFieldR lr`; none carries a conclusion. No probability bound; the constant is untouched.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `WinCvH`'s (the narrowed `rel`/`lk` predicates; failure fixture: without
the helper conjunct both predicates are met while the lookup event holds).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBMj
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.WinCvH
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.WinCvS
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SBRc

open ZK60 ZK60.Sound ZK60.Exec
open ZK60.Exec.Block
open ZK60.J ZK60.J.Blk ZK60.J.Run
open ZK60.Circuit (gP GF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinCvR (EvDefF EvLkF evDefF_app)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinCvH (EvHlpJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinCvS (EvScF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinCv (noRekey)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Base (BlkInst4 cut4 jr4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SlotN (blockWinTR_blockWinRN)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBVer (LaterCh JBlockAccG JAccWG evRelG evLkG evIOG evScG)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule maskFieldR)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBMj (run_accJG slotsAccJ_of_jAccWG)

/-! ## 1. The profile's shape from acceptance at any later chain and leaf rule -/

/-- **J's acceptance at the later chains `LC` gives the profile's shape** (twin of `WinCvR.goodOJ_acc`). -/
theorem goodOJ_accG {SrcC FP : Type} {J : JParams SrcC FP} (pr : JMProf J) {L : ℕ} (LC : (HIn → Dig) → LaterCh)
    (lr : LeafRule) (hL20 : 2 ^ 20 ≤ L) (hL64 : L < 2 ^ 64) (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L) (k : ℕ)
    (hPm : J.P.maskVerify = maskFieldR lr pr.tag pr.S) (hgt : J.P.geom.slots.length = J.P.geom.terms.length)
    (hgeomL : ∀ j, j < J.P.geom.slots.length → 1 ≤ (slotShape J.P j).2.2
      ∧ 56 + 16 * ((slotShape J.P j).2.2 + 1) ≤ L ∧ 55 + 16 * slotTerms J.P j ≤ L)
    (G : QB L → Dig) (out : JOut) (bga : Fp2 × Fp2 × Fp2) (rs : List SlotRec) (acc : Acc)
    (hw : JAccWG LC key domain J k pr.hdrLen G out bga rs acc) (hcs : CoreCanon out.2 ∧ CoreShape J.P.geom out.2)
    (hsq : Link.sqN out.1.1 = pr.hdrSq) : GoodOJ pr L out := by
  obtain ⟨tM, tA, Rc⟩ := run_accJG LC pr lr hL20 hL64 key domain hs hL k hPm hgt hgeomL G out bga rs acc hw hcs hsq
  by_contra hg
  have h0 : chJ pr L key domain hs hL G out = [] := by
    unfold chJ headsJ
    rw [ite_eq_right hg]
    rfl
  have h1 := congrArg List.length Rc.chain
  rw [h0, List.length_append, Rc.len] at h1
  have : pr.hdrLen + 8 < pr.aM := by unfold JMProf.aM; omega
  simp only [List.length_nil] at h1
  omega

/-! ## 2. The accepting outcomes and the define covers -/

section Def

variable {K : Type} [Field K] [Algebra GF K] (U : K) {L : ℕ} (LC : (HIn → Dig) → LaterCh)

/-- **The accepting outcomes at the later chains `LC`** (`JBlockRel.AccTJ` at `JAccWG LC`). -/
def AccTJG {SrcC FP : Type} (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L) (J : JParams SrcC FP)
    (k hdrLen : ℕ)
    (F : Cuts3 L → RootsO → (j : ℕ) → Seen → (Fin ((slotShape J.P j).1 + (slotShape J.P j).2.1) → K) → K)
    (csX : Cuts3 L → RootsO → Cm → Block.ZClaim → K) (msX : Cuts3 L → RootsO → List (ℕ × List Fp2) → K)
    (A : OC (QB L) Dig JOut) (G : QB L → Dig) (bga : Fp2 × Fp2 × Fp2) (rs : List SlotRec) (acc : Acc) : Prop :=
  JAccWG LC key domain J k hdrLen G (A.run G) bga rs acc
    ∧ OpenTrue U J.P (csX (cutsOf key domain hs hL A G) (rootsOf (A.run G).2))
      (msX (cutsOf key domain hs hL A G) (rootsOf (A.run G).2)) acc
    ∧ ∀ j r, rs[j]? = some r → r.claimed.toK U
        = cubeSum (F (cutsOf key domain hs hL A G) (rootsOf (A.run G).2) j (seenOf bga rs j))

theorem accTJ_eqG {SrcC FP : Type} (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L) (J : JParams SrcC FP)
    (k hdrLen : ℕ)
    (F : Cuts3 L → RootsO → (j : ℕ) → Seen → (Fin ((slotShape J.P j).1 + (slotShape J.P j).2.1) → K) → K)
    (csX : Cuts3 L → RootsO → Cm → Block.ZClaim → K) (msX : Cuts3 L → RootsO → List (ℕ × List Fp2) → K)
    (A : OC (QB L) Dig JOut) (G : QB L → Dig) (bga : Fp2 × Fp2 × Fp2) (rs : List SlotRec) (acc : Acc) :
    AccTJ U key domain hs hL J k hdrLen F csX msX A G bga rs acc
      = AccTJG U ZK60.B6b.TowerExec.laterChain key domain hs hL J k hdrLen F csX msX A G bga rs acc := rfl

variable {SrcC FP : Type} {J : JParams SrcC FP} (pr : JMProf J)

/-- **The layered cover at one accepting outcome at the later chains `LC`** (twin of `WinCvR.defCover`). -/
theorem defCoverG (lr : LeafRule) (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (k : ℕ) (hL20 : 2 ^ 20 ≤ L) (hL64 : L < 2 ^ 64)
    (hPm : J.P.maskVerify = maskFieldR lr pr.tag pr.S) (hgt : J.P.geom.slots.length = J.P.geom.terms.length)
    (hgeomL : ∀ j, j < J.P.geom.slots.length → 1 ≤ (slotShape J.P j).2.2
      ∧ 56 + 16 * ((slotShape J.P j).2.2 + 1) ≤ L ∧ 55 + 16 * slotTerms J.P j ≤ L)
    (R : List UInt8 → Bool) (n : ℕ) (DS : ℕ → DefSched K L J.P) (Goal : Prop) (A : OC (QB L) Dig JOut)
    (G : QB L → Dig) (bga : Fp2 × Fp2 × Fp2) (rs : List SlotRec) (acc : Acc)
    (hw : JAccWG LC key domain J k pr.hdrLen G (A.run G) bga rs acc)
    (hcs : CoreCanon (A.run G).2 ∧ CoreShape J.P.geom (A.run G).2) (hsq : Link.sqN (A.run G).1.1 = pr.hdrSq)
    (hlab : ∀ l x, Op.absorb l x ∈ Link.stpsOps (vSJ pr (A.run G)) → R l = false)
    (hv : ∀ i, i < n → (∀ j, j < i → SchedGd (DS j) (cutsOf key domain hs hL A G) (rootsOf (A.run G).2) bga rs) →
      SchedVan U J.P (DS i) (cutsOf key domain hs hL A G) (rootsOf (A.run G).2) bga rs)
    (hgd : (∀ i, i < n → SchedGd (DS i) (cutsOf key domain hs hL A G) (rootsOf (A.run G).2) bga rs) → Goal)
    (hng : ¬ Goal) :
    EvDefF U pr key domain hs hL R n DS A G := by
  obtain ⟨i, hi, hwi⟩ := cover_layersJ U key domain J.P J.srcA J.srcH pr.hdrLen n DS _ _ G (A.run G) bga rs acc Goal
    (slotsAccJ_of_jAccWG LC key domain J k pr.hdrLen G (A.run G) bga rs acc hw hcs) hv hgd hng
  rw [defWinJ_eqR] at hwi
  exact ⟨goodOJ_accG pr LC lr hL20 hL64 key domain hs hL k hPm hgt hgeomL G (A.run G) bga rs acc hw hcs hsq,
    (Link.slots_shape J.P ((A.run G).1.1, (A.run G).2) hcs.2 hgt).2, noRekey R 0 _ hlab, i, hi, hwi⟩

variable {S : ZK60.Block.BlockShape} {Ct Cw Cg Cj Cd Cf : Type} [Fintype Ct] [Fintype Cw] [Fintype Cg] [Fintype Cj]
  [Fintype Cd] [Fintype Cf] [DecidableEq Ct] [DecidableEq Cw] [DecidableEq Cg] [DecidableEq Cj] [DecidableEq Cd]
  [DecidableEq Cf] {Lay : ZK60.Layout.W16Layout S Ct Cw Cg Cj Cd Cf}

/-- **`Rel`'S COVER at the later chains `LC`** (twin of `WinCvR.relCover`). -/
theorem relCoverG (lr : LeafRule) (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (k : ℕ) (bi : BlkInst K L SrcC FP S Lay) (pr : JMProf bi.jp)
    (hpr : pr.hdrLen = bi.hdrLen) (hL20 : 2 ^ 20 ≤ L) (hL64 : L < 2 ^ 64)
    (hPm : bi.jp.P.maskVerify = maskFieldR lr pr.tag pr.S)
    (hgt : bi.jp.P.geom.slots.length = bi.jp.P.geom.terms.length)
    (hgeomL : ∀ j, j < bi.jp.P.geom.slots.length → 1 ≤ (slotShape bi.jp.P j).2.2
      ∧ 56 + 16 * ((slotShape bi.jp.P j).2.2 + 1) ≤ L ∧ 55 + 16 * slotTerms bi.jp.P j ≤ L)
    (R : List UInt8 → Bool) (G : QB L → Dig)
    (hdec : JBlockAccG LC key domain bi.jp k bi.hdrLen G (bi.A.run G) →
      CoreCanon (bi.A.run G).2 ∧ CoreShape bi.jp.P.geom (bi.A.run G).2)
    (hsq : JBlockAccG LC key domain bi.jp k bi.hdrLen G (bi.A.run G) → Link.sqN (bi.A.run G).1.1 = pr.hdrSq)
    (hlab : ∀ l x, Op.absorb l x ∈ Link.stpsOps (vSJ pr (bi.A.run G)) → R l = false)
    (nR : ℕ) (DR : ℕ → DefSched K L bi.jp.P)
    (hvR : ∀ bga rs acc, AccTJG U LC key domain hs hL bi.jp k bi.hdrLen bi.F bi.csX bi.msX bi.A G bga rs acc →
      ∀ i, i < nR → (∀ j, j < i → SchedGd (DR j) (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2) bga rs) →
        SchedVan U bi.jp.P (DR i) (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2) bga rs)
    (hgdR : ∀ bga rs acc, AccTJG U LC key domain hs hL bi.jp k bi.hdrLen bi.F bi.csX bi.msX bi.A G bga rs acc →
      (∀ i, i < nR → SchedGd (DR i) (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2) bga rs) →
        ZK60.Layout.W16Rels S bi.Pb Lay bi.Bp (bi.xtE (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2)))
    (hev : evRelG LC U key domain hs hL k bi G) :
    EvDefF U pr key domain hs hL R nR DR bi.A G := by
  obtain ⟨bga, rs, acc, hw, ho, hcl, hng⟩ := hev
  have hT : AccTJG U LC key domain hs hL bi.jp k bi.hdrLen bi.F bi.csX bi.msX bi.A G bga rs acc := ⟨hw, ho, hcl⟩
  have hcs := hdec hw.1
  have hq := hsq hw.1
  rw [← hpr] at hw
  exact defCoverG U LC pr lr key domain hs hL k hL20 hL64 hPm hgt hgeomL R nR DR _ bi.A G bga rs acc hw hcs hq hlab
    (hvR bga rs acc hT) (hgdR bga rs acc hT) hng

omit [Fintype Ct] [Fintype Cw] [Fintype Cg] [Fintype Cj] [Fintype Cd] [Fintype Cf]
  [DecidableEq Ct] [DecidableEq Cw] [DecidableEq Cg] [DecidableEq Cj] [DecidableEq Cd] [DecidableEq Cf] in
/-- **`IO`'S COVER at the later chains `LC`** (twin of `WinCvR.ioCover`). -/
theorem ioCoverG (lr : LeafRule) (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (k : ℕ) (bi : BlkInst K L SrcC FP S Lay) (pr : JMProf bi.jp)
    (hpr : pr.hdrLen = bi.hdrLen) (hL20 : 2 ^ 20 ≤ L) (hL64 : L < 2 ^ 64)
    (hPm : bi.jp.P.maskVerify = maskFieldR lr pr.tag pr.S)
    (hgt : bi.jp.P.geom.slots.length = bi.jp.P.geom.terms.length)
    (hgeomL : ∀ j, j < bi.jp.P.geom.slots.length → 1 ≤ (slotShape bi.jp.P j).2.2
      ∧ 56 + 16 * ((slotShape bi.jp.P j).2.2 + 1) ≤ L ∧ 55 + 16 * slotTerms bi.jp.P j ≤ L)
    (R : List UInt8 → Bool) (G : QB L → Dig)
    (hdec : JBlockAccG LC key domain bi.jp k bi.hdrLen G (bi.A.run G) →
      CoreCanon (bi.A.run G).2 ∧ CoreShape bi.jp.P.geom (bi.A.run G).2)
    (hsq : JBlockAccG LC key domain bi.jp k bi.hdrLen G (bi.A.run G) → Link.sqN (bi.A.run G).1.1 = pr.hdrSq)
    (hlab : ∀ l x, Op.absorb l x ∈ Link.stpsOps (vSJ pr (bi.A.run G)) → R l = false)
    (m : ℕ) (h21 : m ≤ bi.jp.P.draws 21) (h22 : m ≤ bi.jp.P.draws 22)
    (aIn aOut bIn bOut : Cuts3 L → RootsO → (Fin m → Bool) → K)
    (π : K → GF) (ix : Ct × Cw → ℕ) (pos : Ct × Cw → (Fin m → Bool)) (Xc : Cuts3 L → RootsO → ℕ → K)
    (hA : ∀ cu rt c, (bi.xtE cu rt).X c = π (aIn cu rt (pos c)) ∧ (bi.xtE cu rt).X2 c = π (aOut cu rt (pos c)))
    (hB : ∀ cu rt c, bIn cu rt (pos c) = Xc cu rt (k * width + ix c)
      ∧ bOut cu rt (pos c) = Xc cu rt ((k + 1) * width + ix c))
    (hvIO : ∀ bga rs acc, AccTJG U LC key domain hs hL bi.jp k bi.hdrLen bi.F bi.csX bi.msX bi.A G bga rs acc →
      SchedVan U bi.jp.P (ioDefSchedJ bi.jp.P m h21 h22 aIn aOut bIn bOut) (cutsOf key domain hs hL bi.A G)
        (rootsOf (bi.A.run G).2) bga rs)
    (Xb : ℕ → K) (hXs : Xc (bcu key domain hs hL bi G) (brt bi G) = Xb)
    (hev : evIOG LC U key domain hs hL π ix k bi Xb G) :
    EvDefF U pr key domain hs hL R 1 (fun _ => ioDefSchedJ bi.jp.P m h21 h22 aIn aOut bIn bOut) bi.A G := by
  subst hXs
  obtain ⟨bga, rs, acc, hw, ho, hcl, hng⟩ := hev
  have hT : AccTJG U LC key domain hs hL bi.jp k bi.hdrLen bi.F bi.csX bi.msX bi.A G bga rs acc := ⟨hw, ho, hcl⟩
  have hcs := hdec hw.1
  have hq := hsq hw.1
  rw [← hpr] at hw
  refine defCoverG U LC pr lr key domain hs hL k hL20 hL64 hPm hgt hgeomL R 1
    (fun _ => ioDefSchedJ bi.jp.P m h21 h22 aIn aOut bIn bOut)
    (BIO key domain hs hL π ix k bi (Xc (bcu key domain hs hL bi G) (brt bi G)) G) bi.A G bga rs acc hw hcs hq hlab
    (fun _ _ _ => hvIO bga rs acc hT) (fun hall => ?_) hng
  have hg := hall 0 Nat.one_pos
  have g21 := (hg 21 (by simp [ioDefSchedJ])).1 rfl
  have g22 := (hg 22 (by simp [ioDefSchedJ])).2 rfl
  intro c
  rw [(hA _ _ c).1, (hA _ _ c).2, g21, g22, (hB _ _ c).1, (hB _ _ c).2]
  exact ⟨rfl, rfl⟩

omit [Fintype Ct] [Fintype Cw] [Fintype Cg] [Fintype Cj] [Fintype Cd] [Fintype Cf]
  [DecidableEq Ct] [DecidableEq Cw] [DecidableEq Cg] [DecidableEq Cj] [DecidableEq Cd] [DecidableEq Cf] in
/-- **The lookup helpers' event at the later chains `LC`** (`WinCvH.EvHlpJ` at `AccTJG LC`). -/
def EvHlpJG (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (k : ℕ) (bi : BlkInst K L SrcC FP S Lay)
    (HGd : Cuts3 L → RootsO → Fp2 × Fp2 × Fp2 → Prop) (G : QB L → Dig) : Prop :=
  ∃ bga rs acc, AccTJG U LC key domain hs hL bi.jp k bi.hdrLen bi.F bi.csX bi.msX bi.A G bga rs acc
    ∧ ¬ HGd (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2) bga

omit [Fintype Ct] [Fintype Cw] [Fintype Cg] [Fintype Cj] [Fintype Cd] [Fintype Cf]
  [DecidableEq Ct] [DecidableEq Cw] [DecidableEq Cg] [DecidableEq Cj] [DecidableEq Cd] [DecidableEq Cf] in
theorem evHlpJ_eqG (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (k : ℕ) (bi : BlkInst K L SrcC FP S Lay)
    (HGd : Cuts3 L → RootsO → Fp2 × Fp2 × Fp2 → Prop) (G : QB L → Dig) :
    EvHlpJ U key domain hs hL k bi HGd G
      = EvHlpJG U ZK60.B6b.TowerExec.laterChain key domain hs hL k bi HGd G := rfl

omit [Fintype Ct] [Fintype Cw] [Fintype Cg] [Fintype Cj] [Fintype Cd] [Fintype Cf]
  [DecidableEq Ct] [DecidableEq Cw] [DecidableEq Cg] [DecidableEq Cj] [DecidableEq Cd] [DecidableEq Cf] in
/-- **THE HELPERS' COVER at the later chains `LC`** (twin of `WinCvH.hlpCover`). -/
theorem hlpCoverG (lr : LeafRule) (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (k : ℕ) (bi : BlkInst K L SrcC FP S Lay)
    (pr : JMProf bi.jp) (hpr : pr.hdrLen = bi.hdrLen) (hL20 : 2 ^ 20 ≤ L) (hL64 : L < 2 ^ 64)
    (hPm : bi.jp.P.maskVerify = maskFieldR lr pr.tag pr.S)
    (hgt : bi.jp.P.geom.slots.length = bi.jp.P.geom.terms.length)
    (hgeomL : ∀ j, j < bi.jp.P.geom.slots.length → 1 ≤ (slotShape bi.jp.P j).2.2
      ∧ 56 + 16 * ((slotShape bi.jp.P j).2.2 + 1) ≤ L ∧ 55 + 16 * slotTerms bi.jp.P j ≤ L)
    (R : List UInt8 → Bool) (G : QB L → Dig)
    (hdec : JBlockAccG LC key domain bi.jp k bi.hdrLen G (bi.A.run G) →
      CoreCanon (bi.A.run G).2 ∧ CoreShape bi.jp.P.geom (bi.A.run G).2)
    (hsq : JBlockAccG LC key domain bi.jp k bi.hdrLen G (bi.A.run G) → Link.sqN (bi.A.run G).1.1 = pr.hdrSq)
    (hlab : ∀ l x, Op.absorb l x ∈ Link.stpsOps (vSJ pr (bi.A.run G)) → R l = false)
    (HGd : Cuts3 L → RootsO → Fp2 × Fp2 × Fp2 → Prop) (nH : ℕ) (DH : ℕ → DefSched K L bi.jp.P)
    (hvH : ∀ bga rs acc, AccTJG U LC key domain hs hL bi.jp k bi.hdrLen bi.F bi.csX bi.msX bi.A G bga rs acc →
      ∀ i, i < nH → (∀ j, j < i → SchedGd (DH j) (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2) bga rs) →
        SchedVan U bi.jp.P (DH i) (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2) bga rs)
    (hgdH : ∀ bga rs acc, AccTJG U LC key domain hs hL bi.jp k bi.hdrLen bi.F bi.csX bi.msX bi.A G bga rs acc →
      (∀ i, i < nH → SchedGd (DH i) (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2) bga rs) →
        HGd (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2) bga)
    (hev : EvHlpJG U LC key domain hs hL k bi HGd G) :
    EvDefF U pr key domain hs hL R nH DH bi.A G := by
  obtain ⟨bga, rs, acc, hT, hh⟩ := hev
  have hw := hT.1
  have hcs := hdec hw.1
  have hq := hsq hw.1
  rw [← hpr] at hw
  exact defCoverG U LC pr lr key domain hs hL k hL20 hL64 hPm hgt hgeomL R nH DH _ bi.A G bga rs acc hw hcs hq hlab
    (hvH bga rs acc hT) (hgdH bga rs acc hT) hh

/-- **THE `rel` WINDOW'S COVER at the later chains `LC`** (twin of `WinCvH.relHCover`). -/
theorem relHCoverG (lr : LeafRule) (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (k : ℕ) (bi : BlkInst K L SrcC FP S Lay)
    (pr : JMProf bi.jp) (hpr : pr.hdrLen = bi.hdrLen) (hL20 : 2 ^ 20 ≤ L) (hL64 : L < 2 ^ 64)
    (hPm : bi.jp.P.maskVerify = maskFieldR lr pr.tag pr.S)
    (hgt : bi.jp.P.geom.slots.length = bi.jp.P.geom.terms.length)
    (hgeomL : ∀ j, j < bi.jp.P.geom.slots.length → 1 ≤ (slotShape bi.jp.P j).2.2
      ∧ 56 + 16 * ((slotShape bi.jp.P j).2.2 + 1) ≤ L ∧ 55 + 16 * slotTerms bi.jp.P j ≤ L)
    (R : List UInt8 → Bool) (G : QB L → Dig)
    (hdec : JBlockAccG LC key domain bi.jp k bi.hdrLen G (bi.A.run G) →
      CoreCanon (bi.A.run G).2 ∧ CoreShape bi.jp.P.geom (bi.A.run G).2)
    (hsq : JBlockAccG LC key domain bi.jp k bi.hdrLen G (bi.A.run G) → Link.sqN (bi.A.run G).1.1 = pr.hdrSq)
    (hlab : ∀ l x, Op.absorb l x ∈ Link.stpsOps (vSJ pr (bi.A.run G)) → R l = false)
    (nR : ℕ) (DR : ℕ → DefSched K L bi.jp.P)
    (hvR : ∀ bga rs acc, AccTJG U LC key domain hs hL bi.jp k bi.hdrLen bi.F bi.csX bi.msX bi.A G bga rs acc →
      ∀ i, i < nR → (∀ j, j < i → SchedGd (DR j) (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2) bga rs) →
        SchedVan U bi.jp.P (DR i) (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2) bga rs)
    (hgdR : ∀ bga rs acc, AccTJG U LC key domain hs hL bi.jp k bi.hdrLen bi.F bi.csX bi.msX bi.A G bga rs acc →
      (∀ i, i < nR → SchedGd (DR i) (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2) bga rs) →
        ZK60.Layout.W16Rels S bi.Pb Lay bi.Bp (bi.xtE (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2)))
    (HGd : Cuts3 L → RootsO → Fp2 × Fp2 × Fp2 → Prop) (nH : ℕ) (DH : ℕ → DefSched K L bi.jp.P)
    (hvH : ∀ bga rs acc, AccTJG U LC key domain hs hL bi.jp k bi.hdrLen bi.F bi.csX bi.msX bi.A G bga rs acc →
      ∀ i, i < nH → (∀ j, j < i → SchedGd (DH j) (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2) bga rs) →
        SchedVan U bi.jp.P (DH i) (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2) bga rs)
    (hgdH : ∀ bga rs acc, AccTJG U LC key domain hs hL bi.jp k bi.hdrLen bi.F bi.csX bi.msX bi.A G bga rs acc →
      (∀ i, i < nH → SchedGd (DH i) (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2) bga rs) →
        HGd (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2) bga)
    (hev : evRelG LC U key domain hs hL k bi G ∨ EvHlpJG U LC key domain hs hL k bi HGd G) :
    EvDefF U pr key domain hs hL R (nR + nH) (fun i => if i < nR then DR i else DH (i - nR)) bi.A G :=
  evDefF_app U pr key domain hs hL R nR nH DR DH bi.A G
    (hev.imp
      (relCoverG U LC lr key domain hs hL k bi pr hpr hL20 hL64 hPm hgt hgeomL R G hdec hsq hlab nR DR hvR hgdR)
      (hlpCoverG U LC lr key domain hs hL k bi pr hpr hL20 hL64 hPm hgt hgeomL R G hdec hsq hlab HGd nH DH hvH
        hgdH))

variable [DecidableEq K] {ιL πL κL : Type} [Fintype ιL] [Fintype πL] [Fintype κL]

omit [Fintype Ct] [Fintype Cw] [Fintype Cg] [Fintype Cj] [Fintype Cd] [Fintype Cf] in
/-- **THE `lk` WINDOW'S COVER at the later chains `LC`** (twin of `WinCvH.lkLCover`). -/
theorem lkLCoverG (lr : LeafRule) (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (fams : List (ℕ × ℕ)) (k : ℕ) (bi : BlkInst K L SrcC FP S Lay)
    (pr : JMProf bi.jp) (hpr : pr.hdrLen = bi.hdrLen) (hL20 : 2 ^ 20 ≤ L) (hL64 : L < 2 ^ 64)
    (hPm : bi.jp.P.maskVerify = maskFieldR lr pr.tag pr.S)
    (hgt : bi.jp.P.geom.slots.length = bi.jp.P.geom.terms.length)
    (hgeomL : ∀ j, j < bi.jp.P.geom.slots.length → 1 ≤ (slotShape bi.jp.P j).2.2
      ∧ 56 + 16 * ((slotShape bi.jp.P j).2.2 + 1) ≤ L ∧ 55 + 16 * slotTerms bi.jp.P j ≤ L)
    (R : List UInt8 → Bool) (G : QB L → Dig)
    (hdec : JBlockAccG LC key domain bi.jp k bi.hdrLen G (bi.A.run G) →
      CoreCanon (bi.A.run G).2 ∧ CoreShape bi.jp.P.geom (bi.A.run G).2)
    (hsq : JBlockAccG LC key domain bi.jp k bi.hdrLen G (bi.A.run G) → Link.sqN (bi.A.run G).1.1 = pr.hdrSq)
    (hlab : ∀ l x, Op.absorb l x ∈ Link.stpsOps (vSJ pr (bi.A.run G)) → R l = false)
    (HGd : Cuts3 L → RootsO → Fp2 × Fp2 × Fp2 → Prop)
    (Alk : List (QB L × Dig) → ιL ⊕ (πL ⊕ πL) → Tup K) (T : κL → Tup K) (mlk : List (QB L × Dig) → κL → K)
    (hbr : ∀ bga rs acc, AccTJG U LC key domain hs hL bi.jp k bi.hdrLen bi.F bi.csX bi.msX bi.A G bga rs acc →
      ¬ ZK60.Layout.W16Lookups S bi.Pb Lay bi.Bp (bi.xtE (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2))
        fams →
      ∃ l, ∀ j, T j ≠ Alk (cutsOf key domain hs hL bi.A G).1 l)
    (hhr : ∀ bga rs acc, AccTJG U LC key domain hs hL bi.jp k bi.hdrLen bi.F bi.csX bi.msX bi.A G bga rs acc →
      HGd (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2) bga →
      ∃ Hh, HelperRel (fun l => fold (bga.1.toK U) (bga.2.1.toK U) (Alk (cutsOf key domain hs hL bi.A G).1 l))
        (fun j => fold (bga.1.toK U) (bga.2.1.toK U) (T j)) (mlk (cutsOf key domain hs hL bi.A G).1)
          (bga.2.2.toK U) Hh)
    (hev : evLkG LC U key domain hs hL fams k bi G ∧ ¬ EvHlpJG U LC key domain hs hL k bi HGd G) :
    EvLkF U pr key domain hs hL R Alk T mlk bi.A G := by
  obtain ⟨⟨bga, rs, acc, hw, ho, hcl, hnl⟩, hnh⟩ := hev
  have hT : AccTJG U LC key domain hs hL bi.jp k bi.hdrLen bi.F bi.csX bi.msX bi.A G bga rs acc := ⟨hw, ho, hcl⟩
  have hh : HGd (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2) bga := by
    by_contra hc
    exact hnh ⟨bga, rs, acc, hT, hc⟩
  have hcs := hdec hw.1
  have hq := hsq hw.1
  rw [← hpr] at hw
  have hlj : LkWinJ U key domain bi.jp.P bi.jp.srcA bi.jp.srcH pr.hdrLen Alk T mlk (cutsOf key domain hs hL bi.A G).1
      G (bi.A.run G) :=
    ⟨bga, rs, acc, slotsAccJ_of_jAccWG LC key domain bi.jp k pr.hdrLen G (bi.A.run G) bga rs acc hw hcs,
      hbr bga rs acc hT hnl, hhr bga rs acc hT hh⟩
  rw [lkWinJ_eqR] at hlj
  exact ⟨goodOJ_accG pr LC lr hL20 hL64 key domain hs hL k hPm hgt hgeomL G (bi.A.run G) bga rs acc hw hcs hq,
    (Link.slots_shape bi.jp.P ((bi.A.run G).1.1, (bi.A.run G).2) hcs.2 hgt).2, noRekey R 0 _ hlab, hlj⟩

end Def

/-! ## 3. The slots' cover -/

section Sc

variable {K : Type} [Field K] [Algebra GF K] (U : K) {L : ℕ} (LC : (HIn → Dig) → LaterCh)
variable {SrcC FP : Type} {S : ZK60.Block.BlockShape} {Ct Cw Cg Cj Cd Cf : Type}
  {Lay : ZK60.Layout.W16Layout S Ct Cw Cg Cj Cd Cf}

/-- **`Sc`'S COVER at the later chains `LC`** (twin of `WinCvS.scCover`): J6's `evScG LC` at the four-cut instance
at `G` gives `EvScF` (no side event). -/
theorem scCoverG (hU : U ^ 2 = algebraMap GF K 7) (lr : LeafRule) (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L) (k : ℕ)
    (bi : BlkInst4 K L SrcC FP S Lay) (pr : JMProf bi.jp) (hpr : pr.hdrLen = bi.hdrLen) (hL20 : 2 ^ 20 ≤ L)
    (hL64 : L < 2 ^ 64) (hPm : bi.jp.P.maskVerify = maskFieldR lr pr.tag pr.S)
    (hgt : bi.jp.P.geom.slots.length = bi.jp.P.geom.terms.length)
    (hgeomL : ∀ j, j < bi.jp.P.geom.slots.length → 1 ≤ (slotShape bi.jp.P j).2.2
      ∧ 56 + 16 * ((slotShape bi.jp.P j).2.2 + 1) ≤ L ∧ 55 + 16 * slotTerms bi.jp.P j ≤ L)
    (R : List UInt8 → Bool) (G : QB L → Dig)
    (hdec : JBlockAccG LC key domain bi.jp k bi.hdrLen G (bi.A.run G) →
      CoreCanon (bi.A.run G).2 ∧ CoreShape bi.jp.P.geom (bi.A.run G).2)
    (hsq : JBlockAccG LC key domain bi.jp k bi.hdrLen G (bi.A.run G) → Link.sqN (bi.A.run G).1.1 = pr.hdrSq)
    (hlab : ∀ l x, Op.absorb l x ∈ Link.stpsOps (vSJ pr (bi.A.run G)) → R l = false)
    (hpolyC : ∀ (j : ℕ) (hist : Hist) (dr : List Fp2) (df : SlotDef), bi.jp.P.define j hist dr = .ok df →
      ∀ vs, (df.poly vs).Canon)
    (hEvalN : ∀ cu c4 jr rt, SlotEvalN U bi.jp.P (bi.csX4 cu c4 jr rt) (bi.msX cu rt) (bi.F4 cu c4 jr rt))
    (hdeg : ∀ cu c4 jr rt j sn, IndDegLE (slotShape bi.jp.P j).2.2 (bi.F4 cu c4 jr rt j sn))
    (hev : evScG LC U key domain hs hL k (bi.atG key domain hs hL G) G) :
    EvScF U pr key domain hs hL R bi.jpos bi.F4 bi.A G := by
  obtain ⟨bga, rs, acc, hw, ho, hncl⟩ := hev
  have hcs := hdec hw.1
  have hq := hsq hw.1
  have hw' : JAccWG LC key domain bi.jp k pr.hdrLen G (bi.A.run G) bga rs acc := by
    rw [hpr]
    exact hw
  obtain ⟨hacc, hbga, t4, t5, bytes, t', hWl, -, -, -, -⟩ := hw
  obtain ⟨hl, hfit, -⟩ := hacc
  push Not at hncl
  obtain ⟨j, r, hr, hne⟩ := hncl
  subst hbga
  have hT : BlockWinTJ U key domain bi.jp.P bi.jp.srcA bi.jp.srcH bi.hdrLen
      (bi.F4 (cutsOf key domain hs hL bi.A G) (cut4 key domain hs hL bi.jpos bi.A G) (jr4 bi.jpos bi.A G)
        (rootsOf (bi.A.run G).2))
      (bi.csX4 (cutsOf key domain hs hL bi.A G) (cut4 key domain hs hL bi.jpos bi.A G) (jr4 bi.jpos bi.A G)
        (rootsOf (bi.A.run G).2))
      (bi.msX (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2)) G (bi.A.run G) :=
    ⟨_, rs, acc, ⟨hl, hfit, hcs.1, hcs.2, t4, blockSlotsJ_of (liftH G) bi.jp (bi.A.run G).2 _ rs acc t4 hWl⟩,
      ho.1, ho.mfs, j, r, hr, hdeg _ _ _ _ _ _, hne⟩
  rw [blockWinTJ_eqR] at hT
  have hB := blockWinTR_blockWinRN (jRootHdr bi.jp.srcA bi.jp.srcH) U hU key domain bi.jp.P bi.hdrLen _ _ _ hpolyC
    (hEvalN _ _ _ _) (fun j hj => (hgeomL j hj).1) G _ hT
  refine ⟨goodOJ_accG pr LC lr hL20 hL64 key domain hs hL k hPm hgt hgeomL G (bi.A.run G) _ rs acc hw' hcs hq,
    (Link.slots_shape bi.jp.P ((bi.A.run G).1.1, (bi.A.run G).2) hcs.2 hgt).2, noRekey R 0 _ hlab, ?_⟩
  rw [hpr]
  exact hB

end Sc

/-! ## Non-vacuity -/

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := WinCvH.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := WinCvH.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.SBRc
