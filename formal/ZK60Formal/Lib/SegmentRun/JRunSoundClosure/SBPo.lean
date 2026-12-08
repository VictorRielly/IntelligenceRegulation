/-
Profile J v2 (D109), the J7 bundle at S, the per-outcome facts of the `Sc` / `Rel` / `Lk` / `IO` covers (the coordinator's
ownership ruling), part 1: **the per-outcome facts of `FourCut.BlkAsm4` / `D4R` at any later chain** (twins of
`AlgJ4.jcSlotsDef_of`, `jcAccTJ_unmask`, `jcSchedVan_of_form`, `jcAlg_hvR`, `jcAlg_hvH`, `jcAccTJ4_masked`,
`AlgH4.jcHvR4H`, `jcHvH4H`, `jcHbr4H`, `SchedH4.jcHgdR4H`, `jcHgdH4H`, `jcBga_canon`, `jcHhr4H`).

v1's facts are stated on the accepting outcomes `AccTJ4` of v1's later chain. They read the acceptance only through
the slot loop's equation (the seventh component of `JAccW`), the block acceptance `JBlockAcc` (for the decoder's
guarantee `hdec`) and the claims' truth (`OpenTrue`, the claimed sums), and `SBVer.JAccWG LC` has the same components
at every later chain `LC`. So each twin is v1's proof at `SBRc.AccTJG LC`:

* **`AccTJ4G`** (`AccTJ4` at `LC`: `AccTJG` at the four-cut instance read at `G`; `accTJ4G_v1`, `rfl`);
* **`jcSlotsDef_ofG`**, **`jcAccTJ_unmaskG`**, **`jcSchedVan_of_formG`**, **`jcAlg_hvRG`**, **`jcAlg_hvHG`**,
  **`jcAccTJ4_maskedG`**;
* the per-outcome fields at the diagonal first rung `jcAt4H bi fH G`: **`jcHvR4HG`** (`hvR`), **`jcHvH4HG`** (`hvH`),
  **`jcHbr4HG`** (`hbr`), **`jcHgdR4HG`** (`hgdR`), **`jcHgdH4HG`** (`hgdH`), **`jcBga_canonG`**, **`jcHhr4HG`**
  (`hhr`), with `hdec` at `JBlockAccG LC` (the form `SBDc.hdecS_bi` proves at S).

Named premises: exactly v1's, with `hdec` at `JBlockAccG LC`; none carries a conclusion. No probability bound; the
constant is untouched.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the slot-definition predicate is met by the empty record list (the
accepting outcome with no slot) at every parameter set; failure control: it fails at every one-record list when
`define` refuses every slot (`pRefuse`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBRc
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FourCut.D4R
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SBPo

open ZK60.Sound
open ZK60.Sound.SlotW16 (SlotPoly)
open ZK60.Exec
open ZK60.Exec.Block
open ZK60.J.Blk
open ZK60.J
open ZK60.J.Run
open ZK60.Circuit (gP GF CodeTable)
open ZK60.B6b.TowerExec (FirstBlock)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Base
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.AlgJ4 (JcSlotsDef jcLoop_fns jcUnmask_of_fns)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Run (jcJpH)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Blk4 (jcAt4H)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBVer (LaterCh JBlockAccG JAccWG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBRc (AccTJG)
open ZK60.Exec.Block.Join.W16 (aPl)
open ZK60.Exec.Block.Join.R13H (LayR)
open ZK60.Exec.Block.Join.W16U1
open ZK60.Exec.Block.Join.W16U1.Help (spHU1 HGdU1 hgdU1_of)
open ZK60.Exec.Block.Join.W16U1.Look (AlkU1 TU1 mlkU1 hhr_core_u1 sgTupU1 lkAtU1 lkTupU1 expTupU1 actTupU1)
open ZK60.Exec.Slot.W16R2 (segLn)
open ZK60.Layout (W16Layout W16Pub W16Rels W16Lookups)

/-! ## 1. The slot loop and the unmasking at any later chain -/

section Loop

variable {L : ℕ} (LC : (HIn → Dig) → LaterCh)

/-- **`JcSlotsDef` on J's acceptance at the later chains `LC`** (twin of `AlgJ4.jcSlotsDef_of`). -/
theorem jcSlotsDef_ofG {SrcC FP : Type} (key : Option Dig) (domain : List UInt8) (J : JParams SrcC FP)
    (k hdrLen : ℕ) (G : QB L → Dig) (out : JOut) (bga : Fp2 × Fp2 × Fp2) (rs : List SlotRec) (acc : Acc)
    (hw : JAccWG LC key domain J k hdrLen G out bga rs acc) : JcSlotsDef J.P bga rs := by
  obtain ⟨-, -, t4, -, -, -, hW, -, -, -, -⟩ := hw
  obtain ⟨hlen, hall⟩ := jcLoop_fns (liftH G) J.P _ _ _ _ _ rs acc t4 hW
  intro j r hr
  have hk : j < rs.length := (List.getElem?_eq_some_iff.mp hr).1
  obtain ⟨sp, hsp⟩ : ∃ sp, out.2.slots[j]? = some sp :=
    ⟨_, List.getElem?_eq_getElem (by rw [← hlen]; exact hk)⟩
  obtain ⟨df, hdf, -, -, -, hkind, -, -⟩ := hall j sp r hsp hr
  exact ⟨df, hdf, hkind⟩

end Loop

section K

variable {K : Type} [Field K] [Algebra GF K] {L : ℕ} (LC : (HIn → Dig) → LaterCh) {SrcC FP : Type}

/-- **The unmasking on J's accepting outcome at `LC`** (twin of `AlgJ4.jcAccTJ_unmask`). -/
theorem jcAccTJ_unmaskG (U : K) (hU : U ^ 2 = algebraMap GF K 7)
    (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (J : JParams SrcC FP) (kb hdrLen : ℕ)
    (R : Cuts3 L → RootsO → ℕ → ℕ → K) (Wd : ℕ)
    (Poly : Cuts3 L → RootsO → (k : ℕ) → Seen → (Fin ((slotShape J.P k).1 + (slotShape J.P k).2.1) → K) → K)
    (csX : Cuts3 L → RootsO → Cm → Block.ZClaim → K) (msX : Cuts3 L → RootsO → List (ℕ × List Fp2) → K)
    (hlin : ∀ cu rt, MLin U (msX cu rt) (R cu rt) Wd)
    (hN : ∀ k, k < J.P.geom.slots.length → 0 < (slotShape J.P k).1 + (slotShape J.P k).2.1
      ∧ (slotShape J.P k).1 + (slotShape J.P k).2.1 < 64
      ∧ ((slotShape J.P k).1 + (slotShape J.P k).2.1) * (slotShape J.P k).2.2 + 2 ≤ Wd)
    (A : OC (QB L) Dig JOut) (G : QB L → Dig) (bga : Fp2 × Fp2 × Fp2) (rs : List SlotRec) (acc : Acc)
    (hT : AccTJG U LC key domain hs hL J kb hdrLen (fun cu rt => maskedF U (R cu rt) J.P (Poly cu rt)) csX msX A G
      bga rs acc)
    (hcs : CoreCanon (A.run G).2 ∧ CoreShape J.P.geom (A.run G).2)
    (k : ℕ) (r : SlotRec) (hr : rs[k]? = some r) :
    ∃ df, J.P.define k (histOf bga.1 bga.2.1 bga.2.2 (rs.take k)) r.draws = .ok df
      ∧ (J.P.kind k = SlotKind.standalone →
          spSum J.P (Poly (cutsOf key domain hs hL A G) (rootsOf (A.run G).2)) bga rs k = 0)
      ∧ (J.P.kind k = SlotKind.host → (∀ hk ∈ df.hosted, J.P.kind hk.1 ≠ SlotKind.host) →
          spSum J.P (Poly (cutsOf key domain hs hL A G) (rootsOf (A.run G).2)) bga rs k
            = (df.hosted.map (fun hk => hk.2.toK U
                * spSum J.P (Poly (cutsOf key domain hs hL A G) (rootsOf (A.run G).2)) bga rs hk.1)).sum) := by
  obtain ⟨hw, ho, hcl⟩ := hT
  obtain ⟨-, -, t4, -, -, -, hW, -, -, -, -⟩ := hw
  obtain ⟨hlen, hall⟩ := jcLoop_fns (liftH G) J.P _ _ _ _ _ rs acc t4 hW
  have hk : k < rs.length := (List.getElem?_eq_some_iff.mp hr).1
  obtain ⟨sp, hsp⟩ : ∃ sp, (A.run G).2.slots[k]? = some sp :=
    ⟨_, List.getElem?_eq_getElem (by rw [← hlen]; exact hk)⟩
  obtain ⟨df, hdf, -⟩ := hall k sp r hsp hr
  refine ⟨df, hdf, ?_⟩
  have hclS : ∀ j r', rs[j]? = some r' → r'.claimed.toK U
      = spSum J.P (Poly (cutsOf key domain hs hL A G) (rootsOf (A.run G).2)) bga rs j
        + r'.c.toK U * mdot U (R (cutsOf key domain hs hL A G) (rootsOf (A.run G).2)) Wd (j, swk J.P j) := by
    intro j r' hr'
    have hj : j < J.P.geom.slots.length := by
      rw [← hcs.2.1, ← hlen]
      exact (List.getElem?_eq_some_iff.mp hr').1
    obtain ⟨h0, h64, hW⟩ := hN j hj
    exact claimed_unmasked U hU hbij _ Wd J.P _ bga rs j r' hr' h0 h64 hW (hcl j r' hr')
  exact jcUnmask_of_fns U hU J.P (A.run G).2 bga rs acc hlen hall hcs.1 _ _ Wd (hlin _ _) ho.2.1
    (fun j => spSum J.P (Poly (cutsOf key domain hs hL A G) (rootsOf (A.run G).2)) bga rs j) hclS k r hr df hdf

/-- **A schedule whose slots meet their named identities vanishes on J's accepting outcome at `LC`** (twin of
`AlgJ4.jcSchedVan_of_form`). -/
theorem jcSchedVan_of_formG (U : K) (hU : U ^ 2 = algebraMap GF K 7)
    (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (J : JParams SrcC FP) (kb hdrLen : ℕ)
    (R : Cuts3 L → RootsO → ℕ → ℕ → K) (Wd : ℕ)
    (Poly : Cuts3 L → RootsO → (k : ℕ) → Seen → (Fin ((slotShape J.P k).1 + (slotShape J.P k).2.1) → K) → K)
    (csX : Cuts3 L → RootsO → Cm → Block.ZClaim → K) (msX : Cuts3 L → RootsO → List (ℕ × List Fp2) → K)
    (hlin : ∀ cu rt, MLin U (msX cu rt) (R cu rt) Wd)
    (hN : ∀ k, k < J.P.geom.slots.length → 0 < (slotShape J.P k).1 + (slotShape J.P k).2.1
      ∧ (slotShape J.P k).1 + (slotShape J.P k).2.1 < 64
      ∧ ((slotShape J.P k).1 + (slotShape J.P k).2.1) * (slotShape J.P k).2.2 + 2 ≤ Wd)
    (A : OC (QB L) Dig JOut) (G : QB L → Dig) (bga : Fp2 × Fp2 × Fp2) (rs : List SlotRec) (acc : Acc)
    (hT : AccTJG U LC key domain hs hL J kb hdrLen (fun cu rt => maskedF U (R cu rt) J.P (Poly cu rt)) csX msX A G
      bga rs acc)
    (hcs : CoreCanon (A.run G).2 ∧ CoreShape J.P.geom (A.run G).2)
    (D : DefSched K L J.P)
    (hform : ∀ k ∈ D.ks, FormAt U J.P (Poly (cutsOf key domain hs hL A G) (rootsOf (A.run G).2))
      (D.Φ (cutsOf key domain hs hL A G) (rootsOf (A.run G).2)) bga rs k) :
    SchedVan U J.P D (cutsOf key domain hs hL A G) (rootsOf (A.run G).2) bga rs := by
  intro k hk r hr
  obtain ⟨df, hdf, hst, hho⟩ := jcAccTJ_unmaskG LC U hU hbij key domain hs hL J kb hdrLen R Wd Poly csX msX hlin hN
    A G bga rs acc hT hcs k r hr
  rcases hform k hk r df hr hdf with ⟨hks, hΦ⟩ | ⟨hkh, hpriv, hΦ⟩
  · rw [hΦ]
    exact hst hks
  · rw [hΦ, hho hkh hpriv, sub_self]

/-- **`hvR` for the certified polynomials `algSp` on J's accepting outcome at `LC`** (twin of `AlgJ4.jcAlg_hvR`). -/
theorem jcAlg_hvRG [Fintype K] [DecidableEq K] (U : K) (hU : U ^ 2 = algebraMap GF K 7)
    (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (J : JParams SrcC FP) (kb hdrLen : ℕ)
    (R : Cuts3 L → RootsO → ℕ → ℕ → K) (Wd : ℕ)
    (Poly : Cuts3 L → RootsO → (k : ℕ) → Seen → (Fin ((slotShape J.P k).1 + (slotShape J.P k).2.1) → K) → K)
    (csX : Cuts3 L → RootsO → Cm → Block.ZClaim → K) (msX : Cuts3 L → RootsO → List (ℕ × List Fp2) → K)
    (hlin : ∀ cu rt, MLin U (msX cu rt) (R cu rt) Wd)
    (hN : ∀ k, k < J.P.geom.slots.length → 0 < (slotShape J.P k).1 + (slotShape J.P k).2.1
      ∧ (slotShape J.P k).1 + (slotShape J.P k).2.1 < 64
      ∧ ((slotShape J.P k).1 + (slotShape J.P k).2.1) * (slotShape J.P k).2.2 + 2 ≤ Wd)
    (A : OC (QB L) Dig JOut) (sh : AlgShape J.P) (dt : AlgData K L sh) (hcard : 78 < Fintype.card K)
    (G : QB L → Dig) (bga : Fp2 × Fp2 × Fp2) (rs : List SlotRec) (acc : Acc)
    (hT : AccTJG U LC key domain hs hL J kb hdrLen (fun cu rt => maskedF U (R cu rt) J.P (Poly cu rt)) csX msX A G
      bga rs acc)
    (hcs : CoreCanon (A.run G).2 ∧ CoreShape J.P.geom (A.run G).2)
    (hform : ∀ k ∈ algHosts, FormAt U J.P (Poly (cutsOf key domain hs hL A G) (rootsOf (A.run G).2))
      (fun k h => (algSp U sh dt hcard 0 (cutsOf key domain hs hL A G) (rootsOf (A.run G).2) k h).Φ) bga rs k) :
    ∀ i, i < 4 →
      (∀ j, j < i → SchedGd (w16r2DR J.P (algSp U sh dt hcard) j) (cutsOf key domain hs hL A G)
        (rootsOf (A.run G).2) bga rs) →
      SchedVan U J.P (w16r2DR J.P (algSp U sh dt hcard) i) (cutsOf key domain hs hL A G) (rootsOf (A.run G).2) bga
        rs := by
  intro i hi hprev
  have hi' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases hi' with rfl | rfl | rfl | rfl
  · have hv := jcSchedVan_of_formG LC U hU hbij key domain hs hL J kb hdrLen R Wd Poly csX msX hlin hN A G bga rs acc
      hT hcs (schedOf J.P algHosts (algSp U sh dt hcard 0) (fun _ => 80)) hform
    intro k hk r hr
    have hk' : k ∈ w16r2RelKs 0 := hk
    simp only [w16r2RelKs, List.mem_cons, List.not_mem_nil, or_false] at hk'
    rcases hk' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hv 2 (show 2 ∈ algHosts by decide) r hr
    · rfl
    · exact hv 14 (show 14 ∈ algHosts by decide) r hr
    · exact hv 15 (show 15 ∈ algHosts by decide) r hr
    · exact hv 16 (show 16 ∈ algHosts by decide) r hr
    · exact hv 17 (show 17 ∈ algHosts by decide) r hr
    · exact hv 18 (show 18 ∈ algHosts by decide) r hr
    · rfl
    · rfl
  · exact algSp_van1 U sh dt hcard _ _ bga rs (hprev 0 (by norm_num))
  · exact algSp_van2 U sh dt hcard _ _ bga rs (hprev 1 (by norm_num))
  · exact algSp_van3 U sh dt hcard _ _ bga rs (hprev 1 (by norm_num))

/-- **`hvH` for helper polynomials that meet their named identities, at `LC`** (twin of `AlgJ4.jcAlg_hvH`). -/
theorem jcAlg_hvHG (U : K) (hU : U ^ 2 = algebraMap GF K 7)
    (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (J : JParams SrcC FP) (kb hdrLen : ℕ)
    (R : Cuts3 L → RootsO → ℕ → ℕ → K) (Wd : ℕ)
    (Poly : Cuts3 L → RootsO → (k : ℕ) → Seen → (Fin ((slotShape J.P k).1 + (slotShape J.P k).2.1) → K) → K)
    (csX : Cuts3 L → RootsO → Cm → Block.ZClaim → K) (msX : Cuts3 L → RootsO → List (ℕ × List Fp2) → K)
    (hlin : ∀ cu rt, MLin U (msX cu rt) (R cu rt) Wd)
    (hN : ∀ k, k < J.P.geom.slots.length → 0 < (slotShape J.P k).1 + (slotShape J.P k).2.1
      ∧ (slotShape J.P k).1 + (slotShape J.P k).2.1 < 64
      ∧ ((slotShape J.P k).1 + (slotShape J.P k).2.1) * (slotShape J.P k).2.2 + 2 ≤ Wd)
    (A : OC (QB L) Dig JOut)
    (spH : Cuts3 L → RootsO → (k : ℕ) → Hist → SlotPoly K (J.P.draws k))
    (G : QB L → Dig) (bga : Fp2 × Fp2 × Fp2) (rs : List SlotRec) (acc : Acc)
    (hT : AccTJG U LC key domain hs hL J kb hdrLen (fun cu rt => maskedF U (R cu rt) J.P (Poly cu rt)) csX msX A G
      bga rs acc)
    (hcs : CoreCanon (A.run G).2 ∧ CoreShape J.P.geom (A.run G).2)
    (hformH : ∀ k ∈ w16r2RelKs 0, FormAt U J.P (Poly (cutsOf key domain hs hL A G) (rootsOf (A.run G).2))
      (fun k h => (spH (cutsOf key domain hs hL A G) (rootsOf (A.run G).2) k h).Φ) bga rs k) :
    SchedVan U J.P (w16r2DH J.P spH 0) (cutsOf key domain hs hL A G) (rootsOf (A.run G).2) bga rs :=
  jcSchedVan_of_formG LC U hU hbij key domain hs hL J kb hdrLen R Wd Poly csX msX hlin hN A G bga rs acc hT hcs
    (w16r2DH J.P spH 0) hformH

end K

/-! ## 2. The four-cut instance's accepting outcomes at `LC` -/

section Four

variable {K : Type} [Field K] [Algebra GF K] {L : ℕ} (LC : (HIn → Dig) → LaterCh)
variable {S : ZK60.Block.BlockShape} {Ct Cw Cg Cj Cd Cf : Type}
variable {SrcC FP : Type} {Lay : ZK60.Layout.W16Layout S Ct Cw Cg Cj Cd Cf}

/-- **The accepting outcomes of the four-cut instance at `G`, at the later chains `LC`** (`FourCut.Base.AccTJ4`'s
twin: `AccTJG` at `atG`). -/
abbrev AccTJ4G (U : K) (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (k : ℕ) (bi : BlkInst4 K L SrcC FP S Lay) (G : QB L → Dig)
    (bga : Fp2 × Fp2 × Fp2) (rs : List SlotRec) (acc : Acc) : Prop :=
  AccTJG U LC key domain hs hL bi.jp k bi.hdrLen (bi.atG key domain hs hL G).F (bi.atG key domain hs hL G).csX bi.msX
    bi.A G bga rs acc

/-- v1's `AccTJ4` is the instance `laterChain` (`rfl`). -/
theorem accTJ4G_v1 (U : K) (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (k : ℕ) (bi : BlkInst4 K L SrcC FP S Lay) (G : QB L → Dig)
    (bga : Fp2 × Fp2 × Fp2) (rs : List SlotRec) (acc : Acc) :
    AccTJ4 U key domain hs hL k bi G bga rs acc
      = AccTJ4G ZK60.B6b.TowerExec.laterChain U key domain hs hL k bi G bga rs acc := rfl

/-- An accepting four-cut outcome at `LC` is an accepting J outcome at `LC` with the masked polynomials read at `G`'s
fourth cut (twin of `AlgJ4.jcAccTJ4_masked`). -/
theorem jcAccTJ4_maskedG (U : K) (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L) (k : ℕ)
    (bi : BlkInst4 K L SrcC FP S Lay) (R : Cuts3 L → RootsO → ℕ → ℕ → K)
    (Poly4 : Cuts3 L → List (QB L × Dig) → Option (List UInt8) → RootsO → (j : ℕ) → Seen →
      (Fin ((slotShape bi.jp.P j).1 + (slotShape bi.jp.P j).2.1) → K) → K)
    (hF4 : ∀ cu c4 jr rt, bi.F4 cu c4 jr rt = maskedF U (R cu rt) bi.jp.P (Poly4 cu c4 jr rt))
    (G : QB L → Dig) (bga : Fp2 × Fp2 × Fp2) (rs : List SlotRec) (acc : Acc)
    (hT : AccTJ4G LC U key domain hs hL k bi G bga rs acc) :
    AccTJG U LC key domain hs hL bi.jp k bi.hdrLen
      (fun cu rt => maskedF U (R cu rt) bi.jp.P
        (Poly4 cu (cut4 key domain hs hL bi.jpos bi.A G) (jr4 bi.jpos bi.A G) rt))
      (bi.atG key domain hs hL G).csX bi.msX bi.A G bga rs acc := by
  obtain ⟨hw, ho, hcl⟩ := hT
  refine ⟨hw, ho, fun j r hr => ?_⟩
  have h := hcl j r hr
  change r.claimed.toK U = cubeSum (bi.F4 (cutsOf key domain hs hL bi.A G)
    (cut4 key domain hs hL bi.jpos bi.A G) (jr4 bi.jpos bi.A G) (rootsOf (bi.A.run G).2) j (seenOf bga rs j)) at h
  rw [hF4] at h
  exact h

/-- The first rung at the oracle keeps the block parameters. -/
theorem jcAt4H_PG (bi : BlkInst4 K L SrcC FP S Lay) (fH : (HIn → Dig) → SrcC → FirstBlock FP) (G : QB L → Dig) :
    (jcAt4H bi fH G).jp.P = bi.jp.P := rfl

/-- **`hvR` at `LC`, `nR := 4`, `DR := w16r2DR P (algSp …)`** (twin of `AlgH4.jcHvR4H`; `hdec` diagonal at
`JBlockAccG LC`). -/
theorem jcHvR4HG [Fintype K] [DecidableEq K] (U : K) (hU : U ^ 2 = algebraMap GF K 7)
    (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (k : ℕ) (bi : BlkInst4 K L SrcC FP S Lay)
    (fH : (HIn → Dig) → SrcC → FirstBlock FP)
    (R : Cuts3 L → RootsO → ℕ → ℕ → K) (Wd : ℕ)
    (Poly4 : Cuts3 L → List (QB L × Dig) → Option (List UInt8) → RootsO → (j : ℕ) → Seen →
      (Fin ((slotShape bi.jp.P j).1 + (slotShape bi.jp.P j).2.1) → K) → K)
    (hF4 : ∀ cu c4 jr rt, bi.F4 cu c4 jr rt = maskedF U (R cu rt) bi.jp.P (Poly4 cu c4 jr rt))
    (hlin : ∀ cu rt, MLin U (bi.msX cu rt) (R cu rt) Wd)
    (hN : ∀ j, j < bi.jp.P.geom.slots.length → 0 < (slotShape bi.jp.P j).1 + (slotShape bi.jp.P j).2.1
      ∧ (slotShape bi.jp.P j).1 + (slotShape bi.jp.P j).2.1 < 64
      ∧ ((slotShape bi.jp.P j).1 + (slotShape bi.jp.P j).2.1) * (slotShape bi.jp.P j).2.2 + 2 ≤ Wd)
    (hdec : ∀ G : QB L → Dig, JBlockAccG LC key domain (jcJpH bi.jp fH G) k bi.hdrLen G (bi.A.run G) →
      CoreCanon (bi.A.run G).2 ∧ CoreShape bi.jp.P.geom (bi.A.run G).2)
    (sh : AlgShape bi.jp.P) (dt : AlgData K L sh) (hcard : 78 < Fintype.card K)
    (hform : ∀ cu c4 jr rt bga rs, JcSlotsDef bi.jp.P bga rs → ∀ j ∈ algHosts,
      FormAt U bi.jp.P (Poly4 cu c4 jr rt) (fun j h => (algSp U sh dt hcard 0 cu rt j h).Φ) bga rs j) :
    ∀ G bga rs acc, AccTJ4G LC U key domain hs hL k (jcAt4H bi fH G) G bga rs acc → ∀ i, i < 4 →
      (∀ j, j < i → SchedGd (w16r2DR bi.jp.P (algSp U sh dt hcard) j) (cutsOf key domain hs hL bi.A G)
        (rootsOf (bi.A.run G).2) bga rs) →
      SchedVan U bi.jp.P (w16r2DR bi.jp.P (algSp U sh dt hcard) i) (cutsOf key domain hs hL bi.A G)
        (rootsOf (bi.A.run G).2) bga rs := by
  intro G bga rs acc hT
  have hT' := jcAccTJ4_maskedG LC U key domain hs hL k (jcAt4H bi fH G) R Poly4 hF4 G bga rs acc hT
  exact jcAlg_hvRG LC U hU hbij key domain hs hL (jcJpH bi.jp fH G) k bi.hdrLen R Wd
    (fun cu rt => Poly4 cu (cut4 key domain hs hL bi.jpos bi.A G) (jr4 bi.jpos bi.A G) rt) _ bi.msX hlin hN bi.A sh
    dt hcard G bga rs acc hT' (hdec G hT.1.1)
    (hform _ _ _ _ bga rs (jcSlotsDef_ofG LC key domain (jcJpH bi.jp fH G) k bi.hdrLen G (bi.A.run G) bga rs acc
      hT.1))

/-- **`hvH` at `LC`, `nH := 1`, `DH := w16r2DH P spH`** (twin of `AlgH4.jcHvH4H`). -/
theorem jcHvH4HG (U : K) (hU : U ^ 2 = algebraMap GF K 7)
    (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (k : ℕ) (bi : BlkInst4 K L SrcC FP S Lay)
    (fH : (HIn → Dig) → SrcC → FirstBlock FP)
    (R : Cuts3 L → RootsO → ℕ → ℕ → K) (Wd : ℕ)
    (Poly4 : Cuts3 L → List (QB L × Dig) → Option (List UInt8) → RootsO → (j : ℕ) → Seen →
      (Fin ((slotShape bi.jp.P j).1 + (slotShape bi.jp.P j).2.1) → K) → K)
    (hF4 : ∀ cu c4 jr rt, bi.F4 cu c4 jr rt = maskedF U (R cu rt) bi.jp.P (Poly4 cu c4 jr rt))
    (hlin : ∀ cu rt, MLin U (bi.msX cu rt) (R cu rt) Wd)
    (hN : ∀ j, j < bi.jp.P.geom.slots.length → 0 < (slotShape bi.jp.P j).1 + (slotShape bi.jp.P j).2.1
      ∧ (slotShape bi.jp.P j).1 + (slotShape bi.jp.P j).2.1 < 64
      ∧ ((slotShape bi.jp.P j).1 + (slotShape bi.jp.P j).2.1) * (slotShape bi.jp.P j).2.2 + 2 ≤ Wd)
    (hdec : ∀ G : QB L → Dig, JBlockAccG LC key domain (jcJpH bi.jp fH G) k bi.hdrLen G (bi.A.run G) →
      CoreCanon (bi.A.run G).2 ∧ CoreShape bi.jp.P.geom (bi.A.run G).2)
    (spH : Cuts3 L → RootsO → (j : ℕ) → Hist → SlotPoly K (bi.jp.P.draws j))
    (hformH : ∀ cu c4 jr rt bga rs, JcSlotsDef bi.jp.P bga rs → ∀ j ∈ w16r2RelKs 0,
      FormAt U bi.jp.P (Poly4 cu c4 jr rt) (fun j h => (spH cu rt j h).Φ) bga rs j) :
    ∀ G bga rs acc, AccTJ4G LC U key domain hs hL k (jcAt4H bi fH G) G bga rs acc → ∀ i, i < 1 →
      (∀ j, j < i → SchedGd (w16r2DH bi.jp.P spH j) (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2) bga
        rs) →
      SchedVan U bi.jp.P (w16r2DH bi.jp.P spH i) (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2) bga rs := by
  intro G bga rs acc hT i _ _
  have hT' := jcAccTJ4_maskedG LC U key domain hs hL k (jcAt4H bi fH G) R Poly4 hF4 G bga rs acc hT
  exact jcAlg_hvHG LC U hU hbij key domain hs hL (jcJpH bi.jp fH G) k bi.hdrLen R Wd
    (fun cu rt => Poly4 cu (cut4 key domain hs hL bi.jpos bi.A G) (jr4 bi.jpos bi.A G) rt) _ bi.msX hlin hN bi.A spH
    G bga rs acc hT' (hdec G hT.1.1)
    (hformH _ _ _ _ bga rs (jcSlotsDef_ofG LC key domain (jcJpH bi.jp fH G) k bi.hdrLen G (bi.A.run G) bga rs acc
      hT.1))

/-- **`hbr` at `LC` from a code table and a cover** (twin of `AlgH4.jcHbr4H`; the acceptance is not read). -/
theorem jcHbr4HG {ι π κ : Type} (U : K) (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L) (k : ℕ)
    (bi : BlkInst4 K L SrcC FP S Lay) (fH : (HIn → Dig) → SrcC → FirstBlock FP) (fams : List (ℕ × ℕ))
    (Alk : List (QB L × Dig) → ι ⊕ (π ⊕ π) → Tup K) (T : κ → Tup K)
    (hTtab : ∀ j, ∃ t0, CodeTable fams bi.Pb.exp bi.Pb.act S.nG t0 ∧ T j = tupK t0)
    (hcov : ∀ G q, W16Query bi.Pb Lay bi.Bp (bi.xtE (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2)) q →
      ∃ l, Alk (cutsOf key domain hs hL bi.A G).1 l = tupK q) :
    ∀ G bga rs acc, AccTJ4G LC U key domain hs hL k (jcAt4H bi fH G) G bga rs acc →
      ¬ W16Lookups S bi.Pb Lay bi.Bp (bi.xtE (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2)) fams →
      ∃ l, ∀ j, T j ≠ Alk (cutsOf key domain hs hL bi.A G).1 l :=
  fun G _ _ _ _ hn => hbr_w16_of_cover (Alk (cutsOf key domain hs hL bi.A G).1) T hTtab (hcov G) hn

end Four

/-! ## 3. The start claims and the helper relation at `LC` -/

section Outcome

variable {K : Type} [Field K] [Algebra GF K] [Fintype K] [DecidableEq K] {L : ℕ} (LC : (HIn → Dig) → LaterCh)
variable {S : ZK60.Block.BlockShape} {SrcC FP : Type} {Lay : W16Layout S CtU1 CwU1 CgU1 CjU1 CdU1 CfU1}

/-- **`hgdR` at `LC`** (twin of `SchedH4.jcHgdR4H`; the acceptance is not read). -/
theorem jcHgdR4HG (U : K) (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (k : ℕ) (bi : BlkInst4 K L SrcC FP S Lay)
    (fH : (HIn → Dig) → SrcC → FirstBlock FP) (hdr : bi.jp.P.draws = ZK60.Exec.Block.W16R2.shieldDraws)
    (xc : (k : ℕ) → Cuts3 L → RootsO → Fp2 × Fp2 × Fp2 → ℕ → (Fin (tauU1 k) → Bool) → K)
    (pwc : (k : ℕ) → Cuts3 L → RootsO → Fin (mpadU1 k) → (Fin (tauU1 k) → Bool) → K)
    (hcard : 78 < Fintype.card K) (hLay : LayR (c := c0) Lay) :
    ∀ G bga rs acc, AccTJ4G LC U key domain hs hL k (jcAt4H bi fH G) G bga rs acc →
      (∀ i, i < 4 → SchedGd (w16r2DR bi.jp.P (algSp U (algShapeU1 bi.jp.P hdr)
          (dtU1 bi.Pb Lay bi.Bp bi.jp.P hdr bi.xtE xc pwc) hcard) i)
        (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2) bga rs) →
      W16Rels S bi.Pb Lay bi.Bp (bi.xtE (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2)) :=
  fun _ bga rs _ _ hall => w16Rels_of_algGood (algShapeU1 bi.jp.P hdr) (dtU1 bi.Pb Lay bi.Bp bi.jp.P hdr bi.xtE xc pwc)
    bi.Pb Lay bi.Bp bi.xtE encU1 encHtU1 (hspecU1 bi.Pb Lay bi.Bp bi.jp.P hdr bi.xtE xc pwc) hLay.tok hLay.hd _ _ bga
    (algGood_of_gd U _ _ hcard _ _ bga rs hall)

/-- **`hgdH` at `LC`** (twin of `SchedH4.jcHgdH4H`; the acceptance is not read). -/
theorem jcHgdH4HG (U : K) (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (k : ℕ) (bi : BlkInst4 K L SrcC FP S Lay)
    (fH : (HIn → Dig) → SrcC → FirstBlock FP) (hdr : bi.jp.P.draws = ZK60.Exec.Block.W16R2.shieldDraws)
    (hcard : 78 < Fintype.card K) (sh : AlgShape bi.jp.P) (dt : AlgData K L sh)
    (D4 : Cuts3 L → RootsO → CmData K bi.jp.P) :
    ∀ G bga rs acc, AccTJ4G LC U key domain hs hL k (jcAt4H bi fH G) G bga rs acc →
      (∀ i, i < 1 → SchedGd (w16r2DH bi.jp.P (spHU1 U hcard bi.jp.P hdr sh dt D4 bi.Pb S.nG) i)
        (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2) bga rs) →
      HGdU1 U bi.jp.P sh dt D4 bi.Pb S.nG (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2) bga :=
  fun _ bga rs _ _ hall => hgdU1_of U hcard bi.jp.P hdr sh dt D4 bi.Pb S.nG _ _ bga rs (hall 0 (by norm_num))

/-- On J's acceptance at `LC` with the decoder's shape, the bases `α` and `β` are canonical (twin of
`SchedH4.jcBga_canon`). -/
theorem jcBga_canonG {SrcC' FP' : Type} (key : Option Dig) (domain : List UInt8) (J : JParams SrcC' FP')
    (k hdrLen : ℕ) (G : QB L → Dig) (out : JOut) (bga : Fp2 × Fp2 × Fp2) (rs : List SlotRec) (acc : Acc)
    (hw : JAccWG LC key domain J k hdrLen G out bga rs acc) (hsh : CoreShape J.P.geom out.2)
    (h0 : 0 < J.P.geom.slots.length) (prog : List SlotS) (pubs : PubTabs) (hdef : J.P.define = defineS prog pubs) :
    bga.2.2.Canon ∧ bga.1.Canon := by
  have hsd := jcSlotsDef_ofG LC key domain J k hdrLen G out bga rs acc hw
  obtain ⟨-, -, t4, -, -, -, hW, -, -, -, -⟩ := hw
  obtain ⟨hlen, -⟩ := jcLoop_fns (liftH G) J.P _ _ _ _ _ rs acc t4 hW
  have hr0 : 0 < rs.length := by
    rw [hlen, hsh.1]
    exact h0
  obtain ⟨df, hdf, -⟩ := hsd 0 rs[0] (List.getElem?_eq_getElem hr0)
  rw [hdef] at hdf
  have hc := (defineS_ok hdf).1
  exact ⟨hc.1, hc.2.1⟩

/-- **`hhr` at `LC`** (twin of `SchedH4.jcHhr4H`; `hdec` diagonal at `JBlockAccG LC`). -/
theorem jcHhr4HG (U : K) (hU : U ^ 2 = algebraMap GF K 7) (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L) (k : ℕ)
    (bi : BlkInst4 K L SrcC FP S Lay) (fH : (HIn → Dig) → SrcC → FirstBlock FP)
    (hdr : bi.jp.P.draws = ZK60.Exec.Block.W16R2.shieldDraws)
    (hsl : bi.jp.P.geom.slots = ZK60.Exec.Block.W16R2.shieldSlots)
    {cnA cnM ioIn ioOut : ℕ} (pubs : PubTabs)
    (hdef : bi.jp.P.define = defineS (DefW16.progW16 (cfgU1 cnA cnM) ioIn ioOut) pubs)
    (hlc : bi.jp.P.logCols = 14) (hls : bi.jp.P.logupSumClaim = DefW16.logupSumW16 (cfgU1 cnA cnM))
    (D4 : Cuts3 L → RootsO → CmData K bi.jp.P) (DofA : List (QB L × Dig) → CmData K bi.jp.P)
    (hcsH : ∀ cu c4 jr rt, bi.csX4 cu c4 jr rt .h (DefW16.logupSumW16 c0)
      = Link.claimSem U ((D4 cu rt).rows .h) (rowLog bi.jp.P .h) ((D4 cu rt).Q .h) ((D4 cu rt).X .h)
        (DefW16.logupSumW16 c0))
    (hDA : ∀ G off log b, aPl U bi.jp.P (DofA (cutsOf key domain hs hL bi.A G).1) off log b
      = aPl U bi.jp.P (D4 (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2)) off log b)
    (hdec : ∀ G : QB L → Dig, JBlockAccG LC key domain (jcJpH bi.jp fH G) k bi.hdrLen G (bi.A.run G) →
      CoreCanon (bi.A.run G).2 ∧ CoreShape bi.jp.P.geom (bi.A.run G).2) :
    ∀ G bga rs acc, AccTJ4G LC U key domain hs hL k (jcAt4H bi fH G) G bga rs acc →
      HGdU1 U bi.jp.P (algShapeU1 bi.jp.P hdr)
        (dtU1 bi.Pb Lay bi.Bp bi.jp.P hdr bi.xtE (xcU1 U bi.jp.P D4 bi.Pb Lay bi.Bp)
          (pwcU1 U bi.jp.P D4 bi.Pb Lay bi.Bp)) D4 bi.Pb S.nG
        (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2) bga →
      ∃ Hh, HelperRel (fun l => fold (bga.1.toK U) (bga.2.1.toK U)
          (AlkU1 U bi.jp.P bi.Pb Lay bi.Bp DofA (cutsOf key domain hs hL bi.A G).1 l))
        (fun j => fold (bga.1.toK U) (bga.2.1.toK U) (TU1 bi.Pb S.nG j))
        (mlkU1 U bi.jp.P DofA (cutsOf key domain hs hL bi.A G).1) (bga.2.2.toK U) Hh := by
  intro G bga rs acc hT hG
  obtain ⟨hα, hβ⟩ := jcBga_canonG LC key domain (jcJpH bi.jp fH G) k bi.hdrLen G (bi.A.run G) bga rs acc hT.1
    (hdec G hT.1.1).2 (by
      show 0 < bi.jp.P.geom.slots.length
      rw [FourCut.SchedH4.jcShield_len _ hsl]
      norm_num) _ pubs hdef
  obtain ⟨hHost, hLz, hTab, hHU⟩ := hG
  have hx : ∀ k', k' ∈ algHosts → ∀ κ (hκ : κ < segLn (ZK60.Exec.Slot.W16R2.draws shU1 k') .mu
      - segLn (ZK60.Exec.Slot.W16R2.draws shU1 k') .zeta), relCount k' ≤ κ →
      ∀ b : Fin (tauU1 k') → Bool,
        xcU1 U bi.jp.P D4 bi.Pb Lay bi.Bp k' (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2) bga κ b
          = 0 := by
    intro k' hk κ hκ hr b
    have e := (hHost k' hk).1 ⟨κ, hκ⟩ b
    rwa [dtU1_cl_xc bi.Pb Lay bi.Bp bi.jp.P hdr _ _ _ k' _ _ bga ⟨κ, hκ⟩ b hr] at e
  have hD := fun κ (h1 : 6 ≤ κ) (h2 : κ < 16) (b : Fin 19 → Bool) =>
    hx 14 (by decide) κ (by show κ < 16; exact h2) (by show 6 ≤ κ; exact h1) b
  have hQ := fun κ (h1 : 1 ≤ κ) (h2 : κ < 4) (b : Fin 19 → Bool) =>
    hx 15 (by decide) κ (by show κ < 4; exact h2) (by show 1 ≤ κ; exact h1) b
  have hK := fun κ (h1 : 1 ≤ κ) (h2 : κ < 4) (b : Fin 17 → Bool) =>
    hx 16 (by decide) κ (by show κ < 4; exact h2) (by show 1 ≤ κ; exact h1) b
  have hS := fun κ (h1 : 4 ≤ κ) (h2 : κ < 9) (b : Fin 19 → Bool) =>
    hx 17 (by decide) κ (by show κ < 9; exact h2) (by show 4 ≤ κ; exact h1) b
  have hF := fun κ (h1 : 1 ≤ κ) (h2 : κ < 6) (b : Fin 21 → Bool) =>
    hx 18 (by decide) κ (by show κ < 6; exact h2) (by show 1 ≤ κ; exact h1) b
  have hcl0 : bi.csX4 (cutsOf key domain hs hL bi.A G) (cut4 key domain hs hL bi.jpos bi.A G) (jr4 bi.jpos bi.A G)
      (rootsOf (bi.A.run G).2) .h bi.jp.P.logupSumClaim = bi.jp.P.logupSumClaim.value.toK U := hT.2.1.2.2
  rw [hls, logupSumW16_cfgU1, hcsH] at hcl0
  have hcl := hcl0.trans (Fp2.toK_zero U)
  have hfun : aPl U bi.jp.P (DofA (cutsOf key domain hs hL bi.A G).1)
      = aPl U bi.jp.P (D4 (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2)) := by
    funext off log b
    exact hDA G off log b
  refine hhr_core_u1 U hU bi.jp.P (D4 (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2))
    (show bi.jp.P.logCols = 14 from hlc) bi.Pb Lay bi.Bp S.nG bga hα hβ hD hQ hK hS hF hLz.1 hTab.1 hcl hHU _
    (fun l => ?_) _ (fun j => ?_)
  · rcases l with ⟨s, b⟩ | ⟨d, j, b⟩ | ⟨d, j, b⟩
    · cases s <;> (simp only [AlkU1, sgTupU1, lkAtU1, lkTupU1, expTupU1, actTupU1]; rw [hfun])
    · simp only [AlkU1, lkAtU1, lkTupU1]
      rw [hfun]
    · simp only [AlkU1, lkAtU1, lkTupU1]
      rw [hfun]
  · simp only [mlkU1, ZK60.Exec.Block.Join.W16U1.Tab.multTabU1]
    rw [hfun]

end Outcome

/-! ## Non-vacuity -/

section NonVac

/-- The parameter set whose `define` refuses every slot (the failure control's parameters). -/
def pRefuse (P : BlockParams) : BlockParams := { P with define := fun _ _ _ => .error "refused" }

/-- The component's non-vacuity: the slot-definition predicate `JcSlotsDef` (what `jcSlotsDef_ofG` extracts from
every acceptance at `LC`) holds of the fixture's record list, the empty one, at any parameters; failure control: at
parameters whose `define` refuses every slot it fails at every one-record list. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := List SlotRec
  premises rs := rs = []
  honestAccepts rs := (∀ (P : BlockParams) (bga : Fp2 × Fp2 × Fp2), JcSlotsDef P bga rs) ∧
    ∀ (P : BlockParams) (bga : Fp2 × Fp2 × Fp2) (r : SlotRec), ¬ JcSlotsDef (pRefuse P) bga [r]

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨[], rfl, FourCut.AlgJ4.jcSlotsDef_nil, fun P bga r h => by
    obtain ⟨df, hdf, -⟩ := h 0 r (by simp)
    exact absurd hdf (by simp [pRefuse])⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.SBPo
