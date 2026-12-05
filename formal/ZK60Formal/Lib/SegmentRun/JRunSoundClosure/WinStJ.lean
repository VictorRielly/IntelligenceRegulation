/-
D102 step 7, lane J7 WINDOW CORES (profile J, `w16b6j-dev-v1`), piece W29: **the four stage windows at J** (the ruling
on FINDING 7, option (a)): every positional and round premise of `WinStL`'s two plug-ins, discharged at J's installed
stage data, and the four caps.

Starts (stage header `H`; IN-C `H = |hdr| + 4`, `m = 15`; OUT-C `H = hdrO`, `m = 2`):
* the LogUp windows at `s = H + 1` (`< H + 4`, LogUp's window; `stLk_ws`);
* the slots + define windows at IN-C `s = H + 20`, OUT-C `s = H + 8` (above the define polynomials' `H` root
  `H + 4 + m` and below every define window `stgDefPos … ≥ H + (7 + m)`: `stDef_ws`, `stDef_wk`).
No common start exists (`stNoCommon_in`, `stNoCommon_out`: the failure fixture of FINDING 7).

* `VwLoc` at the starts: **`stInLk_hΛ`** (`Stages.RunFSJ.jcsf_vwLoc_ΛI`, J's root below `H + 1`), **`stInSD_hΦ`**
  (`jcsf_vwLoc_ΦIC` with the IO semantics `vwLoc_jCsIOI` / `RunEp.endpointClaim_loc`), **`stInSD_hF`** (the slot
  polynomial at any `n > H + 19`: `vwLoc_FstIC_at`, `ComposeI.jcsci_vwLoc_FstIC` at a general bound); **`stOutLk_hΛ`**
  (`RunFSO.jcsf_vwLoc_ΛO`), **`stOutSD_hΦ`** (`jcsf_vwLoc_ΦO`, `vwLoc_jCsIOO`), **`stOutSD_hF`** (`vwLoc_FstO_at`);
  `stIn_rootPos` (J's root `|hdr| + 1` is below both IN-C starts);
* the round premises: **`stInLk_hR`** (`InCSat.jcsi_lu_rbr`), `stInLk_he` (`shdP_eI ≤ 2^19`), **`stInSD_hR`**
  (`ssh_inc_rbrC`, IO degrees `InC.jcsi_ioDeg`), `stInSD_he` (`sshDgI ≤ 4`), `stInSD_hd` (slot degrees `≤ 4`,
  `InstJ.jcsj_inc_deg`); **`stOutLk_hR`** (`stgLkOut_rbr`), `stOutLk_he`, **`stOutSD_hR`** (`ssh_outc_rbr`,
  `OutC.jcso_ioDeg`), `stOutSD_he` (`sshDgO ≤ 12`), `stOutSD_hd` (slot degrees `≤ 5 ≤ 12`, `jcsj_outc_deg`);
* the caps: IN-C LogUp `scEps (2^19)`, IN-C slots + define `2·scEps 4`; OUT-C LogUp `scEps (2^16)`, OUT-C slots + define
  `2·scEps 12` (**`stJCap_lt_one`**, `stJCap_pos`); per stage `scEps (2^19) + 2·scEps 4` and
  `scEps (2^16) + 2·scEps 12`, each below `1` (`stJStage_lt_one`).

Named premises (instance facts, none carrying a conclusion): `StgSame` of the stage parameters, `lt ≤ lc`, IN-C's
`clog2 inEpWords = 8` and `V ≤ 2^17` (as `WinStR`), the header bound `n0 ≤ s`, and OUT-C's `Rt.rootPos < hdrO + 8`
(`hpos8`, as `WinCvStU.stOutUCover`).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the four caps strictly between `0` and `1`; the starts meet their window
bounds at every header (`H + 1 < H + 4`, `H + 20 < H + (7 + 15)`, `H + 8 < H + (7 + 2)`); failure fixture: no single start
serves LogUp and the define polynomials of either stage (`stNoCommon_in`, `stNoCommon_out`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.WinStL
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.WinStR

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.WinStJ

open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound ZK60.StageX ZK60.TokenRun
open ZK60.Exec.StageV ZK60.Exec.StageCheck
open ZK60.J (Entry RunSteps StageSteps)
open ZK60.J.Run
open ZK60.ProtocolClassify
open ZK60.Circuit (gP GF)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages (jcsEv)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.InCSat (jcsi_ΛI jcsi_lu_rbr)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.InC (jcsi_ioDeg)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.OutC (jcso_ioDeg)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.RunEp (endpointClaim endpointClaim_spec endpointClaim_loc)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.RunFSJ (jcsf_vwLoc_ΛI jcsf_vwLoc_ΦIC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.RunFSO (jcsf_vwLoc_ΛO jcsf_vwLoc_ΦO)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSc (scEps)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinCapLS (scEps_mono jLkCap_lt_one sshDgI_le2 sshDgO_le12 stCap_pos
  stCap_lt_one)
open scoped ENNReal

/-! ## 1. The starts -/

section Starts

variable {K : Type} [Field K] [Algebra GF K] {L : ℕ}

/-- **The LogUp window's start is before LogUp's window** (`(stgLkSqV …).a = hdrLen + 4`). -/
theorem stLk_ws (hdrLen : ℕ) : hdrLen + 1 < hdrLen + 4 := by omega

/-- **Every define window starts after `s`** when `s < hdrLen + (7 + m)` (`stgDefPos … ≥ hdrLen + (7 + m)`). -/
theorem stDef_ws (P0 : Block.BlockParams) (m hdrLen : ℕ) (absOf : QB L → Option (List UInt8))
    (Φ : StgVw L → (k : ℕ) → List Fp2 × List (List Fp2) → (Fin (P0.draws k) → K) → K) (dg : ℕ → ℕ) (s : ℕ)
    (hs : s < hdrLen + (7 + m)) : ∀ sx ∈ stgDefsV P0 m hdrLen absOf Φ dg, s < sx.a := by
  intro sx hsx
  obtain ⟨k, -, rfl⟩ := List.mem_map.mp hsx
  show s < stgDefPos P0 m hdrLen k
  unfold stgDefPos
  omega

/-- **Every slot window starts after `s`** when `s < hdrLen + (7 + m)`. -/
theorem stDef_wk (P0 : Block.BlockParams) (m hdrLen s : ℕ) (hs : s < hdrLen + (7 + m)) :
    ∀ k, k < P0.geom.slots.length → s < stgDefPos P0 m hdrLen k + (P0.draws k + 3) := by
  intro k _
  unfold stgDefPos
  omega

/-- **Failure fixture of FINDING 7 at IN-C**: no start is both before LogUp's window and above the define
polynomials' `H` root. -/
theorem stNoCommon_in (hdrLen s : ℕ) : ¬ (s < hdrLen + 4 ∧ hdrLen + 4 + 15 < s) := by omega

/-- **Failure fixture of FINDING 7 at OUT-C.** -/
theorem stNoCommon_out (hdrLen s : ℕ) : ¬ (s < hdrLen + 4 ∧ hdrLen + 4 + 2 < s) := by omega

end Starts

/-! ## 2. Locality at the starts -/

section Loc

variable {K : Type} [Field K] [Algebra GF K] {L : ℕ}

/-- **IN-C's slot polynomial reads the view below any `n > hdrLen + 19`** (`ComposeI.jcsci_vwLoc_FstIC` at a general
bound; at the constant family `vdWin Vi`). -/
theorem vwLoc_FstIC_at [DecidableEq K] (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (tag : MTag) (h64 : 64 ≤ L) (P0 : Block.BlockParams) (Vi : IncV) (n0 hdrLen lc h Q e rA rH S : ℕ)
    (csIO : StgVw L → Block.Cm → Block.ZClaim → K) (n : ℕ) (hn : hdrLen + 4 + 15 < n) (hIOl : VwLoc n csIO)
    (k : ℕ) (sn : StageFS.SeenS) :
    VwLoc n (fun v => stgFstIC U hbij tag h64 P0 (vdWin Vi) n0 hdrLen 15 lc h Q e rA rH S csIO v k sn) := by
  intro v v' h1 h2
  have hc := vwLoc_stgCsv U tag h64 lc h Q e rA rH hdrLen (hdrLen + 4 + 15) n (by omega) hn csIO hIOl v v' h1 h2
  have hR := vwLoc_stgRv U tag h64 S (hdrLen + 3) n (by omega) v v' h1 h2
  show stgFRC U hbij P0 (fun _ ch => Vi.bp (incCtx Vi.pub ch)) (fun _ k => incElog Vi.pub Vi.geo.bLogN k)
      (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero)) (stgCsv U tag h64 lc h Q e rA rH hdrLen (hdrLen + 4 + 15) csIO)
      (stgRv U tag h64 S (hdrLen + 3)) v k sn
    = stgFRC U hbij P0 (fun _ ch => Vi.bp (incCtx Vi.pub ch)) (fun _ k => incElog Vi.pub Vi.geo.bLogN k)
      (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero)) (stgCsv U tag h64 lc h Q e rA rH hdrLen (hdrLen + 4 + 15) csIO)
      (stgRv U tag h64 S (hdrLen + 3)) v' k sn
  unfold stgFRC
  beta_reduce
  rw [hc, hR]

/-- **OUT-C's slot polynomial reads the view below any `n > hdrLen + 6`** with `n0 ≤ n` (`ComposeO.jcsc_vwLoc_FstO` at
a general bound). -/
theorem vwLoc_FstO_at [DecidableEq K] (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (tag : MTag) (h64 : 64 ≤ L) (P0 : Block.BlockParams) (Vo : OutcV) (n0 hdrLen lc h Q e rA rH S : ℕ)
    (csIO : StgVw L → Block.Cm → Block.ZClaim → K) (n : ℕ) (hn : hdrLen + 4 + 2 < n) (hn0 : n0 ≤ n)
    (hIOl : VwLoc n csIO) (k : ℕ) (sn : StageFS.SeenS) :
    VwLoc n (fun v => stgFstO U hbij tag h64 P0 (vdWout (fun _ => Vo)) n0 hdrLen lc h Q e rA rH S csIO v k sn) := by
  intro v v' h1 h2
  have hc := vwLoc_stgCsv U tag h64 lc h Q e rA rH hdrLen (hdrLen + 4 + 2) n (by omega) hn csIO hIOl v v' h1 h2
  have hR := vwLoc_stgRv U tag h64 S (hdrLen + 3) n (by omega) v v' h1 h2
  have hw : v.2.take n0 = v'.2.take n0 := by
    have h3 := congrArg (fun l => l.take n0) h2
    simp only [List.take_take, Nat.min_eq_left hn0] at h3
    exact h3
  show stgFR U hbij P0 (fun v _ => (vdWout (fun _ => Vo) (v.2.take n0)).bp) OutcV.bga
      (stgCsv U tag h64 lc h Q e rA rH hdrLen (hdrLen + 4 + 2) csIO) (stgRv U tag h64 S (hdrLen + 3)) v k sn
    = stgFR U hbij P0 (fun v _ => (vdWout (fun _ => Vo) (v.2.take n0)).bp) OutcV.bga
      (stgCsv U tag h64 lc h Q e rA rH hdrLen (hdrLen + 4 + 2) csIO) (stgRv U tag h64 S (hdrLen + 3)) v' k sn
  unfold stgFR
  beta_reduce
  rw [hc, hR, hw]

/-- **J's root is below both IN-C starts** (`JRt.rootPos = |hdr| + 1`; stage header `|hdr| + 4`). -/
theorem stIn_rootPos {SrcC Bytes InSeg OutSeg Blk WideClaims JointProof : Type} {key : Option Dig}
    {domain : List UInt8}
    {E : (QB L → Dig) → Entry (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof)}
    {R : (QB L → Dig) → RunSteps (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof)}
    {I : (QB L → Dig) → StageSteps (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof)}
    (Rt : JRt key domain L E R I) :
    Rt.rootPos < Rt.hdr.length + 4 + 1 ∧ Rt.rootPos < Rt.hdr.length + 4 + 20 := by
  unfold JRt.rootPos
  omega

variable (U : K) (tag : MTag) (h64 : 64 ≤ L)

/-- **IN-C's LogUp predicate reads the view below its window's start `H + 1`** (J's root `pos ≤ H`). -/
theorem stInLk_hΛ (P : InPublic shieldS0) (I : IncPub) (Epad : Fin P.V → (Fin 12 → Bool) → GF) (H : ℕ)
    (xJ : List (QB L × Dig) → Option (List UInt8) → ℕ → K) (pos : ℕ) (hp : pos < H + 1) :
    VwLoc (H + 1) (jcsi_ΛI U tag h64 P I Epad H xJ pos) :=
  jcsf_vwLoc_ΛI U tag h64 P I Epad H xJ pos (H + 1) (by omega) hp

/-- **OUT-C's LogUp predicate reads the view below its window's start `H + 1`.** -/
theorem stOutLk_hΛ [DecidableEq K] (O : OutcPub) (H : ℕ) : VwLoc (H + 1) (shd_ΛO U tag h64 O H) :=
  jcsf_vwLoc_ΛO U tag h64 O H (H + 1) (by omega)

variable (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))

/-- **IN-C's define polynomials read the view below the union window's start `H + 20`** (J's root `pos < H + 20`,
the schedule's header bound `n0 ≤ H + 20`). -/
theorem stInSD_hΦ (kS : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (P0 : Block.BlockParams) (Vi : IncV) (n0 H lc h Q e rA rH : ℕ)
    (xJ : List (QB L × Dig) → Option (List UInt8) → ℕ → K) (pos : ℕ) (hp : pos < H + 20) (hn0 : n0 ≤ H + 20) :
    ∀ k hh, VwLoc (H + 20) (fun v => sshΦIC U hbij tag h64 P0 Vi n0 H 15 lc h Q e rA rH
      (jCsIOI U jcsEv xJ pos (endpointClaim tag L h64 kS domain hs hL U)) v k hh) := fun k hh =>
  jcsf_vwLoc_ΦIC U tag h64 hbij P0 Vi n0 H 15 lc h Q e rA rH _ (H + 20)
    (vwLoc_jCsIOI U jcsEv xJ pos (H + 20) hp _ (endpointClaim_loc tag L h64 kS domain hs hL U (by omega)))
    (by omega) hn0 k hh

/-- **IN-C's slot polynomials read the view below the union window's start `H + 20`.** -/
theorem stInSD_hF [DecidableEq K] (kS : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (P0 : Block.BlockParams) (Vi : IncV) (n0 H lc h Q e rA rH S : ℕ)
    (xJ : List (QB L × Dig) → Option (List UInt8) → ℕ → K) (pos : ℕ) (hp : pos < H + 20) :
    ∀ k sn, VwLoc (H + 20) (fun v => stgFstIC U hbij tag h64 P0 (vdWin Vi) n0 H 15 lc h Q e rA rH S
      (jCsIOI U jcsEv xJ pos (endpointClaim tag L h64 kS domain hs hL U)) v k sn) := fun k sn =>
  vwLoc_FstIC_at U hbij tag h64 P0 Vi n0 H lc h Q e rA rH S _ (H + 20) (by omega)
    (vwLoc_jCsIOI U jcsEv xJ pos (H + 20) hp _ (endpointClaim_loc tag L h64 kS domain hs hL U (by omega))) k sn

/-- **OUT-C's define polynomials read the view below the union window's start `H + 8`** (J's root `pos < H + 8`,
`n0 ≤ H + 8`). -/
theorem stOutSD_hΦ (P0 : Block.BlockParams) (Vo : OutcV) (n0 H lc h Q e rA rH : ℕ)
    (xJ : List (QB L × Dig) → Option (List UInt8) → ℕ → K) (pos : ℕ) (hp : pos < H + 8) (hn0 : n0 ≤ H + 8) :
    ∀ k hh, VwLoc (H + 8) (fun v => sshΦO U hbij tag h64 P0 (fun _ => Vo) n0 H lc h Q e rA rH
      (jCsIOO U jcsEv xJ pos) v k hh) := fun k hh =>
  jcsf_vwLoc_ΦO U tag h64 hbij P0 (fun _ => Vo) n0 H lc h Q e rA rH _ (H + 8)
    (vwLoc_jCsIOO U jcsEv xJ pos (H + 8) hp) (by omega) hn0 k hh

/-- **OUT-C's slot polynomials read the view below the union window's start `H + 8`.** -/
theorem stOutSD_hF [DecidableEq K] (P0 : Block.BlockParams) (Vo : OutcV) (n0 H lc h Q e rA rH S : ℕ)
    (xJ : List (QB L × Dig) → Option (List UInt8) → ℕ → K) (pos : ℕ) (hp : pos < H + 8) (hn0 : n0 ≤ H + 8) :
    ∀ k sn, VwLoc (H + 8) (fun v => stgFstO U hbij tag h64 P0 (vdWout (fun _ => Vo)) n0 H lc h Q e rA rH S
      (jCsIOO U jcsEv xJ pos) v k sn) := fun k sn =>
  vwLoc_FstO_at U hbij tag h64 P0 Vo n0 H lc h Q e rA rH S _ (H + 8) (by omega) hn0
    (vwLoc_jCsIOO U jcsEv xJ pos (H + 8) hp) k sn

end Loc

/-! ## 3. The round premises at J -/

section Rbr

variable {K : Type} [Field K] [Algebra GF K] [Fintype K] [DecidableEq K] {L : ℕ}

/-- **IN-C's LogUp run is round-by-round sound** at J's installed data. -/
theorem stInLk_hR (U : K) (tag : MTag) (h64 : 64 ≤ L) (P : InPublic shieldS0) (I : IncPub)
    (Epad : Fin P.V → (Fin 12 → Bool) → GF) (H : ℕ) (xJ : List (QB L × Dig) → Option (List UInt8) → ℕ → K)
    (pos : ℕ) (absOf : QB L → Option (List UInt8)) (hV : P.V ≤ 2 ^ 17) :
    (stgLkSqV 15 H shdP_eI absOf (jcsi_ΛI U tag h64 P I Epad H xJ pos)).Rbr :=
  jcsi_lu_rbr U tag h64 P I Epad H xJ pos H absOf hV

/-- IN-C's LogUp escape count is `2^19`. -/
theorem stInLk_he : shdP_eI ≤ 2 ^ 19 := le_rfl

/-- **OUT-C's LogUp run is round-by-round sound** at J's installed data. -/
theorem stOutLk_hR (U : K) (tag : MTag) (h64 : 64 ≤ L) (O : OutcPub) (H : ℕ) (absOf : QB L → Option (List UInt8)) :
    (stgLkSqV 2 H shdP_eO absOf (shd_ΛO U tag h64 O H)).Rbr :=
  stgLkOut_rbr H absOf _ _ _

/-- OUT-C's LogUp escape count is `2^16`. -/
theorem stOutLk_he : shdP_eO ≤ 2 ^ 16 := le_rfl

/-- **IN-C'S DEFINE DRAWS ARE ROUND-BY-ROUND SOUND** at J's installed data (`ssh_inc_rbrC`; the IO degrees by
`jcsi_ioDeg`, as `WinStR.stInC_hR`). -/
theorem stInSD_hR (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (hU : U ^ 2 = algebraMap GF K 7)
    (tag : MTag) (h64 : 64 ≤ L) (kS : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (P0 : Block.BlockParams) (Vi : IncV) (n0 H lc h Q e rA rH : ℕ)
    (xJ : List (QB L × Dig) → Option (List UInt8) → ℕ → K) (pos : ℕ) (absOf : QB L → Option (List UInt8))
    (hPin : ∀ cx, StgSame P0 (Vi.bp cx)) (hlc : Vi.pub.lt ≤ lc) (hlw8 : clog2 Vi.pub.inEpWords = 8) :
    ∀ sx ∈ stgDefsV P0 15 H absOf (sshΦIC U hbij tag h64 P0 Vi n0 H 15 lc h Q e rA rH
        (jCsIOI U jcsEv xJ pos (endpointClaim tag L h64 kS domain hs hL U))) sshDgI, sx.Rbr := by
  have hIO0 : StgCsIODeg U hbij Vi.pub.epLogN (IncPrivIO0 Vi.pub)
      (jCsIOI U jcsEv xJ pos (endpointClaim tag L h64 kS domain hs hL U)) :=
    jcsi_ioDeg U hbij hU xJ pos Vi.pub.epLogN _ 6 8 256 _ (endpointClaim_spec tag L h64 kS domain hs hL U)
      (IncPrivIO0 Vi.pub) (fun p hp _ => le_trans (min_le_left _ _) (le_of_eq (hp.2.trans hlw8)))
  have hIO1 : StgCsIODeg U hbij Vi.geo.bLogN (IncPrivIO1 Vi.pub)
      (jCsIOI U jcsEv xJ pos (endpointClaim tag L h64 kS domain hs hL U)) :=
    jcsi_ioDeg U hbij hU xJ pos Vi.geo.bLogN _ 6 8 256 _ (endpointClaim_spec tag L h64 kS domain hs hL U)
      (IncPrivIO1 Vi.pub) (fun p hp hcm => absurd (hp.1.symm.trans hcm) (by decide))
  intro sx hsx
  obtain ⟨k, -, rfl⟩ := List.mem_map.mp hsx
  exact ssh_inc_rbrC U hbij tag h64 hU P0 Vi n0 H 15 lc h Q e rA rH _ _ hPin hlc hIO0 hIO1 k

/-- **OUT-C'S DEFINE DRAWS ARE ROUND-BY-ROUND SOUND** at J's installed data (`ssh_outc_rbr`, `jcso_ioDeg`). -/
theorem stOutSD_hR (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (hU : U ^ 2 = algebraMap GF K 7)
    (tag : MTag) (h64 : 64 ≤ L) (P0 : Block.BlockParams) (Vo : OutcV) (n0 H lc h Q e rA rH : ℕ)
    (xJ : List (QB L × Dig) → Option (List UInt8) → ℕ → K) (pos : ℕ) (absOf : QB L → Option (List UInt8))
    (hPout : StgSame P0 Vo.bp) (hlc : Vo.pub.lt ≤ lc) :
    ∀ sx ∈ stgDefsV P0 2 H absOf (sshΦO U hbij tag h64 P0 (fun _ => Vo) n0 H lc h Q e rA rH
        (jCsIOO U jcsEv xJ pos)) sshDgO, sx.Rbr := by
  intro sx hsx
  obtain ⟨k, -, rfl⟩ := List.mem_map.mp hsx
  exact ssh_outc_rbr U hbij tag h64 hU P0 (fun _ => Vo) n0 H lc h Q e rA rH (jCsIOO U jcsEv xJ pos) _
    (fun _ => hPout) (fun _ => hlc) (fun _ => jcso_ioDeg U hbij hU xJ pos Vo.geo.bLogN (OutcPrivIO Vo.pub)) k

end Rbr

section Deg

variable {K : Type} [Field K] [Algebra GF K] {L : ℕ}

/-- **IN-C's define escape counts are at most `4`** (`sshDgI ≤ 2`). -/
theorem stInSD_he (P0 : Block.BlockParams) (H : ℕ) (absOf : QB L → Option (List UInt8))
    (Φ : StgVw L → (k : ℕ) → List Fp2 × List (List Fp2) → (Fin (P0.draws k) → K) → K) :
    ∀ sx ∈ stgDefsV P0 15 H absOf Φ sshDgI, sx.e ≤ 4 := by
  intro sx hsx
  obtain ⟨k, -, rfl⟩ := List.mem_map.mp hsx
  show sshDgI k ≤ 4
  exact le_trans (sshDgI_le2 k) (by norm_num)

/-- **OUT-C's define escape counts are at most `12`.** -/
theorem stOutSD_he (P0 : Block.BlockParams) (H : ℕ) (absOf : QB L → Option (List UInt8))
    (Φ : StgVw L → (k : ℕ) → List Fp2 × List (List Fp2) → (Fin (P0.draws k) → K) → K) :
    ∀ sx ∈ stgDefsV P0 2 H absOf Φ sshDgO, sx.e ≤ 12 := by
  intro sx hsx
  obtain ⟨k, -, rfl⟩ := List.mem_map.mp hsx
  show sshDgO k ≤ 12
  exact sshDgO_le12 k

open ZK60.ProtocolClassify (shdP_P0in embFoldL shdU1_P0out)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.InstJ (jcsj_inc_deg jcsj_outc_deg)

variable (tag : MTag) (Rp : ZK60.RunShape.ClassifyRunPublicP ZK60.RunShape.Shield.shieldS0)

/-- **IN-C's slot degrees at J's installed `P0` are below `p` and at most `4`.** -/
theorem stInSD_hd (embDigest : Dig) (bInRow : ℕ) :
    ∀ k, k < (shdP_P0in tag Rp embDigest (embFoldL Rp.inp) bInRow).geom.slots.length →
      (Block.slotShape (shdP_P0in tag Rp embDigest (embFoldL Rp.inp) bInRow) k).2.2 < gP
        ∧ (Block.slotShape (shdP_P0in tag Rp embDigest (embFoldL Rp.inp) bInRow) k).2.2 ≤ 4 :=
  jcsj_inc_deg tag Rp embDigest bInRow

/-- **OUT-C's slot degrees at J's installed `P0` are below `p` and at most `12`.** -/
theorem stOutSD_hd (wDigest : Dig) (bOutRow : ℕ) :
    ∀ k, k < (shdU1_P0out tag Rp wDigest bOutRow).geom.slots.length →
      (Block.slotShape (shdU1_P0out tag Rp wDigest bOutRow) k).2.2 < gP
        ∧ (Block.slotShape (shdU1_P0out tag Rp wDigest bOutRow) k).2.2 ≤ 12 := by
  intro k hk
  obtain ⟨h1, h2⟩ := jcsj_outc_deg tag Rp wDigest bOutRow k hk
  exact ⟨h1, le_trans h2 (by norm_num)⟩

end Deg

/-! ## 4. The caps -/

/-- **The four stage window caps at J are below `1`**: IN-C LogUp `scEps (2^19)`, slots + define `2·scEps 4`; OUT-C
LogUp `scEps (2^16)`, slots + define `2·scEps 12`. -/
theorem stJCap_lt_one : scEps (2 ^ 19) < 1 ∧ ((2 : ℕ) : ℝ≥0∞) * scEps 4 < 1 ∧ scEps (2 ^ 16) < 1
    ∧ ((2 : ℕ) : ℝ≥0∞) * scEps 12 < 1 := by
  rw [WinStU.stU_scEps_mul, WinStU.stU_scEps_mul]
  exact ⟨stCap_lt_one.1, lt_of_le_of_lt (scEps_mono (by norm_num)) jLkCap_lt_one, stCap_lt_one.2,
    lt_of_le_of_lt (scEps_mono (by norm_num)) jLkCap_lt_one⟩

/-- `scEps a` is positive for `a > 0`. -/
theorem stJ_scEps_pos {a : ℕ} (ha : 0 < a) : (0 : ℝ≥0∞) < scEps a := by
  unfold scEps
  refine ENNReal.div_pos_iff.mpr ⟨?_, ENNReal.natCast_ne_top _⟩
  exact Nat.cast_ne_zero.mpr (Nat.mul_pos ha (pow_pos (Nat.succ_pos _) 2)).ne'

/-- **The four stage window caps at J are positive.** -/
theorem stJCap_pos : (0 : ℝ≥0∞) < scEps (2 ^ 19) ∧ (0 : ℝ≥0∞) < ((2 : ℕ) : ℝ≥0∞) * scEps 4
    ∧ (0 : ℝ≥0∞) < scEps (2 ^ 16) ∧ (0 : ℝ≥0∞) < ((2 : ℕ) : ℝ≥0∞) * scEps 12 :=
  ⟨stCap_pos.1, ENNReal.mul_pos (by norm_num) (stJ_scEps_pos (by norm_num)).ne', stCap_pos.2,
    ENNReal.mul_pos (by norm_num) (stJ_scEps_pos (by norm_num)).ne'⟩

/-- **Each stage's two caps together are below `1`**: IN-C `scEps (2^19) + 2·scEps 4 = scEps (2^19 + 8)`, OUT-C
`scEps (2^16) + 2·scEps 12 = scEps (2^16 + 24)`, both at most `scEps (2^26) < 1`. -/
theorem stJStage_lt_one : scEps (2 ^ 19) + ((2 : ℕ) : ℝ≥0∞) * scEps 4 < 1
    ∧ scEps (2 ^ 16) + ((2 : ℕ) : ℝ≥0∞) * scEps 12 < 1 := by
  have hadd : ∀ a b : ℕ, scEps a + scEps b = scEps (a + b) := by
    intro a b
    unfold scEps
    rw [ENNReal.div_add_div_same, ← Nat.cast_add, Nat.add_mul]
  rw [WinStU.stU_scEps_mul, WinStU.stU_scEps_mul, hadd, hadd]
  exact ⟨lt_of_le_of_lt (scEps_mono (by norm_num)) jLkCap_lt_one,
    lt_of_le_of_lt (scEps_mono (by norm_num)) jLkCap_lt_one⟩

/-! ## Non-vacuity -/

/-- The component's non-vacuity (gate convention): the four stage caps at J are strictly between `0` and `1`, each
stage's two caps together are below `1`, the starts meet their bounds at every header `H` (`H + 1 < H + 4`,
`H + 20 < H + (7 + 15)`, `H + 8 < H + (7 + 2)`); failure fixture: no single start serves both LogUp and the define
polynomials (`stNoCommon_in`, `stNoCommon_out`). -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := True
  honestAccepts _ := (scEps (2 ^ 19) < 1 ∧ ((2 : ℕ) : ℝ≥0∞) * scEps 4 < 1 ∧ scEps (2 ^ 16) < 1
      ∧ ((2 : ℕ) : ℝ≥0∞) * scEps 12 < 1)
    ∧ ((0 : ℝ≥0∞) < scEps (2 ^ 19) ∧ (0 : ℝ≥0∞) < ((2 : ℕ) : ℝ≥0∞) * scEps 4
      ∧ (0 : ℝ≥0∞) < scEps (2 ^ 16) ∧ (0 : ℝ≥0∞) < ((2 : ℕ) : ℝ≥0∞) * scEps 12)
    ∧ (scEps (2 ^ 19) + ((2 : ℕ) : ℝ≥0∞) * scEps 4 < 1 ∧ scEps (2 ^ 16) + ((2 : ℕ) : ℝ≥0∞) * scEps 12 < 1)
    ∧ (∀ H : ℕ, H + 1 < H + 4 ∧ H + 20 < H + (7 + 15) ∧ H + 8 < H + (7 + 2))
    ∧ (∀ H s : ℕ, ¬ (s < H + 4 ∧ H + 4 + 15 < s)) ∧ (∀ H s : ℕ, ¬ (s < H + 4 ∧ H + 4 + 2 < s))

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), trivial, stJCap_lt_one, stJCap_pos, stJStage_lt_one, fun H => ⟨stLk_ws H, by omega, by omega⟩,
    stNoCommon_in, stNoCommon_out⟩

end ZK60.Lib.SegmentRun.JRunSoundClosure.WinStJ
