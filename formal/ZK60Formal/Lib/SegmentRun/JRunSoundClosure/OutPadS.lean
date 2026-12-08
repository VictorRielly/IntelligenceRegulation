/-
Profile J v2 (D109), D105's own-query route (3), step (b') for OUT-C, the last public facts: **S's header is paddable
to OUT-C's profile header counts `(hlS, hqS)` and OUT-C's part has `preSq ≤ pre`, unconditionally**, so `hoff` at
`nX = 56` for S's OUT-C twin has only public premises.

* generic arithmetic: **`part_sq_le`** (a part with `preSq ≤ pre` has at most `len` squeezes), `shapeSq_le_defOffG`,
  **`shapeSq_le_defOff`** (the slots' squeezes are at most their operations `defOff`), **`jcBlkSq_le`** (a block's
  squeezes `HdrSq.jcBlkSq` are at most its operations `jBlkLen`), **`sqBlks_le_jBlksLen`**, **`jsoPOR_ps`** (OUT-C's
  part at any leaf rule has `preSq ≤ pre`);
* at S: **`hpsDS`** (IN-C's part), **`hpsOS`** (OUT-C's statement-free part `OutShS.pOS`), **`hP0S`** (S's header is
  `Pad (hlS cfg sJ) (hqS cfg sJ) Lq` at every statement, from the header fit `hhf` alone), and
  **`sOutRepTS_hoffS`**: `OutTwS.sOutRepTS_hoff` at `(hlS, hqS, pOS)` with `hP0`, `hps` discharged: for every kind
  at OUT-C's profile `jsoPfI (hlS cfg sJ) (hqS cfg sJ) (pOS cfg)` on the code's chain, at most `56` off-chain positions.

Named premises: `hhf` (S's header words fit `Lq`: a public fact of the pinned header, `FarDepSJ.hhf_of_pinS`), `hs`,
`hL` (domain facts), `hC` (the kind's chain encoding is the code's), `hL20`. None carries a conclusion. No probability
bound; the constant is untouched (`FixNXS.fixNX_le`, `nX_OUT = 56`).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): a part with `preSq = 2 ≤ pre = 5` and all other counts `0` has
`sq = 69 ≤ len = 77`; failure control: with `preSq = 20 > pre = 5` the squeezes (`87`) exceed the operations (`77`), so
`preSq ≤ pre` is load-bearing.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.OutShS
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.OutPadS

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Link ZK60.ProtocolClassify ZK60.J ZK60.J.Blk ZK60.J.Run
open ZK60.Exec.StageV (OutcV)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FDoomB (OffAt)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RepTwI (shapeSq_le_shapeLen rcInc_preSq_le)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OutTwS (Pad sOutRepTS sOutRepTS_hoff)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OutCntS (hlS hqS sqBlks)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OutShS (JsoPcsAR JsoPcsHR jsoPOR pOS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.HdrSq (jcBlkSq)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBInst (jpS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHBr (nBS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (viDS pDS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.ProfI (jsoPfI jsoRdI)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule)

/-! ## 1. Generic arithmetic -/

section Gen

/-- **A part with `preSq ≤ pre` has at most `len` squeezes.** -/
theorem part_sq_le (p : RtPart) (h : p.preSq ≤ p.pre) : p.sq ≤ p.len := by
  simp only [RtPart.sq, RtPart.len, RtPart.oBX, RtPart.oX, RtPart.oBH, RtPart.oH, RtPart.oBA, RtPart.oA]
  omega

/-- The slots' squeezes from slot `j` are at most their operations, when the shape list is the geometry's from `j`. -/
theorem shapeSq_le_defOffG (P : Block.BlockParams) :
    ∀ (j : ℕ) (ss : List (ℕ × ℕ × ℕ)), (∀ i, i < ss.length → Block.slotShape P (j + i) = ss.getD i (0, 0, 0)) →
      shapeSq P j ss ≤ Block.defOff P j ss.length
  | _, [], _ => Nat.zero_le _
  | j, s :: ss, h => by
    have h0 : Block.slotShape P j = s := by simpa using h 0 (by simp)
    have ih := shapeSq_le_defOffG P (j + 1) ss (fun i hi => by
      have h1 := h (i + 1) (by simp; omega)
      rwa [show j + (i + 1) = j + 1 + i by omega] at h1)
    simp only [List.length_cons, Block.defOff, shapeSq, h0]
    omega

/-- **The slots' squeezes are at most their operations.** -/
theorem shapeSq_le_defOff (P : Block.BlockParams) : shapeSq P 0 P.geom.slots ≤ Block.defOff P 0 P.geom.slots.length :=
  shapeSq_le_defOffG P 0 P.geom.slots (fun i _ => by simp [Block.slotShape])

/-- **A block's squeezes are at most its operations.** -/
theorem jcBlkSq_le {SrcC FP : Type} (J : ℕ → JParams SrcC FP) (mS : ℕ → ℕ) (cntA cntH : ℕ → ℕ → ℕ) (j : ℕ) :
    jcBlkSq J mS cntA cntH j ≤ jBlkLen J mS cntA cntH j := by
  have := shapeSq_le_defOff (J j).P
  unfold jcBlkSq jBlkLen
  omega

/-- The squeezes of the first `k` blocks are at most their operations with the `pb-run-*` absorbs. -/
theorem sqBlks_le_jBlksLen (c bl : ℕ → ℕ) (h : ∀ j, c j ≤ bl j) : ∀ k, sqBlks c k ≤ jBlksLen bl k
  | 0 => Nat.le_refl 0
  | k + 1 => by
    have ih := sqBlks_le_jBlksLen c bl h k
    have hk := h k
    simp only [sqBlks, jBlksLen]
    omega

/-- **OUT-C's part at any leaf rule has `preSq ≤ pre`** (`2 + shapeSq ≤ 11 + shapeLen`). -/
theorem jsoPOR_ps (lr : LeafRule) (Vo : OutcV) (S nA nH gA gH : ℕ) (pA : JsoPcsAR lr Vo) (pH : JsoPcsHR lr Vo) :
    (jIncPart (jsoPOR lr Vo S nA nH gA gH pA pH)).preSq ≤ (jIncPart (jsoPOR lr Vo S nA nH gA gH pA pH)).pre := by
  have := shapeSq_le_shapeLen Vo.bp 0 Vo.bp.geom.slots
  simp only [jIncPart, jsoPOR]
  omega

end Gen

/-! ## 2. At S -/

section AtS

open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)

variable {Hdr PB Θ : Type} {R : ClassifyRunPublicP shieldS0} (Lq : ℕ) (cfg : JDeployedConfigS Hdr PB Θ R)

/-- **IN-C's part at S has `preSq ≤ pre`.** -/
theorem hpsDS : (jIncPart (pDS cfg)).preSq ≤ (jIncPart (pDS cfg)).pre := rcInc_preSq_le (viDS cfg) 256 256

/-- **OUT-C's statement-free part at S has `preSq ≤ pre`** (`sOutRepTS_hoff`'s `hps`). -/
theorem hpsOS : (jIncPart (pOS cfg)).preSq ≤ (jIncPart (pOS cfg)).pre := by
  unfold pOS ZK60.Lib.SegmentRun.JRunSoundClosure.OutShS.pOG
  exact jsoPOR_ps _ _ _ _ _ _ _ _ _

/-- **S'S HEADER IS PADDABLE TO OUT-C'S PROFILE HEADER COUNTS** at every statement (`sOutRepTS_hoff`'s `hP0`):
`8 + hqS ≤ hlS` (IN-C's squeezes at most its operations, each block's at most its operations), no squeeze in the
header, and the header's fit from `hhf`. -/
theorem hP0S (sJ s : ClsStmt Hdr)
    (hhf : 64 + ((cfg.hw s.hdr).shape.length + (cfg.hw s.hdr).params.length + (cfg.hw s.hdr).chunk.length + 84) ≤ Lq) :
    Pad (hlS cfg sJ) (hqS cfg sJ) Lq (clsHdrOf cfg.hw s) := by
  have h0 : sqN (clsHdrOf cfg.hw s) = 0 := clsHdrOps_sqN _ _ _
  refine ⟨?_, ?_, jHdr_fit cfg.hw s Lq hhf⟩
  · have h1 := part_sq_le (jIncPart (pDS cfg)) (hpsDS cfg)
    have h2 := sqBlks_le_jBlksLen (jcBlkSq (jpS cfg sJ) (fun _ => 23) jCntA jCntH)
      (jBlkLen (jpS cfg sJ) (fun _ => 23) jCntA jCntH) (jcBlkSq_le (jpS cfg sJ) (fun _ => 23) jCntA jCntH) 26
    rw [jHdr_length, h0]
    unfold hlS hqS nBS
    omega
  · rw [h0]
    exact Nat.zero_le _

/-- **NX = 56 AT S'S OUT-C, PUBLIC PREMISES ONLY**: `OutTwS.sOutRepTS_hoff` at S's profile counts `(hlS, hqS)` and
statement-free part `pOS`, with `hP0` by `hP0S` and `hps` by `hpsOS`. -/
theorem sOutRepTS_hoffS (hL20 : 2 ^ 20 ≤ Lq) (hs : decodeLink (startMsg cfg.domain) = none)
    (hL : (startMsg cfg.domain).length ≤ Lq)
    (hhf : ∀ s : ClsStmt Hdr, 64 + ((cfg.hw s.hdr).shape.length + (cfg.hw s.hdr).params.length
      + (cfg.hw s.hdr).chunk.length + 84) ≤ Lq)
    (sJ s : ClsStmt Hdr) (d0 : ZK60.B6b.TowerExec.BlockSrc × List Fp2 × List Fp2)
    (K : KindRun (rtTr cfg.key cfg.domain Lq (jsoPfI (hlS cfg sJ) (hqS cfg sJ) (pOS cfg))
      (jsoRdI Lq (hlS cfg sJ) (hqS cfg sJ) (pOS cfg) id)))
    (hC : K.RC.C = chainEncB cfg.key cfg.domain hs Lq hL) (A : OC (QB Lq) Dig (List (List UInt8))) :
    ∀ H : QB Lq → Dig, ∃ F : Finset ℕ, F.card ≤ 56 ∧
      ∀ t, OffAt K.toFirstKind.C K.toFirstKind.S K.toFirstKind.heads A
        (sOutRepTS Lq cfg sJ s d0 (pOS cfg) (hlS cfg sJ) (hqS cfg sJ)) H t → t ∈ F :=
  sOutRepTS_hoff Lq cfg hL20 hs hL sJ s d0 (pOS cfg) (hlS cfg sJ) (hqS cfg sJ) (hP0S Lq cfg sJ s (hhf s)) (hpsOS cfg)
    K hC A

end AtS

/-! ## Non-vacuity -/

section NonVac

/-- The fixture part: `pre = 5`, `preSq = 2`, all other counts `0`. -/
def fxP : RtPart := ⟨5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

/-- The failure part: `preSq = 20 > pre = 5`. -/
def fxQ : RtPart := ⟨5, 20, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

theorem fx_ok : fxP.sq = 69 ∧ fxP.len = 77 ∧ fxP.sq ≤ fxP.len := ⟨rfl, rfl, part_sq_le fxP (by decide)⟩

theorem fx_fail : ¬ fxQ.sq ≤ fxQ.len := by decide

/-- The component's non-vacuity: `part_sq_le` at a part with `preSq ≤ pre`; failure control: without it the
squeezes exceed the operations. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := RtPart
  premises p := p = fxP
  honestAccepts p := p.preSq ≤ p.pre ∧ p.sq ≤ p.len ∧ ¬ fxQ.sq ≤ fxQ.len

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨fxP, rfl, by decide, fx_ok.2.2, fx_fail⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.OutPadS
