/-
Profile J (`w16b6j-dev-v1`), the far case, FINDING 18 resolved: **the far case's bound with its hash-collision terms at
their true (quadratic) size**, so the replay's queries no longer push the constant past the margin.

`FarBndJ.jfx_far_bndIH` charges `(q + 1)·655,361/2^126` at the stage prover's budget `q = qa + 613` at J (`InLenJ.jFarN_J`:
IN-C's `602` operations, the header's `8`, three more). Of the `655,361` units, `2^17 + 2^17 + 2^16 + 2^18` are the
crude linear forms of FOUR collision-type terms (`coll_le_u126_102`, `xfail_le_u126_102`: `t ≤ 2^22·(q + 1)` squared).
At `t ≤ q + 2^22` and `q + 1 ≤ 2^102` each is below `(q + 1)/2^126`:

* **`coll_le_u126_1`**: `collBound t ≤ u126 q 1` (`t² ≤ (q + 1)·2^125`);
* **`xfail_le_u126_2`**: the Merkle extraction failure's bound (collisions, `2t²` and `(1 + nr)·t` hits over `|Dig|`)
  `≤ u126 q 2`;
* **`kind_bnd_le_t`**: a kind's bound `≤ u126 q (c + 2)` (its two collision terms);
* **`jfx_xfail_t`**, **`jfx_xfailI_t`** (`≤ u126 q 2`), **`jfxKA_t`** (`≤ u126 q (2^16 + 2)`), **`jfxKB_t`**
  (`≤ u126 q 3`): the far case's three pieces; the kinds' soundness parts are unchanged (`2^-110`, `2^-126` per query);
* `jfxEpsFarT q = u126 q 65,543` (`jfxEpsFarT_eq`), **`jfx_far_bndIHT`**: `Pr[jfxFarEv] ≤ jfxEpsFarT q` at IN-C's stage
  prover, the premises of `jfx_far_bndIH` unchanged;
* **`jfxEpsFarT_J`**: at `q = qa + 613`, `jfxEpsFarT q = qa·262,172·2^-128 + 160,973,608·2^-128`; **`margins_far_T`**:
  with the J7 constant `7,034,763,766` the total is `7,195,737,374 ≤ 2^33` (about `2^-95.256`) and the per-query
  `43,425,172 + 262,172 ≤ 2^28`, leaving collision weight up to `224,748,112`; `margins_far_old_over`: the former weight
  `614·2,621,444` does NOT fit (`2^-94.99`), so the refinement is load-bearing.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the bound evaluates below `1` at `q = 2^64`, and the event's not-close
conjunct holds of a concrete matrix (as `FarBndJ`); failure fixture `margins_far_old_over`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FarBndJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FoldGenJ
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.FarTightJ

open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound ZK60.ProtocolClassify Code
open ZK60.Exec.StageV (IncV OutcV StageGeom IncCtx incHeadDraws StageSeg incCtx)
open ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.B6b.TowerExec (BlockCfg FirstBlock Role)
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JRunSoundClosure.Adv
open ZK60.Lib.SegmentRun.JRunSoundClosure.Replay
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Rep4 (JcBlkRepH jcRep_runH)
open ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.ProfI
open ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.XI
open ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.RepI
open ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.ClmI (jso_posI)
open ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.BndI (jso_hdr_abs1)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.RunRd (jcsr_preOps0 jcsr_bind_fit)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarXCJ
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarCovJ
open ZK60.Circuit (gP GF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarBndJ (jfxFarEv)
open ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.Ext
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJ (uJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FoldGenJ (u126_units)
open scoped ENNReal

/-! ## 1. Collision-type terms at their size -/

/-- **A collision term within `(q + 1)/2^126`** for `t ≤ q + 2^22`, `q + 1 ≤ 2^102`. -/
theorem coll_le_u126_1 (q t : ℕ) (hq : q + 1 ≤ 2 ^ 102) (ht : t ≤ q + 2 ^ 22) : collBound t Dig ≤ u126 q 1 := by
  unfold collBound u126
  rw [card_dig, Fintype.card_prod, Fintype.card_fin]
  refine natCast_div_le_div (by positivity) (by positivity) ?_
  have h1 : t ≤ 2 ^ 22 * (q + 1) := by omega
  have h2 : t ≤ 2 ^ 103 := by omega
  calc t * (t - 1) / 2 * 2 ^ 126 ≤ t * t * 2 ^ 126 := by
        gcongr
        exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    _ ≤ (2 ^ 22 * (q + 1)) * 2 ^ 103 * 2 ^ 126 := Nat.mul_le_mul_right _ (Nat.mul_le_mul h1 h2)
    _ = (q + 1) * 2 ^ 251 := by ring
    _ ≤ (q + 1) * 1 * (2 ^ 128 * 2 ^ 128) := by
        rw [mul_one, ← pow_add]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by norm_num))

/-- **The Merkle extraction failure's bound within `(q + 1)·2/2^126`** for `T ≤ q + 2^22`, at most `2^100` roots. -/
theorem xfail_le_u126_2 (q T nr : ℕ) (hq : q + 1 ≤ 2 ^ 102) (hT : T ≤ q + 2 ^ 22) (hnr : nr ≤ 2 ^ 100) :
    collBound T Dig + ((2 * T * T + (1 + nr) * T : ℕ) : ℝ≥0∞) / Fintype.card Dig ≤ u126 q 2 := by
  have hc := coll_le_u126_1 q T hq hT
  have hf : ((2 * T * T + (1 + nr) * T : ℕ) : ℝ≥0∞) / Fintype.card Dig ≤ u126 q 1 := by
    unfold u126
    rw [card_dig, Fintype.card_prod, Fintype.card_fin]
    refine natCast_div_le_div (by positivity) (by positivity) ?_
    have h1 : T ≤ 2 ^ 22 * (q + 1) := by omega
    have h2 : T ≤ 2 ^ 103 := by omega
    have hsq : T * T ≤ 2 ^ 125 * (q + 1) :=
      calc T * T ≤ (2 ^ 22 * (q + 1)) * 2 ^ 103 := Nat.mul_le_mul h1 h2
        _ = 2 ^ 125 * (q + 1) := by ring
    have hlin : (1 + nr) * T ≤ 2 ^ 123 * (q + 1) :=
      calc (1 + nr) * T ≤ (2 * 2 ^ 100) * (2 ^ 22 * (q + 1)) :=
            Nat.mul_le_mul (by have : 1 ≤ 2 ^ 100 := Nat.one_le_two_pow; omega) h1
        _ = 2 ^ 123 * (q + 1) := by ring
    calc (2 * T * T + (1 + nr) * T) * 2 ^ 126 ≤ (2 * (2 ^ 125 * (q + 1)) + 2 ^ 123 * (q + 1)) * 2 ^ 126 := by
          rw [mul_assoc 2 T T]
          exact Nat.mul_le_mul_right _ (Nat.add_le_add (Nat.mul_le_mul_left 2 hsq) hlin)
      _ = (q + 1) * (2 ^ 252 + 2 ^ 249) := by ring
      _ ≤ (q + 1) * 1 * (2 ^ 128 * 2 ^ 128) := by
          rw [mul_one]
          exact Nat.mul_le_mul_left _ (by norm_num)
  calc _ ≤ u126 q 1 + u126 q 1 := add_le_add hc hf
    _ = u126 q 2 := u126_add _ _ _

/-- **A kind within `(q + 1)·(c + 2)/2^126`**: its linear part `≤ u126 q c` and its two collision terms at their size. -/
theorem kind_bnd_le_t {Lq : ℕ} {α : Type} (Kd : FirstKind Lq α) (q c : ℕ) (hq : q + 1 ≤ 2 ^ 102)
    (hℓ : Kd.ℓ ≤ 2 ^ 21) (hlin : (q : ℝ≥0∞) * Kd.εmax + Kd.B ≤ u126 q c) : Kd.bnd q ≤ u126 q (c + 2) := by
  unfold FirstKind.bnd
  have h1 := coll_le_u126_1 q (q + Kd.ℓ + 1) hq (by omega)
  have h2 := coll_le_u126_1 q (q + Kd.ℓ + 1 + 1) hq (by omega)
  calc _ ≤ u126 q c + u126 q 1 + u126 q 1 := add_le_add (add_le_add hlin h1) h2
    _ = u126 q (c + 2) := by rw [u126_add, u126_add]

/-! ## 2. The far case's three pieces -/

section Kinds

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
  (tag : MTag) (Lq : ℕ) (h64 : 64 ≤ Lq) (hL64 : Lq < 2 ^ 64) (key : Option Dig) (domain : List UInt8)
  (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ Lq)
  (hl hq : ℕ) (p : RtPart) (hv : (jsoPfI hl hq p).Valid) {α : Type} (ops : α → List Op) (nC : ℕ)

/-- **The first-half kind, collisions at their size**: `≤ (q + 1)·(2^16 + 2)/2^126`. -/
theorem jfxKA_t (hK : Fintype.card K = gP ^ 2) (hnC : nC + 6 ≤ 2 ^ 61) (q : ℕ) (hq102 : q + 1 ≤ 2 ^ 102)
    (A : OC (QB Lq) Dig α) (hA : A.Bounded q) :
    prH ((jfxKA U hbij tag Lq h64 hL64 key domain hs hL hl hq p hv ops nC).Ev A) ≤ u126 q (2 ^ 16 + 2) := by
  have hnums := ebT_nums U hbij 6 nC ((jsoPfI hl hq p).off 0 + ((jsoPfI hl hq p).part 0).oX)
    ((jsoPfI hl hq p).off 0 + ((jsoPfI hl hq p).part 0).oBX) (eb_ab_le (jsoPfI hl hq p) 0)
  have hw0 : (jfxT U hbij hl hq p nC).w0 ≤ 2 ^ 61 := hnC
  have hlin := (xRunA_lin (rtRC2 key domain hs Lq hL (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) hL64 hv)
    (jfxT U hbij hl hq p nC)
    (fun P hdr => exUx (K := K) tag Lq h64 key domain hs hL abRdIn 11 1 6 (N := 2 ^ 11) P hdr)
    (fun P hdr => exXx tag Lq h64 key domain hs hL abRdIn 11 1 6 (N := 2 ^ 11) P hdr)
    (rtRCx_hw key domain hs Lq hL (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) hL64 hv _
      (rt_hwin_hdr (jsoPfI hl hq p)).1)
    (exUx_cut tag Lq h64 key domain hs hL abRdIn 11 1 6 (2 ^ 11))
    (exXx_cut tag Lq h64 key domain hs hL abRdIn 11 1 6 (2 ^ 11))
    q 110 (by norm_num)
    ((jfxT U hbij hl hq p nC).εA_ep110 gP (by show gP ≤ 2 ^ 64; unfold gP; norm_num)
      (by show 2 ^ 64 - 2 ^ 32 ≤ gP; unfold gP; norm_num) hK hw0 hnums.2.2.2.1)).trans_eq
    (by norm_num : u126 q (1 * 2 ^ (126 - 110)) = u126 q (2 ^ 16))
  exact (FirstKind.prob_le _ q A hA).trans
    (kind_bnd_le_t _ q (2 ^ 16) hq102
      (le_of_eq (rtRC2_ℓ key domain hs Lq hL (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) hL64 hv)) hlin)

/-- **The second-half kind, collisions at their size**: `≤ (q + 1)·(1 + 2)/2^126`. -/
theorem jfxKB_t (q : ℕ) (hq102 : q + 1 ≤ 2 ^ 102) (A : OC (QB Lq) Dig α) (hA : A.Bounded q) :
    prH ((jfxKB U hbij tag Lq h64 hL64 key domain hs hL hl hq p hv ops nC).Ev A) ≤ u126 q (1 + 2) := by
  have hnums := ebT_nums U hbij 6 nC ((jsoPfI hl hq p).off 0 + ((jsoPfI hl hq p).part 0).oX)
    ((jsoPfI hl hq p).off 0 + ((jsoPfI hl hq p).part 0).oBX) (eb_ab_le (jsoPfI hl hq p) 0)
  have hlin := (xRunB_lin (rtRC2 key domain hs Lq hL (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) hL64 hv)
    (jfxT U hbij hl hq p nC)
    (fun P hdr => exUx (K := K) tag Lq h64 key domain hs hL abRdIn 11 1 6 (N := 2 ^ 11) P hdr)
    (fun P hdr => exXx tag Lq h64 key domain hs hL abRdIn 11 1 6 (N := 2 ^ 11) P hdr)
    (rtRCx_hw key domain hs Lq hL (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) hL64 hv _
      (rt_hwin_hdr (jsoPfI hl hq p)).2)
    (exUx_cut tag Lq h64 key domain hs hL abRdIn 11 1 6 (2 ^ 11))
    (exXx_cut tag Lq h64 key domain hs hL abRdIn 11 1 6 (2 ^ 11))
    q 126 (by norm_num)
    ((jfxT U hbij hl hq p nC).εB_ep hnums.1 hnums.2.1 hnums.2.2.1).2).trans_eq
    (by norm_num : u126 q (1 * 2 ^ (126 - 126)) = u126 q 1)
  exact (FirstKind.prob_le _ q A hA).trans
    (kind_bnd_le_t _ q 1 hq102
      (le_of_eq (rtRC2_ℓ key domain hs Lq hL (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) hL64 hv)) hlin)

end Kinds

section Ep

variable (tag : MTag) (L : ℕ) (h64 : 64 ≤ L) (key : Option Dig) (domain : List UInt8)
  (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L) {α : Type}

/-- **The endpoint extraction event, collisions at their size**: `≤ (q + 1)·2/2^126`. -/
theorem jfx_xfail_t (rd : List UInt8 → Option Dig) (epRoot : Dig) (eOf : α → Block.OpeningZk) (q : ℕ)
    (hq : q + 1 ≤ 2 ^ 102) (A : OC (QB L) Dig α) (hA : A.Bounded q) :
    prH (JfxEvXC tag L h64 key domain hs hL rd epRoot eOf A) ≤ u126 q 2 :=
  (extract_fail_xc tag L h64 key domain hs hL rd 0 0 0 0 0 0 0 jsoCore0 (jsoVxE tag L h64 eOf) (256 * 66)
    (jsoVxE_bounded tag L h64 eOf) (fun _ => [epRoot]) 1 (fun _ => le_rfl) q A hA).trans
    (xfail_le_u126_2 q _ 1 hq (by omega) (by norm_num))

end Ep

section Twin

variable {L : ℕ} {InSeg : Type}
variable (tag : MTag) (h64 : 64 ≤ L) (key : Option Dig) (domain : List UInt8)
  (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)
  (hdr : List Op) (inOps : InSeg → List Op) (inLen : ℕ) (stmtD0 : Dig → Dig) (st0 pos0 : Tr → Dig)
  (decIn0 : List UInt8 → Dig → Dig → Option (InSeg × Dig × Dig)) (Adv : OC (QB L) Dig (List (List UInt8)))

/-- **At the twin prover**: the same at budget `qa + (1 + (|hdr| + (2 + inLen)))`. -/
theorem jfx_xfailI_t (rd : List UInt8 → Option Dig) (epRoot : Dig) (eI : InSeg → Block.OpeningZk) (qa : ℕ)
    (hAdv : Adv.Bounded qa) (q : ℕ) (hq0 : qa + (1 + (hdr.length + (2 + inLen))) ≤ q) (hq : q + 1 ≤ 2 ^ 102) :
    prH (JfxEvXC tag L h64 key domain hs hL rd epRoot (jsoEpI eI)
        (jcProver Adv (jsoRepI domain key hdr inOps inLen stmtD0 st0 pos0 decIn0)))
      ≤ u126 q 2 :=
  jfx_xfail_t tag L h64 key domain hs hL rd epRoot (jsoEpI eI) q hq _
    (ZK60.OC.Bounded.mono (jcProver_bounded hAdv
      (fun s => jso_repI_bounded domain key hdr inOps inLen stmtD0 st0 pos0 decIn0 s)) hq0)

end Twin

/-! ## 3. The far case's bound -/

/-- **The far case's refined bound**: `u126 q (2 + ((2^16 + 2) + (1 + 2)))`. -/
noncomputable def jfxEpsFarT (q : ℕ) : ℝ≥0∞ := u126 q (2 + ((2 ^ 16 + 2) + (1 + 2)))

theorem jfxEpsFarT_split (q : ℕ) : u126 q 2 + (u126 q (2 ^ 16 + 2) + u126 q (1 + 2)) = jfxEpsFarT q := by
  unfold jfxEpsFarT
  rw [u126_add, u126_add]

theorem jfxEpsFarT_eq (q : ℕ) : jfxEpsFarT q = u126 q 65543 := by
  unfold jfxEpsFarT
  norm_num

section Bnd

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] {L : ℕ}
variable {SrcC FP Blk WideClaims JointProof : Type} {Hdr : Type}

/-- **THE FAR CASE AT IN-C'S STAGE PROVER, REFINED** (`FarBndJ.jfx_far_bndIH` with the collision-type terms at their
size): `Pr[jfxFarEv] ≤ jfxEpsFarT q = u126 q 65,543`. Premises those of `jfx_far_bndIH`. -/
theorem jfx_far_bndIHT (U : K) (hU : U ^ 2 = algebraMap GF K 7) (hK : Fintype.card K = gP ^ 2)
    (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L) (hL20 : 2 ^ 20 ≤ L)
    (hL64 : L < 2 ^ 64) (tag : MTag) (h64 : 64 ≤ L)
    (Vi : IncV) (Gs : StageGeom) (p : RtPart) (I : RtInc L (fun _ : Unit => Vi) (fun _ => Gs) p)
    (cx0 : IncCtx) (epRoot : Dig) (Vo : OutcV)
    {E : (QB L → Dig) → Entry (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof)}
    {R : (QB L → Dig) → RunSteps (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof)}
    {JT : (QB L → Dig) → ZK60.B6b.TowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig WideClaims JointProof}
    {J : ℕ → JParams SrcC FP} {tags : Role → MTag} {cfg : BlockCfg} {fH : (HIn → Dig) → SrcC → FirstBlock FP} {l : ℕ}
    (Rt : JRt key domain L E R (fun G => jStageStepsS (liftH G) Vi p epRoot Vo))
    (hw : Hdr → ClsHdrW) (s : ClsStmt Hdr) (hhdr : Rt.hdr = clsHdrOf hw s) (hep : epRoot = s.inRoot)
    (hin : ∀ seg : JInSeg Vi p, Rt.inOps seg
      = stpsOps (ZK60.ProtocolClassify.rtPartStps (jIncPart p) (jIncData Vi cx0 seg.1)))
    (hRr : I.pX.rows = 6) (hIX : RkPcsAt U tag ogEp I.pX) (hfX : 8 * I.pX.rows ≤ L) (hnC : I.nIn + 6 ≤ 2 ^ 61)
    -- the profile's numeric facts (`jsoPfI_valid`)
    (hsqs : ∀ n ∈ (jIncPart p).sqs, 0 < n ∧ n ≤ 2 ^ 61) (hsq : sqN (clsHdrOf hw s) + (jIncPart p).sq < 2 ^ 64)
    (hlen : (clsHdrOf hw s).length + 2 + (jIncPart p).len ≤ 2 ^ 21)
    -- the replay of the run (`jcRep_runH`, `jcRep_bounded`, `jso_repI_run`)
    (mS : ℕ → ℕ) (stmtD0 : Dig → Dig) (hsd : ∀ G, Rt.stmtD G = stmtD0) (bdig0 : ℕ → Dig)
    (hbd : ∀ G, Rt.bdig G = bdig0) (st0 pos0 : Tr → Dig) (hst : ∀ G, (R G).state = st0)
    (hpos : ∀ G, (R G).pos = pos0) (decIn0 : List UInt8 → Dig → Dig → Option (JInSeg Vi p × Dig × Dig))
    (hdi : ∀ G, (R G).decodeIn = decIn0)
    (decF : ℕ → List UInt8 → Dig → Dig → Option ((Block.Core × Option (List UInt8)) × Dig))
    (hdf : ∀ G, (R G).decodeFrame = decF)
    (blkOC : ℕ → Block.Core × Option (List UInt8) → Tr → OC (QB L) Dig (List Op × Tr)) (qb : ℕ → ℕ)
    (hblkB : ∀ j fr t, (blkOC j fr t).Bounded (qb j)) (hblk : JcBlkRepH R J tags cfg fH mS bdig0 blkOC) (o0 : JOut)
    (Adv : OC (QB L) Dig (List (List UInt8))) (qa : ℕ) (hAdv : Adv.Bounded qa)
    -- the decoder's canonicity (discharged by the J7 lane: `jcsr_canon_in`, `CanX.jso_canonX_in`)
    (hcanT : ∀ G (T : JTrace E R (fun G => jStageStepsS (liftH G) Vi p epRoot Vo) JT J tags cfg (fH (liftH G)) l
      (jcSegs Adv) G), Block.CoreCanon T.inSeg.1.core)
    (hcanXT : ∀ G (T : JTrace E R (fun G => jStageStepsS (liftH G) Vi p epRoot Vo) JT J tags cfg (fH (liftH G)) l
      (jcSegs Adv) G), ∀ z ∈ T.inSeg.1.closes, Block.HidingCanon z)
    -- the query count
    (q : ℕ) (hq : qa + (1 + (Rt.hdr.length + (2 + Rt.inLen))) ≤ q) (hq102 : q + 1 ≤ 2 ^ 102) :
    prH (jfxFarEv tag h64 key domain hs hL s E R (fun G => jBlockSteps (liftH G) J)
      (fun G => jStageStepsS (liftH G) Vi p epRoot Vo) (fun G => jBlockTower (liftH G) tags cfg (fH (liftH G))) JT l
      (jcSegs Adv)
      (jcProver Adv (jcRep domain key Rt.hdr Rt.inOps Rt.inLen stmtD0 bdig0 st0 pos0 decIn0 decF blkOC o0 0)))
      ≤ jfxEpsFarT q := by
  subst hep
  -- the profile
  have hl0 : 0 < Rt.hdr.length + 2 := by omega
  have hv : (jsoPfI (Rt.hdr.length + 2) (sqN Rt.hdr) p).Valid :=
    jsoPfI_valid (Rt.hdr.length + 2) (sqN Rt.hdr) p hl0 hsqs (by rw [hhdr]; exact hsq) (by rw [hhdr]; exact hlen)
  -- the stage prover's budget
  have hq0 : qa + (1 + (Rt.hdr.length + ((2 + Rt.inLen) + ∑ j ∈ Finset.range 0, qb j))) ≤ q := by
    rw [Finset.sum_range_zero, Nat.add_zero]
    exact hq
  have hA0 := ZK60.OC.Bounded.mono (jcProver_bounded hAdv (fun s => jcRep_bounded domain key Rt.hdr Rt.inOps Rt.inLen
    stmtD0 bdig0 st0 pos0 decIn0 decF blkOC o0 qb hblkB 0 s)) hq0
  -- the three bounds
  have bXE := jfx_xfailI_t tag h64 key domain hs hL Rt.hdr Rt.inOps Rt.inLen stmtD0 st0 pos0 decIn0 Adv abRdIn
    s.inRoot (fun x : JInSeg Vi p => x.1.closes.headD ZK60.Exec.StageV.IncV.ozk0) qa hAdv q hq hq102
  have bA := jfxKA_t U hbij tag L h64 hL64 key domain hs hL (Rt.hdr.length + 2) (sqN Rt.hdr) p hv
    (fun o : JOut => o.1.1) I.nIn hK hnC q hq102 _ hA0
  have bB := jfxKB_t U hbij tag L h64 hL64 key domain hs hL (Rt.hdr.length + 2) (sqN Rt.hdr) p hv
    (fun o : JOut => o.1.1) I.nIn q hq102 _ hA0
  refine le_trans (prH_mono ?_) (((prH_or_le _ _).trans (add_le_add bXE ((prH_or_le _ _).trans
    (add_le_add bA bB)))).trans_eq (jfxEpsFarT_split q))
  intro G hG
  obtain ⟨hacc, hnc⟩ := hG
  obtain ⟨T⟩ := ZK60.J.accept_trace _ _ _ _ _ _ _ _ hacc
  by_cases hXE : JfxEvXC tag L h64 key domain hs hL abRdIn s.inRoot
      (jsoEpI (fun x : JInSeg Vi p => x.1.closes.headD ZK60.Exec.StageV.IncV.ozk0))
      (jcProver Adv (jsoRepI domain key Rt.hdr Rt.inOps Rt.inLen stmtD0 st0 pos0 decIn0)) G
  · exact Or.inl hXE
  refine Or.inr ?_
  -- IN-C's acceptance on the run, its data's shape, the stage prover's operations, the twin's output
  obtain ⟨hvI, -⟩ := jStageStepsS_inC T.hinC
  have hacc0 : jIncVerify (liftH G) Vi s.inRoot T.inSeg.1
      (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) (Rt.bindPre T)) = .ok ((T.inRecs, T.pending), T.tr1) := by
    rw [← jInHead_ops Rt T]
    exact hvI
  obtain ⟨-, hpok⟩ := jInc_ops (liftH G) Vi L hL20 p Gs I cx0 s.inRoot T.inSeg.1 _ _ _ _ T.inSeg.2 hacc0
  have hg : RtGood L (jsoPfI (Rt.hdr.length + 2) (sqN Rt.hdr) p) (Rt.bindPre T, [jIncData Vi cx0 T.inSeg.1]) := by
    refine ⟨?_, ?_, ?_, List.Forall₂.cons hpok List.Forall₂.nil⟩
    · simp [JRt.bindPre, jBindOps, jsoPfI]
    · show sqN (Rt.hdr ++ jBindOps _ _) = sqN Rt.hdr
      rw [sqN_append]
      rfl
    · intro op hop
      simp only [JRt.bindPre, List.mem_append] at hop
      rcases hop with h | h
      · exact Rt.hhdrFit op h
      · exact jcsr_bind_fit _ _ hL20 op h
  have hops0 : ((jcProver Adv (jcRep domain key Rt.hdr Rt.inOps Rt.inLen stmtD0 bdig0 st0 pos0 decIn0 decF blkOC o0
      0)).run G).1.1 = Rt.preOps mS T 0 ++ jStageOps 0 (Rt.bdig G 0) := by
    rw [jcProver_run]
    exact congrArg (fun o => o.1.1) (jcRep_runH Rt mS stmtD0 hsd bdig0 hbd st0 pos0 hst hpos decIn0 hdi decF hdf blkOC
      hblk o0 G T 0 (by decide))
  have hops : (fun o : JOut => o.1.1) ((jcProver Adv (jcRep domain key Rt.hdr Rt.inOps Rt.inLen stmtD0 bdig0 st0 pos0
      decIn0 decF blkOC o0 0)).run G)
      = Rt.bindPre T ++ stpsOps (rtPartStps (jIncPart p) (jIncData Vi cx0 T.inSeg.1)) ++ jStageOps 0 (Rt.bdig G 0) := by
    show ((jcProver Adv (jcRep domain key Rt.hdr Rt.inOps Rt.inLen stmtD0 bdig0 st0 pos0 decIn0 decF blkOC o0
      0)).run G).1.1 = _
    rw [hops0, jcsr_preOps0, hin]
  have hout : ((jcProver Adv (jsoRepI domain key Rt.hdr Rt.inOps Rt.inLen stmtD0 st0 pos0 decIn0)).run G).2
      = some T.inSeg := by
    rw [jcProver_run]
    exact congrArg Prod.snd (jso_repI_run Rt stmtD0 st0 pos0 hst hpos decIn0 hdi G T)
  -- the endpoint root at header position `1`
  have hpre0 := I.hpre () cx0
  obtain ⟨-, -, -, -, hpX, -, -, -⟩ := jso_posI (Rt.hdr.length + 2) (sqN Rt.hdr) p (incHeadDraws Vi.pub) (by omega)
  have habsX : (Block.absAt ((rtTr key domain L (jsoPfI (Rt.hdr.length + 2) (sqN Rt.hdr) p)
      (jsoRdI L (Rt.hdr.length + 2) (sqN Rt.hdr) p (fun o : JOut => o.1.1)) G
      ((jcProver Adv (jcRep domain key Rt.hdr Rt.inOps Rt.inLen stmtD0 bdig0 st0 pos0 decIn0 decF blkOC o0 0)).run
        G)).take ((jsoPfI (Rt.hdr.length + 2) (sqN Rt.hdr) p).off 0
          + ((jsoPfI (Rt.hdr.length + 2) (sqN Rt.hdr) p).part 0).oX)) 1).bind abRdIn = some s.inRoot := by
    rw [ssh_absAt_take _ _ 1 hpX, jso_rtTr_I L (Rt.hdr.length + 2) (sqN Rt.hdr) p key domain (fun o : JOut => o.1.1) G
      ((jcProver Adv (jcRep domain key Rt.hdr Rt.inOps Rt.inLen stmtD0 bdig0 st0 pos0 decIn0 decF blkOC o0 0)).run G)
      (Rt.bindPre T) _ _ hops hg, JRt.bindPre, hhdr, List.append_assoc, jso_hdr_abs1, Option.bind_some,
      abRdIn_expMsg]
  -- both extractions of the endpoint opening on the stage prover's log
  have hxM := jfx_xokMI tag h64 key domain hs hL Rt.hdr Rt.inOps Rt.inLen stmtD0 st0 pos0 decIn0 Adv bdig0 decF blkOC
    o0 G abRdIn s.inRoot (fun x : JInSeg Vi p => x.1.closes.headD ZK60.Exec.StageV.IncV.ozk0) hXE T.inSeg hout
    (rkAt ogEp I.pX.rows 1) (by norm_num [rkAt, ogEp]) (by norm_num [rkAt, ogEp]) hfX _ habsX
  have hxC := jfx_xokCI tag h64 key domain hs hL Rt.hdr Rt.inOps Rt.inLen stmtD0 st0 pos0 decIn0 Adv bdig0 decF blkOC
    o0 G abRdIn s.inRoot (fun x : JInSeg Vi p => x.1.closes.headD ZK60.Exec.StageV.IncV.ozk0) hXE T.inSeg hout
    (rkAt ogEp I.pX.rows 1) (by norm_num [rkAt, ogEp]) (by norm_num [rkAt, ogEp]) hfX _ habsX
  exact jfx_far_cover U hU hbij tag L h64 hL64 key domain hs hL Vi Gs p I hIX hRr cx0 s (Rt.hdr.length + 2)
    (sqN Rt.hdr) hv (fun o : JOut => o.1.1) _ G (Rt.bindPre T) T.inSeg.1 (jStageOps 0 (Rt.bdig G 0)) hops hg T.inRecs
    T.pending T.tr1 hacc0 T.inSeg.2 (hcanT G T) (hcanXT G T) habsX hxM hxC hnc

end Bnd

/-! ## 4. The numbers at J -/

/-- **At J's budget `q = qa + 613`**: `jfxEpsFarT q = qa·262,172·2^-128 + 160,973,608·2^-128`. -/
theorem jfxEpsFarT_J (qa : ℕ) :
    jfxEpsFarT (qa + 613) = (qa : ℝ≥0∞) * (262172 : ℝ≥0∞) * uJ + (160973608 : ℝ≥0∞) * uJ := by
  rw [jfxEpsFarT_eq, u126_units]
  push_cast
  ring

/-- **The refined far case fits**: with the J7 constant `7,034,763,766` and per-query `43,425,172`. -/
theorem margins_far_T : 7034763766 + 160973608 ≤ 2 ^ 33 ∧ 43425172 + 262172 + 224748112 ≤ 2 ^ 28 := by norm_num

/-- **The former weight does not fit** (FINDING 18): `614·2,621,444` units past the J7 constant exceed `2^33`. -/
theorem margins_far_old_over : ¬ (7034763766 + 614 * 2621444 ≤ 2 ^ 33) := by norm_num

/-! ## Non-vacuity -/

/-- The refined bound evaluates below `1` at `q = 2^64`; the event's not-close conjunct holds of a concrete matrix. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Fin 1 → Fin 1 → ℚ
  premises f := ¬ CloseIn (⊤ : Submodule ℚ (Fin 1 → ℚ)) 0 (∅ : Finset (Fin 1)) f
  honestAccepts _ := jfxEpsFarT (2 ^ 64) < 1 ∧ ¬ (7034763766 + 614 * 2621444 ≤ 2 ^ 33)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := by
  refine ⟨fun _ _ => 0, ?_, ?_, margins_far_old_over⟩
  · rintro ⟨S, hS, hcard, -⟩
    have h0 : S = ∅ := Finset.subset_empty.mp hS
    rw [h0] at hcard
    simp at hcard
  · rw [jfxEpsFarT_eq]
    exact ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.Kinds.jso_u126_lt_one 65543 (by norm_num)

end ZK60.Lib.SegmentRun.JRunSoundClosure.FarTightJ
