/-
Profile J v2 (D109), the far case's TIGHT bounds at the salted leaf (the reduction lane's item 2, second part): the
twins of `FarDecJ.jfxKA_t115`, `FarTightJ.jfxKB_t`, `FarDecJ.jfaEvXC`, `jfa_xfail_t`, `jfa_not_fix` at S.

* **`jfxKAS_t115`**: S's first-half kind (`OpXCSJ.jfxKAS`, reading `exUxS`/`exXxS`) at the endpoint test's proved
  `2^-115` first round, in the tight form `≤ (q + 1)·(2^11 + 2)/2^126` (`FarTightJ.kind_bnd_le_t`).
* **`jfxKBS_t`**: S's second-half kind at `2^-126`: `≤ (q + 1)·(1 + 2)/2^126`.
* **`jfaEvXCS`** (the salted extraction event at the root of the prover's OUTPUT, `SaltXJ.sOpenX_fail_run` with
  `rootsOf := [rt o]`), **`jfa_xfailS_t`** (`≤ (q + 1)·2/2^126`), **`jfa_not_fixS`** (outside it, `EvXCSJ.JfxEvXCS` fails at
  the output's root).

So every far-case term at S has v1's deployed constant: the far term stays `FarDecJ.jfxEpsFarD q = u126 q 2055`.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the three tight bounds evaluated at `q = 2^64` sum below `1`; failure
fixture: the crude `u126` form of the first kind (`2^16 + 2^17` per `(q + 1)`) is strictly larger than the tight one.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.OpXCSJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.EvXCSJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FarDecJ
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.FarTSJ

open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound ZK60.ProtocolClassify Code
open ZK60.Exec.StageV (IncV StageGeom IncCtx incHeadDraws StageSeg IncPub IncGeo)
open ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.ProfI
open ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.AliveI
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec
open ZK60.Lib.SegmentRun.JRunSoundClosure.SaltXJ
open ZK60.Lib.SegmentRun.JRunSoundClosure.SaltEpxJ
open ZK60.Lib.SegmentRun.JRunSoundClosure.EvXCSJ
open ZK60.Lib.SegmentRun.JRunSoundClosure.OpXCSJ (jfxKAS jfxKBS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarCovJ (jfxT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarTightJ (kind_bnd_le_t xfail_le_u126_2)
open ZK60.Circuit (gP GF)
open scoped ENNReal

/-! ## 1. The two kinds in the tight form -/

section Kinds

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
  (tag : MTag) (Lq : ℕ) (h64 : 64 ≤ Lq) (hL64 : Lq < 2 ^ 64) (key : Option Dig) (domain : List UInt8)
  (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ Lq) (hr : 32 + 8 * 6 ≤ Lq)
  (hl hq : ℕ) (p : RtPart) (hv : (jsoPfI hl hq p).Valid) {α : Type} (ops : α → List Op) (nC : ℕ)

/-- **S's first-half kind at the endpoint test's proved `2^-115`**: `≤ (q + 1)·(2^11 + 2)/2^126`. -/
theorem jfxKAS_t115 (hK : Fintype.card K = gP ^ 2) (hnC : nC + 6 ≤ 2 ^ 61) (q : ℕ) (hq102 : q + 1 ≤ 2 ^ 102)
    (A : OC (QB Lq) Dig α) (hA : A.Bounded q) :
    prH ((jfxKAS U hbij tag Lq h64 hL64 key domain hs hL hr hl hq p hv ops nC).Ev A) ≤ u126 q (2 ^ 11 + 2) := by
  have hnums := ebT_nums U hbij 6 nC ((jsoPfI hl hq p).off 0 + ((jsoPfI hl hq p).part 0).oX)
    ((jsoPfI hl hq p).off 0 + ((jsoPfI hl hq p).part 0).oBX) (eb_ab_le (jsoPfI hl hq p) 0)
  have hw0 : (jfxT U hbij hl hq p nC).w0 ≤ 2 ^ 61 := hnC
  have hlin := (xRunA_lin (rtRC2 key domain hs Lq hL (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) hL64 hv)
    (jfxT U hbij hl hq p nC)
    (fun P hdr => exUxS (K := K) tag Lq h64 key domain hs hL abRdIn 11 1 6 hr (N := 2 ^ 11) P hdr)
    (fun P hdr => exXxS tag Lq h64 key domain hs hL abRdIn 11 1 6 hr (N := 2 ^ 11) P hdr)
    (rtRCx_hw key domain hs Lq hL (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) hL64 hv _
      (rt_hwin_hdr (jsoPfI hl hq p)).1)
    (exUxS_cut tag Lq h64 key domain hs hL abRdIn 11 1 6 (2 ^ 11) hr)
    (exXxS_cut tag Lq h64 key domain hs hL abRdIn 11 1 6 (2 ^ 11) hr)
    q 115 (by norm_num)
    ((jfxT U hbij hl hq p nC).εA_ep gP (by show gP ≤ 2 ^ 64; unfold gP; norm_num)
      (by show 2 ^ 64 - 2 ^ 32 ≤ gP; unfold gP; norm_num) hK hw0 hnums.2.2.2.1)).trans_eq
    (by norm_num : u126 q (1 * 2 ^ (126 - 115)) = u126 q (2 ^ 11))
  exact (FirstKind.prob_le _ q A hA).trans
    (kind_bnd_le_t _ q (2 ^ 11) hq102
      (le_of_eq (rtRC2_ℓ key domain hs Lq hL (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) hL64 hv)) hlin)

/-- **S's second-half kind**: `≤ (q + 1)·(1 + 2)/2^126`. -/
theorem jfxKBS_t (q : ℕ) (hq102 : q + 1 ≤ 2 ^ 102) (A : OC (QB Lq) Dig α) (hA : A.Bounded q) :
    prH ((jfxKBS U hbij tag Lq h64 hL64 key domain hs hL hr hl hq p hv ops nC).Ev A) ≤ u126 q (1 + 2) := by
  have hnums := ebT_nums U hbij 6 nC ((jsoPfI hl hq p).off 0 + ((jsoPfI hl hq p).part 0).oX)
    ((jsoPfI hl hq p).off 0 + ((jsoPfI hl hq p).part 0).oBX) (eb_ab_le (jsoPfI hl hq p) 0)
  have hlin := (xRunB_lin (rtRC2 key domain hs Lq hL (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) hL64 hv)
    (jfxT U hbij hl hq p nC)
    (fun P hdr => exUxS (K := K) tag Lq h64 key domain hs hL abRdIn 11 1 6 hr (N := 2 ^ 11) P hdr)
    (fun P hdr => exXxS tag Lq h64 key domain hs hL abRdIn 11 1 6 hr (N := 2 ^ 11) P hdr)
    (rtRCx_hw key domain hs Lq hL (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) hL64 hv _
      (rt_hwin_hdr (jsoPfI hl hq p)).2)
    (exUxS_cut tag Lq h64 key domain hs hL abRdIn 11 1 6 (2 ^ 11) hr)
    (exXxS_cut tag Lq h64 key domain hs hL abRdIn 11 1 6 (2 ^ 11) hr)
    q 126 (by norm_num)
    ((jfxT U hbij hl hq p nC).εB_ep hnums.1 hnums.2.1 hnums.2.2.1).2).trans_eq
    (by norm_num : u126 q (1 * 2 ^ (126 - 126)) = u126 q 1)
  exact (FirstKind.prob_le _ q A hA).trans
    (kind_bnd_le_t _ q 1 hq102
      (le_of_eq (rtRC2_ℓ key domain hs Lq hL (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) hL64 hv)) hlin)

end Kinds

/-! ## 2. The salted extraction event at the output's root -/

section Ep

variable (tag : MTag) (L rows : ℕ) (h64 : 64 ≤ L) (hr : 32 + 8 * rows ≤ L) (key : Option Dig)
  (domain : List UInt8) (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L) {α : Type}

/-- **THE SALTED ENDPOINT EXTRACTION EVENT AT THE ROOT OF THE PROVER'S OUTPUT** (`JfxEvXCS` with the root `rt o`). -/
def jfaEvXCS (rd : List UInt8 → Option Dig) (eOf : α → Block.OpeningZk) (rt : α → Dig) (A : OC (QB L) Dig α)
    (G : QB L → Dig) : Prop :=
  ∃ r ∈ [rt (A.run G)], ∃ (h j : ℕ) (o : MerkleOpening Dig Dig (ColR rows)),
    (saltedMerkleEncB tag L rows h64 hr).Opens G h r j o
    ∧ (∀ v ∈ (saltedMerkleEncB tag L rows h64 hr).openQs G j o,
        v ∈ OC.queries G (A.bind (jsoVxES tag L rows h64 hr eOf)))
    ∧ sOpenX (saltedMerkleEncB tag L rows h64 hr) (cutAt (absMOf L key domain hs hL rd) r (A.runLog G).2) h j r
        ≠ some o

/-- **It is rare**: `≤ (q + 1)·2/2^126`. -/
theorem jfa_xfailS_t (rd : List UInt8 → Option Dig) (eOf : α → Block.OpeningZk) (rt : α → Dig) (q : ℕ)
    (hq : q + 1 ≤ 2 ^ 102) (A : OC (QB L) Dig α) (hA : A.Bounded q) :
    prH (jfaEvXCS tag L rows h64 hr key domain hs hL rd eOf rt A) ≤ u126 q 2 :=
  (sOpenX_fail_run (saltedMerkleEncB tag L rows h64 hr) (absMOf L key domain hs hL rd) A (fun o => [rt o]) 1
    (fun _ => le_rfl) (jsoVxES tag L rows h64 hr eOf) (q + 256 * 66)
    (OC.Bounded.bind hA (fun o => jsoVxES_bounded tag L rows h64 hr eOf o))).trans
    (xfail_le_u126_2 q _ 1 hq (by omega) (by norm_num))

/-- **Outside it, the fixed-root event fails at the output's root.** -/
theorem jfa_not_fixS (rd : List UInt8 → Option Dig) (eOf : α → Block.OpeningZk) (rt : α → Dig)
    (A : OC (QB L) Dig α) (G : QB L → Dig) (h : ¬ jfaEvXCS tag L rows h64 hr key domain hs hL rd eOf rt A G) :
    ¬ JfxEvXCS tag L rows h64 hr key domain hs hL rd (rt (A.run G)) eOf A G :=
  fun hx => h hx

end Ep

/-! ## Non-vacuity -/

/-- Premise: the crude first-kind charge is strictly larger than the tight one. Honest: the three tight bounds at
`q = 2^64` sum below `1`. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises q := q = 2 ^ 64 ∧ (2 ^ 11 + 2 : ℕ) < 2 ^ 16 + 2 ^ 17
  honestAccepts q := u126 q 2 + (u126 q (2 ^ 11 + 2) + u126 q (1 + 2)) < 1

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := by
  refine ⟨(2 ^ 64 : ℕ), ⟨rfl, by norm_num⟩, ?_⟩
  show u126 (2 ^ 64) 2 + (u126 (2 ^ 64) (2 ^ 11 + 2) + u126 (2 ^ 64) (1 + 2)) < 1
  rw [FarDecJ.jfxEpsFarD_split]
  exact FarDecJ.fxFarD_lt_one

end ZK60.Lib.SegmentRun.JRunSoundClosure.FarTSJ
