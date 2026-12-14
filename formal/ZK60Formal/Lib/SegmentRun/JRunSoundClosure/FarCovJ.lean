/-
Profile J (`w16b6j-dev-v1`), the extraction term's far case, piece (a): **W16R2's endpoint column-test cover
(`RunStgShieldU1Run.shdU1_inst_hX`) on IN-C's one-part profile** (`StageOpen.ProfI.jsoPfI`, reader `jsoRdI`).

At any stage prover `A` whose operations are a header, IN-C's part on an accepted segment's data, then anything:

* `jfxT`: the endpoint's column test built from the profile's part `0` closing opening (`RunEpBTest.ebT`: `6` rows,
  radius `768`, windows `off 0 + oX`, `off 0 + oBX`); `jfxKA`, `jfxKB`: its two `FirstKind`s (`xRunA`, `xRunB`) on the
  profile's chain `rtRC2`, reading the CHECKED extractor's matrix and columns (`exUx`, `exXx`, root at header position
  `1` under `abRdIn`);
* **`jfxKA_u126`**, **`jfxKB_u126`**: `Pr[KA] ≤ (q + 1)·(2^16 + 2^17)/2^126`, `Pr[KB] ≤ (q + 1)·(1 + 2^17)/2^126`
  for `q + 1 ≤ 2^102` (`FirstKind.prob_le`, `bnd_le_u126`, `xRunA_lin` with `εA_ep110`, `xRunB_lin` with `εB_ep`);
* **`jfx_far_cover`**: if J's IN-C accepts the segment on the header's transcript, the header shows the statement's input
  root at position `1`, and the endpoint opening's sampled columns are both extractors' at that root on `A`'s log
  (`RhXOkM`, `RhXOkC`: `FarXCJ` outside its event), then the checked extractor's matrix (`epxOps … 11 6` at the
  statement, the J7 covers' `CloseIn` term) NOT `768`-close inside its opened columns makes `KA` or `KB` fire.

Proof: `FarOpWCJ.jfx_inc_opXC` (`RhOpWC`), `ex_xB_alive` (the test's second half alive), `rtTr_winX` (the windows),
`epxH_at_root` (the test reads `epxOps` at the statement), `xlink_of_read`, `xRun_cover`.

Named numeric premises (public geometry; none carries a conclusion): `hRr : I.pX.rows = 6`, `hnC : I.nIn + 6 ≤ 2^61`
(the batching width), `hfX`, `hK`.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the two kinds' evaluated bounds at `q = 2^64` are below `1`, and the
cover's closeness premise is refutable (no matrix is close inside the empty column set at radius `0` over one column).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FarOpWCJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.StageOpen.AlvI
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.StageOpen.Kinds
import ZK60Formal.RunEpXTest
import ZK60Formal.RunTrWin
import ZK60Formal.RunTrKinds
import ZK60Formal.RunChainUStab
import ZK60Formal.ProtocolClassifyEP
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.FarCovJ

open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound ZK60.ProtocolClassify Code
open ZK60.Exec.StageV (IncV StageGeom IncCtx StageSeg)
open ZK60.J.Run (jIncPart jIncData JIncShaped)
open ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.ProfI
open ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.AlvI (jso_rdI_good)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarOpWCJ (jfx_inc_opXC)
open ZK60.Circuit (gP GF)
open scoped ENNReal

section Kinds

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
  (tag : MTag) (Lq : ℕ) (h64 : 64 ≤ Lq) (hL64 : Lq < 2 ^ 64) (key : Option Dig) (domain : List UInt8)
  (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ Lq)
  (hl hq : ℕ) (p : RtPart) (hv : (jsoPfI hl hq p).Valid) {α : Type} (ops : α → List Op) (nC : ℕ)

/-- **The endpoint's column test on IN-C's profile** (`ebT` at the profile's part `0` windows, `6` rows). -/
noncomputable def jfxT : XTest K (Fin 6) (Fin (2 ^ 8 + 256)) (Fin nC) 11 :=
  ebT U hbij 6 nC ((jsoPfI hl hq p).off 0 + ((jsoPfI hl hq p).part 0).oX)
    ((jsoPfI hl hq p).off 0 + ((jsoPfI hl hq p).part 0).oBX) (eb_ab_le (jsoPfI hl hq p) 0)

/-- **The test's first-half kind** (`xRunA` on the profile's chain, checked extractor at header position `1`). -/
noncomputable def jfxKA : FirstKind Lq α :=
  xRunA (rtRC2 key domain hs Lq hL (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) hL64 hv) (jfxT U hbij hl hq p nC)
    (fun P hdr => exUx (K := K) tag Lq h64 key domain hs hL abRdIn 11 1 6 (N := 2 ^ 11) P hdr)
    (fun P hdr => exXx tag Lq h64 key domain hs hL abRdIn 11 1 6 (N := 2 ^ 11) P hdr)
    (rtRCx_hw key domain hs Lq hL (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) hL64 hv _
      (rt_hwin_hdr (jsoPfI hl hq p)).1)
    (exUx_cut tag Lq h64 key domain hs hL abRdIn 11 1 6 (2 ^ 11))
    (exXx_cut tag Lq h64 key domain hs hL abRdIn 11 1 6 (2 ^ 11))

/-- **The test's second-half kind** (`xRunB`). -/
noncomputable def jfxKB : FirstKind Lq α :=
  xRunB (rtRC2 key domain hs Lq hL (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) hL64 hv) (jfxT U hbij hl hq p nC)
    (fun P hdr => exUx (K := K) tag Lq h64 key domain hs hL abRdIn 11 1 6 (N := 2 ^ 11) P hdr)
    (fun P hdr => exXx tag Lq h64 key domain hs hL abRdIn 11 1 6 (N := 2 ^ 11) P hdr)
    (rtRCx_hw key domain hs Lq hL (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) hL64 hv _
      (rt_hwin_hdr (jsoPfI hl hq p)).2)
    (exUx_cut tag Lq h64 key domain hs hL abRdIn 11 1 6 (2 ^ 11))
    (exXx_cut tag Lq h64 key domain hs hL abRdIn 11 1 6 (2 ^ 11))

/-- **The first-half kind is rare**: `≤ (q + 1)·(2^16 + 2^17)/2^126`. -/
theorem jfxKA_u126 (hK : Fintype.card K = gP ^ 2) (hnC : nC + 6 ≤ 2 ^ 61) (q : ℕ) (hq102 : q + 1 ≤ 2 ^ 102)
    (A : OC (QB Lq) Dig α) (hA : A.Bounded q) :
    prH ((jfxKA U hbij tag Lq h64 hL64 key domain hs hL hl hq p hv ops nC).Ev A) ≤ u126 q (2 ^ 16 + 2 ^ 17) := by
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
    (FirstKind.bnd_le_u126 _ q (2 ^ 16) hq102
      (le_of_eq (rtRC2_ℓ key domain hs Lq hL (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) hL64 hv)) hlin)

/-- **The second-half kind is rare**: `≤ (q + 1)·(1 + 2^17)/2^126`. -/
theorem jfxKB_u126 (q : ℕ) (hq102 : q + 1 ≤ 2 ^ 102) (A : OC (QB Lq) Dig α) (hA : A.Bounded q) :
    prH ((jfxKB U hbij tag Lq h64 hL64 key domain hs hL hl hq p hv ops nC).Ev A) ≤ u126 q (1 + 2 ^ 17) := by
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
    (FirstKind.bnd_le_u126 _ q 1 hq102
      (le_of_eq (rtRC2_ℓ key domain hs Lq hL (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) hL64 hv)) hlin)

end Kinds

section Cover

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K) (hU : U ^ 2 = algebraMap GF K 7)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
  (tag : MTag) (Lq : ℕ) (h64 : 64 ≤ Lq) (hL64 : Lq < 2 ^ 64) (key : Option Dig) (domain : List UInt8)
  (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ Lq)

include hU in
/-- **THE FAR CASE'S COVER ON IN-C'S PROFILE** (W16R2's `shdU1_inst_hX` on J): at a stage prover `A` whose operations
are a header, IN-C's part on an accepted segment's data, then anything, with the header showing the statement's input
root at position `1` and both extractions of the endpoint opening's sampled columns at that root on `A`'s log, the
checked extractor's matrix at the statement NOT `768`-close inside its opened columns makes `jfxKA` or `jfxKB` fire. -/
theorem jfx_far_cover {Hdr : Type} (Vi : IncV) (Gs : StageGeom) (p : RtPart)
    (I : RtInc Lq (fun _ : Unit => Vi) (fun _ => Gs) p) (hIX : RkPcsAt U tag ogEp I.pX) (hRr : I.pX.rows = 6)
    (cx0 : IncCtx) (s : ClsStmt Hdr) (hl hq : ℕ) (hv : (jsoPfI hl hq p).Valid) {α : Type} (ops : α → List Op)
    (A : OC (QB Lq) Dig α) (G : QB Lq → Dig) (hdr0 : List Op) (seg : StageSeg) (rest : List Op)
    (hops : ops (A.run G) = hdr0 ++ stpsOps (rtPartStps (jIncPart p) (jIncData Vi cx0 seg)) ++ rest)
    (hg : RtGood Lq (jsoPfI hl hq p) (hdr0, [jIncData Vi cx0 seg]))
    (ios : List (ZK60.J.Lane × ZK60.J.TermClaim)) (oc : List Block.ZClaim) (t' : Tr)
    (hacc : ZK60.J.Run.jIncVerify (liftH G) Vi s.inRoot seg
      (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) hdr0) = .ok ((ios, oc), t'))
    (hsh : JIncShaped Vi p seg) (hcan : Block.CoreCanon seg.core) (hcanX : ∀ z ∈ seg.closes, Block.HidingCanon z)
    (hRd : (Block.absAt ((rtTr key domain Lq (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) G (A.run G)).take
      ((jsoPfI hl hq p).off 0 + ((jsoPfI hl hq p).part 0).oX)) 1).bind abRdIn = some s.inRoot)
    (hxM : RhXOkM tag Lq h64 key domain hs hL abRdIn (rkAt ogEp I.pX.rows 1) (A.runLog G).2 G
        ((rtTr key domain Lq (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) G (A.run G)).take
          ((jsoPfI hl hq p).off 0 + ((jsoPfI hl hq p).part 0).oX)) (seg.closes.headD ZK60.Exec.StageV.IncV.ozk0)
        s.inRoot)
    (hxC : RhXOkC tag Lq h64 key domain hs hL abRdIn (rkAt ogEp I.pX.rows 1) (A.runLog G).2 G
        ((rtTr key domain Lq (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) G (A.run G)).take
          ((jsoPfI hl hq p).off 0 + ((jsoPfI hl hq p).part 0).oX)) (seg.closes.headD ZK60.Exec.StageV.IncV.ozk0)
        s.inRoot)
    (hnc : ¬ CloseIn (LinearMap.range (encLin (Q := 256) epPts epForm)) 768
      (exX (epxOps tag Lq h64 key domain hs hL abRdIn 11 6 (N := 2 ^ 11) (A.runLog G).2 s))
      (exU (epxOps tag Lq h64 key domain hs hL abRdIn 11 6 (N := 2 ^ 11) (A.runLog G).2 s))) :
    (jfxKA U hbij tag Lq h64 hL64 key domain hs hL hl hq p hv ops I.nIn).Ev A G
      ∨ (jfxKB U hbij tag Lq h64 hL64 key domain hs hL hl hq p hv ops I.nIn).Ev A G := by
  have hgood : RtGood Lq (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops (A.run G)) :=
    jso_rdI_good Lq hl hq p ops (A.run G) hdr0 (jIncData Vi cx0 seg) rest hops hg
  obtain ⟨hA1, hB0, hB1⟩ := rtTr_winX key domain Lq (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) hv G (A.run G) hgood 0
    (by rw [jsoPfI_length]; omega)
  have hwc := jfx_inc_opXC U tag h64 key domain hs hL Vi Gs p I hIX cx0 s.inRoot hl hq hv ops G (A.run G) hdr0 seg
    rest hops hg ios oc t' hacc hsh hcan hcanX (A.runLog G).2 hxM hxC
  rw [hRr] at hwc
  have hBal := ex_xB_alive U hU hbij tag Lq h64 key domain hs hL abRdIn (rtW (jsoPfI hl hq p).sqs) 6 I.nIn 1 _
    ((jsoPfI hl hq p).off 0 + ((jsoPfI hl hq p).part 0).oX) ((jsoPfI hl hq p).off 0 + ((jsoPfI hl hq p).part 0).oBX)
    _ (A.runLog G).2 G (rtTr key domain Lq (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) G (A.run G)) hwc
    (eb_ab_le (jsoPfI hl hq p) 0)
  have hH_eq : epxH tag Lq h64 key domain hs hL abRdIn 11 1 6 (N := 2 ^ 11) (A.runLog G).2
        ((rtTr key domain Lq (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) G (A.run G)).take
          ((jsoPfI hl hq p).off 0 + ((jsoPfI hl hq p).part 0).oX))
      = epxOps tag Lq h64 key domain hs hL abRdIn 11 6 (N := 2 ^ 11) (A.runLog G).2 s :=
    epxH_at_root tag Lq h64 key domain hs hL abRdIn 11 1 6 (A.runLog G).2 _ s.inRoot hRd
  have hXr : exXx tag Lq h64 key domain hs hL abRdIn 11 1 6 (N := 2 ^ 11) (A.runLog G).2
        ((rtTr key domain Lq (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) G (A.run G)).take
          ((jsoPfI hl hq p).off 0 + ((jsoPfI hl hq p).part 0).oX))
      = exX (epxOps tag Lq h64 key domain hs hL abRdIn 11 6 (N := 2 ^ 11) (A.runLog G).2 s) := by
    unfold exXx
    rw [hH_eq]
  have hUr : exUx (K := K) tag Lq h64 key domain hs hL abRdIn 11 1 6 (N := 2 ^ 11) (A.runLog G).2
        ((rtTr key domain Lq (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) G (A.run G)).take
          ((jsoPfI hl hq p).off 0 + ((jsoPfI hl hq p).part 0).oX))
      = fun i j => algebraMap GF K
          (exU (epxOps tag Lq h64 key domain hs hL abRdIn 11 6 (N := 2 ^ 11) (A.runLog G).2 s) i j) := by
    unfold exUx
    rw [hH_eq]
  have hev := xlink_of_read epPts epForm (rowFormK8 K) (rowFormK8_ext_ep K) (jfxT U hbij hl hq p I.nIn) eb_enc_ep 768
    rfl (rtRC2 key domain hs Lq hL (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) hL64 hv).W
    (fun P hdr => exUx (K := K) tag Lq h64 key domain hs hL abRdIn 11 1 6 (N := 2 ^ 11) P hdr)
    (fun P hdr => exXx tag Lq h64 key domain hs hL abRdIn 11 1 6 (N := 2 ^ 11) P hdr)
    (A.runLog G).2 (rtTr key domain Lq (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) G (A.run G))
    (epxOps tag Lq h64 key domain hs hL abRdIn 11 6 (N := 2 ^ 11) (A.runLog G).2 s) hXr hUr hA1 hB0 hB1 hBal hnc
  exact xRun_cover (rtRC2 key domain hs Lq hL (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) hL64 hv)
    (rtTr key domain Lq (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops))
    (rtRC2_chain key domain hs Lq hL (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) hL64 hv) (jfxT U hbij hl hq p I.nIn)
    (fun P hdr => exUx (K := K) tag Lq h64 key domain hs hL abRdIn 11 1 6 (N := 2 ^ 11) P hdr)
    (fun P hdr => exXx tag Lq h64 key domain hs hL abRdIn 11 1 6 (N := 2 ^ 11) P hdr)
    (rtRCx_hw key domain hs Lq hL (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) hL64 hv _
      (rt_hwin_hdr (jsoPfI hl hq p)).1)
    (rtRCx_hw key domain hs Lq hL (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) hL64 hv _
      (rt_hwin_hdr (jsoPfI hl hq p)).2)
    (exUx_cut tag Lq h64 key domain hs hL abRdIn 11 1 6 (2 ^ 11))
    (exXx_cut tag Lq h64 key domain hs hL abRdIn 11 1 6 (2 ^ 11))
    A G hev

end Cover

/-! ## Non-vacuity -/

/-- The two kinds' bounds evaluated at `q = 2^64` are below `1`; failure fixture: the cover's closeness premise is
refutable (no matrix over one column is close inside the empty column set at radius `0`). -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Fin 1 → Fin 1 → ℚ
  premises f := ¬ CloseIn (⊤ : Submodule ℚ (Fin 1 → ℚ)) 0 (∅ : Finset (Fin 1)) f
  honestAccepts _ := u126 (2 ^ 64) (2 ^ 16 + 2 ^ 17) < 1 ∧ u126 (2 ^ 64) (1 + 2 ^ 17) < 1

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := by
  refine ⟨fun _ _ => 0, ?_, ?_, ?_⟩
  · rintro ⟨S, hS, hcard, -⟩
    have h0 : S = ∅ := Finset.subset_empty.mp hS
    rw [h0] at hcard
    simp at hcard
  · exact ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.Kinds.jso_u126_lt_one _ (by norm_num)
  · exact ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.Kinds.jso_u126_lt_one _ (by norm_num)

end ZK60.Lib.SegmentRun.JRunSoundClosure.FarCovJ
