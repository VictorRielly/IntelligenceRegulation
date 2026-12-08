/-
Profile J (`w16b6j-dev-v1`), the far case at the DEPLOYED record (FINDING 20): **IN-C's replay twin with the oracle-reading
decoder, and the far case's pieces at the endpoint test's `2^-115` first round.**

`FarTightJ.jfx_far_bndIHT` replays IN-C through `StageOpen.RepI.jsoRepI`, whose position tag and IN-C decoder are
constants (`hpos`, `hdi`: `(R G).pos = pos0`, `(R G).decodeIn = decIn0` at every oracle). The deployed record reads
both at the oracle (`VInJ.iR_pos`: `posOC`, 2 queries; `VInJ.iR_decodeIn`: `decInJ`, which restores the four retained
groups' frontiers, `Σ_{j<4} inB` queries, about `1.5·10^4` at J), so the deployed twin asks those queries too. At the
first round's `2^-110` charge (`2^16` units per query) that would cost about `4.3·10^9` units, over `2^-95`; at its
proved `2^-115` (`XTest.εA_ep`, same premises) the charge is `2^11` units per query and the decoder fits.

* **`jfxKA_t115`**: the first-half kind within `u126 q (2^11 + 2)` (`FarTightJ.jfxKA_t` at `εA_ep`);
  `jfxEpsFarD q = u126 q (2 + ((2^11 + 2) + (1 + 2)))` (`= u126 q 2055`, `jfxEpsFarD_eq`).
* **`jfaRep`** (`jsoRepI` with the position tag `posO` and the decoder `decO` as oracle computations), `jfaTail`,
  **`jfaRep_bounded`** (`1 + (|hdr| + (nP + (nD + (2 + inLen))))`), **`jfaRep_run`** (on a decoded segment the twin
  outputs the header, the bind and IN-C's operations, and the segment), `jcPreR_none`, **`jfaRep_log`** (the twin's
  log is the common replay's at the empty decoder, then the tail: the form `OwnLogJ.own_closeInJ` takes).
* **`jfaEvXC`** (the endpoint extraction event with the root read from the prover's OUTPUT), **`jfa_xfail_t`**
  (`≤ u126 q 2`), `jfa_not_fix` (outside it, `FarXCJ.JfxEvXC` fails at the output's root, so `FarXCJ.jfx_xokC` /
  `jfx_xokM` apply).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the far bound at `q = 2^64` is below `1`; failure fixture
`fxFarD_old_over`: at the `2^16` charge a replay of `16,232` queries puts the constant over `2^33` units.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FarOwnJ
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.FarDecJ

open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound ZK60.ProtocolClassify Code
open ZK60.Exec.StageV (IncV OutcV StageGeom IncCtx incHeadDraws StageSeg incCtx)
open ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JRunSoundClosure.Adv
open ZK60.Lib.SegmentRun.JRunSoundClosure.Replay
open ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.ProfI
open ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.XI
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarXCJ
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarCovJ
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarTightJ (kind_bnd_le_t xfail_le_u126_2)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Pfx (jcPreR jcLg4)
open ZK60.Circuit (gP GF)
open scoped ENNReal

/-! ## 1. The first-half kind at `2^-115` -/

section Kinds

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
  (tag : MTag) (Lq : ℕ) (h64 : 64 ≤ Lq) (hL64 : Lq < 2 ^ 64) (key : Option Dig) (domain : List UInt8)
  (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ Lq)
  (hl hq : ℕ) (p : RtPart) (hv : (jsoPfI hl hq p).Valid) {α : Type} (ops : α → List Op) (nC : ℕ)

/-- **The first-half kind at the endpoint test's proved `2^-115`**: `≤ (q + 1)·(2^11 + 2)/2^126`. -/
theorem jfxKA_t115 (hK : Fintype.card K = gP ^ 2) (hnC : nC + 6 ≤ 2 ^ 61) (q : ℕ) (hq102 : q + 1 ≤ 2 ^ 102)
    (A : OC (QB Lq) Dig α) (hA : A.Bounded q) :
    prH ((jfxKA U hbij tag Lq h64 hL64 key domain hs hL hl hq p hv ops nC).Ev A) ≤ u126 q (2 ^ 11 + 2) := by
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
    q 115 (by norm_num)
    ((jfxT U hbij hl hq p nC).εA_ep gP (by show gP ≤ 2 ^ 64; unfold gP; norm_num)
      (by show 2 ^ 64 - 2 ^ 32 ≤ gP; unfold gP; norm_num) hK hw0 hnums.2.2.2.1)).trans_eq
    (by norm_num : u126 q (1 * 2 ^ (126 - 115)) = u126 q (2 ^ 11))
  exact (FirstKind.prob_le _ q A hA).trans
    (kind_bnd_le_t _ q (2 ^ 11) hq102
      (le_of_eq (rtRC2_ℓ key domain hs Lq hL (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) hL64 hv)) hlin)

end Kinds

/-- **The far case's bound at the deployed record**: the extraction event, the two kinds at `2^-115`. -/
noncomputable def jfxEpsFarD (q : ℕ) : ℝ≥0∞ := u126 q (2 + ((2 ^ 11 + 2) + (1 + 2)))

theorem jfxEpsFarD_split (q : ℕ) : u126 q 2 + (u126 q (2 ^ 11 + 2) + u126 q (1 + 2)) = jfxEpsFarD q := by
  rw [u126_add, u126_add]
  rfl

theorem jfxEpsFarD_eq (q : ℕ) : jfxEpsFarD q = u126 q 2055 := by
  unfold jfxEpsFarD
  norm_num

/-! ## 2. IN-C's replay twin with the oracle-reading decoder -/

section Twin

variable {L : ℕ} {InSeg : Type} (domain : List UInt8) (key : Option Dig) (hdr : List Op)
  (inOps : InSeg → List Op) (inLen : ℕ) (stmtD0 : Dig → Dig) (posO : Tr → OC (QB L) Dig Dig)
  (decO : List UInt8 → Dig → Dig → OC (QB L) Dig (Option (InSeg × Dig × Dig)))

/-- The twin after the header: segment `0` decoded at the transcript's position tag (both read at the oracle), then
`bind_root` and IN-C's operations (capped at `2 + inLen`). -/
def jfaTail (segs : List (List UInt8)) (t0 : Tr) : OC (QB L) Dig (List Op × Option InSeg) :=
  match segs[0]? with
  | none => .ret ([], none)
  | some raw0 =>
    (posO t0).bind fun ps => (decO raw0 t0.state ps).bind fun r =>
      match r with
      | none => .ret ([], none)
      | some d =>
        (jcOpsN (2 + inLen) t0 (jBindOps (stmtD0 t0.state) d.2.1 ++ inOps d.1)).bind fun _ =>
          .ret (hdr ++ jBindOps (stmtD0 t0.state) d.2.1 ++ inOps d.1, some d.1)

/-- **IN-C's replay twin at the deployed record**: the fresh keyed transcript, the header, then `jfaTail`. -/
def jfaRep (segs : List (List UInt8)) : OC (QB L) Dig (List Op × Option InSeg) :=
  (jcNewOC domain key).bind fun tn => (jOpsOC tn hdr).bind fun t0 =>
    jfaTail hdr inOps inLen stmtD0 posO decO segs t0

/-- **The twin's budget.** -/
theorem jfaRep_bounded (nP nD : ℕ) (hP : ∀ t, (posO t).Bounded nP) (hD : ∀ r b s, (decO r b s).Bounded nD)
    (segs : List (List UInt8)) :
    (jfaRep domain key hdr inOps inLen stmtD0 posO decO segs).Bounded
      (1 + (hdr.length + (nP + (nD + (2 + inLen))))) := by
  refine OC.Bounded.bind (jcNewOC_bounded domain key) fun tn => ?_
  refine OC.Bounded.bind (jOpsOC_bounded tn hdr _ le_rfl) fun t0 => ?_
  unfold jfaTail
  split
  · trivial
  · refine OC.Bounded.bind (hP t0) fun ps => ?_
    refine OC.Bounded.bind (hD _ _ _) fun r => ?_
    split
    · trivial
    · rw [← Nat.add_zero (2 + inLen)]
      exact OC.Bounded.bind (jcOpsN_bounded _ _ _) fun _ => trivial

/-- **The twin on a decoded segment**: the header, `bind_root`'s operations and IN-C's operations, and the segment. -/
theorem jfaRep_run (G : QB L → Dig) (segs : List (List UInt8)) (raw0 : List UInt8) (tr0 : Tr) (seg : InSeg)
    (root e : Dig) (hraw : segs[0]? = some raw0)
    (htr : runOps (liftH G) (Tr.newKeyed (liftH G) domain key) hdr = tr0)
    (hdec : (decO raw0 tr0.state ((posO tr0).run G)).run G = some (seg, root, e)) :
    (jfaRep domain key hdr inOps inLen stmtD0 posO decO segs).run G
      = (hdr ++ jBindOps (stmtD0 tr0.state) root ++ inOps seg, some seg) := by
  have h0 : (jOpsOC (Tr.newKeyed (liftH G) domain key) hdr).run G = tr0 := by
    rw [jOpsOC_run]
    exact htr
  rw [jfaRep, OC.run_bind, jcNewOC_run, OC.run_bind, h0]
  unfold jfaTail
  rw [hraw]
  dsimp only
  rw [OC.run_bind]
  rw [OC.run_bind, hdec]
  dsimp only
  rw [OC.run_bind]
  rfl

/-- At the empty decoder the common replay is the fresh keyed transcript and the header. -/
theorem jcPreR_none (st0 pos0 : Tr → Dig) (segs : List (List UInt8)) :
    jcPreR (L := L) domain key hdr stmtD0 st0 pos0 (fun _ _ _ => (none : Option (InSeg × Dig × Dig))) segs
      = (jcNewOC domain key).bind fun tn => (jOpsOC tn hdr).bind fun _ => .ret () := by
  unfold jcPreR
  congr 1
  funext tn
  congr 1
  funext t0
  cases segs[0]? <;> rfl

/-- **The twin's log is the common replay's at the empty decoder, then the tail's.** -/
theorem jfaRep_log (st0 pos0 : Tr → Dig) (segs : List (List UInt8)) (G : QB L → Dig) :
    ((jfaRep domain key hdr inOps inLen stmtD0 posO decO segs).runLog G).2
      = ((jcPreR (L := L) domain key hdr stmtD0 st0 pos0 (fun _ _ _ => (none : Option (InSeg × Dig × Dig))) segs).runLog
          G).2
        ++ ((jfaTail hdr inOps inLen stmtD0 posO decO segs
          ((jOpsOC ((jcNewOC (L := L) domain key).run G) hdr).run G)).runLog G).2 := by
  rw [jcPreR_none]
  unfold jfaRep
  rw [OC.runLog_bind, OC.runLog_bind, OC.runLog_bind, OC.runLog_bind]
  have hr : (((OC.ret () : OC (QB L) Dig Unit)).runLog G).2 = [] := rfl
  rw [hr, List.append_nil, List.append_assoc]

end Twin

/-! ## 3. The endpoint extraction event with the root read from the prover's output -/

section Ep

variable {L : ℕ} (tag : MTag) (h64 : 64 ≤ L) (key : Option Dig) (domain : List UInt8)
  (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L) {α : Type}

/-- **The endpoint extraction event at the root of the prover's output** (`FarXCJ.JfxEvXC` with the root `rt o`). -/
def jfaEvXC (rd : List UInt8 → Option Dig) (eOf : α → Block.OpeningZk) (rt : α → Dig) (A : OC (QB L) Dig α)
    (G : QB L → Dig) : Prop :=
  EvXC tag L h64 key domain hs hL rd 0 0 0 0 0 0 0 jsoCore0 (jsoVxE tag L h64 eOf) (fun o => [rt o]) A G

/-- **It is rare**: `≤ (q + 1)·2/2^126`. -/
theorem jfa_xfail_t (rd : List UInt8 → Option Dig) (eOf : α → Block.OpeningZk) (rt : α → Dig) (q : ℕ)
    (hq : q + 1 ≤ 2 ^ 102) (A : OC (QB L) Dig α) (hA : A.Bounded q) :
    prH (jfaEvXC tag h64 key domain hs hL rd eOf rt A) ≤ u126 q 2 :=
  (extract_fail_xc tag L h64 key domain hs hL rd 0 0 0 0 0 0 0 jsoCore0 (jsoVxE tag L h64 eOf) (256 * 66)
    (jsoVxE_bounded tag L h64 eOf) (fun o => [rt o]) 1 (fun _ => le_rfl) q A hA).trans
    (xfail_le_u126_2 q _ 1 hq (by omega) (by norm_num))

/-- **Outside it, the fixed-root event fails at the output's root.** -/
theorem jfa_not_fix (rd : List UInt8 → Option Dig) (eOf : α → Block.OpeningZk) (rt : α → Dig) (A : OC (QB L) Dig α)
    (G : QB L → Dig) (h : ¬ jfaEvXC tag h64 key domain hs hL rd eOf rt A G) :
    ¬ JfxEvXC tag L h64 key domain hs hL rd (rt (A.run G)) eOf A G :=
  fun hx => h hx

end Ep

/-! ## Non-vacuity -/

theorem fxFarD_lt_one : jfxEpsFarD (2 ^ 64) < 1 := by
  rw [jfxEpsFarD_eq]
  exact ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.Kinds.jso_u126_lt_one 2055 (by norm_num)

/-- **Failure fixture**: at the `2^16` first-round charge (`65,543` per `(q + 1)`, four units each) a replay of
`16,232` queries puts the far constant on top of the J7 constant over `2^33` units. -/
theorem fxFarD_old_over : ¬ (7034763766 + 16233 * (4 * 65543) ≤ 2 ^ 33) := by norm_num

/-- **At the `2^-115` charge the same replay fits**: `7,034,763,766 + 16,233·8,220 ≤ 2^33`. -/
theorem fxFarD_new_fits : 7034763766 + 16233 * (4 * 2055) ≤ 2 ^ 33 := by norm_num

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises n := n = 16233 ∧ ¬ (7034763766 + n * (4 * 65543) ≤ 2 ^ 33)
  honestAccepts n := jfxEpsFarD (2 ^ 64) < 1 ∧ 7034763766 + n * (4 * 2055) ≤ 2 ^ 33

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(16233 : ℕ), ⟨rfl, fxFarD_old_over⟩, fxFarD_lt_one, fxFarD_new_fits⟩

end ZK60.Lib.SegmentRun.JRunSoundClosure.FarDecJ
