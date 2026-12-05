/-
D102 step 7, J7 closure B (FINDING 8, option (a); FINDING 9, option (b); item 2): **the bounded run-rule block
windows' guard at J and the kinds' event wrappers** (twins of `WinCvR` / `WinCvS`'s users of `WinBF.bPlug_ev`, calling
`CBBRB.bRB_ev`).

* **`okrb_of`** (generic): `CBBRB.OKRB` at an output from the profile's shape, the slots' squeeze count, the own-range
  rule premise, a header parse of length `zL`, no rekey-shaped item and the end bound: start `sH := zL + n`, guard
  `sI := hdrLen + n` (`CBHdrJ.okr_cnt`), end `eI ≥ |vSJ|` (`CBHdrJ.okr_end`);
* **`hWr_J`**: the own-range rule premise of `CBBR` / `CBBRB` at J's run rule `wRunJ` (offset `0`) for block `k`'s
  profile (`S = 23`, `hdrSq = cIn + 1091·k`, the slot phase's `819` squeezes), from `CBRun.wRun_hWr`, `CBHdrJ.cMJ_J`,
  `CBHdrJ.pfxJ_le_J`;
* **`okrb_J`**: at J, with `Zh := parseR (wRunJ ·)` of the header, an output whose header is `hdrJ P0 bs k d` (blocks of
  J's shape) meets `OKRB` at `sH := (hdrLen - 265·k) + n`, `sI := hdrLen + n`;
  with `CBBRB.bRB_ev` this turns each kind's event under `pr.W` (`WinSq.lkJ_event`, `WinSc.scJ_event`, …, the
  `hE` of `bRB_ev`) into the bounded window's event at J.

Named premises (none carries a conclusion): `okr_cnt`'s / `okr_end`'s, the header's form `jo.1.1 = hdrJ P0 bs k d`
(blocks of J's shape, `CBHdrJ.jcInstS_bSh`), `k < 26`, `sqN P0 = cIn`, `cIn + 28366 < 2^64`, the profile's `S = 23`,
`hdrSq = cIn + 1091·k` (`CBHdrJ.hdrJ_sq`) and slot-phase squeezes `819` (`InstGeo.jPk_shape`).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the inputs of `hWr_J` (`wRun_blk`, `cMJ_J`, `pfxJ_J`) evaluated at `cIn = 5`: the run
rule at block `1`'s own `M` counter `1918` is block `1`'s `M` rule's `1` (`fxR_in`), while at block `0`'s row run
(counter `828`, outside block `1`'s range) it is `48`, not block `1`'s `1` (`fxR_out`): the own-range bound is
load-bearing. No new probability bound (the windows' round bound is `CBBRB.bRB_round`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.CBHdrJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.CBBRB

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.CBEvR

open ZK60 ZK60.Sound ZK60.Exec
open ZK60.Exec.Block
open ZK60.J ZK60.J.Blk ZK60.J.Run
open ZK60.B6b.TowerExec (rekeyShaped)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBRun
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBHdr
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBHdrJ
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBR (ownStps OKR)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBRB (OKRB)

section Guard

variable (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] {L : ℕ}
variable {SrcC FP : Type} {J : JParams SrcC FP} (pr : JMProf J)
variable (off : Option Dig → UInt64) (Wf : UInt64 → ℕ) (hW : ∀ k, 0 < Wf k) (hW64 : ∀ k, Wf k ≤ 2 ^ 64)
  (kB : Option Dig) (hk : Ks kB) (o : UInt64)

/-- **`OKRB` FROM THE HEADER'S PARSE**: start `zL + n` heads, guard `hdrLen + n` items, end `eI`. -/
theorem okrb_of (hL64 : L < 2 ^ 64) (hoff : off kB = o) (Zh : JOut → List Link.Stp) (zL n eI : ℕ) (jo : JOut)
    (hgood : GoodOJ pr L jo) (hsh : Link.fullSq J.P 0 jo.2.slots = Link.shapeSq J.P 0 J.P.geom.slots)
    (hWr : ∀ k, pr.hdrSq ≤ k → k < pr.cM + (2 * pr.S + 67) → Wf (UInt64.ofNat k + o) = pr.W (UInt64.ofNat k))
    (hZh : Link.stpsOps (Zh jo) = jo.1.1) (hokZ : Link.StpOK (fun c => Wf (c + o)) 0 (Zh jo))
    (hzl : (Zh jo).length = zL) (hnr : ∀ t ∈ opItems 0 (Link.stpsOps (vSJ pr jo)), ¬ rekeyShaped R t)
    (hn : n ≤ (ownX (J := J) jo).length) (heI : (Link.stpsOps (vSJ pr jo)).length ≤ eI) :
    OKRB (L := L) R Ks pr kB hk off o Wf hW hW64 Zh (zL + n) (pr.hdrLen + n) eI jo := by
  refine ⟨⟨hgood, hZh, hokZ, ?_⟩, ?_⟩
  · rw [← hzl]
    exact okr_cnt R Ks pr off Wf hW hW64 kB hk o hL64 hoff jo hgood hsh hWr (Zh jo) hZh hokZ hnr n hn
  · rw [okr_end R Ks pr off Wf hW hW64 kB hk o hL64 hoff jo hgood hsh hWr (Zh jo) hZh hokZ hnr]
    exact heI

end Guard

section AtJ

variable {SrcC FP : Type} {J : JParams SrcC FP}

/-- **THE OWN-RANGE RULE PREMISE AT J'S RUN RULE** (offset `0`) for block `k`'s profile. -/
theorem hWr_J (pr : JMProf J) (cIn k : ℕ) (tl : List ℕ) (hk : k < 26) (hS : pr.S = 23)
    (hsq : pr.hdrSq = cIn + 1091 * k) (hshp : Link.shapeSq J.P 0 J.P.geom.slots = 819) :
    ∀ k', pr.hdrSq ≤ k' → k' < pr.cM + (2 * pr.S + 67) →
      wRunJ cIn tl (UInt64.ofNat k' + 0) = pr.W (UInt64.ofNat k') := by
  have hcM : pr.cM = cMJ 23 156 (gsJ cIn) k := by
    rw [cMJ_J cIn k hk]
    unfold JMProf.cM
    rw [hsq, hshp]
  exact wRun_hWr 23 156 (gsJ cIn) tl pr (by norm_num) k (by rw [gsJ_length]; exact hk) hS hcM
    (by rw [hsq]; exact pfxJ_le_J cIn k (by omega))

/-- **`OKRB` AT J**: with `Zh := parseR (wRunJ ·)` of the header, an output whose header is `hdrJ P0 bs k d` (blocks of
J's shape) meets the bounded guard at start `(hdrLen - 265·k) + n`, guard `hdrLen + n`, end `eI`. -/
theorem okrb_J (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] {L : ℕ} (pr : JMProf J)
    (off : Option Dig → UInt64) (cIn : ℕ) (tl : List ℕ) (hW : ∀ k, 0 < wRunJ cIn tl k)
    (hW64 : ∀ k, wRunJ cIn tl k ≤ 2 ^ 64) (kB : Option Dig) (hk : Ks kB) (hL64 : L < 2 ^ 64) (hoff : off kB = 0)
    (P0 : List Op) (bs : List BSh) (k : ℕ) (d : Dig) (n eI : ℕ) (jo : JOut) (hhdr : jo.1.1 = hdrJ P0 bs k d)
    (hP0 : Link.sqN P0 = cIn) (hkl : bs.length = k) (hk26 : k < 26) (hb : BsJ bs) (h64 : cIn + 28366 < 2 ^ 64)
    (hS : pr.S = 23) (hsq : pr.hdrSq = cIn + 1091 * k) (hshp : Link.shapeSq J.P 0 J.P.geom.slots = 819)
    (hgood : GoodOJ pr L jo) (hsh : Link.fullSq J.P 0 jo.2.slots = Link.shapeSq J.P 0 J.P.geom.slots)
    (hnr : ∀ t ∈ opItems 0 (Link.stpsOps (vSJ pr jo)), ¬ rekeyShaped R t)
    (hn : n ≤ (ownX (J := J) jo).length) (heI : (Link.stpsOps (vSJ pr jo)).length ≤ eI) :
    OKRB (L := L) R Ks pr kB hk off 0 (wRunJ cIn tl) hW hW64 (fun jo => parseR (fun c => wRunJ cIn tl (c + 0)) jo.1.1)
      (pr.hdrLen - 265 * k + n) (pr.hdrLen + n) eI jo := by
  have hp : parseR (fun c => wRunJ cIn tl (c + 0)) jo.1.1 = zhJ P0 bs k d := by
    rw [hhdr]
    exact zhJ_parse cIn P0 bs k d tl hP0 hkl hk26 hb h64
  refine okrb_of R Ks pr off (wRunJ cIn tl) hW hW64 kB hk 0 hL64 hoff _ (pr.hdrLen - 265 * k) n eI jo hgood hsh
    (hWr_J pr cIn k tl hk26 hS hsq hshp) (parseR_ops _ _) ?_ ?_ hnr hn heI
  · show Link.StpOK _ 0 (parseR (fun c => wRunJ cIn tl (c + 0)) jo.1.1)
    rw [hp]
    exact zhJ_ok cIn P0 bs k d tl hP0 hkl hk26 hb h64
  · show (parseR (fun c => wRunJ cIn tl (c + 0)) jo.1.1).length = _
    rw [hp]
    have h1 := zhJ_len P0 bs k d hkl hb
    have h2 := hgood.1
    rw [hhdr] at h2
    omega

end AtJ

/-! ## Non-vacuity -/

section NonVac

/-- **Inside block `1`'s own range** (its `M` counter `1918` at `cIn = 5`) the run rule is `M`'s first run, `1`. -/
theorem fxR_in : wRunJ 5 [] (UInt64.ofNat 1918 + 0) = 1 := by
  rw [UInt64.add_zero]
  unfold wRunJ
  rw [wRun_blk 23 156 (gsJ 5) [] (by norm_num) 1 (by decide) _ (by rw [pfxJ_J 5 1 (by norm_num)]; norm_num)
    (by rw [cMJ_J 5 1 (by norm_num)]; norm_num) (by norm_num), cMJ_J 5 1 (by norm_num)]
  rfl

/-- **Failure fixture**: at block `0`'s row-coefficient counter `828` (below block `1`'s own range) the run rule is
`48`, not block `1`'s `1` there. -/
theorem fxR_out : wRunJ 5 [] (UInt64.ofNat 828 + 0) = 48 := by
  rw [UInt64.add_zero]
  unfold wRunJ
  rw [wRun_blk 23 156 (gsJ 5) [] (by norm_num) 0 (by decide) _ (by rw [pfxJ_J 5 0 (by norm_num)]; norm_num)
    (by rw [cMJ_J 5 0 (by norm_num)]; norm_num) (by norm_num), cMJ_J 5 0 (by norm_num)]
  rfl

/-- The component's non-vacuity (gate convention): the rule inside and outside block `1`'s own range. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := wRunJ 5 [] (UInt64.ofNat 1918 + 0) = 1
  honestAccepts _ := wRunJ 5 [] (UInt64.ofNat 828 + 0) = 48 ∧ wRunJ 5 [] (UInt64.ofNat 828 + 0) ≠ 1

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), fxR_in, fxR_out, by rw [fxR_out]; decide⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.CBEvR
