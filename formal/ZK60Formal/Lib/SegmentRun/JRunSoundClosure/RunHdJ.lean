/-
Profile J (`w16b6j-dev-v1`), lane J7 instance (D108), item `hpfx`: **every bounded block window's heads are a prefix
of the run chain's heads on every run**, `CBChs.headsRB_pfx` with its two premises discharged.

`headsRB_pfx` needs, on an `OKRB` output, (`hok`) the block's parse `Zh jo ++ ownStps pr jo` well stepped under the run
rule and (`hpre`) its operations a prefix of the run's. `OKRB` gives the header's parse and `GoodOJ`, but not the slots'
squeeze count `hsh` that `CBBR.ownOK` needs. It is forced by `GoodOJ`:

* `stpOK_split` (the converse of `Link.StpOK.append`), `sqN_le_length`;
* **`goodOJ_hsh`**: under `pr.W`, `M`'s width `2S + 2` is read at counter `hdrSq + 3 + fullSq + 1`, and `pr.W` is
  `2S + 2` only at `cM + 1` (when `2S + 2 ≠ 64`; at J `S = 23`), so `fullSq = shapeSq`;
* **`okR_hok`**: `OKR` and the own-range rule premise `hWr` give `hok`;
* **`own_ops_pre`**: the parse's operations are the header's followed by `RunOpsJ`'s `jcPreOps` at the block's
  parameters (`pr.S = 23`, the profile's sources and block parameters those of `J k`);
* **`headsRB_run`**: at block `k`'s `JOut` in any record with `RunOpsJ.RecOK`, the window's heads are a prefix of
  `CBChs.runHd` of the run's operations, given that the default `o0`'s header length is not the block's (`o0.1.1 = []`
  at J, the block header being non-empty).

So `hpre` holds on every run that reaches the window: the design question of session 11 is settled without a twin.

Named premises (none carrying a conclusion): `hWr` (the run rule is `pr.W` on the block's own range: `CBRun.wRun_hWr`
at J), `2 * pr.S + 2 ≠ 64`, `pr.S = 23`, the three parameter equations, `o0.1.1.length ≠ pr.hdrLen`.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `wRuns` at `M`'s runs `[1, 48, 64]` from counter `5` is `48` at `6`
(`fxW_r1`); failure fixture `fxW_off`: one counter later it is `1`, so the width pins the counter. No probability
bound.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RunOpsJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.CBChs
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.RunHdJ

open ZK60 ZK60.Sound ZK60.Exec
open ZK60.Exec.Block
open ZK60.J.Blk
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBR (ownStps ownOK OKR)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBRB (OKRB headsRB)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBChs (runHd heads_lp_pfx)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BlkRep (jcPreOps)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunOpsJ (RecOK joAt recOK_at)

/-! ## 1. Step parses split, squeeze counts -/

section Split

/-- **A well-stepped parse of `a ++ b` is well stepped on `b` after `a`'s squeezes.** -/
theorem stpOK_split (W : UInt64 → ℕ) : ∀ (c : UInt64) (a b : List Link.Stp), Link.StpOK W c (a ++ b) →
    Link.StpOK W (c + UInt64.ofNat (Link.stpsSq a)) b
  | c, [], b, h => by
    rw [show Link.stpsSq [] = 0 from rfl, Link.u64_add_ofNat_zero]
    exact h
  | c, .ab l x :: a, b, h => by
    rw [Link.stpsSq_cons]
    simpa [Link.Stp.nsq] using stpOK_split W c a b h
  | c, .sq n :: a, b, h => by
    obtain ⟨-, -, h3⟩ := h
    rw [Link.stpsSq_cons]
    have := stpOK_split W (c + UInt64.ofNat n) a b h3
    rw [Link.u64_add_add] at this
    simpa [Link.Stp.nsq] using this

theorem sqN_le_length : ∀ l : List Op, Link.sqN l ≤ l.length
  | [] => le_refl _
  | .absorb _ _ :: l => by
    have := sqN_le_length l
    simp only [Link.sqN, List.length_cons]
    omega
  | .squeeze :: l => by
    have := sqN_le_length l
    simp only [Link.sqN, List.length_cons]
    omega

end Split

/-! ## 2. `GoodOJ` forces the slots' squeeze count -/

section Shape

variable {SrcC FP : Type} {J : JParams SrcC FP} (pr : JMProf J) {L : ℕ}

/-- **`GoodOJ` FORCES THE SLOTS' SQUEEZE COUNT**: `pr.W` reads `M`'s width `2S + 2` only at `cM + 1`. -/
theorem goodOJ_hsh (jo : JOut) (hG : GoodOJ pr L jo) (hS : 2 * pr.S + 2 ≠ 64) :
    Link.fullSq J.P 0 jo.2.slots = Link.shapeSq J.P 0 J.P.geom.slots := by
  obtain ⟨-, hsq, hok, -, hlen⟩ := hG
  set X := jRootOps J.srcA J.srcH jo.2 ++ Block.fullOps J.P 0 jo.2.slots with hX
  have hv : vSJ pr jo = (Link.opsStps jo.1.1 ++ Link.opsStps X) ++ Link.mStps pr.S jo.2.maskOpen := by
    rw [CBBR.vSJ_split, ownStps, List.append_assoc]
  rw [hv] at hok
  have hm := stpOK_split pr.W 0 _ _ hok
  rw [Link.stpsSq_append, Link.stpsSq_opsStps, Link.stpsSq_opsStps, hsq, Link.u64_zero_add] at hm
  -- `M`'s steps: `sq 1`, an absorb, `sq (2S + 2)`
  obtain ⟨-, -, hm2⟩ := hm
  obtain ⟨hw, -, -⟩ := hm2
  rw [Link.u64_ofNat_add] at hw
  have hXsq : Link.sqN X = 3 + Link.fullSq J.P 0 jo.2.slots := by
    rw [hX, Link.sqN_append, jRootOps_sq, Link.fullOps_sq]
  -- the counter is below `2^64`
  have hops : Link.stpsOps (vSJ pr jo) = jo.1.1 ++ X ++ Link.stpsOps (Link.mStps pr.S jo.2.maskOpen) := by
    rw [hv, Link.stpsOps_append, Link.stpsOps_append, Link.stpsOps_opsStps, Link.stpsOps_opsStps]
  have hl : jo.1.1.length + X.length ≤ 2 ^ 20 := by
    have := hlen
    rw [hops, List.length_append, List.length_append] at this
    omega
  have h1 := sqN_le_length jo.1.1
  have h2 := sqN_le_length X
  have hlt : pr.hdrSq + Link.sqN X + 1 < 2 ^ 64 := by
    rw [← hsq]
    omega
  unfold JMProf.W at hw
  rw [Link.u64_ofNat_toNat hlt] at hw
  simp only [JMProf.ns, Link.wRuns] at hw
  have hc : pr.hdrSq + Link.sqN X = pr.cM := by
    split_ifs at hw with e1 e2 e3 <;> omega
  unfold JMProf.cM at hc
  omega

/-- **`OKR`'s header parse and `GoodOJ` give the block parse's well-steppedness under the run rule.** -/
theorem okR_hok (Wf : UInt64 → ℕ) (o : UInt64) (Zh : JOut → List Link.Stp) (jo : JOut) (hG : GoodOJ pr L jo)
    (hZ : Link.stpsOps (Zh jo) = jo.1.1) (hokZ : Link.StpOK (fun c => Wf (c + o)) 0 (Zh jo))
    (hS : 2 * pr.S + 2 ≠ 64)
    (hWr : ∀ k, pr.hdrSq ≤ k → k < pr.cM + (2 * pr.S + 67) → Wf (UInt64.ofNat k + o) = pr.W (UInt64.ofNat k)) :
    Link.StpOK (fun c => Wf (c + o)) 0 (Zh jo ++ ownStps pr jo) := by
  refine Link.StpOK.append _ 0 (Zh jo) _ hokZ ?_
  rw [← Link.sqN_stpsOps, hZ, hG.2.1, Link.u64_zero_add]
  exact ownOK pr Wf o jo (goodOJ_hsh pr jo hG hS) hWr

/-- **The block parse's operations** are the header's, then `jcPreOps` at `J' k`'s parameters. -/
theorem own_ops_pre {FP' : Type} (J' : ℕ → JParams SrcC FP') (k : ℕ) (Zh : JOut → List Link.Stp) (jo : JOut)
    (hZ : Link.stpsOps (Zh jo) = jo.1.1) (hS23 : pr.S = 23) (hA : J.srcA = (J' k).srcA) (hH : J.srcH = (J' k).srcH)
    (hP : J.P = (J' k).P) :
    Link.stpsOps (Zh jo ++ ownStps pr jo) = jo.1.1 ++ jcPreOps J' (fun _ => 23) k (jo.2, none) := by
  rw [Link.stpsOps_append, hZ, ownStps, Link.stpsOps_append, Link.stpsOps_opsStps, hA, hH, hP, hS23]
  unfold jcPreOps
  simp only [List.append_assoc]

end Shape

/-! ## 3. The bounded block window's heads on every run -/

section Run

variable (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] {L : ℕ}
variable {SrcC FP FP' : Type} {J : JParams SrcC FP} (pr : JMProf J)
variable (kB : Option Dig) (hk : Ks kB) (off : Option Dig → UInt64) (o : UInt64) (Wf : UInt64 → ℕ)
  (hW : ∀ k, 0 < Wf k) (hW64 : ∀ k, Wf k ≤ 2 ^ 64) (Zh : JOut → List Link.Stp) (sH sI eI : ℕ)

/-- **A BOUNDED BLOCK WINDOW'S HEADS ARE A PREFIX OF THE RUN CHAIN'S HEADS ON EVERY RUN**: at block `k`'s `JOut` of a
record whose decoded entries' parse operations are prefixes of the run's operations (`RunOpsJ.vOCJsF_rec`). -/
theorem headsRB_run (J' : ℕ → JParams SrcC FP') (k : ℕ) (o0 : JOut) (js : List JOut) (ops : List Op)
    (hrec : RecOK (fun i c => jcPreOps J' (fun _ => 23) i (c, none)) o0 js ops)
    (ho0 : o0.1.1.length ≠ pr.hdrLen) (hS23 : pr.S = 23) (hA : J.srcA = (J' k).srcA) (hH : J.srcH = (J' k).srcH)
    (hP : J.P = (J' k).P)
    (hWr : ∀ k, pr.hdrSq ≤ k → k < pr.cM + (2 * pr.S + 67) → Wf (UInt64.ofNat k + o) = pr.W (UInt64.ofNat k)) :
    headsRB (L := L) R Ks pr kB hk off o Wf hW hW64 Zh sH sI eI (joAt o0 js k)
      <+: runHd R Ks L kB hk (fun c => Wf (c + o)) ops := by
  classical
  unfold headsRB
  split_ifs with h
  · obtain ⟨⟨hG, hZ, hokZ, -⟩, -⟩ := h
    have hok := okR_hok pr Wf o Zh _ hG hZ hokZ (by rw [hS23]; norm_num) hWr
    rcases recOK_at hrec k with e | e
    · exact absurd (by rw [← e]; exact hG.1) ho0
    · refine heads_lp_pfx R Ks L kB hk _ ops _ hok ?_
      rw [own_ops_pre pr J' k Zh _ hZ hS23 hA hH hP]
      exact e
  · exact List.nil_prefix

end Run

/-! ## Non-vacuity -/

section NonVac

/-- `wRuns` at `M`'s runs `[1, 48, 64]` from counter `5` is `48` at `6`. -/
theorem fxW_r1 : Link.wRuns 5 [1, 48, 64] 6 = 48 := by decide

/-- **Failure fixture**: one counter later it is `1`. -/
theorem fxW_off : Link.wRuns 5 [1, 48, 64] 7 = 1 := by decide

/-- The component's non-vacuity (gate convention): `M`'s width is read at one counter only. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises c := c = 6
  honestAccepts c := Link.wRuns 5 [1, 48, 64] c = 48 ∧ Link.wRuns 5 [1, 48, 64] (c + 1) ≠ 48

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(6 : ℕ), rfl, fxW_r1, by show Link.wRuns 5 [1, 48, 64] 7 ≠ 48; rw [fxW_off]; decide⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.RunHdJ
