/-
D102 step 7, lane J7 tower soundness, bridge B4 fifth piece (D63, profile J `w16b6j-dev-v1`): **J's block run up to
the end of `M`, on the nested chain**.

`JBlockM.lean` reads J's verifier up to `M`'s end as a list of steps `vSJ pr o` (the prover's header, J's sixteen root
operations, the slots as single steps, `M`'s three runs) on the block's own transcript `Tr.newKeyed domain key`, with
`M`'s step rule `pr.W` (`stpOK_vSJ`). Here that run is put on the NESTED chain `nestEncB R key domain` from its start,
read through `toTK` with an offset `off key` and widths `W` agreeing with `pr.W` at the offset counters:

* **`newKeyed_nest`**: the block's start transcript is the nest chain's start digest;
* **`blockRun_nest`**: any run of steps of the block's transcript from its start, hashed as the expanded heads
  `nHeads key 0 ss`, IS the executable run: its state is the chain's last digest and `cChain` is `opTrace` read
  through `keyE` (`runSteps_nest` at the empty chain);
* **`vSJ_nest`**: the same for `vSJ pr o` under `pr.W`'s parse (`hW'`: `W (c + off key) = pr.W c`).

**Not here.** The bind's absorbs and draws, the hand-offs, the first rung's rounds (they continue this chain; their
widths are the session-5 finding (iv) of the lane record), the adaptive prover's `nxt` for J.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JTowerSound.Adapt
import ZK60Formal.JBlockM

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JTower

open ZK60.Sound
open ZK60.Exec
open ZK60.B6b.TowerExec (NIt NItB nestEncB)

section Pre

variable (R : List UInt8 → Bool) (L : ℕ) (off : Option Dig → UInt64) (key : Option Dig) (domain : List UInt8)
  (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L) (G : QB L → Dig)

/-- **The block's start transcript is the nest chain's start digest.** -/
theorem newKeyed_nest :
    (Tr.newKeyed (liftH G) domain key).state = (nestEncB R key domain hs L hL).lastD G [] :=
  liftH_eq G key (startMsg domain) hL

/-- **A run of steps of the block's transcript from its start IS the nest chain of its expanded heads**: the state
after the run is the chain's last digest, and `cChain` is the executable trace read through `keyE`. -/
theorem blockRun_nest (W : UInt64 → ℕ) (hW : ∀ k, 0 < W k) (hW64 : ∀ k, W k ≤ 2 ^ 64) (ss : List Link.Stp)
    (hok : Link.StpOK (fun c => W (c + off key)) 0 ss)
    (hfit : ∀ it ∈ opItems 0 (Link.stpsOps ss), NIt.Fits R L (.std key it)) :
    (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) (Link.stpsOps ss)).state
        = (nestEncB R key domain hs L hL).lastD G ((nestEncB R key domain hs L hL).chainFrom G []
            ((nHeads R L key 0 ss).flatMap (stepsK R L off W hW hW64).items))
      ∧ cChain (nestEncB R key domain hs L hL) (toTK R L off) (stepsK R L off W hW hW64) G (nHeads R L key 0 ss)
        = (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (Link.stpsOps ss)).map (keyE key off) := by
  obtain ⟨h1, h2⟩ := runSteps_nest R L off W hW hW64 key domain hs hL G ss (Tr.newKeyed (liftH G) domain key) key 0
    [] rfl rfl hok hfit (newKeyed_nest R L key domain hs hL G)
  refine ⟨h1, ?_⟩
  rw [List.length_nil, List.drop_zero] at h2
  exact h2

/-- **J's run up to `M`'s end on the nest chain** (`JBlockM.lean`'s `vSJ`), under widths that read `M`'s step rule at
the offset counters. -/
theorem vSJ_nest {SrcC FP : Type} {J : ZK60.J.Blk.JParams SrcC FP} (pr : ZK60.J.Blk.JMProf J) (o : ZK60.J.Blk.JOut)
    (W : UInt64 → ℕ) (hW : ∀ k, 0 < W k) (hW64 : ∀ k, W k ≤ 2 ^ 64) (hW' : ∀ c, W (c + off key) = pr.W c)
    (hok : Link.StpOK pr.W 0 (ZK60.J.Blk.vSJ pr o))
    (hfit : ∀ it ∈ opItems 0 (Link.stpsOps (ZK60.J.Blk.vSJ pr o)), NIt.Fits R L (.std key it)) :
    cChain (nestEncB R key domain hs L hL) (toTK R L off) (stepsK R L off W hW hW64) G
        (nHeads R L key 0 (ZK60.J.Blk.vSJ pr o))
      = (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (Link.stpsOps (ZK60.J.Blk.vSJ pr o))).map
          (keyE key off) := by
  have e : (fun c => W (c + off key)) = pr.W := funext hW'
  exact (blockRun_nest R L off key domain hs hL G W hW hW64 _ (by rw [e]; exact hok) hfit).2

end Pre

end ZK60.Lib.SegmentRun.JTower

namespace ZK60.Lib.SegmentRun.JTowerSound.NestPre

open ZK60.Exec ZK60.Lib.SegmentRun.JTower

/-- The component's non-vacuity (gate convention): the premises of `blockRun_nest` (the run's widths at the offset
counters, every item of the run fitting under the key) HOLD for the concrete run of `NestOps`' fixture (an absorb,
then a challenge of two squeezes, key `some nvDig`, offset `2^40`), whose three operations are the absorb and two
squeezes. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := Link.StpOK (fun c => NestOps.nvW (c + FirstNest.nvOff (some FirstNest.nvDig))) 0 NestOps.nvSs
    ∧ ∀ it ∈ opItems 0 (Link.stpsOps NestOps.nvSs),
      ZK60.B6b.TowerExec.NIt.Fits (fun _ => false) 64 (.std (some FirstNest.nvDig) it)
  honestAccepts _ := Link.stpsOps NestOps.nvSs = [.absorb [1] [2], .squeeze, .squeeze]

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  refine ⟨(), ⟨⟨by decide, by norm_num, trivial⟩, fun it hit => ?_⟩, rfl⟩
  simp only [NestOps.nvSs, Link.stpsOps, List.flatMap_cons, List.flatMap_nil, Link.Stp.ops, List.replicate,
    List.cons_append, List.nil_append, List.append_nil, ZK60.Exec.opItems, List.mem_cons, List.mem_nil_iff, or_false] at hit
  rcases hit with rfl | rfl | rfl
  · exact ⟨⟨by norm_num, by norm_num⟩, by simp [TItem.len], fun h => absurd h.1 (by decide)⟩
  · exact ⟨trivial, by simp [TItem.len], fun h => h⟩
  · exact ⟨trivial, by simp [TItem.len], fun h => h⟩

end ZK60.Lib.SegmentRun.JTowerSound.NestPre
