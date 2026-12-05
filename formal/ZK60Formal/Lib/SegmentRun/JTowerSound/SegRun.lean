/-
D102 step 7, lane J7 tower soundness, bridge B4 (D63, profile J `w16b6j-dev-v1`), record item 3 (a), session 10:
**segment 1 of `segsJ` (`SegJ.lean`) is the executable run**, on the nest chain from the block's start.

The executable's first-rung window up to `firstStartT`'s four absorbs is: the block transcript `Tr.newKeyed domain key`
run through `M` and the bind (`vSJ pr o.jo`, the bind's four absorbs, the `wT` draws); the anchor (a new transcript
`cA` absorbing the block state under `b6b-outer-state`, then the draw counter); the context (`cC` absorbing the anchor
state, then W3's and W4's shapes); the first rung (`cF` absorbing the context state, then its geometry and
`firstStartT`'s fold shape and roots). Each new transcript is keyed `K_open`, at counter `0`, its state before the
hand-off the `prev` digest the wrapper prover put in `o`.

* `rkH_fit`: a fitting hand-off head is its rekey item;
* **`rk_run`**: a new transcript's hand-off absorb of the chain's last digest, then absorbs, IS the chain extended by
  `rkH ++ nHeads` (its state is the chain's last digest);
* `seg1Tr` (the executable's states: block, anchor, context, first rung) and **`seg1_state`**: the state of the first
  rung's transcript after `firstStartT`'s four absorbs is the chain's last digest after segment 1, and the block part
  of the chain, read through `toTK`, is the block run's trace read through `keyE` (`runSteps_nest`).

No probability bound. Witness `nonVacuity`: `rk_run`'s premises hold for a concrete hand-off (the zero transcript keyed
`some 0`, label `[1]` accepted by `R`, no absorbs after it).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JTowerSound.SegJ

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JTower

open ZK60.Sound
open ZK60.Exec
open ZK60.B6b.TowerExec (NIt NItB nestEncB rekey_absorb)

section SegRun

variable (R : List UInt8 → Bool) (L : ℕ) (off : Option Dig → UInt64) (W : UInt64 → ℕ) (hW : ∀ k, 0 < W k)
  (hW64 : ∀ k, W k ≤ 2 ^ 64) (key0 : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
  (hL : (startMsg domain).length ≤ L) (G : QB L → Dig)

/-- A fitting hand-off head is its rekey item. -/
theorem rkH_fit (k : Option Dig) (prev : Dig) (l : List UInt8) (h : NIt.Fits R L (.rekey k prev l)) :
    rkH R L k prev l = [⟨.rekey k prev l, h⟩] := by
  unfold rkH
  exact dif_pos h

/-- **A hand-off then absorbs on the nest chain**: a new transcript `c` (key `k`, counter `0`) absorbing the chain's
last digest under the rekey label `l`, then the absorbs `ab`, ends at the chain's last digest after the hand-off head
and the absorbs' heads. -/
theorem rk_run (τ : List (NItB R L × Dig)) (c : Tr) (k : Option Dig) (hk : c.key = k) (hc : c.counter = 0)
    (l : List UInt8) (ab : List Link.Stp) (hab : AbOnly ab) (hr : NIt.Fits R L (.rekey k c.state l))
    (hfit : ∀ it ∈ opItems 0 (Link.stpsOps ab), NIt.Fits R L (.std k it)) :
    (runOps (liftH G) (c.absorb (liftH G) l ((nestEncB R key0 domain hs L hL).lastD G τ).toList)
        (Link.stpsOps ab)).state
      = (nestEncB R key0 domain hs L hL).lastD G ((nestEncB R key0 domain hs L hL).chainFrom G τ
          ((rkH R L k c.state l ++ nHeads R L k 0 ab).flatMap (stepsK R L off W hW hW64).items)) := by
  subst hk
  have h1 := rekey_absorb R key0 domain hs L hL G τ c _ rfl l hr
  rw [rkH_fit R L _ _ _ hr, List.flatMap_append, List.flatMap_singleton,
    stepsK_items_rk R L off W hW hW64 _ _ _ hr, ChainEnc.chainFrom_append]
  exact (runSteps_nest R L off W hW hW64 key0 domain hs hL G ab (c.absorb (liftH G) l _) c.key 0 _ rfl hc
    (stpOK_abOnly _ 0 ab hab) hfit h1).1

variable {SrcC FP : Type} {J : ZK60.J.Blk.JParams SrcC FP} (pr : ZK60.J.Blk.JMProf J)

/-- The block transcript after the run through `M` and the bind. -/
def blkTr (H : HIn → Dig) (P : JSegP) (o : JHd) : Tr :=
  runOps H (Tr.newKeyed H domain P.key) (Link.stpsOps (ZK60.J.Blk.vSJ pr o.jo ++ (bindAb o ++ [.sq P.wT])))

/-- The anchor's state: `cA` absorbs the block state, then the draw counter. -/
def ancTr (H : HIn → Dig) (P : JSegP) (o : JHd) (cA : Tr) : Tr :=
  runOps H (cA.absorb H (ascii "b6b-outer-state") (blkTr domain pr H P o).state.toList)
    (Link.stpsOps [.ab (ascii "b6b-outer-counter") (le64 (UInt64.ofNat P.cnt))])

/-- The context's state: `cC` absorbs the anchor state, then W3's and W4's shapes. -/
def ctxTr (H : HIn → Dig) (P : JSegP) (o : JHd) (cA cC : Tr) : Tr :=
  runOps H (cC.absorb H (ascii "b6b-tower-parent") (ancTr domain pr H P o cA).state.toList) (Link.stpsOps (ctxAb P.Gg))

/-- **The first rung's transcript after `firstStartT`'s four absorbs**: `cF` absorbs the context state, then the
geometry and the fold shape and roots. -/
def seg1Tr (H : HIn → Dig) (P : JSegP) (o : JHd) (cA cC cF : Tr) : Tr :=
  runOps H (cF.absorb H (ascii "b6b-native-rung-parent") (ctxTr domain pr H P o cA cC).state.toList)
    (Link.stpsOps (geoAb P.G ++ startAb P.G o))

/-- **Segment 1 is the executable run**: with `cA`, `cC`, `cF` keyed `K_open` at counter `0` and their states the
output's `prev` digests, the first rung's state after `firstStartT`'s four absorbs is the chain's last digest after
segment 1; and the chain's block part, read through `toTK`, is the block run's trace read through `keyE`. -/
theorem seg1_state (P : JSegP) (o : JHd) (cA cC cF : Tr)
    (hkA : cA.key = some P.kOpen) (hkC : cC.key = some P.kOpen) (hkF : cF.key = some P.kOpen)
    (h0A : cA.counter = 0) (h0C : cC.counter = 0) (h0F : cF.counter = 0)
    (hpA : cA.state = o.prevA) (hpC : cC.state = o.prevC) (hpF : cF.state = o.prevF)
    (h1ok : Link.StpOK (fun c => W (c + off P.key)) 0 (ZK60.J.Blk.vSJ pr o.jo ++ (bindAb o ++ [.sq P.wT])))
    (h1fit : ∀ it ∈ opItems 0 (Link.stpsOps (ZK60.J.Blk.vSJ pr o.jo ++ (bindAb o ++ [.sq P.wT]))),
      NIt.Fits R L (.std P.key it))
    (hrA : NIt.Fits R L (.rekey (some P.kOpen) o.prevA (ascii "b6b-outer-state")))
    (hrC : NIt.Fits R L (.rekey (some P.kOpen) o.prevC (ascii "b6b-tower-parent")))
    (hrF : NIt.Fits R L (.rekey (some P.kOpen) o.prevF (ascii "b6b-native-rung-parent")))
    (hcnt : ∀ it ∈ opItems 0 (Link.stpsOps [.ab (ascii "b6b-outer-counter") (le64 (UInt64.ofNat P.cnt))]),
      NIt.Fits R L (.std (some P.kOpen) it))
    (hctx : ∀ it ∈ opItems 0 (Link.stpsOps (ctxAb P.Gg)), NIt.Fits R L (.std (some P.kOpen) it))
    (hgeo : ∀ it ∈ opItems 0 (Link.stpsOps (geoAb P.G ++ startAb P.G o)), NIt.Fits R L (.std (some P.kOpen) it)) :
    (seg1Tr domain pr (liftH G) P o cA cC cF).state
        = (nestEncB R P.key domain hs L hL).lastD G ((nestEncB R P.key domain hs L hL).chainFrom G []
            ((seg1 R L pr P o).flatMap (stepsK R L off W hW hW64).items))
      ∧ ((nestEncB R P.key domain hs L hL).chainFrom G []
            ((nHeads R L P.key 0 (ZK60.J.Blk.vSJ pr o.jo ++ (bindAb o ++ [.sq P.wT]))).flatMap
              (stepsK R L off W hW hW64).items)).map (toTE (toTK R L off))
        = (opTrace (liftH G) (Tr.newKeyed (liftH G) domain P.key)
            (Link.stpsOps (ZK60.J.Blk.vSJ pr o.jo ++ (bindAb o ++ [.sq P.wT])))).map (keyE P.key off) := by
  set C := nestEncB R P.key domain hs L hL with hC
  set S := stepsK R L off W hW hW64 with hS
  -- the block part
  obtain ⟨hb1, hb2⟩ := runSteps_nest R L off W hW hW64 P.key domain hs hL G
    (ZK60.J.Blk.vSJ pr o.jo ++ (bindAb o ++ [.sq P.wT])) (Tr.newKeyed (liftH G) domain P.key) P.key 0 [] rfl rfl
    h1ok h1fit (newKeyed_nest R L P.key domain hs hL G)
  rw [List.length_nil, List.drop_zero] at hb2
  refine ⟨?_, hb2⟩
  set τ₁ := C.chainFrom G [] ((nHeads R L P.key 0 (ZK60.J.Blk.vSJ pr o.jo ++ (bindAb o ++ [.sq P.wT]))).flatMap
    S.items) with hτ₁
  -- the anchor
  have hA := rk_run R L off W hW hW64 P.key domain hs hL G τ₁ cA _ hkA h0A (ascii "b6b-outer-state")
    [.ab (ascii "b6b-outer-counter") (le64 (UInt64.ofNat P.cnt))] (fun s hs => ⟨_, _, List.mem_singleton.mp hs⟩)
    (by rw [hpA]; exact hrA) hcnt
  set τ₂ := C.chainFrom G τ₁ ((rkH R L (some P.kOpen) cA.state (ascii "b6b-outer-state") ++ nHeads R L (some P.kOpen) 0
    [.ab (ascii "b6b-outer-counter") (le64 (UInt64.ofNat P.cnt))]).flatMap S.items) with hτ₂
  -- the context
  have hCt := rk_run R L off W hW hW64 P.key domain hs hL G τ₂ cC _ hkC h0C (ascii "b6b-tower-parent")
    (ctxAb P.Gg) (abOnly_ctx P.Gg) (by rw [hpC]; exact hrC) hctx
  set τ₃ := C.chainFrom G τ₂ ((rkH R L (some P.kOpen) cC.state (ascii "b6b-tower-parent") ++ nHeads R L (some P.kOpen) 0
    (ctxAb P.Gg)).flatMap S.items) with hτ₃
  -- the first rung
  have hF := rk_run R L off W hW hW64 P.key domain hs hL G τ₃ cF _ hkF h0F (ascii "b6b-native-rung-parent")
    (geoAb P.G ++ startAb P.G o) (abOnly_geoStart P.G o) (by rw [hpF]; exact hrF) hgeo
  have e1 : (blkTr domain pr (liftH G) P o).state = C.lastD G τ₁ := hb1
  have e2 : (ancTr domain pr (liftH G) P o cA).state = C.lastD G τ₂ := by
    unfold ancTr
    rw [e1]
    exact hA
  have e3 : (ctxTr domain pr (liftH G) P o cA cC).state = C.lastD G τ₃ := by
    unfold ctxTr
    rw [e2]
    exact hCt
  have e4 : (seg1Tr domain pr (liftH G) P o cA cC cF).state = C.lastD G (C.chainFrom G τ₃
      ((rkH R L (some P.kOpen) cF.state (ascii "b6b-native-rung-parent") ++ nHeads R L (some P.kOpen) 0
        (geoAb P.G ++ startAb P.G o)).flatMap S.items)) := by
    unfold seg1Tr
    rw [e3]
    exact hF
  rw [e4, hτ₃, hτ₂, hτ₁, ← ChainEnc.chainFrom_append, ← ChainEnc.chainFrom_append, ← ChainEnc.chainFrom_append,
    hpA, hpC, hpF]
  unfold seg1
  simp only [List.flatMap_append, List.append_assoc]

end SegRun

end ZK60.Lib.SegmentRun.JTower

namespace ZK60.Lib.SegmentRun.JTowerSound.SegRun

open ZK60.Sound ZK60.Exec ZK60.Lib.SegmentRun.JTower
open ZK60.B6b.TowerExec (NIt)

/-- The fixture's hand-off transcript: zero state, counter `0`, keyed `some zeroDig`. -/
def nvTr : Tr := ⟨zeroDig, 0, some zeroDig⟩

/-- The component's non-vacuity (gate convention): `rk_run`'s premises HOLD for the fixture's hand-off (rekey label
`[1]`, accepted by `R := (· = [1])`, `L = 256`, no absorbs after it): the key and counter equations, the hand-off
fitting; and a hand-off whose label `R` refuses does NOT fit (so `rkH` drops it). -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := nvTr.key = some zeroDig ∧ nvTr.counter = 0
  honestAccepts _ := NIt.Fits (fun l => decide (l = [1])) 256 (.rekey (some zeroDig) nvTr.state [1])
    ∧ ¬ NIt.Fits (fun l => decide (l = [1])) 256 (.rekey (some zeroDig) nvTr.state [2])

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨(), ⟨rfl, rfl⟩, ⟨by decide, by norm_num, by norm_num⟩, fun h => absurd h.1 (by decide)⟩

end ZK60.Lib.SegmentRun.JTowerSound.SegRun
