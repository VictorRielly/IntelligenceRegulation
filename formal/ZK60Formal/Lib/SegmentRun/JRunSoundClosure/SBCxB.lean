/-
Profile J v2 (D109), lane J7b, the block facts provider (`SBKlP.BlkFactsSG`), the reader fact at the block, part 4a
(generic): **the bind rung's statement and accumulator on a keyed TRACE**, the trace twins of `BatZB.hcx_forestZ` and
`BatZB.hx_forestGZ` (the forest forms at a whole-step parse).

The block reader reads the run chain behind the block's accepted bind (`SBTrB.chainsS`) whose items are the lifted
operations themselves (no whole-step parse); its reading is the keyed trace of those operations (`SBTc.forest_trace`).
Here, for ANY reading `τ` whose first `i0J + wT` entries are the keyed trace of J's block steps, the bind's absorbs and
the `wT` draws (`hτ`):

* **`hcx_trB`**: the first rung `jfJ`'s `childX` (header window `i0J`) on `τ` reads the statement off `τ`'s first
  `i0J` entries and the draws' vector `bdTh U wT ws` of the accepting bind draws `ws` (`hws`), when the steps are
  whole under the rounds' widths at a whole-step parse `Z` of J's block steps (`hZ`, `h1ok`; the unit-step form fails
  at the shared rule for blocks `k ≥ 1`, FINDING J7-24, so the parse is a parameter as in `BatZB.hcx_forestZ`);
* **`hx_trB`**: the positional claims reader on `τ`'s first `i0J` entries returns the accumulator of a generic
  acceptance `JAccWG` (`BatW2G.clJC_runC` on the prefix `rdJ`, `ClaimsRd.rdJ_prefix`).

Premises: `hτ`, `hZ`, `h1ok`, `hws`, `hWa` (facts of the verifier's deterministic run; at S they are the record's
operations, the shared rule's whole-step parse and the block's acceptance). None carries a conclusion. No probability
bound; the constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `BatZB`'s.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatZB
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SBCxB

open ZK60.Sound
open ZK60.Exec
open ZK60.Exec.Block
open ZK60.B6b.TowerExec (Shp drawFields FirstBlock)
open ZK60.Lib.SegmentRun.JTower
open ZK60.Lib.SegmentRun.JTowerSound.FirstJ
open ZK60.Lib.SegmentRun.JTowerSound.BatChainJ (bdTh)
open ZK60.Lib.SegmentRun.JTowerSound.BindRdJ (cRd_sqOnly childX_of chal_bdTh)
open ZK60.Circuit (GF gP)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBVer (LaterCh JAccWG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatW2G (clJC_runC jAccC_of_WG)

section Tr

variable {L : ℕ} (off : Option Dig → UInt64) (W : UInt64 → ℕ) (domain : List UInt8) (G : QB L → Dig)
variable {SrcC FP : Type} {Jp : ZK60.J.Blk.JParams SrcC FP} (pr : ZK60.J.Blk.JMProf Jp) (P : JSegP) (o : JHd)
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
variable (hn : 0 < P.G.a.width) (hnQ : P.G.a.checks ≤ idxCnt P.G.a.checks P.G.a.checks * 4) (mw e kr B : ℕ)
  (kk : Option Dig) (xOf : List (TItem × Dig) → SxJ) (a₂ : ℕ)

/-- **The child statement on a keyed trace** (module header). -/
theorem hcx_trB (τ : List (TItem × Dig))
    (hτ : τ.take (i0J pr o + P.wT) = (opTrace (liftH G) (Tr.newKeyed (liftH G) domain P.key)
      (Link.stpsOps (ZK60.J.Blk.vSJ pr o.jo ++ (bindAb o ++ [.sq P.wT])))).map (keyE P.key off))
    (Z : List Link.Stp) (hZ : Link.stpsOps Z = Link.stpsOps (ZK60.J.Blk.vSJ pr o.jo))
    (h1ok : Link.StpOK (fun c => W (c + off P.key)) 0 (Z ++ (bindAb o ++ [.sq P.wT])))
    (datB : List (QB L × Dig) → SxJ →
      ZK60.B6b.BindData K (Fin (2 ^ P.G.a.codeLog)) (Fin (P.G.a.width + P.G.a.pads)) (Fin P.wT) kr)
    (uB : List (QB L × Dig) → SxJ → Fin (2 ^ P.G.a.codeLog) → K) (gYP : List (QB L × Dig) → List UInt8 → ℕ → K)
    (ws : List Fp2) (tb : Tr)
    (hws : drawFields (liftH G) (runOps (liftH G) (Tr.newKeyed (liftH G) domain P.key)
      (Link.stpsOps (ZK60.J.Blk.vSJ pr o.jo ++ bindAb o))) P.wT P.zB = some (ws, tb)) :
    (jfJ U hbij P.G.a hn hnQ mw e kr B P.wT W (i0J pr o) a₂ kk xOf datB uB gYP).childX τ
      = some (xOf (τ.take (i0J pr o)), bdTh U P.wT ws) := by
  set T1 := runOps (liftH G) (Tr.newKeyed (liftH G) domain P.key)
    (Link.stpsOps (ZK60.J.Blk.vSJ pr o.jo ++ bindAb o)) with hT1
  set ds := (opTrace (liftH G) T1 (List.replicate P.wT Op.squeeze)).map Prod.snd with hds
  have eA : Z ++ (bindAb o ++ [.sq P.wT]) = (Z ++ bindAb o) ++ [.sq P.wT] := (List.append_assoc _ _ _).symm
  have h1ok' := h1ok
  rw [eA] at h1ok'
  obtain ⟨hWw, hw0, -⟩ := stpOK_right _ 0 _ _ h1ok'
  have hsq : Link.stpsSq (Z ++ bindAb o) = Link.stpsSq (ZK60.J.Blk.vSJ pr o.jo ++ bindAb o) := by
    rw [← Link.sqN_stpsOps, ← Link.sqN_stpsOps, BatZB.opsZ_app pr o.jo Z (bindAb o) hZ]
  have hc1 : T1.counter = 0 + UInt64.ofNat (Link.stpsSq (ZK60.J.Blk.vSJ pr o.jo ++ bindAb o)) := by
    rw [hT1, runOps_counter]
    exact Link.opsCtr_stpsOps 0 _
  have hWT : W (T1.counter + off P.key) = P.wT := by
    rw [hc1, ← hsq]
    exact hWw
  have hpre := hτ
  rw [ops_bind_split, Block.opTrace_append, List.map_append] at hpre
  have hA : ((opTrace (liftH G) (Tr.newKeyed (liftH G) domain P.key)
      (Link.stpsOps (ZK60.J.Blk.vSJ pr o.jo ++ bindAb o))).map (keyE P.key off)).length = i0J pr o := by
    rw [List.length_map, Block.opTrace_length, len_ops_bind1]
  have hdrop : τ.drop (i0J pr o)
      = (opTrace (liftH G) T1 (List.replicate P.wT Op.squeeze)).map (keyE P.key off) ++ τ.drop (i0J pr o + P.wT) := by
    conv_lhs => rw [← List.take_append_drop (i0J pr o + P.wT) τ, hpre, List.append_assoc, List.drop_left' hA]
  have ht1 : tRem W (τ.take (i0J pr o)) = some 0 := by
    rw [show τ.take (i0J pr o) = (τ.take (i0J pr o + P.wT)).take (i0J pr o) by
      rw [List.take_take, Nat.min_eq_left (by omega)], hpre, List.take_left' hA]
    have h := ZK60.Lib.SegmentRun.JTowerSound.LaterRd.tRem_keyed (liftH G) W P.key off []
      (Tr.newKeyed (liftH G) domain P.key) (Z ++ bindAb o) rfl (stpOK_left _ 0 _ _ h1ok')
    rw [BatZB.opsZ_app pr o.jo Z (bindAb o) hZ] at h
    rwa [List.nil_append] at h
  have hcrd : cRd (jfJ U hbij P.G.a hn hnQ mw e kr B P.wT W (i0J pr o) a₂ kk xOf datB uB gYP).R₁ W
      (τ.drop (i0J pr o)) = some ([([], ds)], none, []) := by
    rw [hdrop]
    exact cRd_sqOnly (liftH G) _ W P.key off T1 P.wT _ rfl rfl rfl hw0 hWT
  have hcx := childX_of (jfJ U hbij P.G.a hn hnQ mw e kr B P.wT W (i0J pr o) a₂ kk xOf datB uB gYP) τ ds ht1 hcrd
  refine hcx.trans ?_
  have hd := drawFields_trace (liftH G) P.wT T1 P.zB
  rw [hws, Option.map_some] at hd
  have hlen : ds.length = P.wT := by
    rw [hds, List.length_map, Block.opTrace_length, List.length_replicate]
  show some (xOf (τ.take (i0J pr o)),
      chalRows gP (Equiv.ofBijective _ hbij) (Equiv.refl (Fin P.wT)) (vecOf dg0 P.wT (ds.map halves))) = _
  rw [chal_bdTh U hbij P.zB P.wT ds ws hlen hd.symm]

/-- **The accumulator on a keyed trace** (module header). -/
theorem hx_trB (LC : (HIn → Dig) → LaterCh) (k hdrLen : ℕ) (f : SrcC → FirstBlock FP) (bga : Fp2 × Fp2 × Fp2)
    (rs : List SlotRec) (acc : Acc) (hWa : JAccWG LC P.key domain { Jp with first := f } k hdrLen G o.jo bga rs acc)
    (labA' labH' : List UInt8) (τ : List (TItem × Dig))
    (hτ : τ.take (i0J pr o + P.wT) = (opTrace (liftH G) (Tr.newKeyed (liftH G) domain P.key)
      (Link.stpsOps (ZK60.J.Blk.vSJ pr o.jo ++ (bindAb o ++ [.sq P.wT])))).map (keyE P.key off)) :
    (xOfJP P.key labA' labH' hdrLen (hdrLen + 10) (clJC (L := L) pr P.key domain off hdrLen)
      (τ.take (i0J pr o))).2.2 = acc := by
  have h1 := rdJ_prefix pr P.key domain off G o.jo (bindAb o ++ [.sq P.wT])
  rw [← hτ] at h1
  have h2 : rdJ pr P.key domain off G o.jo <+: τ := h1.trans (List.take_prefix _ _)
  have hp : rdJ pr P.key domain off G o.jo <+: τ.take (i0J pr o) := by
    refine prefix_take_of_le _ _ _ h2 ?_
    rw [rdJ, List.length_map, opTrace_length]
    unfold i0J
    omega
  exact clJC_runC pr P.key domain off hdrLen _ G o.jo bga rs acc
    (jAccC_of_WG LC P.key domain Jp f k hdrLen G o.jo bga rs acc hWa) hp

end Tr

/-! ## Non-vacuity -/

/-- `BatZB`'s (module header). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := BatZB.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := BatZB.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.SBCxB
