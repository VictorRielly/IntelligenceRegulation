/-
D102 Step 7 — J8 Oracle-Computation Lifting for Retained-Frontier Expansion & Block First-Rung Decode.

Provides the exact `OC (QB L) Dig` oracle-computation counterparts of
`RetainedFrontier.expand` and `BlockFirstWire.decode`, unblocking J7's `FirstExpandOC` / `FirstOC`
without modifying any existing verification or encoding logic:

* `liftHashOC`: single-query oracle computation matching `ExecMerkle.liftH` (`liftHashOC_run`)
  within budget `1` (`liftHashOC_bounded`).
* `expandOC`: `RetainedFrontier.expandM` instantiated at `OC (QB L) Dig`, with:
  - `expandOC_run`: `(expandOC tag D root wire).run G = RetainedFrontier.expand (liftH G) tag D root wire`,
  - `expandOC_bounded`: `(expandOC tag D root wire).Bounded ((2 + D.depth) * D.count)`.
* `decodeOC`: `BlockFirstWire.decodeM` instantiated at `OC (QB L) Dig`, with:
  - `decodeOC_run`: `(decodeOC tags G aRoot hRoot bytes).run Gr = BlockFirstWire.decode (liftH Gr) tags G aRoot hRoot bytes`,
  - `decodeOC_bounded`: `(decodeOC tags G aRoot hRoot bytes).Bounded ((2 + G.a.codeLog) * G.a.checks + (2 + G.h.codeLog) * G.h.checks)`.
-/
import ZK60Formal.HidingMerkle
import ZK60Formal.Lib.SegmentRun.JHonest.BlockFirstWire

set_option autoImplicit false

namespace ZK60.Lib.SegmentRun.JHonest.RetainedFrontierOC

open ZK60 ZK60.Exec ZK60.B6b.TowerExec

/-! ## 1. Monad Structure on `OC I O` & Single-Query `liftHashOC` -/

@[instance_reducible]
private def ocMonad (I O : Type) : Monad (OC I O) where
  pure a := OC.ret a
  bind x f := OC.bind x f

/-- Oracle computation realizing one `liftH` hash evaluation: asks `(q.key, ⟨q.msg, h⟩)` when
`q.msg.length ≤ L`, otherwise returns `zeroDig` with zero queries. -/
def liftHashOC {L : ℕ} (q : HIn) : OC (QB L) Dig Dig :=
  if h : q.msg.length ≤ L then
    OC.ask (q.key, ⟨q.msg, h⟩) OC.ret
  else
    OC.ret zeroDig

/-- Running `liftHashOC q` against any bounded oracle `Gr` equals `liftH Gr q`. -/
theorem liftHashOC_run {L : ℕ} (Gr : QB L → Dig) (q : HIn) :
    (liftHashOC (L := L) q).run Gr = liftH Gr q := by
  unfold liftHashOC liftH
  split <;> rfl

/-- Every `liftHashOC q` uses at most `1` oracle query. -/
theorem liftHashOC_bounded {L : ℕ} (q : HIn) :
    (liftHashOC (L := L) q).Bounded 1 := by
  unfold liftHashOC
  split
  · intro _; trivial
  · trivial

/-! ## 2. Oracle-Computation Retained-Frontier Expansion (`expandOC`) -/

/-- Oracle-computation retained-frontier expansion over `OC (QB L) Dig`. -/
def expandOC {L : ℕ} (tag : MTag) (D : RetainedFrontier.Columns) (root : Dig)
    (wire : List UInt8) : OC (QB L) Dig (Except String (List UInt8)) :=
  @RetainedFrontier.expandM (OC (QB L) Dig) (ocMonad (QB L) Dig) (liftHashOC (L := L))
    tag D root wire

/-- Running `expandOC` against `Gr` equals `RetainedFrontier.expand (liftH Gr)` identically. -/
theorem expandOC_run {L : ℕ} (Gr : QB L → Dig) (tag : MTag) (D : RetainedFrontier.Columns)
    (root : Dig) (wire : List UInt8) :
    (expandOC (L := L) tag D root wire).run Gr =
      RetainedFrontier.expand (liftH Gr) tag D root wire := by
  unfold expandOC
  have hhom :=
    @RetainedFrontier.expandM_hom (OC (QB L) Dig) Id (ocMonad (QB L) Dig) _
      (fun oc => oc.run Gr)
      (fun _ => rfl)
      (fun x f => OC.run_bind Gr x f)
      (liftHashOC (L := L)) tag D root wire
  have hfun : (fun q => (liftHashOC (L := L) q).run Gr) = liftH Gr := by
    funext q
    exact liftHashOC_run Gr q
  rw [hhom, hfun]
  exact RetainedFrontier.expandM_id (liftH Gr) tag D root wire

/-- Exact query budget for `expandOC`: at most `(2 + D.depth) * D.count` oracle queries on every path. -/
theorem expandOC_bounded {L : ℕ} (tag : MTag) (D : RetainedFrontier.Columns)
    (root : Dig) (wire : List UInt8) :
    (expandOC (L := L) tag D root wire).Bounded ((2 + D.depth) * D.count) := by
  unfold expandOC
  exact @RetainedFrontier.expandM_bd (OC (QB L) Dig) (ocMonad (QB L) Dig)
    (fun oc n => oc.Bounded n)
    (fun _ _ => trivial)
    (fun _ _ _ _ hx hf => OC.Bounded.bind hx hf)
    (fun _ _ _ hle hx => hx.mono hle)
    (liftHashOC (L := L)) (liftHashOC_bounded (L := L)) tag D root wire

/-! ## 3. Oracle-Computation Block First-Rung Decoder (`decodeOC`) -/

/-- Query budget formula for `decodeOC`: `(2 + G.a.codeLog) * G.a.checks + (2 + G.h.codeLog) * G.h.checks`. -/
def decodeBudget (G : FirstGeo) : ℕ :=
  (2 + G.a.codeLog) * G.a.checks + (2 + G.h.codeLog) * G.h.checks

/-- Oracle-computation compact block first-rung decoder over `OC (QB L) Dig`. -/
def decodeOC {L : ℕ} (tags : Role → MTag) (G : FirstGeo) (aRoot hRoot : Dig)
    (bytes : List UInt8) : OC (QB L) Dig (Option FirstRungP) :=
  @BlockFirstWire.decodeM (OC (QB L) Dig) (ocMonad (QB L) Dig) (liftHashOC (L := L))
    tags G aRoot hRoot bytes

/-- Running `decodeOC` against `Gr` equals `BlockFirstWire.decode (liftH Gr)` identically. -/
theorem decodeOC_run {L : ℕ} (Gr : QB L → Dig) (tags : Role → MTag) (G : FirstGeo)
    (aRoot hRoot : Dig) (bytes : List UInt8) :
    (decodeOC (L := L) tags G aRoot hRoot bytes).run Gr =
      BlockFirstWire.decode (liftH Gr) tags G aRoot hRoot bytes := by
  unfold decodeOC
  have hhom :=
    @BlockFirstWire.decodeM_hom (OC (QB L) Dig) Id (ocMonad (QB L) Dig) _
      (fun oc => oc.run Gr)
      (fun _ => rfl)
      (fun x f => OC.run_bind Gr x f)
      (liftHashOC (L := L)) tags G aRoot hRoot bytes
  have hfun : (fun q => (liftHashOC (L := L) q).run Gr) = liftH Gr := by
    funext q
    exact liftHashOC_run Gr q
  rw [hhom, hfun]
  exact BlockFirstWire.decodeM_id (liftH Gr) tags G aRoot hRoot bytes

/-- Exact query budget for `decodeOC`: at most `decodeBudget G` oracle queries on every path. -/
theorem decodeOC_bounded {L : ℕ} (tags : Role → MTag) (G : FirstGeo)
    (aRoot hRoot : Dig) (bytes : List UInt8) :
    (decodeOC (L := L) tags G aRoot hRoot bytes).Bounded (decodeBudget G) := by
  unfold decodeOC decodeBudget
  exact @BlockFirstWire.decodeM_bd (OC (QB L) Dig) (ocMonad (QB L) Dig)
    (fun oc n => oc.Bounded n)
    (fun _ _ => trivial)
    (fun _ _ _ _ hx hf => OC.Bounded.bind hx hf)
    (fun _ _ _ hle hx => hx.mono hle)
    (liftHashOC (L := L)) (liftHashOC_bounded (L := L)) tags G aRoot hRoot bytes

/-! ## 4. Discriminating Negative Controls & Owned D103 Non-Vacuity Witness -/

/-- **Discriminating negative control 1**: a single in-range hash query (`msg.length ≤ L`) is NOT
`Bounded 0` (the oracle is genuinely queried), whereas an out-of-range query (`msg.length > L`)
is `Bounded 0` and evaluates to `zeroDig`. -/
theorem liftHashOC_query_controls :
    ¬ (liftHashOC (L := 64) ⟨none, []⟩).Bounded 0 ∧
      (liftHashOC (L := 0) ⟨none, [0]⟩).Bounded 0 ∧
      (∀ Gr : QB 0 → Dig, (liftHashOC (L := 0) ⟨none, [0]⟩).run Gr = zeroDig) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [liftHashOC, OC.Bounded]
  · simp [liftHashOC, OC.Bounded]
  · intro Gr
    simp [liftHashOC, OC.run]

/-- **Discriminating negative control 2**: `decodeOC` rejects malformed/empty wire bytes with
`none` and zero oracle queries. -/
theorem decodeOC_rejects_empty {L : ℕ} (tags : Role → MTag) (G : FirstGeo) (aRoot hRoot : Dig) :
    (decodeOC (L := L) tags G aRoot hRoot []).Bounded 0 ∧
      (∀ Gr : QB L → Dig, (decodeOC (L := L) tags G aRoot hRoot []).run Gr = none) := by
  have heq : decodeOC (L := L) tags G aRoot hRoot [] = OC.ret none :=
    @BlockFirstWire.decodeM_nil (OC (QB L) Dig) (ocMonad (QB L) Dig) (liftHashOC (L := L))
      tags G aRoot hRoot
  refine ⟨?_, ?_⟩
  · rw [heq]; trivial
  · intro Gr; rw [heq]; rfl

private def fxD (b : UInt8) : Dig := ⟨List.replicate 32 b, by simp⟩
private def fxOracle : QB 128 → Dig := fun q =>
  fxD (q.2.1.headD 0 * 7 + q.2.1[32]?.getD 0 * 31)
private def fxTags : Role → MTag := fun _ => .legacy
private def fxGeo : FirstGeo := ⟨⟨.a, 1, 2, 1, 1, 0⟩, ⟨.h, 1, 2, 1, 1, 0⟩, ⟨.w2, 1, 2, 1, 1, 0⟩⟩
private def fxColA : Col := ⟨[Fp.new 7], fxD 19, []⟩
private def fxColH : Col := ⟨[Fp.new 11, Fp.new 13, Fp.new 17], fxD 23, []⟩
private def fxLeaf (r : Role) (c : Col) : Dig :=
  saltLeaf (liftH fxOracle) (fxTags r) (colDigest (liftH fxOracle) (fxTags r) c.words) c.salt
private def fxRun (wrongRoot : Bool) : Option (ℕ × ℕ × List Fp) := do
  let ar := fxLeaf .a fxColA
  let hr := fxLeaf .h fxColH
  let p : FirstRungP := ⟨fxD 31, ⟨Fp2.zero, [(Fp2.one, Fp2.zero)]⟩, [⟨0, fxColA, fxColH⟩]⟩
  let bytes ← BlockFirstWire.encode (liftH fxOracle) fxTags fxGeo ar hr p
  let r ← (decodeOC (L := 128) fxTags fxGeo ar (if wrongRoot then fxD 41 else hr) bytes).run fxOracle
  let c ← r.cols.head?
  some (bytes.length, c.pos, c.h.words)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
/-- Accepting and rejecting fixture for `decodeOC` at `L = 128` (`decodeBudget fxGeo = 4`):
the compact first rung round-trips identically via `decodeOC.run fxOracle` on the matching roots
and returns `none` when `hRoot` is perturbed. -/
theorem decodeOC_roundtrip_fixture :
    fxRun false = some (192, 0, [Fp.new 11, Fp.new 13, Fp.new 17]) ∧
      fxRun true = none ∧
      decodeBudget fxGeo = 4 := by
  decide +kernel

def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Bool
  premises wrongRoot := wrongRoot = false
  honestAccepts wrongRoot :=
    fxRun wrongRoot = some (192, 0, [Fp.new 11, Fp.new 13, Fp.new 17]) ∧
      (∀ a h b, (decodeOC (L := 128) fxTags fxGeo a h b).Bounded 4)

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨false, rfl, decodeOC_roundtrip_fixture.1,
    fun a h b => decodeOC_bounded (L := 128) fxTags fxGeo a h b⟩

end ZK60.Lib.SegmentRun.JHonest.RetainedFrontierOC
