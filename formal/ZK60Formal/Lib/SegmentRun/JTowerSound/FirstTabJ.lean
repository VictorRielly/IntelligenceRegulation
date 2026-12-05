/-
D102 step 7, lane J7 tower soundness, record item 2 (c), Session 21 NEXT (3) closed (session 22): **J's first-rung
table IS the claim batch's terms' table at J's installed block parameters**: `firstBatch (padC (towerC (jcCoefJ U rA rH
14 Q (jcLayA kr Q) (jcLayH kr Q)) P acc) wT) θ = termWt U kr width (colJ shieldA) ts` for the terms `ts` of the
executable's accepting `claimBatch … [(0, src.a), (36, src.h)] ws` (`src` from `mapShieldClaims`), when `θ` reads the
draws `ws` (`hθ`).

* `batchCl_length` (the batch's claim list has the tower's claim count: `mapShieldClaims` maps one claim to one);
* **`firstTab_J`**: `TermTab.firstBatch_termWt` with `hC := ClaimHC.towerC_terms_J` (alignment and the balance's width
  discharged at `jPk … k`). With `FirstNext.nextVal_first` this gives `hW` at J's first rung: the W2 weights' claim
  `dotK (firstW s w ts sc eps point) y` IS `nextVal` of `binLaterRung enc e kr (firstBatch (padC (towerC ..) wT) θ) ..`
  (rewrite `nextVal_first`'s `termWt … ts` by `firstTab_J`; `nextVal_first`'s own premises are the instance's reading
  links).

Premises: the executable's acceptance (`blockSlots`, `mapShieldClaims`, `claimBatch`), the draws' reading link `hθ`,
the row bounds of J's geometry. No probability bound. Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `batchCl` of the
groups `[(0, [x]), (36, [y, z])]` has `3` claims, the group bases `0`, `36`, `36` in order; failure fixture: its first
claim is not at base `36`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JTowerSound.ClaimHC
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JTowerSound.FirstTabJ

open ZK60.Exec
open ZK60.Exec.Block
open ZK60.Exec.Block.DefW16
open ZK60.B6b (firstBatch)
open ZK60.B6b.TowerExec (TermJ WTerm BlockSrc claimBatch)
open ZK60.J.Blk (towerClaims towerC)
open ZK60.Lib.SegmentRun.JTower (padC)
open ZK60.Lib.SegmentRun.JTowerSound.FirstNext (termWt)
open ZK60.Lib.SegmentRun.JTowerSound.TermTab (batchCl firstBatch_termWt)
open ZK60.Lib.SegmentRun.JTowerSound.ClaimTab (colJ)
open ZK60.Lib.SegmentRun.JTowerSound.ClaimHC (mapM_forall₂ mapBlockClaims_ok towerC_terms_J)
open ZK60.Lib.SegmentRun.JHonest.BlockSources
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.LayJ4 (jcLayA jcLayH)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.AHJ4 (jcCoefJ)
open ZK60.Circuit (GF)

/-- **The batch's claim list has the tower's claim count** on an accepting claim map. -/
theorem batchCl_length (P : BlockParams) (acc : Acc) {src : BlockSrc}
    (hsrc : mapShieldClaims acc.claims.a acc.claims.h P.logupSumClaim = some src) :
    (batchCl [(0, src.a), (36, src.h)]).length = (towerClaims P acc).length := by
  obtain ⟨ma, mh, tss, hma, hmh, -, hsa, hsh⟩ := mapBlockClaims_ok hsrc
  have la := (mapM_forall₂ _ _ ma hma).length_eq
  have lh := (mapM_forall₂ _ _ mh hmh).length_eq
  simp [batchCl, towerClaims, hsa, hsh, la, lh]

section J

variable (tag : MTag) (ioIn ioOut : ℕ) (checkOpening : (HIn → Dig) → Cm → List Block.ZClaim → Tr → Except String Unit)
  (Rp : ZK60.RunShape.ClassifyRunPublicP ZK60.RunShape.Shield.shieldS0)
variable {K : Type} [Field K] [Algebra GF K] (U : K) (hU : U ^ 2 = algebraMap GF K 7)

include hU in
/-- **J's first-rung table is the claim batch's terms' table** at J's installed block parameters. -/
theorem firstTab_J (H : HIn → Dig) (k : ℕ) (core : Core) (t : Tr) (bga : Fp2 × Fp2 × Fp2) (rs : List SlotRec)
    (acc : Acc) (t' : Tr)
    (h : blockSlots H (ZK60.J.Run.jPk tag ioIn ioOut checkOpening Rp k) core t = .ok (bga, rs, acc, t'))
    (kr rA rH Q : ℕ) {src : BlockSrc}
    (hsrc : mapShieldClaims acc.claims.a acc.claims.h (ZK60.J.Run.jPk tag ioIn ioOut checkOpening Rp k).logupSumClaim
      = some src)
    (hrA : 2502 ≤ rA) (hrH : 2604 ≤ rH) (hkr : 76 ≤ 2 ^ kr) {wT : ℕ}
    (hn : (towerClaims (ZK60.J.Run.jPk tag ioIn ioOut checkOpening Rp k) acc).length ≤ wT) (θ : Fin wT → K)
    {kk width' : ℕ} {az : Bool} {ws : List Fp2} {tg : Fp2} {ts : List WTerm}
    (hcb : claimBatch kk width' az [(0, src.a), (36, src.h)] ws = some (tg, ts))
    (hθ : ∀ q : Fin (towerClaims (ZK60.J.Run.jPk tag ioIn ioOut checkOpening Rp k) acc).length,
      θ ⟨q.1, lt_of_lt_of_le q.2 hn⟩ = (ws.getD q.1 Fp2.zero).toK U) :
    firstBatch (padC (towerC (jcCoefJ U rA rH 14 Q (jcLayA kr Q) (jcLayH kr Q))
        (ZK60.J.Run.jPk tag ioIn ioOut checkOpening Rp k) acc) wT) θ
      = termWt U kr shieldA.width (colJ shieldA) ts :=
  firstBatch_termWt U hU kr shieldA.width (colJ shieldA) hn _ θ hcb (batchCl_length _ acc hsrc) hθ
    (towerC_terms_J tag ioIn ioOut checkOpening Rp U hU H k core t bga rs acc t' h kr rA rH Q hsrc hrA hrH hkr)

end J

/-! ## Fixtures -/

/-- The component's non-vacuity (gate convention): `batchCl` of `[(0, [x]), (36, [y, z])]` has `3` claims at bases
`0`, `36`, `36`; failure fixture: the first claim is not at base `36`. The module proves identities, no probability
bound. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := ℕ
  premises n := n = 3
  honestAccepts n := (batchCl [(0, [([], Fp2.zero)]), (36, [([], Fp2.one), ([], Fp2.zero)])]).length = n
    ∧ (batchCl [(0, [([], Fp2.zero)]), (36, [([], Fp2.one), ([], Fp2.zero)])]).map Prod.fst = [0, 36, 36]
    ∧ ((batchCl [(0, [([], Fp2.zero)]), (36, [([], Fp2.one), ([], Fp2.zero)])]).map Prod.fst).head? ≠ some 36

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := ⟨(3 : ℕ), rfl, rfl, rfl, by decide⟩

end ZK60.Lib.SegmentRun.JTowerSound.FirstTabJ
