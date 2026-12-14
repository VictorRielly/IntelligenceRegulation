/- Oracle-free bad sets and bounded opening-site challenge selectors. -/
import ZK60Formal.Lib.SegmentRun.JHonest.AstOpenS

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 200000
set_option maxRecDepth 512

namespace ZK60.Lib.SegmentRun.JHonest.AstOpenSelect

open ZK60 ZK60.Exec ZK60.Circuit
open ZK60.ProtocolClassify (shdP_U shdP_K)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.AstOpenPhase (Phase)
open ZK60.Lib.SegmentRun.JHonest.AstOpenS (lineStep proxStep)
open ZK60.Lib.SegmentRun.JHonest.NativeWiring (NativeSample)
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28Base (drawTrAt lineBadExtractor)
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28Fresh (badDigs)
open ZK60.Lib.SegmentRun.JHonest.SiteTailJ (pairE)

noncomputable def lineSet (y : ℕ × ℕ) (draws : List Fp2) : Finset Dig :=
  badDigs (ZK60.HonestOpen.lineBad shdP_U (draws.getD (y.1 + y.2) Fp2.zero))

noncomputable def zeroSet (_ : ℕ × ℕ) (_ : List Fp2) : Finset Dig := badDigs ({0} : Finset shdP_K)

noncomputable def tailPair (H : HIn → Dig) (r : Option (Tr × ℕ × ℕ))
    (step : (ℕ × ℕ) → Option ℕ) (g : (ℕ × ℕ) → List Fp2 → Finset Dig) : Option (Tr × Finset Dig) :=
  r.bind fun a => (step a.2).map fun j => (drawTrAt H a.1 j, g a.2 (a.1.challengeFp2Vec H j).1)

noncomputable def linePair (H : HIn → Dig) (r : Option (Tr × ℕ × ℕ)) : Option (Tr × Finset Dig) :=
  r.map fun a => (drawTrAt H a.1 (a.2.1 + a.2.2 + 1),
    badDigs (ZK60.HonestOpen.lineBad shdP_U (ZK60.HonestOpen.drawAt H a.1 (a.2.1 + a.2.2))))

theorem tailPair_line (H : HIn → Dig) (r : Option (Tr × ℕ × ℕ))
    (hb : ∀ t y, r = some (t, y) → y.1 + y.2 + 1 ≤ 115) :
    tailPair H r lineStep lineSet = linePair H r := by
  cases r with
  | none => rfl
  | some a =>
    have h := hb a.1 a.2 rfl
    unfold tailPair linePair
    dsimp only [Option.bind_some, Option.map_some]
    unfold lineStep lineSet
    rw [ite_eq_left h]
    dsimp only [Option.map_some]
    rw [ZK60.HonestOpen.chalVec_getD_drawAt H _ _ _ (by omega)]

theorem pairE_line (f : NativeSample → Option (Tr × Fp2)) (s : NativeSample) :
    pairE (lineBadExtractor f) s = (f s).map fun a => (a.1, badDigs (ZK60.HonestOpen.lineBad shdP_U a.2)) := by
  unfold pairE lineBadExtractor
  dsimp only
  cases f s <;> rfl

def linePhase (idx : ℕ) : Phase := if idx = 0 then .a else if idx = 1 then .h else .ep

def zeroPhase (out : Bool) (j : ℕ) : Phase :=
  if out then (if j ≤ 12000 then .a else .h)
  else if j ≤ 16384 then .a else if j ≤ 32769 then .h else .ep

def zeroStep (out : Bool) (j : ℕ) (y : ℕ × ℕ) : Option ℕ :=
  if out then
    if j < 12000 then (if j < y.1 then some j else none)
    else if j = 12000 then proxStep y
    else if j < 24001 then (if j - 12001 < y.1 then some (j - 12001) else none)
    else if j = 24001 then proxStep y else none
  else
    if j < 16384 then (if j < y.1 then some j else none)
    else if j = 16384 then proxStep y
    else if j < 32769 then (if j - 16385 < y.1 then some (j - 16385) else none)
    else if j = 32769 then proxStep y
    else if j = 32770 then some 0
    else if j = 32771 then some 4 else none

theorem zeroStep_le (out : Bool) (j : ℕ) (y : ℕ × ℕ) (i : ℕ) (h : zeroStep out j y = some i) : i ≤ 32771 := by
  unfold zeroStep at h
  split at h
  all_goals
    split at h
    · split at h
      · have he := Option.some.inj h; omega
      · cases h
    · split at h
      · have := AstOpenS.proxStep_le y i h; omega
      · split at h
        · split at h
          · have he := Option.some.inj h; omega
          · cases h
        · split at h
          · have := AstOpenS.proxStep_le y i h; omega
          · repeat first | split at h | (have he := Option.some.inj h; omega) | contradiction

open ZK60.Lib (NonVacuitySpec NonVacuityWitness)

def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := ℕ × ℕ
  premises y := y = (8, 39)
  honestAccepts y := zeroStep false 16384 y = some 47 ∧ zeroStep false 7 y = some 7 ∧
    zeroStep false 8 y = none ∧ zeroStep true 24002 y = none

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := ⟨(8, 39), rfl, rfl, rfl, rfl, rfl⟩

end ZK60.Lib.SegmentRun.JHonest.AstOpenSelect
