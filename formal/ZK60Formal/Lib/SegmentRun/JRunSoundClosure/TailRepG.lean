/-
D102 step 7, J7 closure, item 2 (the coordinator's note on `TailRep.tailPos_first`'s listing): **the guarded twin of
`tailPos_first`**. The first-rung replay `jcFirstReplayOC` refuses with NO query when its guards fail: g1 (`a ≠ [] ∧
h ≠ [] ∧ auditOk`), g2 (`rounds = G.k`), g3 (`0 < checks ≤ pads ≤ width`), g4 (`canon maskSum`). The replay
listing `rep` may then list the tower chain `(cT, hdsT)` ONLY when the guards pass (a chain listed on a refused replay
would have none of its queries logged, against `ChgJ`'s `hrep`). Here:

* `FirstGd G src p` (the four guards, in the replay's order; decidable);
* **`jcFirstReplayOC_casesG`**: the first replay refuses with no query, or ALL FOUR guards pass, the claim batch is
  accepted and the replay starts the first-opening transcript and continues as `TailRep.jcFirstBodyOC`;
* **`tailPos_firstG`**: `TermPos.TailPos` at `BridgeH.First.jcFirstOC` (any expansion) with the listing `hlist`
  required only when the guards pass (strictly weaker than `tailPos_first`'s `hlist`: `hlistG_of_hlist`).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the fixture geometry `fxG` (each shape one row, width, pad and check),
source `fxSrc` (one A and one H claim, audit passed) and rung `fxRg` (one fold round, zero mask sum) pass all four
guards (`fxGd`); failure fixture: the empty source `fxSrc0` fails g1 (`fxGd0_not`) and there the first replay asks
NOTHING (`fxReplay0`: it is `.ret none` at every argument), so no tower chain may be listed there.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.TailRep

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.TailRepG

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.B6b.TowerExec ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ
open ZK60.Lib.SegmentRun.JRunSoundClosure.VPos
open ZK60.Lib.SegmentRun.JRunSoundClosure.Replay (jcNewOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermPrim
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermReplay
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermRung
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermBase
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Base
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.First
open ZK60.Lib.SegmentRun.JRunSoundClosure.TailKs
open ZK60.Lib.SegmentRun.JRunSoundClosure.TailRep
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermPos (ocBind_assoc posOK_bind0 jcTowerTailOC TailPos)
open ZK60.HonestShield (KeySep)

/-! ## 1. The guards -/

/-- **The first replay's four guards** g1..g4, in `jcFirstReplayOC`'s order (the claim batch sits between g1 and
g2). -/
def FirstGd (G : FirstGeo) (src : BlockSrc) (p : FirstRungP) : Prop :=
  (src.a ≠ [] ∧ src.h ≠ [] ∧ src.auditOk = true) ∧ p.fold.rounds.length = G.k
    ∧ (0 < G.a.checks ∧ G.a.checks ≤ G.a.pads ∧ G.a.pads ≤ G.a.width) ∧ canon p.fold.maskSum = true

instance (G : FirstGeo) (src : BlockSrc) (p : FirstRungP) : Decidable (FirstGd G src p) := by
  unfold FirstGd
  exact inferInstance

section First

variable {L : ℕ}

/-- **The first-rung replay refuses with no query, or ALL FOUR guards pass, the claim batch is accepted, and it starts
the first-opening transcript and continues as `jcFirstBodyOC`.** -/
theorem jcFirstReplayOC_casesG (tags : Role → MTag) (G : FirstGeo) (kOpen : Dig) (nttLog : ℕ) (allowZero : Bool)
    (src : BlockSrc) (parent : Dig) (ws : List Fp2) (aRoot hRoot : Dig) (p : FirstRungP) :
    jcFirstReplayOC (L := L) tags G kOpen nttLog allowZero src parent ws aRoot hRoot p = .ret none
    ∨ FirstGd G src p ∧ ∃ tgt ts, claimBatch G.k G.a.width allowZero [(0, src.a), (G.a.rows, src.h)] ws = some (tgt, ts)
      ∧ jcFirstReplayOC (L := L) tags G kOpen nttLog allowZero src parent ws aRoot hRoot p
        = (jcNewOC (ascii firstOpeningProfile) (some kOpen)).bind
          (jcFirstBodyOC tags G nttLog allowZero tgt ts parent aRoot hRoot p) := by
  unfold jcFirstReplayOC
  by_cases g1 : src.a ≠ [] ∧ src.h ≠ [] ∧ src.auditOk = true
  swap
  · exact Or.inl (jcOGuard_neg _ g1 _)
  rw [jcOGuard_pos _ g1]
  rcases hcb : claimBatch G.k G.a.width allowZero [(0, src.a), (G.a.rows, src.h)] ws with _ | ⟨tgt, ts⟩
  · exact Or.inl rfl
  · dsimp only
    by_cases g2 : p.fold.rounds.length = G.k
    swap
    · exact Or.inl (jcOGuard_neg _ g2 _)
    rw [jcOGuard_pos _ g2]
    by_cases g3 : 0 < G.a.checks ∧ G.a.checks ≤ G.a.pads ∧ G.a.pads ≤ G.a.width
    swap
    · exact Or.inl (jcOGuard_neg _ g3 _)
    rw [jcOGuard_pos _ g3]
    by_cases g4 : canon p.fold.maskSum = true
    swap
    · exact Or.inl (jcOGuard_neg _ g4 _)
    rw [jcOGuard_pos _ g4]
    refine Or.inr ⟨⟨g1, g2, g3, g4⟩, tgt, ts, rfl, ?_⟩
    rw [jcFirstT0OC, ocBind_assoc]
    rfl

end First

/-! ## 2. `TailPos` at J's first rung, the listing required only when the guards pass -/

section Tail

variable {L : ℕ} {R : List UInt8 → Bool} {Ks : Option Dig → Prop} [DecidablePred Ks] {ι : Type}
  {st : ι → QB L} {hinj : Function.Injective st} {hst : ∀ c, decodeLink (st c).2.1 = none}

/-- **The guarded listing**: at every decoded wire, accepted bind, wire whose first rung passes the four guards and
accepted claim batch, a listed chain of `cT` whose items begin with the ASKED tower operations' items. -/
def HListG (S : Steps (ItF R Ks L)) (H : QB L → Dig) (rep : List (ι × List (ItF R Ks L)))
    (tags : Role → MTag) (cfg : BlockCfg) (G : FirstGeo) (kO : Dig) (nttLogF : ℕ) (azF : Bool) (E : FirstExpandOC L)
    (sc : BlockSrc × List Fp2 × List Fp2) (fr : Core × Option (List UInt8)) (tM : Tr) (cT : ι) : Prop :=
  ∀ d r, decodeTower cfg.later
      (((jcFirstOC (L := L) tags G kO nttLogF azF E).fH (liftH H) sc.1).decode fr.1.aRoot fr.1.hRoot)
      (fr.2.getD []) = some d →
    bindBlock (liftH H) cfg.kOpen tM fr.1.aRoot fr.1.hRoot sc.2.1 sc.2.2 cfg.allowZero = some r →
    FirstGd G sc.1 d.1 →
    ∀ tgt ts, claimBatch G.k G.a.width azF [(0, sc.1.a), (G.a.rows, sc.1.h)] r.2.2 = some (tgt, ts) →
    ∃ hdsT, (cT, hdsT) ∈ rep ∧
      (ZK60.Exec.opItems 0 (askOps Ks H
        (jcTowerBodyOC (L := L) tags G nttLogF azF tgt ts (context (liftH H) cfg.kOpen cfg.later r.2.1) fr.1.aRoot
          fr.1.hRoot d.1 cfg.nttLog cfg.later d.2 ((jcNewOC (L := L) (ascii firstOpeningProfile) (some kO)).run H))
        ((jcNewOC (L := L) (ascii firstOpeningProfile) (some kO)).run H)
        (towerOps H tags G nttLogF azF tgt ts (context (liftH H) cfg.kOpen cfg.later r.2.1) fr.1.aRoot fr.1.hRoot
          d.1 cfg.nttLog cfg.later d.2 ((jcNewOC (L := L) (ascii firstOpeningProfile) (some kO)).run H)))).map
        (NIt.std (some kO)) <+: (hdsT.flatMap S.items).map (fun x => x.1.1)

/-- **`TermPos.TailPos` at J's first rung from the GUARDED listing** (`tailPos_first` with `hlist` asked only where
the first replay passes g1..g4 and asks its start). -/
theorem tailPos_firstG (S : Steps (ItF R Ks L)) (H : QB L → Dig) (rep : List (ι × List (ItF R Ks L)))
    (tags : Role → MTag) (cfg : BlockCfg) (G : FirstGeo) (kO : Dig) (nttLogF : ℕ) (azF : Bool) (E : FirstExpandOC L)
    (sc : BlockSrc × List Fp2 × List Fp2) (fr : Core × Option (List UInt8)) (tM : Tr)
    (hKs : Ks (some kO)) (hsep : ∀ r k, Ks k → KeySep (tags r) k) (cT : ι)
    (hLT : (startMsg (ascii firstOpeningProfile)).length ≤ L)
    (hcst : st cT = (some kO, ⟨startMsg (ascii firstOpeningProfile), hLT⟩))
    (hlist : HListG S H rep tags cfg G kO nttLogF azF E sc fr tM cT) :
    TailPos (hinj := hinj) (hst := hst) S H rep tags cfg (jcFirstOC (L := L) tags G kO nttLogF azF E) sc fr tM := by
  intro d r hd hbr
  dsimp only [jcTowerTailOC, jcFirstOC]
  rcases jcFirstReplayOC_casesG (L := L) tags G kO nttLogF azF sc.1 (context (liftH H) cfg.kOpen cfg.later r.2.1)
    r.2.2 fr.1.aRoot fr.1.hRoot d.1 with h0 | ⟨hgd, tgt, ts, hcb, heq⟩
  · rw [h0]
    exact posOK_nil _ S H rep ∅ []
  rw [heq, jcOBind_bind]
  obtain ⟨hdsT, hmem, hpfx⟩ := hlist d r hd hbr hgd tgt ts hcb
  obtain ⟨n1, n2, n3, n4, n5⟩ := jcNewOC_posOK (hinj := hinj) (hst := hst) S H rep cT hdsT _ _ hLT hcst []
  refine posOK_bind0 _ S H _ _ n1 ?_
  have hK : Ks ((jcNewOC (L := L) (ascii firstOpeningProfile) (some kO)).run H).key := by
    rw [n2]
    exact hKs
  refine posOK_ask S H rep cT hdsT hmem (some kO)
    (repPK_tower Ks H tags G nttLogF azF tgt ts _ fr.1.aRoot fr.1.hRoot d.1 cfg.nttLog cfg.later d.2 _ hK hsep).pfx
    0 _ n2 n4 ?_ n5
  rw [n3]
  exact hpfx

/-- The guarded listing is implied by the unguarded one (`tailPos_first`'s `hlist`). -/
theorem hlistG_of_hlist (S : Steps (ItF R Ks L)) (H : QB L → Dig) (rep : List (ι × List (ItF R Ks L)))
    (tags : Role → MTag) (cfg : BlockCfg) (G : FirstGeo) (kO : Dig) (nttLogF : ℕ) (azF : Bool) (E : FirstExpandOC L)
    (sc : BlockSrc × List Fp2 × List Fp2) (fr : Core × Option (List UInt8)) (tM : Tr) (cT : ι)
    (hlist : ∀ d r, decodeTower cfg.later
        (((jcFirstOC (L := L) tags G kO nttLogF azF E).fH (liftH H) sc.1).decode fr.1.aRoot fr.1.hRoot)
        (fr.2.getD []) = some d →
      bindBlock (liftH H) cfg.kOpen tM fr.1.aRoot fr.1.hRoot sc.2.1 sc.2.2 cfg.allowZero = some r →
      ∀ tgt ts, claimBatch G.k G.a.width azF [(0, sc.1.a), (G.a.rows, sc.1.h)] r.2.2 = some (tgt, ts) →
      ∃ hdsT, (cT, hdsT) ∈ rep ∧
        (ZK60.Exec.opItems 0 (askOps Ks H
          (jcTowerBodyOC (L := L) tags G nttLogF azF tgt ts (context (liftH H) cfg.kOpen cfg.later r.2.1) fr.1.aRoot
            fr.1.hRoot d.1 cfg.nttLog cfg.later d.2 ((jcNewOC (L := L) (ascii firstOpeningProfile) (some kO)).run H))
          ((jcNewOC (L := L) (ascii firstOpeningProfile) (some kO)).run H)
          (towerOps H tags G nttLogF azF tgt ts (context (liftH H) cfg.kOpen cfg.later r.2.1) fr.1.aRoot fr.1.hRoot
            d.1 cfg.nttLog cfg.later d.2 ((jcNewOC (L := L) (ascii firstOpeningProfile) (some kO)).run H)))).map
          (NIt.std (some kO)) <+: (hdsT.flatMap S.items).map (fun x => x.1.1)) :
    HListG S H rep tags cfg G kO nttLogF azF E sc fr tM cT :=
  fun d r hd hbr _ tgt ts hcb => hlist d r hd hbr tgt ts hcb

end Tail

/-! ## Non-vacuity -/

section NonVac

/-- A one-row, one-column shape with one pad and one check. -/
def fxShp : Shp := ⟨.a, 1, 1, 1, 1, 0⟩

/-- The fixture geometry (`k = rowVars 2 = 1`). -/
def fxG : FirstGeo := ⟨fxShp, fxShp, fxShp⟩

/-- One A and one H claim, audit passed. -/
def fxSrc : BlockSrc := ⟨[([], Fp2.zero)], [([], Fp2.zero)], true⟩

/-- The empty source (fails g1). -/
def fxSrc0 : BlockSrc := ⟨[], [], false⟩

/-- One fold round, zero mask sum. -/
def fxRg : FirstRungP := ⟨zeroDig, ⟨Fp2.zero, [(Fp2.zero, Fp2.zero)]⟩, []⟩

theorem fxG_k : fxG.k = 1 := by decide

/-- **The fixture passes all four guards.** -/
theorem fxGd : FirstGd fxG fxSrc fxRg := by
  refine ⟨⟨List.cons_ne_nil _ _, List.cons_ne_nil _ _, rfl⟩, ?_, ⟨by decide, by decide, by decide⟩, by decide⟩
  rw [fxG_k]
  rfl

/-- **Failure fixture**: the empty source fails g1. -/
theorem fxGd0_not : ¬ FirstGd fxG fxSrc0 fxRg := fun h => h.1.1 rfl

/-- **There the first replay asks nothing** (every tag family, open key, NTT log, zero flag, parent, values, roots). -/
theorem fxReplay0 (tags : Role → MTag) (kOpen : Dig) (nttLog : ℕ) (az : Bool) (parent : Dig) (ws : List Fp2)
    (aRoot hRoot : Dig) :
    jcFirstReplayOC (L := 64) tags fxG kOpen nttLog az fxSrc0 parent ws aRoot hRoot fxRg = .ret none := by
  unfold jcFirstReplayOC
  exact jcOGuard_neg _ (fun h => h.1 rfl) _

/-- The component's non-vacuity (gate convention): the guards hold at the fixture `(fxG, fxSrc, fxRg)`; at the empty
source they fail and the first replay asks nothing. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := FirstGeo × BlockSrc × FirstRungP
  premises _ := True
  honestAccepts x := FirstGd x.1 x.2.1 x.2.2 ∧ ¬ FirstGd x.1 fxSrc0 x.2.2
    ∧ ∀ (tags : Role → MTag) kOpen nttLog az parent ws aRoot hRoot,
      jcFirstReplayOC (L := 64) tags x.1 kOpen nttLog az fxSrc0 parent ws aRoot hRoot x.2.2 = .ret none

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(fxG, fxSrc, fxRg), trivial, fxGd, fxGd0_not, fxReplay0⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.TailRepG
