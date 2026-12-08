/-
Profile J v2 (D109), lane J7 instance, ruling (a) on the first-rung S-instance finding, the BAT member at S, part 2:
**the verifier part of the first rung's salted extraction event, and the leaf-rule column loop entry by entry**.

v1's verifier part `FirstVJ.firstVJ` checks the opened old columns under v1's two-query leaf (`merkleEncV`); the side
event `BatRE.EvFirstAHS` at S is stated at the salted encodings `CenXSJ.encS` (`nA`/`nH` words per column). Here,
generic in the leaf rule wherever that is free:

* `oldColsR_fst`, **`oldColsR_at`**, **`hgp_of_oldColsR`** (twins of `OldPosJ.oldCols_fst`, `ColAuthJ.oldCols_at`,
  `OldPosJ.hgp_of_oldCols` at `oldColsR lr`): pair `q` of an accepting leaf-rule column loop comes from a zipped
  (position, column) at position `q`, both columns accepted by `authenticateR lr`, values `srcCol` of A's then H's
  words;
* `authR_len`: an accepted column has `s.lanes` words and a path of length `s.codeLog`;
* `fvOpsS`, `sChk` (with `sChk_bounded`, `sChk_queries`): the salted openings (words of the role's width) of the
  first `n` old columns, and their salted checks at a depth;
* **`firstVJS`**: the tower wire's decode (`jcDecTowerOC` at `E.oc`), then the salted checks of the A openings at
  depth `dA` under `encS .a nA` and of the H openings at depth `dH` under `encS .h nH`; **`firstVJS_bounded`**: at
  most `E.q + (n·(dA + 1) + n·(dH + 1))` queries (so `BatRE.evFirstAHS_bound` applies at
  `T = qA + E.q + n·(dA + 1) + n·(dH + 1)`);
* **`firstVJS_q`** (twin of `FirstVJ.firstVJ_q`, at every leaf rule): when the output's bytes decode to a rung whose
  columns `oldColsR lr` accepts at at most `n` positions, every zipped column's salted A and H openings are among the
  queries of `A.bind firstVJS` (the `hqA`/`hqH` premises of `BatRX.vxSR_folded_of_auth` discharged).

No premise carries a conclusion; no new probability bound (the side event's bound is `BatRE.evFirstAHS_bound`, v1's
constant).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `FirstVJ`'s list fixture (a zipped pair's second component is among the
first entries; failure fixture past them).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JTowerSound.FirstVJ
import ZK60Formal.Lib.SegmentRun.JTowerSound.ColAuthJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatRE
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.BatSV

open ZK60.Sound
open ZK60.Exec
open ZK60.Exec.Block
open ZK60.J.Blk (JOut)
open ZK60.B6b.TowerExec (Shp Role Col srcCol eqW OldCol FirstGeo FirstRungP LaterTail LaterGeo decodeTower)
open ZK60.Lib.SegmentRun.JTower
open ZK60.Lib.SegmentRun.JTowerSound.FirstVJ (mem_zip_take fvMapM_mem)
open ZK60.Lib.SegmentRun.JTowerSound.ColAuthJ (mapM_getD_mem)
open ZK60.Lib.SegmentRun.JTowerSound.OldPosJ (mapM_zip_fst)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Base (jcDecTowerOC jcDecTowerOC_run jcDecTowerOC_bounded)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.First (FirstExpandOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CenXSJ (encS)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule authenticateR oldColsR)

/-! ## 1. The leaf-rule column loop, entry by entry -/

section Loop

variable (lr : LeafRule) (H : HIn → Dig) (tags : Role → MTag)

/-- **An accepted column has `s.lanes` words and a path of length `s.codeLog`** (the checks `authenticateR` makes). -/
theorem authR_len (s : Shp) (root : Dig) (pos : ℕ) (c : Col) (h : authenticateR lr H tags s root pos c = true) :
    c.words.length = s.lanes ∧ c.path.length = s.codeLog := by
  unfold authenticateR at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.2, h.1.1.2⟩

/-- **An accepting leaf-rule column loop's pair `q` is at position `q`** (twin of `OldPosJ.oldCols_fst`). -/
theorem oldColsR_fst (Gf : FirstGeo) (aRoot hRoot : Dig) (point : List Fp2) (pos : List ℕ) (cols : List OldCol)
    (gens : List (ℕ × Fp2 × Fp2)) (h : oldColsR lr H tags Gf aRoot hRoot point pos cols = some gens) (q : ℕ)
    (hq : q < gens.length) : (gens.getD q gd0).1 = pos.getD q 0 := by
  unfold oldColsR at h
  refine mapM_zip_fst _ ?_ gd0 0 pos cols gens h q hq
  intro x y hxy
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hxy
  obtain ⟨_, _, _, _, _, _, fu, _, rfl⟩ := hxy
  rfl

/-- **`batFin_J`'s `hgp` from an accepting leaf-rule column loop** (twin of `OldPosJ.hgp_of_oldCols`). -/
theorem hgp_of_oldColsR (Gf : FirstGeo) (aRoot hRoot : Dig) (point : List Fp2) (posE : List ℕ) (cols : List OldCol)
    (gens : List (ℕ × Fp2 × Fp2)) (h : oldColsR lr H tags Gf aRoot hRoot point posE cols = some gens) (t : ℕ)
    (hgl : gens.length = t) : ∀ q : Fin t, (gens.getD q gd0).1 = posE.getD q 0 :=
  fun q => oldColsR_fst lr H tags Gf aRoot hRoot point posE cols gens h q (by omega)

/-- **Pair `q` of an accepting leaf-rule column loop** comes from a zipped (position, column) at position `q`, both
columns accepted by `authenticateR lr`, and its values are `srcCol` of A's words then H's (twin of
`ColAuthJ.oldCols_at`). -/
theorem oldColsR_at (Gf : FirstGeo) (aRoot hRoot : Dig) (point : List Fp2) (pos : List ℕ) (cols : List OldCol)
    (gens : List (ℕ × Fp2 × Fp2)) (h : oldColsR lr H tags Gf aRoot hRoot point pos cols = some gens) (q : ℕ)
    (hq : q < gens.length) :
    ∃ y ∈ List.zip pos cols, y.1 = pos.getD q 0 ∧ authenticateR lr H tags Gf.a aRoot y.1 y.2.a = true
      ∧ authenticateR lr H tags Gf.h hRoot y.1 y.2.h = true
      ∧ srcCol ((List.range (Gf.a.rows + Gf.h.rows)).map (eqW point)) (Gf.a.rows + Gf.h.rows)
          (y.2.a.words ++ y.2.h.words) = some ((gens.getD q gd0).2.1, (gens.getD q gd0).2.2) := by
  have hfst := oldColsR_fst lr H tags Gf aRoot hRoot point pos cols gens h q hq
  unfold oldColsR at h
  obtain ⟨y, hy, hfy⟩ := mapM_getD_mem _ gd0 _ gens h q hq
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, ZK60.B6b.TowerExec.guard_some_iff, Option.pure_def,
    Option.some.injEq, exists_const] at hfy
  obtain ⟨-, h2, h3, fu, hfu, hg⟩ := hfy
  refine ⟨y, hy, ?_, h2, h3, ?_⟩
  · rw [← hfst, ← hg]
  · rw [← hg]
    exact hfu

end Loop

/-! ## 2. The salted verifier part -/

section Part

variable (tags : Role → MTag) (L : ℕ) (h64 : 64 ≤ L)

/-- The salted openings (words of width `nw`), at each column's own position, of the first `n` old columns' `sel`
parts. -/
def fvOpsS (nw n : ℕ) (sel : OldCol → Col) (cs : List OldCol) : List (ℕ × MerkleOpening Dig Dig (ColR nw)) :=
  (cs.take n).filterMap fun c =>
    if h : (sel c).words.length = nw then some (c.pos, ⟨⟨(sel c).words, h⟩, (sel c).salt, (sel c).path⟩) else none

theorem fvOpsS_length (nw n : ℕ) (sel : OldCol → Col) (cs : List OldCol) : (fvOpsS nw n sel cs).length ≤ n :=
  (List.length_filterMap_le _ _).trans (List.length_take_le _ _)

/-- **The salted checks at depth `d`** of a list of openings. -/
noncomputable def sChk {nw : ℕ} (M : ZK60.Exec.SaltedMerkleEnc (QB L) Dig Dig (ColR nw)) (d : ℕ) :
    List (ℕ × MerkleOpening Dig Dig (ColR nw)) → OC (QB L) Dig Unit
  | [] => .ret ()
  | jo :: rest => (M.checkOC d jo.1 jo.2).bind (fun _ => sChk M d rest)

theorem sChk_bounded {nw : ℕ} (M : ZK60.Exec.SaltedMerkleEnc (QB L) Dig Dig (ColR nw)) (d : ℕ) :
    ∀ (l : List (ℕ × MerkleOpening Dig Dig (ColR nw))), (sChk L M d l).Bounded (l.length * (d + 1))
  | [] => trivial
  | jo :: rest => by
    have hb := (M.checkOC_bounded d jo.1 jo.2).bind (fun _ => sChk_bounded M d rest)
    refine hb.mono (le_of_eq ?_)
    simp only [List.length_cons]
    ring

theorem sChk_queries {nw : ℕ} (M : ZK60.Exec.SaltedMerkleEnc (QB L) Dig Dig (ColR nw)) (d : ℕ) (G : QB L → Dig) :
    ∀ (l : List (ℕ × MerkleOpening Dig Dig (ColR nw))) (jo : ℕ × MerkleOpening Dig Dig (ColR nw)), jo ∈ l →
      jo.2.path.length = d → ∀ v ∈ M.openQs G jo.1 jo.2, v ∈ OC.queries G (sChk L M d l)
  | [], _, hjo, _ => by simp at hjo
  | jo' :: rest, jo, hjo, hl => by
    intro v hv
    rw [sChk, OC.queries_bind]
    rcases List.mem_cons.mp hjo with rfl | hjo
    · rw [M.checkOC_queries G hl]
      exact List.mem_append_left _ hv
    · exact List.mem_append_right _ (sChk_queries M d G rest jo hjo hl v hv)

/-- **S's verifier Merkle work on the first rung's old columns** (the twin of `FirstVJ.firstVJ` at the salted
encodings): the tower wire's decode, then the salted A openings at depth `dA` and the salted H openings at depth `dH`
of the decoded rung's first `n` old columns. -/
noncomputable def firstVJS (Gm : LaterGeo) (E : FirstExpandOC L) (n nA nH : ℕ) (hA : 32 + 8 * nA ≤ L)
    (hH : 32 + 8 * nH ≤ L) (dA dH : ℕ) (out : JOut) : OC (QB L) Dig Unit :=
  (jcDecTowerOC Gm (E.oc out.2.aRoot out.2.hRoot) (out.1.2.getD [])).bind fun d =>
    match d with
    | none => .ret ()
    | some d => (sChk L (encS tags L h64 .a nA hA) dA (fvOpsS nA n OldCol.a d.1.cols)).bind fun _ =>
        sChk L (encS tags L h64 .h nH hH) dH (fvOpsS nH n OldCol.h d.1.cols)

/-- **The verifier part's budget**: `E.q + (n·(dA + 1) + n·(dH + 1))`. -/
theorem firstVJS_bounded (Gm : LaterGeo) (E : FirstExpandOC L) (n nA nH : ℕ) (hA : 32 + 8 * nA ≤ L)
    (hH : 32 + 8 * nH ≤ L) (dA dH : ℕ) (out : JOut) :
    (firstVJS tags L h64 Gm E n nA nH hA hH dA dH out).Bounded (E.q + (n * (dA + 1) + n * (dH + 1))) := by
  unfold firstVJS
  refine OC.Bounded.bind (jcDecTowerOC_bounded Gm _ E.q (E.bd out.2.aRoot out.2.hRoot) _) fun d => ?_
  rcases d with _ | d
  · trivial
  · exact OC.Bounded.bind
      ((sChk_bounded L (encS tags L h64 .a nA hA) dA _).mono
        (Nat.mul_le_mul_right _ (fvOpsS_length nA n OldCol.a d.1.cols)))
      fun _ => (sChk_bounded L (encS tags L h64 .h nH hH) dH _).mono
        (Nat.mul_le_mul_right _ (fvOpsS_length nH n OldCol.h d.1.cols))

/-- A zipped (position, column) of an accepting column loop inside the first `n` columns gives its salted `sel`
opening at the zipped position in `fvOpsS`. -/
theorem fvOpsS_mem (nw n : ℕ) (sel : OldCol → Col) (pos : List ℕ) (cs : List OldCol) (hn : pos.length ≤ n)
    (y : ℕ × OldCol) (hy : y ∈ List.zip pos cs) (hp : y.1 = y.2.pos) (hc : (sel y.2).words.length = nw) :
    (y.1, (⟨⟨(sel y.2).words, hc⟩, (sel y.2).salt, (sel y.2).path⟩ : MerkleOpening Dig Dig (ColR nw)))
      ∈ fvOpsS nw n sel cs := by
  unfold fvOpsS
  refine List.mem_filterMap.mpr ⟨y.2, ?_, ?_⟩
  · have h1 := mem_zip_take pos cs y hy
    have h2 : cs.take pos.length = (cs.take n).take pos.length := by
      rw [List.take_take, Nat.min_eq_left hn]
    rw [h2] at h1
    exact List.mem_of_mem_take h1
  · rw [dite_eq_left_of_eq_true (eq_true hc), hp]

/-- **The salted verifier part asks every accepted column's openings** (twin of `FirstVJ.firstVJ_q` at every leaf
rule): when the output's bytes decode, at the expansion's run, to a rung whose columns `oldColsR lr` accepts at at
most `n` positions, every zipped column's salted A opening (depth `Gf.a.codeLog`, `Gf.a.lanes` words) and H opening
are among the queries of `A.bind firstVJS`. -/
theorem firstVJS_q (lr : LeafRule) (Gm : LaterGeo) (E : FirstExpandOC L) (n : ℕ) (Gf : FirstGeo)
    (hLa : 32 + 8 * Gf.a.lanes ≤ L) (hLh : 32 + 8 * Gf.h.lanes ≤ L)
    (A : OC (QB L) Dig JOut) (G : QB L → Dig) (bytes : List UInt8) (hb : (A.run G).1.2 = some bytes)
    (fp : FirstRungP) (tail : LaterTail)
    (hd : decodeTower Gm (E.expandH (liftH G) (A.run G).2.aRoot (A.run G).2.hRoot) bytes = some (fp, tail))
    (aR hR : Dig) (point : List Fp2) (posE : List ℕ) (gens : List (ℕ × Fp2 × Fp2))
    (hold : oldColsR lr (liftH G) tags Gf aR hR point posE fp.cols = some gens) (hn : posE.length ≤ n) :
    (∀ y ∈ List.zip posE fp.cols, ∀ hc : y.2.a.words.length = Gf.a.lanes,
        ∀ v ∈ (encS tags L h64 .a Gf.a.lanes hLa).openQs G y.1 ⟨⟨y.2.a.words, hc⟩, y.2.a.salt, y.2.a.path⟩,
          v ∈ OC.queries G (A.bind (firstVJS tags L h64 Gm E n Gf.a.lanes Gf.h.lanes hLa hLh Gf.a.codeLog
            Gf.h.codeLog)))
      ∧ (∀ y ∈ List.zip posE fp.cols, ∀ hc : y.2.h.words.length = Gf.h.lanes,
        ∀ v ∈ (encS tags L h64 .h Gf.h.lanes hLh).openQs G y.1 ⟨⟨y.2.h.words, hc⟩, y.2.h.salt, y.2.h.path⟩,
          v ∈ OC.queries G (A.bind (firstVJS tags L h64 Gm E n Gf.a.lanes Gf.h.lanes hLa hLh Gf.a.codeLog
            Gf.h.codeLog))) := by
  have hdec : (jcDecTowerOC Gm (E.oc (A.run G).2.aRoot (A.run G).2.hRoot) ((A.run G).1.2.getD [])).run G
      = some (fp, tail) := by
    rw [jcDecTowerOC_run, hb, Option.getD_some]
    have hf : (fun x => (E.oc (A.run G).2.aRoot (A.run G).2.hRoot x).run G)
        = E.expandH (liftH G) (A.run G).2.aRoot (A.run G).2.hRoot := by
      funext x
      exact E.run_eq G _ _ x
    rw [hf]
    exact hd
  have hQ : OC.queries G (A.bind (firstVJS tags L h64 Gm E n Gf.a.lanes Gf.h.lanes hLa hLh Gf.a.codeLog
        Gf.h.codeLog))
      = OC.queries G A ++ (OC.queries G (jcDecTowerOC Gm (E.oc (A.run G).2.aRoot (A.run G).2.hRoot)
          ((A.run G).1.2.getD []))
        ++ (OC.queries G (sChk L (encS tags L h64 .a Gf.a.lanes hLa) Gf.a.codeLog
              (fvOpsS Gf.a.lanes n OldCol.a fp.cols))
          ++ OC.queries G (sChk L (encS tags L h64 .h Gf.h.lanes hLh) Gf.h.codeLog
              (fvOpsS Gf.h.lanes n OldCol.h fp.cols)))) := by
    rw [OC.queries_bind]
    unfold firstVJS
    rw [OC.queries_bind, hdec]
    dsimp only
    rw [OC.queries_bind]
  have hacc : ∀ y ∈ List.zip posE fp.cols, y.1 = y.2.pos
      ∧ authenticateR lr (liftH G) tags Gf.a aR y.1 y.2.a = true
      ∧ authenticateR lr (liftH G) tags Gf.h hR y.1 y.2.h = true := by
    intro y hy
    unfold oldColsR at hold
    obtain ⟨b, hfy⟩ := fvMapM_mem _ _ gens hold y hy
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, ZK60.B6b.TowerExec.guard_some_iff, Option.pure_def,
      Option.some.injEq, exists_const] at hfy
    obtain ⟨h1, h2, h3, -⟩ := hfy
    exact ⟨h1, h2, h3⟩
  refine ⟨fun y hy hc v hv => ?_, fun y hy hc v hv => ?_⟩
  · obtain ⟨hp, hauA, -⟩ := hacc y hy
    have hl : y.2.a.path.length = Gf.a.codeLog := (authR_len lr (liftH G) tags Gf.a aR y.1 y.2.a hauA).2
    have hm := fvOpsS_mem Gf.a.lanes n OldCol.a posE fp.cols hn y hy hp hc
    have hq := sChk_queries L (encS tags L h64 .a Gf.a.lanes hLa) Gf.a.codeLog G _ _ hm hl v hv
    rw [hQ]
    exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hq))
  · obtain ⟨hp, -, hauH⟩ := hacc y hy
    have hl : y.2.h.path.length = Gf.h.codeLog := (authR_len lr (liftH G) tags Gf.h hR y.1 y.2.h hauH).2
    have hm := fvOpsS_mem Gf.h.lanes n OldCol.h posE fp.cols hn y hy hp hc
    have hq := sChk_queries L (encS tags L h64 .h Gf.h.lanes hLh) Gf.h.codeLog G _ _ hm hl v hv
    rw [hQ]
    exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ hq))

end Part

/-! ## Non-vacuity -/

section NonVac

/-- The component's non-vacuity (gate convention): `FirstVJ`'s (a zipped pair's second component is among the first
entries; failure fixture past them). No probability bound. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ZK60.Lib.SegmentRun.JTowerSound.FirstVJ.nonVacuitySpec.Fixture
  premises x := ZK60.Lib.SegmentRun.JTowerSound.FirstVJ.nonVacuitySpec.premises x
  honestAccepts x := ZK60.Lib.SegmentRun.JTowerSound.FirstVJ.nonVacuitySpec.honestAccepts x

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := by
  obtain ⟨x, h1, h2⟩ := ZK60.Lib.SegmentRun.JTowerSound.FirstVJ.nonVacuity
  exact ⟨x, h1, h2⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.BatSV
