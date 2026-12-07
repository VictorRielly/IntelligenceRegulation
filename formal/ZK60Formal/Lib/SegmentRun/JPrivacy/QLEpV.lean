/-
The shared query-log model of the honest prover, part 20: the endpoint opening checks the stage provers re-run, at any
leaf rule.

At any `QLTree.LeafOC lr L`, with run EQUAL to the executable or leaf-generic function under `liftH` on EVERY input:

* `groupDrawsOC` (`groupDraws`), `openingChallengesOC` (`openingChallenges`), **`checkOpeningOC`**
  (`checkOpeningExec`: the schedule audit, the group count, the challenge refusals on a clone of the transcript);
* `colsCheckOC` (`LeafRuleExec.colsCheckR lr`: per opened column the index and length checks, the rule's leaf, the path,
  the encoding check), **`pcsVerifyOC`** (`pcsVerifyR lr`), **`pcsAtOC`** (`pcsAtR lr`: the stage parameters' `A`/`H`
  and the input-token endpoint's opening check).

Budgets: `checkOpeningOC` asks the group members' draws and the row coefficients (`checkB`); `pcsVerifyOC` asks the row
combinations, one absorb per group vector, the proximity absorb, the `nQ` indices and per index the leaf and the path
(`pcsVB`); the path length is the one the verifier checks first (`badPath`).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): a column whose index differs from the drawn one is refused with no query
(`ncPcsCols_refused`), and an empty column list accepts with no query (`ncPcsCols_empty`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.QLMaskV

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

namespace ZK60.Lib.SegmentRun.JPrivacy.QLEpV

open ZK60 ZK60.Exec
open ZK60.Lib.SegmentRun.JRunSoundClosure.SlotRep (jcSqOC jcSqOC_run jcSqOC_bounded jcChVecOC jcChVecOC_run
  jcChVecOC_bounded jcAbOC jcAbOC_run jcAbOC_bounded)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermPrim (jcChIdxOC jcChIdxOC_run jcChIdxOC_bounded jcFoldPathOC
  jcFoldPathOC_run jcFoldPathOC_bounded)
open ZK60.Lib.SegmentRun.JPrivacy.QLBase hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (LeafOC colLeafOC colLeafOC_run colLeafOC_bounded lrV2OC)
open ZK60.Lib.SegmentRun.JPrivacy.QLOpen (rhosOC rhosOC_run rhosOC_bounded rhosBd absorbVecsOC absorbVecsOC_run
  absorbVecsOC_bounded)
open ZK60.Lib.SegmentRun.JPrivacy.QLMaskV (jcChIdxOC_len)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule colLeafR colsCheckR pcsVerifyR pcsAtR)

/-! ## 1. The opening check (`check_opening`) -/

section Check

variable {L : ℕ}

/-- **`groupDraws` by queries.** -/
def groupDrawsOC : ℕ → Tr → OC (QB L) Dig (Except String Tr)
  | 0, t => .ret (.ok t)
  | n + 1, t => (jcSqOC t).bind fun r =>
    if (challengeFp2Of r.1).isZero then .ret (.error "zero group member coefficient; discard attempt")
    else groupDrawsOC n r.2

theorem groupDrawsOC_run (G : QB L → Dig) : ∀ (n : ℕ) (t : Tr), (groupDrawsOC n t).run G = Block.groupDraws (liftH G) n t
  | 0, t => rfl
  | n + 1, t => by
    simp only [groupDrawsOC, Block.groupDraws, OC.run_bind, jcSqOC_run, apply_ite (OC.run G), OC.run,
      Tr.challengeFp2]
    refine ite_congr rfl (fun _ => rfl) fun _ => ?_
    exact groupDrawsOC_run G n _

theorem groupDrawsOC_bounded : ∀ (n : ℕ) (t : Tr), (groupDrawsOC (L := L) n t).Bounded n
  | 0, t => trivial
  | n + 1, t => by
    rw [groupDrawsOC, show n + 1 = 1 + n by omega]
    refine OC.Bounded.bind (jcSqOC_bounded t) fun r => ?_
    split
    · trivial
    · exact groupDrawsOC_bounded n r.2

/-- The group draws over the member counts (`counts.foldlM groupDraws`). -/
def gdFoldOC : List ℕ → Tr → OC (QB L) Dig (Except String Tr)
  | [], t => .ret (.ok t)
  | c :: cs, t => ebind (groupDrawsOC c t) fun t' => gdFoldOC cs t'

theorem gdFoldOC_run (G : QB L → Dig) : ∀ (cs : List ℕ) (t : Tr),
    (gdFoldOC cs t).run G = cs.foldlM (fun t c => Block.groupDraws (liftH G) c t) t
  | [], t => rfl
  | c :: cs, t => by
    rw [gdFoldOC, ebind_run, groupDrawsOC_run, List.foldlM_cons]
    cases Block.groupDraws (liftH G) c t with
    | error e => rfl
    | ok t' => exact gdFoldOC_run G cs t'

theorem gdFoldOC_bounded : ∀ (cs : List ℕ) (t : Tr), (gdFoldOC (L := L) cs t).Bounded cs.sum
  | [], t => trivial
  | c :: cs, t => by
    rw [gdFoldOC, List.sum_cons]
    exact ebind_bounded (groupDrawsOC_bounded c t) fun t' => gdFoldOC_bounded cs t'

/-- **`openingChallenges` by queries.** -/
def openingChallengesOC (counts : List ℕ) (rows prox : ℕ) (t : Tr) : OC (QB L) Dig (Except String Unit) :=
  ebind (gdFoldOC counts t) fun t1 => (jcChVecOC t1 rows).bind fun rho =>
    .ret (if prox + 1 ≥ rows ∨ (Block.det (rho.1.getD prox Fp2.zero) (rho.1.getD (prox + 1) Fp2.zero)).v = 0 then
      .error "dependent proximity mask coefficients; discard attempt" else .ok ())

theorem openingChallengesOC_run (G : QB L → Dig) (counts : List ℕ) (rows prox : ℕ) (t : Tr) :
    (openingChallengesOC counts rows prox t).run G = Block.openingChallenges (liftH G) counts rows prox t := by
  unfold openingChallengesOC Block.openingChallenges
  rw [ebind_run, gdFoldOC_run]
  cases List.foldlM (fun t c => Block.groupDraws (liftH G) c t) t counts with
  | error e => rfl
  | ok t1 =>
    simp only [OC.run_bind, jcChVecOC_run, OC.run]
    rfl

theorem openingChallengesOC_bounded (counts : List ℕ) (rows prox : ℕ) (t : Tr) :
    (openingChallengesOC (L := L) counts rows prox t).Bounded (counts.sum + (rows + 0)) :=
  ebind_bounded (gdFoldOC_bounded counts t) fun t1 =>
    OC.Bounded.bind (jcChVecOC_bounded t1 rows) fun _ => ret_bounded (I := QB L) (O := Dig) _ 0

/-- **`checkOpeningExec` by queries.** -/
def checkOpeningOC (g : OpenGeom) (logN : ℕ) (claims : List Block.ZClaim) (t : Tr) :
    OC (QB L) Dig (Except String Unit) :=
  ebind (.ret (auditClaims claims (2 ^ logN) g.rows g.siteRows g.sumRows g.prox)) fun _ =>
  ebind (.ret (openingGroupsAt claims logN)) fun groups =>
  if groups.length ≠ g.groups then
    .ret (.error s!"private block: {groups.length} opening groups, the schedule declares {g.groups}")
  else openingChallengesOC (groups.map (·.2)) g.rows g.prox t

theorem checkOpeningOC_run (G : QB L → Dig) (g : OpenGeom) (logN : ℕ) (claims : List Block.ZClaim) (t : Tr) :
    (checkOpeningOC g logN claims t).run G = checkOpeningExec (liftH G) g logN claims t := by
  unfold checkOpeningOC checkOpeningExec
  rw [ebind_run]
  cases auditClaims claims (2 ^ logN) g.rows g.siteRows g.sumRows g.prox with
  | error e => rfl
  | ok u =>
    rw [OC.run, ebind_run]
    cases openingGroupsAt claims logN with
    | error e => rfl
    | ok groups =>
      rw [OC.run]
      show (if groups.length ≠ g.groups then _ else _ : OC (QB L) Dig (Except String Unit)).run G =
        (if groups.length ≠ g.groups then
          throw s!"private block: {groups.length} opening groups, the schedule declares {g.groups}"
        else Block.openingChallenges (liftH G) (groups.map (·.2)) g.rows g.prox t)
      rw [apply_ite (OC.run G)]
      exact ite_congr rfl (fun _ => rfl) fun _ => openingChallengesOC_run G _ _ _ _

/-- The opening check's budget at a group list. -/
def checkB (groups : List ((List Fp2 × ℕ × ℕ) × ℕ)) (rows : ℕ) : ℕ := (groups.map (·.2)).sum + (rows + 0)

end Check

/-! ## 2. The PCS opening check (`pcs::verify_zk_tagged`) -/

section Pcs

variable {lr : LeafRule} {L : ℕ} (lo : LeafOC lr L)

/-- **`colsCheckR lr` by queries**: per column the index and length checks, the leaf, the path, the encoding. -/
def colsCheckOC (tag : MTag) (root : Dig) (rows : ℕ) (rhos : List (List Fp2)) (evAt : ℕ → List Fp2) :
    List OCol → List ℕ → OC (QB L) Dig (Option PcsErr)
  | (j, col, salt, path) :: cs, wj :: ws =>
    if j ≠ wj then .ret (some (.colIndex j wj))
    else if col.length ≠ rows then .ret (some .colLen)
    else (colLeafOC lo tag col salt).bind fun lf => (jcFoldPathOC tag lf j path).bind fun r =>
      if decide (r = root) = false then .ret (some (.merkle j))
      else match firstBad col 0 rhos (evAt j) with
        | some g => .ret (some (.colVec j g))
        | none => colsCheckOC tag root rows rhos evAt cs ws
  | [], _ => .ret none
  | _ :: _, [] => .ret none

theorem colsCheckOC_run (G : QB L → Dig) (tag : MTag) (root : Dig) (rows : ℕ) (rhos : List (List Fp2))
    (evAt : ℕ → List Fp2) : ∀ (cs : List OCol) (ws : List ℕ),
    (colsCheckOC lo tag root rows rhos evAt cs ws).run G = colsCheckR lr (liftH G) tag root rows rhos evAt cs ws
  | [], ws => by
    cases ws <;> rfl
  | (j, col, salt, path) :: cs, [] => rfl
  | (j, col, salt, path) :: cs, wj :: ws => by
    rw [colsCheckOC, colsCheckR]
    simp only [apply_ite (OC.run G), OC.run_bind, colLeafOC_run, jcFoldPathOC_run, OC.run, verifyPath]
    refine ite_congr rfl (fun _ => rfl) fun _ => ?_
    refine ite_congr rfl (fun _ => rfl) fun _ => ?_
    refine ite_congr rfl (fun _ => rfl) fun _ => ?_
    split
    · rename_i g hg
      rw [hg]
      rfl
    · rename_i hg
      rw [hg]
      exact colsCheckOC_run G tag root rows rhos evAt cs ws

/-- The column loop's budget when every path has length `d`: per drawn index the leaf and `d` path hashes. -/
theorem colsCheckOC_bounded (tag : MTag) (root : Dig) (rows : ℕ) (rhos : List (List Fp2)) (evAt : ℕ → List Fp2)
    (d : ℕ) : ∀ (cs : List OCol) (ws : List ℕ), (∀ c ∈ cs, c.2.2.2.length = d) →
    (colsCheckOC lo tag root rows rhos evAt cs ws).Bounded (ws.length * (lo.bd + d))
  | [], ws, _ => by
    rw [colsCheckOC]
    trivial
  | (j, col, salt, path) :: cs, [], _ => by
    rw [colsCheckOC]
    trivial
  | (j, col, salt, path) :: cs, wj :: ws, hd => by
    rw [colsCheckOC]
    have hp : path.length = d := hd _ List.mem_cons_self
    have hcs : ∀ c ∈ cs, c.2.2.2.length = d := fun c hc => hd c (List.mem_cons_of_mem _ hc)
    split_ifs with h1 h2
    · trivial
    · trivial
    refine OC.Bounded.mono (q := lo.bd + (path.length + ws.length * (lo.bd + d))) ?_
      (by rw [hp, List.length_cons, Nat.succ_mul]; omega)
    refine OC.Bounded.bind (colLeafOC_bounded lo tag col salt) fun lf => ?_
    refine OC.Bounded.bind (jcFoldPathOC_bounded (L := L) tag lf j path) fun r => ?_
    split
    · trivial
    · split
      · trivial
      · exact colsCheckOC_bounded tag root rows rhos evAt d cs ws hcs

/-- **`pcsVerifyR lr` by queries.** -/
@[irreducible] def pcsVerifyOC (tag : MTag) (prm : PcsPrm) (pt : ℕ → Fp) (ev : Fp → List (List Fp2) → List Fp2)
    (root : Dig) (rows cmLogCols : ℕ) (claims : List ZClaim) (op : OpeningZk) (t : Tr) :
    OC (QB L) Dig (Except PcsErr Tr) :=
  if cmLogCols ≠ prm.logCols then .ret (.error .logCols)
  else if prm.qPad < prm.nQ then .ret (.error .fewPads)
  else match badPath (Nat.log2 prm.nn) op.columns with
  | some at_ => .ret (.error (.pathLen at_))
  | none =>
    if op.groupVecs.length ≠ (groupZclaims claims rows prm.logCols).length then .ret (.error .nGroups)
    else (rhosOC rows (groupZclaims claims rows prm.logCols) t).bind fun r =>
      match groupCheck prm.n prm.qPad 0 ((groupZclaims claims rows prm.logCols).map (·.1)) r.2.1 op.groupVecs with
      | some e => .ret (.error e)
      | none =>
        (absorbVecsOC op.groupVecs r.2.2).bind fun t1 =>
        if op.proxVec.length ≠ prm.n + prm.qPad then .ret (.error .proxLen)
        else (jcAbOC t1 pcsProxLabel (op.proxVec.flatMap Fp2.toBytes)).bind fun t2 =>
          (jcChIdxOC t2 prm.nQ prm.nn).bind fun ci =>
          match ci with
          | none => .ret (.error .indices)
          | some (idx, t3) =>
            if op.columns.length ≠ idx.length then .ret (.error .nCols)
            else (colsCheckOC lo tag root rows r.1 (fun j => ev (pt j) (op.groupVecs ++ [op.proxVec])) op.columns
                idx).bind fun e => .ret (match e with
                  | some e => .error e
                  | none => .ok t3)

theorem pcsVerifyOC_run (G : QB L → Dig) (tag : MTag) (prm : PcsPrm) (pt : ℕ → Fp)
    (ev : Fp → List (List Fp2) → List Fp2) (root : Dig) (rows cmLogCols : ℕ) (claims : List ZClaim) (op : OpeningZk)
    (t : Tr) : (pcsVerifyOC lo tag prm pt ev root rows cmLogCols claims op t).run G
      = pcsVerifyR lr (liftH G) tag prm pt ev root rows cmLogCols claims op t := by
  unfold pcsVerifyOC pcsVerifyR
  simp only [apply_ite (OC.run G), OC.run]
  refine ite_congr rfl (fun _ => rfl) fun _ => ?_
  refine ite_congr rfl (fun _ => rfl) fun _ => ?_
  split
  · rename_i g hg
    rw [hg]
    rfl
  rename_i hg
  rw [hg]
  simp only [apply_ite (OC.run G), OC.run_bind, rhosOC_run]
  refine ite_congr rfl (fun _ => rfl) fun _ => ?_
  split
  · rename_i e he
    rw [he]
    rfl
  rename_i he
  rw [he]
  simp only [apply_ite (OC.run G), OC.run_bind, absorbVecsOC_run, OC.run]
  refine ite_congr rfl (fun _ => rfl) fun _ => ?_
  simp only [jcAbOC_run, jcChIdxOC_run, Tr.absorbFp2]
  split
  · rename_i hc
    rw [hc]
    rfl
  rename_i idx t3 hc
  rw [hc]
  simp only [apply_ite (OC.run G), OC.run_bind, colsCheckOC_run, OC.run]
  refine ite_congr rfl (fun _ => rfl) fun _ => ?_
  split
  · rename_i e he
    rw [he]
  · rename_i he
    rw [he]

/-- The PCS check's budget: the row combinations, one absorb per group vector, the proximity absorb, the indices,
then per index the leaf and the path of depth `log₂ nn`. -/
def pcsVB (bd : ℕ) (prm : PcsPrm) (rows : ℕ) (claims : List ZClaim) : ℕ :=
  rhosBd rows (groupZclaims claims rows prm.logCols) + ((groupZclaims claims rows prm.logCols).length * 1 +
    (1 + (prm.nQ + prm.nQ * (bd + Nat.log2 prm.nn))))

theorem pcsVerifyOC_bounded (tag : MTag) (prm : PcsPrm) (pt : ℕ → Fp) (ev : Fp → List (List Fp2) → List Fp2)
    (root : Dig) (rows cmLogCols : ℕ) (claims : List ZClaim) (op : OpeningZk) (t : Tr) :
    (pcsVerifyOC lo tag prm pt ev root rows cmLogCols claims op t).Bounded (pcsVB lo.bd prm rows claims) := by
  unfold pcsVerifyOC pcsVB
  split
  · trivial
  split
  · trivial
  split
  · trivial
  rename_i hbp
  have hd : ∀ c ∈ op.columns, c.2.2.2.length = Nat.log2 prm.nn := by
    intro c hc
    have := List.findIdx?_eq_none_iff.mp hbp c hc
    simpa using this
  split
  · trivial
  refine OC.Bounded.bind (rhosOC_bounded rows _ t) fun r => ?_
  split
  · trivial
  refine OC.Bounded.bind (OC.Bounded.mono (absorbVecsOC_bounded op.groupVecs r.2.2) (by omega)) fun t1 => ?_
  split
  · trivial
  refine OC.Bounded.bind (jcAbOC_bounded t1 _ _) fun t2 => ?_
  refine bounded_bind_dep (jcChIdxOC_bounded t2 prm.nQ prm.nn) (jcChIdxOC_len t2 prm.nQ prm.nn) fun ci hci => ?_
  split
  · trivial
  rename_i idx t3
  split
  · trivial
  refine OC.Bounded.mono (OC.Bounded.bind (colsCheckOC_bounded lo tag root rows r.1 _ _ op.columns idx hd) fun e =>
    ret_bounded (I := QB L) (O := Dig) _ 0) ?_
  have := hci _ rfl
  have h2 := Nat.mul_le_mul_right (lo.bd + Nat.log2 prm.nn) this
  omega

/-- **`pcsAtR lr` by queries** (the stage parameters' `A`/`H` check and the input-token endpoint's). -/
def pcsAtOC (tag : MTag) (logN lr' q : ℕ) (root : Dig) (rows : ℕ) (cl : List Block.ZClaim) (o : Block.OpeningZk)
    (t : Tr) : OC (QB L) Dig (Except String Tr) :=
  (pcsVerifyOC lo tag ⟨logN, 2 ^ lr', q, q⟩ (cosetPt (rootFp (logN + lr'))) (colEncLag (rootFp logN) (2 ^ logN) q)
      root rows logN (cl.map toZClaim) (toOZ o) t).bind fun e =>
    .ret (mapErr (pcsErrMsg o (groupZclaims (cl.map toZClaim) rows logN).length (logN + lr')) e)

theorem pcsAtOC_run (G : QB L → Dig) (tag : MTag) (logN lr' q : ℕ) (root : Dig) (rows : ℕ) (cl : List Block.ZClaim)
    (o : Block.OpeningZk) (t : Tr) :
    (pcsAtOC lo tag logN lr' q root rows cl o t).run G = pcsAtR lr tag logN lr' q (liftH G) root rows cl o t := by
  unfold pcsAtOC pcsAtR
  rw [OC.run_bind, pcsVerifyOC_run]
  rfl

theorem pcsAtOC_bounded (tag : MTag) (logN lr' q : ℕ) (root : Dig) (rows : ℕ) (cl : List Block.ZClaim)
    (o : Block.OpeningZk) (t : Tr) :
    (pcsAtOC lo tag logN lr' q root rows cl o t).Bounded
      (pcsVB lo.bd ⟨logN, 2 ^ lr', q, q⟩ rows (cl.map toZClaim) + 0) :=
  OC.Bounded.bind (pcsVerifyOC_bounded lo _ _ _ _ _ _ _ _ _ t) fun _ => ret_bounded (I := QB L) (O := Dig) _ 0

end Pcs

/-! ## 3. Non-vacuity -/

section NonVac

/-- **Failure fixture**: a column whose index differs from the drawn one is refused with no query. -/
theorem ncPcsCols_refused (tag : MTag) (root : Dig) (rows : ℕ) (rhos : List (List Fp2)) (evAt : ℕ → List Fp2)
    (col : List Fp) (salt : Dig) (path : List Dig) (cs : List OCol) (ws : List ℕ) :
    colsCheckOC (lrV2OC (L := 64)) tag root rows rhos evAt ((0, col, salt, path) :: cs) (1 :: ws)
      = .ret (some (.colIndex 0 1)) := by
  rw [colsCheckOC]
  rfl

/-- **Fixture**: an empty column list accepts with no query. -/
theorem ncPcsCols_empty (tag : MTag) (root : Dig) (rows : ℕ) (rhos : List (List Fp2)) (evAt : ℕ → List Fp2)
    (ws : List ℕ) : colsCheckOC (lrV2OC (L := 64)) tag root rows rhos evAt [] ws = .ret none := by
  rw [colsCheckOC]

noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := MTag × Dig
  premises p := p.2 = zeroDig
  honestAccepts p := (∀ (rows : ℕ) (rhos : List (List Fp2)) (evAt : ℕ → List Fp2) (ws : List ℕ),
      colsCheckOC (lrV2OC (L := 64)) p.1 p.2 rows rhos evAt [] ws = .ret none)
    ∧ ∀ (rows : ℕ) (rhos : List (List Fp2)) (evAt : ℕ → List Fp2) (col : List Fp) (salt : Dig) (path : List Dig),
      colsCheckOC (lrV2OC (L := 64)) p.1 p.2 rows rhos evAt [(0, col, salt, path)] [1] = .ret (some (.colIndex 0 1))

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(⟨none, none, none⟩, zeroDig), rfl, fun rows rhos evAt ws => ncPcsCols_empty _ _ rows rhos evAt ws,
    fun rows rhos evAt col salt path => ncPcsCols_refused _ _ rows rhos evAt col salt path [] []⟩

end NonVac

end ZK60.Lib.SegmentRun.JPrivacy.QLEpV
