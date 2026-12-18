/-
Route (b1), piece [D]: the tower draw readers, read off the fixed-schedule answer vector.

* `chAt u p`: the challenge squeezed at answer position `p` (`challengeFp2Of (u p)`, lifted to `shdP_K`); `idxAt`,
  `idxFin`: the query positions decoded from the `(n + 3) / 4` squeezes of `chIdxFixedProg` at `p`.
* `rungAt`: the draws of one folded rung from its four positions (batching draw `eps`, fold rounds, query squeezes,
  `draws` block: scalar `sig`, then `(a, u)` per position); `laterAt`, `baseLam`, `baseIdx`, `suffixW3Off`, `suffixBaseOff` at the
  layouts of `B1TowerSuffix.laterRungSchedJ`, `baseLineSchedJ`, `suffixSchedJ`.
* `jointFirstEps` .. `jointSuffixPos`, `blkFirstEps` .. `blkSuffixPos`: the first rung's positions at the layouts of
  `B1TowerJnt.jointTowerSchedGen` and `B1TowerBlk.blockTowerSchedGen`; `jointIdxPos_eq`, `jointSuffixPos_eq`,
  `blkIdxPos_eq`, `blkSuffixPos_eq` tie them to the programs' own offsets.
* The batch weight table `w` is NOT a draw: it is `initialWeights` of the batched claim terms. **`claimBatch_snd`**: on
  success `claimBatch`'s terms are `batchTerms` of the claims' terms and the draws alone, so **`batchW_values`**: two
  claim lists with the same terms give the same table, whatever their values (`claimBatch` reads a value only in its
  canonicity guard).
* **`jointDrawsAt u b terms`**, **`blkDrawsAt k u b src`**: the parameter library's joint / block draw records at the
  tower base `b`; `jointBase`, `blkBase k`: the bases in the whole run (`B1ShapeIndep.jOutOpenBase + 389`,
  `jBlkBodyBase k + 1373`).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at a two-claim batch with equal terms and different values the tables
agree, and the joint position offsets match the program's; failure control: changing one term's coefficient changes
the weighted terms.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.ZkSDAsm

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 1024

namespace ZK60.Lib.SegmentRun.JPrivacy.ZkSDRead

open ZK60 ZK60.Exec ZK60.B6b ZK60.B6b.TowerExec
open ZK60.J (blocks sites)
open ZK60.ProtocolClassify (shdP_K shdP_U)
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.ProverTower (initialWeights)
open ZK60.Lib.SegmentRun.JHonest.ProverBlockTower (unionShape)
open ZK60.Lib.SegmentRun.JHonest.TowerBackend (blockFirstGeometry)
open ZK60.Lib.SegmentRun.JHonest.OutWire (shield3bOutJointGeo)
open ZK60.J.Blk (laterV2)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2Keys (jV1OpeningTranscript)
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge (JTreeId)
open ZK60.Lib.SegmentRun.JPrivacy.B1TowerOps (decodeChIdx)
open ZK60.Lib.SegmentRun.JPrivacy.B1TowerSuffix (treePtLen laterRungLen)
open ZK60.Lib.SegmentRun.JPrivacy.B1TowerJnt (jointOuterAbsLen jointTowerIdxDrawLen jointTowerW2Off
  jointTowerFirstIdxOff jointTowerSuffixOff jointTowerFirstTrLen)
open ZK60.Lib.SegmentRun.JPrivacy.B1TowerBlk (blkTowerClaims blockTowerIdxDrawLen blkTowerW2Off
  blkTowerFirstIdxOff blkTowerSuffixOff blkTowerFirstTrLen)
open ZK60.Lib.SegmentRun.JPrivacy.B1ShapeIndep (jOutOpenBase jBlkBodyBase)
open ZK60.Lib.SegmentRun.JPrivacy.PrvParams (RungDraws JointTowerDraws BlkTowerDraws)

/-! ## 1. Reading one answer position -/

/-- **The challenge squeezed at answer position `p`**, in the extension field (`trChallengeFp2Keyed`'s value
`challengeFp2Of` of the squeeze answer). -/
noncomputable def chAt (u : ℕ → Dig) (p : ℕ) : shdP_K := (challengeFp2Of (u p)).toK shdP_U

/-- The `n` query positions below `bound` decoded from the `(n + 3) / 4` squeezes at `p .. ` (`chIdxFixedProg`). -/
def idxAt (u : ℕ → Dig) (p n bound : ℕ) : List ℕ :=
  decodeChIdx bound n ((List.range ((n + 3) / 4)).map fun i => u (p + i))

/-- A position list as a function on `Fin n` into the domain `Fin (2 ^ k)` (positions are already below `2 ^ k`). -/
def idxFin (l : List ℕ) (n k : ℕ) : Fin n → Fin (2 ^ k) :=
  fun t => ⟨l.getD t.val 0 % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩

theorem idxFin_val (l : List ℕ) (n k : ℕ) (t : Fin n) (h : l.getD t.val 0 < 2 ^ k) :
    (idxFin l n k t).val = l.getD t.val 0 := Nat.mod_eq_of_lt h

/-! ## 2. One rung's draws -/

/-- **The draws of one folded rung** from its positions: `eps` at `pe`, fold round `j`'s point at `pf + 2 j + 1` (each
round absorbs, then squeezes; round order, the top row bit first), the queries from the squeezes at `pi`, and the
`draws` block at `pd` (an absorb, the scalar `sig`, then `a`, `u` per position). -/
noncomputable def rungAt (a : Rung) (u : ℕ → Dig) (pe pf pi pd : ℕ) : RungDraws a where
  eps := chAt u pe
  rho := fun j => chAt u (pf + 2 * j + 1)
  s := idxFin (idxAt u pi a.checks (2 ^ a.codeLog)) a.checks a.codeLog
  sig := chAt u (pd + 1)
  al := fun t => chAt u (pd + 2 + 2 * t.val)
  be := fun t => chAt u (pd + 3 + 2 * t.val)

/-- The query-squeeze offset of a later rung (`laterRungSchedJ`'s `b5 - base`). -/
def laterIdxOff (src : Shp) (tidNxt : JTreeId) : ℕ := 6 + 2 * src.rowVars + treePtLen tidNxt + 1

/-- The `draws` offset of a later rung (`laterRungSchedJ`'s `b7 - base`). -/
def laterDrawOff (src : Shp) (tidNxt : JTreeId) : ℕ :=
  laterIdxOff src tidNxt + (src.checks + 3) / 4 + (1 + 2 * src.checks)

/-- **A later rung's draws at base `b`** (`laterRungSchedJ`: five absorbs, `eps`, the fold, the next tree, the bind
absorb, the query squeezes, the `T3` absorbs, `draws`). -/
noncomputable def laterAt (a : Rung) (src : Shp) (tidNxt : JTreeId) (u : ℕ → Dig) (b : ℕ) : RungDraws a :=
  rungAt a u (b + 5) (b + 6) (b + laterIdxOff src tidNxt) (b + laterDrawOff src tidNxt)

/-- The `λ` draw of the base line at base `b` (`baseLineSchedJ`: the mask tree, four absorbs, then `λ`). -/
noncomputable def baseLam (tidMask : JTreeId) (u : ℕ → Dig) (b : ℕ) : shdP_K :=
  chAt u (b + treePtLen tidMask + 4)

/-- The base line's queries at base `b` (after `λ` and two response absorbs). -/
def baseIdx (s : Shp) (tidMask : JTreeId) (u : ℕ → Dig) (b : ℕ) (n k : ℕ) : Fin n → Fin (2 ^ k) :=
  idxFin (idxAt u (b + treePtLen tidMask + 7) s.checks s.domain) n k

/-- The W3 rung's base inside a suffix at `b` (`suffixSchedJ`'s `b1`). -/
def suffixW3Off (G : LaterGeo) (tid3 : JTreeId) : ℕ := laterRungLen ⟨G.w2, G.w3⟩ tid3

/-- The base line's base inside a suffix at `b` (`suffixSchedJ`'s `b2`). -/
def suffixBaseOff (G : LaterGeo) (tid3 tid4 : JTreeId) : ℕ :=
  suffixW3Off G tid3 + laterRungLen ⟨G.w3, G.w4⟩ tid4

/-! ## 3. The first rungs' positions -/

section Joint

/-- The joint source shape. -/
def gJ : Shp := shield3bOutJointGeo.src

/-- Joint site `i`'s batching draw (`jointTowerBindSchedJ`: the outer absorbs, then one squeeze per site). -/
def jointBatPos (b : ℕ) (i : ℕ) : ℕ := b + jointOuterAbsLen + i

/-- The joint first rung's `eps` (`jointTowerPrepSchedJ`: nine head absorbs, then `eps`). -/
def jointFirstEps (b : ℕ) : ℕ := b + (jointOuterAbsLen + sites) + 9

/-- The joint first rung's fold base. -/
def jointFirstFold (b : ℕ) : ℕ := b + (jointOuterAbsLen + sites) + 10

/-- The joint first rung's query squeezes (after the fold, the W2 tree and the bind absorb). -/
def jointIdxPos (b : ℕ) : ℕ := jointFirstFold b + 2 * gJ.rowVars + treePtLen (.inr .jointW2) + 1

/-- The joint first rung's `draws` block. -/
def jointDrawPos (b : ℕ) : ℕ := jointIdxPos b + (gJ.checks + 3) / 4 + (1 + 2 * gJ.checks)

/-- The joint suffix base (`jointTowerSchedGen`'s `b4`). -/
def jointSuffixPos (b : ℕ) : ℕ :=
  jointFirstFold b + (2 * gJ.rowVars + treePtLen (.inr .jointW2)) + jointTowerIdxDrawLen gJ.checks

theorem jointIdxPos_eq (b : ℕ) : jointIdxPos b = b + jointTowerFirstIdxOff := by
  unfold jointIdxPos jointFirstFold jointTowerFirstIdxOff jointTowerW2Off gJ
  omega

theorem jointSuffixPos_eq (b : ℕ) : jointSuffixPos b = b + jointTowerSuffixOff := by
  unfold jointSuffixPos jointFirstFold jointTowerSuffixOff jointTowerFirstTrLen gJ
  omega

end Joint

section Blk

/-- The block first rung's geometry. -/
def gB : FirstGeo := blockFirstGeometry jV1OpeningTranscript 21

/-- Block claim `i`'s batching draw (`blockTowerBindSchedJ`: four absorbs, then one squeeze per claim). -/
def blkBatPos (b : ℕ) (i : ℕ) : ℕ := b + 4 + i

/-- The block first rung's `eps` (`blockTowerPrepSchedJ`: anchor 2, context 3, head 11 absorbs, then `eps`). -/
def blkFirstEps (b : ℕ) : ℕ := b + (4 + blkTowerClaims) + 16

/-- The block first rung's fold base. -/
def blkFirstFold (b : ℕ) : ℕ := b + (4 + blkTowerClaims) + 17

/-- The block first rung's query squeezes. -/
def blkIdxPos (k : Fin blocks) (b : ℕ) : ℕ := blkFirstFold b + 2 * gB.k + treePtLen (.inr (.blkW2 k)) + 1

/-- The block first rung's `draws` block. -/
def blkDrawPos (k : Fin blocks) (b : ℕ) : ℕ := blkIdxPos k b + (gB.a.checks + 3) / 4 + (1 + 2 * gB.a.checks)

/-- The block suffix base (`blockTowerSchedGen`'s `b4`). -/
def blkSuffixPos (k : Fin blocks) (b : ℕ) : ℕ :=
  blkFirstFold b + (2 * gB.k + treePtLen (.inr (.blkW2 k))) + blockTowerIdxDrawLen gB.a.checks

theorem blkIdxPos_eq (k : Fin blocks) (b : ℕ) : blkIdxPos k b = b + blkTowerFirstIdxOff k := by
  unfold blkIdxPos blkFirstFold blkTowerFirstIdxOff blkTowerW2Off gB
  omega

theorem blkSuffixPos_eq (k : Fin blocks) (b : ℕ) : blkSuffixPos k b = b + blkTowerSuffixOff k := by
  have ha : gB.a = ZK60.J.Blk.shpAV2 := rfl
  unfold blkSuffixPos blkFirstFold blkTowerSuffixOff blkTowerFirstTrLen blockTowerIdxDrawLen
  rw [ha]
  unfold gB
  omega

end Blk

/-! ## 4. The batch weight table: a function of the claims' terms and the draws -/

/-- The claims' terms with their row bases, without values. -/
def termsOnly (groups : List (ℕ × List (List TermJ × Fp2))) : List (ℕ × List (List TermJ)) :=
  groups.map fun g => (g.1, g.2.map Prod.fst)

/-- **The weighted terms of a claim batch from the terms and the draws alone** (`claimBatch`'s second output without
its guards). -/
def batchTerms (groups : List (ℕ × List (List TermJ))) (ws : List Fp2) : List WTerm :=
  (List.zip (groups.flatMap fun g => g.2.map fun ts => (g.1, ts)) ws).flatMap fun p => claimTerms p.1.1 p.2 p.1.2

private theorem zip_map_flatMap {α β γ δ : Type} (f : α → β) (g : β × γ → List δ) :
    ∀ (l : List α) (ws : List γ),
      (List.zip (l.map f) ws).flatMap g = (List.zip l ws).flatMap fun p => g (f p.1, p.2)
  | [], _ => rfl
  | _ :: _, [] => rfl
  | a :: l, w :: ws => by
    simp only [List.map_cons, List.zip_cons_cons, List.flatMap_cons]
    rw [zip_map_flatMap f g l ws]

private theorem flat_terms (groups : List (ℕ × List (List TermJ × Fp2))) :
    (termsOnly groups).flatMap (fun g => g.2.map fun ts => (g.1, ts)) =
      (groups.flatMap fun g => g.2.map fun c => (g.1, c)).map fun c => (c.1, c.2.1) := by
  induction groups with
  | nil => rfl
  | cons g gs ih =>
    simp only [termsOnly, List.map_cons, List.flatMap_cons, List.map_append, List.map_map] at ih ⊢
    rw [ih]
    rfl

/-- **On success, `claimBatch`'s terms are `batchTerms` of the claims' terms and the draws.** -/
theorem claimBatch_snd {k width : ℕ} {az : Bool} {groups : List (ℕ × List (List TermJ × Fp2))}
    {ws : List Fp2} {r : Fp2 × List WTerm} (h : claimBatch k width az groups ws = some r) :
    r.2 = batchTerms (termsOnly groups) ws := by
  unfold claimBatch at h
  simp only [bind, Option.bind_eq_some_iff, guard, pure] at h
  obtain ⟨_, _, _, _, _, _, _, _, h⟩ := h
  rw [← (Option.some.inj h)]
  unfold batchTerms
  rw [flat_terms, zip_map_flatMap]

/-- **The batch weight list** of a claim batch at a shape: `initialWeights` of its terms (`[]` on refusal). -/
def batchWList (g : Shp) (k width : ℕ) (groups : List (ℕ × List (List TermJ × Fp2))) (ws : List Fp2) :
    List Fp2 :=
  (initialWeights g ((claimBatch k width true groups ws).getD (Fp2.zero, [])).2).getD []

/-- **The table does not depend on the claim values**: two claim lists with the same terms, both accepted by
`claimBatch`, give the same weight list. -/
theorem batchW_values (g : Shp) (k width : ℕ) (groups₁ groups₂ : List (ℕ × List (List TermJ × Fp2)))
    (ws : List Fp2) (hT : termsOnly groups₁ = termsOnly groups₂) (r₁ r₂ : Fp2 × List WTerm)
    (h₁ : claimBatch k width true groups₁ ws = some r₁) (h₂ : claimBatch k width true groups₂ ws = some r₂) :
    batchWList g k width groups₁ ws = batchWList g k width groups₂ ws := by
  unfold batchWList
  rw [h₁, h₂, Option.getD_some, Option.getD_some, claimBatch_snd h₁, claimBatch_snd h₂, hT]

/-- The weight list at accepted claims, from the terms alone. -/
theorem batchWList_eq (g : Shp) (k width : ℕ) (groups : List (ℕ × List (List TermJ × Fp2)))
    (ws : List Fp2) (r : Fp2 × List WTerm) (h : claimBatch k width true groups ws = some r) :
    batchWList g k width groups ws = (initialWeights g (batchTerms (termsOnly groups) ws)).getD [] := by
  unfold batchWList
  rw [h, Option.getD_some, claimBatch_snd h]

/-- A weight list as a `rows × width` table in `shdP_K` (row-major, as `initialWeights` lays it out). -/
noncomputable def tableOf (l : List Fp2) (r n : ℕ) : Fin r → Fin n → shdP_K :=
  fun i j => (l.getD (i.val * n + j.val) Fp2.zero).toK shdP_U

/-- **The terms-only weight list** (what `jointDrawsAt` / `blkDrawsAt` use). -/
def termsWList (g : Shp) (groups : List (ℕ × List (List TermJ))) (ws : List Fp2) : List Fp2 :=
  (initialWeights g (batchTerms groups ws)).getD []

/-! ## 5. The draw records -/

/-- `n` scalar draws at consecutive positions, as an `Fp2` list (the `ws` of a bind). -/
def fpAt (u : ℕ → Dig) (p n : ℕ) : List Fp2 := (List.range n).map fun i => challengeFp2Of (u (p + i))

/-- **The joint draw record at tower base `b`** with the joint claims' terms `terms` (one entry per site). -/
noncomputable def jointDrawsAt (u : ℕ → Dig) (b : ℕ) (terms : List (List TermJ)) : JointTowerDraws where
  first := rungAt _ u (jointFirstEps b) (jointFirstFold b) (jointIdxPos b) (jointDrawPos b)
  w2 := laterAt _ shield3bOutJointGeo.later.w2 (.inr .jointW3) u (jointSuffixPos b)
  w3 := laterAt _ shield3bOutJointGeo.later.w3 (.inr .jointW4) u
    (jointSuffixPos b + suffixW3Off shield3bOutJointGeo.later (.inr .jointW3))
  w := tableOf (termsWList gJ [(0, terms)] (fpAt u (jointBatPos b 0) sites)) _ _
  batW := fun i => chAt u (jointBatPos b i.val)
  lam := baseLam (.inr .jointBaseMask) u
    (jointSuffixPos b + suffixBaseOff shield3bOutJointGeo.later (.inr .jointW3) (.inr .jointW4))
  sBase := baseIdx shield3bOutJointGeo.later.w4 (.inr .jointBaseMask) u
    (jointSuffixPos b + suffixBaseOff shield3bOutJointGeo.later (.inr .jointW3) (.inr .jointW4)) _ _

/-- **Block `k`'s draw record at tower base `b`** with its A and H claims' terms. The record's `batW` (`155`
entries) is the first `155` of the `156` claim draws; it is not read by the rungs (`prvBlkRung` / `prvBlkTail`). -/
noncomputable def blkDrawsAt (k : Fin blocks) (u : ℕ → Dig) (b : ℕ)
    (tA tH : List (List TermJ)) : BlkTowerDraws where
  first := rungAt _ u (blkFirstEps b) (blkFirstFold b) (blkIdxPos k b) (blkDrawPos k b)
  w2 := laterAt _ laterV2.w2 (.inr (.blkW3 k)) u (blkSuffixPos k b)
  w3 := laterAt _ laterV2.w3 (.inr (.blkW4 k)) u (blkSuffixPos k b + suffixW3Off laterV2 (.inr (.blkW3 k)))
  w := tableOf (termsWList (unionShape gB) [(0, tA), (gB.a.rows, tH)] (fpAt u (blkBatPos b 0) blkTowerClaims)) _ _
  batW := fun i => chAt u (blkBatPos b i.val)
  lam := baseLam (.inr (.blkBaseMask k)) u
    (blkSuffixPos k b + suffixBaseOff laterV2 (.inr (.blkW3 k)) (.inr (.blkW4 k)))
  sBase := baseIdx laterV2.w4 (.inr (.blkBaseMask k)) u
    (blkSuffixPos k b + suffixBaseOff laterV2 (.inr (.blkW3 k)) (.inr (.blkW4 k))) _ _

/-- The joint tower's base in the whole run (OUT-C's opening phase, then `389` opening points). -/
def jointBase : ℕ := jOutOpenBase + 389

/-- Block `k`'s tower base in the whole run (its body phase, then `1373` points). -/
def blkBase (k : Fin blocks) : ℕ := jBlkBodyBase k + 1373

/-! ## 6. The deployed shapes agree with the parameter library's rungs -/

theorem gJ_fits : gJ.rowVars = ZK60.J.sourceRung.foldRounds ∧ gJ.checks = ZK60.J.sourceRung.checks ∧
    gJ.codeLog = ZK60.J.sourceRung.codeLog ∧ gJ.rows = ZK60.J.sourceRung.rows ∧
    gJ.width = ZK60.J.sourceRung.width := by
  decide

theorem jointLater_fits :
    shield3bOutJointGeo.later.w2.rowVars = ZK60.J.w2.foldRounds ∧
    shield3bOutJointGeo.later.w2.checks = ZK60.J.w2.checks ∧
    shield3bOutJointGeo.later.w3.rowVars = ZK60.J.w3.foldRounds ∧
    shield3bOutJointGeo.later.w3.checks = ZK60.J.w3.checks ∧
    shield3bOutJointGeo.later.w4.checks = ZK60.J.base.checks ∧
    shield3bOutJointGeo.later.w4.codeLog = ZK60.J.base.codeLog := by
  decide

theorem gB_fits : gB.k = firstRungV2.foldRounds ∧ gB.a.checks = firstRungV2.checks ∧
    gB.a.codeLog = firstRungV2.codeLog ∧ (unionShape gB).rows = firstRungV2.rows ∧
    (unionShape gB).width = firstRungV2.width := by
  decide

theorem blkLater_fits :
    laterV2.w2.rowVars = w2V2.foldRounds ∧ laterV2.w2.checks = w2V2.checks ∧
    laterV2.w3.rowVars = w3V2.foldRounds ∧ laterV2.w3.checks = w3V2.checks ∧
    laterV2.w4.checks = baseV2.checks ∧ laterV2.w4.codeLog = baseV2.codeLog := by
  decide

/-! ## 7. Non-vacuity -/

/-- A one-term claim at coefficient `c`. -/
def nvTerm (c : Fp2) : TermJ := ⟨0, 0, 0, c, none⟩

/-- Two claim groups with the same terms and the values `0` and `1`. -/
def nvGroups (x : Fp2) : List (ℕ × List (List TermJ × Fp2)) := [(0, [([nvTerm Fp2.one], x)])]

theorem nv_terms : termsOnly (nvGroups Fp2.zero) = termsOnly (nvGroups Fp2.one) := rfl

/-- Failure control: a different coefficient gives different weighted terms. -/
theorem nv_coef_matters :
    batchTerms [(0, [[nvTerm Fp2.one]])] [Fp2.one] ≠ batchTerms [(0, [[nvTerm Fp2.zero]])] [Fp2.one] := by
  decide

noncomputable def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := termsOnly (nvGroups Fp2.zero) = termsOnly (nvGroups Fp2.one) ∧
    jointIdxPos 0 = jointTowerFirstIdxOff
  honestAccepts _ :=
    batchTerms (termsOnly (nvGroups Fp2.zero)) [Fp2.one] = batchTerms (termsOnly (nvGroups Fp2.one)) [Fp2.one] ∧
    batchTerms [(0, [[nvTerm Fp2.one]])] [Fp2.one] ≠ batchTerms [(0, [[nvTerm Fp2.zero]])] [Fp2.one]

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨(), ⟨nv_terms, by rw [jointIdxPos_eq]; rfl⟩, ⟨by rw [nv_terms], nv_coef_matters⟩⟩

end ZK60.Lib.SegmentRun.JPrivacy.ZkSDRead
