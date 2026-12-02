/-
D63 for profile J (`w16b6j-dev-v1`), lane J6, MILESTONE 1, part 2: **one J block's knowledge statement on J's
block verifier's acceptance** (the `block_knowledge_acc` / `BlockW16U1Done` analogue at the level of the block
verifier), with the tower's term split into the FIRST RUNG (abstract, D89: an explicit hypothesis) and the later
rungs, and the tower's numbers against the /2 allowance (J2's `provedLater` and the accounting's first-rung share).

**The statement** (`jblock_knowledge_acc`). For any block shape, any extraction `xtE` of the block's planes from the
prover's log (cut at the roots), any claim and `M` semantics `csX`, `msX` and any slot polynomials `F`: the
probability that J's block verifier ACCEPTS (`JBlockAcc`: `jBlockVerify` on the code's transcript after a header of
`hdrLen` operations) while the extracted planes do NOT satisfy `BlockSat` is at most
`εfirst + εlater + εM + εend + εsc + εrel + εlk`. Each term bounds a named event on `JAccW`, which is J's
acceptance together with the W16R2 slot run that `jBlockVerify_ok` (`JBlockVerify.lean`) extracts from it:
* `εfirst` (**the first rung, D89, explicit**): the tower accepts, the first rung's pending claim on W2 is true of
  the extracted W2 message (`W2Good`), yet some claim the tower was handed (A's claims, H's claims, the LogUp
  identity) is false of the extracted source (`TowerTrue`);
* `εlater`: the tower accepts while the pending W2 claim is false (J2's later rungs: `provedLater`, round by round;
  the Fiat–Shamir lift is not done);
* `εM`: some `M` functional is false (`M` is W16R2's `mask_verify_tagged` on W16R2's functionals);
* `εend` (**run level**, as W16R2's `hEnd`): some IO claim of the W16R2 slot run is false; in J these terminals are
  the census records, discharged by J's census and J's tower at the end of the run (J7);
* `εsc`: the claims and `M` hold but some slot's claimed sum is not its cube sum (W16R2's
  `block_terminal_knowledge_pos` on W16R2's header; on J's header it is PROVED in `JBlockFS.lean`, whose
  `jblock_knowledge` is this statement with `εsc` discharged);
* `εrel`, `εlk`: the relations or the lookups fail with the claims, `M` and the claimed sums true (as W16R2's).

What is reused unchanged (the circuit layer, J1's record item 11): `OpenTrue`, `ClaimsTrue`, `MTrue`, the slot
records and `seenOf`, and `ZK60.Layout.blockSat_of_slots` (`W16Rels ∧ W16Lookups → BlockSat`).

**The numbers** (`tower_eps_le`, `blockTowerV2_eps_le`): if the first rung's term is at most the accounting's
first-rung share (`firstShare`: two δ/2 column terms and one line per fold round, the terms D89 may change) and the
later rungs' term at most J2's proved `provedLater`, the tower's two terms together are within the /2 block tower's
whole allowance (`2^-104.01`, `block_compact.rs:184-189`, `:205-215`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.JBlockVerify
import ZK60Formal.B6bTowerSound
import ZK60Formal.OpenKnowBlock
import ZK60Formal.RelW16Block

set_option autoImplicit false

namespace ZK60.J.Blk

open ZK60.Sound
open ZK60.Exec
open ZK60.Exec.Block
open ZK60.Circuit (gP GF)
open ZK60.B6b (TowerGeom Rung blockTowerV2)
open scoped ENNReal

/-! ## J's acceptance as an event -/

section Acc

variable {L : ℕ}

/-- J's block's output: the header, the compact opening's bytes, and the core. -/
abbrev JOut := (List Op × Option (List UInt8)) × Core

/-- **J's block verifier accepts** on the code's transcript after a header of `hdrLen` operations (each hash input of
at most `L` bytes). -/
def JBlockAcc {SrcC FP : Type} (key : Option Dig) (domain : List UInt8) (J : JParams SrcC FP) (k hdrLen : ℕ)
    (G : QB L → Dig) (out : JOut) : Prop :=
  out.1.1.length = hdrLen ∧ (∀ op ∈ out.1.1, op.len ≤ L)
    ∧ ∃ ios t', jBlockVerify (liftH G) J k out.2 out.1.2
      (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) out.1.1) = some (ios, t')

/-- **J's acceptance with its W16R2 slot run**: `JBlockAcc`, the LogUp challenges `bga` of J's header, the W16R2 slot
loop on J's header transcript with records `rs` and accumulator `acc`, `M`'s test on `acc`'s functionals, and the
tower on `acc`'s A and H claim lists. -/
def JAccW {SrcC FP : Type} (key : Option Dig) (domain : List UInt8) (J : JParams SrcC FP) (k hdrLen : ℕ)
    (G : QB L → Dig) (out : JOut) (bga : Fp2 × Fp2 × Fp2) (rs : List SlotRec) (acc : Acc) : Prop :=
  JBlockAcc key domain J k hdrLen G out
    ∧ bga = (jBga (liftH G) J out.2 (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) out.1.1)).1
    ∧ ∃ t4 t5 bytes t', slotsLoop (liftH G) J.P bga.1 bga.2.1 bga.2.2 [] 0 out.2.slots {}
        (jHdr (liftH G) J out.2 (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) out.1.1)) = .ok (rs, acc, t4)
      ∧ (acc.fs ++ acc.hostFs).length = J.P.nFunctionals
      ∧ J.P.maskVerify (liftH G) out.2.maskRoot (acc.fs ++ acc.hostFs) out.2.maskOpen t4 = .ok t5
      ∧ out.1.2 = some bytes
      ∧ towerStep (liftH G) J out.2.aRoot out.2.hRoot acc.claims.a (acc.claims.h ++ [J.P.logupSumClaim]) bytes t5
        = some t'

/-- **Every acceptance has its W16R2 slot run** (`jBlockVerify_ok`). -/
theorem jAccW_of {SrcC FP : Type} (key : Option Dig) (domain : List UInt8) (J : JParams SrcC FP) (k hdrLen : ℕ)
    (G : QB L → Dig) (out : JOut) (h : JBlockAcc key domain J k hdrLen G out) :
    ∃ bga rs acc, JAccW key domain J k hdrLen G out bga rs acc := by
  obtain ⟨hl, hfit, ios, t', hv⟩ := h
  obtain ⟨-, -, -, -, -, -, bytes, recs, accJ, acc, t4, t5, hb, -, hW, he, -, -, hcnt, hm, ht, -, -⟩ :=
    jBlockVerify_ok (liftH G) J k out.2 out.1.2 _ ios t' hv
  exact ⟨_, recs, acc, ⟨hl, hfit, ios, t', hv⟩, rfl, t4, t5, bytes, t', hW, hcnt, hm, hb, ht⟩

end Acc

/-! ## The claims the tower is handed, and the rest -/

section Claims

variable {K : Type} [Field K] [Algebra GF K]

/-- **The claims J's tower is handed are true**: A's claims, H's claims and the LogUp identity (`ac`,
`hc ++ [logupSumClaim]`, `protocol.rs:4559`, `:4563`). -/
def TowerTrue (U : K) (P : BlockParams) (cs : Cm → Block.ZClaim → K) (acc : Acc) : Prop :=
  (∀ c ∈ acc.claims.a, cs .a c = c.value.toK U) ∧ (∀ c ∈ acc.claims.h, cs .h c = c.value.toK U)
    ∧ cs .h P.logupSumClaim = P.logupSumClaim.value.toK U

/-- **The IO claims of the W16R2 slot run are true** (in J: the census records, discharged at run level). -/
def IOTrue (U : K) (cs : Cm → Block.ZClaim → K) (acc : Acc) : Prop :=
  (∀ c ∈ acc.claims.inp, cs .inp c = c.value.toK U) ∧ (∀ c ∈ acc.claims.out, cs .out c = c.value.toK U)

/-- W16R2's `OpenTrue` is exactly the tower's claims, the IO claims and `M`. -/
theorem openTrue_iff (U : K) (P : BlockParams) (cs : Cm → Block.ZClaim → K) (ms : List (ℕ × List Fp2) → K)
    (acc : Acc) :
    OpenTrue U P cs ms acc ↔ TowerTrue U P cs acc ∧ IOTrue U cs acc ∧ MTrue U ms (acc.fs ++ acc.hostFs) := by
  constructor
  · rintro ⟨hc, hm, hl⟩
    exact ⟨⟨fun c h => hc .a c h, fun c h => hc .h c h, hl⟩,
      ⟨fun c h => hc .inp c h, fun c h => hc .out c h⟩, hm⟩
  · rintro ⟨⟨ha, hh, hl⟩, ⟨hi, ho⟩, hm⟩
    refine ⟨?_, hm, hl⟩
    intro cm c hc
    cases cm
    · exact ha c hc
    · exact hh c hc
    · exact hi c hc
    · exact ho c hc

end Claims

/-! ## One J block's knowledge statement -/

section Know

variable {K : Type} [Field K] [Algebra GF K] {L : ℕ}
variable {S : ZK60.Block.BlockShape} {Ct Cw Cg Cj Cd Cf : Type} [Fintype Ct] [Fintype Cw] [Fintype Cg] [Fintype Cj]
  [Fintype Cd] [Fintype Cf] [DecidableEq Ct] [DecidableEq Cw] [DecidableEq Cg] [DecidableEq Cj] [DecidableEq Cd]
  [DecidableEq Cf]

/-- **One J block's knowledge statement on J's block verifier's acceptance** (D63 lane J6; the J analogue of
`block_knowledge_acc`). The first rung (D89) enters only through `hFirst`, an explicit hypothesis. -/
theorem jblock_knowledge_acc {SrcC FP : Type} (U : K) (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)
    (J : JParams SrcC FP) (k hdrLen : ℕ)
    (F : Cuts3 L → RootsO → (k : ℕ) → Seen → (Fin ((slotShape J.P k).1 + (slotShape J.P k).2.1) → K) → K)
    (csX : Cuts3 L → RootsO → Cm → Block.ZClaim → K) (msX : Cuts3 L → RootsO → List (ℕ × List Fp2) → K)
    (Pb : ZK60.Block.BlockPublic S) (Lay : ZK60.Layout.W16Layout S Ct Cw Cg Cj Cd Cf)
    (B : ZK60.Layout.W16Pub S Pb Lay) (fams : List (ℕ × ℕ)) (hF : ZK60.Circuit.FamsOK fams)
    (hW : ZK60.Layout.W16Widths S fams) (h24 : S.h24 = true)
    (xtE : Cuts3 L → RootsO → ZK60.Layout.W16Data Ct Cw Cg Cj Cd Cf)
    (A : OC (QB L) Dig JOut)
    -- the first rung's pending W2 claim is true of the extracted W2 message (abstract, D89)
    (W2Good : (QB L → Dig) → Prop)
    (εfirst εlater εM εend εsc εrel εlk : ℝ≥0∞)
    -- the tower: the FIRST RUNG (D89; explicit hypothesis) and the later rungs (J2)
    (hFirst : prH (fun G : QB L → Dig => ∃ bga rs acc, JAccW key domain J k hdrLen G (A.run G) bga rs acc
      ∧ W2Good G ∧ ¬ TowerTrue U J.P (csX (cutsOf key domain hs hL A G) (rootsOf (A.run G).2)) acc) ≤ εfirst)
    (hLater : prH (fun G : QB L → Dig => ∃ bga rs acc, JAccW key domain J k hdrLen G (A.run G) bga rs acc
      ∧ ¬ W2Good G) ≤ εlater)
    -- M (W16R2's test)
    (hM : prH (fun G : QB L → Dig => ∃ bga rs acc, JAccW key domain J k hdrLen G (A.run G) bga rs acc
      ∧ ¬ MTrue U (msX (cutsOf key domain hs hL A G) (rootsOf (A.run G).2)) (acc.fs ++ acc.hostFs)) ≤ εM)
    -- the IO terminals (run level: J's census and J's tower, J7)
    (hEnd : prH (fun G : QB L → Dig => ∃ bga rs acc, JAccW key domain J k hdrLen G (A.run G) bga rs acc
      ∧ ¬ IOTrue U (csX (cutsOf key domain hs hL A G) (rootsOf (A.run G).2)) acc) ≤ εend)
    -- the slots' sumchecks on J's header
    (hSc : prH (fun G : QB L → Dig => ∃ bga rs acc, JAccW key domain J k hdrLen G (A.run G) bga rs acc
      ∧ OpenTrue U J.P (csX (cutsOf key domain hs hL A G) (rootsOf (A.run G).2))
          (msX (cutsOf key domain hs hL A G) (rootsOf (A.run G).2)) acc
      ∧ ¬ (∀ j r, rs[j]? = some r → r.claimed.toK U
          = cubeSum (F (cutsOf key domain hs hL A G) (rootsOf (A.run G).2) j (seenOf bga rs j)))) ≤ εsc)
    -- the relations and the lookups (the circuit layer)
    (hRel : prH (fun G : QB L → Dig => ∃ bga rs acc, JAccW key domain J k hdrLen G (A.run G) bga rs acc
      ∧ OpenTrue U J.P (csX (cutsOf key domain hs hL A G) (rootsOf (A.run G).2))
          (msX (cutsOf key domain hs hL A G) (rootsOf (A.run G).2)) acc
      ∧ (∀ j r, rs[j]? = some r → r.claimed.toK U
          = cubeSum (F (cutsOf key domain hs hL A G) (rootsOf (A.run G).2) j (seenOf bga rs j)))
      ∧ ¬ ZK60.Layout.W16Rels S Pb Lay B (xtE (cutsOf key domain hs hL A G) (rootsOf (A.run G).2))) ≤ εrel)
    (hLk : prH (fun G : QB L → Dig => ∃ bga rs acc, JAccW key domain J k hdrLen G (A.run G) bga rs acc
      ∧ OpenTrue U J.P (csX (cutsOf key domain hs hL A G) (rootsOf (A.run G).2))
          (msX (cutsOf key domain hs hL A G) (rootsOf (A.run G).2)) acc
      ∧ (∀ j r, rs[j]? = some r → r.claimed.toK U
          = cubeSum (F (cutsOf key domain hs hL A G) (rootsOf (A.run G).2) j (seenOf bga rs j)))
      ∧ ¬ ZK60.Layout.W16Lookups S Pb Lay B (xtE (cutsOf key domain hs hL A G) (rootsOf (A.run G).2)) fams)
      ≤ εlk) :
    prH (fun G : QB L → Dig => JBlockAcc key domain J k hdrLen G (A.run G)
        ∧ ¬ ZK60.Block.BlockSat Pb
          (fun p => (xtE (cutsOf key domain hs hL A G) (rootsOf (A.run G).2)).X (Lay.dPos p))
          (fun p => (xtE (cutsOf key domain hs hL A G) (rootsOf (A.run G).2)).X2 (Lay.dPos p))
          (ZK60.Layout.toWit Lay (xtE (cutsOf key domain hs hL A G) (rootsOf (A.run G).2))))
      ≤ εfirst + εlater + εM + εend + εsc + εrel + εlk := by
  refine le_trans (MeasureTheory.measure_mono ?_)
    ((MeasureTheory.measure_union_le _ _).trans (add_le_add
      ((MeasureTheory.measure_union_le _ _).trans (add_le_add
        ((MeasureTheory.measure_union_le _ _).trans (add_le_add
          ((MeasureTheory.measure_union_le _ _).trans (add_le_add
            ((MeasureTheory.measure_union_le _ _).trans (add_le_add
              ((MeasureTheory.measure_union_le _ _).trans (add_le_add hFirst hLater)) hM)) hEnd)) hSc)) hRel)) hLk))
  intro G hG
  rw [Set.mem_ofPred_eq] at hG
  obtain ⟨hacc, hns⟩ := hG
  obtain ⟨bga, rs, acc, hw⟩ := jAccW_of key domain J k hdrLen G (A.run G) hacc
  by_cases hw2 : W2Good G
  · by_cases ht : TowerTrue U J.P (csX (cutsOf key domain hs hL A G) (rootsOf (A.run G).2)) acc
    · by_cases hm : MTrue U (msX (cutsOf key domain hs hL A G) (rootsOf (A.run G).2)) (acc.fs ++ acc.hostFs)
      · by_cases hio : IOTrue U (csX (cutsOf key domain hs hL A G) (rootsOf (A.run G).2)) acc
        · have ho := (openTrue_iff U J.P _ _ acc).mpr ⟨ht, hio, hm⟩
          by_cases hcl : ∀ j r, rs[j]? = some r → r.claimed.toK U
              = cubeSum (F (cutsOf key domain hs hL A G) (rootsOf (A.run G).2) j (seenOf bga rs j))
          · by_cases hrel : ZK60.Layout.W16Rels S Pb Lay B (xtE (cutsOf key domain hs hL A G) (rootsOf (A.run G).2))
            · by_cases hlk : ZK60.Layout.W16Lookups S Pb Lay B
                  (xtE (cutsOf key domain hs hL A G) (rootsOf (A.run G).2)) fams
              · exact absurd (ZK60.Layout.blockSat_of_slots Pb Lay B _ fams hF hW h24 hrel hlk) hns
              · exact Or.inr ⟨bga, rs, acc, hw, ho, hcl, hlk⟩
            · exact Or.inl (Or.inr ⟨bga, rs, acc, hw, ho, hcl, hrel⟩)
          · exact Or.inl (Or.inl (Or.inr ⟨bga, rs, acc, hw, ho, hcl⟩))
        · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨bga, rs, acc, hw, hio⟩)))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨bga, rs, acc, hw, hm⟩))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨bga, rs, acc, hw, hw2, ht⟩)))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨bga, rs, acc, hw, hw2⟩)))))

end Know

/-! ## The tower's two terms against the /2 allowance -/

section Numbers

/-- **The accounting's first-rung share** (D89 may change it): two δ/2 column terms and one line per fold round of
the first rung (`TowerGeom.allowance_split`). -/
def firstShare (g : TowerGeom) (fieldSq : ℚ) : ℚ :=
  2 * g.first.columnMiss + ((g.first.foldRounds * 2 ^ g.first.codeLog : ℕ) : ℚ) / fieldSq

/-- The first-rung share plus J2's proved later-rung terms are within the whole allowance. -/
theorem firstShare_add_provedLater_le (g : TowerGeom) {fieldSq : ℚ} (hf : 0 < fieldSq)
    (hmiss : ∀ r ∈ g.mids, 2 / fieldSq ≤ r.columnMiss) :
    firstShare g fieldSq + g.provedLater fieldSq ≤ g.allowance fieldSq := by
  rw [g.allowance_split]
  have h1 := g.provedLater_le hmiss
  have h4 : 0 ≤ (4096 : ℚ) / fieldSq := by positivity
  unfold firstShare
  linarith

theorem rung_columnMiss_nonneg (r : Rung) (h : r.radius + 1 ≤ 2 ^ r.codeLog) : 0 ≤ r.columnMiss := by
  rw [r.columnMiss_eq h]
  positivity

theorem firstShare_nonneg (g : TowerGeom) {fieldSq : ℚ} (hf : 0 < fieldSq)
    (h : g.first.radius + 1 ≤ 2 ^ g.first.codeLog) : 0 ≤ firstShare g fieldSq := by
  have := rung_columnMiss_nonneg g.first h
  unfold firstShare
  positivity

theorem provedLater_nonneg (g : TowerGeom) {fieldSq : ℚ} (hf : 0 < fieldSq)
    (hmid : ∀ r ∈ g.mids, r.radius + 1 ≤ 2 ^ r.codeLog) (hb : g.base.radius + 1 ≤ 2 ^ g.base.codeLog) :
    0 ≤ g.provedLater fieldSq := by
  unfold TowerGeom.provedLater
  have hs : 0 ≤ (g.mids.map fun r => r.laterErr fieldSq).sum := by
    apply List.sum_nonneg
    intro x hx
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
    have := rung_columnMiss_nonneg r (hmid r hr)
    unfold Rung.laterErr
    positivity
  have := rung_columnMiss_nonneg g.base hb
  unfold Rung.baseErr
  positivity

/-- **The tower's two terms within the allowance**: if the first rung's term is at most the accounting's first-rung
share and the later rungs' term at most J2's `provedLater`, their sum is at most the tower's whole allowance. -/
theorem tower_eps_le (g : TowerGeom) {fieldSq : ℚ} (hf : 0 < fieldSq)
    (hmiss : ∀ r ∈ g.mids, 2 / fieldSq ≤ r.columnMiss) (h0F : 0 ≤ firstShare g fieldSq)
    (h0L : 0 ≤ g.provedLater fieldSq) (εF εL : ℝ≥0∞)
    (hεF : εF ≤ ENNReal.ofReal (firstShare g fieldSq : ℝ))
    (hεL : εL ≤ ENNReal.ofReal (g.provedLater fieldSq : ℝ)) :
    εF + εL ≤ ENNReal.ofReal (g.allowance fieldSq : ℝ) := by
  have hq := firstShare_add_provedLater_le g hf hmiss
  have hr : (firstShare g fieldSq : ℝ) + (g.provedLater fieldSq : ℝ) ≤ (g.allowance fieldSq : ℝ) := by
    exact_mod_cast hq
  calc εF + εL ≤ ENNReal.ofReal (firstShare g fieldSq : ℝ) + ENNReal.ofReal (g.provedLater fieldSq : ℝ) :=
        add_le_add hεF hεL
    _ = ENNReal.ofReal ((firstShare g fieldSq : ℝ) + (g.provedLater fieldSq : ℝ)) :=
        (ENNReal.ofReal_add (by exact_mod_cast h0F) (by exact_mod_cast h0L)).symm
    _ ≤ ENNReal.ofReal (g.allowance fieldSq : ℝ) := ENNReal.ofReal_le_ofReal hr

/-- **The installed /2 block tower** (`2^-104.01` per block, J1's C10): the first-rung term within the accounting's
first-rung share and the later rungs' term within J2's proved sum give the whole allowance. -/
theorem blockTowerV2_eps_le (εF εL : ℝ≥0∞)
    (hεF : εF ≤ ENNReal.ofReal (firstShare blockTowerV2 ((gP : ℚ) ^ 2) : ℝ))
    (hεL : εL ≤ ENNReal.ofReal (blockTowerV2.provedLater ((gP : ℚ) ^ 2) : ℝ)) :
    εF + εL ≤ ENNReal.ofReal (blockTowerV2.allowance ((gP : ℚ) ^ 2) : ℝ) := by
  have hf : (0 : ℚ) < (gP : ℚ) ^ 2 := by positivity
  have hmids : ∀ r ∈ blockTowerV2.mids, r.radius + 1 ≤ 2 ^ r.codeLog := by
    intro r hr
    simp only [blockTowerV2, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> decide
  refine tower_eps_le blockTowerV2 hf ?_ (firstShare_nonneg _ hf (by decide))
    (provedLater_nonneg _ hf hmids (by decide)) εF εL hεF hεL
  intro r hr
  simp only [blockTowerV2, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact ZK60.B6b.w2V2.two_div_le_columnMiss _ (by norm_num) (by decide) (by decide)
  · exact ZK60.B6b.w3V2.two_div_le_columnMiss _ (by norm_num) (by decide) (by decide)

end Numbers

end ZK60.J.Blk
