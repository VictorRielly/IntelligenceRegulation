/-
Native token opening weights from generated claims and the actual opening guards.

The claim pair is generated as (c, c*u). Its independence follows from the
token header's nonzero check; the proximity pair follows from the determinant
check. No stage-record equality or abstract weight-independence input is used.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.SolB1DEncoder
import ZK60Formal.HonestShieldZKProgHelpers
import ZK60Formal.Lib.SegmentRun.JHonest.TraceStateRJ

set_option autoImplicit false

namespace ZK60.Lib.SegmentRun.JPrivacy.SolB1DTokenWeights

open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.HonestShield ZK60.ProtocolClassify
open ZK60.Circuit (GF)
open ZK60.Exec.StageV
open ZK60.HonestOpen
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule)
open ZK60.Lib.SegmentRun.JHonest.TraceStateRJ (inInstanceVR)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DEncoder (tokenData)

/-- The generated three-part input-token claim at its actual row width. -/
def tokenClaim (cd cm : Fp2) (pt : List Fp2) (value : Fp2) : Block.ZClaim :=
  ⟨[⟨0, 8, Fp2.one.mul cd, pt⟩,
    ⟨256, 8, cm.mul Fp2.one, pt⟩,
    ⟨512, 8, cm.mul Block.fp2U, pt⟩], value⟩

/-- The actual claim builder has this normal form at the token geometry. -/
theorem buildClaim_token (P : Block.BlockParams) (p : Block.Priv) (pt : List Fp2)
    (cd cm value : Fp2) (hcm : p.cm = .inp) (hs : p.slices = [(0, Fp2.one)])
    (hl : p.log = 8) (hm : p.maskRow = 1) (hep : P.endpointLogN = 8) :
    Block.buildClaim P p pt cd cm value = tokenClaim cd cm pt value := by
  simp [Block.buildClaim, Block.rowLog, hcm, hs, hl, hm, hep, tokenClaim]

/-- The deployed rule-lr input slot uses the token width, not the block width. -/
theorem input_zero_log (lr : LeafRule) (P : JHonest.NativeWiring.ShieldInstance) :
    incElog (inInstanceVR lr P).pub (inInstanceVR lr P).geo.bLogN 0 = 8 := rfl

/-- One-sided normalization at the actual rule-lr input parameters. -/
theorem buildClaim_input_zero (lr : LeafRule) (P : JHonest.NativeWiring.ShieldInstance)
    (cx : IncCtx) (pt : List Fp2) (cd cm value : Fp2) :
    Block.buildClaim
      (atLog ((inInstanceVR lr P).bp cx)
        (incElog (inInstanceVR lr P).pub (inInstanceVR lr P).geo.bLogN 0))
      ⟨.inp, [(0, Fp2.one)], 8, rhoC 0 8, 1, 0⟩ pt cd cm value = tokenClaim cd cm pt value := by
  apply buildClaim_token <;> try rfl

private theorem part_hit (off r : ℕ) (coef : Fp2) (pts : List Fp2)
    (hr : off / 2 ^ 8 = r) (hcan : coef.Canon) :
    (zpartRowWeight ⟨off, 8, coef, pts⟩ 8 r).Canon ∧
      (zpartRowWeight ⟨off, 8, coef, pts⟩ 8 r).toK shdP_U = coef.toK shdP_U := by
  unfold zpartRowWeight
  dsimp only
  have h1 : 2 ^ (8 - 8) = 1 := rfl
  rw [hr, ite_eq_right (by omega : ¬ 8 < 8),
    ite_eq_right (by rw [h1]; omega : ¬ (r < r ∨ r + 2 ^ (8 - 8) ≤ r))]
  have heq : (eqTableMsb (pts.take (8 - 8))).getD (r - r) Fp2.zero = Fp2.one := by
    rw [Nat.sub_self, Nat.sub_self, List.take_zero]
    rfl
  rw [heq]
  cases he : pts.isEmpty
  · rw [ite_eq_right Bool.false_ne_true]
    exact ⟨Fp2.canon_mul _ _, by rw [Fp2.toK_mul shdP_U shdP_hU, Fp2.toK_one, mul_one]⟩
  · rw [ite_eq_left rfl]
    exact ⟨hcan, rfl⟩

private theorem part_miss (off r : ℕ) (coef : Fp2) (pts : List Fp2)
    (hne : off / 2 ^ 8 ≠ r) : zpartRowWeight ⟨off, 8, coef, pts⟩ 8 r = Fp2.zero := by
  unfold zpartRowWeight
  dsimp only
  have h1 : 2 ^ (8 - 8) = 1 := rfl
  rw [ite_eq_right (by omega : ¬ 8 < 8),
    ite_eq_left (by rw [h1]; omega : r < off / 2 ^ 8 ∨ off / 2 ^ 8 + 2 ^ (8 - 8) ≤ r)]

theorem token_weight_one (cd cm : Fp2) (pt : List Fp2) (value : Fp2) :
    (claimWeight 8 (tokenClaim cd cm pt value) 1).toK shdP_U = cm.toK shdP_U := by
  unfold claimWeight tokenClaim
  simp only [List.foldl_cons, List.foldl_nil]
  rw [part_miss 0 1 _ _ (by decide), part_miss 512 1 _ _ (by decide)]
  have ⟨hcan, hval⟩ := part_hit 256 1 (cm.mul Fp2.one) pt (by decide) (Fp2.canon_mul _ _)
  rw [Fp2.toK_add shdP_U _ _ (Fp2.canon_add _ _) Fp2.canon_zero,
    Fp2.toK_add shdP_U _ _ (Fp2.canon_add _ _) hcan,
    Fp2.toK_add shdP_U _ _ Fp2.canon_zero Fp2.canon_zero,
    Fp2.toK_zero shdP_U, hval, Fp2.toK_mul shdP_U shdP_hU, Fp2.toK_one]
  ring

theorem token_weight_two (cd cm : Fp2) (pt : List Fp2) (value : Fp2) :
    (claimWeight 8 (tokenClaim cd cm pt value) 2).toK shdP_U = cm.toK shdP_U * shdP_U := by
  unfold claimWeight tokenClaim
  simp only [List.foldl_cons, List.foldl_nil]
  rw [part_miss 0 2 _ _ (by decide), part_miss 256 2 _ _ (by decide)]
  have ⟨hcan, hval⟩ := part_hit 512 2 (cm.mul Block.fp2U) pt (by decide) (Fp2.canon_mul _ _)
  rw [Fp2.toK_add shdP_U _ _ (Fp2.canon_add _ _) hcan,
    Fp2.toK_add shdP_U _ _ (Fp2.canon_add _ _) Fp2.canon_zero,
    Fp2.toK_add shdP_U _ _ Fp2.canon_zero Fp2.canon_zero,
    Fp2.toK_zero shdP_U, hval, Fp2.toK_mul shdP_U shdP_hU, Block.toK_fp2U shdP_U]
  ring

/-- The actual pure header guard proves the generated mask coefficient nonzero. -/
theorem token_header_nonzero (cd cm : Fp2) (pt : List Fp2) (value : Fp2)
    (hhdr : tokenEpHdrOk [tokenClaim cd cm pt value] 1 256 = true) :
    cm.toK shdP_U ≠ 0 := by
  have hcmNz : (cm.mul Fp2.one).isZero = false := by
    unfold tokenEpHdrOk tokenClaim at hhdr
    dsimp only at hhdr
    have hd := (of_decide_eq_true hhdr).2.2.2
    simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at hd
    exact hd.2.1
  intro h0
  have hm0 : (cm.mul Fp2.one).toK shdP_U = 0 := by
    rw [Fp2.toK_mul shdP_U shdP_hU, h0, zero_mul]
  have he : cm.mul Fp2.one = Fp2.zero :=
    Fp2.toK_injective shdP_U shdP_hU (Fp2.canon_mul _ _) Fp2.canon_zero
      (hm0.trans (Fp2.toK_zero shdP_U).symm)
  rw [he] at hcmNz
  cases hcmNz

theorem token_pair_independent (cd cm : Fp2) (pt : List Fp2) (value : Fp2)
    (hhdr : tokenEpHdrOk [tokenClaim cd cm pt value] 1 256 = true) :
    LinearIndependent GF ![(claimWeight 8 (tokenClaim cd cm pt value) 1).toK shdP_U,
      (claimWeight 8 (tokenClaim cd cm pt value) 2).toK shdP_U] := by
  rw [token_weight_one, token_weight_two]
  exact shdP_sitePair_linInd (token_header_nonzero cd cm pt value hhdr)

/-- The same pure audit used by the fixed program supplies the proximity rank. -/
theorem token_proximity_independent (lams prox : List Fp2)
    (haud : openingAuditOk lams prox 6 3 = true) :
    LinearIndependent GF ![(prox.getD 3 Fp2.zero).toK shdP_U,
      (prox.getD 4 Fp2.zero).toK shdP_U] := by
  have hd : (Block.det (prox.getD 3 Fp2.zero) (prox.getD 4 Fp2.zero)).v ≠ 0 := by
    simp only [openingAuditOk, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at haud
    exact fun h => haud.2 (Or.inr h)
  exact shdP_proxPair_linInd_of_fp2Det _ _ hd

/-- Weights depend on generated public parts and raw proximity draws, not the
private claim value or any private table coordinate. -/
noncomputable def tokenWeights (cd cm : Fp2) (pt prox : List Fp2) :
    Hiding.Weights shdP_K (Fin 2) (Fin 1) where
  wD := fun _ i => if i.val = 0 then (claimWeight 8 (tokenClaim cd cm pt Fp2.zero) 0).toK shdP_U
    else (claimWeight 8 (tokenClaim cd cm pt Fp2.zero) 5).toK shdP_U
  a := fun _ => (claimWeight 8 (tokenClaim cd cm pt Fp2.zero) 1).toK shdP_U
  b := fun _ => (claimWeight 8 (tokenClaim cd cm pt Fp2.zero) 2).toK shdP_U
  pD := fun i => (prox.getD (if i.val = 0 then 0 else 5) Fp2.zero).toK shdP_U
  pG := fun gs => (prox.getD (if gs.2 then 1 else 2) Fp2.zero).toK shdP_U
  pa := (prox.getD 3 Fp2.zero).toK shdP_U
  pb := (prox.getD 4 Fp2.zero).toK shdP_U

/-- Native token data with both independence inputs discharged by actual pure
guards on generated claim parts and already-drawn opening challenges. -/
noncomputable def auditedTokenData {Dt : Type}
    (tokOf : Dt → (ZK60.RunShape.Shield.shieldS0.Tok → ℕ))
    (idx : Fin 256 → Fin (2 ^ 11)) (cd cm : Fp2) (pt lams prox : List Fp2)
    (hhdr : tokenEpHdrOk [tokenClaim cd cm pt Fp2.zero] 1 256 = true)
    (haud : openingAuditOk lams prox 6 3 = true) :
    PcsStdData GF shdP_K Dt shdP_teSpec 256 :=
  tokenData tokOf idx (tokenWeights cd cm pt prox)
    (fun _ => token_pair_independent cd cm pt Fp2.zero hhdr)
    (token_proximity_independent lams prox haud)

private theorem guard_ok_inv {p : Prop} [Decidable p] {x : Except String Unit} {e : String}
    (h : (if p then x else .error e) = .ok ()) : p ∧ x = .ok () := by
  by_cases hp : p
  · exact ⟨hp, (ite_eq_left hp).symm.trans h⟩
  · have he := (ite_eq_right hp).symm.trans h
    cases he

/-- The actual executable token check supplies both pure guards. -/
theorem token_check_guards (H : HIn → Dig) (cd cm : Fp2) (pt : List Fp2)
    (value : Fp2) (t : Tr)
    (hcheck : checkTokenEp H [tokenClaim cd cm pt value] 1 256 t = .ok ()) :
    tokenEpHdrOk [tokenClaim cd cm pt value] 1 256 = true ∧
      openingAuditOk (t.challengeFp2Vec H 1).1
        (((t.challengeFp2Vec H 1).2).challengeFp2Vec H 6).1 6 3 = true := by
  let p0 : Block.ZPart := ⟨0, 8, Fp2.one.mul cd, pt⟩
  let p1 : Block.ZPart := ⟨256, 8, cm.mul Fp2.one, pt⟩
  let p2 : Block.ZPart := ⟨512, 8, cm.mul Block.fp2U, pt⟩
  let good : Prop := partRows p0 256 = (0, 1) ∧ partRows p1 256 = (1, 2) ∧
    partRows p2 256 = (2, 3) ∧ ([p0, p1, p2].all fun p => !p.coef.isZero) = true
  have hn : checkTokenEp H [tokenClaim cd cm pt value] 1 256 t =
      if good then Block.openingChallenges H [1] 6 3 t else .error
        "token I/O: a token endpoint claim differs from the declared schedule (one claim, its own terminal pair)" := rfl
  have hg := guard_ok_inv (p := good) (hn.symm.trans hcheck)
  constructor
  · exact decide_eq_true hg.1
  · simpa using (openingChallenges_ok_iff H [1] 6 3 t).mp hg.2

theorem token_header_value (cd cm : Fp2) (pt : List Fp2) (v v' : Fp2) :
    tokenEpHdrOk [tokenClaim cd cm pt v] 1 256 = tokenEpHdrOk [tokenClaim cd cm pt v'] 1 256 := rfl

/-- Construct the native component directly from an accepted executable check.
The fixed-vector consumer can use `auditedTokenData` with its pure guards. -/
noncomputable def acceptedTokenData {Dt : Type}
    (tokOf : Dt → (ZK60.RunShape.Shield.shieldS0.Tok → ℕ))
    (idx : Fin 256 → Fin (2 ^ 11)) (H : HIn → Dig) (cd cm : Fp2) (pt : List Fp2)
    (value : Fp2) (t : Tr)
    (hcheck : checkTokenEp H [tokenClaim cd cm pt value] 1 256 t = .ok ()) :
    PcsStdData GF shdP_K Dt shdP_teSpec 256 :=
  let guards := token_check_guards H cd cm pt value t hcheck
  auditedTokenData tokOf idx cd cm pt (t.challengeFp2Vec H 1).1
    (((t.challengeFp2Vec H 1).2).challengeFp2Vec H 6).1
    ((token_header_value cd cm pt value Fp2.zero) ▸ guards.1) guards.2

theorem token_value_weight (cd cm : Fp2) (pt : List Fp2) (v v' : Fp2) (r : ℕ) :
    claimWeight 8 (tokenClaim cd cm pt v) r = claimWeight 8 (tokenClaim cd cm pt v') r := rfl

theorem token_claim_outside (cd cm : Fp2) (pt : List Fp2) (value : Fp2) (r : ℕ) (hr : 3 ≤ r) :
    (claimWeight 8 (tokenClaim cd cm pt value) r).toK shdP_U = 0 := by
  apply claimWeight_zero_of_ge_prox 8 3 _ r _ hr
  intro p hp
  simp only [tokenClaim, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> norm_num [partHi]

/-- The clear-row layout agrees with the generic token reconstruction bridge. -/
theorem tokenRow_eq {Dt : Type}
    (tokOf : Dt → (ZK60.RunShape.Shield.shieldS0.Tok → ℕ)) (d : Dt)
    (c : PcsStdCoins GF shdP_teSpec) (r : Fin 6) :
    SolB1DEncoder.tokenRow tokOf d c r = teRowOf (SolB1DEncoder.tokenSource tokOf d) c.1 r := rfl

theorem token_table_rows_eq {Dt Hdr : Type} (tag : MTag)
    (tokOf : Dt → (ZK60.RunShape.Shield.shieldS0.Tok → ℕ)) (d : Dt)
    (c : PcsStdCoins GF shdP_teSpec) (r : Fin 6) (k : ℕ) (hk : k < 256 + 256) :
    (((shdP_epTable (Hdr := Hdr) tag (tokOf d)
      (CompleteNativeCoinsBridge.jTeCoinsToEpx c)).rows.getD r.val []).getD k Fp.zero).toGF =
      rowAt (teRowOf (SolB1DEncoder.tokenSource tokOf d) c.1 r) k := by
  have he : (shdP_epTable (Hdr := Hdr) tag (tokOf d)
      (CompleteNativeCoinsBridge.jTeCoinsToEpx c)).rows =
      mkRows 6 256 256
        (fun i t => Fp.ofGF (epxMsg 6 1 shdP_epPlace shdP_epPos (tokOf d)
          (CompleteNativeCoinsBridge.jTeCoinsToEpx c) i t))
        (fun i p => Fp.ofGF ((CompleteNativeCoinsBridge.jTeCoinsToEpx c).pads i p)) := rfl
  rw [he, mkRows_getD_eq 6 256 256 _ _ r.val k r.isLt hk]
  by_cases hk1 : k < 256
  · rw [dite_eq_left hk1, Fp.toGF_ofGF]
    unfold rowAt
    rw [dite_eq_left hk1]
    exact ((SolB1DEncoder.tokenRow_message tokOf d c r ⟨k, hk1⟩).symm.trans
      (congrFun (tokenRow_eq tokOf d c r) (Sum.inl ⟨k, hk1⟩)))
  · have hk2 : k - 256 < 256 := by omega
    rw [dite_eq_right hk1, Fp.toGF_ofGF]
    unfold rowAt
    rw [dite_eq_right hk1, dite_eq_left hk2]
    exact ((SolB1DEncoder.tokenRow_pad tokOf d c r ⟨k - 256, hk2⟩).symm.trans
      (congrFun (tokenRow_eq tokOf d c r) (Sum.inr ⟨k - 256, hk2⟩)))

/-- The actual claim combination is the native view's claim vector, including
its full message and pad coordinates. -/
theorem auditedTokenData_claim_vector {Dt Hdr : Type} (tag : MTag)
    (tokOf : Dt → (ZK60.RunShape.Shield.shieldS0.Tok → ℕ))
    (idx : Fin 256 → Fin (2 ^ 11)) (cd cm : Fp2) (pt lams prox : List Fp2)
    (hhdr : tokenEpHdrOk [tokenClaim cd cm pt Fp2.zero] 1 256 = true)
    (haud : openingAuditOk lams prox 6 3 = true)
    (value : Fp2) (d : Dt) (c : PcsStdCoins GF shdP_teSpec) (k : ℕ) (hk : k < 256 + 256) :
    (combAt (claimWeights (toZClaim (tokenClaim cd cm pt value)) 6 8).1
      (shdP_epTable (Hdr := Hdr) tag (tokOf d) (CompleteNativeCoinsBridge.jTeCoinsToEpx c)).rows k).toK shdP_U =
      rowAt (((auditedTokenData tokOf idx cd cm pt lams prox hhdr haud).view d c).1.1 (0 : Fin 1)) k := by
  have hcw (r : ℕ) (hr : r < 6) :
      ((claimWeights (toZClaim (tokenClaim cd cm pt value)) 6 8).1.getD r Fp2.zero).toK shdP_U =
        (claimWeight 8 (tokenClaim cd cm pt Fp2.zero) r).toK shdP_U :=
    (claimWeights_getD_toK _ 6 8 r hr).trans
      (congrArg (fun q : Fp2 => q.toK shdP_U) (token_value_weight cd cm pt value Fp2.zero r))
  exact teClaim_combAt_eq_view
    (E := (auditedTokenData tokOf idx cd cm pt lams prox hhdr haud).E)
    (tokenWeights cd cm pt prox) (SolB1DEncoder.tokenSource tokOf d) c.1
    (shdP_epTable (Hdr := Hdr) tag (tokOf d) (CompleteNativeCoinsBridge.jTeCoinsToEpx c)).rows
    (shdP_epTable_rows_length (Hdr := Hdr) tag (tokOf d) _)
    (token_table_rows_eq (Hdr := Hdr) tag tokOf d c)
    (claimWeights (toZClaim (tokenClaim cd cm pt value)) 6 8).1 (claimWeights_length _ 6 8)
    (hcw 0 (by decide)) (hcw 1 (by decide)) (hcw 2 (by decide))
    ((hcw 3 (by decide)).trans (token_claim_outside cd cm pt Fp2.zero 3 (by decide)))
    ((hcw 4 (by decide)).trans (token_claim_outside cd cm pt Fp2.zero 4 (by decide)))
    (hcw 5 (by decide)) k hk

/-- The actual proximity combination is the native proximity vector. -/
theorem auditedTokenData_proximity_vector {Dt Hdr : Type} (tag : MTag)
    (tokOf : Dt → (ZK60.RunShape.Shield.shieldS0.Tok → ℕ))
    (idx : Fin 256 → Fin (2 ^ 11)) (cd cm : Fp2) (pt lams prox : List Fp2)
    (hhdr : tokenEpHdrOk [tokenClaim cd cm pt Fp2.zero] 1 256 = true)
    (haud : openingAuditOk lams prox 6 3 = true) (hlen : prox.length = 6)
    (d : Dt) (c : PcsStdCoins GF shdP_teSpec) (k : ℕ) (hk : k < 256 + 256) :
    (combAt prox
      (shdP_epTable (Hdr := Hdr) tag (tokOf d) (CompleteNativeCoinsBridge.jTeCoinsToEpx c)).rows k).toK shdP_U =
      rowAt (((auditedTokenData tokOf idx cd cm pt lams prox hhdr haud).view d c).1.2.1) k :=
  teProx_combAt_eq_view
    (E := (auditedTokenData tokOf idx cd cm pt lams prox hhdr haud).E)
    (tokenWeights cd cm pt prox) (SolB1DEncoder.tokenSource tokOf d) c.1
    (shdP_epTable (Hdr := Hdr) tag (tokOf d) (CompleteNativeCoinsBridge.jTeCoinsToEpx c)).rows
    (shdP_epTable_rows_length (Hdr := Hdr) tag (tokOf d) _)
    (token_table_rows_eq (Hdr := Hdr) tag tokOf d c) prox hlen rfl rfl rfl rfl rfl rfl k hk

/-- The audited component retains exact D109 leaf-payload recovery. -/
theorem auditedTokenData_leaf_bytes {Dt Hdr : Type} (tag : MTag)
    (tokOf : Dt → (ZK60.RunShape.Shield.shieldS0.Tok → ℕ))
    (idx : Fin 256 → Fin (2 ^ 11)) (cd cm : Fp2) (pt lams prox : List Fp2)
    (hhdr : tokenEpHdrOk [tokenClaim cd cm pt Fp2.zero] 1 256 = true)
    (haud : openingAuditOk lams prox 6 3 = true)
    (d : Dt) (c : PcsStdCoins GF shdP_teSpec) (j : Fin 256) :
    (((auditedTokenData tokOf idx cd cm pt lams prox hhdr haud).view d c).2 (idx j)).toList ++
        colBytes (SolB1DEncoder.tokenBuildColumn
          ((auditedTokenData tokOf idx cd cm pt lams prox hhdr haud).view d c)
          ((SolB1DIndices.complete11 idx).select j)) =
      ((CompleteNativeCoinsBridge.jTeCoinsToEpx c).salts (idx j)).toList ++
        colBytes ((shdP_epTable (Hdr := Hdr) tag (tokOf d)
          (CompleteNativeCoinsBridge.jTeCoinsToEpx c)).cols (idx j).val) :=
  SolB1DEncoder.tokenData_recovers_leaf_bytes (Hdr := Hdr) tag tokOf idx
    (tokenWeights cd cm pt prox) (fun _ => token_pair_independent cd cm pt Fp2.zero hhdr)
    (token_proximity_independent lams prox haud) d c j

/-! Non-vacuity with coefficients from one actual extension draw. -/

def fixtureE : Fp2 := Fp2.one.add Fp2.one
def fixtureCd : Fp2 := Block.oneMinusProd [fixtureE]
def fixtureCm : Fp2 := Block.maskCoef [fixtureE] 0
def fixturePoint : List Fp2 := List.replicate 8 Fp2.zero
def fixtureProx : List Fp2 := [Fp2.zero, Fp2.zero, Fp2.zero, Fp2.one, Block.fp2U, Fp2.zero]

theorem fixture_nondegenerate : fixtureE ≠ Fp2.zero ∧ fixtureE ≠ Fp2.one := by decide +kernel

theorem fixture_header :
    tokenEpHdrOk [tokenClaim fixtureCd fixtureCm fixturePoint Fp2.zero] 1 256 = true := by decide +kernel

theorem fixture_audit : openingAuditOk [Fp2.one] fixtureProx 6 3 = true := by decide +kernel

theorem fixture_bad_mask :
    tokenEpHdrOk [tokenClaim fixtureCd Fp2.zero fixturePoint Fp2.zero] 1 256 = false := by decide +kernel

theorem fixture_bad_prox :
    openingAuditOk [Fp2.one] [Fp2.zero, Fp2.zero, Fp2.zero, Fp2.one, Fp2.one, Fp2.zero] 6 3 = false := by
  decide +kernel

noncomputable def fixtureData : PcsStdData GF shdP_K Unit shdP_teSpec 256 :=
  auditedTokenData (fun _ _ => 0) (fun _ => 0) fixtureCd fixtureCm fixturePoint [Fp2.one] fixtureProx
    fixture_header fixture_audit

def FixtureRecovers : Prop :=
  ∀ (c : PcsStdCoins GF shdP_teSpec) (j : Fin 256),
    ((fixtureData.view () c).2 0).toList ++
      colBytes (SolB1DEncoder.tokenBuildColumn (fixtureData.view () c)
        ((SolB1DIndices.complete11 (fun _ => 0)).select j)) =
      ((CompleteNativeCoinsBridge.jTeCoinsToEpx c).salts 0).toList ++
        colBytes ((shdP_epTable (Hdr := Unit) SolB1DEncoder.fixtureTag (fun _ => 0)
          (CompleteNativeCoinsBridge.jTeCoinsToEpx c)).cols 0)

theorem fixture_recovers : FixtureRecovers :=
  fun c j => auditedTokenData_leaf_bytes (Hdr := Unit) SolB1DEncoder.fixtureTag
    (fun _ : Unit => fun _ => 0) (fun _ => 0) fixtureCd fixtureCm fixturePoint [Fp2.one] fixtureProx
    fixture_header fixture_audit () c j

/-- Generated nondegenerate coefficients construct the native component and
recover actual leaves; zero-mask and dependent-proximity guards refuse. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := fixtureE ≠ Fp2.zero ∧ fixtureE ≠ Fp2.one ∧
    tokenEpHdrOk [tokenClaim fixtureCd fixtureCm fixturePoint Fp2.zero] 1 256 = true ∧
    openingAuditOk [Fp2.one] fixtureProx 6 3 = true
  honestAccepts _ :=
    LinearIndependent GF ![(claimWeight 8 (tokenClaim fixtureCd fixtureCm fixturePoint Fp2.zero) 1).toK shdP_U,
      (claimWeight 8 (tokenClaim fixtureCd fixtureCm fixturePoint Fp2.zero) 2).toK shdP_U] ∧
    FixtureRecovers ∧
    tokenEpHdrOk [tokenClaim fixtureCd Fp2.zero fixturePoint Fp2.zero] 1 256 = false ∧
    openingAuditOk [Fp2.one] [Fp2.zero, Fp2.zero, Fp2.zero, Fp2.one, Fp2.one, Fp2.zero] 6 3 = false

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), ⟨fixture_nondegenerate.1, fixture_nondegenerate.2, fixture_header, fixture_audit⟩,
    token_pair_independent _ _ _ _ fixture_header, fixture_recovers, fixture_bad_mask, fixture_bad_prox⟩

end ZK60.Lib.SegmentRun.JPrivacy.SolB1DTokenWeights
