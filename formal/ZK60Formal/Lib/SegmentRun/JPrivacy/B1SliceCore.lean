/-
Route (b1), D110: oracle-dependent `PProg` receipt-model lifting (`DepInD`, `modelD`), 19-key v2 separation
(`jKeyKind`), 8-query public dependency set (`jDepSet`), compositional Profile J v2 fixed-schedule Hoare engine
(`RawPtSpecJ`, `SliceSpecJ`, `of_r13_noLeaf`, `andThen`), single-query D109 salted Merkle tree program
(`saltedMerkleFixedProg`, `saltedMerkleSliceSpecJ`), and master `JB1SpecJ` builder (`jB1SpecJ_of_sliceSpecJ`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.B1HidJoint
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FarDepSJ
import ZK60Formal.HonestShieldZKFixedOps
import ZK60Formal.HonestShieldZKFixedSegs
import ZK60Formal.B6bFirstExec
import ZK60Formal.JRunInst
import ZK60Formal.Lib.SegmentRun.JHonest.ProverCommit

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 1024

namespace ZK60.Lib.SegmentRun.JPrivacy.B1SliceCore

open Finset
open ZK60 ZK60.Exec ZK60.Sound ZK60.ZKHonest ZK60.ZKW16 ZK60.HonestShield
open ZK60.HonestClassify (squeezeMsg_length)
open ZK60.B6b.TowerExec (Role firstOpeningProfile jointOpening)
open ZK60.J (blocks)
open ZK60.J.Run (labJStmt labJRoot)
open ZK60.ProtocolClassify (ClsHdrW abLabShape)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)
open ZK60.Lib.SegmentRun.JPrivacy.Schedule hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.Level1View (JJointFirstRung JJointTailChain JBlkFirstRung JBlkTailChain)
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule lrV2 colLeafR)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2Keys hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1Exposure hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1DepFS hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1HidJoint hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (JHdrPinS hhf_of_pinS hL_of_domS)
open private treeLevels from ZK60Formal.Lib.SegmentRun.JHonest.ProverCommit

/-! ## 1. Oracle-dependent `PProg` lifting into `B1DepFS.FSModelD` -/

section PProgD

variable {Q D α β : Type}

/-- Every `dep` query reached along `H` lies in the oracle-dependent public dependency set `S H`. -/
def DepInD (S : (Q → D) → Set Q) (H : Q → D) : PProg Q D α → Prop
  | .ret _ => True
  | .dep z k => z ∈ S H ∧ DepInD S H (k (H z))
  | .pt _ k => ∀ d, DepInD S H (k d)

theorem depInD_mono {S₁ S₂ : (Q → D) → Set Q} {H : Q → D} (hsub : S₁ H ⊆ S₂ H) :
    ∀ {p : PProg Q D α}, DepInD S₁ H p → DepInD S₂ H p
  | .ret _, _ => trivial
  | .dep _ _, ⟨hz, hk⟩ => ⟨hsub hz, depInD_mono hsub hk⟩
  | .pt _ _, hk => fun d => depInD_mono hsub (hk d)

theorem depInD_of_depIn {S₀ : Set Q} {S : (Q → D) → Set Q} {H : Q → D} (hsub : S₀ ⊆ S H) :
    ∀ {p : PProg Q D α}, p.DepIn S₀ → DepInD S H p
  | .ret _, _ => trivial
  | .dep _ _, ⟨hz, hk⟩ => ⟨hsub hz, depInD_of_depIn hsub (hk (H _))⟩
  | .pt _ _, hk => fun d => depInD_of_depIn hsub (hk d)

theorem depInD_of_purePt {S : (Q → D) → Set Q} {H : Q → D} {p : PProg Q D α} {n : ℕ}
    (hp : PurePt p n) : DepInD S H p :=
  depInD_of_depIn (S₀ := ∅) (Set.empty_subset _) (hp.2.2.2 ∅)

theorem depInD_andThen {S : (Q → D) → Set Q} {H : Q → D} :
    ∀ (p : PProg Q D α) (f : α → PProg Q D β),
      DepInD S H p → (∀ a, DepInD S H (f a)) → DepInD S H (p.andThen f)
  | .ret a, _, _, hf => hf a
  | .dep _ k, f, ⟨hz, hk⟩, hf => ⟨hz, depInD_andThen (k (H _)) f hk hf⟩
  | .pt _ k, f, hk, hf => fun d => depInD_andThen (k d) f (hk d) hf

/-- Oracle separation for `ptAt` under oracle-dependent `DepInD`. -/
theorem ptAt_sepD (S : (Q → D) → Set Q) (H H' : Q → D) (hH : ∀ z ∈ S H, H z = H' z) (v : ℕ → D) :
    ∀ (p : PProg Q D α) (i j : ℕ), DepInD S H p → p.ptAt H v i j = p.ptAt H' v i j
  | .ret _, _, _, _ => rfl
  | .dep z k, i, j, ⟨hz, hk⟩ => by
    show PProg.ptAt H v (k (H z)) i j = PProg.ptAt H' v (k (H' z)) i j
    rw [← hH z hz]
    exact ptAt_sepD S H H' hH v (k (H z)) i j hk
  | .pt z k, i, j, hk => by
    show (if j = i then some z else PProg.ptAt H v (k (v i)) (i + 1) j)
      = (if j = i then some z else PProg.ptAt H' v (k (v i)) (i + 1) j)
    rw [ptAt_sepD S H H' hH v (k (v i)) (i + 1) j (hk (v i))]

theorem ptsOf_sepD [Inhabited D] {k : ℕ} (pad : ℕ → D → Q) (p : PProg Q D α)
    (S : (Q → D) → Set Q) (H H' : Q → D) (hS : DepInD S H p)
    (hH : ∀ z ∈ S H, H z = H' z) (v : Fin k → D) :
    PProg.ptsOf pad p H v = PProg.ptsOf pad p H' v := by
  funext i
  show (p.ptAt H (extend v) 0 i).getD _ = (p.ptAt H' (extend v) 0 i).getD _
  rw [ptAt_sepD S H H' hH (extend v) p 0 i hS]

/-- Lift a family of `PProg`s with an oracle-dependent self-separated dependency set into `B1DepFS.FSModelD`. -/
abbrev modelD [Inhabited D] {X C Out : Type} (k : ℕ) (pad : ℕ → D → Q)
    (prog : X → C → PProg Q D Out) (dep : X → C → (Q → D) → Set Q)
    (hdep_sep : ∀ x c (H H' : Q → D), (∀ z ∈ dep x c H, H z = H' z) → dep x c H' = dep x c H)
    (hdep : ∀ x c H, DepInD (dep x c) H (prog x c))
    (vis : (Fin k → D) → Fin k → Prop)
    (vp : Out → (Q → D) → (Fin k → D) → Fin k → Q)
    (hvis : ∀ x c H v i, vis v i → PProg.ptsOf pad (prog x c) H v i = vp (PProg.outOf (prog x c) v) H v i) :
    FSModelD Q D X C Out where
  k := k
  dep := dep
  pts x c H v := PProg.ptsOf pad (prog x c) H v
  out x c v := PProg.outOf (prog x c) v
  vis := vis
  vp := vp
  causal x c H := PProg.ptsOf_causal pad (prog x c) H
  dep_sep := hdep_sep
  sep x c H H' v h := ptsOf_sepD pad (prog x c) (dep x c) H H' (hdep x c H) h v
  vis_pts := hvis

/-- The `FSModelD` honest prover equals the `PProg` run on every oracle, input, and coin. -/
theorem modelD_prove [DecidableEq Q] [Inhabited D] {X C Out : Type} (k : ℕ) (pad : ℕ → D → Q)
    (prog : X → C → PProg Q D Out) (dep : X → C → (Q → D) → Set Q)
    (hdep_sep : ∀ x c (H H' : Q → D), (∀ z ∈ dep x c H, H z = H' z) → dep x c H' = dep x c H)
    (hdep : ∀ x c H, DepInD (dep x c) H (prog x c))
    (vis : (Fin k → D) → Fin k → Prop)
    (vp : Out → (Q → D) → (Fin k → D) → Fin k → Q)
    (hvis : ∀ x c H v i, vis v i → PProg.ptsOf pad (prog x c) H v i = vp (PProg.outOf (prog x c) v) H v i)
    (H : Q → D) (x : X) (c : C) (hk : (prog x c).PtLE k)
    (hres : ∀ (H' : Q → D) (v : ℕ → D), (prog x c).res H' v 0 = (prog x c).res (fun _ => default) v 0) :
    (modelD k pad prog dep hdep_sep hdep vis vp hvis).prove H x c = (prog x c).run H :=
  PProg.outOf_chain pad (prog x c) H hk hres

theorem ptLE_of_ptLen {p : PProg Q D α} {m n : ℕ} (h1 : p.PtLen m) (hmn : m ≤ n) : p.PtLE n := by
  induction p generalizing m n with
  | ret _ => trivial
  | dep _ k ih =>
    intro d
    exact ih d (h1 d) hmn
  | pt _ k ih =>
    obtain ⟨hm, hmeq, hk⟩ := h1
    exact ⟨by omega, fun d => ih d (hk d) (by omega)⟩

end PProgD

/-! ## 2. 19-Key v2 Separation (`JQKind`, `jKeyKind`), 8-Query `jDepSet`, and Pad Queries `jPadQ` -/

section KeysAndDep

/-- Transcript domain tags across Profile J v2 (3 pairwise distinct keys). -/
inductive JTrTag where
  | stage
  | blkOpen
  | jointOpen
  deriving DecidableEq, Repr

/-- Key literal for each Profile J v2 transcript domain. -/
def JTrTag.key : JTrTag → Option Dig
  | .stage => some jV2StageTranscript
  | .blkOpen => some jV1OpeningTranscript
  | .jointOpen => some jJointOpeningTranscript

theorem JTrTag.key_inj {a b : JTrTag} (h : a.key = b.key) : a = b := by
  cases a <;> cases b <;> first | rfl | (exfalso; exact absurd (Option.some.inj h) (dig_ne_of_toList_ne (by decide)))

/-- Four-way query kind classification by key literal (`leaf`, `node`, `tr`, `pad`). -/
inductive JQKind where
  | leaf
  | node
  | tr
  | pad
  deriving DecidableEq, Repr

/-- Classify any Profile J v2 query key into `{leaf, node, tr, pad}` using the concrete v2 key literals. -/
def jKeyKind : Option Dig → JQKind
  | none => .pad
  | some d =>
    if d = jV2StageLeaf ∨ d = jV2Role_aLeaf ∨ d = jV2Role_hLeaf ∨ d = jV2Role_jointLeaf
        ∨ d = jV2Role_w2Leaf ∨ d = jV2Role_w3Leaf ∨ d = jV2Role_w4Leaf ∨ d = jV2Role_baseMaskLeaf
    then .leaf
    else if d = jV2StageNode ∨ d = jV2Role_aNode ∨ d = jV2Role_hNode ∨ d = jV2Role_jointNode
        ∨ d = jV2Role_w2Node ∨ d = jV2Role_w3Node ∨ d = jV2Role_w4Node ∨ d = jV2Role_baseMaskNode
    then .node
    else .tr

theorem jKeyKind_none : jKeyKind none = .pad := rfl

theorem jKeyKind_stageLeaf : jKeyKind jV2StageTag.leaf = .leaf := by
  simp only [jV2StageTag, jKeyKind]; decide

theorem jKeyKind_stageNode : jKeyKind jV2StageTag.node = .node := by
  simp only [jV2StageTag, jKeyKind]; decide

theorem jKeyKind_towerLeaf (r : Role) : jKeyKind (jV2TowerTags r).leaf = .leaf := by
  cases r <;> simp only [jV2TowerTags, jKeyKind] <;> decide

theorem jKeyKind_towerNode (r : Role) : jKeyKind (jV2TowerTags r).node = .node := by
  cases r <;> simp only [jV2TowerTags, jKeyKind] <;> decide

theorem jKeyKind_trTag (tk : JTrTag) : jKeyKind tk.key = .tr := by
  cases tk <;> simp only [JTrTag.key, jKeyKind] <;> decide

/-- `KeySep jV2StageTag tk.key` holds for every Profile J v2 transcript tag (`col = none`, all keyed digests distinct). -/
theorem jKeySep_stageTag (tk : JTrTag) : KeySep jV2StageTag tk.key := by
  cases tk <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [jV2StageTag, JTrTag.key] <;>
    first
    | exact Option.noConfusion
    | exact fun h => absurd (Option.some.inj h) (dig_ne_of_toList_ne (by decide))

private theorem startMsg_outerAnchor_le {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) :
    (startMsg (ascii "b6b-source-bat-outer-anchor")).length ≤ Lq :=
  le_trans (by decide +kernel : (startMsg (ascii "b6b-source-bat-outer-anchor")).length ≤ 2 ^ 20) hL20

private theorem outerProfileKey_le {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) :
    48 + (ascii "b6b-outer-profile-key").length + 32 ≤ Lq :=
  le_trans (by decide +kernel : 48 + (ascii "b6b-outer-profile-key").length + 32 ≤ 2 ^ 20) hL20

private theorem startMsg_towerPlan_le {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) :
    (startMsg (ascii "b6b-native-tower-plan")).length ≤ Lq :=
  le_trans (by decide +kernel : (startMsg (ascii "b6b-native-tower-plan")).length ≤ 2 ^ 20) hL20

private theorem startMsg_firstOpen_le {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) :
    (startMsg (ascii firstOpeningProfile)).length ≤ Lq :=
  le_trans (by decide +kernel : (startMsg (ascii firstOpeningProfile)).length ≤ 2 ^ 20) hL20

private theorem startMsg_jointOpen_le {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) :
    (startMsg (ascii jointOpening)).length ≤ Lq :=
  le_trans (by decide +kernel : (startMsg (ascii jointOpening)).length ≤ 2 ^ 20) hL20

private theorem jointOuterKey_le {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) :
    48 + (ascii "joint-classifier-outer-key").length + 32 ≤ Lq :=
  le_trans (by decide +kernel : 48 + (ascii "joint-classifier-outer-key").length + 32 ≤ 2 ^ 20) hL20

/-- The 8 public `dep` queries of Profile J v2 (3 length-2 chains + 2 length-1 starts), at oracle `H`. -/
def jDepList {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) (domain shape : List UInt8)
    (hdom : (startMsg domain).length ≤ Lq)
    (hsh : 48 + abLabShape.length + shape.length ≤ Lq)
    (H : QB Lq → Dig) : List (QB Lq) :=
  let q0 : QB Lq := (some jV2StageTranscript, ⟨startMsg domain, hdom⟩)
  let q1 : QB Lq := (some jV2StageTranscript,
    ⟨absorbMsg (H q0) abLabShape shape, by rw [absorbMsg_length_eq]; exact hsh⟩)
  let q2 : QB Lq := (some jV1OpeningTranscript,
    ⟨startMsg (ascii "b6b-source-bat-outer-anchor"), startMsg_outerAnchor_le hL20⟩)
  let q3 : QB Lq := (some jV1OpeningTranscript,
    ⟨absorbMsg (H q2) (ascii "b6b-outer-profile-key") jV2StageTranscript.toList, by
      rw [absorbMsg_length_eq, List.Vector.toList_length]; exact outerProfileKey_le hL20⟩)
  let q4 : QB Lq := (some jV1OpeningTranscript,
    ⟨startMsg (ascii "b6b-native-tower-plan"), startMsg_towerPlan_le hL20⟩)
  let q5 : QB Lq := (some jV1OpeningTranscript,
    ⟨startMsg (ascii firstOpeningProfile), startMsg_firstOpen_le hL20⟩)
  let q6 : QB Lq := (some jJointOpeningTranscript,
    ⟨startMsg (ascii jointOpening), startMsg_jointOpen_le hL20⟩)
  let q7 : QB Lq := (some jJointOpeningTranscript,
    ⟨absorbMsg (H q6) (ascii "joint-classifier-outer-key") jV2StageTranscript.toList, by
      rw [absorbMsg_length_eq, List.Vector.toList_length]; exact jointOuterKey_le hL20⟩)
  [q0, q1, q2, q3, q4, q5, q6, q7]

/-- Finite 8-element `dep` set for Profile J v2 at oracle `H`. -/
def jDepFinset {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) (domain shape : List UInt8)
    (hdom : (startMsg domain).length ≤ Lq)
    (hsh : 48 + abLabShape.length + shape.length ≤ Lq)
    (H : QB Lq → Dig) : Finset (QB Lq) :=
  (jDepList hL20 domain shape hdom hsh H).toFinset

theorem jDepFinset_card_le {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) (domain shape : List UInt8)
    (hdom : (startMsg domain).length ≤ Lq)
    (hsh : 48 + abLabShape.length + shape.length ≤ Lq) (H : QB Lq → Dig) :
    (jDepFinset hL20 domain shape hdom hsh H).card ≤ 8 :=
  (List.toFinset_card_le _).trans (by simp [jDepList])

theorem jDepFinset_sep {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) (domain shape : List UInt8)
    (hdom : (startMsg domain).length ≤ Lq)
    (hsh : 48 + abLabShape.length + shape.length ≤ Lq) (H H' : QB Lq → Dig)
    (hagree : ∀ z ∈ (jDepFinset hL20 domain shape hdom hsh H : Set (QB Lq)), H z = H' z) :
    (jDepFinset hL20 domain shape hdom hsh H' : Set (QB Lq)) =
      (jDepFinset hL20 domain shape hdom hsh H : Set (QB Lq)) := by
  have hmem : ∀ q ∈ jDepList hL20 domain shape hdom hsh H, H q = H' q := fun q hq =>
    hagree q (Finset.mem_coe.mpr (List.mem_toFinset.mpr hq))
  have hq0 : H (some jV2StageTranscript, ⟨startMsg domain, hdom⟩) =
      H' (some jV2StageTranscript, ⟨startMsg domain, hdom⟩) :=
    hmem _ (by simp [jDepList])
  have hq2 : H (some jV1OpeningTranscript, ⟨startMsg (ascii "b6b-source-bat-outer-anchor"), startMsg_outerAnchor_le hL20⟩) =
      H' (some jV1OpeningTranscript, ⟨startMsg (ascii "b6b-source-bat-outer-anchor"), startMsg_outerAnchor_le hL20⟩) :=
    hmem _ (by simp [jDepList])
  have hq6 : H (some jJointOpeningTranscript, ⟨startMsg (ascii jointOpening), startMsg_jointOpen_le hL20⟩) =
      H' (some jJointOpeningTranscript, ⟨startMsg (ascii jointOpening), startMsg_jointOpen_le hL20⟩) :=
    hmem _ (by simp [jDepList])
  have hlist : jDepList hL20 domain shape hdom hsh H' = jDepList hL20 domain shape hdom hsh H := by
    unfold jDepList
    dsimp only
    simp only [List.cons.injEq, true_and, and_true]
    refine ⟨?_, ?_, ?_⟩
    · exact Prod.ext rfl (Subtype.ext (by dsimp only; rw [hq0]))
    · exact Prod.ext rfl (Subtype.ext (by dsimp only; rw [hq2]))
    · exact Prod.ext rfl (Subtype.ext (by dsimp only; rw [hq6]))
  simp only [jDepFinset, hlist]

/-- Profile J v2 pad query (`key = none`, 40-byte `le64 j ++ d.toList`), exposing `d` via `qLastDig`. -/
def jPadQ (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (j : ℕ) (d : Dig) : QB Lq :=
  (none, ⟨le64 (UInt64.ofNat j) ++ d.toList, by
    rw [List.length_append, le64_length, List.Vector.toList_length]; omega⟩)

theorem jPadQ_key (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (j : ℕ) (d : Dig) :
    (jPadQ Lq hL20 j d).1 = none := rfl

private theorem drop_append_suffix' {α : Type} (l₁ l₂ : List α) :
    (l₁ ++ l₂).drop ((l₁ ++ l₂).length - l₂.length) = l₂ := by
  rw [List.length_append, Nat.add_sub_cancel]
  exact List.drop_left' rfl

/-- `qLastDig` extracts `d` from any `l ++ d.toList`. -/
theorem qLastDig_append_dig {Lq : ℕ} (key : Option Dig) (pre : List UInt8) (d : Dig)
    (hl : (pre ++ d.toList).length ≤ Lq) :
    qLastDig (key, ⟨pre ++ d.toList, hl⟩) = d := by
  have hd : d.toList.length = 32 := List.Vector.toList_length d
  have h32 : 32 ≤ (pre ++ d.toList).length := by rw [List.length_append, hd]; omega
  simp only [qLastDig, h32, ↓reduceDIte]
  apply Subtype.ext
  change (pre ++ d.toList).drop ((pre ++ d.toList).length - 32) = d.toList
  have hsuf := drop_append_suffix' pre d.toList
  rw [hd] at hsuf
  exact hsuf

/-- `qLastDig` extracts `d` from any `absorbMsg st label d.toList`. -/
theorem qLastDig_absorb_dig {Lq : ℕ} (key : Option Dig) (st : Dig) (label : List UInt8) (d : Dig)
    (ha : (absorbMsg st label d.toList).length ≤ Lq) :
    qLastDig (key, ⟨absorbMsg st label d.toList, ha⟩) = d := by
  have hsp : absorbMsg st label d.toList =
      (st.toList ++ le64 (UInt64.ofNat label.length) ++ label
        ++ le64 (UInt64.ofNat d.toList.length)) ++ d.toList := by
    simp only [absorbMsg, List.append_assoc]
  have hq : ((key, ⟨absorbMsg st label d.toList, ha⟩) : QB Lq) =
      (key, ⟨(st.toList ++ le64 (UInt64.ofNat label.length) ++ label
        ++ le64 (UInt64.ofNat d.toList.length)) ++ d.toList, by rw [← hsp]; exact ha⟩) := by
    exact Prod.ext rfl (Subtype.ext hsp)
  rw [hq]
  exact qLastDig_append_dig key _ d _

theorem jPadQ_qLastDig (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (j : ℕ) (d : Dig) :
    qLastDig (jPadQ Lq hL20 j d) = d :=
  qLastDig_append_dig none (le64 (UInt64.ofNat j)) d _

/-- `qHeadDig` extracts `d` from `d.toList ++ suf` (in particular D109 salted leaves `salt.toList ++ colBytes`). -/
theorem qHeadDig_prepend_dig {Lq : ℕ} (key : Option Dig) (d : Dig) (suf : List UInt8)
    (hl : (d.toList ++ suf).length ≤ Lq) :
    qHeadDig (key, ⟨d.toList ++ suf, hl⟩) = d := by
  have hd : d.toList.length = 32 := List.Vector.toList_length d
  have h32 : 32 ≤ (d.toList ++ suf).length := by rw [List.length_append, hd]; omega
  simp only [qHeadDig, h32, ↓reduceDIte]
  apply Subtype.ext
  change (d.toList ++ suf).take 32 = d.toList
  have htk : d.toList.take 32 = d.toList := by
    have h0 := List.take_length (l := d.toList); rw [hd] at h0; exact h0
  rw [List.take_append_of_le_length (by omega), htk]

end KeysAndDep

/-! ## 3. Compositional Profile J v2 Fixed-Schedule Engine (`RawPtSpecJ`, `SliceSpecJ`) -/

section SliceEngineJ

/-- Index-free static point descriptor for Profile J v2 slices (`JLeafId` across 194 trees, 3 transcript tags). -/
inductive RawPtSpecJ where
  | leaf (id : JLeafId)
  | node (nk : Option Dig) (L R : ℕ)
  | squeeze (tk : JTrTag) (m : ℕ)
  | absorb (tk : JTrTag) (m : ℕ)
  | absorbJStmt (m : ℕ)
  | absorbJRoot (m : ℕ)
  | absorbLast (tk : JTrTag) (m : ℕ)

def RawPtSpecJ.kind : RawPtSpecJ → JQKind
  | .leaf _ => .leaf
  | .node _ _ _ => .node
  | .squeeze _ _ => .tr
  | .absorb _ _ => .tr
  | .absorbJStmt _ => .tr
  | .absorbJRoot _ => .tr
  | .absorbLast _ _ => .tr

def RawPtSpecJ.trTag : RawPtSpecJ → Option JTrTag
  | .squeeze tk _ => some tk
  | .absorb tk _ => some tk
  | .absorbJStmt _ => some .stage
  | .absorbJRoot _ => some .stage
  | .absorbLast tk _ => some tk
  | _ => none

def RawPtSpecJ.isSqueeze : RawPtSpecJ → Bool
  | .squeeze _ _ => true
  | _ => false

def RawPtSpecJ.isAbsorb : RawPtSpecJ → Bool
  | .absorb _ _ => true
  | .absorbJStmt _ => true
  | .absorbJRoot _ => true
  | .absorbLast _ _ => true
  | _ => false

def RawPtSpecJ.isJStmt : RawPtSpecJ → Bool
  | .absorbJStmt _ => true
  | _ => false

def RawPtSpecJ.isJRoot : RawPtSpecJ → Bool
  | .absorbJRoot _ => true
  | _ => false

def RawPtSpecJ.trM : RawPtSpecJ → ℕ
  | .squeeze _ m => m
  | .absorb _ m => m
  | .absorbJStmt m => m
  | .absorbJRoot m => m
  | .absorbLast _ m => m
  | _ => 0

/-- Transport any non-leaf R13 `RawPtSpec` into `RawPtSpecJ` at transcript tag `tk`. -/
def rawPtSpecToJ (tk : JTrTag) (nk : Option Dig) : RawPtSpec → RawPtSpecJ
  | .leaf _ => .absorb tk 0
  | .node L R => .node nk L R
  | .squeeze m => .squeeze tk m
  | .absorb m => .absorb tk m
  | .absorbExp m => .absorbLast tk m

theorem rawPtSpecToJ_ne_leaf (tk : JTrTag) (nk : Option Dig) (r : RawPtSpec) (id : JLeafId) :
    rawPtSpecToJ tk nk r ≠ .leaf id := by
  cases r <;> simp [rawPtSpecToJ]

theorem rawPtSpecToJ_eq_node_iff (tk : JTrTag) (nk nk' : Option Dig) (r : RawPtSpec) (L R : ℕ) :
    rawPtSpecToJ tk nk r = .node nk' L R ↔ nk = nk' ∧ r = .node L R := by
  cases r <;> simp [rawPtSpecToJ]

theorem rawPtSpecToJ_trTag (tk : JTrTag) (nk : Option Dig) {r : RawPtSpec} (h : ∀ id, r ≠ .leaf id) :
    (rawPtSpecToJ tk nk r).trTag = if r.isTr then some tk else none := by
  cases r with
  | leaf id => exact absurd rfl (h id)
  | node _ _ => rfl
  | squeeze _ => rfl
  | absorb _ => rfl
  | absorbExp _ => rfl

theorem rawPtSpecToJ_trM (tk : JTrTag) (nk : Option Dig) {r : RawPtSpec} (h : ∀ id, r ≠ .leaf id) :
    (rawPtSpecToJ tk nk r).trM = r.trM := by
  cases r with
  | leaf id => exact absurd rfl (h id)
  | node _ _ => rfl
  | squeeze _ => rfl
  | absorb _ => rfl
  | absorbExp _ => rfl

theorem rawPtSpecToJ_isSqueeze (tk : JTrTag) (nk : Option Dig) {r : RawPtSpec} (h : ∀ id, r ≠ .leaf id) :
    (rawPtSpecToJ tk nk r).isSqueeze = r.isSqueeze := by
  cases r with
  | leaf id => exact absurd rfl (h id)
  | node _ _ => rfl
  | squeeze _ => rfl
  | absorb _ => rfl
  | absorbExp _ => rfl

theorem rawPtSpecToJ_isAbsorb (tk : JTrTag) (nk : Option Dig) {r : RawPtSpec} (h : ∀ id, r ≠ .leaf id) :
    (rawPtSpecToJ tk nk r).isAbsorb = r.isAbsorb := by
  cases r with
  | leaf id => exact absurd rfl (h id)
  | node _ _ => rfl
  | squeeze _ => rfl
  | absorb _ => rfl
  | absorbExp _ => rfl

/-- Splice two Profile J v2 schedules across `mid`. -/
def spliceSchedJ (mid : ℕ) (s₁ s₂ : ℕ → RawPtSpecJ) (j : ℕ) : RawPtSpecJ :=
  if j < mid then s₁ j else s₂ j

/-- Pointwise match of a `PProg` point query `q` against `RawPtSpecJ` at `(cs, v)`. -/
def RawPtMatchJ {rJ : JJointFirstRung} {tJ : JJointTailChain}
    {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
    (Lq : ℕ) (cs : JFullSaltedCoins rJ tJ rB tB) (v : ℕ → Dig) (q : QB Lq) : RawPtSpecJ → Prop
  | .leaf id =>
      ∃ (leafKey : Option Dig) (colBytes : List UInt8) (hl : ((jLeafSalt cs id).toList ++ colBytes).length ≤ Lq),
        jKeyKind leafKey = .leaf ∧ q = (leafKey, ⟨(jLeafSalt cs id).toList ++ colBytes, hl⟩)
  | .node nk L R =>
      ∃ (hn : ((v L).toList ++ (v R).toList).length ≤ Lq),
        jKeyKind nk = .node ∧ q = (nk, ⟨(v L).toList ++ (v R).toList, hn⟩)
  | .squeeze tk m =>
      ∃ (ctr : UInt64) (hs : (squeezeMsg (v m) ctr).length ≤ Lq),
        q = (tk.key, ⟨squeezeMsg (v m) ctr, hs⟩)
  | .absorb tk m =>
      ∃ (label data : List UInt8) (ha : (absorbMsg (v m) label data).length ≤ Lq),
        q = (tk.key, ⟨absorbMsg (v m) label data, ha⟩)
  | .absorbJStmt m =>
      ∃ (data : List UInt8) (ha : (absorbMsg (v m) labJStmt data).length ≤ Lq),
        q = (JTrTag.stage.key, ⟨absorbMsg (v m) labJStmt data, ha⟩)
  | .absorbJRoot m =>
      ∃ (st : Dig) (data : List UInt8) (ha : (absorbMsg st labJRoot data).length ≤ Lq),
        q = (JTrTag.stage.key, ⟨absorbMsg st labJRoot data, ha⟩) ∧ qLastDig q = v m
  | .absorbLast tk m =>
      ∃ (st : Dig) (label data : List UInt8) (ha : (absorbMsg st label data).length ≤ Lq),
        q = (tk.key, ⟨absorbMsg st label data, ha⟩) ∧ qLastDig q = v m

theorem RawPtMatchJ.keyKind {rJ : JJointFirstRung} {tJ : JJointTailChain}
    {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
    {Lq : ℕ} {cs : JFullSaltedCoins rJ tJ rB tB} {v : ℕ → Dig} {q : QB Lq} {r : RawPtSpecJ}
    (hm : RawPtMatchJ Lq cs v q r) : jKeyKind q.1 = r.kind := by
  cases r with
  | leaf _ => obtain ⟨k, _, _, hk, rfl⟩ := hm; exact hk
  | node _ _ _ => obtain ⟨_, hk, rfl⟩ := hm; exact hk
  | squeeze tk _ => obtain ⟨_, _, rfl⟩ := hm; exact jKeyKind_trTag tk
  | absorb tk _ => obtain ⟨_, _, _, rfl⟩ := hm; exact jKeyKind_trTag tk
  | absorbJStmt _ => obtain ⟨_, _, rfl⟩ := hm; exact jKeyKind_trTag .stage
  | absorbJRoot _ => obtain ⟨_, _, _, rfl, _⟩ := hm; exact jKeyKind_trTag .stage
  | absorbLast tk _ => obtain ⟨_, _, _, _, rfl, _⟩ := hm; exact jKeyKind_trTag tk

theorem RawPtMatchJ.trKey {rJ : JJointFirstRung} {tJ : JJointTailChain}
    {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
    {Lq : ℕ} {cs : JFullSaltedCoins rJ tJ rB tB} {v : ℕ → Dig} {q : QB Lq} {r : RawPtSpecJ} {tk : JTrTag}
    (hm : RawPtMatchJ Lq cs v q r) (htk : r.trTag = some tk) : q.1 = tk.key := by
  cases r with
  | leaf _ => cases htk
  | node _ _ _ => cases htk
  | squeeze tk' _ => cases htk; obtain ⟨_, _, rfl⟩ := hm; rfl
  | absorb tk' _ => cases htk; obtain ⟨_, _, _, rfl⟩ := hm; rfl
  | absorbJStmt _ => cases htk; obtain ⟨_, _, rfl⟩ := hm; rfl
  | absorbJRoot _ => cases htk; obtain ⟨_, _, _, rfl, _⟩ := hm; rfl
  | absorbLast tk' _ => cases htk; obtain ⟨_, _, _, _, rfl, _⟩ := hm; rfl

theorem rawPtMatch_toJ {rJ : JJointFirstRung} {tJ : JJointTailChain}
    {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
    {Lq : ℕ} {tag : MTag} {tk : JTrTag} {domain shape : List UInt8}
    {c₀ : ShdCoins} {cs : JFullSaltedCoins rJ tJ rB tB} {v : ℕ → Dig} {q : QB Lq} {r : RawPtSpec}
    (hnode : jKeyKind tag.node = .node)
    (hnoLeaf : ∀ id, r ≠ .leaf id)
    (hm : RawPtMatch Lq tag tk.key domain shape c₀ v q r) :
    RawPtMatchJ Lq cs v q (rawPtSpecToJ tk tag.node r) := by
  cases r with
  | leaf id => exact absurd rfl (hnoLeaf id)
  | node L R =>
    obtain ⟨hn, hq⟩ := hm
    exact ⟨hn, hnode, hq⟩
  | squeeze m => exact hm
  | absorb m =>
    obtain ⟨lab, dat, ha, _, _, hq⟩ := hm
    exact ⟨lab, dat, ha, hq⟩
  | absorbExp m =>
    obtain ⟨st, lab, dat, ha, _, _, hq, hlast, _⟩ := hm
    exact ⟨st, lab, dat, ha, hq, hlast⟩

/-- **Compositional Profile J v2 Hoare-triple schedule contract (`SliceSpecJ`)**:
tracks three independent transcript chains (`st : JTrTag → TrChainState base`), oracle-dependent `DepInD depS`,
exact kind counts, tree/leaf disjointness, node child disjointness, and per-tag transcript ordering. -/
structure SliceSpecJ {α : Type}
    {rJ : JJointFirstRung} {tJ : JJointTailChain}
    {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
    (Lq : ℕ) (depS : (QB Lq → Dig) → Set (QB Lq))
    (cs : JFullSaltedCoins rJ tJ rB tB) (p : PProg (QB Lq) Dig α)
    (base len nT nL nN : ℕ)
    (stIn : JTrTag → TrChainState base) (stOut : JTrTag → TrChainState (base + len))
    (trees : JTreeId → Prop) (sched : ℕ → RawPtSpecJ)
    (pre : (QB Lq → Dig) → (ℕ → Dig) → Prop)
    (post : (QB Lq → Dig) → (ℕ → Dig) → α → Prop) : Prop where
  hptLen : p.PtLen len
  hdepInD : ∀ H, DepInD depS H p
  hstep : ∀ tk, TrChainStep (stIn tk) (stOut tk)
  hcntT : ((Finset.range len).filter (fun k => (sched (base + k)).kind = .tr)).card ≤ nT
  hcntL : ((Finset.range len).filter (fun k => (sched (base + k)).kind = .leaf)).card ≤ nL
  hcntN : ((Finset.range len).filter (fun k => (sched (base + k)).kind = .node)).card ≤ nN
  hleaf_tree : ∀ j id, base ≤ j → j < base + len → sched j = .leaf id → trees id.1
  hleaf_inj : ∀ i j id₁ id₂, base ≤ i → i < base + len → base ≤ j → j < base + len →
    sched i = .leaf id₁ → sched j = .leaf id₂ → i ≠ j → id₁ ≠ id₂
  hnode_bounds : ∀ j nk L R, base ≤ j → j < base + len → sched j = .node nk L R →
    base ≤ L ∧ L < R ∧ R < j
  hnode_disj : ∀ i j nk₁ L₁ R₁ nk₂ L₂ R₂, base ≤ i → i < base + len → base ≤ j → j < base + len →
    sched i = .node nk₁ L₁ R₁ → sched j = .node nk₂ L₂ R₂ → i ≠ j → L₁ ≠ L₂ ∧ R₁ ≠ L₂
  htr_lt : ∀ j tk, base ≤ j → j < base + len → (sched j).trTag = some tk → (sched j).trM < j
  htr_entry : ∀ j tk, base ≤ j → j < base + len → (sched j).trTag = some tk →
    (stIn tk).hasTip = true →
    if (stIn tk).afterPosTag = false then (stIn tk).trTip ≤ (sched j).trM
    else ((stIn tk).trTip ≤ (sched j).trM ∧ (sched j).isAbsorb = true) ∨ base ≤ (sched j).trM
  htr_exit : ∀ i tk, base ≤ i → i < base + len → (sched i).trTag = some tk →
    (stOut tk).hasTip = true ∧
    (if (stOut tk).afterPosTag = false then i ≤ (stOut tk).trTip
     else i ≤ (stOut tk).trTip ∨ (sched i).isSqueeze = true)
  htr_internal : ∀ i j tk, base ≤ i → i < j → j < base + len →
    (sched i).trTag = some tk → (sched j).trTag = some tk →
    i ≤ (sched j).trM
      ∨ ((sched i).isSqueeze = true ∧ (sched j).isAbsorb = true)
      ∨ ((sched i).isJStmt = true ∧ (sched j).isJRoot = true)
  hpt_match : ∀ H v j, pre H v → base ≤ j → j < base + len →
    ∃ q, p.ptAt H v base j = some q ∧ RawPtMatchJ Lq cs v q (sched j)
  hpost : ∀ H v, pre H v → post H v (p.res H v base)

private theorem card_filter_range_add_j (a b : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    ((Finset.range (a + b)).filter P).card
      = ((Finset.range a).filter P).card + ((Finset.range b).filter (fun k => P (a + k))).card := by
  have hsplit : Finset.range (a + b) = Finset.range a ∪ (Finset.range b).image (a + ·) := by
    ext x
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_image]
    constructor
    · intro hx
      by_cases hxa : x < a
      · exact Or.inl hxa
      · exact Or.inr ⟨x - a, by omega, by omega⟩
    · rintro (h | ⟨k, hk, rfl⟩) <;> omega
  have hdisj : Disjoint ((Finset.range a).filter P) (((Finset.range b).image (a + ·)).filter P) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have h1 : x < a := Finset.mem_range.mp (Finset.mem_filter.mp hx1).1
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hx2).1
    omega
  rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint hdisj]
  congr 1
  have himg : ((Finset.range b).image (a + ·)).filter P
      = ((Finset.range b).filter (fun k => P (a + k))).image (a + ·) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨k, hk, rfl⟩, hP⟩; exact ⟨k, ⟨hk, hP⟩, rfl⟩
    · rintro ⟨k, ⟨hk, hP⟩, rfl⟩; exact ⟨⟨k, hk, rfl⟩, hP⟩
  rw [himg, Finset.card_image_of_injective _ (fun _ _ h => by omega)]

/-- Lift a single `TrChainState` at tag `tk` to a 3-tag family by keeping all other tags unchanged (cast to `base + len`). -/
def trStateUpd {base len : ℕ} (st : JTrTag → TrChainState base) (tk : JTrTag)
    (stNew : TrChainState (base + len)) : JTrTag → TrChainState (base + len) :=
  fun tk' =>
    if tk' = tk then stNew
    else ⟨(st tk').hasTip, (st tk').trTip, fun h => by have := (st tk').htip_lt h; omega,
      (st tk').afterPosTag, (st tk').hpos⟩

theorem trStateUpd_self {base len : ℕ} (st : JTrTag → TrChainState base) (tk : JTrTag)
    (stNew : TrChainState (base + len)) :
    trStateUpd st tk stNew tk = stNew := by
  unfold trStateUpd; rw [ite_eq_left rfl]

theorem trStateUpd_ne {base len : ℕ} (st : JTrTag → TrChainState base) {tk tk' : JTrTag}
    (hne : tk' ≠ tk) (stNew : TrChainState (base + len)) :
    trStateUpd st tk stNew tk' =
      ⟨(st tk').hasTip, (st tk').trTip, fun h => by have := (st tk').htip_lt h; omega,
        (st tk').afterPosTag, (st tk').hpos⟩ := by
  unfold trStateUpd; rw [ite_eq_right hne]

/-- Cast a 3-tag transcript state family along a length equality `n = m`. -/
def trStateCast {n m : ℕ} (h : n = m) (st : JTrTag → TrChainState n) : JTrTag → TrChainState m :=
  fun tk => (st tk).cast h

/-- Keep all 3 transcript states unchanged while advancing `base` by `len`. -/
def trStateKeep {base : ℕ} (len : ℕ) (st : JTrTag → TrChainState base) : JTrTag → TrChainState (base + len) :=
  fun tk => ⟨(st tk).hasTip, (st tk).trTip, fun h => by have := (st tk).htip_lt h; omega,
    (st tk).afterPosTag, (st tk).hpos⟩

/-- **Zero-duplication R13 transport (`SliceSpecJ.of_r13_noLeaf`)**:
lifts ANY non-leaf, zero-node, zero-dep R13 `SliceSpec` (all 15 non-Merkle atomic combinators in
`HonestShieldZKFixedOps` and `HonestShieldZKFixedSegs`) directly into `SliceSpecJ` at any `tk : JTrTag`! -/
theorem SliceSpecJ.of_r13_noLeaf {α : Type}
    {rJ : JJointFirstRung} {tJ : JJointTailChain}
    {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
    {Lq : ℕ} {tag : MTag} {tk : JTrTag} {domain shape : List UInt8}
    {c₀ : ShdCoins} (depS : (QB Lq → Dig) → Set (QB Lq))
    (cs : JFullSaltedCoins rJ tJ rB tB) {p : PProg (QB Lq) Dig α}
    {base len nQ nTrK nT : ℕ}
    {stInAll : JTrTag → TrChainState base} {stOutTk : TrChainState (base + len)}
    {sched : ℕ → RawPtSpec}
    {pre : (QB Lq → Dig) → (ℕ → Dig) → Prop}
    {post : (QB Lq → Dig) → (ℕ → Dig) → α → Prop}
    (hdep : ∀ H, DepInD depS H p)
    (hnode : jKeyKind tag.node = .node)
    (h : SliceSpec Lq tag tk.key domain shape c₀ p base len nQ nTrK nT 0 0 (stInAll tk) stOutTk
      (fun _ => False) sched pre post) :
    SliceSpecJ Lq depS cs p base len nT 0 0 stInAll (trStateUpd stInAll tk stOutTk)
      (fun _ => False) (rawPtSpecToJ tk tag.node ∘ sched) pre post := by
  have hnoLeaf : ∀ j, base ≤ j → j < base + len → ∀ id, sched j ≠ .leaf id :=
    fun j h1 h2 id hs => h.hleaf_tree j id h1 h2 hs
  have hnoNode : ∀ j, base ≤ j → j < base + len → ∀ L R, sched j ≠ .node L R := by
    intro j h1 h2 L R hs
    have h0 := h.hcntN
    have hmem : j - base ∈ (Finset.range len).filter (fun k => (sched (base + k)).kind = .node) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
      rw [show base + (j - base) = j by omega, hs]; rfl
    have hpos : 0 < ((Finset.range len).filter (fun k => (sched (base + k)).kind = .node)).card :=
      Finset.card_pos.mpr ⟨j - base, hmem⟩
    omega
  have hkind_eq : ∀ k, k < len →
      (((rawPtSpecToJ tk tag.node ∘ sched) (base + k)).kind = .tr ↔ (sched (base + k)).kind = .tr) := by
    intro k hk
    have hnl := hnoLeaf (base + k) (by omega) (by omega)
    have hnn := hnoNode (base + k) (by omega) (by omega)
    cases hs : sched (base + k) with
    | leaf id => exact absurd hs (hnl id)
    | node L R => exact absurd hs (hnn L R)
    | squeeze _ => simp only [Function.comp_apply, hs, rawPtSpecToJ, RawPtSpecJ.kind, RawPtSpec.kind]
    | absorb _ => simp only [Function.comp_apply, hs, rawPtSpecToJ, RawPtSpecJ.kind, RawPtSpec.kind]
    | absorbExp _ => simp only [Function.comp_apply, hs, rawPtSpecToJ, RawPtSpecJ.kind, RawPtSpec.kind]
  refine
    { hptLen := h.hptLen
      hdepInD := hdep
      hstep := fun tk' => by
        by_cases htk : tk' = tk
        · subst htk; rw [trStateUpd_self]; exact h.hstep
        · rw [trStateUpd_ne stInAll htk]
          exact fun ht => ⟨ht, le_rfl, fun hp => Or.inr ⟨hp, rfl⟩⟩
      hcntT := by
        have hEq : (Finset.range len).filter (fun k => ((rawPtSpecToJ tk tag.node ∘ sched) (base + k)).kind = .tr)
            = (Finset.range len).filter (fun k => (sched (base + k)).kind = .tr) :=
          Finset.filter_congr fun k hk => hkind_eq k (Finset.mem_range.mp hk)
        rw [hEq]; exact h.hcntT
      hcntL := by
        have hemp : (Finset.range len).filter (fun k => ((rawPtSpecToJ tk tag.node ∘ sched) (base + k)).kind = .leaf) = ∅ := by
          refine Finset.filter_eq_empty_iff.mpr fun k hk hlf => ?_
          have hnl := hnoLeaf (base + k) (by omega) (by have := Finset.mem_range.mp hk; omega)
          cases hs : sched (base + k) with
          | leaf id => exact hnl id hs
          | node _ _ => simp [Function.comp, rawPtSpecToJ, RawPtSpecJ.kind, hs] at hlf
          | squeeze _ => simp [Function.comp, rawPtSpecToJ, RawPtSpecJ.kind, hs] at hlf
          | absorb _ => simp [Function.comp, rawPtSpecToJ, RawPtSpecJ.kind, hs] at hlf
          | absorbExp _ => simp [Function.comp, rawPtSpecToJ, RawPtSpecJ.kind, hs] at hlf
        rw [hemp, Finset.card_empty]
      hcntN := by
        have hemp : (Finset.range len).filter (fun k => ((rawPtSpecToJ tk tag.node ∘ sched) (base + k)).kind = .node) = ∅ := by
          refine Finset.filter_eq_empty_iff.mpr fun k hk hnd => ?_
          have hnn := hnoNode (base + k) (by omega) (by have := Finset.mem_range.mp hk; omega)
          cases hs : sched (base + k) with
          | leaf id => exact hnoLeaf (base + k) (by omega) (by have := Finset.mem_range.mp hk; omega) id hs
          | node L R => exact hnn L R hs
          | squeeze _ => simp [Function.comp, rawPtSpecToJ, RawPtSpecJ.kind, hs] at hnd
          | absorb _ => simp [Function.comp, rawPtSpecToJ, RawPtSpecJ.kind, hs] at hnd
          | absorbExp _ => simp [Function.comp, rawPtSpecToJ, RawPtSpecJ.kind, hs] at hnd
        rw [hemp, Finset.card_empty]
      hleaf_tree := fun j id _ _ hs => absurd hs (rawPtSpecToJ_ne_leaf tk tag.node (sched j) id)
      hleaf_inj := fun i _ id₁ _ _ _ _ _ hsi _ _ => absurd hsi (rawPtSpecToJ_ne_leaf tk tag.node (sched i) id₁)
      hnode_bounds := fun j nk L R hlo hhi hs =>
        absurd ((rawPtSpecToJ_eq_node_iff tk tag.node nk (sched j) L R).mp hs).2 (hnoNode j hlo hhi L R)
      hnode_disj := fun i _ nk₁ L₁ R₁ _ _ _ hi1 hi2 _ _ hsi _ _ =>
        absurd ((rawPtSpecToJ_eq_node_iff tk tag.node nk₁ (sched i) L₁ R₁).mp hsi).2 (hnoNode i hi1 hi2 L₁ R₁)
      htr_lt := fun j tk' hlo hhi htr => by
        have hnl := hnoLeaf j hlo hhi
        rw [Function.comp_apply, rawPtSpecToJ_trTag tk tag.node hnl] at htr
        by_cases his : (sched j).isTr = true
        · rw [ite_eq_left his] at htr
          rw [Function.comp_apply, rawPtSpecToJ_trM tk tag.node hnl]
          exact h.htr_lt j hlo hhi his
        · rw [ite_eq_right his] at htr; cases htr
      htr_entry := fun j tk' hlo hhi htr htip => by
        have hnl := hnoLeaf j hlo hhi
        rw [Function.comp_apply, rawPtSpecToJ_trTag tk tag.node hnl] at htr
        by_cases his : (sched j).isTr = true
        · rw [ite_eq_left his] at htr
          have htkEq : tk = tk' := Option.some.inj htr
          subst htkEq
          rw [Function.comp_apply, rawPtSpecToJ_trM tk tag.node hnl, rawPtSpecToJ_isAbsorb tk tag.node hnl]
          exact h.htr_entry j hlo hhi his htip
        · rw [ite_eq_right his] at htr; cases htr
      htr_exit := fun i tk' hlo hhi htr => by
        have hnl := hnoLeaf i hlo hhi
        rw [Function.comp_apply, rawPtSpecToJ_trTag tk tag.node hnl] at htr
        by_cases his : (sched i).isTr = true
        · rw [ite_eq_left his] at htr
          have htkEq : tk = tk' := Option.some.inj htr
          subst htkEq
          rw [trStateUpd_self, Function.comp_apply, rawPtSpecToJ_isSqueeze tk tag.node hnl]
          exact h.htr_exit i hlo hhi his
        · rw [ite_eq_right his] at htr; cases htr
      htr_internal := fun i j tk' hi1 hij hj2 hti htj => by
        have hnli := hnoLeaf i hi1 (by omega)
        have hnlj := hnoLeaf j (by omega) hj2
        rw [Function.comp_apply, rawPtSpecToJ_trTag tk tag.node hnli] at hti
        rw [Function.comp_apply, rawPtSpecToJ_trTag tk tag.node hnlj] at htj
        by_cases hi : (sched i).isTr = true
        · rw [ite_eq_left hi] at hti
          by_cases hj : (sched j).isTr = true
          · rw [ite_eq_left hj] at htj
            rw [Function.comp_apply, rawPtSpecToJ_trM tk tag.node hnlj, Function.comp_apply,
              rawPtSpecToJ_isSqueeze tk tag.node hnli, rawPtSpecToJ_isAbsorb tk tag.node hnlj]
            rcases h.htr_internal i j hi1 hij hj2 hi hj with h1 | h2
            · exact Or.inl h1
            · exact Or.inr (Or.inl h2)
          · rw [ite_eq_right hj] at htj; cases htj
        · rw [ite_eq_right hi] at hti; cases hti
      hpt_match := fun H v j hpre hlo hhi => by
        obtain ⟨q, hpt, hmat⟩ := h.hpt_match H v j hpre hlo hhi
        exact ⟨q, hpt, rawPtMatch_toJ hnode (hnoLeaf j hlo hhi) hmat⟩
      hpost := h.hpost }

/-- One-liner specialization of `SliceSpecJ.of_r13_noLeaf` for any pure-`.pt` R13 combinator
(no leaves, no nodes, no `.dep` queries) at any `tk : JTrTag`. -/
theorem SliceSpecJ.of_r13_purePt {α : Type}
    {rJ : JJointFirstRung} {tJ : JJointTailChain}
    {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
    {Lq : ℕ} {tk : JTrTag} {domain shape : List UInt8}
    {c₀ : ShdCoins} {depS : (QB Lq → Dig) → Set (QB Lq)}
    {cs : JFullSaltedCoins rJ tJ rB tB} {p : PProg (QB Lq) Dig α}
    {base len nQ nTrK nT : ℕ}
    {stInAll : JTrTag → TrChainState base} {stOutTk : TrChainState (base + len)}
    {sched : ℕ → RawPtSpec}
    {pre : (QB Lq → Dig) → (ℕ → Dig) → Prop}
    {post : (QB Lq → Dig) → (ℕ → Dig) → α → Prop}
    (hp : PurePt p len)
    (h : SliceSpec Lq jV2StageTag tk.key domain shape c₀ p base len nQ nTrK nT 0 0
      (stInAll tk) stOutTk (fun _ => False) sched pre post) :
    SliceSpecJ Lq depS cs p base len nT 0 0 stInAll (trStateUpd stInAll tk stOutTk)
      (fun _ => False) (rawPtSpecToJ tk jV2StageTag.node ∘ sched) pre post :=
  SliceSpecJ.of_r13_noLeaf (depS := depS) (cs := cs) (fun _ => depInD_of_purePt hp) jKeyKind_stageNode h

/-- **Compositional `andThen` theorem for `SliceSpecJ`**: composes two slices `(base, len₁)` and
`(base + len₁, len₂)` in O(1), maintaining all 3 transcript chains, tree disjointness, leaf injectivity,
node child disjointness, and Hoare postconditions. -/
theorem SliceSpecJ.andThen {α β : Type}
    {rJ : JJointFirstRung} {tJ : JJointTailChain}
    {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
    {Lq : ℕ} {depS : (QB Lq → Dig) → Set (QB Lq)}
    {cs : JFullSaltedCoins rJ tJ rB tB} {p : PProg (QB Lq) Dig α} {f : α → PProg (QB Lq) Dig β}
    {base len₁ len₂ nT₁ nT₂ nL₁ nL₂ nN₁ nN₂ : ℕ}
    {stIn : JTrTag → TrChainState base}
    {stMid : JTrTag → TrChainState (base + len₁)}
    {stOut : JTrTag → TrChainState (base + len₁ + len₂)}
    {trees₁ trees₂ : JTreeId → Prop}
    {sched₁ sched₂ : ℕ → RawPtSpecJ}
    {pre : (QB Lq → Dig) → (ℕ → Dig) → Prop}
    {mid : (QB Lq → Dig) → (ℕ → Dig) → α → Prop}
    {post : (QB Lq → Dig) → (ℕ → Dig) → β → Prop}
    (h1 : SliceSpecJ Lq depS cs p base len₁ nT₁ nL₁ nN₁ stIn stMid trees₁ sched₁ pre mid)
    (h2 : ∀ a, SliceSpecJ Lq depS cs (f a) (base + len₁) len₂ nT₂ nL₂ nN₂ stMid stOut trees₂ sched₂
      (fun H v => mid H v a) post)
    (hdisj : ∀ t, trees₁ t → ¬ trees₂ t) :
    SliceSpecJ Lq depS cs (p.andThen f) base (len₁ + len₂) (nT₁ + nT₂) (nL₁ + nL₂) (nN₁ + nN₂)
      stIn (trStateCast (Nat.add_assoc base len₁ len₂) stOut)
      (fun t => trees₁ t ∨ trees₂ t) (spliceSchedJ (base + len₁) sched₁ sched₂) pre post := by
  have h12_cnt : ∀ (kd : JQKind),
      ((Finset.range (len₁ + len₂)).filter (fun k => (spliceSchedJ (base + len₁) sched₁ sched₂ (base + k)).kind = kd)).card
        = ((Finset.range len₁).filter (fun k => (sched₁ (base + k)).kind = kd)).card
          + ((Finset.range len₂).filter (fun k => (sched₂ (base + len₁ + k)).kind = kd)).card := by
    intro kd
    rw [card_filter_range_add_j len₁ len₂]
    congr 1
    · congr 1
      refine Finset.filter_congr fun k hk => ?_
      have hk' := Finset.mem_range.mp hk
      unfold spliceSchedJ; rw [ite_eq_left (by omega)]
    · congr 1
      refine Finset.filter_congr fun k _ => ?_
      unfold spliceSchedJ; rw [ite_eq_right (by omega), Nat.add_assoc]
  have h1_res := fun (H : QB Lq → Dig) (v : ℕ → Dig) => p.res H v base
  have h2_any : SliceSpecJ Lq depS cs (f (p.res (fun _ => default) (fun _ => default) base))
      (base + len₁) len₂ nT₂ nL₂ nN₂ stMid stOut trees₂ sched₂
      (fun H v => mid H v (p.res (fun _ => default) (fun _ => default) base)) post := h2 _
  refine
    { hptLen := PProg.PtLen.andThen h1.hptLen (fun a => (h2 a).hptLen)
      hdepInD := fun H => depInD_andThen p f (h1.hdepInD H) (fun a => (h2 a).hdepInD H)
      hstep := fun tk => trChainStep_trans (Nat.le_add_right base len₁) (h1.hstep tk) (h2_any.hstep tk)
      hcntT := by rw [h12_cnt .tr]; exact Nat.add_le_add h1.hcntT h2_any.hcntT
      hcntL := by rw [h12_cnt .leaf]; exact Nat.add_le_add h1.hcntL h2_any.hcntL
      hcntN := by rw [h12_cnt .node]; exact Nat.add_le_add h1.hcntN h2_any.hcntN
      hleaf_tree := fun j id hlo hhi hs => by
        unfold spliceSchedJ at hs
        by_cases hlt : j < base + len₁
        · rw [ite_eq_left hlt] at hs; exact Or.inl (h1.hleaf_tree j id hlo hlt hs)
        · rw [ite_eq_right hlt] at hs; exact Or.inr (h2_any.hleaf_tree j id (by omega) (by omega) hs)
      hleaf_inj := fun i j id₁ id₂ hi1 hi2 hj1 hj2 hsi hsj hij => by
        unfold spliceSchedJ at hsi hsj
        by_cases hi : i < base + len₁ <;> by_cases hj : j < base + len₁
        · rw [ite_eq_left hi] at hsi; rw [ite_eq_left hj] at hsj
          exact h1.hleaf_inj i j id₁ id₂ hi1 hi hj1 hj hsi hsj hij
        · rw [ite_eq_left hi] at hsi; rw [ite_eq_right hj] at hsj
          intro heq
          have ht1 := h1.hleaf_tree i id₁ hi1 hi hsi
          have ht2 := h2_any.hleaf_tree j id₂ (by omega) (by omega) hsj
          rw [← heq] at ht2
          exact hdisj id₁.1 ht1 ht2
        · rw [ite_eq_right hi] at hsi; rw [ite_eq_left hj] at hsj
          intro heq
          have ht1 := h2_any.hleaf_tree i id₁ (by omega) (by omega) hsi
          have ht2 := h1.hleaf_tree j id₂ hj1 hj hsj
          rw [heq] at ht1
          exact hdisj id₂.1 ht2 ht1
        · rw [ite_eq_right hi] at hsi; rw [ite_eq_right hj] at hsj
          exact h2_any.hleaf_inj i j id₁ id₂ (by omega) (by omega) (by omega) (by omega) hsi hsj hij
      hnode_bounds := fun j nk L R hlo hhi hs => by
        unfold spliceSchedJ at hs
        by_cases hlt : j < base + len₁
        · rw [ite_eq_left hlt] at hs; exact h1.hnode_bounds j nk L R hlo hlt hs
        · rw [ite_eq_right hlt] at hs
          have hb := h2_any.hnode_bounds j nk L R (by omega) (by omega) hs
          exact ⟨by omega, hb.2.1, hb.2.2⟩
      hnode_disj := fun i j nk₁ L₁ R₁ nk₂ L₂ R₂ hi1 hi2 hj1 hj2 hsi hsj hij => by
        unfold spliceSchedJ at hsi hsj
        by_cases hi : i < base + len₁ <;> by_cases hj : j < base + len₁
        · rw [ite_eq_left hi] at hsi; rw [ite_eq_left hj] at hsj
          exact h1.hnode_disj i j nk₁ L₁ R₁ nk₂ L₂ R₂ hi1 hi hj1 hj hsi hsj hij
        · rw [ite_eq_left hi] at hsi; rw [ite_eq_right hj] at hsj
          have hb1 := h1.hnode_bounds i nk₁ L₁ R₁ hi1 hi hsi
          have hb2 := h2_any.hnode_bounds j nk₂ L₂ R₂ (by omega) (by omega) hsj
          exact ⟨by omega, by omega⟩
        · rw [ite_eq_right hi] at hsi; rw [ite_eq_left hj] at hsj
          have hb1 := h2_any.hnode_bounds i nk₁ L₁ R₁ (by omega) (by omega) hsi
          have hb2 := h1.hnode_bounds j nk₂ L₂ R₂ hj1 hj hsj
          exact ⟨by omega, by omega⟩
        · rw [ite_eq_right hi] at hsi; rw [ite_eq_right hj] at hsj
          exact h2_any.hnode_disj i j nk₁ L₁ R₁ nk₂ L₂ R₂ (by omega) (by omega) (by omega) (by omega) hsi hsj hij
      htr_lt := fun j tk hlo hhi htr => by
        unfold spliceSchedJ at htr ⊢
        by_cases hlt : j < base + len₁
        · rw [ite_eq_left hlt] at htr ⊢; exact h1.htr_lt j tk hlo hlt htr
        · rw [ite_eq_right hlt] at htr ⊢; exact h2_any.htr_lt j tk (by omega) (by omega) htr
      htr_entry := fun j tk hlo hhi htr htip => by
        unfold spliceSchedJ at htr ⊢
        by_cases hlt : j < base + len₁
        · rw [ite_eq_left hlt] at htr ⊢; exact h1.htr_entry j tk hlo hlt htr htip
        · rw [ite_eq_right hlt] at htr ⊢
          obtain ⟨htmid, hle, hpos⟩ := h1.hstep tk htip
          have he2 := h2_any.htr_entry j tk (by omega) (by omega) htr htmid
          by_cases hp1 : (stIn tk).afterPosTag = false
          · rw [ite_eq_left hp1]
            by_cases hp2 : (stMid tk).afterPosTag = false
            · rw [ite_eq_left hp2] at he2; omega
            · rw [ite_eq_right hp2] at he2
              rcases he2 with ⟨hm, _⟩ | hge
              · omega
              · have := (stIn tk).htip_lt htip; omega
          · rw [ite_eq_right hp1]
            have hp1t : (stIn tk).afterPosTag = true := by cases h : (stIn tk).afterPosTag <;> simp_all
            rcases hpos hp1t with hge | ⟨hp2t, heq⟩
            · by_cases hp2 : (stMid tk).afterPosTag = false
              · rw [ite_eq_left hp2] at he2; exact Or.inr (by omega)
              · rw [ite_eq_right hp2] at he2
                rcases he2 with ⟨hm, _⟩ | hge2
                · exact Or.inr (by omega)
                · exact Or.inr (by omega)
            · have hp2f : ¬ (stMid tk).afterPosTag = false := by rw [hp2t]; decide
              rw [ite_eq_right hp2f] at he2
              rcases he2 with ⟨hm, habs⟩ | hge2
              · exact Or.inl ⟨by omega, habs⟩
              · exact Or.inr (by omega)
      htr_exit := fun i tk hlo hhi htr => by
        unfold spliceSchedJ at htr ⊢
        by_cases hlt : i < base + len₁
        · rw [ite_eq_left hlt] at htr ⊢
          obtain ⟨htmid, hex1⟩ := h1.htr_exit i tk hlo hlt htr
          obtain ⟨htout, hle, hpos⟩ := h2_any.hstep tk htmid
          refine ⟨htout, ?_⟩
          cases hpo : (stOut tk).afterPosTag with
          | false =>
            simp only [trStateCast, TrChainState.cast, hpo, ↓reduceIte]
            cases hpm : (stMid tk).afterPosTag with
            | false => rw [hpm] at hex1; simp only [↓reduceIte] at hex1; omega
            | true =>
              rcases hpos hpm with hge | ⟨hpot, _⟩
              · omega
              · rw [hpot] at hpo; cases hpo
          | true =>
            simp only [trStateCast, TrChainState.cast, hpo, Bool.true_eq_false, ↓reduceIte]
            cases hpm : (stMid tk).afterPosTag with
            | false => rw [hpm] at hex1; simp only [↓reduceIte] at hex1; exact Or.inl (by omega)
            | true =>
              rw [hpm] at hex1; simp only [Bool.true_eq_false, ↓reduceIte] at hex1
              rcases hex1 with hle1 | hsq
              · exact Or.inl (by omega)
              · exact Or.inr hsq
        · rw [ite_eq_right hlt] at htr ⊢
          exact h2_any.htr_exit i tk (by omega) (by omega) htr
      htr_internal := fun i j tk hi1 hij hj2 hti htj => by
        unfold spliceSchedJ at hti htj ⊢
        by_cases hi : i < base + len₁ <;> by_cases hj : j < base + len₁
        · rw [ite_eq_left hi] at hti ⊢; rw [ite_eq_left hj] at htj ⊢
          exact h1.htr_internal i j tk hi1 hij hj hti htj
        · rw [ite_eq_left hi] at hti ⊢; rw [ite_eq_right hj] at htj ⊢
          obtain ⟨htmid, hex1⟩ := h1.htr_exit i tk hi1 hi hti
          have he2 := h2_any.htr_entry j tk (by omega) (by omega) htj htmid
          by_cases hpm : (stMid tk).afterPosTag = false
          · rw [ite_eq_left hpm] at hex1 he2
            exact Or.inl (by omega)
          · rw [ite_eq_right hpm] at hex1 he2
            rcases he2 with ⟨hm, habs⟩ | hge
            · rcases hex1 with hle1 | hsq
              · exact Or.inl (by omega)
              · exact Or.inr (Or.inl ⟨hsq, habs⟩)
            · exact Or.inl (by omega)
        · omega
        · rw [ite_eq_right hi] at hti ⊢; rw [ite_eq_right hj] at htj ⊢
          exact h2_any.htr_internal i j tk (by omega) hij (by omega) hti htj
      hpt_match := fun H v j hpre hlo hhi => by
        unfold spliceSchedJ
        by_cases hlt : j < base + len₁
        · rw [ite_eq_left hlt]
          obtain ⟨q, hpt, hmat⟩ := h1.hpt_match H v j hpre hlo hlt
          rw [PProg.ptAt_andThen_left H v p f len₁ base j h1.hptLen hlt]
          exact ⟨q, hpt, hmat⟩
        · rw [ite_eq_right hlt]
          have hmid := h1.hpost H v hpre
          obtain ⟨q, hpt, hmat⟩ := (h2 (p.res H v base)).hpt_match H v j hmid (by omega) (by omega)
          rw [PProg.ptAt_andThen_right H v p f len₁ base j h1.hptLen (by omega)]
          exact ⟨q, hpt, hmat⟩
      hpost := fun H v hpre => by
        rw [PProg.res_andThen H v p f len₁ base h1.hptLen]
        exact (h2 (p.res H v base)).hpost H v (h1.hpost H v hpre) }

/-- Convenience weakening / rewriting combinator for `SliceSpecJ`. -/
theorem SliceSpecJ.congr {α : Type}
    {rJ : JJointFirstRung} {tJ : JJointTailChain}
    {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
    {Lq : ℕ} {depS : (QB Lq → Dig) → Set (QB Lq)}
    {cs : JFullSaltedCoins rJ tJ rB tB} {p : PProg (QB Lq) Dig α}
    {base len len' nT nT' nL nL' nN nN' : ℕ}
    {stIn : JTrTag → TrChainState base}
    {stOut : JTrTag → TrChainState (base + len)}
    {stOut' : JTrTag → TrChainState (base + len')}
    {trees trees' : JTreeId → Prop}
    {sched : ℕ → RawPtSpecJ}
    {pre pre' : (QB Lq → Dig) → (ℕ → Dig) → Prop}
    {post post' : (QB Lq → Dig) → (ℕ → Dig) → α → Prop}
    (h : SliceSpecJ Lq depS cs p base len nT nL nN stIn stOut trees sched pre post)
    (hlen : len = len') (hT : nT ≤ nT') (hL : nL ≤ nL') (hN : nN ≤ nN')
    (hst : trStateCast (congrArg (base + ·) hlen) stOut = stOut')
    (htr : ∀ t, trees t → trees' t)
    (hpre : ∀ H v, pre' H v → pre H v)
    (hpost : ∀ H v a, pre' H v → post H v a → post' H v a) :
    SliceSpecJ Lq depS cs p base len' nT' nL' nN' stIn stOut' trees' sched pre' post' := by
  subst hlen
  have hst' : stOut = stOut' := by
    funext tk
    have htk := congrFun hst tk
    exact htk
  subst hst'
  exact
    { hptLen := h.hptLen
      hdepInD := h.hdepInD
      hstep := h.hstep
      hcntT := h.hcntT.trans hT
      hcntL := h.hcntL.trans hL
      hcntN := h.hcntN.trans hN
      hleaf_tree := fun j id h1 h2 hs => htr id.1 (h.hleaf_tree j id h1 h2 hs)
      hleaf_inj := h.hleaf_inj
      hnode_bounds := h.hnode_bounds
      hnode_disj := h.hnode_disj
      htr_lt := h.htr_lt
      htr_entry := h.htr_entry
      htr_exit := h.htr_exit
      htr_internal := h.htr_internal
      hpt_match := fun H v j hp h1 h2 => h.hpt_match H v j (hpre H v hp) h1 h2
      hpost := fun H v hp => hpost H v _ hp (h.hpost H v (hpre H v hp)) }

/-- Convenience `andThen` + `congr` sequencing combinator for `SliceSpecJ`. -/
theorem SliceSpecJ.seq {α β : Type}
    {rJ : JJointFirstRung} {tJ : JJointTailChain}
    {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
    {Lq : ℕ} {depS : (QB Lq → Dig) → Set (QB Lq)}
    {cs : JFullSaltedCoins rJ tJ rB tB} {p : PProg (QB Lq) Dig α} {f : α → PProg (QB Lq) Dig β}
    {base len₁ len₂ len nT₁ nT₂ nT nL₁ nL₂ nL nN₁ nN₂ nN : ℕ}
    {stIn : JTrTag → TrChainState base}
    {stMid : JTrTag → TrChainState (base + len₁)}
    {stOut₂ : JTrTag → TrChainState (base + len₁ + len₂)}
    {stOut : JTrTag → TrChainState (base + len)}
    {trees₁ trees₂ trees : JTreeId → Prop}
    {sched₁ sched₂ : ℕ → RawPtSpecJ}
    {pre pre' : (QB Lq → Dig) → (ℕ → Dig) → Prop}
    {mid : (QB Lq → Dig) → (ℕ → Dig) → α → Prop}
    {post post' : (QB Lq → Dig) → (ℕ → Dig) → β → Prop}
    (h1 : SliceSpecJ Lq depS cs p base len₁ nT₁ nL₁ nN₁ stIn stMid trees₁ sched₁ pre mid)
    (h2 : ∀ a, SliceSpecJ Lq depS cs (f a) (base + len₁) len₂ nT₂ nL₂ nN₂ stMid stOut₂ trees₂ sched₂
      (fun H v => mid H v a) post)
    (hdisj : ∀ t, trees₁ t → ¬ trees₂ t)
    (hlen : len₁ + len₂ = len) (hT : nT₁ + nT₂ ≤ nT) (hL : nL₁ + nL₂ ≤ nL) (hN : nN₁ + nN₂ ≤ nN)
    (hst : ∀ tk, (stOut₂ tk).hasTip = (stOut tk).hasTip ∧ (stOut₂ tk).trTip = (stOut tk).trTip
      ∧ (stOut₂ tk).afterPosTag = (stOut tk).afterPosTag)
    (htr : ∀ t, trees₁ t ∨ trees₂ t → trees t)
    (hpre : ∀ H v, pre' H v → pre H v)
    (hpost : ∀ H v b, pre' H v → post H v b → post' H v b) :
    SliceSpecJ Lq depS cs (p.andThen f) base len nT nL nN stIn stOut trees
      (spliceSchedJ (base + len₁) sched₁ sched₂) pre' post' :=
  (h1.andThen h2 hdisj).congr hlen hT hL hN
    (funext fun tk => TrChainState.ext (hst tk).1 (hst tk).2.1 (hst tk).2.2)
    htr hpre hpost

/-- Pure `.ret` slice (`0` points, preserves all 3 transcript states). -/
theorem retSliceSpecJ {α : Type}
    {rJ : JJointFirstRung} {tJ : JJointTailChain}
    {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
    {Lq : ℕ} {depS : (QB Lq → Dig) → Set (QB Lq)}
    {cs : JFullSaltedCoins rJ tJ rB tB} (a : α) (base : ℕ)
    (st : JTrTag → TrChainState base)
    (pre : (QB Lq → Dig) → (ℕ → Dig) → Prop)
    (post : (QB Lq → Dig) → (ℕ → Dig) → α → Prop)
    (hp : ∀ H v, pre H v → post H v a)
    (sched : ℕ → RawPtSpecJ := fun _ => .absorb .stage 0) :
    SliceSpecJ Lq depS cs (.ret a) base 0 0 0 0 st (trStateKeep 0 st)
      (fun _ => False) sched pre post where
  hptLen := rfl
  hdepInD := fun _ => trivial
  hstep := fun _ ht => ⟨ht, le_rfl, fun hp => Or.inr ⟨hp, rfl⟩⟩
  hcntT := by simp
  hcntL := by simp
  hcntN := by simp
  hleaf_tree := fun _ _ h1 h2 => by omega
  hleaf_inj := fun _ _ _ _ h1 h2 => by omega
  hnode_bounds := fun _ _ _ _ h1 h2 => by omega
  hnode_disj := fun _ _ _ _ _ _ _ _ h1 h2 => by omega
  htr_lt := fun _ _ h1 h2 => by omega
  htr_entry := fun _ _ h1 h2 => by omega
  htr_exit := fun _ _ h1 h2 => by omega
  htr_internal := fun _ _ _ h1 h2 h3 => by omega
  hpt_match := fun _ _ _ _ h1 h2 => by omega
  hpost := fun H v hpre => hp H v hpre

/-- Single-point `trAbsorbKeyed` slice at any `tk : JTrTag`, advancing `st tk` to `base` (either chaining
`t.state = v (st tk).trTip` or exposing a trailing digest `qLastDig = v m`). -/
theorem trAbsorbSliceSpecJ
    {rJ : JJointFirstRung} {tJ : JJointTailChain}
    {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
    {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) (depS : (QB Lq → Dig) → Set (QB Lq))
    (cs : JFullSaltedCoins rJ tJ rB tB) (tk : JTrTag) (t : Tr) (label : List UInt8)
    (hlab : label.length ≤ 64) (data : List UInt8) (base : ℕ)
    (st : JTrTag → TrChainState base) (htip : (st tk).hasTip = true) :
    SliceSpecJ Lq depS cs
      (trAbsorbKeyed Lq hL20 tk.key t label hlab data)
      base 1 1 0 0 st (trStateUpd st tk (trChainTip base 1 Nat.zero_lt_one))
      (fun _ => False) (fun _ => .absorb tk (st tk).trTip)
      (fun _ v => t.state = v (st tk).trTip)
      (fun _ v t' => t'.key = tk.key ∧ t'.state = v base ∧ t'.counter = t.counter) := by
  refine
    { hptLen := trAbsorbKeyed_ptLen Lq hL20 tk.key t label hlab data
      hdepInD := fun _ => depInD_of_purePt (trAbsorbKeyed_purePt Lq hL20 tk.key t label hlab data)
      hstep := fun tk' => by
        by_cases htk : tk' = tk
        · rcases htk with rfl
          rw [trStateUpd_self]
          intro _
          have hlt := (st tk').htip_lt htip
          exact ⟨rfl, by simp [trChainTip]; omega, fun _ => Or.inl (by simp [trChainTip])⟩
        · rw [trStateUpd_ne st htk]
          exact fun ht => ⟨ht, le_rfl, fun hp => Or.inr ⟨hp, rfl⟩⟩
      hcntT := by simp [RawPtSpecJ.kind]
      hcntL := by simp [RawPtSpecJ.kind]
      hcntN := by simp [RawPtSpecJ.kind]
      hleaf_tree := fun _ _ _ _ hs => by cases hs
      hleaf_inj := fun _ _ _ _ _ _ _ _ hs => by cases hs
      hnode_bounds := fun _ _ _ _ _ _ hs => by cases hs
      hnode_disj := fun _ _ _ _ _ _ _ _ _ _ _ _ hs => by cases hs
      htr_lt := fun j tk' hlo hhi htr => by
        have hlt := (st tk).htip_lt htip
        simp only [RawPtSpecJ.trM]; omega
      htr_entry := fun j tk' hlo hhi htr _ => by
        have htkEq : tk = tk' := Option.some.inj htr
        rcases htkEq with rfl
        simp only [RawPtSpecJ.trM, RawPtSpecJ.isAbsorb]
        split_ifs
        · exact le_rfl
        · exact Or.inl ⟨le_rfl, trivial⟩
      htr_exit := fun i tk' hlo hhi htr => by
        have htkEq : tk = tk' := Option.some.inj htr
        rcases htkEq with rfl
        rw [trStateUpd_self]
        simp only [trChainTip, ↓reduceIte]
        exact ⟨trivial, by omega⟩
      htr_internal := fun i j _ h1 h2 h3 => by omega
      hpt_match := fun H v j hpre hlo hhi => by
        have hj : j = base := by omega
        rw [hj]
        refine ⟨_, trAbsorbKeyed_ptAt Lq hL20 tk.key t label hlab data H v base, ?_⟩
        refine ⟨label, fitBytes Lq label data, fitBytes_fit Lq hL20 (v (st tk).trTip) label data hlab, ?_⟩
        rw [hpre]
      hpost := fun H v _ => by
        rw [trAbsorbKeyed_res Lq hL20 tk.key t label hlab data H v base]
        exact ⟨rfl, rfl, rfl⟩ }

/-- Single-point `trAbsorbKeyed` slice whose trailing 32 bytes equal `v m` (`.absorbLast tk m`),
for arbitrary `st` (works both when `(st tk).hasTip = false` and when `(st tk).trTip ≤ m`). -/
theorem trAbsorbLastSliceSpecJ
    {rJ : JJointFirstRung} {tJ : JJointTailChain}
    {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
    {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) (depS : (QB Lq → Dig) → Set (QB Lq))
    (cs : JFullSaltedCoins rJ tJ rB tB) (tk : JTrTag) (t : Tr) (label : List UInt8)
    (hlab : label.length ≤ 64) (data : List UInt8) (base m : ℕ) (hm : m < base)
    (st : JTrTag → TrChainState base)
    (hge : (st tk).hasTip = true → (st tk).trTip ≤ m)
    (pre : (QB Lq → Dig) → (ℕ → Dig) → Prop)
    (hlast : ∀ H v, pre H v →
      qLastDig (tk.key, ⟨absorbMsg t.state label (fitBytes Lq label data),
        fitBytes_fit Lq hL20 t.state label data hlab⟩) = v m) :
    SliceSpecJ Lq depS cs
      (trAbsorbKeyed Lq hL20 tk.key t label hlab data)
      base 1 1 0 0 st (trStateUpd st tk (trChainTip base 1 Nat.zero_lt_one))
      (fun _ => False) (fun _ => .absorbLast tk m)
      pre
      (fun _ v t' => t'.key = tk.key ∧ t'.state = v base ∧ t'.counter = t.counter) := by
  refine
    { hptLen := trAbsorbKeyed_ptLen Lq hL20 tk.key t label hlab data
      hdepInD := fun _ => depInD_of_purePt (trAbsorbKeyed_purePt Lq hL20 tk.key t label hlab data)
      hstep := fun tk' => by
        by_cases htk : tk' = tk
        · rcases htk with rfl
          rw [trStateUpd_self]
          intro ht
          have hlt := (st tk').htip_lt ht
          exact ⟨rfl, by simp [trChainTip]; omega, fun _ => Or.inl (by simp [trChainTip])⟩
        · rw [trStateUpd_ne st htk]
          exact fun ht => ⟨ht, le_rfl, fun hp => Or.inr ⟨hp, rfl⟩⟩
      hcntT := by simp [RawPtSpecJ.kind]
      hcntL := by simp [RawPtSpecJ.kind]
      hcntN := by simp [RawPtSpecJ.kind]
      hleaf_tree := fun _ _ _ _ hs => by cases hs
      hleaf_inj := fun _ _ _ _ _ _ _ _ hs => by cases hs
      hnode_bounds := fun _ _ _ _ _ _ hs => by cases hs
      hnode_disj := fun _ _ _ _ _ _ _ _ _ _ _ _ hs => by cases hs
      htr_lt := fun j _ hlo _ _ => by simp only [RawPtSpecJ.trM]; omega
      htr_entry := fun j tk' hlo hhi htr htip => by
        have htkEq : tk = tk' := Option.some.inj htr
        rcases htkEq with rfl
        simp only [RawPtSpecJ.trM, RawPtSpecJ.isAbsorb]
        split_ifs
        · exact hge htip
        · exact Or.inl ⟨hge htip, trivial⟩
      htr_exit := fun i tk' hlo hhi htr => by
        have htkEq : tk = tk' := Option.some.inj htr
        rcases htkEq with rfl
        rw [trStateUpd_self]
        simp only [trChainTip, ↓reduceIte]
        exact ⟨trivial, by omega⟩
      htr_internal := fun i j _ h1 h2 h3 => by omega
      hpt_match := fun H v j hpre hlo hhi => by
        have hj : j = base := by omega
        rw [hj]
        refine ⟨_, trAbsorbKeyed_ptAt Lq hL20 tk.key t label hlab data H v base, ?_⟩
        exact ⟨t.state, label, fitBytes Lq label data, fitBytes_fit Lq hL20 t.state label data hlab, rfl, hlast H v hpre⟩
      hpost := fun H v _ => by
        rw [trAbsorbKeyed_res Lq hL20 tk.key t label hlab data H v base]
        exact ⟨rfl, rfl, rfl⟩ }

/-- Single-point `trSqueezeKeyed` slice at any `tk : JTrTag`. -/
theorem trSqueezeSliceSpecJ
    {rJ : JJointFirstRung} {tJ : JJointTailChain}
    {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
    {Lq : ℕ} (h47 : 47 ≤ Lq) (depS : (QB Lq → Dig) → Set (QB Lq))
    (cs : JFullSaltedCoins rJ tJ rB tB) (tk : JTrTag) (t : Tr) (base : ℕ)
    (st : JTrTag → TrChainState base) (htip : (st tk).hasTip = true) (hnoPos : (st tk).afterPosTag = false) :
    SliceSpecJ Lq depS cs
      (trSqueezeKeyed Lq h47 tk.key t)
      base 1 1 0 0 st (trStateUpd st tk (trChainTip base 1 Nat.zero_lt_one))
      (fun _ => False) (fun _ => .squeeze tk (st tk).trTip)
      (fun _ v => t.state = v (st tk).trTip)
      (fun _ v r => r.1 = v base ∧ r.2.key = tk.key ∧ r.2.state = v base ∧ r.2.counter = t.counter + 1) := by
  refine
    { hptLen := trSqueezeKeyed_ptLen Lq h47 tk.key t
      hdepInD := fun _ => depInD_of_purePt (trSqueezeKeyed_purePt Lq h47 tk.key t)
      hstep := fun tk' => by
        by_cases htk : tk' = tk
        · rcases htk with rfl
          rw [trStateUpd_self]
          intro _
          have hlt := (st tk').htip_lt htip
          exact ⟨rfl, by simp [trChainTip]; omega, fun hp => by rw [hnoPos] at hp; cases hp⟩
        · rw [trStateUpd_ne st htk]
          exact fun ht => ⟨ht, le_rfl, fun hp => Or.inr ⟨hp, rfl⟩⟩
      hcntT := by simp [RawPtSpecJ.kind]
      hcntL := by simp [RawPtSpecJ.kind]
      hcntN := by simp [RawPtSpecJ.kind]
      hleaf_tree := fun _ _ _ _ hs => by cases hs
      hleaf_inj := fun _ _ _ _ _ _ _ _ hs => by cases hs
      hnode_bounds := fun _ _ _ _ _ _ hs => by cases hs
      hnode_disj := fun _ _ _ _ _ _ _ _ _ _ _ _ hs => by cases hs
      htr_lt := fun j _ hlo _ _ => by
        have hlt := (st tk).htip_lt htip
        simp only [RawPtSpecJ.trM]; omega
      htr_entry := fun j tk' _ _ htr _ => by
        have htkEq : tk = tk' := Option.some.inj htr
        rcases htkEq with rfl
        simp only [hnoPos, ↓reduceIte, RawPtSpecJ.trM]
        exact le_rfl
      htr_exit := fun i tk' hlo hhi htr => by
        have htkEq : tk = tk' := Option.some.inj htr
        rcases htkEq with rfl
        rw [trStateUpd_self]
        simp only [trChainTip, ↓reduceIte]
        exact ⟨trivial, by omega⟩
      htr_internal := fun i j _ h1 h2 h3 => by omega
      hpt_match := fun H v j hpre hlo hhi => by
        have hj : j = base := by omega
        rw [hj]
        refine ⟨_, trSqueezeKeyed_ptAt Lq h47 tk.key t H v base, ?_⟩
        exact ⟨t.counter, by rw [squeezeMsg_length]; exact h47, by rw [hpre]⟩
      hpost := fun H v _ => by
        exact ⟨rfl, rfl, rfl, rfl⟩ }

end SliceEngineJ

/-! ## 4. D109 Single-Query Salted Merkle Tree (`saltedMerkleFixedProg` & `saltedMerkleSliceSpecJ`) -/

section SaltedMerkle

/-- Emit `n` single-query D109 salted leaves `(tag.leaf, salt ‖ colBytes)` as pure `.pt` queries. -/
def saltedLeafLayerAux (Lq : ℕ) (tag : MTag) :
    ∀ (n : ℕ) (colOf : Fin n → List UInt8) (saltOf : Fin n → Dig),
      (∀ j, ((saltOf j).toList ++ colOf j).length ≤ Lq) →
      PProg (QB Lq) Dig (Fin n → Dig)
  | 0, _, _, _ => .ret (fun _ => zeroDig)
  | n + 1, colOf, saltOf, hfit =>
    .pt (tag.leaf, ⟨(saltOf 0).toList ++ colOf 0, hfit 0⟩) fun ld =>
      (saltedLeafLayerAux Lq tag n (fun j => colOf j.succ) (fun j => saltOf j.succ)
          (fun j => hfit j.succ)).andThen fun rest =>
        .ret (Fin.cons ld rest : Fin (n + 1) → Dig)

theorem saltedLeafLayerAux_run (Lq : ℕ) (tag : MTag) (G : QB Lq → Dig) :
    ∀ (n : ℕ) (colOf : Fin n → List UInt8) (saltOf : Fin n → Dig)
      (hfit : ∀ j, ((saltOf j).toList ++ colOf j).length ≤ Lq) (j : Fin n),
      (saltedLeafLayerAux Lq tag n colOf saltOf hfit).run G j =
        lrV2.leaf (liftH G) tag (saltOf j) (colOf j)
  | 0, _, _, _, j => by exact absurd j.isLt (Nat.not_lt_zero _)
  | n + 1, colOf, saltOf, hfit, j => by
    unfold saltedLeafLayerAux
    dsimp only [PProg.run]
    rw [PProg.run_andThen]
    dsimp only [PProg.run]
    refine Fin.cases ?_ (fun k => ?_) j
    · simp only [Fin.cons_zero]
      exact (liftH_eq G tag.leaf ((saltOf 0).toList ++ colOf 0) (hfit 0)).symm
    · simp only [Fin.cons_succ]
      exact saltedLeafLayerAux_run Lq tag G n _ _ _ k

theorem saltedLeafLayerAux_ptLen (Lq : ℕ) (tag : MTag) :
    ∀ (n : ℕ) (colOf : Fin n → List UInt8) (saltOf : Fin n → Dig)
      (hfit : ∀ j, ((saltOf j).toList ++ colOf j).length ≤ Lq),
      (saltedLeafLayerAux Lq tag n colOf saltOf hfit).PtLen n
  | 0, _, _, _ => rfl
  | n + 1, colOf, saltOf, hfit =>
    ⟨n, rfl, fun ld => by
      dsimp only
      have h1 := (saltedLeafLayerAux_ptLen Lq tag n (fun j => colOf j.succ)
          (fun j => saltOf j.succ) (fun j => hfit j.succ)).andThen
        (f := fun rest => PProg.ret (Fin.cons ld rest : Fin (n + 1) → Dig)) (n := 0) (fun _ => rfl)
      simpa only [Nat.add_zero] using h1⟩

theorem saltedLeafLayerAux_purePt (Lq : ℕ) (tag : MTag) :
    ∀ (n : ℕ) (colOf : Fin n → List UInt8) (saltOf : Fin n → Dig)
      (hfit : ∀ j, ((saltOf j).toList ++ colOf j).length ≤ Lq),
      PurePt (saltedLeafLayerAux Lq tag n colOf saltOf hfit) n
  | 0, _, _, _ => PurePt.ret _
  | n + 1, colOf, saltOf, hfit =>
    PurePt.pt _ _ fun _ =>
      ((saltedLeafLayerAux_purePt Lq tag n _ _ _).andThen fun _ => PurePt.ret _).mono (by omega)

theorem saltedLeafLayerAux_res (Lq : ℕ) (tag : MTag) (H : QB Lq → Dig) (v : ℕ → Dig) :
    ∀ (n : ℕ) (colOf : Fin n → List UInt8) (saltOf : Fin n → Dig)
      (hfit : ∀ j, ((saltOf j).toList ++ colOf j).length ≤ Lq) (base : ℕ) (j : Fin n),
      (saltedLeafLayerAux Lq tag n colOf saltOf hfit).res H v base j = v (base + j.val)
  | 0, _, _, _, _, j => by exact absurd j.isLt (Nat.not_lt_zero _)
  | n + 1, colOf, saltOf, hfit, base, j => by
    unfold saltedLeafLayerAux
    change PProg.res H v ((saltedLeafLayerAux Lq tag n (fun i => colOf i.succ) (fun i => saltOf i.succ)
        (fun i => hfit i.succ)).andThen fun rest =>
        .ret (Fin.cons (v base) rest : Fin (n + 1) → Dig)) (base + 1) j = v (base + j.val)
    rw [PProg.res_andThen H v _ _ n (base + 1) (saltedLeafLayerAux_ptLen Lq tag n _ _ _)]
    simp only [PProg.res]
    refine Fin.cases ?_ (fun k => ?_) j
    · simp only [Fin.cons_zero, Fin.val_zero, Nat.add_zero]
    · simp only [Fin.cons_succ, Fin.val_succ]
      rw [saltedLeafLayerAux_res Lq tag H v n _ _ _ (base + 1) k]
      congr 1; omega

theorem saltedLeafLayerAux_ptAt (Lq : ℕ) (tag : MTag) (H : QB Lq → Dig) (v : ℕ → Dig) :
    ∀ (n : ℕ) (colOf : Fin n → List UInt8) (saltOf : Fin n → Dig)
      (hfit : ∀ j, ((saltOf j).toList ++ colOf j).length ≤ Lq) (base : ℕ) (r : Fin n),
      (saltedLeafLayerAux Lq tag n colOf saltOf hfit).ptAt H v base (base + r.val) =
        some (tag.leaf, ⟨(saltOf r).toList ++ colOf r, hfit r⟩)
  | 0, _, _, _, _, r => by exact absurd r.isLt (Nat.not_lt_zero _)
  | n + 1, colOf, saltOf, hfit, base, r => by
    unfold saltedLeafLayerAux
    refine Fin.cases ?_ (fun k => ?_) r
    · change (if base + 0 = base then
        some ((tag.leaf, ⟨(saltOf 0).toList ++ colOf 0, hfit 0⟩) : QB Lq) else _) = _
      rw [ite_eq_left (Nat.add_zero base)]
    · have hne : base + k.succ.val ≠ base := by simp only [Fin.val_succ]; omega
      change (if base + k.succ.val = base then _ else
        PProg.ptAt H v ((saltedLeafLayerAux Lq tag n (fun i => colOf i.succ) (fun i => saltOf i.succ)
            (fun i => hfit i.succ)).andThen fun rest =>
          .ret (Fin.cons (v base) rest : Fin (n + 1) → Dig)) (base + 1) (base + k.succ.val)) = _
      rw [ite_eq_right hne]
      have hlt : base + k.succ.val < (base + 1) + n := by
        have hk := k.isLt; simp only [Fin.val_succ]; omega
      rw [PProg.ptAt_andThen_left H v _ _ n (base + 1) (base + k.succ.val)
        (saltedLeafLayerAux_ptLen Lq tag n _ _ _) hlt]
      have hidx : base + k.succ.val = (base + 1) + k.val := by simp only [Fin.val_succ]; omega
      rw [hidx]
      exact saltedLeafLayerAux_ptAt Lq tag H v n _ _ _ (base + 1) k

/-- **D109 single-query salted Merkle tree `PProg` (`2^d + (2^d - 1)` pure `.pt` queries, `0` `.dep`s)**:
commits `2^d` salted leaves `(tag.leaf, salt ‖ colBytes)` followed by `buildLevelsProg`, returning `MerkleLevels d`. -/
def saltedMerkleFixedProg (Lq : ℕ) (h64 : 64 ≤ Lq) (tag : MTag) (d : ℕ)
    (colOf : Fin (2 ^ d) → List UInt8) (saltOf : Fin (2 ^ d) → Dig)
    (hfit : ∀ j, ((saltOf j).toList ++ colOf j).length ≤ Lq) :
    PProg (QB Lq) Dig (MerkleLevels d) :=
  (saltedLeafLayerAux Lq tag (2 ^ d) colOf saltOf hfit).andThen fun leaves =>
    buildLevelsProg Lq h64 tag d leaves

theorem saltedMerkleFixedProg_ptLen (Lq : ℕ) (h64 : 64 ≤ Lq) (tag : MTag) (d : ℕ)
    (colOf : Fin (2 ^ d) → List UInt8) (saltOf : Fin (2 ^ d) → Dig)
    (hfit : ∀ j, ((saltOf j).toList ++ colOf j).length ≤ Lq) :
    (saltedMerkleFixedProg Lq h64 tag d colOf saltOf hfit).PtLen (2 ^ d + (2 ^ d - 1)) :=
  PProg.PtLen.andThen (saltedLeafLayerAux_ptLen Lq tag (2 ^ d) colOf saltOf hfit)
    (fun lv => buildLevelsProg_ptLen Lq h64 tag d lv)

theorem saltedMerkleFixedProg_purePt (Lq : ℕ) (h64 : 64 ≤ Lq) (tag : MTag) (d : ℕ)
    (colOf : Fin (2 ^ d) → List UInt8) (saltOf : Fin (2 ^ d) → Dig)
    (hfit : ∀ j, ((saltOf j).toList ++ colOf j).length ≤ Lq) :
    PurePt (saltedMerkleFixedProg Lq h64 tag d colOf saltOf hfit) (2 ^ d + (2 ^ d - 1)) :=
  (saltedLeafLayerAux_purePt Lq tag (2 ^ d) colOf saltOf hfit).andThen
    (fun lv => buildLevelsProg_purePt Lq h64 tag d lv)

theorem saltedMerkleFixedProg_res_eq (Lq : ℕ) (h64 : 64 ≤ Lq) (tag : MTag) (d : ℕ)
    (colOf : Fin (2 ^ d) → List UInt8) (saltOf : Fin (2 ^ d) → Dig)
    (hfit : ∀ j, ((saltOf j).toList ++ colOf j).length ≤ Lq)
    (H : QB Lq → Dig) (v : ℕ → Dig) (base : ℕ) :
    (saltedMerkleFixedProg Lq h64 tag d colOf saltOf hfit).res H v base = levelsOfV v d base := by
  unfold saltedMerkleFixedProg
  rw [PProg.res_andThen H v _ _ (2 ^ d) base (saltedLeafLayerAux_ptLen Lq tag (2 ^ d) colOf saltOf hfit)]
  have hres : (saltedLeafLayerAux Lq tag (2 ^ d) colOf saltOf hfit).res H v base
      = (fun j : Fin (2 ^ d) => v (base + j.val)) := by
    funext j; exact saltedLeafLayerAux_res Lq tag H v (2 ^ d) colOf saltOf hfit base j
  rw [hres]
  exact buildLevelsProg_res_eq Lq h64 tag H v d base

theorem saltedMerkleFixedProg_run (Lq : ℕ) (h64 : 64 ≤ Lq) (tag : MTag) (d : ℕ)
    (colOf : Fin (2 ^ d) → List UInt8) (saltOf : Fin (2 ^ d) → Dig)
    (hfit : ∀ j, ((saltOf j).toList ++ colOf j).length ≤ Lq)
    (G : QB Lq → Dig) (v : ℕ → Dig)
    (hv : ∀ (j : ℕ) (hj : j < 2 ^ d), lrV2.leaf (liftH G) tag (saltOf ⟨j, hj⟩) (colOf ⟨j, hj⟩) = v j) :
    ((saltedMerkleFixedProg Lq h64 tag d colOf saltOf hfit).run G).getRoot =
        ZK60.Complete.treeRoot (merkleEnc tag) (liftH G) d v
      ∧ ∀ (j : ℕ) (hj : j < 2 ^ d),
        ((saltedMerkleFixedProg Lq h64 tag d colOf saltOf hfit).run G).path j hj =
          ZK60.Complete.treePath (merkleEnc tag) (liftH G) d v j := by
  unfold saltedMerkleFixedProg
  rw [PProg.run_andThen]
  refine buildLevelsProg_run Lq h64 tag G d _ v fun j hj => ?_
  rw [saltedLeafLayerAux_run Lq tag G (2 ^ d) colOf saltOf hfit ⟨j, hj⟩]
  exact hv j hj

theorem saltedMerkleFixedProg_ptAt_leaf (Lq : ℕ) (h64 : 64 ≤ Lq) (tag : MTag) (d : ℕ)
    (colOf : Fin (2 ^ d) → List UInt8) (saltOf : Fin (2 ^ d) → Dig)
    (hfit : ∀ j, ((saltOf j).toList ++ colOf j).length ≤ Lq)
    (H : QB Lq → Dig) (v : ℕ → Dig) (base : ℕ) (r : Fin (2 ^ d)) :
    (saltedMerkleFixedProg Lq h64 tag d colOf saltOf hfit).ptAt H v base (base + r.val) =
      some (tag.leaf, ⟨(saltOf r).toList ++ colOf r, hfit r⟩) := by
  unfold saltedMerkleFixedProg
  rw [PProg.ptAt_andThen_left H v _ _ (2 ^ d) base (base + r.val)
    (saltedLeafLayerAux_ptLen Lq tag (2 ^ d) colOf saltOf hfit) (Nat.add_lt_add_left r.isLt base)]
  exact saltedLeafLayerAux_ptAt Lq tag H v (2 ^ d) colOf saltOf hfit base r

theorem saltedMerkleFixedProg_ptAt_node (Lq : ℕ) (h64 : 64 ≤ Lq) (tag : MTag) (d : ℕ)
    (colOf : Fin (2 ^ d) → List UInt8) (saltOf : Fin (2 ^ d) → Dig)
    (hfit : ∀ j, ((saltOf j).toList ++ colOf j).length ≤ Lq)
    (H : QB Lq → Dig) (v : ℕ → Dig) (base m : ℕ) (hm : m < 2 ^ d - 1) :
    (saltedMerkleFixedProg Lq h64 tag d colOf saltOf hfit).ptAt H v base (base + 2 ^ d + m) =
      some (tag.node, ⟨(v (base + (merkleChildOff d m).1)).toList ++ (v (base + (merkleChildOff d m).2)).toList,
        by rw [digPair_length]; exact h64⟩) := by
  unfold saltedMerkleFixedProg
  rw [PProg.ptAt_andThen_right H v _ _ (2 ^ d) base (base + 2 ^ d + m)
    (saltedLeafLayerAux_ptLen Lq tag (2 ^ d) colOf saltOf hfit) (by omega)]
  have hres : (saltedLeafLayerAux Lq tag (2 ^ d) colOf saltOf hfit).res H v base
      = (fun j : Fin (2 ^ d) => v (base + j.val)) := by
    funext j; exact saltedLeafLayerAux_res Lq tag H v (2 ^ d) colOf saltOf hfit base j
  rw [hres]
  exact buildLevelsProg_ptAt Lq h64 tag H v d base m hm

/-- Parity invariant of `merkleChildOff`: left child is always even and right child is `L + 1` (odd). -/
theorem merkleChildOff_parity : ∀ (d k : ℕ), k < 2 ^ d - 1 →
    (merkleChildOff d k).1 % 2 = 0 ∧ (merkleChildOff d k).2 = (merkleChildOff d k).1 + 1
  | 0, k, hk => by omega
  | d + 1, k, hk => by
    have h1 : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
    unfold merkleChildOff
    by_cases hlt : k < 2 ^ d
    · rw [ite_eq_left hlt]; omega
    · rw [ite_eq_right hlt]; dsimp only
      have ih := merkleChildOff_parity d (k - 2 ^ d) (by omega)
      exact ⟨by omega, by omega⟩

/-- Schedule for a D109 salted Merkle tree `tid : JTreeId` with node key `nk` starting at `base`. -/
def jMerkleSched (tid : JTreeId) (nk : Option Dig) (base : ℕ) (j : ℕ) : RawPtSpecJ :=
  let d := jTreeDepth tid
  if hlt : j - base < 2 ^ d then .leaf ⟨tid, ⟨j - base, hlt⟩⟩
  else
    let p := merkleChildOff d (j - base - 2 ^ d)
    .node nk (base + p.1) (base + p.2)

/-- **`SliceSpecJ` for `saltedMerkleFixedProg`**: `2^d` leaves + `2^d - 1` nodes, `0` `.tr`s,
leaving all 3 transcript states unchanged and returning `levelsOfV v d base`. -/
theorem saltedMerkleSliceSpecJ
    {rJ : JJointFirstRung} {tJ : JJointTailChain}
    {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
    {Lq : ℕ} (h64 : 64 ≤ Lq) (depS : (QB Lq → Dig) → Set (QB Lq))
    (tag : MTag) (hleaf : jKeyKind tag.leaf = .leaf) (hnode : jKeyKind tag.node = .node)
    (cs : JFullSaltedCoins rJ tJ rB tB) (tid : JTreeId) (base : ℕ)
    (st : JTrTag → TrChainState base)
    (colOf : Fin (2 ^ jTreeDepth tid) → List UInt8)
    (hfit : ∀ j, ((jLeafSalt cs ⟨tid, j⟩).toList ++ colOf j).length ≤ Lq)
    (pre : (QB Lq → Dig) → (ℕ → Dig) → Prop) :
    let d := jTreeDepth tid
    let len := 2 ^ d + (2 ^ d - 1)
    SliceSpecJ Lq depS cs
      (saltedMerkleFixedProg Lq h64 tag d colOf (fun j => jLeafSalt cs ⟨tid, j⟩) hfit)
      base len 0 (2 ^ d) (2 ^ d - 1) st (trStateKeep len st)
      (fun t => t = tid) (jMerkleSched tid tag.node base) pre
      (fun _ v tr => tr = levelsOfV v d base ∧ tr.getRoot = v (base + len - 1)) := by
  intro d len
  have h1d : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  refine
    { hptLen := saltedMerkleFixedProg_ptLen Lq h64 tag d colOf _ hfit
      hdepInD := fun _ => depInD_of_purePt (saltedMerkleFixedProg_purePt Lq h64 tag d colOf _ hfit)
      hstep := fun _ ht => ⟨ht, le_rfl, fun hp => Or.inr ⟨hp, rfl⟩⟩
      hcntT := by
        have hemp : (Finset.range len).filter (fun k => (jMerkleSched tid tag.node base (base + k)).kind = .tr) = ∅ := by
          refine Finset.filter_eq_empty_iff.mpr fun k _ hk => ?_
          unfold jMerkleSched at hk; dsimp only at hk
          split_ifs at hk <;> cases hk
        rw [hemp, Finset.card_empty]
      hcntL := by
        have hsub : (Finset.range len).filter (fun k => (jMerkleSched tid tag.node base (base + k)).kind = .leaf)
            ⊆ Finset.range (2 ^ d) := by
          intro k hk
          have heq := (Finset.mem_filter.mp hk).2
          unfold jMerkleSched at heq; dsimp only at heq
          by_cases hlt : base + k - base < 2 ^ d
          · exact Finset.mem_range.mpr (by omega)
          · rw [dite_eq_right hlt] at heq; cases heq
        exact (Finset.card_le_card hsub).trans (by rw [Finset.card_range])
      hcntN := by
        have hsub : (Finset.range len).filter (fun k => (jMerkleSched tid tag.node base (base + k)).kind = .node)
            ⊆ (Finset.range (2 ^ d - 1)).image (2 ^ d + ·) := by
          intro k hk
          have hmem := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
          have heq := (Finset.mem_filter.mp hk).2
          unfold jMerkleSched at heq; dsimp only at heq
          by_cases hlt : base + k - base < 2 ^ d
          · rw [dite_eq_left hlt] at heq; cases heq
          · exact Finset.mem_image.mpr ⟨k - 2 ^ d, Finset.mem_range.mpr (by omega), by omega⟩
        exact (Finset.card_le_card hsub).trans ((Finset.card_image_le).trans (by rw [Finset.card_range]))
      hleaf_tree := fun j id _ _ hs => by
        unfold jMerkleSched at hs; dsimp only at hs
        by_cases hlt : j - base < 2 ^ d
        · rw [dite_eq_left hlt] at hs; cases hs; rfl
        · rw [dite_eq_right hlt] at hs; cases hs
      hleaf_inj := fun i j id₁ id₂ hi1 hi2 hj1 hj2 hsi hsj hij => by
        unfold jMerkleSched at hsi hsj; dsimp only at hsi hsj
        by_cases hi : i - base < 2 ^ d <;> by_cases hj : j - base < 2 ^ d
        · rw [dite_eq_left hi] at hsi; rw [dite_eq_left hj] at hsj
          cases hsi; cases hsj
          intro heq
          have hval : i - base = j - base := congrArg (fun x : JLeafId => x.2.val) heq
          omega
        · rw [dite_eq_right hj] at hsj; cases hsj
        · rw [dite_eq_right hi] at hsi; cases hsi
        · rw [dite_eq_right hi] at hsi; cases hsi
      hnode_bounds := fun j nk L R hlo hhi hs => by
        unfold jMerkleSched at hs; dsimp only at hs
        dsimp only [len, d] at hhi
        by_cases hlt : j - base < 2 ^ jTreeDepth tid
        · rw [dite_eq_left hlt] at hs; cases hs
        · rw [dite_eq_right hlt] at hs; cases hs
          have hm := merkleChildOff_lt (jTreeDepth tid) (j - base - 2 ^ jTreeDepth tid) (by omega)
          exact ⟨Nat.le_add_right _ _, by omega, by omega⟩
      hnode_disj := fun i j nk₁ L₁ R₁ nk₂ L₂ R₂ hi1 hi2 hj1 hj2 hsi hsj hij => by
        unfold jMerkleSched at hsi hsj; dsimp only at hsi hsj
        dsimp only [len, d] at hi2 hj2
        by_cases hi : i - base < 2 ^ jTreeDepth tid <;> by_cases hj : j - base < 2 ^ jTreeDepth tid
        · rw [dite_eq_left hi] at hsi; cases hsi
        · rw [dite_eq_left hi] at hsi; cases hsi
        · rw [dite_eq_left hj] at hsj; cases hsj
        · rw [dite_eq_right hi] at hsi; rw [dite_eq_right hj] at hsj
          cases hsi; cases hsj
          have hp1 := merkleChildOff_parity (jTreeDepth tid) (i - base - 2 ^ jTreeDepth tid) (by omega)
          have hp2 := merkleChildOff_parity (jTreeDepth tid) (j - base - 2 ^ jTreeDepth tid) (by omega)
          refine ⟨fun heq => ?_, fun heq => by omega⟩
          have hf := merkleChildOff_fst_inj (jTreeDepth tid)
            (i - base - 2 ^ jTreeDepth tid) (j - base - 2 ^ jTreeDepth tid)
            (by omega) (by omega) (by omega)
          omega
      htr_lt := fun j _ _ _ htr => by
        unfold jMerkleSched at htr; dsimp only at htr; split_ifs at htr <;> cases htr
      htr_entry := fun j _ _ _ htr => by
        unfold jMerkleSched at htr; dsimp only at htr; split_ifs at htr <;> cases htr
      htr_exit := fun i _ _ _ htr => by
        unfold jMerkleSched at htr; dsimp only at htr; split_ifs at htr <;> cases htr
      htr_internal := fun i _ _ _ _ _ htr => by
        unfold jMerkleSched at htr; dsimp only at htr; split_ifs at htr <;> cases htr
      hpt_match := fun H v j _ hlo hhi => by
        unfold jMerkleSched; dsimp only
        by_cases hlt : j - base < 2 ^ d
        · rw [dite_eq_left hlt]
          have hpt := saltedMerkleFixedProg_ptAt_leaf Lq h64 tag d colOf (fun r => jLeafSalt cs ⟨tid, r⟩) hfit
            H v base ⟨j - base, hlt⟩
          rw [show base + (j - base) = j by omega] at hpt
          exact ⟨_, hpt, tag.leaf, colOf ⟨j - base, hlt⟩, hfit ⟨j - base, hlt⟩, hleaf, rfl⟩
        · rw [dite_eq_right hlt]
          have hpt := saltedMerkleFixedProg_ptAt_node Lq h64 tag d colOf (fun r => jLeafSalt cs ⟨tid, r⟩) hfit
            H v base (j - base - 2 ^ d) (by omega)
          rw [show base + 2 ^ d + (j - base - 2 ^ d) = j by omega] at hpt
          exact ⟨_, hpt, by rw [digPair_length]; exact h64, hnode, rfl⟩
      hpost := fun H v _ =>
        ⟨saltedMerkleFixedProg_res_eq Lq h64 tag d colOf _ hfit H v base,
         by rw [saltedMerkleFixedProg_res_eq, levelsOfV_getRoot,
              show base + 2 ^ d + (2 ^ d - 1) - 1 = base + len - 1 by omega]⟩ }

/-- Convert cached `MerkleLevels d` into `List (Array Dig)` matching `ProverCommit.treeLevels`. -/
def merkleLevelsToArrays : {d : ℕ} → MerkleLevels d → List (Array Dig)
  | 0, .root r => [#[r]]
  | _ + 1, .layer lv up => (Array.ofFn lv) :: merkleLevelsToArrays up

theorem merkleLevelsToArrays_getLast {d : ℕ} (tr : MerkleLevels d) :
    (merkleLevelsToArrays tr).getLast?.bind (fun xs => xs[0]?) = some tr.getRoot := by
  induction tr with
  | root r => rfl
  | @layer d' lv up ih =>
    have hne : merkleLevelsToArrays up ≠ [] := by
      cases up <;> simp [merkleLevelsToArrays]
    simp only [merkleLevelsToArrays, MerkleLevels.getRoot]
    rw [List.getLast?_cons_of_ne_nil hne]
    exact ih

theorem merkleLevelsToArrays_buildLevelsProg (Lq : ℕ) (h64 : 64 ≤ Lq) (tag : MTag) (G : QB Lq → Dig)
    (fallback : Dig) :
    ∀ (d : ℕ) (lv : Fin (2 ^ d) → Dig),
      merkleLevelsToArrays ((buildLevelsProg Lq h64 tag d lv).run G) =
        treeLevels (fun a b => liftH G ((merkleEnc tag).nodeQ a b)) fallback d (Array.ofFn lv)
  | 0, lv => by
    simp only [buildLevelsProg, PProg.run, merkleLevelsToArrays, treeLevels]
    congr 1
  | d + 1, lv => by
    have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
    let leftOf : Fin (2 ^ d) → Dig := fun i => lv ⟨2 * i.val, by have hi := i.isLt; omega⟩
    let rightOf : Fin (2 ^ d) → Dig := fun i => lv ⟨2 * i.val + 1, by have hi := i.isLt; omega⟩
    let parent : Fin (2 ^ d) → Dig := (nodeLayerAux Lq h64 tag (2 ^ d) leftOf rightOf).run G
    have hrun : (buildLevelsProg Lq h64 tag (d + 1) lv).run G =
        .layer lv ((buildLevelsProg Lq h64 tag d parent).run G) := by
      conv_lhs => unfold buildLevelsProg
      dsimp only
      rw [PProg.run_andThen, PProg.run_andThen]
      rfl
    rw [hrun, merkleLevelsToArrays, merkleLevelsToArrays_buildLevelsProg Lq h64 tag G fallback d parent]
    conv_rhs => unfold treeLevels
    congr 1
    congr 1
    have hsz : (Array.ofFn lv).size / 2 = 2 ^ d := by simp [Array.size_ofFn, hpow]
    rw [hsz]
    apply Array.ext
    · simp [Array.size_ofFn]
    · intro i hi1 hi2
      have hi : i < 2 ^ d := by simpa [Array.size_ofFn] using hi1
      simp only [Array.getElem_ofFn, List.getElem_toArray, List.getElem_map, List.getElem_range]
      have hpar : parent ⟨i, hi⟩ =
          liftH G ((merkleEnc tag).nodeQ (lv ⟨2 * i, by omega⟩) (lv ⟨2 * i + 1, by omega⟩)) := by
        change (nodeLayerAux Lq h64 tag (2 ^ d) leftOf rightOf).run G ⟨i, hi⟩ = _
        rw [nodeLayerAux_run]; rfl
      rw [hpar]
      have h1 : (Array.ofFn lv)[2 * i]? = some (lv ⟨2 * i, by omega⟩) := by
        rw [Array.getElem?_eq_getElem (by simp [Array.size_ofFn]; omega), Array.getElem_ofFn]
      have h2 : (Array.ofFn lv)[2 * i + 1]? = some (lv ⟨2 * i + 1, by omega⟩) := by
        rw [Array.getElem?_eq_getElem (by simp [Array.size_ofFn]; omega), Array.getElem_ofFn]
      rw [h1, h2]; rfl

/-- Exact equality between `merkleLevelsToArrays ((saltedMerkleFixedProg ...).run G)` and `ProverCommit.treeLevels`. -/
theorem merkleLevelsToArrays_saltedMerkle (Lq : ℕ) (h64 : 64 ≤ Lq) (tag : MTag) (d : ℕ)
    (colOf : Fin (2 ^ d) → List UInt8) (saltOf : Fin (2 ^ d) → Dig)
    (hfit : ∀ j, ((saltOf j).toList ++ colOf j).length ≤ Lq)
    (G : QB Lq → Dig) (fallback : Dig) :
    merkleLevelsToArrays ((saltedMerkleFixedProg Lq h64 tag d colOf saltOf hfit).run G) =
      treeLevels (fun a b => liftH G ((merkleEnc tag).nodeQ a b)) fallback d
        ((List.range (2 ^ d)).map fun i =>
          if hi : i < 2 ^ d then lrV2.leaf (liftH G) tag (saltOf ⟨i, hi⟩) (colOf ⟨i, hi⟩) else fallback).toArray := by
  unfold saltedMerkleFixedProg
  rw [PProg.run_andThen, merkleLevelsToArrays_buildLevelsProg Lq h64 tag G fallback d _]
  congr 1
  apply Array.ext
  · simp [Array.size_ofFn]
  · intro i hi1 hi2
    have hi : i < 2 ^ d := by simpa [Array.size_ofFn] using hi1
    simp only [Array.getElem_ofFn, List.getElem_toArray, List.getElem_map, List.getElem_range,
      hi, ↓reduceDIte]
    exact saltedLeafLayerAux_run Lq tag G (2 ^ d) colOf saltOf hfit ⟨i, hi⟩

end SaltedMerkle

/-! ## 5. Concrete `B1Lens` Helpers & Master `JB1SpecJ` Builder (`jB1SpecJ_of_sliceSpecJ`) -/

section JB1Builder

variable {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}

/-- Single leaf-salt `B1Lens` on `JFullSaltedCoins` (wraps `jFullSaltedSaltLens`). -/
def jSaltLens (ℓ : JLeafId) : B1Lens (JFullSaltedCoins rJ tJ rB tB) Dig where
  get cs := jLeafSalt cs ℓ
  set cs d := jCoinsSetLeaf cs ℓ d
  get_set cs d := (jFullSaltedSaltLens rJ tJ rB tB).get_set_self cs ℓ d
  set_get cs := (jFullSaltedSaltLens rJ tJ rB tB).set_get cs ℓ
  set_set cs d₁ d₂ := (jFullSaltedSaltLens rJ tJ rB tB).set_set cs ℓ d₁ d₂

/-- Joint `(cs, v)` leaf-salt lens (modifies `jLeafSalt cs ℓ`, leaves `v` fixed). -/
def jJointSaltLens (k : ℕ) (ℓ : JLeafId) :
    B1Lens (JFullSaltedCoins rJ tJ rB tB × (Fin k → Dig)) Dig where
  get ω := jLeafSalt ω.1 ℓ
  set ω d := (jCoinsSetLeaf ω.1 ℓ d, ω.2)
  get_set ω d := (jFullSaltedSaltLens rJ tJ rB tB).get_set_self ω.1 ℓ d
  set_get ω := Prod.ext ((jFullSaltedSaltLens rJ tJ rB tB).set_get ω.1 ℓ) rfl
  set_set ω d₁ d₂ := Prod.ext ((jFullSaltedSaltLens rJ tJ rB tB).set_set ω.1 ℓ d₁ d₂) rfl

/-- Joint `(cs, v)` single `v`-coordinate lens (leaves `cs` fixed). -/
def jJointVCoordLens {k : ℕ} (m : Fin k) :
    B1Lens (JFullSaltedCoins rJ tJ rB tB × (Fin k → Dig)) Dig where
  get ω := ω.2 m
  set ω d := (ω.1, Function.update ω.2 m d)
  get_set ω d := Function.update_self m d ω.2
  set_get ω := Prod.ext rfl (Function.update_eq_self m ω.2)
  set_set ω d₁ d₂ := Prod.ext rfl (by simp [Function.update_idem])

/-- Joint `(cs, v)` distinct-pair `(v L, v R)` lens (`L ≠ R`, leaves `cs` fixed). -/
def jJointVPairLens {k : ℕ} (L R : Fin k) (hLR : L ≠ R) :
    B1Lens (JFullSaltedCoins rJ tJ rB tB × (Fin k → Dig)) (Dig × Dig) where
  get ω := (ω.2 L, ω.2 R)
  set ω e := (ω.1, Function.update (Function.update ω.2 L e.1) R e.2)
  get_set ω e := by
    refine Prod.ext ?_ ?_
    · dsimp only; simp [Function.update_of_ne hLR, Function.update_self]
    · dsimp only; simp [Function.update_self]
  set_get ω := by
    refine Prod.ext rfl (funext fun j => ?_)
    dsimp only
    by_cases hR : j = R
    · rcases hR with rfl; simp [Function.update_self]
    · rw [Function.update_of_ne hR]
      by_cases hL : j = L
      · rcases hL with rfl; simp [Function.update_self]
      · rw [Function.update_of_ne hL]
  set_set ω e₁ e₂ := by
    refine Prod.ext rfl (funext fun j => ?_)
    dsimp only
    by_cases hR : j = R
    · rcases hR with rfl; simp [Function.update_self]
    · rw [Function.update_of_ne hR, Function.update_of_ne hR]
      by_cases hL : j = L
      · rcases hL with rfl; simp [Function.update_self]
      · rw [Function.update_of_ne hL, Function.update_of_ne hL, Function.update_of_ne hR,
          Function.update_of_ne hL]

private theorem squeeze_ne_absorb_j {Lq : ℕ} (k₁ k₂ : Option Dig) (st₁ st₂ : Dig)
    (ctr : UInt64) (label data : List UInt8)
    (hs : (squeezeMsg st₁ ctr).length ≤ Lq) (ha : (absorbMsg st₂ label data).length ≤ Lq) :
    ((k₁, ⟨squeezeMsg st₁ ctr, hs⟩) : QB Lq) ≠ (k₂, ⟨absorbMsg st₂ label data, ha⟩) := by
  intro h
  have hlen : (squeezeMsg st₁ ctr).length = (absorbMsg st₂ label data).length :=
    congrArg (fun q : QB Lq => q.2.1.length) h
  rw [squeezeMsg_length, absorbMsg_length_eq] at hlen
  omega

private theorem jStmt_ne_jRoot_j {Lq : ℕ} (k₁ k₂ : Option Dig) (st₁ st₂ : Dig)
    (d₁ d₂ : List UInt8)
    (h1 : (absorbMsg st₁ labJStmt d₁).length ≤ Lq) (h2 : (absorbMsg st₂ labJRoot d₂).length ≤ Lq) :
    ((k₁, ⟨absorbMsg st₁ labJStmt d₁, h1⟩) : QB Lq) ≠ (k₂, ⟨absorbMsg st₂ labJRoot d₂, h2⟩) := by
  intro h
  have hmsg : absorbMsg st₁ labJStmt d₁ = absorbMsg st₂ labJRoot d₂ :=
    congrArg (fun q : QB Lq => q.2.1) h
  have h1lt : labJStmt.length < 2 ^ 64 := by decide
  have h2lt : labJRoot.length < 2 ^ 64 := by decide
  have hlab := (absorbMsg_injective_parts h1lt h2lt hmsg).2.1
  have hne : labJStmt ≠ labJRoot := by decide
  exact hne hlab

private theorem extend_update_val {k : ℕ} (v : Fin k → Dig) (m : Fin k) (e : Dig) :
    extend (Function.update v m e) m.val = e := by
  unfold extend
  rw [dite_eq_left m.isLt]
  exact Function.update_self m e v

private theorem extend_update_of_ne {k : ℕ} (v : Fin k → Dig) (m : Fin k) (e : Dig)
    (r : ℕ) (hne : r ≠ m.val) :
    extend (Function.update v m e) r = extend v r := by
  unfold extend
  by_cases hr : r < k
  · rw [dite_eq_left hr, dite_eq_left hr]
    have hne' : (⟨r, hr⟩ : Fin k) ≠ m := fun h => hne (congrArg Fin.val h)
    exact Function.update_of_ne hne' e v
  · rw [dite_eq_right hr, dite_eq_right hr]

open Classical in
/-- **Master `JB1SpecJ` builder (`jB1SpecJ_of_sliceSpecJ`)**:
discharges ALL fields of `B1HidJoint.JB1SpecJ` (and `B1ExposureSpecJ`) for any fixed-schedule `PProg` model
`FM = modelD jZKShape.pts (jPadQ Lq hL20) prog ...` directly from a whole-run `SliceSpecJ`! -/
noncomputable def jB1SpecJ_of_sliceSpecJ {X Out : Type}
    {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq)
    (depF : (QB Lq → Dig) → Finset (QB Lq))
    (hdep_card : ∀ H, 2 * (depF H).card ≤ jZKShape.pts)
    (prog : X → JFullSaltedCoins rJ tJ rB tB → PProg (QB Lq) Dig Out)
    (hdep_sep : ∀ (_ : X) (_ : JFullSaltedCoins rJ tJ rB tB) (H H' : QB Lq → Dig),
      (∀ z ∈ (depF H : Set (QB Lq)), H z = H' z) →
      (depF H' : Set (QB Lq)) = (depF H : Set (QB Lq)))
    (hdep : ∀ x c H, DepInD (fun H' => (depF H' : Set (QB Lq))) H (prog x c))
    (vis : (Fin jZKShape.pts → Dig) → Fin jZKShape.pts → Prop)
    (vp : Out → (QB Lq → Dig) → (Fin jZKShape.pts → Dig) → Fin jZKShape.pts → QB Lq)
    (hvis : ∀ x c H v i, vis v i →
      PProg.ptsOf (jPadQ Lq hL20) (prog x c) H v i = vp (PProg.outOf (prog x c) v) H v i)
    (jRunPts nT nL nN : ℕ) (hRunPos : 1 ≤ jRunPts) (hRunLe : jRunPts ≤ jZKShape.pts)
    (hS_le : nT + nL + (jZKShape.pts - jRunPts) ≤ jZKShape.chain + jZKShape.leaves)
    (hD_le : nN ≤ jZKShape.nodes)
    (hH_le : nL ≤ jZKShape.leaves)
    (sched : ℕ → RawPtSpecJ)
    (stIn : JTrTag → TrChainState 0) (stOut : JTrTag → TrChainState (0 + jRunPts))
    (trees : JTreeId → Prop)
    (x : X) (H : QB Lq → Dig)
    (hslice : ∀ cs, SliceSpecJ Lq (fun H' => (depF H' : Set (QB Lq))) cs (prog x cs)
      0 jRunPts nT nL nN stIn stOut trees sched (fun _ _ => True) (fun _ _ _ => True))
    (hleaf_indep : ∀ (i' i : Fin jZKShape.pts) (id' id : JLeafId),
      i'.val < i.val → i'.val < jRunPts → i.val < jRunPts →
      sched i'.val = .leaf id' → sched i.val = .leaf id →
      ∀ cs v e,
        PProg.ptsOf (jPadQ Lq hL20) (prog x (jCoinsSetLeaf cs id e)) H v i' =
          PProg.ptsOf (jPadQ Lq hL20) (prog x cs) H v i')
    (accepts : (Fin jZKShape.pts → Dig) → Prop)
    (hhid_leaf : ∀ v, accepts v → ∀ i : Fin jZKShape.pts, ¬ vis v i →
      i.val < jRunPts ∧ ∃ id, sched i.val = .leaf id)
    (hout : ∀ v, accepts v → ∀ (i : Fin jZKShape.pts) (id : JLeafId),
      ¬ vis v i → i.val < jRunPts → sched i.val = .leaf id →
      ∀ cs e, PProg.outOf (prog x (jCoinsSetLeaf cs id e)) v = PProg.outOf (prog x cs) v)
    (refDep : Finset (Fin jZKShape.pts))
    (oR : ({j : Fin jZKShape.pts // j ∈ refDep} → Dig) → Out)
    (pR : ({j : Fin jZKShape.pts // j ∈ refDep} → Dig) → (QB Lq → Dig))
    (href : ∀ cs v, ¬ accepts v →
      PProg.outOf (prog x cs) v = oR (fun j => v j.1)
        ∧ (modelD jZKShape.pts (jPadQ Lq hL20) prog (fun _ _ H' => (depF H' : Set (QB Lq)))
            hdep_sep hdep vis vp hvis).progVis (PProg.outOf (prog x cs) v) H v = pR (fun j => v j.1))
    (href_lt : ∀ j ∈ refDep, j.val + 1 < jRunPts)
    (hnode_ref : ∀ (i : Fin jZKShape.pts) nk L R, i.val < jRunPts → sched i.val = .node nk L R →
      (∃ v, ¬ accepts v ∧ ¬ vis v i) → ∀ j ∈ refDep, j.val ≠ L ∧ j.val ≠ R)
    (htr_ref : ∀ (i : Fin jZKShape.pts) tk, i.val < jRunPts → (sched i.val).trTag = some tk →
      (∃ v, ¬ accepts v ∧ ¬ vis v i) → ∀ j ∈ refDep, j.val ≠ (sched i.val).trM) :
    JB1SpecJ (modelD jZKShape.pts (jPadQ Lq hL20) prog (fun _ _ H' => (depF H' : Set (QB Lq)))
      hdep_sep hdep vis vp hvis) x H := by
  let dummyLeaf : JLeafId := ⟨.inl .te, ⟨0, by decide⟩⟩
  have hpts1 : 1 < jZKShape.pts := by have := jZKShape_counts.2.2.2.1; omega
  let f0 : Fin jZKShape.pts := ⟨0, by omega⟩
  let f1 : Fin jZKShape.pts := ⟨1, hpts1⟩
  have hf01 : f0 ≠ f1 := by
    intro h; have hval : (0 : ℕ) = 1 := congrArg Fin.val h; omega
  let vLens : ℕ → B1Lens (JFullSaltedCoins rJ tJ rB tB × (Fin jZKShape.pts → Dig)) Dig := fun m =>
    if hm : m < jZKShape.pts then jJointVCoordLens ⟨m, hm⟩ else jJointVCoordLens f0
  let vPairLens : ℕ → ℕ → B1Lens (JFullSaltedCoins rJ tJ rB tB × (Fin jZKShape.pts → Dig)) (Dig × Dig) := fun L R =>
    if h : L < jZKShape.pts ∧ R < jZKShape.pts ∧ L ≠ R then
      jJointVPairLens ⟨L, h.1⟩ ⟨R, h.2.1⟩ (fun heq => h.2.2 (congrArg Fin.val heq))
    else jJointVPairLens f0 f1 hf01
  have hvLens_eq : ∀ (m : ℕ) (hm : m < jZKShape.pts), vLens m = jJointVCoordLens ⟨m, hm⟩ := fun m hm => by
    simp only [vLens, hm, ↓reduceDIte]
  have hvPairLens_eq : ∀ (L R : ℕ) (hL : L < jZKShape.pts) (hR : R < jZKShape.pts) (hLR : L ≠ R),
      vPairLens L R = jJointVPairLens ⟨L, hL⟩ ⟨R, hR⟩ (fun heq => hLR (congrArg Fin.val heq)) :=
    fun L R hL hR hLR => by dsimp only [vPairLens]; rw [dite_eq_left ⟨hL, hR, hLR⟩]
  -- Helper: match `ptsOf` on `i < jRunPts`
  have hmatch_lt : ∀ cs (v : Fin jZKShape.pts → Dig) (i : Fin jZKShape.pts), i.val < jRunPts →
      RawPtMatchJ Lq cs (extend v) (PProg.ptsOf (jPadQ Lq hL20) (prog x cs) H v i) (sched i.val) := by
    intro cs v i hi
    obtain ⟨q, hpt, hmat⟩ := (hslice cs).hpt_match H (extend v) i.val trivial (Nat.zero_le _) (by omega)
    have hpts : PProg.ptsOf (jPadQ Lq hL20) (prog x cs) H v i = q := by
      show (PProg.ptAt H (extend v) (prog x cs) 0 i.val).getD _ = q
      rw [hpt]; rfl
    rw [hpts]
    exact hmat
  -- Helper: `ptsOf` on `i ≥ jRunPts` is `jPadQ`
  have hpad_ge : ∀ cs (v : Fin jZKShape.pts → Dig) (i : Fin jZKShape.pts), jRunPts ≤ i.val →
      PProg.ptsOf (jPadQ Lq hL20) (prog x cs) H v i = jPadQ Lq hL20 i.val (v ⟨i.val - 1, by have := i.isLt; omega⟩) := by
    intro cs v i hi
    have hnone : (prog x cs).ptAt H (extend v) 0 i.val = none := by
      cases hq : (prog x cs).ptAt H (extend v) 0 i.val with
      | none => rfl
      | some z =>
        have hlt := PProg.ptAt_some_lt H (extend v) (prog x cs) jRunPts 0 i.val z
          (ptLE_of_ptLen (hslice cs).hptLen le_rfl) hq
        omega
    have hne0 : i.val ≠ 0 := by omega
    have hilt : i.val < jZKShape.pts := i.isLt
    show ((prog x cs).ptAt H (extend v) 0 i.val).getD _ = _
    rw [hnone, ite_eq_right hne0]
    simp only [Option.getD_none, extend, dite_eq_left (show i.val - 1 < jZKShape.pts by omega)]
  -- Helper: `jKeyKind` of every point
  have hkind_lt : ∀ cs (v : Fin jZKShape.pts → Dig) (i : Fin jZKShape.pts), i.val < jRunPts →
      jKeyKind (PProg.ptsOf (jPadQ Lq hL20) (prog x cs) H v i).1 = (sched i.val).kind :=
    fun cs v i hi => (hmatch_lt cs v i hi).keyKind
  have hkind_ge : ∀ cs (v : Fin jZKShape.pts → Dig) (i : Fin jZKShape.pts), jRunPts ≤ i.val →
      jKeyKind (PProg.ptsOf (jPadQ Lq hL20) (prog x cs) H v i).1 = .pad := by
    intro cs v i hi; rw [hpad_ge cs v i hi]; rfl
  -- Helper: index bounds for nodes and trs
  have hnode_lt : ∀ (i : Fin jZKShape.pts) nk L R, i.val < jRunPts → sched i.val = .node nk L R →
      L < R ∧ R < i.val := by
    intro i nk L R hi hs
    have hb := (hslice (Classical.choice inferInstance)).hnode_bounds i.val nk L R (Nat.zero_le _) (by omega) hs
    exact ⟨hb.2.1, hb.2.2⟩
  have htr_lt' : ∀ (i : Fin jZKShape.pts) tk, i.val < jRunPts → (sched i.val).trTag = some tk →
      (sched i.val).trM < i.val := by
    intro i tk hi htr
    exact (hslice (Classical.choice inferInstance)).htr_lt i.val tk (Nat.zero_le _) (by omega) htr
  -- Non-dependent static single-coordinate selector `sel`
  let sel : Fin jZKShape.pts → JFullSaltedCoins rJ tJ rB tB × (Fin jZKShape.pts → Dig) →
      B1Lens (JFullSaltedCoins rJ tJ rB tB × (Fin jZKShape.pts → Dig)) Dig := fun i _ =>
    if i.val < jRunPts then
      match sched i.val with
      | .leaf id => jJointSaltLens jZKShape.pts id
      | .node _ L _ => vLens L
      | .squeeze _ m => vLens m
      | .absorb _ m => vLens m
      | .absorbJStmt m => vLens m
      | .absorbJRoot m => vLens m
      | .absorbLast _ m => vLens m
    else
      vLens (i.val - 1)
  -- Helper: `sel` at any `.tr` entry is `jJointVCoordLens ⟨trM, _⟩`
  have hsel_tr : ∀ (i : Fin jZKShape.pts) (tk : JTrTag) (hi : i.val < jRunPts) (htk : (sched i.val).trTag = some tk)
      (ω : JFullSaltedCoins rJ tJ rB tB × (Fin jZKShape.pts → Dig)),
      sel i ω = jJointVCoordLens ⟨(sched i.val).trM, by have := htr_lt' i tk hi htk; have := i.isLt; omega⟩ := by
    intro i tk hi htk ω
    have hmLt : (sched i.val).trM < jZKShape.pts := by have := htr_lt' i tk hi htk; have := i.isLt; omega
    have h1 : sel i ω = vLens (sched i.val).trM := by
      simp only [sel, hi, ↓reduceIte]
      cases hs : sched i.val with
      | leaf _ => rw [hs] at htk; cases htk
      | node _ _ _ => rw [hs] at htk; cases htk
      | squeeze _ _ => rfl
      | absorb _ _ => rfl
      | absorbJStmt _ => rfl
      | absorbJRoot _ => rfl
      | absorbLast _ _ => rfl
    rw [h1, hvLens_eq _ hmLt]
  -- Helper: pair separation for any two `.tr` indices `i' < i < jRunPts`
  have hpair_tr : ∀ (i' i : Fin jZKShape.pts) (hlt : i'.val < i.val) (hi : i.val < jRunPts) (tk' tk : JTrTag),
      (sched i'.val).trTag = some tk' → (sched i.val).trTag = some tk →
      ∀ (ω : JFullSaltedCoins rJ tJ rB tB × (Fin jZKShape.pts → Dig)),
        (∀ e, PProg.ptsOf (jPadQ Lq hL20) (prog x ((sel i ω).set ω e).1) H ((sel i ω).set ω e).2 i' =
              PProg.ptsOf (jPadQ Lq hL20) (prog x ω.1) H ω.2 i') ∨
        (∀ e, PProg.ptsOf (jPadQ Lq hL20) (prog x ((sel i ω).set ω e).1) H ((sel i ω).set ω e).2 i' ≠
              PProg.ptsOf (jPadQ Lq hL20) (prog x ((sel i ω).set ω e).1) H ((sel i ω).set ω e).2 i) := by
    intro i' i hlt hi tk' tk htk' htk ω
    have hi' : i'.val < jRunPts := by omega
    by_cases hteq : tk' = tk
    · rcases hteq with rfl
      have hmt := htr_lt' i tk' hi htk
      let fm : Fin jZKShape.pts := ⟨(sched i.val).trM, by have := i.isLt; omega⟩
      have hselE : sel i ω = jJointVCoordLens fm := hsel_tr i tk' hi htk ω
      rcases (hslice ω.1).htr_internal i'.val i.val tk' (Nat.zero_le _) hlt (by omega) htk' htk with
          hle | ⟨hsq, habs⟩ | ⟨hjs, hjr⟩
      · left; intro e
        rw [hselE]
        refine PProg.ptsOf_causal (jPadQ Lq hL20) (prog x ω.1) H (Function.update ω.2 fm e) ω.2 i' fun j hj => ?_
        have hne : j ≠ fm := fun h => by have : j.val = (sched i.val).trM := congrArg Fin.val h; omega
        exact Function.update_of_ne hne e ω.2
      · right; intro e heq
        have hm1 := hmatch_lt ((sel i ω).set ω e).1 ((sel i ω).set ω e).2 i' hi'
        have hm2 := hmatch_lt ((sel i ω).set ω e).1 ((sel i ω).set ω e).2 i hi
        cases hsi' : sched i'.val with
        | leaf _ => rw [hsi'] at hsq; cases hsq
        | node _ _ _ => rw [hsi'] at hsq; cases hsq
        | absorb _ _ => rw [hsi'] at hsq; cases hsq
        | absorbJStmt _ => rw [hsi'] at hsq; cases hsq
        | absorbJRoot _ => rw [hsi'] at hsq; cases hsq
        | absorbLast _ _ => rw [hsi'] at hsq; cases hsq
        | squeeze t1 m1 =>
          rw [hsi'] at hm1; obtain ⟨ctr, hs1, hq1⟩ := hm1
          cases hsi : sched i.val with
          | leaf _ => rw [hsi] at habs; cases habs
          | node _ _ _ => rw [hsi] at habs; cases habs
          | squeeze _ _ => rw [hsi] at habs; cases habs
          | absorb t2 m2 =>
            rw [hsi] at hm2; obtain ⟨lab, dat, ha2, hq2⟩ := hm2
            rw [hq1, hq2] at heq; exact squeeze_ne_absorb_j _ _ _ _ ctr lab dat hs1 ha2 heq
          | absorbJStmt m2 =>
            rw [hsi] at hm2; obtain ⟨dat, ha2, hq2⟩ := hm2
            rw [hq1, hq2] at heq; exact squeeze_ne_absorb_j _ _ _ _ ctr labJStmt dat hs1 ha2 heq
          | absorbJRoot m2 =>
            rw [hsi] at hm2; obtain ⟨st2, dat, ha2, hq2, _⟩ := hm2
            rw [hq1, hq2] at heq; exact squeeze_ne_absorb_j _ _ _ _ ctr labJRoot dat hs1 ha2 heq
          | absorbLast t2 m2 =>
            rw [hsi] at hm2; obtain ⟨st2, lab, dat, ha2, hq2, _⟩ := hm2
            rw [hq1, hq2] at heq; exact squeeze_ne_absorb_j _ _ _ _ ctr lab dat hs1 ha2 heq
      · right; intro e heq
        have hm1 := hmatch_lt ((sel i ω).set ω e).1 ((sel i ω).set ω e).2 i' hi'
        have hm2 := hmatch_lt ((sel i ω).set ω e).1 ((sel i ω).set ω e).2 i hi
        cases hsi' : sched i'.val with
        | leaf _ => rw [hsi'] at hjs; cases hjs
        | node _ _ _ => rw [hsi'] at hjs; cases hjs
        | squeeze _ _ => rw [hsi'] at hjs; cases hjs
        | absorb _ _ => rw [hsi'] at hjs; cases hjs
        | absorbJRoot _ => rw [hsi'] at hjs; cases hjs
        | absorbLast _ _ => rw [hsi'] at hjs; cases hjs
        | absorbJStmt m1 =>
          rw [hsi'] at hm1; obtain ⟨d1, ha1, hq1⟩ := hm1
          cases hsi : sched i.val with
          | leaf _ => rw [hsi] at hjr; cases hjr
          | node _ _ _ => rw [hsi] at hjr; cases hjr
          | squeeze _ _ => rw [hsi] at hjr; cases hjr
          | absorb _ _ => rw [hsi] at hjr; cases hjr
          | absorbJStmt _ => rw [hsi] at hjr; cases hjr
          | absorbLast _ _ => rw [hsi] at hjr; cases hjr
          | absorbJRoot m2 =>
            rw [hsi] at hm2; obtain ⟨st2, d2, ha2, hq2, _⟩ := hm2
            rw [hq1, hq2] at heq; exact jStmt_ne_jRoot_j _ _ _ _ d1 d2 ha1 ha2 heq
    · right; intro e heq
      have hm1 := (hmatch_lt ((sel i ω).set ω e).1 ((sel i ω).set ω e).2 i' hi').trKey htk'
      have hm2 := (hmatch_lt ((sel i ω).set ω e).1 ((sel i ω).set ω e).2 i hi).trKey htk
      rw [heq] at hm1
      exact hteq (JTrTag.key_inj (hm1.symm.trans hm2))
  -- Non-dependent static double-coordinate selector `sel₂` (for `.node nk L R`)
  let sel₂ : Fin jZKShape.pts → JFullSaltedCoins rJ tJ rB tB × (Fin jZKShape.pts → Dig) →
      B1Lens (JFullSaltedCoins rJ tJ rB tB × (Fin jZKShape.pts → Dig)) (Dig × Dig) := fun i _ =>
    if i.val < jRunPts then
      match sched i.val with
      | .node _ L R => vPairLens L R
      | _ => jJointVPairLens f0 f1 hf01
    else jJointVPairLens f0 f1 hf01
  -- Static `dbl` predicate (exact `.node` points)
  let dbl : Fin jZKShape.pts → JFullSaltedCoins rJ tJ rB tB × (Fin jZKShape.pts → Dig) → Prop := fun i _ =>
    i.val < jRunPts ∧ (sched i.val).kind = .node
  -- Static `hsel` for accepting hidden leaves
  let hsel : Fin jZKShape.pts → (Fin jZKShape.pts → Dig) → JFullSaltedCoins rJ tJ rB tB →
      B1Lens (JFullSaltedCoins rJ tJ rB tB) Dig := fun i _ _ =>
    if i.val < jRunPts then
      match sched i.val with
      | .leaf id => jSaltLens id
      | _ => jSaltLens dummyLeaf
    else jSaltLens dummyLeaf
  -- Build `B1ExposureSpecJ` directly on `modelD` (so `k = jZKShape.pts` syntactically everywhere!)
  let S : B1ExposureSpecJ (modelD jZKShape.pts (jPadQ Lq hL20) prog (fun _ _ H' => (depF H' : Set (QB Lq)))
      hdep_sep hdep vis vp hvis) x H :=
    { sel := sel
      sel_line := fun _ _ _ => rfl
      exposes := fun i ω e₁ e₂ heq => by
        change PProg.ptsOf (jPadQ Lq hL20) (prog x ((sel i ω).set ω e₁).1) H ((sel i ω).set ω e₁).2 i =
          PProg.ptsOf (jPadQ Lq hL20) (prog x ((sel i ω).set ω e₂).1) H ((sel i ω).set ω e₂).2 i at heq
        by_cases hi : i.val < jRunPts
        · cases hs : sched i.val with
          | leaf id =>
            have hselE : sel i ω = jJointSaltLens jZKShape.pts id := by simp only [sel, hi, ↓reduceIte, hs]
            rw [hselE] at heq
            have hm1 := hmatch_lt (jCoinsSetLeaf ω.1 id e₁) ω.2 i hi; rw [hs] at hm1
            have hm2 := hmatch_lt (jCoinsSetLeaf ω.1 id e₂) ω.2 i hi; rw [hs] at hm2
            have he1 : qHeadDig (PProg.ptsOf (jPadQ Lq hL20) (prog x (jCoinsSetLeaf ω.1 id e₁)) H ω.2 i) = e₁ := by
              obtain ⟨k, cb, hl, _, hq⟩ := hm1
              rw [hq, qHeadDig_prepend_dig]; exact (jFullSaltedSaltLens rJ tJ rB tB).get_set_self ω.1 id e₁
            have he2 : qHeadDig (PProg.ptsOf (jPadQ Lq hL20) (prog x (jCoinsSetLeaf ω.1 id e₂)) H ω.2 i) = e₂ := by
              obtain ⟨k, cb, hl, _, hq⟩ := hm2
              rw [hq, qHeadDig_prepend_dig]; exact (jFullSaltedSaltLens rJ tJ rB tB).get_set_self ω.1 id e₂
            rw [← he1, ← he2]; exact congrArg qHeadDig heq
          | node nk L R =>
            have hLR := hnode_lt i nk L R hi hs
            have hilt := i.isLt
            have hLlt : L < jZKShape.pts := by omega
            let fL : Fin jZKShape.pts := ⟨L, hLlt⟩
            have hselE : sel i ω = jJointVCoordLens fL := by
              simp only [sel, hi, ↓reduceIte, hs]; exact hvLens_eq L hLlt
            rw [hselE] at heq
            have hm1 := hmatch_lt ω.1 (Function.update ω.2 fL e₁) i hi; rw [hs] at hm1
            have hm2 := hmatch_lt ω.1 (Function.update ω.2 fL e₂) i hi; rw [hs] at hm2
            have he1 : qHeadDig (PProg.ptsOf (jPadQ Lq hL20) (prog x ω.1) H (Function.update ω.2 fL e₁) i) = e₁ := by
              obtain ⟨hn, _, hq⟩ := hm1
              rw [hq, qHeadDig_prepend_dig, extend_update_val]
            have he2 : qHeadDig (PProg.ptsOf (jPadQ Lq hL20) (prog x ω.1) H (Function.update ω.2 fL e₂) i) = e₂ := by
              obtain ⟨hn, _, hq⟩ := hm2
              rw [hq, qHeadDig_prepend_dig, extend_update_val]
            rw [← he1, ← he2]; exact congrArg qHeadDig heq
          | squeeze tk m =>
            have hmLt : m < i.val := by have := htr_lt' i tk hi (by rw [hs]; rfl); simpa [hs, RawPtSpecJ.trM] using this
            have hilt := i.isLt
            have hmlt : m < jZKShape.pts := by omega
            let fm : Fin jZKShape.pts := ⟨m, hmlt⟩
            have hselE : sel i ω = jJointVCoordLens fm := by
              simp only [sel, hi, ↓reduceIte, hs]; exact hvLens_eq m hmlt
            rw [hselE] at heq
            have hm1 := hmatch_lt ω.1 (Function.update ω.2 fm e₁) i hi; rw [hs] at hm1
            have hm2 := hmatch_lt ω.1 (Function.update ω.2 fm e₂) i hi; rw [hs] at hm2
            have he1 : qHeadDig (PProg.ptsOf (jPadQ Lq hL20) (prog x ω.1) H (Function.update ω.2 fm e₁) i) = e₁ := by
              obtain ⟨ctr, hsq, hq⟩ := hm1
              rw [hq, qHeadDig_squeeze, extend_update_val]
            have he2 : qHeadDig (PProg.ptsOf (jPadQ Lq hL20) (prog x ω.1) H (Function.update ω.2 fm e₂) i) = e₂ := by
              obtain ⟨ctr, hsq, hq⟩ := hm2
              rw [hq, qHeadDig_squeeze, extend_update_val]
            rw [← he1, ← he2]; exact congrArg qHeadDig heq
          | absorb tk m =>
            have hmLt : m < i.val := by have := htr_lt' i tk hi (by rw [hs]; rfl); simpa [hs, RawPtSpecJ.trM] using this
            have hilt := i.isLt
            have hmlt : m < jZKShape.pts := by omega
            let fm : Fin jZKShape.pts := ⟨m, hmlt⟩
            have hselE : sel i ω = jJointVCoordLens fm := by
              simp only [sel, hi, ↓reduceIte, hs]; exact hvLens_eq m hmlt
            rw [hselE] at heq
            have hm1 := hmatch_lt ω.1 (Function.update ω.2 fm e₁) i hi; rw [hs] at hm1
            have hm2 := hmatch_lt ω.1 (Function.update ω.2 fm e₂) i hi; rw [hs] at hm2
            have he1 : qHeadDig (PProg.ptsOf (jPadQ Lq hL20) (prog x ω.1) H (Function.update ω.2 fm e₁) i) = e₁ := by
              obtain ⟨lab, dat, ha, hq⟩ := hm1
              rw [hq, qHeadDig_absorb, extend_update_val]
            have he2 : qHeadDig (PProg.ptsOf (jPadQ Lq hL20) (prog x ω.1) H (Function.update ω.2 fm e₂) i) = e₂ := by
              obtain ⟨lab, dat, ha, hq⟩ := hm2
              rw [hq, qHeadDig_absorb, extend_update_val]
            rw [← he1, ← he2]; exact congrArg qHeadDig heq
          | absorbJStmt m =>
            have hmLt : m < i.val := by have := htr_lt' i .stage hi (by rw [hs]; rfl); simpa [hs, RawPtSpecJ.trM] using this
            have hilt := i.isLt
            have hmlt : m < jZKShape.pts := by omega
            let fm : Fin jZKShape.pts := ⟨m, hmlt⟩
            have hselE : sel i ω = jJointVCoordLens fm := by
              simp only [sel, hi, ↓reduceIte, hs]; exact hvLens_eq m hmlt
            rw [hselE] at heq
            have hm1 := hmatch_lt ω.1 (Function.update ω.2 fm e₁) i hi; rw [hs] at hm1
            have hm2 := hmatch_lt ω.1 (Function.update ω.2 fm e₂) i hi; rw [hs] at hm2
            have he1 : qHeadDig (PProg.ptsOf (jPadQ Lq hL20) (prog x ω.1) H (Function.update ω.2 fm e₁) i) = e₁ := by
              obtain ⟨dat, ha, hq⟩ := hm1
              rw [hq, qHeadDig_absorb, extend_update_val]
            have he2 : qHeadDig (PProg.ptsOf (jPadQ Lq hL20) (prog x ω.1) H (Function.update ω.2 fm e₂) i) = e₂ := by
              obtain ⟨dat, ha, hq⟩ := hm2
              rw [hq, qHeadDig_absorb, extend_update_val]
            rw [← he1, ← he2]; exact congrArg qHeadDig heq
          | absorbJRoot m =>
            have hmLt : m < i.val := by have := htr_lt' i .stage hi (by rw [hs]; rfl); simpa [hs, RawPtSpecJ.trM] using this
            have hilt := i.isLt
            have hmlt : m < jZKShape.pts := by omega
            let fm : Fin jZKShape.pts := ⟨m, hmlt⟩
            have hselE : sel i ω = jJointVCoordLens fm := by
              simp only [sel, hi, ↓reduceIte, hs]; exact hvLens_eq m hmlt
            rw [hselE] at heq
            have hm1 := hmatch_lt ω.1 (Function.update ω.2 fm e₁) i hi; rw [hs] at hm1
            have hm2 := hmatch_lt ω.1 (Function.update ω.2 fm e₂) i hi; rw [hs] at hm2
            have he1 : qLastDig (PProg.ptsOf (jPadQ Lq hL20) (prog x ω.1) H (Function.update ω.2 fm e₁) i) = e₁ := by
              obtain ⟨_, _, _, _, hl⟩ := hm1; rw [hl, extend_update_val]
            have he2 : qLastDig (PProg.ptsOf (jPadQ Lq hL20) (prog x ω.1) H (Function.update ω.2 fm e₂) i) = e₂ := by
              obtain ⟨_, _, _, _, hl⟩ := hm2; rw [hl, extend_update_val]
            rw [← he1, ← he2]; exact congrArg qLastDig heq
          | absorbLast tk m =>
            have hmLt : m < i.val := by have := htr_lt' i tk hi (by rw [hs]; rfl); simpa [hs, RawPtSpecJ.trM] using this
            have hilt := i.isLt
            have hmlt : m < jZKShape.pts := by omega
            let fm : Fin jZKShape.pts := ⟨m, hmlt⟩
            have hselE : sel i ω = jJointVCoordLens fm := by
              simp only [sel, hi, ↓reduceIte, hs]; exact hvLens_eq m hmlt
            rw [hselE] at heq
            have hm1 := hmatch_lt ω.1 (Function.update ω.2 fm e₁) i hi; rw [hs] at hm1
            have hm2 := hmatch_lt ω.1 (Function.update ω.2 fm e₂) i hi; rw [hs] at hm2
            have he1 : qLastDig (PProg.ptsOf (jPadQ Lq hL20) (prog x ω.1) H (Function.update ω.2 fm e₁) i) = e₁ := by
              obtain ⟨_, _, _, _, _, hl⟩ := hm1; rw [hl, extend_update_val]
            have he2 : qLastDig (PProg.ptsOf (jPadQ Lq hL20) (prog x ω.1) H (Function.update ω.2 fm e₂) i) = e₂ := by
              obtain ⟨_, _, _, _, _, hl⟩ := hm2; rw [hl, extend_update_val]
            rw [← he1, ← he2]; exact congrArg qLastDig heq
        · have hilt : i.val < jZKShape.pts := i.isLt
          have hmlt : i.val - 1 < jZKShape.pts := by omega
          let fm : Fin jZKShape.pts := ⟨i.val - 1, hmlt⟩
          have hselE : sel i ω = jJointVCoordLens fm := by
            simp only [sel, hi, ↓reduceIte]; exact hvLens_eq (i.val - 1) hmlt
          rw [hselE] at heq
          change PProg.ptsOf (jPadQ Lq hL20) (prog x ω.1) H (Function.update ω.2 fm e₁) i =
            PProg.ptsOf (jPadQ Lq hL20) (prog x ω.1) H (Function.update ω.2 fm e₂) i at heq
          rw [hpad_ge _ _ i (by omega), hpad_ge _ _ i (by omega)] at heq
          have hq := congrArg qLastDig heq
          rw [jPadQ_qLastDig, jPadQ_qLastDig] at hq
          simpa only [fm, Function.update_self] using hq
      pair := fun i' i hlt ω => by
        by_cases hi : i.val < jRunPts
        · have hi' : i'.val < jRunPts := by omega
          by_cases hkeq : (sched i'.val).kind = (sched i.val).kind
          · -- Same `JQKind`: leaf/leaf, node/node, or tr/tr
            cases hsi : sched i.val with
            | leaf id =>
              cases hsi' : sched i'.val with
              | leaf id' =>
                left; intro e
                have hselE : sel i ω = jJointSaltLens jZKShape.pts id := by simp only [sel, hi, ↓reduceIte, hsi]
                change PProg.ptsOf (jPadQ Lq hL20) (prog x ((sel i ω).set ω e).1) H ((sel i ω).set ω e).2 i' =
                  PProg.ptsOf (jPadQ Lq hL20) (prog x ω.1) H ω.2 i'
                rw [hselE]
                exact hleaf_indep i' i id' id hlt hi' hi hsi' hsi ω.1 ω.2 e
              | node _ _ _ => rw [hsi, hsi'] at hkeq; cases hkeq
              | squeeze _ _ => rw [hsi, hsi'] at hkeq; cases hkeq
              | absorb _ _ => rw [hsi, hsi'] at hkeq; cases hkeq
              | absorbJStmt _ => rw [hsi, hsi'] at hkeq; cases hkeq
              | absorbJRoot _ => rw [hsi, hsi'] at hkeq; cases hkeq
              | absorbLast _ _ => rw [hsi, hsi'] at hkeq; cases hkeq
            | node nk L R =>
              cases hsi' : sched i'.val with
              | leaf _ => rw [hsi, hsi'] at hkeq; cases hkeq
              | node nk' L' R' =>
                left; intro e
                have hLR := hnode_lt i nk L R hi hsi
                have hilt := i.isLt
                have hLlt : L < jZKShape.pts := by omega
                let fL : Fin jZKShape.pts := ⟨L, hLlt⟩
                have hselE : sel i ω = jJointVCoordLens fL := by
                  simp only [sel, hi, ↓reduceIte, hsi]; exact hvLens_eq L hLlt
                change PProg.ptsOf (jPadQ Lq hL20) (prog x ((sel i ω).set ω e).1) H ((sel i ω).set ω e).2 i' =
                  PProg.ptsOf (jPadQ Lq hL20) (prog x ω.1) H ω.2 i'
                rw [hselE]
                obtain ⟨hLL, hRL⟩ := (hslice ω.1).hnode_disj i'.val i.val nk' L' R' nk L R
                  (Nat.zero_le _) (by omega) (Nat.zero_le _) (by omega) hsi' hsi (by omega)
                have h1 := hmatch_lt ω.1 (Function.update ω.2 fL e) i' hi'; rw [hsi'] at h1
                have h2 := hmatch_lt ω.1 ω.2 i' hi'; rw [hsi'] at h2
                obtain ⟨hn1, _, hq1⟩ := h1
                obtain ⟨hn2, _, hq2⟩ := h2
                change PProg.ptsOf (jPadQ Lq hL20) (prog x ω.1) H (Function.update ω.2 fL e) i' =
                  PProg.ptsOf (jPadQ Lq hL20) (prog x ω.1) H ω.2 i'
                rw [hq1, hq2]
                refine Prod.ext rfl (Subtype.ext ?_)
                dsimp only
                rw [extend_update_of_ne ω.2 fL e L' hLL, extend_update_of_ne ω.2 fL e R' hRL]
              | squeeze _ _ => rw [hsi, hsi'] at hkeq; cases hkeq
              | absorb _ _ => rw [hsi, hsi'] at hkeq; cases hkeq
              | absorbJStmt _ => rw [hsi, hsi'] at hkeq; cases hkeq
              | absorbJRoot _ => rw [hsi, hsi'] at hkeq; cases hkeq
              | absorbLast _ _ => rw [hsi, hsi'] at hkeq; cases hkeq
            | squeeze tk _ =>
              have htk : (sched i.val).trTag = some tk := by rw [hsi]; rfl
              have htk' : ∃ tk', (sched i'.val).trTag = some tk' := by
                cases hsi' : sched i'.val with
                | leaf _ => rw [hsi, hsi'] at hkeq; cases hkeq
                | node _ _ _ => rw [hsi, hsi'] at hkeq; cases hkeq
                | squeeze t' _ => exact ⟨t', rfl⟩
                | absorb t' _ => exact ⟨t', rfl⟩
                | absorbJStmt _ => exact ⟨.stage, rfl⟩
                | absorbJRoot _ => exact ⟨.stage, rfl⟩
                | absorbLast t' _ => exact ⟨t', rfl⟩
              obtain ⟨tk', htk'⟩ := htk'
              exact hpair_tr i' i hlt hi tk' tk htk' htk ω
            | absorb tk _ =>
              have htk : (sched i.val).trTag = some tk := by rw [hsi]; rfl
              have htk' : ∃ tk', (sched i'.val).trTag = some tk' := by
                cases hsi' : sched i'.val with
                | leaf _ => rw [hsi, hsi'] at hkeq; cases hkeq
                | node _ _ _ => rw [hsi, hsi'] at hkeq; cases hkeq
                | squeeze t' _ => exact ⟨t', rfl⟩
                | absorb t' _ => exact ⟨t', rfl⟩
                | absorbJStmt _ => exact ⟨.stage, rfl⟩
                | absorbJRoot _ => exact ⟨.stage, rfl⟩
                | absorbLast t' _ => exact ⟨t', rfl⟩
              obtain ⟨tk', htk'⟩ := htk'
              exact hpair_tr i' i hlt hi tk' tk htk' htk ω
            | absorbJStmt _ =>
              have htk : (sched i.val).trTag = some .stage := by rw [hsi]; rfl
              have htk' : ∃ tk', (sched i'.val).trTag = some tk' := by
                cases hsi' : sched i'.val with
                | leaf _ => rw [hsi, hsi'] at hkeq; cases hkeq
                | node _ _ _ => rw [hsi, hsi'] at hkeq; cases hkeq
                | squeeze t' _ => exact ⟨t', rfl⟩
                | absorb t' _ => exact ⟨t', rfl⟩
                | absorbJStmt _ => exact ⟨.stage, rfl⟩
                | absorbJRoot _ => exact ⟨.stage, rfl⟩
                | absorbLast t' _ => exact ⟨t', rfl⟩
              obtain ⟨tk', htk'⟩ := htk'
              exact hpair_tr i' i hlt hi tk' .stage htk' htk ω
            | absorbJRoot _ =>
              have htk : (sched i.val).trTag = some .stage := by rw [hsi]; rfl
              have htk' : ∃ tk', (sched i'.val).trTag = some tk' := by
                cases hsi' : sched i'.val with
                | leaf _ => rw [hsi, hsi'] at hkeq; cases hkeq
                | node _ _ _ => rw [hsi, hsi'] at hkeq; cases hkeq
                | squeeze t' _ => exact ⟨t', rfl⟩
                | absorb t' _ => exact ⟨t', rfl⟩
                | absorbJStmt _ => exact ⟨.stage, rfl⟩
                | absorbJRoot _ => exact ⟨.stage, rfl⟩
                | absorbLast t' _ => exact ⟨t', rfl⟩
              obtain ⟨tk', htk'⟩ := htk'
              exact hpair_tr i' i hlt hi tk' .stage htk' htk ω
            | absorbLast tk _ =>
              have htk : (sched i.val).trTag = some tk := by rw [hsi]; rfl
              have htk' : ∃ tk', (sched i'.val).trTag = some tk' := by
                cases hsi' : sched i'.val with
                | leaf _ => rw [hsi, hsi'] at hkeq; cases hkeq
                | node _ _ _ => rw [hsi, hsi'] at hkeq; cases hkeq
                | squeeze t' _ => exact ⟨t', rfl⟩
                | absorb t' _ => exact ⟨t', rfl⟩
                | absorbJStmt _ => exact ⟨.stage, rfl⟩
                | absorbJRoot _ => exact ⟨.stage, rfl⟩
                | absorbLast t' _ => exact ⟨t', rfl⟩
              obtain ⟨tk', htk'⟩ := htk'
              exact hpair_tr i' i hlt hi tk' tk htk' htk ω
          · -- Different `JQKind`: deterministically never equal for any `e`
            right; intro e heq
            have hk1 := hkind_lt ((sel i ω).set ω e).1 ((sel i ω).set ω e).2 i' hi'
            have hk2 := hkind_lt ((sel i ω).set ω e).1 ((sel i ω).set ω e).2 i hi
            change PProg.ptsOf (jPadQ Lq hL20) (prog x ((sel i ω).set ω e).1) H ((sel i ω).set ω e).2 i' =
              PProg.ptsOf (jPadQ Lq hL20) (prog x ((sel i ω).set ω e).1) H ((sel i ω).set ω e).2 i at heq
            rw [heq] at hk1
            exact hkeq (hk1.symm.trans hk2)
        · -- `i ≥ jRunPts`: `i` is a pad point (`jKeyKind = .pad`)
          by_cases hi' : i'.val < jRunPts
          · right; intro e heq
            have hk1 := hkind_lt ((sel i ω).set ω e).1 ((sel i ω).set ω e).2 i' hi'
            have hk2 := hkind_ge ((sel i ω).set ω e).1 ((sel i ω).set ω e).2 i (by omega)
            change PProg.ptsOf (jPadQ Lq hL20) (prog x ((sel i ω).set ω e).1) H ((sel i ω).set ω e).2 i' =
              PProg.ptsOf (jPadQ Lq hL20) (prog x ((sel i ω).set ω e).1) H ((sel i ω).set ω e).2 i at heq
            rw [heq] at hk1
            have hne : (sched i'.val).kind ≠ .pad := by cases h : sched i'.val <;> simp [RawPtSpecJ.kind]
            exact hne (hk1.symm.trans hk2)
          · left; intro e
            have hilt : i.val < jZKShape.pts := i.isLt
            have hmlt : i.val - 1 < jZKShape.pts := by omega
            let fm : Fin jZKShape.pts := ⟨i.val - 1, hmlt⟩
            have hselE : sel i ω = jJointVCoordLens fm := by
              simp only [sel, hi, ↓reduceIte]; exact hvLens_eq (i.val - 1) hmlt
            change PProg.ptsOf (jPadQ Lq hL20) (prog x ((sel i ω).set ω e).1) H ((sel i ω).set ω e).2 i' =
              PProg.ptsOf (jPadQ Lq hL20) (prog x ω.1) H ω.2 i'
            rw [hselE]
            refine PProg.ptsOf_causal (jPadQ Lq hL20) (prog x ω.1) H (Function.update ω.2 fm e) ω.2 i' fun j hj => ?_
            have hne : j ≠ fm := fun h => by have : j.val = i.val - 1 := congrArg Fin.val h; omega
            exact Function.update_of_ne hne e ω.2
      depF := depF H
      dep_sub := fun _ => Set.Subset.refl _
      dbl := dbl
      sel₂ := sel₂
      sel₂_line := fun _ _ _ => rfl
      exposes₂ := fun i ω hdbl e₁ e₂ heq => by
        obtain ⟨hi, hkd⟩ := hdbl
        cases hs : sched i.val with
        | leaf _ => rw [hs] at hkd; cases hkd
        | squeeze _ _ => rw [hs] at hkd; cases hkd
        | absorb _ _ => rw [hs] at hkd; cases hkd
        | absorbJStmt _ => rw [hs] at hkd; cases hkd
        | absorbJRoot _ => rw [hs] at hkd; cases hkd
        | absorbLast _ _ => rw [hs] at hkd; cases hkd
        | node nk L R =>
          have hLR := hnode_lt i nk L R hi hs
          have hilt := i.isLt
          have hLlt : L < jZKShape.pts := by omega
          have hRlt : R < jZKShape.pts := by omega
          have hneLR : L ≠ R := by omega
          let fL : Fin jZKShape.pts := ⟨L, hLlt⟩
          let fR : Fin jZKShape.pts := ⟨R, hRlt⟩
          have hfLR : fL ≠ fR := fun h => hneLR (congrArg Fin.val h)
          have hsel2E : sel₂ i ω = jJointVPairLens fL fR hfLR := by
            simp only [sel₂, hi, ↓reduceIte, hs]; exact hvPairLens_eq L R hLlt hRlt hneLR
          change PProg.ptsOf (jPadQ Lq hL20) (prog x ((sel₂ i ω).set ω e₁).1) H ((sel₂ i ω).set ω e₁).2 i =
            PProg.ptsOf (jPadQ Lq hL20) (prog x ((sel₂ i ω).set ω e₂).1) H ((sel₂ i ω).set ω e₂).2 i at heq
          rw [hsel2E] at heq
          have hm1 := hmatch_lt ω.1 (Function.update (Function.update ω.2 fL e₁.1) fR e₁.2) i hi; rw [hs] at hm1
          have hm2 := hmatch_lt ω.1 (Function.update (Function.update ω.2 fL e₂.1) fR e₂.2) i hi; rw [hs] at hm2
          obtain ⟨hn1, _, hq1⟩ := hm1
          obtain ⟨hn2, _, hq2⟩ := hm2
          have hhead1 : qHeadDig (PProg.ptsOf (jPadQ Lq hL20) (prog x ω.1) H (Function.update (Function.update ω.2 fL e₁.1) fR e₁.2) i) = e₁.1 := by
            rw [hq1, qHeadDig_prepend_dig, extend_update_of_ne _ fR e₁.2 L hneLR, extend_update_val]
          have hhead2 : qHeadDig (PProg.ptsOf (jPadQ Lq hL20) (prog x ω.1) H (Function.update (Function.update ω.2 fL e₂.1) fR e₂.2) i) = e₂.1 := by
            rw [hq2, qHeadDig_prepend_dig, extend_update_of_ne _ fR e₂.2 L hneLR, extend_update_val]
          have htail1 : qTailDig (PProg.ptsOf (jPadQ Lq hL20) (prog x ω.1) H (Function.update (Function.update ω.2 fL e₁.1) fR e₁.2) i) = e₁.2 := by
            rw [hq1, qTailDig_digPair, extend_update_val]
          have htail2 : qTailDig (PProg.ptsOf (jPadQ Lq hL20) (prog x ω.1) H (Function.update (Function.update ω.2 fL e₂.1) fR e₂.2) i) = e₂.2 := by
            rw [hq2, qTailDig_digPair, extend_update_val]
          exact Prod.ext (by rw [← hhead1, ← hhead2]; exact congrArg qHeadDig heq)
            (by rw [← htail1, ← htail2]; exact congrArg qTailDig heq)
      dbl_line := fun _ _ _ => Iff.rfl
      dbl_line₂ := fun _ _ _ => Iff.rfl
      nS := nT + nL + (jZKShape.pts - jRunPts)
      nD := nN
      cntS := fun ω => by
        let sT : Finset (Fin jZKShape.pts) := univ.filter (fun i => i.val < jRunPts ∧ (sched i.val).kind = .tr)
        let sL : Finset (Fin jZKShape.pts) := univ.filter (fun i => i.val < jRunPts ∧ (sched i.val).kind = .leaf)
        let sP : Finset (Fin jZKShape.pts) := univ.filter (fun i => jRunPts ≤ i.val)
        have hsub : (univ.filter (fun i : Fin jZKShape.pts => ¬ dbl i ω)) ⊆ (sT ∪ sL) ∪ sP := by
          intro i hi
          have hnd : ¬ (i.val < jRunPts ∧ (sched i.val).kind = .node) := (mem_filter.mp hi).2
          simp only [mem_union, sT, sL, sP, mem_filter, mem_univ, true_and]
          by_cases hlt : i.val < jRunPts
          · cases hkd : (sched i.val).kind with
            | tr => exact Or.inl (Or.inl ⟨hlt, rfl⟩)
            | leaf => exact Or.inl (Or.inr ⟨hlt, rfl⟩)
            | node => exact absurd ⟨hlt, hkd⟩ hnd
            | pad => cases hsc : sched i.val <;> simp [RawPtSpecJ.kind, hsc] at hkd
          · exact Or.inr (by omega)
        have hcT : sT.card ≤ nT := by
          have hinj : sT.card ≤ ((Finset.range jRunPts).filter (fun k => (sched (0 + k)).kind = .tr)).card :=
            Finset.card_le_card_of_injOn Fin.val (fun i hi => by
              simp only [Finset.mem_coe, sT, mem_filter, mem_univ, true_and, Finset.mem_range, Nat.zero_add] at hi ⊢
              exact hi) (fun _ _ _ _ h => Fin.ext h)
          exact hinj.trans (hslice ω.1).hcntT
        have hcL : sL.card ≤ nL := by
          have hinj : sL.card ≤ ((Finset.range jRunPts).filter (fun k => (sched (0 + k)).kind = .leaf)).card :=
            Finset.card_le_card_of_injOn Fin.val (fun i hi => by
              simp only [Finset.mem_coe, sL, mem_filter, mem_univ, true_and, Finset.mem_range, Nat.zero_add] at hi ⊢
              exact hi) (fun _ _ _ _ h => Fin.ext h)
          exact hinj.trans (hslice ω.1).hcntL
        have hcP : sP.card ≤ jZKShape.pts - jRunPts := by
          have hinj : sP.card ≤ (Finset.range (jZKShape.pts - jRunPts)).card :=
            Finset.card_le_card_of_injOn (fun i : Fin jZKShape.pts => i.val - jRunPts) (fun i hi => by
              simp only [Finset.mem_coe, sP, mem_filter, mem_univ, true_and, Finset.mem_range] at hi ⊢
              have := i.isLt; omega)
              (fun a ha b hb h => by
                have ha' : jRunPts ≤ a.val := (mem_filter.mp (Finset.mem_coe.mp ha)).2
                have hb' : jRunPts ≤ b.val := (mem_filter.mp (Finset.mem_coe.mp hb)).2
                dsimp only at h
                exact Fin.ext (by omega))
          simpa only [Finset.card_range] using hinj
        have hu1 : ((sT ∪ sL) ∪ sP).card ≤ (sT ∪ sL).card + sP.card := Finset.card_union_le _ _
        have hu2 : (sT ∪ sL).card ≤ sT.card + sL.card := Finset.card_union_le _ _
        have hle1 : (univ.filter (fun i : Fin jZKShape.pts => ¬ dbl i ω)).card ≤ ((sT ∪ sL) ∪ sP).card :=
          Finset.card_le_card hsub
        have hres : (univ.filter (fun i : Fin jZKShape.pts => ¬ dbl i ω)).card ≤ nT + nL + (jZKShape.pts - jRunPts) := by omega
        exact (le_of_eq (congrArg Finset.card (by ext i; simp))).trans hres
      cntD := fun ω => by
        have hinj : (univ.filter (fun i : Fin jZKShape.pts => dbl i ω)).card
            ≤ ((Finset.range jRunPts).filter (fun k => (sched (0 + k)).kind = .node)).card :=
          Finset.card_le_card_of_injOn Fin.val (fun i hi => by
            simp only [Finset.mem_coe, mem_filter, mem_univ, true_and, Finset.mem_range, Nat.zero_add, dbl] at hi ⊢
            exact hi) (fun _ _ _ _ h => Fin.ext h)
        exact (le_of_eq (congrArg Finset.card (by ext i; simp))).trans (hinj.trans (hslice ω.1).hcntN)
      accepts := accepts
      hsel := hsel
      hsel_line := fun _ _ _ _ => rfl
      hexposes := fun i v hacc hnv c e₁ e₂ heq => by
        obtain ⟨hi, id, hs⟩ := hhid_leaf v hacc i hnv
        have hselE : hsel i v c = jSaltLens id := by simp only [hsel, hi, ↓reduceIte, hs]
        change PProg.ptsOf (jPadQ Lq hL20) (prog x ((hsel i v c).set c e₁)) H v i =
          PProg.ptsOf (jPadQ Lq hL20) (prog x ((hsel i v c).set c e₂)) H v i at heq
        rw [hselE] at heq
        have hm1 := hmatch_lt (jCoinsSetLeaf c id e₁) v i hi; rw [hs] at hm1
        have hm2 := hmatch_lt (jCoinsSetLeaf c id e₂) v i hi; rw [hs] at hm2
        have he1 : qHeadDig (PProg.ptsOf (jPadQ Lq hL20) (prog x (jCoinsSetLeaf c id e₁)) H v i) = e₁ := by
          obtain ⟨k, cb, hl, _, hq⟩ := hm1
          rw [hq, qHeadDig_prepend_dig]; exact (jFullSaltedSaltLens rJ tJ rB tB).get_set_self c id e₁
        have he2 : qHeadDig (PProg.ptsOf (jPadQ Lq hL20) (prog x (jCoinsSetLeaf c id e₂)) H v i) = e₂ := by
          obtain ⟨k, cb, hl, _, hq⟩ := hm2
          rw [hq, qHeadDig_prepend_dig]; exact (jFullSaltedSaltLens rJ tJ rB tB).get_set_self c id e₂
        rw [← he1, ← he2]; exact congrArg qHeadDig heq
      hout := fun i v hacc hnv c e => by
        obtain ⟨hi, id, hs⟩ := hhid_leaf v hacc i hnv
        have hselE : hsel i v c = jSaltLens id := by simp only [hsel, hi, ↓reduceIte, hs]
        change PProg.outOf (prog x ((hsel i v c).set c e)) v = PProg.outOf (prog x c) v
        rw [hselE]
        exact hout v hacc i id hnv hi hs c e
      nH := nL
      cntH := fun v hacc => by
        have hinj : (univ.filter (fun i : Fin jZKShape.pts => ¬ vis v i)).card
            ≤ ((Finset.range jRunPts).filter (fun k => (sched (0 + k)).kind = .leaf)).card :=
          Finset.card_le_card_of_injOn Fin.val (fun i hi => by
            have hnv : ¬ vis v i := (mem_filter.mp (Finset.mem_coe.mp hi)).2
            obtain ⟨hlt, id, hs⟩ := hhid_leaf v hacc i hnv
            simp only [Finset.mem_coe, mem_filter, Finset.mem_range, Nat.zero_add]
            exact ⟨hlt, by rw [hs]; rfl⟩) (fun _ _ _ _ h => Fin.ext h)
        exact hinj.trans (hslice (Classical.choice inferInstance)).hcntL
      refDep := refDep
      oR := oR
      pR := pR
      href := href
      hsel_ref := fun i ω e hri j hj hndbl => by
        by_cases hi : i.val < jRunPts
        · cases hs : sched i.val with
          | leaf id =>
            have hselE : sel i ω = jJointSaltLens jZKShape.pts id := by simp only [sel, hi, ↓reduceIte, hs]
            change ((sel i ω).set ω e).2 j = ω.2 j
            rw [hselE]; rfl
          | node nk L R =>
            exact absurd ⟨hi, by rw [hs]; rfl⟩ hndbl
          | squeeze tk m =>
            have htk : (sched i.val).trTag = some tk := by rw [hs]; rfl
            have hne := htr_ref i tk hi htk hri j hj
            simp only [hs, RawPtSpecJ.trM] at hne
            have hilt := i.isLt
            have hmlt : m < jZKShape.pts := by have := htr_lt' i tk hi htk; simp [hs, RawPtSpecJ.trM] at this; omega
            let fm : Fin jZKShape.pts := ⟨m, hmlt⟩
            have hselE : sel i ω = jJointVCoordLens fm := by
              simp only [sel, hi, ↓reduceIte, hs]; exact hvLens_eq m hmlt
            change ((sel i ω).set ω e).2 j = ω.2 j
            rw [hselE]
            have hnej : j ≠ fm := fun h => hne (congrArg Fin.val h)
            exact Function.update_of_ne hnej e ω.2
          | absorb tk m =>
            have htk : (sched i.val).trTag = some tk := by rw [hs]; rfl
            have hne := htr_ref i tk hi htk hri j hj
            simp only [hs, RawPtSpecJ.trM] at hne
            have hilt := i.isLt
            have hmlt : m < jZKShape.pts := by have := htr_lt' i tk hi htk; simp [hs, RawPtSpecJ.trM] at this; omega
            let fm : Fin jZKShape.pts := ⟨m, hmlt⟩
            have hselE : sel i ω = jJointVCoordLens fm := by
              simp only [sel, hi, ↓reduceIte, hs]; exact hvLens_eq m hmlt
            change ((sel i ω).set ω e).2 j = ω.2 j
            rw [hselE]
            have hnej : j ≠ fm := fun h => hne (congrArg Fin.val h)
            exact Function.update_of_ne hnej e ω.2
          | absorbJStmt m =>
            have htk : (sched i.val).trTag = some .stage := by rw [hs]; rfl
            have hne := htr_ref i .stage hi htk hri j hj
            simp only [hs, RawPtSpecJ.trM] at hne
            have hilt := i.isLt
            have hmlt : m < jZKShape.pts := by have := htr_lt' i .stage hi htk; simp [hs, RawPtSpecJ.trM] at this; omega
            let fm : Fin jZKShape.pts := ⟨m, hmlt⟩
            have hselE : sel i ω = jJointVCoordLens fm := by
              simp only [sel, hi, ↓reduceIte, hs]; exact hvLens_eq m hmlt
            change ((sel i ω).set ω e).2 j = ω.2 j
            rw [hselE]
            have hnej : j ≠ fm := fun h => hne (congrArg Fin.val h)
            exact Function.update_of_ne hnej e ω.2
          | absorbJRoot m =>
            have htk : (sched i.val).trTag = some .stage := by rw [hs]; rfl
            have hne := htr_ref i .stage hi htk hri j hj
            simp only [hs, RawPtSpecJ.trM] at hne
            have hilt := i.isLt
            have hmlt : m < jZKShape.pts := by have := htr_lt' i .stage hi htk; simp [hs, RawPtSpecJ.trM] at this; omega
            let fm : Fin jZKShape.pts := ⟨m, hmlt⟩
            have hselE : sel i ω = jJointVCoordLens fm := by
              simp only [sel, hi, ↓reduceIte, hs]; exact hvLens_eq m hmlt
            change ((sel i ω).set ω e).2 j = ω.2 j
            rw [hselE]
            have hnej : j ≠ fm := fun h => hne (congrArg Fin.val h)
            exact Function.update_of_ne hnej e ω.2
          | absorbLast tk m =>
            have htk : (sched i.val).trTag = some tk := by rw [hs]; rfl
            have hne := htr_ref i tk hi htk hri j hj
            simp only [hs, RawPtSpecJ.trM] at hne
            have hilt := i.isLt
            have hmlt : m < jZKShape.pts := by have := htr_lt' i tk hi htk; simp [hs, RawPtSpecJ.trM] at this; omega
            let fm : Fin jZKShape.pts := ⟨m, hmlt⟩
            have hselE : sel i ω = jJointVCoordLens fm := by
              simp only [sel, hi, ↓reduceIte, hs]; exact hvLens_eq m hmlt
            change ((sel i ω).set ω e).2 j = ω.2 j
            rw [hselE]
            have hnej : j ≠ fm := fun h => hne (congrArg Fin.val h)
            exact Function.update_of_ne hnej e ω.2
        · have hilt : i.val < jZKShape.pts := i.isLt
          have hmlt : i.val - 1 < jZKShape.pts := by omega
          let fm : Fin jZKShape.pts := ⟨i.val - 1, hmlt⟩
          have hselE : sel i ω = jJointVCoordLens fm := by
            simp only [sel, hi, ↓reduceIte]; exact hvLens_eq (i.val - 1) hmlt
          change ((sel i ω).set ω e).2 j = ω.2 j
          rw [hselE]
          have hjlt := href_lt j hj
          have hnej : j ≠ fm := fun h => by have : j.val = i.val - 1 := congrArg Fin.val h; omega
          exact Function.update_of_ne hnej e ω.2
      hsel₂_ref := fun i ω e hri j hj hdbl => by
        obtain ⟨hi, hkd⟩ := hdbl
        cases hs : sched i.val with
        | leaf _ => rw [hs] at hkd; cases hkd
        | squeeze _ _ => rw [hs] at hkd; cases hkd
        | absorb _ _ => rw [hs] at hkd; cases hkd
        | absorbJStmt _ => rw [hs] at hkd; cases hkd
        | absorbJRoot _ => rw [hs] at hkd; cases hkd
        | absorbLast _ _ => rw [hs] at hkd; cases hkd
        | node nk L R =>
          have hLR := hnode_lt i nk L R hi hs
          have hilt := i.isLt
          have hLlt : L < jZKShape.pts := by omega
          have hRlt : R < jZKShape.pts := by omega
          have hneLR : L ≠ R := by omega
          obtain ⟨hneL, hneR⟩ := hnode_ref i nk L R hi hs hri j hj
          let fL : Fin jZKShape.pts := ⟨L, hLlt⟩
          let fR : Fin jZKShape.pts := ⟨R, hRlt⟩
          have hfLR : fL ≠ fR := fun h => hneLR (congrArg Fin.val h)
          have hsel2E : sel₂ i ω = jJointVPairLens fL fR hfLR := by
            simp only [sel₂, hi, ↓reduceIte, hs]; exact hvPairLens_eq L R hLlt hRlt hneLR
          change ((sel₂ i ω).set ω e).2 j = ω.2 j
          rw [hsel2E]
          have hnejR : j ≠ fR := fun h => hneR (congrArg Fin.val h)
          have hnejL : j ≠ fL := fun h => hneL (congrArg Fin.val h)
          change Function.update (Function.update ω.2 fL e.1) fR e.2 j = ω.2 j
          rw [Function.update_of_ne hnejR, Function.update_of_ne hnejL] }
  exact ⟨S, hS_le, hD_le, hH_le, hdep_card H⟩

end JB1Builder

/-! ## 6. Owned Non-Vacuity Fixture & Discriminating Failure Controls -/

section NonVac

/-- Concrete depth-1 D109 salted Merkle tree fixture (2 leaves + 1 node = 3 points). -/
def fxSaltedTree (salt0 salt1 : Dig) : PProg (QB (2 ^ 20)) Dig (MerkleLevels 1) :=
  saltedMerkleFixedProg (2 ^ 20) (by decide) jV2StageTag 1
    (fun j => if j.val = 0 then [1, 2] else [3, 4])
    (fun j => if j.val = 0 then salt0 else salt1)
    (fun j => by
      by_cases h0 : j.val = 0
      · simp only [h0, ↓reduceIte, List.length_append, List.Vector.toList_length]; decide
      · simp only [h0, ↓reduceIte, List.length_append, List.Vector.toList_length]; decide)

theorem fxSaltedTree_ok :
    (fxSaltedTree zeroDig zeroDig).PtLen 3
      ∧ jKeyKind jV2StageTag.leaf = .leaf
      ∧ jKeyKind jV2StageTag.node = .node
      ∧ jKeyKind JTrTag.stage.key = .tr
      ∧ jKeyKind none = .pad
      ∧ JTrTag.stage.key ≠ JTrTag.blkOpen.key
      ∧ ∀ (H : QB (2 ^ 20) → Dig),
          (jDepFinset (Lq := 2 ^ 20) le_rfl [] [] (by decide) (by decide) H).card ≤ 8 := by
  refine ⟨saltedMerkleFixedProg_ptLen (2 ^ 20) (by decide) jV2StageTag 1 _ _ _,
    jKeyKind_stageLeaf, jKeyKind_stageNode, jKeyKind_trTag .stage, jKeyKind_none,
    (fun h => by have := JTrTag.key_inj h; cases this),
    (fun H => jDepFinset_card_le le_rfl [] [] (by decide) (by decide) H)⟩

def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := JTrTag
  premises tk := tk = .stage
  honestAccepts tk :=
    (fxSaltedTree zeroDig zeroDig).PtLen 3
      ∧ jKeyKind jV2StageTag.leaf = .leaf
      ∧ jKeyKind jV2StageTag.node = .node
      ∧ jKeyKind tk.key = .tr
      ∧ jKeyKind none ≠ .leaf
      ∧ tk.key ≠ JTrTag.blkOpen.key
      ∧ ∀ (H : QB (2 ^ 20) → Dig),
          (jDepFinset (Lq := 2 ^ 20) le_rfl [] [] (by decide) (by decide) H).card ≤ 8

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := fxSaltedTree_ok
  exact ⟨.stage, rfl, h1, h2, h3, h4, by rw [h5]; decide, h6, h7⟩

end NonVac

end ZK60.Lib.SegmentRun.JPrivacy.B1SliceCore
