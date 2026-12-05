/-
D102 step 7, J7 closure, item 3 (ruling-independent part): **every decoder query is under a Merkle tag key**, so under
key separation (`HonestShield.KeySep`) of the tag keys from the transcript keys `Ks`, the decoders' queries are
non-links of J's forest (`ForestJ.forestJ_ldec_none`) and meet `VPos.PosOK` with NO counted position.

* `AllQ p x` (every query of `x`, on every path, satisfies `p`), `allQ_ret`, `allQ_bind`, `allQ_mono`, **`allQ_log`**
  (every entry of a run's log satisfies `p`); `KQ K` (a query whose key satisfies `K`), `TagK tag` (one of the tag's
  three keys), `RoleK tags` (a key of some role's tag);
* generic over the monad (no change to the defining files): **`expandM_keysQ`** (`RetainedFrontier.expandM` asks its
  hash only at the tag's keys) and **`decodeM_keysQ`** (`BlockFirstWire.decodeM` only at the roles' tag keys);
* at `OC (QB L) Dig`: **`expandOC_keysQ`**, **`decodeOC_keysQ`** (J's first-rung decoder), the block-frame decoder
  **`decFrameOC_keysQ`** (key of `V.maskTag`), the stage decoders **`decInOC_keysQ`**, **`decOutOC_keysQ`** and the
  shaped `jDecInOC_keysQ` (any opening reader whose queries satisfy `p`), the terminal's Merkle checks
  **`jcAuthOC_keysQ`** (`RoleK tags`);
* under key separation: **`allQ_notKs_tag`**, **`allQ_notKs_role`** (no query key in `Ks`), and **`posOK_allQ`**
  (`PosOK` on `forestJ` with no counted position, by `VPos.posOK_keys`).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at `L = 64`, the tag `fxTagK` (three distinct keys, none of them `none`)
is key-separated from `Ks := (· = none)` (`fxTagK_sep`, KeySep instantiated), so the log of `expandOC fxTagK D root
wire` meets `PosOK` on `ForestJ.fxForest` with no counted position at every oracle and every input (`fxKeys_ok`).
Failure fixtures: the transcript-key query `ForestJ.fxQ none` is not under `fxTagK`'s keys (`fxKeys_fail`, so `AllQ`
is a real condition), and the legacy tag (all keys `none`) is NOT key-separated from `none` (`fxLegacy_nosep`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.VPos
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.DecIO
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.TermPrim
import ZK60Formal.Lib.SegmentRun.JHonest.RetainedFrontierOC
import ZK60Formal.HonestShieldZKVis
import Batteries.Tactic.OpenPrivate
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.KeysQ

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.B6b.TowerExec
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.RetainedFrontier (Columns expandM)
open ZK60.Lib.SegmentRun.JHonest.BlockFirstWire (decodeM)
open ZK60.Lib.SegmentRun.JHonest.RetainedFrontierOC (liftHashOC expandOC decodeOC)
open ZK60.Lib.SegmentRun.JHonest.WireVerify (PublicInstance)
open ZK60.Lib.SegmentRun.JRunSoundClosure.DecOC
open ZK60.Lib.SegmentRun.JRunSoundClosure.DecIO
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermPrim (jcHOC jcFoldPathOC jcAuthOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ
open ZK60.Lib.SegmentRun.JRunSoundClosure.VPos (PosOK posOK_keys)
open ZK60.HonestShield (KeySep)
open private Records Nodes payloadLeafM readInitialGoM readParentsGoM readLevelsGoM
  from ZK60Formal.Lib.SegmentRun.JHonest.RetainedFrontier
open private ocMonad from ZK60Formal.Lib.SegmentRun.JHonest.RetainedFrontierOC

/-! ## 1. Every query satisfies a predicate (generic) -/

section Gen

variable {I O α β : Type}

/-- **Every query of `x`, on every path, satisfies `p`.** -/
def AllQ (p : I → Prop) : OC I O α → Prop
  | .ret _ => True
  | .ask i k => p i ∧ ∀ o, AllQ p (k o)

theorem allQ_ret (p : I → Prop) (a : α) : AllQ p (OC.ret a : OC I O α) := trivial

theorem allQ_bind {p : I → Prop} {x : OC I O α} {f : α → OC I O β} (hx : AllQ p x) (hf : ∀ a, AllQ p (f a)) :
    AllQ p (x.bind f) := by
  induction x with
  | ret a => exact hf a
  | ask i k ih => exact ⟨hx.1, fun o => ih o (hx.2 o)⟩

theorem allQ_mono {p q : I → Prop} (h : ∀ i, p i → q i) {x : OC I O α} (hx : AllQ p x) : AllQ q x := by
  induction x with
  | ret a => trivial
  | ask i k ih => exact ⟨h i hx.1, fun o => ih o (hx.2 o)⟩

/-- **Every entry of a run's log satisfies `p`.** -/
theorem allQ_log (H : I → O) {p : I → Prop} {x : OC I O α} (hx : AllQ p x) : ∀ e ∈ (x.runLog H).2, p e.1 := by
  induction x with
  | ret a =>
    intro e he
    simp [OC.runLog] at he
  | ask i k ih =>
    intro e he
    simp only [OC.runLog, List.mem_cons] at he
    rcases he with rfl | he
    · exact hx.1
    · exact ih (H i) (hx.2 _) e he

end Gen

/-- A query whose key satisfies `K`. -/
def KQ {L : ℕ} (K : Option Dig → Prop) (z : QB L) : Prop := K z.1

/-- One of the tag's three Merkle keys. -/
def TagK (tag : MTag) (k : Option Dig) : Prop := k = tag.col ∨ k = tag.leaf ∨ k = tag.node

/-- A Merkle key of some role's tag. -/
def RoleK (tags : Role → MTag) (k : Option Dig) : Prop := ∃ r, TagK (tags r) k

/-! ## 2. The frontier expansion and the first-rung decoder ask only at tag keys (generic over the monad) -/

section Mon

variable {m : Type → Type} [Monad m]

theorem payloadLeafM_keysQ (Ok : ∀ {α : Type}, m α → Prop) (hpure : ∀ {α : Type} (a : α), Ok (pure a))
    (hbind : ∀ {α β : Type} (x : m α) (f : α → m β), Ok x → (∀ a, Ok (f a)) → Ok (x >>= f))
    (hashM : HIn → m Dig) (tag : MTag) (hhash : ∀ q : HIn, TagK tag q.key → Ok (hashM q))
    (D : Columns) (payload : List UInt8) : Ok (payloadLeafM hashM tag D payload) := by
  unfold payloadLeafM
  split
  · exact hpure _
  · split
    · exact hpure _
    · split
      · exact hbind _ _ (hhash _ (Or.inl rfl)) fun _ => hbind _ _ (hhash _ (Or.inr (Or.inl rfl))) fun _ => hpure _
      · exact hpure _

theorem readInitialGoM_keysQ (Ok : ∀ {α : Type}, m α → Prop) (hpure : ∀ {α : Type} (a : α), Ok (pure a))
    (hbind : ∀ {α β : Type} (x : m α) (f : α → m β), Ok x → (∀ a, Ok (f a)) → Ok (x >>= f))
    (hashM : HIn → m Dig) (tag : MTag) (hhash : ∀ q : HIn, TagK tag q.key → Ok (hashM q))
    (D : Columns) (selected : List ℕ) (acc : Records × Nodes × List UInt8) :
    Ok (readInitialGoM hashM tag D selected acc) := by
  induction selected generalizing acc with
  | nil => exact hpure _
  | cons i restIdx ih =>
    unfold readInitialGoM
    split
    · exact hpure _
    · refine hbind _ _ (payloadLeafM_keysQ Ok hpure hbind hashM tag hhash D _) fun hRes => ?_
      rcases hRes with e | h
      · exact hpure _
      · exact ih _

theorem readParentsGoM_keysQ (Ok : ∀ {α : Type}, m α → Prop) (hpure : ∀ {α : Type} (a : α), Ok (pure a))
    (hbind : ∀ {α β : Type} (x : m α) (f : α → m β), Ok x → (∀ a, Ok (f a)) → Ok (x >>= f))
    (hashM : HIn → m Dig) (tag : MTag) (hhash : ∀ q : HIn, TagK tag q.key → Ok (hashM q))
    (level : ℕ) (parents : List ℕ) (tree : Nodes) : Ok (readParentsGoM hashM tag level parents tree) := by
  induction parents generalizing tree with
  | nil => exact hpure _
  | cons i restIdx ih =>
    unfold readParentsGoM
    split
    · exact hpure _
    · split
      · exact hpure _
      · exact hbind _ _ (hhash _ (Or.inr (Or.inr rfl))) fun _ => ih _

theorem readLevelsGoM_keysQ (Ok : ∀ {α : Type}, m α → Prop) (hpure : ∀ {α : Type} (a : α), Ok (pure a))
    (hbind : ∀ {α β : Type} (x : m α) (f : α → m β), Ok x → (∀ a, Ok (f a)) → Ok (x >>= f))
    (hashM : HIn → m Dig) (tag : MTag) (hhash : ∀ q : HIn, TagK tag q.key → Ok (hashM q))
    (lvls : List ℕ) (acc : List ℕ × Nodes × List UInt8) : Ok (readLevelsGoM hashM tag lvls acc) := by
  induction lvls generalizing acc with
  | nil => exact hpure _
  | cons lvl lvls ih =>
    unfold readLevelsGoM
    split
    · exact hpure _
    · dsimp only
      refine hbind _ _ (readParentsGoM_keysQ Ok hpure hbind hashM tag hhash lvl _ _) fun nextRes => ?_
      rcases nextRes with e | next
      · exact hpure _
      · exact ih _

/-- **The frontier expansion asks its hash only at the tag's three keys.** -/
theorem expandM_keysQ (Ok : ∀ {α : Type}, m α → Prop) (hpure : ∀ {α : Type} (a : α), Ok (pure a))
    (hbind : ∀ {α β : Type} (x : m α) (f : α → m β), Ok x → (∀ a, Ok (f a)) → Ok (x >>= f))
    (hashM : HIn → m Dig) (tag : MTag) (hhash : ∀ q : HIn, TagK tag q.key → Ok (hashM q))
    (D : Columns) (root : Dig) (wire : List UInt8) : Ok (expandM hashM tag D root wire) := by
  unfold expandM
  split
  · exact hpure _
  · split
    · exact hpure _
    · dsimp only
      refine hbind _ _ (readInitialGoM_keysQ Ok hpure hbind hashM tag hhash D _ _) fun initRes => ?_
      rcases initRes with e | ⟨records, tree, rest'⟩
      · exact hpure _
      · refine hbind _ _ (readLevelsGoM_keysQ Ok hpure hbind hashM tag hhash _ _) fun lvlRes => ?_
        rcases lvlRes with e | ⟨_, tree', ending⟩
        · exact hpure _
        · dsimp only
          split
          · exact hpure _
          · split
            · exact hpure _
            · split
              · exact hpure _
              · exact hpure _

/-- **The first-rung decoder asks its hash only at the A and H roles' tag keys.** -/
theorem decodeM_keysQ (Ok : ∀ {α : Type}, m α → Prop) (hpure : ∀ {α : Type} (a : α), Ok (pure a))
    (hbind : ∀ {α β : Type} (x : m α) (f : α → m β), Ok x → (∀ a, Ok (f a)) → Ok (x >>= f))
    (hashM : HIn → m Dig) (tags : Role → MTag) (hhash : ∀ q : HIn, RoleK tags q.key → Ok (hashM q))
    (G : FirstGeo) (aRoot hRoot : Dig) (bytes : List UInt8) : Ok (decodeM hashM tags G aRoot hRoot bytes) := by
  unfold decodeM
  split
  · exact hpure _
  · refine hbind _ _ (expandM_keysQ Ok hpure hbind hashM (tags G.a.role) (fun q hq => hhash q ⟨_, hq⟩) _ _ _)
      fun aRes => ?_
    split
    · exact hpure _
    · refine hbind _ _ (expandM_keysQ Ok hpure hbind hashM (tags G.h.role) (fun q hq => hhash q ⟨_, hq⟩) _ _ _)
        fun hRes => ?_
      split
      · exact hpure _
      · exact hpure _

end Mon

/-! ## 3. At `OC (QB L) Dig`: the expansion, the first-rung decoder, the frame and stage decoders, the Merkle checks -/

section OCs

variable {L : ℕ}

theorem liftHashOC_keysQ (K : Option Dig → Prop) (q : HIn) (hq : K q.key) :
    AllQ (KQ (L := L) K) (liftHashOC (L := L) q) := by
  unfold liftHashOC
  split
  · exact ⟨hq, fun _ => trivial⟩
  · trivial

/-- **The frontier expansion's queries are under the tag's keys.** -/
theorem expandOC_keysQ (tag : MTag) (D : Columns) (root : Dig) (wire : List UInt8) :
    AllQ (KQ (L := L) (TagK tag)) (expandOC (L := L) tag D root wire) := by
  unfold expandOC
  exact @expandM_keysQ (OC (QB L) Dig) (ocMonad (QB L) Dig) (fun x => AllQ (KQ (L := L) (TagK tag)) x)
    (fun _ => trivial) (fun _ _ hx hf => allQ_bind hx hf) (liftHashOC (L := L)) tag
    (fun q hq => liftHashOC_keysQ (TagK tag) q hq) D root wire

/-- **J's first-rung decoder's queries are under the roles' tag keys.** -/
theorem decodeOC_keysQ (tags : Role → MTag) (G : FirstGeo) (aRoot hRoot : Dig) (bytes : List UInt8) :
    AllQ (KQ (L := L) (RoleK tags)) (decodeOC (L := L) tags G aRoot hRoot bytes) := by
  unfold decodeOC
  exact @decodeM_keysQ (OC (QB L) Dig) (ocMonad (QB L) Dig) (fun x => AllQ (KQ (L := L) (RoleK tags)) x)
    (fun _ => trivial) (fun _ _ hx hf => allQ_bind hx hf) (liftHashOC (L := L)) tags
    (fun q hq => liftHashOC_keysQ (RoleK tags) q hq) G aRoot hRoot bytes

variable {α β ε : Type} {p : QB L → Prop}

theorem bindRet_keysQ {x : OC (QB L) Dig α} (hx : AllQ p x) (f : α → β) :
    AllQ p (x.bind fun a => OC.ret (f a)) :=
  allQ_bind hx fun _ => trivial

theorem rdOBnd_keysQ (r : Block.Rd α) (f : α → RdO L β) (hf : ∀ a rest, AllQ p (f a rest)) (bs : List UInt8) :
    AllQ p (RdO.bnd r f bs) := by
  unfold RdO.bnd
  rcases r bs with e | ⟨a, rest⟩
  · trivial
  · exact hf a rest

theorem rdOBndO_keysQ (x : RdO L α) (f : α → RdO L β) (hx : ∀ bs, AllQ p (x bs)) (hf : ∀ a rest, AllQ p (f a rest))
    (bs : List UInt8) : AllQ p (RdO.bndO x f bs) := by
  unfold RdO.bndO
  refine allQ_bind (hx bs) fun r => ?_
  rcases r with e | ⟨a, rest⟩
  · trivial
  · exact hf a rest

theorem rdOBndOLift_keysQ (x : RdO L α) (r : α → Block.Rd β) (hx : ∀ bs, AllQ p (x bs)) (bs : List UInt8) :
    AllQ p (RdO.bndO x (fun a => RdO.lift (r a)) bs) :=
  rdOBndO_keysQ x (fun a => RdO.lift (r a)) hx (fun _ _ => trivial) bs

theorem rdRestoreOC_keysQ (clear : ℕ) (limit : Except String ℕ)
    (expOC : List UInt8 → OC (QB L) Dig (Except String (List UInt8))) (hE : ∀ w, AllQ p (expOC w))
    (bs : List UInt8) : AllQ p (rdRestoreOC clear limit expOC bs) := by
  unfold rdRestoreOC
  rcases limit with e | lim
  · trivial
  · exact rdOBnd_keysQ _ _ (fun c _ => rdOBnd_keysQ _ _ (fun n _ => rdOBnd_keysQ _ _
      (fun _ _ => rdOBnd_keysQ _ _ (fun w rest => bindRet_keysQ (hE w) _) _) _) _) bs

theorem rdMaskTowerOC_keysQ (g : Geom) (mLimit : Except String ℕ)
    (expOC : List UInt8 → OC (QB L) Dig (Except String (List UInt8))) (maxTower : ℕ) (hE : ∀ w, AllQ p (expOC w))
    (bs : List UInt8) : AllQ p (rdMaskTowerOC g mLimit expOC maxTower bs) := by
  unfold rdMaskTowerOC
  exact rdOBndOLift_keysQ _ _ (rdRestoreOC_keysQ _ _ _ hE) bs

theorem rdJBodyOC_keysQ (g : Geom) (total index : ℕ) (bindg start : Dig) (mLimit : Except String ℕ)
    (expOC : Dig → List UInt8 → OC (QB L) Dig (Except String (List UInt8))) (maxTower : ℕ)
    (hE : ∀ m w, AllQ p (expOC m w)) (bs : List UInt8) :
    AllQ p (rdJBodyOC g total index bindg start mLimit expOC maxTower bs) := by
  unfold rdJBodyOC
  exact rdOBnd_keysQ _ _ (fun _ _ => rdOBnd_keysQ _ _ (fun _ _ => rdOBnd_keysQ _ _ (fun _ _ => rdOBnd_keysQ _ _
    (fun m _ => rdOBnd_keysQ _ _ (fun _ rest => rdOBndOLift_keysQ _ _
      (rdMaskTowerOC_keysQ g mLimit (expOC m) maxTower (hE m)) rest) _) _) _) _) bs

theorem jDecodeOC_keysQ (g : Geom) (limit : Except String ℕ) (total index : ℕ) (bindg start : Dig)
    (mLimit : Except String ℕ) (expOC : Dig → List UInt8 → OC (QB L) Dig (Except String (List UInt8)))
    (maxTower : ℕ) (hE : ∀ m w, AllQ p (expOC m w)) (bytes : List UInt8) :
    AllQ p (jDecodeOC g limit total index bindg start mLimit expOC maxTower bytes) := by
  unfold jDecodeOC
  rcases limit with e | lim
  · trivial
  · by_cases hl : lim < bytes.length
    · simp only [hl, ↓reduceIte]
      trivial
    · simp only [hl, ↓reduceIte]
      exact bindRet_keysQ (rdJBodyOC_keysQ g total index bindg start mLimit expOC maxTower hE bytes) _

theorem decodeInstalledJBlockOC_keysQ (tag : MTag) (g : Geom) (rev2 : Bool) (k : Fin blocks) (binding start : Dig)
    (bytes : List UInt8) :
    AllQ (KQ (L := L) (TagK tag)) (decodeInstalledJBlockOC (L := L) tag g rev2 k binding start bytes) :=
  jDecodeOC_keysQ _ _ _ _ _ _ _ _ _ (fun m w => expandOC_keysQ tag _ m w) bytes

/-- **The installed block-frame decoder's queries are under `V.maskTag`'s keys.** -/
theorem decFrameOC_keysQ {PublicBlock : Type} (V : PublicInstance PublicBlock) (k : ℕ) (bytes : List UInt8)
    (binding start : Dig) : AllQ (KQ (L := L) (TagK V.maskTag)) (decFrameOC (L := L) V k bytes binding start) := by
  unfold decFrameOC
  split_ifs with hl hk
  · exact bindRet_keysQ (decodeInstalledJBlockOC_keysQ V.maskTag _ _ _ binding start bytes) _
  · trivial
  · trivial

theorem exB_keysQ (x : Except ε α) (f : α → OC (QB L) Dig (Except ε β)) (hf : ∀ a, AllQ p (f a)) :
    AllQ p (exB x f) := by
  rcases x with e | a
  · trivial
  · exact hf a

theorem exBO_keysQ (x : OC (QB L) Dig (Except ε α)) (f : α → OC (QB L) Dig (Except ε β)) (hx : AllQ p x)
    (hf : ∀ a, AllQ p (f a)) : AllQ p (exBO x f) :=
  allQ_bind hx fun r => exB_keysQ r f hf

theorem jDecOpensOC_keysQ
    (opOC : ℕ → List UInt8 → List UInt8 → OC (QB L) Dig (Except String (List UInt8 × List UInt8)))
    (hop : ∀ i k r, AllQ p (opOC i k r)) :
    ∀ (i : ℕ) (ks : List (List UInt8)) (raw : List UInt8), AllQ p (jDecOpensOC opOC i ks raw)
  | _, [], _ => trivial
  | i, k :: ks, raw => by
    unfold jDecOpensOC
    exact exBO_keysQ _ _ (hop i k raw) fun q =>
      exBO_keysQ _ _ (jDecOpensOC_keysQ opOC hop (i + 1) ks q.2) fun _ => trivial

theorem groupReadOC_keysQ (tag : MTag) (g : StageGeom) (i : ℕ) (key raw : List UInt8) :
    AllQ (KQ (L := L) (TagK tag)) (groupReadOC (L := L) tag g i key raw) := by
  unfold groupReadOC
  exact exB_keysQ _ _ fun d => exB_keysQ _ _ fun root =>
    rdRestoreOC_keysQ _ _ _ (fun w => expandOC_keysQ tag _ root w) raw

theorem decodeJointInOC_keysQ (g : StageGeom) (geomOk : Bool) (pfx limit segTrailer : ℕ)
    (opOC : ℕ → List UInt8 → List UInt8 → OC (QB L) Dig (Except String (List UInt8 × List UInt8)))
    (hop : ∀ i k r, AllQ p (opOC i k r)) (incoming binding start : Dig) (bytes : List UInt8) :
    AllQ p (decodeJointInOC g geomOk pfx limit segTrailer opOC incoming binding start bytes) := by
  unfold decodeJointInOC
  split_ifs
  · trivial
  · trivial
  · exact exB_keysQ _ _ fun _ => exB_keysQ _ _ fun _ => exB_keysQ _ _ fun _ => exB_keysQ _ _ fun _ =>
      exB_keysQ _ _ fun _ => exB_keysQ _ _ fun _ => exB_keysQ _ _ fun _ =>
      exBO_keysQ _ _ (jDecOpensOC_keysQ opOC hop 0 _ _) fun _ => trivial

/-- **The installed IN-C decoder's queries are under `V.maskTag`'s keys.** -/
theorem decInOC_keysQ {PublicBlock : Type} (V : PublicInstance PublicBlock) (bytes : List UInt8)
    (binding start : Dig) : AllQ (KQ (L := L) (TagK V.maskTag)) (decInOC (L := L) V bytes binding start) :=
  bindRet_keysQ (decodeJointInOC_keysQ _ _ _ _ _ _ (groupReadOC_keysQ V.maskTag _) _ _ _ bytes) _

/-- **The shaped IN-C decoder asks only what its opening reader asks.** -/
theorem jDecInOC_keysQ (Vi : IncV) (pt : ZK60.ProtocolClassify.RtPart) (Gs : StageGeom) (geomOk : Bool)
    (pfx limit segTrailer : ℕ)
    (opOC : ℕ → List UInt8 → List UInt8 → OC (QB L) Dig (Except String (List UInt8 × List UInt8)))
    (hop : ∀ i k r, AllQ p (opOC i k r)) (incoming : Dig) (bytes : List UInt8) (binding start : Dig) :
    AllQ p (jDecInOC Vi pt Gs geomOk pfx limit segTrailer opOC incoming bytes binding start) :=
  bindRet_keysQ (decodeJointInOC_keysQ _ _ _ _ _ opOC hop _ _ _ bytes) _

theorem expandOutOC_keysQ (tag : MTag) (g : StageGeom) (i : ℕ) (key compact : List UInt8) :
    AllQ (KQ (L := L) (TagK tag)) (expandOutOC (L := L) tag g i key compact) := by
  unfold expandOutOC
  exact exB_keysQ _ _ fun d => exB_keysQ _ _ fun root => expandOC_keysQ tag d root compact

theorem jOutRetainedReadOC_keysQ (g : StageGeom)
    (expOC : ℕ → List UInt8 → List UInt8 → OC (QB L) Dig (Except String (List UInt8)))
    (hE : ∀ i k w, AllQ p (expOC i k w)) (i : ℕ) (key raw : List UInt8) :
    AllQ p (jOutRetainedReadOC g expOC i key raw) := by
  rcases i with _ | _ | _ | i
  · exact rdRestoreOC_keysQ _ _ _ (hE 0 key) raw
  · exact rdRestoreOC_keysQ _ _ _ (hE 1 key) raw
  · exact rdRestoreOC_keysQ _ _ _ (hE 2 key) raw
  · trivial

theorem decodeJOutEndpointOC_keysQ {Proof : Type} (g : StageGeom) (geomOk : Bool)
    (pfx limit jointSize segTrailer : ℕ)
    (opOC : ℕ → List UInt8 → List UInt8 → OC (QB L) Dig (Except String (List UInt8 × List UInt8)))
    (hop : ∀ i k r, AllQ p (opOC i k r)) (proofDec : List UInt8 → Except String Proof)
    (binding start : Dig) (bytes : List UInt8) :
    AllQ p (decodeJOutEndpointOC g geomOk pfx limit jointSize segTrailer opOC proofDec binding start bytes) := by
  unfold decodeJOutEndpointOC
  split_ifs
  · trivial
  · trivial
  · exact exB_keysQ _ _ fun _ => exB_keysQ _ _ fun _ => exB_keysQ _ _ fun _ => exB_keysQ _ _ fun _ =>
      exB_keysQ _ _ fun _ => exBO_keysQ _ _ (jDecOpensOC_keysQ opOC hop 0 _ _) fun _ => trivial

/-- **The installed OUT-C decoder's queries are under `V.maskTag`'s keys.** -/
theorem decOutOC_keysQ {PublicBlock : Type} (V : PublicInstance PublicBlock) (bytes : List UInt8)
    (binding start : Dig) : AllQ (KQ (L := L) (TagK V.maskTag)) (decOutOC (L := L) V bytes binding start) :=
  bindRet_keysQ (decodeJOutEndpointOC_keysQ _ _ _ _ _ _ _
    (jOutRetainedReadOC_keysQ _ _ (fun i k w => expandOutOC_keysQ V.maskTag _ i k w)) _ _ _ bytes) _

theorem jcHOC_keysQ (K : Option Dig → Prop) (q : HIn) (hq : K q.key) : AllQ (KQ (L := L) K) (jcHOC (L := L) q) := by
  unfold jcHOC
  split
  · exact ⟨hq, fun _ => trivial⟩
  · trivial

theorem jcFoldPathOC_keysQ (K : Option Dig → Prop) (tag : MTag) (hK : K tag.node) :
    ∀ (cur : Dig) (idx : ℕ) (path : List Dig), AllQ (KQ (L := L) K) (jcFoldPathOC (L := L) tag cur idx path)
  | _, _, [] => trivial
  | cur, idx, sib :: rest => by
    unfold jcFoldPathOC
    refine allQ_bind (jcHOC_keysQ K _ ?_) fun d => jcFoldPathOC_keysQ K tag hK d (idx >>> 1) rest
    split <;> exact hK

/-- **The terminal's Merkle check asks only at the role's tag keys.** -/
theorem jcAuthOC_keysQ (tags : Role → MTag) (s : Shp) (root : Dig) (pos : ℕ) (c : Col) :
    AllQ (KQ (L := L) (RoleK tags)) (jcAuthOC (L := L) tags s root pos c) := by
  unfold jcAuthOC
  split_ifs
  · exact allQ_bind (jcHOC_keysQ _ _ ⟨s.role, Or.inl rfl⟩) fun _ =>
      allQ_bind (jcHOC_keysQ _ _ ⟨s.role, Or.inr (Or.inl rfl)⟩) fun _ =>
        allQ_bind (jcFoldPathOC_keysQ _ _ ⟨s.role, Or.inr (Or.inr rfl)⟩ _ _ _) fun _ => trivial
  · trivial
  · trivial

end OCs

/-! ## 4. Under key separation: no query key in `Ks`, so no counted position on J's forest -/

section Sep

variable {L : ℕ} {α : Type} {Ks : Option Dig → Prop}

/-- **Under `KeySep` of the tag from every key of `Ks`, a computation asking only at the tag's keys asks no key of
`Ks`.** -/
theorem allQ_notKs_tag {tag : MTag} (hsep : ∀ k, Ks k → KeySep tag k) {x : OC (QB L) Dig α}
    (hx : AllQ (KQ (L := L) (TagK tag)) x) : AllQ (fun z : QB L => ¬ Ks z.1) x :=
  allQ_mono (fun z hz hK => by
    rcases hz with h | h | h
    · exact (hsep _ hK).col_ne_key h.symm
    · exact (hsep _ hK).leaf_ne_key h.symm
    · exact (hsep _ hK).node_ne_key h.symm) hx

/-- **The same for the roles' tags.** -/
theorem allQ_notKs_role {tags : Role → MTag} (hsep : ∀ r k, Ks k → KeySep (tags r) k) {x : OC (QB L) Dig α}
    (hx : AllQ (KQ (L := L) (RoleK tags)) x) : AllQ (fun z : QB L => ¬ Ks z.1) x :=
  allQ_mono (fun z hz hK => by
    obtain ⟨r, h | h | h⟩ := hz
    · exact (hsep r _ hK).col_ne_key h.symm
    · exact (hsep r _ hK).leaf_ne_key h.symm
    · exact (hsep r _ hK).node_ne_key h.symm) hx

variable [DecidablePred Ks] {R : List UInt8 → Bool} {ι : Type} {st : ι → QB L} {hinj : Function.Injective st}
  {hst : ∀ c, decodeLink (st c).2.1 = none}

/-- **A computation asking no key of `Ks` meets `PosOK` on J's forest with no counted position**, after any log
prefix and for any replay chains. -/
theorem posOK_allQ (S : ZK60.Sound.Steps (ItF R Ks L)) (H : QB L → Dig) (rep : List (ι × List (ItF R Ks L)))
    (P : List (QB L × Dig)) {x : OC (QB L) Dig α} (hx : AllQ (fun z : QB L => ¬ Ks z.1) x) :
    PosOK (forestJ R Ks L st hinj hst) S H rep ∅ P (x.runLog H).2 :=
  posOK_keys S H rep P _ (fun e he => allQ_log H hx e he)

end Sep

/-! ## Non-vacuity -/

section NonVac

/-- Three distinct keys, none of them `none`. -/
def fxTagK : MTag :=
  ⟨some (List.Vector.replicate 32 1), some (List.Vector.replicate 32 2), some (List.Vector.replicate 32 3)⟩

/-- **`KeySep` instantiated**: `fxTagK` is key-separated from the transcript key `none`. -/
theorem fxTagK_sep : ∀ k : Option Dig, k = none → KeySep fxTagK k := by
  rintro k rfl
  exact ⟨by decide, by decide, by decide, Option.some_ne_none _, Option.some_ne_none _, Option.some_ne_none _⟩

/-- **The expansion's log under `fxTagK` meets `PosOK` on `fxForest` with no counted position**, at every oracle and
input. -/
theorem fxKeys_ok (H : QB 64 → Dig) (D : Columns) (root : Dig) (wire : List UInt8) :
    PosOK fxForest (ZK60.Lib.oneSteps _) H [] ∅ [] ((expandOC (L := 64) fxTagK D root wire).runLog H).2 :=
  posOK_allQ (R := fun _ => false) (Ks := (· = none)) (ZK60.Lib.oneSteps _) H [] []
    (allQ_notKs_tag fxTagK_sep (expandOC_keysQ fxTagK D root wire))

/-- **Failure fixture**: the transcript-key query `fxQ none` is not under `fxTagK`'s keys. -/
theorem fxKeys_fail : ¬ AllQ (KQ (L := 64) (TagK fxTagK)) (OC.ask (fxQ none) OC.ret : OC (QB 64) Dig Dig) := by
  rintro ⟨h, -⟩
  rcases h with h | h | h <;> exact Option.some_ne_none _ h.symm

/-- **Failure fixture**: the legacy tag (every key `none`) is not key-separated from the key `none`. -/
theorem fxLegacy_nosep : ¬ KeySep MTag.legacy none := fun h => h.col_ne_key rfl

/-- The component's non-vacuity (gate convention): at every oracle the expansion's log under `fxTagK` meets `PosOK`
with no counted position; a transcript-key query fails `AllQ`; the legacy tag fails `KeySep`. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := QB 64 → Dig
  premises _ := True
  honestAccepts H := (∀ D root wire,
      PosOK fxForest (ZK60.Lib.oneSteps _) H [] ∅ [] ((expandOC (L := 64) fxTagK D root wire).runLog H).2)
    ∧ ¬ AllQ (KQ (L := 64) (TagK fxTagK)) (OC.ask (fxQ none) OC.ret : OC (QB 64) Dig Dig)
    ∧ ¬ KeySep MTag.legacy none

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨fun _ => zeroDig, trivial, fun D root wire => fxKeys_ok _ D root wire, fxKeys_fail, fxLegacy_nosep⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.KeysQ
