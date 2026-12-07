/-
Honest completeness of the B6b tower, part 11: J's tower wire round trip.

The honest J prover encodes its rungs (`ProverTower.encodeJointTower`) and re-runs the full verifier `jointVerifyX`,
which first decodes them (`decodeJoint`). Here the decoders read back what the encoders wrote, on every rung the
verifier's own checks accept: the opened columns authenticate (position in the domain, word count, path depth,
canonical words), the fold has the shape's round count with canonical messages, BASE's responses have the shape's
lengths and are canonical. So the round trip needs no fact beyond the rungs' acceptance.

* `rdTake_app`, `rdDig_app`, `rdU64_le64`, `rdWord_enc`, `rdExt_enc`, `rdManyO_enc`, `rdIndex_enc`: the readers on their
  encodings;
* `WColOk`, `LaterOk`, `BaseOk`; `rdBody_enc`, `rdFold_enc`, `rdLater_enc`, `rdBase_enc`, `rdTail_enc`;
* `encLater_length`, `encBase_length`; **`decodeJoint_encode`**;
* `colOk_of_auth`, `foldRounds_canon`, `challengeIndices_length`, **`laterOk_of_replay`**, **`baseOk_of_verifyBase`**,
  **`laterOk_of_firstJoint`**: the shapes the decoders need, from the rungs' acceptance.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.ProverTower
import ZK60Formal.Lib.SegmentRun.JHonest.TowerTotal
import ZK60Formal.B6bFirstExecSpec

set_option autoImplicit false

namespace ZK60.Lib.SegmentRun.JHonest.TowerWire

open ZK60 ZK60.Exec ZK60.B6b.TowerExec
open ZK60.Lib.SegmentRun.JHonest.ProverTower (encodeSuffix encodeJointTower)
open private encBody encFold encLater encBase from ZK60Formal.Lib.SegmentRun.JHonest.ProverTower

/-! ## 1. The readers on their encodings -/

theorem rdTake_app (x r : List UInt8) : rdTake x.length (x ++ r) = some (x, r) := by
  unfold rdTake
  rw [if_pos (by simp)]
  simp

theorem rdDig_app (d : Dig) (r : List UInt8) : rdDig (d.toList ++ r) = some (d, r) := by
  have h := rdTake_app d.toList r
  rw [d.toList_length] at h
  unfold rdDig
  rw [h]
  simp [digOf?_toList]

theorem rdU64_le64 (v : UInt64) (r : List UInt8) : rdU64 (le64 v ++ r) = some (v.toNat, r) := by
  have h := rdTake_app (le64 v) r
  rw [le64_length] at h
  unfold rdU64
  rw [h]
  simp [leNat_le64]

theorem rdWord_enc (x : Fp) (hx : x.v.toNat < P64.toNat) (r : List UInt8) : rdWord (x.toBytes ++ r) = some (x, r) := by
  unfold rdWord Fp.toBytes
  rw [rdU64_le64]
  dsimp only
  rw [if_pos hx]
  cases x
  simp

theorem rdExt_enc (x : Fp2) (hx : canon x = true) (r : List UInt8) : rdExt (x.toBytes ++ r) = some (x, r) := by
  simp only [canon, Bool.and_eq_true, decide_eq_true_eq] at hx
  unfold rdExt Fp2.toBytes
  rw [List.append_assoc, rdWord_enc _ hx.1]
  dsimp only
  rw [rdWord_enc _ hx.2]
  rfl

theorem rdManyO_enc {α : Type} (rd : Rd α) (enc : α → List UInt8) (P : α → Prop)
    (hrd : ∀ x, P x → ∀ r, rd (enc x ++ r) = some (x, r)) :
    ∀ (xs : List α), (∀ x ∈ xs, P x) → ∀ r, rdMany rd xs.length (xs.flatMap enc ++ r) = some (xs, r)
  | [], _, r => rfl
  | x :: xs, h, r => by
    rw [List.length_cons, List.flatMap_cons, List.append_assoc, rdMany, hrd x (h x List.mem_cons_self)]
    dsimp only
    rw [rdManyO_enc rd enc P hrd xs (fun y hy => h y (List.mem_cons_of_mem _ hy)) r]
    rfl

theorem rdIndex_enc (g : Cols) (pos : ℕ) (hp : pos < 2 ^ g.depth) (hd : g.depth ≤ 64) (r : List UInt8) :
    rdIndex g (le64 (UInt64.ofNat pos) ++ r) = some (pos, r) := by
  have h64 : pos < 2 ^ 64 := lt_of_lt_of_le hp (Nat.pow_le_pow_right (by norm_num) hd)
  unfold rdIndex
  rw [rdU64_le64, UInt64.toNat_ofNat', Nat.mod_eq_of_lt h64]
  dsimp only
  rw [if_pos hp]

/-! ## 2. The rungs on their encodings -/

/-- A column the body reader reads back: the shape's word count and path depth, canonical words. -/
def WColOk (g : Cols) (c : Col) : Prop :=
  c.words.length = g.rows ∧ c.path.length = g.depth ∧ ∀ w ∈ c.words, w.v.toNat < P64.toNat

theorem rdBody_enc (g : Cols) (c : Col) (h : WColOk g c) (r : List UInt8) : rdBody g (encBody c ++ r) = some (c, r) := by
  obtain ⟨h1, h2, h3⟩ := h
  unfold rdBody encBody
  rw [List.append_assoc, List.append_assoc, ← h1,
    rdManyO_enc rdWord Fp.toBytes (fun w => w.v.toNat < P64.toNat) (fun x hx r => rdWord_enc x hx r) c.words h3]
  dsimp only
  rw [rdDig_app]
  dsimp only
  rw [← h2, rdManyO_enc rdDig (fun d : Dig => d.toList) (fun _ => True) (fun d _ r => rdDig_app d r) c.path
    (fun _ _ => trivial)]
  rfl

theorem rdFold_enc (p : FoldP) (hm : canon p.maskSum = true)
    (hr : ∀ m ∈ p.rounds, canon m.1 = true ∧ canon m.2 = true) (r : List UInt8) :
    rdFold p.rounds.length (encFold p ++ r) = some (p, r) := by
  unfold rdFold encFold
  rw [List.append_assoc, rdExt_enc _ hm]
  dsimp only
  rw [rdManyO_enc _ (fun m : Fp2 × Fp2 => m.1.toBytes ++ m.2.toBytes) (fun m => canon m.1 = true ∧ canon m.2 = true)
    ?_ p.rounds hr r]
  · rfl
  · rintro ⟨a, b⟩ ⟨ha, hb⟩ r'
    dsimp only
    rw [List.append_assoc, rdExt_enc a ha]
    dsimp only
    rw [rdExt_enc b hb]
    rfl

/-- A later rung the later reader reads back. -/
def LaterOk (g : Cols) (rounds : ℕ) (p : LaterP) : Prop :=
  p.fold.rounds.length = rounds ∧ canon p.fold.maskSum = true ∧
    (∀ m ∈ p.fold.rounds, canon m.1 = true ∧ canon m.2 = true) ∧ p.cols.length = g.count ∧
    ∀ o ∈ p.cols, o.pos < 2 ^ g.depth ∧ WColOk g o.col

theorem rdLater_enc (g : Cols) (hd : g.depth ≤ 64) (rounds : ℕ) (p : LaterP) (h : LaterOk g rounds p)
    (r : List UInt8) : rdLater g rounds (encLater p ++ r) = some (p, r) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hop : ∀ o : Opened, (o.pos < 2 ^ g.depth ∧ WColOk g o.col) → ∀ r,
      rdOpened g ((fun c : Opened => le64 (UInt64.ofNat c.pos) ++ encBody c.col) o ++ r) = some (o, r) := by
    rintro ⟨q, c⟩ ⟨hq, hc⟩ r
    unfold rdOpened
    dsimp only
    rw [List.append_assoc, rdIndex_enc g q hq hd]
    dsimp only
    rw [rdBody_enc g c hc]
    rfl
  unfold rdLater encLater
  rw [List.append_assoc, List.append_assoc, rdDig_app]
  dsimp only
  rw [← h1, rdFold_enc p.fold h2 h3]
  dsimp only
  rw [← h4, rdManyO_enc (rdOpened g) (fun c : Opened => le64 (UInt64.ofNat c.pos) ++ encBody c.col)
    (fun o => o.pos < 2 ^ g.depth ∧ WColOk g o.col) hop p.cols h5]
  rfl

/-- A BASE rung the BASE reader reads back. -/
def BaseOk (g : Cols) (mw pw : ℕ) (p : BaseP) : Prop :=
  canon p.maskTarget = true ∧ p.msg.length = mw ∧ p.pads.length = pw ∧ (∀ x ∈ p.msg ++ p.pads, canon x = true) ∧
    p.cols.length = g.count ∧ ∀ c ∈ p.cols, c.pos < 2 ^ g.depth ∧ WColOk g c.data ∧ WColOk g c.mask

theorem rdBase_enc (g : Cols) (hd : g.depth ≤ 64) (mw pw : ℕ) (p : BaseP) (h : BaseOk g mw pw p)
    (r : List UInt8) : rdBase g mw pw (encBase p ++ r) = some (p, r) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have hcol : ∀ c : BaseCol, (c.pos < 2 ^ g.depth ∧ WColOk g c.data ∧ WColOk g c.mask) → ∀ r,
      rdBaseCol g ((fun c : BaseCol => le64 (UInt64.ofNat c.pos) ++ encBody c.data ++ encBody c.mask) c ++ r) =
        some (c, r) := by
    rintro ⟨q, d, m⟩ ⟨hq, hdc, hmc⟩ r
    unfold rdBaseCol
    dsimp only
    rw [List.append_assoc, List.append_assoc, rdIndex_enc g q hq hd]
    dsimp only
    rw [rdBody_enc g d hdc]
    dsimp only
    rw [rdBody_enc g m hmc]
    rfl
  have hm : ∀ x ∈ p.msg, canon x = true := fun x hx => h4 x (List.mem_append_left _ hx)
  have hp : ∀ x ∈ p.pads, canon x = true := fun x hx => h4 x (List.mem_append_right _ hx)
  unfold rdBase encBase
  rw [List.append_assoc, List.append_assoc, List.append_assoc, rdDig_app]
  dsimp only
  rw [rdExt_enc _ h1]
  dsimp only
  rw [List.flatMap_append, List.append_assoc, ← h2,
    rdManyO_enc rdExt Fp2.toBytes (fun x => canon x = true) (fun x hx r => rdExt_enc x hx r) p.msg hm]
  dsimp only
  rw [← h3, rdManyO_enc rdExt Fp2.toBytes (fun x => canon x = true) (fun x hx r => rdExt_enc x hx r) p.pads hp]
  dsimp only
  rw [← h5, rdManyO_enc (rdBaseCol g) (fun c : BaseCol => le64 (UInt64.ofNat c.pos) ++ encBody c.data ++ encBody c.mask)
    (fun c => c.pos < 2 ^ g.depth ∧ WColOk g c.data ∧ WColOk g c.mask) hcol p.cols h6]
  rfl

/-- The suffix the tail reader reads back. -/
def TailOk (G : LaterGeo) (t : LaterTail) : Prop :=
  LaterOk G.w2.cols G.w2.rowVars t.second ∧ LaterOk G.w3.cols G.w3.rowVars t.third ∧
    BaseOk G.w4.cols G.w4.width G.w4.pads t.base

theorem rdTail_enc (G : LaterGeo) (hd : G.w2.codeLog ≤ 64 ∧ G.w3.codeLog ≤ 64 ∧ G.w4.codeLog ≤ 64) (t : LaterTail)
    (h : TailOk G t) (r : List UInt8) : rdTail G (encodeSuffix t ++ r) = some (t, r) := by
  obtain ⟨h1, h2, h3⟩ := h
  unfold rdTail encodeSuffix
  rw [List.append_assoc, List.append_assoc, rdLater_enc G.w2.cols hd.1 _ _ h1]
  dsimp only
  rw [rdLater_enc G.w3.cols hd.2.1 _ _ h2]
  dsimp only
  rw [rdBase_enc G.w4.cols hd.2.2 _ _ _ h3]
  rfl

/-! ## 3. Lengths and the whole wire -/

theorem length_flatMap_constW {α : Type} (f : α → List UInt8) (L : ℕ) :
    ∀ xs : List α, (∀ x ∈ xs, (f x).length = L) → (xs.flatMap f).length = xs.length * L
  | [], _ => by simp
  | x :: xs, h => by
    rw [List.flatMap_cons, List.length_append, h x List.mem_cons_self,
      length_flatMap_constW f L xs (fun y hy => h y (List.mem_cons_of_mem _ hy)), List.length_cons]
    ring

theorem fp_bytes_len (x : Fp) : x.toBytes.length = 8 := le64_length _

theorem fp2_bytes_len (x : Fp2) : x.toBytes.length = 16 := by
  unfold Fp2.toBytes
  rw [List.length_append, fp_bytes_len, fp_bytes_len]

theorem encBody_length (g : Cols) (c : Col) (h : WColOk g c) : (encBody c).length = 8 * g.rows + 32 + 32 * g.depth := by
  obtain ⟨h1, h2, -⟩ := h
  unfold encBody
  rw [List.length_append, List.length_append, length_flatMap_constW _ 8 c.words (fun x _ => fp_bytes_len x),
    length_flatMap_constW _ 32 c.path (fun d _ => d.toList_length), List.Vector.toList_length, h1, h2]
  ring

theorem encLater_length (g : Cols) (rounds : ℕ) (p : LaterP) (h : LaterOk g rounds p) :
    (encLater p).length = 32 + (16 + 32 * rounds) + g.count * (8 + (8 * g.rows + 32 + 32 * g.depth)) := by
  obtain ⟨h1, -, -, h4, h5⟩ := h
  unfold encLater encFold
  rw [List.length_append, List.length_append, List.length_append, List.Vector.toList_length, fp2_bytes_len,
    length_flatMap_constW _ 32 p.fold.rounds (fun m _ => by
      obtain ⟨a, b⟩ := m
      show (a.toBytes ++ b.toBytes).length = 32
      rw [List.length_append, fp2_bytes_len, fp2_bytes_len]),
    length_flatMap_constW _ (8 + (8 * g.rows + 32 + 32 * g.depth)) p.cols (fun o ho => by
      rw [List.length_append, le64_length, encBody_length g o.col (h5 o ho).2]), h1, h4]
  ring

theorem encBase_length (g : Cols) (mw pw : ℕ) (p : BaseP) (h : BaseOk g mw pw p) :
    (encBase p).length = 32 + 16 + 16 * (mw + pw) + g.count * (8 + 2 * (8 * g.rows + 32 + 32 * g.depth)) := by
  obtain ⟨-, h2, h3, -, h5, h6⟩ := h
  unfold encBase
  rw [List.length_append, List.length_append, List.length_append, List.Vector.toList_length, fp2_bytes_len,
    length_flatMap_constW _ 16 (p.msg ++ p.pads) (fun x _ => fp2_bytes_len x), List.length_append, h2, h3,
    length_flatMap_constW _ (8 + 2 * (8 * g.rows + 32 + 32 * g.depth)) p.cols (fun c hc => by
      rw [List.length_append, List.length_append, le64_length, encBody_length g c.data (h6 c hc).2.1,
        encBody_length g c.mask (h6 c hc).2.2]
      ring), h5]
  ring

theorem jointMagic_length : jointMagic.length = 8 := by decide +kernel

/-- **J's wire round trip**: on a first rung and a suffix the readers read back, `decodeJoint` returns them from
`encodeJointTower`. -/
theorem decodeJoint_encode (J : JointGeo)
    (hd : J.src.codeLog ≤ 64 ∧ J.later.w2.codeLog ≤ 64 ∧ J.later.w3.codeLog ≤ 64 ∧ J.later.w4.codeLog ≤ 64)
    (first : LaterP) (tail : LaterTail) (hf : LaterOk J.src.cols J.src.rowVars first) (ht : TailOk J.later tail) :
    decodeJoint J (encodeJointTower first tail) = some (first, tail) := by
  have hlen : (encodeJointTower first tail).length = jointWireLen J := by
    obtain ⟨h1, h2, h3⟩ := ht
    unfold encodeJointTower encodeSuffix jointWireLen
    rw [List.length_append, List.length_append, List.length_append, List.length_append, jointMagic_length,
      encLater_length _ _ _ hf, encLater_length _ _ _ h1, encLater_length _ _ _ h2, encBase_length _ _ _ _ h3]
    simp only [Shp.cols, Shp.maskWords]
    ring
  unfold decodeJoint
  rw [if_pos hlen]
  have hm := rdTake_app jointMagic (encLater first ++ encodeSuffix tail)
  rw [jointMagic_length] at hm
  unfold encodeJointTower
  rw [List.append_assoc, hm]
  dsimp only
  rw [if_pos rfl, rdLater_enc _ hd.1 _ _ hf]
  dsimp only
  rw [← List.append_nil (encodeSuffix tail), rdTail_enc J.later hd.2 tail ht []]

/-! ## 4. The shapes from the rungs' acceptance -/

theorem colOk_of_auth (H : HIn → Dig) (tags : Role → MTag) (s : Shp) (root : Dig) (q : ℕ) (c : Col)
    (h : authenticate H tags s root q c = true) : q < 2 ^ s.codeLog ∧ WColOk s.cols c := by
  unfold authenticate at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, -⟩ := h
  exact ⟨h1, h2, h3, h4⟩

theorem foldRounds_canon (H : HIn → Dig) :
    ∀ (ms : List (Fp2 × Fp2)) (pt : List Fp2) (T : Fp2) (t : Tr) (c : List Fp2) (r : List Fp2 × Fp2 × Tr × List Fp2),
      foldRounds H ms pt T t c = some r → ∀ m ∈ ms, canon m.1 = true ∧ canon m.2 = true
  | [], _, _, _, _, _, _ => fun _ h => by cases h
  | m :: ms, pt, T, t, c, r, h => by
    unfold foldRounds at h
    rcases ha : advance H m T t with _ | ⟨x, T1, t1⟩
    · rw [ha] at h
      cases h
    rw [ha] at h
    have hm : canon m.1 = true ∧ canon m.2 = true := by
      unfold advance at ha
      by_contra hn
      rw [if_neg (by simpa [Bool.and_eq_true] using hn)] at ha
      cases ha
    intro m' hm'
    rcases List.mem_cons.mp hm' with rfl | hm'
    · exact hm
    · exact foldRounds_canon H ms _ _ _ _ r h m' hm'

theorem challengeIndices_length (H : HIn → Dig) (t : Tr) (n k : ℕ) (pos : List ℕ) (t' : Tr)
    (h : t.challengeIndices H n (2 ^ k) = some (pos, t')) : pos.length = n := by
  obtain ⟨pos', t'', h', hl, -⟩ := ZK60.Lib.SegmentRun.JHonest.TowerTotal.challengeIndices_pow2_total H t n k
  rw [h] at h'
  cases h'
  exact hl

theorem exists_mem_zip_right {α β : Type} (l : List α) (m : List β) (hl : l.length = m.length) (b : β)
    (hb : b ∈ m) : ∃ a, (a, b) ∈ List.zip l m := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
  refine ⟨l[i]'(by omega), ?_⟩
  have hz : i < (List.zip l m).length := by simp [hl, hi]
  have := List.getElem_mem hz
  rw [List.getElem_zip] at this
  exact this

/-- **An accepted later rung is read back.** -/
theorem laterOk_of_replay (H : HIn → Dig) (tags : Role → MTag) (nttLog : ℕ) (T : Trans) (root : Dig) (b : Batch)
    (p : LaterP) (b' : Batch) (h : replay H tags nttLog T root b p = some b') :
    LaterOk T.src.cols T.src.rowVars p := by
  obtain ⟨h1, -, h3, eps, t1, -, -, point, ptarget, t2, coeff, hfr, pos, t3, hidx, hpl, gens, hlc, -⟩ :=
    (replay_eq_some_iff H tags nttLog T root b p b').mp h
  have hposl := challengeIndices_length H _ _ _ _ _ hidx
  have hall : ∀ x ∈ List.zip pos p.cols, x.1 = x.2.pos ∧ authenticate H tags T.src root x.1 x.2.col = true := by
    intro x hx
    obtain ⟨y, hy⟩ := (mapM_option_isSome _ _).mp ⟨gens, hlc⟩ x hx
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, guard_some_iff, exists_const] at hy
    exact ⟨hy.1, hy.2.1⟩
  refine ⟨h1, h3, foldRounds_canon H _ _ _ _ _ _ hfr, by rw [← hpl, hposl]; rfl, fun o ho => ?_⟩
  obtain ⟨q, hq⟩ := exists_mem_zip_right pos p.cols hpl o ho
  obtain ⟨hqo, ha⟩ := hall _ hq
  dsimp only at hqo ha
  rw [hqo] at ha
  exact colOk_of_auth H tags T.src root o.pos o.col ha

/-- **An accepted J first rung is read back.** -/
theorem laterOk_of_firstJoint (H : HIn → Dig) (tags : Role → MTag) (C : JointCfg) (sites : List SiteJ) (child : Tr)
    (ws : List Fp2) (root : Dig) (fr : LaterP) (b2 : Batch) (h : firstJoint H tags C sites child ws root fr = some b2) :
    LaterOk C.geo.src.cols C.geo.src.rowVars fr := by
  obtain ⟨-, tgt, ts, -, h1, h3, eps, t1, -, point, ptarget, t2, c', hfr, pos, t3, hidx, hpl, gens, hsc, -⟩ :=
    (firstJoint_eq_some_iff H tags C sites child ws root fr b2).mp h
  have hposl := challengeIndices_length H _ _ _ _ _ hidx
  have hall : ∀ x ∈ List.zip pos fr.cols, x.1 = x.2.pos ∧ authenticate H tags C.geo.src root x.1 x.2.col = true := by
    intro x hx
    obtain ⟨y, hy⟩ := (mapM_option_isSome _ _).mp ⟨gens, hsc⟩ x hx
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, guard_some_iff, exists_const] at hy
    exact ⟨hy.1, hy.2.1⟩
  refine ⟨h1, h3, foldRounds_canon H _ _ _ _ _ _ hfr, by rw [← hpl, hposl]; rfl, fun o ho => ?_⟩
  obtain ⟨q, hq⟩ := exists_mem_zip_right pos fr.cols hpl o ho
  obtain ⟨hqo, ha⟩ := hall _ hq
  dsimp only at hqo ha
  rw [hqo] at ha
  exact colOk_of_auth H tags C.geo.src root o.pos o.col ha

/-- **An accepted BASE rung is read back.** -/
theorem baseOk_of_verifyBase (H : HIn → Dig) (tags : Role → MTag) (s : Shp) (root : Dig) (b : Batch) (p : BaseP)
    (t : Tr) (h : verifyBase H tags s root b p = some t) (hrole : s.role = .w4) :
    BaseOk s.cols s.width s.pads p := by
  obtain ⟨-, h1, lam, t1, pos, -, ⟨h2, h3⟩, h4, hidx, hpl, -, hall⟩ :=
    (verifyBase_eq_some_iff H tags s root b p t).mp h
  have hposl := challengeIndices_length H _ _ _ _ _ hidx
  have hlanes : (s.withRole .baseMask).cols = s.cols := by
    simp [Shp.cols, Shp.withRole, Shp.lanes, hrole]
  refine ⟨h1, h2, h3, List.all_eq_true.mp h4, by rw [← hpl, hposl]; rfl, fun c hc => ?_⟩
  obtain ⟨q, hq⟩ := exists_mem_zip_right pos p.cols hpl c hc
  obtain ⟨⟨hqc, had, ham⟩, -⟩ := hall _ hq
  dsimp only at hqc had ham
  rw [hqc] at had ham
  obtain ⟨hp, hd⟩ := colOk_of_auth H tags s root c.pos c.data had
  obtain ⟨-, hm⟩ := colOk_of_auth H tags (s.withRole .baseMask) p.maskRoot c.pos c.mask ham
  rw [hlanes] at hm
  exact ⟨hp, hd, hm⟩

/-! ## 5. Non-vacuity: a word and a digest read back -/

theorem rdWord_fixture : rdWord ((Fp.new 5).toBytes ++ [1]) = some (Fp.new 5, [1]) := by decide

/-- Non-vacuity: a canonical word followed by one byte reads back; failure control: a buffer one byte short of a
word is refused. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := List UInt8
  premises b := b = (Fp.new 5).toBytes ++ [1]
  honestAccepts b := rdWord b = some (Fp.new 5, [1]) ∧ rdWord (b.take 7) = none

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨_, rfl, rdWord_fixture, by decide⟩

end ZK60.Lib.SegmentRun.JHonest.TowerWire
