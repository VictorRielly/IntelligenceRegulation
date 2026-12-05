/-
D102 step 7, J7 closure: **`TermPos.TailPos` discharged at J's first rung** (the tower chain's own `PosOK`). The tower
chain starts its own fresh root (the first-opening transcript under `K_open`); the first-rung replay, then W2's and
W3's replays and BASE continue that one transcript (each rung starts from the previous rung's batch transcript
`b.tr`), with the Merkle authentications (tag keys) interleaved. Here, on the key-filtered replay algebra of
`TailKs`:

* generic: `repPK_stop`, `repPK_nil`, `repPK_map`, `repPK_key`, `repP_key`, `repPK_ops`, `repPK_oguard` (a guard),
  `repPK_obind` / `repPK_obindK` (an optional bind), `repPK_bindP` / `repPK_obindP` (a transcript-only leaf under a
  key of `Ks`, its output transcript again under a key of `Ks`), `repPK_skipO` (an optional step asking outside `Ks`),
  `repPK_obindRet`; **`askOps`** (the asked prefix of the operations: `askN` by choice when an explanation exists) and
  **`posOK_ask`** (`PosOK` with no counted position from a listed chain whose next items are the ASKED operations'
  items: the listing that `ChgJ`'s `hrep` admits on refused runs too);
* the transcript components as `SrcSkip.RepP`: `repP_chFp2`, `repP_adv` / **`repP_fold`** (`foldOps`), `idxSq`,
  `repP_idxLoop`, **`repP_chIdx`** (`idxOps`), `repP_drawStep`, `repP_drawFold`, **`repP_draws`** (`drawsOps`);
* the column loops ask only at the roles' tag keys: `jcOldColsOC_keysQ`, `jcLaterColsOC_keysQ`, `jcBaseColsOC_keysQ`;
* the rungs as `RepPK` from their transcripts, operations as functions of the oracle's answers along the path:
  **`repPK_base`** (`bsOps`), **`repPK_replay`** (`lrOps`), **`repPK_chain`** (`lcOps`), **`repPK_first`**
  (`fbOps`, the first-rung replay after its fresh start `jcFirstBodyOC`), **`repPK_tower`** (`towerOps`);
* `jcFirstReplayOC_cases` (the first replay refuses with no query, or starts the fresh first-opening transcript and
  continues as `jcFirstBodyOC`), and **`tailPos_first`**: `TailPos` at `BridgeH.First.jcFirstOC` (any expansion),
  from `Ks (some K_open)`, `KeySep` of every role's tag from `Ks`, the first-opening root `cT` and the listing of the
  ASKED tower operations on a chain of `cT`.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): on `ForestJ.fxForest`, the fixture `fxIdx` (the fresh transcript of the
empty domain, then `challenge_indices(4, 4)`, one squeeze) meets `PosOK` with no counted position at every oracle
through `repP_chIdx` and `posOK_ask` (`fxIdx_ok`, the root's one-item chain listing the asked operations); failure
fixture: at the zero oracle its log is the start query and `ForestJ.fxQ none` (`fxIdx_log0`) and without the replay
chain it is not `PosOK` (`fxIdx_fail`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.TailKs
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BridgeH.First

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.TailRep

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.B6b.TowerExec ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ
open ZK60.Lib.SegmentRun.JRunSoundClosure.VPos
open ZK60.Lib.SegmentRun.JRunSoundClosure.Replay (jcNewOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SlotRep (jcSqOC jcAbOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SrcSkip (RepP repP_ops repP_bind repP_map repP_nil repP_sq repP_congr
  repP_stop repP_ab opItems_take)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Pfx (runOps_key4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermPrim
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermReplay
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermRung
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermBase
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Base
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.First
open ZK60.Lib.SegmentRun.JRunSoundClosure.KeysQ (AllQ allQ_bind KQ RoleK jcAuthOC_keysQ allQ_notKs_role)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TailKs
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermPos (ocBind_assoc posOK_bind0 repP_drawField jcTowerTailOC TailPos)
open ZK60.HonestShield (KeySep)
open ZK60.Lib (oneSteps flatMap_oneSteps)

/-! ## 1. Generic -/

section Gen

variable {L : ℕ} (Ks : Option Dig → Prop) [DecidablePred Ks] {α β : Type} (H : QB L → Dig)

theorem repPK_stop (a : α) (t : Tr) (ops : List Op) {ok : α → Prop} (out : α → Tr) (hna : ¬ ok a) :
    RepPK Ks H (OC.ret a : OC (QB L) Dig α) t ops ok out :=
  ⟨⟨0, rfl⟩, fun h => absurd h hna⟩

theorem repPK_nil (a : α) (t : Tr) {ok : α → Prop} {out : α → Tr} (hout : ok a → out a = t) :
    RepPK Ks H (OC.ret a : OC (QB L) Dig α) t [] ok out :=
  ⟨⟨0, rfl⟩, fun h => ⟨rfl, hout h⟩⟩

theorem repPK_map {x : OC (QB L) Dig α} {t : Tr} {ops : List Op} {ok : α → Prop} {out : α → Tr}
    (hx : RepPK Ks H x t ops ok out) (g : α → β) {ok' : β → Prop} {out' : β → Tr}
    (hg : ∀ a, ok' (g a) → ok a ∧ out' (g a) = out a) :
    RepPK Ks H (x.bind fun a => OC.ret (g a)) t ops ok' out' := by
  have hlog : fKs Ks ((x.bind fun a => OC.ret (g a)).runLog H).2 = fKs Ks (x.runLog H).2 := by
    rw [OC.runLog_bind]
    exact congrArg (fKs Ks) (List.append_nil _)
  have hrun : (x.bind fun a => OC.ret (g a)).run H = g (x.run H) := OC.run_bind H x _
  refine ⟨?_, fun h => ?_⟩
  · obtain ⟨n, hn⟩ := hx.pfx
    exact ⟨n, hlog.trans hn⟩
  · rw [hrun] at h ⊢
    obtain ⟨h1, h2⟩ := hg _ h
    obtain ⟨h3, h4⟩ := hx.full h1
    exact ⟨hlog.trans h3, h2.trans h4⟩

theorem repPK_key {x : OC (QB L) Dig α} {t : Tr} {ops : List Op} {ok : α → Prop} {out : α → Tr}
    (hx : RepPK Ks H x t ops ok out) (h : ok (x.run H)) : (out (x.run H)).key = t.key := by
  rw [(hx.full h).2, jOpsOC_run, runOps_key4]

theorem repP_key {x : OC (QB L) Dig α} {t : Tr} {ops : List Op} {ok : α → Prop} {out : α → Tr}
    (hx : RepP H x t ops ok out) (h : ok (x.run H)) : (out (x.run H)).key = t.key := by
  rw [(hx.full h).2, jOpsOC_run, runOps_key4]

theorem repPK_ops (t : Tr) (hK : Ks t.key) (ops : List Op) :
    RepPK Ks H (jOpsOC (L := L) t ops) t ops (fun _ => True) (fun t => t) :=
  repPK_of_repP Ks H hK (repP_ops H t ops)

/-- **A guard** (`none`, no query, when it fails). -/
theorem repPK_oguard (p : Prop) [Decidable p] {k : OC (QB L) Dig (Option β)} {t : Tr} {ops : List Op}
    {out : Option β → Tr} (hk : p → RepPK Ks H k t ops (fun o => o.isSome = true) out) :
    RepPK Ks H (jcOGuard p k) t ops (fun o => o.isSome = true) out := by
  by_cases hp : p
  · rw [jcOGuard_pos _ hp]
    exact hk hp
  · rw [jcOGuard_neg _ hp]
    exact repPK_stop Ks H none t ops out (fun h => by cases h)

/-- **An optional bind** (`jcOBind`). -/
theorem repPK_obind {x : OC (QB L) Dig (Option α)} {k : α → OC (QB L) Dig (Option β)} {t : Tr}
    {ops1 ops2 : List Op} {out1 : Option α → Tr} {out2 : Option β → Tr}
    (hx : RepPK Ks H x t ops1 (fun o => o.isSome = true) out1)
    (hk : ∀ a, x.run H = some a → RepPK Ks H (k a) (out1 (some a)) ops2 (fun o => o.isSome = true) out2) :
    RepPK Ks H (jcOBind x k) t (ops1 ++ ops2) (fun o => o.isSome = true) out2 := by
  unfold jcOBind
  refine repPK_bind Ks H hx (fun h => ?_) (fun h => ?_)
  · revert h
    generalize hv : x.run H = v
    rcases v with _ | a
    · intro h
      cases h
    · intro _
      exact hk a hv
  · revert h
    generalize x.run H = v
    rcases v with _ | a
    · intro _
      exact ⟨rfl, fun h' => by cases h'⟩
    · intro h
      exact absurd rfl h

/-- An optional bind, the continuation knowing its transcript's key. -/
theorem repPK_obindK {x : OC (QB L) Dig (Option α)} {k : α → OC (QB L) Dig (Option β)} {t : Tr}
    {ops1 ops2 : List Op} {out1 : Option α → Tr} {out2 : Option β → Tr}
    (hx : RepPK Ks H x t ops1 (fun o => o.isSome = true) out1)
    (hk : ∀ a, x.run H = some a → (out1 (some a)).key = t.key →
      RepPK Ks H (k a) (out1 (some a)) ops2 (fun o => o.isSome = true) out2) :
    RepPK Ks H (jcOBind x k) t (ops1 ++ ops2) (fun o => o.isSome = true) out2 :=
  repPK_obind Ks H hx fun a ha => hk a ha (by
    have h := repPK_key Ks H hx (by rw [ha]; rfl)
    rwa [ha] at h)

/-- **A transcript-only leaf under a key of `Ks`**, its output again under a key of `Ks`. -/
theorem repPK_bindP {x : OC (QB L) Dig α} {f : α → OC (QB L) Dig β} {t : Tr} {ops1 ops2 : List Op}
    {ok1 : α → Prop} {out1 : α → Tr} {ok2 : β → Prop} {out2 : β → Tr} (hK : Ks t.key)
    (hx : RepP H x t ops1 ok1 out1)
    (hf : ok1 (x.run H) → Ks (out1 (x.run H)).key → RepPK Ks H (f (x.run H)) (out1 (x.run H)) ops2 ok2 out2)
    (hn : ¬ ok1 (x.run H) → fKs Ks ((f (x.run H)).runLog H).2 = [] ∧ ¬ ok2 ((f (x.run H)).run H)) :
    RepPK Ks H (x.bind f) t (ops1 ++ ops2) ok2 out2 :=
  repPK_bind Ks H (repPK_of_repP Ks H hK hx) (fun h => hf h (by rw [repP_key H hx h]; exact hK)) hn

/-- **An optional transcript-only leaf under a key of `Ks`** (`jcOBind`). -/
theorem repPK_obindP {x : OC (QB L) Dig (Option α)} {k : α → OC (QB L) Dig (Option β)} {t : Tr}
    {ops1 ops2 : List Op} {out1 : Option α → Tr} {out2 : Option β → Tr} (hK : Ks t.key)
    (hx : RepP H x t ops1 (fun o => o.isSome = true) out1)
    (hk : ∀ a, x.run H = some a → Ks (out1 (some a)).key →
      RepPK Ks H (k a) (out1 (some a)) ops2 (fun o => o.isSome = true) out2) :
    RepPK Ks H (jcOBind x k) t (ops1 ++ ops2) (fun o => o.isSome = true) out2 :=
  repPK_obind Ks H (repPK_of_repP Ks H hK hx) fun a ha => hk a ha (by
    have h := repP_key H hx (by rw [ha]; rfl)
    rw [ha] at h
    rw [h]
    exact hK)

/-- **An optional step asking only outside `Ks`** (the column loops). -/
theorem repPK_skipO {x : OC (QB L) Dig (Option α)} {k : α → OC (QB L) Dig (Option β)} {t : Tr} {ops : List Op}
    {out : Option β → Tr} (hx : AllQ (fun z : QB L => ¬ Ks z.1) x)
    (hk : ∀ a, x.run H = some a → RepPK Ks H (k a) t ops (fun o => o.isSome = true) out) :
    RepPK Ks H (jcOBind x k) t ops (fun o => o.isSome = true) out := by
  unfold jcOBind
  refine repPK_skip Ks H hx ?_
  generalize hv : x.run H = v
  rcases v with _ | a
  · exact repPK_stop Ks H none t ops out (fun h => by cases h)
  · exact hk a hv

/-- **An optional bind ending in a return.** -/
theorem repPK_obindRet {x : OC (QB L) Dig (Option α)} {g : α → Option β} {t : Tr} {ops : List Op}
    {out1 : Option α → Tr} {out2 : Option β → Tr}
    (hx : RepPK Ks H x t ops (fun o => o.isSome = true) out1)
    (hg : ∀ a, (g a).isSome = true → out2 (g a) = out1 (some a)) :
    RepPK Ks H (jcOBind x fun a => .ret (g a)) t ops (fun o => o.isSome = true) out2 :=
  repPK_congr Ks H (List.append_nil ops) (repPK_obind Ks H hx fun a _ => repPK_nil Ks H _ _ (hg a))

/-- **The asked count**: a prefix length explaining the filtered log, by choice (`0` if none). -/
noncomputable def askN (x : OC (QB L) Dig α) (t : Tr) (ops : List Op) : ℕ :=
  open Classical in
  if h : ∃ n, fKs Ks (x.runLog H).2 = ((jOpsOC t (ops.take n)).runLog H).2 then Classical.choose h else 0

/-- **The asked operations**: the prefix of `ops` the filtered log replays. -/
noncomputable def askOps (x : OC (QB L) Dig α) (t : Tr) (ops : List Op) : List Op := ops.take (askN Ks H x t ops)

theorem askOps_spec {x : OC (QB L) Dig α} {t : Tr} {ops : List Op}
    (h : ∃ n, fKs Ks (x.runLog H).2 = ((jOpsOC t (ops.take n)).runLog H).2) :
    fKs Ks (x.runLog H).2 = ((jOpsOC t (askOps Ks H x t ops)).runLog H).2 := by
  unfold askOps askN
  simp only [h, ↓reduceDIte]
  exact Classical.choose_spec h

end Gen

section PosA

variable {L : ℕ} {α : Type} {R : List UInt8 → Bool} {Ks : Option Dig → Prop} [DecidablePred Ks] {ι : Type}
  {st : ι → QB L} {hinj : Function.Injective st} {hst : ∀ c, decodeLink (st c).2.1 = none}

/-- **`PosOK` from the ASKED operations' listing**: a computation whose filtered log replays a prefix of `ops` from a
transcript at position `m` of a listed chain whose next items are the asked operations' items asks only non-links and
replayed steps (no counted position). -/
theorem posOK_ask (S : Steps (ItF R Ks L)) (H : QB L → Dig) (rep : List (ι × List (ItF R Ks L))) (c : ι)
    (hds : List (ItF R Ks L)) (hc : (c, hds) ∈ rep) (k : Option Dig) {x : OC (QB L) Dig α} {t : Tr} {ops : List Op}
    (hex : ∃ n, fKs Ks (x.runLog H).2 = ((jOpsOC t (ops.take n)).runLog H).2) (m : ℕ) (P : List (QB L × Dig))
    (hk : t.key = k)
    (hs : t.state = ((forestJ R Ks L st hinj hst).toEnc c).lastD H
      (((forestJ R Ks L st hinj hst).toEnc c).chainFrom H [] ((hds.flatMap S.items).take m)))
    (hpfx : (ZK60.Exec.opItems t.counter (askOps Ks H x t ops)).map (NIt.std k)
      <+: ((hds.flatMap S.items).drop m).map (fun x => x.1.1))
    (hpre : ∀ z ∈ OC.queries H (((forestJ R Ks L st hinj hst).toEnc c).chainOC ((hds.flatMap S.items).take m)),
      z ∈ P.map Prod.fst) :
    PosOK (forestJ R Ks L st hinj hst) S H rep ∅ P (x.runLog H).2 := by
  refine posOK_filterKs Ks S H rep P _ ?_
  rw [askOps_spec Ks H hex]
  exact (jOpsOC_posOK S H rep c hds hc k _ t m P hk hs hpfx hpre).1

/-- The asked operations' items are a prefix of all the operations' items. -/
theorem askOps_pfx (Ks : Option Dig → Prop) [DecidablePred Ks] (H : QB L → Dig) (x : OC (QB L) Dig α) (t : Tr)
    (ops : List Op) (c : UInt64) : ZK60.Exec.opItems c (askOps Ks H x t ops) <+: ZK60.Exec.opItems c ops :=
  opItems_take c ops _

end PosA

/-! ## 2. The transcript components -/

section Comp

variable {L : ℕ} (H : QB L → Dig)

/-- An optional bind on a transcript-only leaf (`SrcSkip.repP_bind` for a match on an `Option`). -/
theorem repP_bindO {γ β : Type} {x : OC (QB L) Dig (Option γ)} {f : Option γ → OC (QB L) Dig β} {t : Tr}
    {ops1 ops2 : List Op} {out1 : Option γ → Tr} {ok2 : β → Prop} {out2 : β → Tr}
    (hx : RepP H x t ops1 (fun o => o.isSome = true) out1)
    (hf : ∀ a, x.run H = some a → RepP H (f (some a)) (out1 (some a)) ops2 ok2 out2)
    (hn : ((f none).runLog H).2 = [] ∧ ¬ ok2 ((f none).run H)) :
    RepP H (x.bind f) t (ops1 ++ ops2) ok2 out2 := by
  refine repP_bind H hx (fun h => ?_) (fun h => ?_)
  · revert h
    generalize hv : x.run H = v
    rcases v with _ | a
    · intro h
      cases h
    · intro _
      exact hf a hv
  · revert h
    generalize x.run H = v
    rcases v with _ | a
    · intro _
      exact hn
    · intro h
      exact absurd rfl h

theorem repP_chFp2 (t : Tr) : RepP H (jcChFp2OC (L := L) t) t [.squeeze] (fun _ => True) Prod.snd :=
  repP_map H (repP_sq H t) _ (fun _ _ => ⟨trivial, rfl⟩)

/-- One fold round's operations: its message, its challenge. -/
def advOps (m : Fp2 × Fp2) : List Op :=
  [.absorb (ascii "b6b-source-fold-round") ([m.1, m.2].flatMap Fp2.toBytes), .squeeze]

theorem repP_adv (m : Fp2 × Fp2) (target : Fp2) (t : Tr) :
    RepP H (jcAdvanceOC (L := L) m target t) t (advOps m) (fun o => o.isSome = true)
      (fun o => (o.map fun r => r.2.2).getD t) := by
  unfold jcAdvanceOC
  split_ifs with hc
  · refine repP_congr H (ops := [Op.absorb (ascii "b6b-source-fold-round") ([m.1, m.2].flatMap Fp2.toBytes)]
      ++ [Op.squeeze]) rfl ?_
    refine repP_bind H (repP_ab H t _ _) (fun _ => ?_) (fun h => absurd trivial h)
    refine repP_map H (repP_sq H _) _ (fun r hr => ⟨trivial, ?_⟩)
    unfold jcAdvTail at hr ⊢
    split_ifs at hr ⊢ with h1
    · rfl
    · simp at hr
  · exact repP_stop H none t _ _ (fun h => by cases h)

/-- The fold rounds' operations. -/
def foldOps (ms : List (Fp2 × Fp2)) : List Op := ms.flatMap advOps

theorem repP_fold (d : Tr) : ∀ (ms : List (Fp2 × Fp2)) (pt : List Fp2) (tgt : Fp2) (t : Tr) (c : List Fp2),
    RepP H (jcFoldRoundsOC (L := L) ms pt tgt t c) t (foldOps ms) (fun o => o.isSome = true)
      (fun o => (o.map fun r => r.2.2.1).getD d)
  | [], pt, tgt, t, c => repP_nil H _ t (fun _ => rfl)
  | m :: ms, pt, tgt, t, c => by
    rw [jcFoldRoundsOC]
    refine repP_congr H (ops := advOps m ++ foldOps ms) (by simp only [foldOps, List.flatMap_cons]) ?_
    refine repP_bindO H (repP_adv H m tgt t) (fun a _ => ?_) ⟨rfl, fun h' => by cases h'⟩
    obtain ⟨x, tgt', t'⟩ := a
    exact repP_fold d ms (pt ++ [x]) tgt' t' (shrink c x)

/-- The squeezes of `challenge_indices`' loop. -/
def idxSq : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f + 1, rem => if rem = 0 then 0 else if rem ≤ 4 then 1 else idxSq f (rem - 4) + 1

theorem repP_idxLoop (bound : ℕ) : ∀ (fuel : ℕ) (t : Tr) (rem : ℕ) (acc : List ℕ),
    RepP H (jcIdxLoopOC (L := L) bound fuel t rem acc) t (List.replicate (idxSq fuel rem) .squeeze)
      (fun _ => True) Prod.snd
  | 0, t, rem, acc => repP_nil H _ t (fun _ => rfl)
  | fuel + 1, t, rem, acc => by
    by_cases h0 : rem = 0
    · simp only [jcIdxLoopOC, idxSq, h0, ↓reduceIte]
      exact repP_nil H _ t (fun _ => rfl)
    · by_cases h4 : rem ≤ 4
      · simp only [jcIdxLoopOC, idxSq, h0, h4, ↓reduceIte]
        exact repP_map H (repP_sq H t) _ (fun _ _ => ⟨trivial, rfl⟩)
      · simp only [jcIdxLoopOC, idxSq, h0, h4, ↓reduceIte]
        refine repP_congr H (ops := [Op.squeeze] ++ List.replicate (idxSq fuel (rem - 4)) Op.squeeze) rfl ?_
        exact repP_bind H (repP_sq H t) (fun _ => repP_idxLoop bound fuel _ (rem - 4) _) (fun h => absurd trivial h)

/-- `challenge_indices(n, ·)`'s operations. -/
def idxOps (n : ℕ) : List Op := List.replicate (idxSq n n) .squeeze

theorem repP_chIdx (t : Tr) (n bound : ℕ) :
    RepP H (jcChIdxOC (L := L) t n bound) t (idxOps n) (fun o => o.isSome = true)
      (fun o => (o.map Prod.snd).getD t) := by
  unfold jcChIdxOC
  split_ifs
  · exact repP_map H (repP_idxLoop H bound n t n []) _ (fun _ _ => ⟨trivial, rfl⟩)
  · exact repP_stop H none t _ _ (fun h => by cases h)

theorem repP_drawStep (z : Bool) (tg : Fp2) (ps : List (ℕ × Fp2 × Fp2)) (t : Tr) (g : ℕ × Fp2 × Fp2) :
    RepP H (jcDrawStepOC (L := L) z (some (tg, ps, t)) g) t [.squeeze, .squeeze] (fun o => o.isSome = true)
      (fun o => (o.map fun r => r.2.2).getD t) := by
  unfold jcDrawStepOC
  dsimp only
  refine repP_congr H (ops := [Op.squeeze] ++ ([Op.squeeze] ++ [])) rfl ?_
  refine repP_bindO H (repP_drawField H t z) (fun a _ => ?_) ⟨rfl, fun h' => by cases h'⟩
  obtain ⟨a, t1⟩ := a
  dsimp only
  refine repP_bindO H (repP_drawField H t1 z) (fun u _ => ?_) ⟨rfl, fun h' => by cases h'⟩
  obtain ⟨u, t2⟩ := u
  exact repP_nil H _ _ (fun _ => rfl)

theorem jcDrawFoldOC_none (z : Bool) : ∀ gs : List (ℕ × Fp2 × Fp2), jcDrawFoldOC (L := L) z none gs = .ret none
  | [] => rfl
  | g :: gs => by
    rw [jcDrawFoldOC]
    exact jcDrawFoldOC_none z gs

theorem replicate2 (n : ℕ) (a : Op) : List.replicate (2 * (n + 1)) a = [a, a] ++ List.replicate (2 * n) a := by
  rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega]
  rfl

theorem repP_drawFold (z : Bool) (d : Tr) :
    ∀ (gs : List (ℕ × Fp2 × Fp2)) (tg : Fp2) (ps : List (ℕ × Fp2 × Fp2)) (t : Tr),
    RepP H (jcDrawFoldOC (L := L) z (some (tg, ps, t)) gs) t (List.replicate (2 * gs.length) .squeeze)
      (fun o => o.isSome = true) (fun o => (o.map fun r => r.2.2).getD d)
  | [], tg, ps, t => repP_nil H _ t (fun _ => rfl)
  | g :: gs, tg, ps, t => by
    rw [jcDrawFoldOC, List.length_cons, replicate2]
    refine repP_bindO H (repP_drawStep H z tg ps t g) (fun a _ => ?_) ⟨by rw [jcDrawFoldOC_none]; rfl, by
      rw [jcDrawFoldOC_none]
      exact fun h' => by cases h'⟩
    obtain ⟨tg', ps', t'⟩ := a
    exact repP_drawFold z d gs tg' ps' t'

/-- `draws`' operations: the label, the scalar, two draws per position. -/
def drawsOps (label : List UInt8) (n : ℕ) : List Op :=
  [.absorb label (ascii "scalar,ordered-source-and-u"), .squeeze] ++ List.replicate (2 * n) .squeeze

theorem repP_draws (t : Tr) (label : List UInt8) (target : Fp2) (gens : List (ℕ × Fp2 × Fp2)) (z : Bool) :
    RepP H (jcDrawsOC (L := L) t label target gens z) t (drawsOps label gens.length) (fun o => o.isSome = true)
      (fun o => (o.map fun r => r.2.2.2).getD t) := by
  unfold jcDrawsOC
  refine repP_congr H (ops := [Op.absorb label (ascii "scalar,ordered-source-and-u")]
    ++ ([Op.squeeze] ++ List.replicate (2 * gens.length) Op.squeeze)) rfl ?_
  refine repP_bind H (repP_ab H t _ _) (fun _ => ?_) (fun h => absurd trivial h)
  refine repP_bindO H (repP_drawField H _ z) (fun a _ => ?_) ⟨rfl, fun h' => by cases h'⟩
  obtain ⟨sc, t2⟩ := a
  dsimp only
  refine repP_map H (repP_drawFold H z t2 gens _ [] t2) _ (fun r hr => ?_)
  rcases r with _ | ⟨a, b, c⟩
  · cases hr
  · exact ⟨rfl, rfl⟩

end Comp

/-! ## 3. The column loops ask only at the roles' tag keys -/

section Cols

variable {L : ℕ}

theorem jcOldColsOC_keysQ (tags : Role → MTag) (G : FirstGeo) (aRoot hRoot : Dig) (point : List Fp2) :
    ∀ xs : List (ℕ × OldCol), AllQ (KQ (L := L) (RoleK tags)) (jcOldColsOC (L := L) tags G aRoot hRoot point xs)
  | [] => trivial
  | x :: xs => by
    rw [jcOldColsOC]
    refine allQ_bind (jcAuthOC_keysQ tags _ _ _ _) fun okA => allQ_bind (jcAuthOC_keysQ tags _ _ _ _) fun okH => ?_
    rcases jcOldStep G point x okA okH with _ | y
    · trivial
    · exact allQ_bind (jcOldColsOC_keysQ tags G aRoot hRoot point xs) fun _ => trivial

theorem jcLaterColsOC_keysQ (tags : Role → MTag) (T : Trans) (root : Dig) (point : List Fp2) :
    ∀ xs : List (ℕ × Opened), AllQ (KQ (L := L) (RoleK tags)) (jcLaterColsOC (L := L) tags T root point xs)
  | [] => trivial
  | x :: xs => by
    rw [jcLaterColsOC]
    refine allQ_bind (jcAuthOC_keysQ tags _ _ _ _) fun ok => ?_
    rcases jcColStep T point x ok with _ | y
    · trivial
    · exact allQ_bind (jcLaterColsOC_keysQ tags T root point xs) fun _ => trivial

theorem jcBaseColsOC_keysQ (tags : Role → MTag) (s : Shp) (root : Dig) (lam : Fp2) (maskRoot : Dig)
    (msg pads : List Fp2) :
    ∀ xs : List (ℕ × BaseCol), AllQ (KQ (L := L) (RoleK tags))
      (jcBaseColsOC (L := L) tags s root lam maskRoot msg pads xs)
  | [] => trivial
  | x :: xs => by
    rw [jcBaseColsOC]
    refine allQ_bind (jcAuthOC_keysQ tags _ _ _ _) fun ok1 => allQ_bind (jcAuthOC_keysQ tags _ _ _ _) fun ok2 => ?_
    rcases jcBaseStep s lam msg pads x ok1 ok2 with _ | y
    · trivial
    · exact allQ_bind (jcBaseColsOC_keysQ tags s root lam maskRoot msg pads xs) fun _ => trivial

end Cols

/-! ## 4. The rungs -/

section Rungs

variable {L : ℕ} (Ks : Option Dig → Prop) [DecidablePred Ks] (H : QB L → Dig)

theorem map_tr {γ : Type} (o : Option γ) (f : γ → Batch) (d t' : Tr) (hf : ∀ g, (f g).tr = t')
    (h : (o.map f).isSome = true) : ((o.map f).map Batch.tr).getD d = t' := by
  cases o with
  | none => cases h
  | some g => exact hf g

/-- **BASE's operations**: four absorbs, `λ`, two absorbs, the positions. -/
def bsOps (s : Shp) (root : Dig) (b : Batch) (p : BaseP) : List Op :=
  [.absorb (ascii "b6b-base-geometry") s.bytes, .absorb (ascii "b6b-base-data-root") root.toList,
    .absorb (ascii "b6b-base-independent-mask-root") p.maskRoot.toList,
    .absorb (ascii "b6b-base-targets") ([b.target, p.maskTarget].flatMap Fp2.toBytes)]
  ++ ([.squeeze] ++ ([.absorb (ascii "b6b-base-masked-message") (p.msg.flatMap Fp2.toBytes),
    .absorb (ascii "b6b-base-masked-pads") (p.pads.flatMap Fp2.toBytes)] ++ idxOps s.checks))

/-- **BASE replays a prefix of `bsOps` from its batch's transcript**, its Merkle checks skipped. -/
theorem repPK_base (tags : Role → MTag) (s : Shp) (root : Dig) (b : Batch) (p : BaseP) (d : Tr)
    (hK : Ks b.tr.key) (hsep : ∀ r k, Ks k → KeySep (tags r) k) :
    RepPK Ks H (jcVerifyBaseOC (L := L) tags s root b p) b.tr (bsOps s root b p) (fun o => o.isSome = true)
      (fun o => o.getD d) := by
  unfold jcVerifyBaseOC bsOps
  refine repPK_oguard Ks H _ fun _ => repPK_oguard Ks H _ fun _ => ?_
  refine repPK_bindP Ks H hK (repP_ops H _ _) (fun _ hK1 => ?_) (fun h => absurd trivial h)
  refine repPK_obindP Ks H hK1 (repP_drawField H _ _) (fun r1 _ hK2 => ?_)
  refine repPK_oguard Ks H _ fun _ => repPK_oguard Ks H _ fun _ => ?_
  refine repPK_bindP Ks H hK2 (repP_ops H _ _) (fun _ hK3 => ?_) (fun h => absurd trivial h)
  refine repPK_congr Ks H (List.append_nil (idxOps s.checks)) ?_
  refine repPK_obindP Ks H hK3 (repP_chIdx H _ _ _) (fun r3 _ _ => ?_)
  refine repPK_oguard Ks H _ fun _ => repPK_oguard Ks H _ fun _ => repPK_oguard Ks H _ fun _ => ?_
  refine repPK_skipO Ks H (allQ_notKs_role hsep (jcBaseColsOC_keysQ _ _ _ _ _ _ _ _)) (fun _ _ => ?_)
  exact repPK_nil Ks H _ _ (fun _ => rfl)

/-- **A later rung's operations** along the oracle's answers: `start`'s five absorbs, `ε`, the fold rounds, the next
root, the positions, `laterT3`'s absorbs and the BAT's draws at the authenticated columns. -/
def lrOps (tags : Role → MTag) (T : Trans) (root : Dig) (b : Batch) (p : LaterP) : List Op :=
  jcLaterT0Ops T root b p ++ ([.squeeze] ++
    match (jcDrawFieldOC (L := L) ((jcLaterT0OC (L := L) T root b p).run H) b.allowZero).run H with
    | none => []
    | some r1 => foldOps p.fold.rounds ++
      match (jcFoldRoundsOC (L := L) p.fold.rounds [] (p.fold.maskSum.add (r1.1.mul b.target)) r1.2
          (padded T.src b.weights)).run H with
      | none => []
      | some r2 => [.absorb (ascii "b6b-later-bind-next-before-old-positions") p.nextRoot.toList]
        ++ (idxOps T.src.checks ++
        match (jcChIdxOC (L := L) ((jcAbOC (L := L) r2.2.2.1 (ascii "b6b-later-bind-next-before-old-positions")
            p.nextRoot.toList).run H) T.src.checks T.src.domain).run H with
        | none => []
        | some r3 =>
          match (jcLaterColsOC (L := L) tags T root r2.1 (List.zip r3.1 p.cols)).run H with
          | none => []
          | some gens => jcLaterT3Ops r2.2.1 gens ++ drawsOps (ascii "b6b-later-bat-weights") gens.length))

/-- **A later rung replays a prefix of `lrOps` from its batch's transcript**, its Merkle checks skipped. -/
theorem repPK_replay (tags : Role → MTag) (nttLog : ℕ) (T : Trans) (root : Dig) (b : Batch) (p : LaterP) (d : Tr)
    (hK : Ks b.tr.key) (hsep : ∀ r k, Ks k → KeySep (tags r) k) :
    RepPK Ks H (jcReplayOC (L := L) tags nttLog T root b p) b.tr (lrOps H tags T root b p)
      (fun o => o.isSome = true) (fun o => (o.map Batch.tr).getD d) := by
  unfold jcReplayOC lrOps
  refine repPK_oguard Ks H _ fun _ => repPK_oguard Ks H _ fun _ => repPK_oguard Ks H _ fun _ => ?_
  refine repPK_bindP Ks H hK (repP_ops H _ _) (fun _ hK0 => ?_) (fun h => absurd trivial h)
  refine repPK_obindP Ks H hK0 (repP_drawField H _ _) (fun r1 hr1 hK1 => ?_)
  rw [hr1]
  dsimp only
  refine repPK_oguard Ks H _ fun _ => ?_
  refine repPK_obindP Ks H hK1 (repP_fold H b.tr _ _ _ _ _) (fun r2 hr2 hK2 => ?_)
  rw [hr2]
  dsimp only
  refine repPK_bindP Ks H hK2 (repP_ab H _ _ _) (fun _ hK3 => ?_) (fun h => absurd trivial h)
  refine repPK_obindP Ks H hK3 (repP_chIdx H _ _ _) (fun r3 hr3 hK4 => ?_)
  rw [hr3]
  dsimp only
  refine repPK_oguard Ks H _ fun _ => repPK_oguard Ks H _ fun _ => ?_
  refine repPK_skipO Ks H (allQ_notKs_role hsep (jcLaterColsOC_keysQ _ _ _ _ _)) (fun gens hg => ?_)
  rw [hg]
  dsimp only
  refine repPK_oguard Ks H _ fun _ => ?_
  refine repPK_bindP Ks H hK4 (repP_ops H _ _) (fun _ hK5 => ?_) (fun h => absurd trivial h)
  exact repPK_obindRet Ks H (repPK_of_repP Ks H hK5 (repP_draws H _ _ _ _ _))
    (fun r5 h5 => map_tr _ _ _ _ (fun _ => rfl) h5)

/-- **The later chain's operations**: W2's, then (if W2 accepts) W3's, then (if W3 accepts) BASE's. -/
def lcOps (tags : Role → MTag) (nttLog : ℕ) (Gm : LaterGeo) (w2Root : Dig) (b2 : Batch) (tl : LaterTail) :
    List Op :=
  lrOps H tags ⟨Gm.w2, Gm.w3⟩ w2Root b2 tl.second ++
    match (jcReplayOC (L := L) tags nttLog ⟨Gm.w2, Gm.w3⟩ w2Root b2 tl.second).run H with
    | none => []
    | some b3 => lrOps H tags ⟨Gm.w3, Gm.w4⟩ tl.second.nextRoot b3 tl.third ++
      match (jcReplayOC (L := L) tags nttLog ⟨Gm.w3, Gm.w4⟩ tl.second.nextRoot b3 tl.third).run H with
      | none => []
      | some b4 => bsOps Gm.w4 tl.third.nextRoot b4 tl.base

/-- **The later chain replays a prefix of `lcOps` from W2's batch transcript** (one transcript: each rung starts at
the previous rung's batch transcript). -/
theorem repPK_chain (tags : Role → MTag) (nttLog : ℕ) (Gm : LaterGeo) (w2Root : Dig) (b2 : Batch) (tl : LaterTail)
    (d : Tr) (hK : Ks b2.tr.key) (hsep : ∀ r k, Ks k → KeySep (tags r) k) :
    RepPK Ks H (jcLaterChainOC (L := L) tags nttLog Gm w2Root b2 tl) b2.tr (lcOps H tags nttLog Gm w2Root b2 tl)
      (fun o => o.isSome = true) (fun o => o.getD d) := by
  unfold jcLaterChainOC lcOps
  refine repPK_obindK Ks H (repPK_replay Ks H tags nttLog _ _ b2 _ d hK hsep) (fun b3 hb3 hk3 => ?_)
  rw [hb3]
  dsimp only
  have hK3 : Ks b3.tr.key := (congrArg Ks hk3).mpr hK
  refine repPK_obindK Ks H (repPK_replay Ks H tags nttLog _ _ b3 _ d hK3 hsep) (fun b4 hb4 hk4 => ?_)
  rw [hb4]
  dsimp only
  exact repPK_base Ks H tags _ _ b4 _ d ((congrArg Ks hk4).mpr hK3) hsep

end Rungs

/-! ## 5. The first rung and the tower chain -/

section First

variable {L : ℕ} (Ks : Option Dig → Prop) [DecidablePred Ks] (H : QB L → Dig)

/-- **The first-rung replay after its fresh start** (`jcFirstReplayOC` from the first-opening transcript `tn`). -/
def jcFirstBodyOC (tags : Role → MTag) (G : FirstGeo) (nttLog : ℕ) (allowZero : Bool) (tgt : Fp2) (ts : List WTerm)
    (parent aRoot hRoot : Dig) (p : FirstRungP) (tn : Tr) : OC (QB L) Dig (Option Batch) :=
  (jOpsOC tn (jcFirstT0Ops G parent)).bind fun t0 =>
    (jOpsOC t0 (jcFirstStartOps G aRoot hRoot tgt p.fold.maskSum)).bind fun t1 =>
    (jcChFp2OC t1).bind fun e =>
    jcOGuard (canon e.1 = true ∧ (allowZero = true ∨ e.1.isZero = false)) <|
    jcOBind (jcFoldRoundsOC p.fold.rounds [] (p.fold.maskSum.add (e.1.mul tgt)) e.2 []) fun r2 =>
    (jcAbOC r2.2.2.1 (ascii "b6b-bind-w2-before-old-positions") p.w2Root.toList).bind fun t3 =>
    jcOBind (jcChIdxOC t3 G.a.checks G.a.domain) fun r3 =>
    jcOGuard (r3.1.length = p.cols.length) <|
    jcOGuard (r3.1.length ≤ G.a.checks) <|
    jcOBind (jcOldColsOC tags G aRoot hRoot r2.1 (List.zip r3.1 p.cols)) fun gens =>
    jcOGuard (gens.length ≤ G.a.checks) <|
    (jOpsOC r3.2 (jcBlockT3Ops r2.2.1 gens)).bind fun t4 =>
    jcOBind (jcDrawsOC t4 (ascii "b6b-w2-bat-weights") r2.2.1 gens allowZero) fun r5 =>
    .ret (jcBatTail nttLog G.a G.uWords G.w2 e.1 r2.1 ts allowZero r5)

/-- **The first rung's operations after its fresh start**, along the oracle's answers. -/
def fbOps (tags : Role → MTag) (G : FirstGeo) (tgt : Fp2) (parent aRoot hRoot : Dig) (p : FirstRungP) (tn : Tr) :
    List Op :=
  jcFirstT0Ops G parent ++ (jcFirstStartOps G aRoot hRoot tgt p.fold.maskSum ++ ([.squeeze] ++ (foldOps p.fold.rounds ++
    match (jcFoldRoundsOC (L := L) p.fold.rounds []
        (p.fold.maskSum.add (((jcChFp2OC (L := L) ((jOpsOC (L := L) ((jOpsOC (L := L) tn (jcFirstT0Ops G parent)).run H)
          (jcFirstStartOps G aRoot hRoot tgt p.fold.maskSum)).run H)).run H).1.mul tgt))
        ((jcChFp2OC (L := L) ((jOpsOC (L := L) ((jOpsOC (L := L) tn (jcFirstT0Ops G parent)).run H)
          (jcFirstStartOps G aRoot hRoot tgt p.fold.maskSum)).run H)).run H).2 []).run H with
    | none => []
    | some r2 => [.absorb (ascii "b6b-bind-w2-before-old-positions") p.w2Root.toList] ++ (idxOps G.a.checks ++
      match (jcChIdxOC (L := L) ((jcAbOC (L := L) r2.2.2.1 (ascii "b6b-bind-w2-before-old-positions")
          p.w2Root.toList).run H) G.a.checks G.a.domain).run H with
      | none => []
      | some r3 =>
        match (jcOldColsOC (L := L) tags G aRoot hRoot r2.1 (List.zip r3.1 p.cols)).run H with
        | none => []
        | some gens => jcBlockT3Ops r2.2.1 gens ++ drawsOps (ascii "b6b-w2-bat-weights") gens.length))))

/-- **The first rung replays a prefix of `fbOps` from its fresh transcript**, its Merkle checks skipped. -/
theorem repPK_first (tags : Role → MTag) (G : FirstGeo) (nttLog : ℕ) (allowZero : Bool) (tgt : Fp2)
    (ts : List WTerm) (parent aRoot hRoot : Dig) (p : FirstRungP) (tn d : Tr) (hK : Ks tn.key)
    (hsep : ∀ r k, Ks k → KeySep (tags r) k) :
    RepPK Ks H (jcFirstBodyOC (L := L) tags G nttLog allowZero tgt ts parent aRoot hRoot p tn) tn
      (fbOps H tags G tgt parent aRoot hRoot p tn) (fun o => o.isSome = true) (fun o => (o.map Batch.tr).getD d) := by
  unfold jcFirstBodyOC fbOps
  refine repPK_bindP Ks H hK (repP_ops H tn _) (fun _ hK0 => ?_) (fun h => absurd trivial h)
  refine repPK_bindP Ks H hK0 (repP_ops H _ _) (fun _ hK1 => ?_) (fun h => absurd trivial h)
  refine repPK_bindP Ks H hK1 (repP_chFp2 H _) (fun _ hK2 => ?_) (fun h => absurd trivial h)
  refine repPK_oguard Ks H _ fun _ => ?_
  refine repPK_obindP Ks H hK2 (repP_fold H tn _ _ _ _ _) (fun r2 hr2 hK3 => ?_)
  rw [hr2]
  dsimp only
  refine repPK_bindP Ks H hK3 (repP_ab H _ _ _) (fun _ hK4 => ?_) (fun h => absurd trivial h)
  refine repPK_obindP Ks H hK4 (repP_chIdx H _ _ _) (fun r3 hr3 hK5 => ?_)
  rw [hr3]
  dsimp only
  refine repPK_oguard Ks H _ fun _ => repPK_oguard Ks H _ fun _ => ?_
  refine repPK_skipO Ks H (allQ_notKs_role hsep (jcOldColsOC_keysQ _ _ _ _ _ _)) (fun gens hg => ?_)
  rw [hg]
  dsimp only
  refine repPK_oguard Ks H _ fun _ => ?_
  refine repPK_bindP Ks H hK5 (repP_ops H _ _) (fun _ hK6 => ?_) (fun h => absurd trivial h)
  refine repPK_obindRet Ks H (repPK_of_repP Ks H hK6 (repP_draws H _ _ _ _ _)) (fun r5 h5 => ?_)
  unfold jcBatTail at h5 ⊢
  exact map_tr _ _ _ _ (fun _ => rfl) h5

/-- **The tower chain after its fresh start**: the first-rung body, then the later chain. -/
def jcTowerBodyOC (tags : Role → MTag) (G : FirstGeo) (nttLog : ℕ) (allowZero : Bool) (tgt : Fp2) (ts : List WTerm)
    (parent aRoot hRoot : Dig) (p : FirstRungP) (nttL : ℕ) (Gm : LaterGeo) (tl : LaterTail) (tn : Tr) :
    OC (QB L) Dig (Option Tr) :=
  jcOBind (jcFirstBodyOC tags G nttLog allowZero tgt ts parent aRoot hRoot p tn) fun b2 =>
    jcLaterChainOC tags nttL Gm p.w2Root b2 tl

/-- **The tower chain's operations after its fresh start.** -/
def towerOps (tags : Role → MTag) (G : FirstGeo) (nttLog : ℕ) (allowZero : Bool) (tgt : Fp2) (ts : List WTerm)
    (parent aRoot hRoot : Dig) (p : FirstRungP) (nttL : ℕ) (Gm : LaterGeo) (tl : LaterTail) (tn : Tr) : List Op :=
  fbOps H tags G tgt parent aRoot hRoot p tn ++
    match (jcFirstBodyOC (L := L) tags G nttLog allowZero tgt ts parent aRoot hRoot p tn).run H with
    | none => []
    | some b2 => lcOps H tags nttL Gm p.w2Root b2 tl

/-- **THE TOWER CHAIN REPLAYS A PREFIX OF `towerOps` FROM ITS FRESH TRANSCRIPT** (key-filtered: the Merkle checks of
every rung skipped under `KeySep`). -/
theorem repPK_tower (tags : Role → MTag) (G : FirstGeo) (nttLog : ℕ) (allowZero : Bool) (tgt : Fp2)
    (ts : List WTerm) (parent aRoot hRoot : Dig) (p : FirstRungP) (nttL : ℕ) (Gm : LaterGeo) (tl : LaterTail)
    (tn : Tr) (hK : Ks tn.key) (hsep : ∀ r k, Ks k → KeySep (tags r) k) :
    RepPK Ks H (jcTowerBodyOC (L := L) tags G nttLog allowZero tgt ts parent aRoot hRoot p nttL Gm tl tn) tn
      (towerOps H tags G nttLog allowZero tgt ts parent aRoot hRoot p nttL Gm tl tn) (fun o => o.isSome = true)
      (fun o => o.getD tn) := by
  unfold jcTowerBodyOC towerOps
  refine repPK_obindK Ks H (repPK_first Ks H tags G nttLog allowZero tgt ts parent aRoot hRoot p tn tn hK hsep)
    (fun b2 hb2 hk2 => ?_)
  rw [hb2]
  dsimp only
  exact repPK_chain Ks H tags nttL Gm p.w2Root b2 tl tn ((congrArg Ks hk2).mpr hK) hsep

/-- **The first-rung replay refuses with no query, or starts the first-opening transcript and continues as
`jcFirstBodyOC`.** -/
theorem jcFirstReplayOC_cases (tags : Role → MTag) (G : FirstGeo) (kOpen : Dig) (nttLog : ℕ) (allowZero : Bool)
    (src : BlockSrc) (parent : Dig) (ws : List Fp2) (aRoot hRoot : Dig) (p : FirstRungP) :
    jcFirstReplayOC (L := L) tags G kOpen nttLog allowZero src parent ws aRoot hRoot p = .ret none
    ∨ ∃ tgt ts, claimBatch G.k G.a.width allowZero [(0, src.a), (G.a.rows, src.h)] ws = some (tgt, ts)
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
    refine Or.inr ⟨tgt, ts, rfl, ?_⟩
    rw [jcFirstT0OC, ocBind_assoc]
    rfl

theorem jcOBind_bind {α β γ : Type} (x : OC (QB L) Dig α) (f : α → OC (QB L) Dig (Option β))
    (k : β → OC (QB L) Dig (Option γ)) : jcOBind (x.bind f) k = x.bind fun a => jcOBind (f a) k :=
  ocBind_assoc _ _ _

end First

/-! ## 6. `TailPos` at J's first rung -/

section Tail

variable {L : ℕ} {R : List UInt8 → Bool} {Ks : Option Dig → Prop} [DecidablePred Ks] {ι : Type}
  {st : ι → QB L} {hinj : Function.Injective st} {hst : ∀ c, decodeLink (st c).2.1 = none}

/-- **`TermPos.TailPos` DISCHARGED at J's first rung** (`jcFirstOC`, any expansion): under `Ks (some K_open)` and
`KeySep` of every role's tag from `Ks`, with the first-opening root `cT` (its start query) and, at every decoded wire,
accepted bind and accepted claim batch, a listed chain of `cT` whose items begin with the ASKED tower operations'
items. -/
theorem tailPos_first (S : Steps (ItF R Ks L)) (H : QB L → Dig) (rep : List (ι × List (ItF R Ks L)))
    (tags : Role → MTag) (cfg : BlockCfg) (G : FirstGeo) (kO : Dig) (nttLogF : ℕ) (azF : Bool) (E : FirstExpandOC L)
    (sc : BlockSrc × List Fp2 × List Fp2) (fr : Core × Option (List UInt8)) (tM : Tr)
    (hKs : Ks (some kO)) (hsep : ∀ r k, Ks k → KeySep (tags r) k) (cT : ι)
    (hLT : (startMsg (ascii firstOpeningProfile)).length ≤ L)
    (hcst : st cT = (some kO, ⟨startMsg (ascii firstOpeningProfile), hLT⟩))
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
    TailPos (hinj := hinj) (hst := hst) S H rep tags cfg (jcFirstOC (L := L) tags G kO nttLogF azF E) sc fr tM := by
  intro d r hd hbr
  dsimp only [jcTowerTailOC, jcFirstOC]
  rcases jcFirstReplayOC_cases (L := L) tags G kO nttLogF azF sc.1 (context (liftH H) cfg.kOpen cfg.later r.2.1)
    r.2.2 fr.1.aRoot fr.1.hRoot d.1 with h0 | ⟨tgt, ts, hcb, heq⟩
  · rw [h0]
    exact posOK_nil _ S H rep ∅ []
  rw [heq, jcOBind_bind]
  obtain ⟨hdsT, hmem, hpfx⟩ := hlist d r hd hbr tgt ts hcb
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

end Tail

/-! ## Non-vacuity -/

section NonVac

/-- The fixture: the fresh transcript of the empty domain (key `none`), then `challenge_indices(4, 4)` (one squeeze). -/
def fxIdx : OC (QB 64) Dig (Option (List ℕ × Tr)) :=
  (jcNewOC (L := 64) [] none).bind fun t => jcChIdxOC t 4 4

/-- **The fixture meets `PosOK` with no counted position at every oracle**: the positions' squeeze is a replayed step
of the root's one-item chain, listed through the ASKED operations (`repP_chIdx`, `posOK_ask`, `askOps_pfx`). -/
theorem fxIdx_ok (H : QB 64 → Dig) :
    PosOK fxForest (oneSteps _) H [((), [fxItV])] ∅ [] (fxIdx.runLog H).2 := by
  obtain ⟨n1, n2, n3, n4, n5⟩ := jcNewOC_posOK (R := fun _ => false) (Ks := (· = none)) (L := 64)
    (st := fun _ : Unit => (none, ⟨startMsg [], by decide⟩)) (hinj := fun _ _ _ => rfl) (hst := fun _ => rfl)
    (oneSteps _) H [((), [fxItV])] () [fxItV] [] none (by decide) rfl []
  refine posOK_bind0 fxForest (oneSteps _) H _ _ n1 ?_
  have hR := repPK_of_repP (· = none) H n2 (repP_chIdx H ((jcNewOC (L := 64) [] none).run H) 4 4)
  refine posOK_ask (R := fun _ => false) (Ks := (· = none)) (L := 64)
    (st := fun _ : Unit => (none, ⟨startMsg [], by decide⟩)) (hinj := fun _ _ _ => rfl) (hst := fun _ => rfl)
    (oneSteps _) H [((), [fxItV])] () [fxItV] List.mem_cons_self none hR.pfx 0 _ n2 n4 ?_ n5
  refine ((askOps_pfx _ _ _ _ _ _).map _).trans ?_
  rw [n3, flatMap_oneSteps, show idxOps 4 = List.replicate 1 Op.squeeze from rfl]
  exact List.prefix_refl _

/-- **At the zero oracle the fixture's log**: the start query, the positions' squeeze query `fxQ none`. -/
theorem fxIdx_log0 :
    (fxIdx.runLog (fun _ => zeroDig)).2
      = [((none, ⟨startMsg [], by decide⟩), zeroDig), (fxQ none, zeroDig)] := by
  rfl

/-- **Failure fixture**: without the replay chain that log does NOT meet `PosOK` with no counted position (its squeeze
is a link of the forest). -/
theorem fxIdx_fail : ¬ PosOK fxForest (oneSteps _) (fun _ => zeroDig) [] ∅ [] (fxIdx.runLog (fun _ => zeroDig)).2 := by
  rw [fxIdx_log0]
  intro h
  rcases h 1 (fxQ none, zeroDig) rfl with h0 | hx | hR
  · rw [fxForest_some] at h0
    cases h0
  · simp at hx
  · obtain ⟨_, _, _, _, _, hj, _⟩ := hR
    simp at hj

/-- The component's non-vacuity (gate convention): at every oracle the fixture (a fresh transcript, then the
positions' squeeze) meets `PosOK` with no counted position through the asked operations' listing; at the zero oracle,
without the replay chain, it does not. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := QB 64 → Dig
  premises _ := True
  honestAccepts H := PosOK fxForest (oneSteps _) H [((), [fxItV])] ∅ [] (fxIdx.runLog H).2
    ∧ ¬ PosOK fxForest (oneSteps _) (fun _ => zeroDig) [] ∅ [] (fxIdx.runLog (fun _ => zeroDig)).2

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨fun _ => zeroDig, trivial, fxIdx_ok _, fxIdx_fail⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.TailRep
