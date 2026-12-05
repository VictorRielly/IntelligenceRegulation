/-
D102 step 7, J7 closure, toward `TermPos.TailPos` (the tower chain's own `PosOK`): **the key-filtered replay
algebra**. The tower chain interleaves its transcript queries (under `kOpen`, a key of `Ks`) with Merkle queries (under
tag keys, outside `Ks` by key separation); `SrcSkip.RepP` asks the WHOLE log to be a transcript replay, which fails
there. Here the replay is asked of the log's entries under `Ks` keys only:

* `fKs` (the entries under a key of `Ks`), `fKs_append`, **`posOK_filterKs`**: on J's forest a log meets `PosOK` with
  no counted position as soon as its `Ks`-filtered sublist does (the other entries are non-links,
  `ForestJ.forestJ_ldec_none`; a replayed step's earlier chain queries stay in the longer prefix);
* `jOpsOC_allQ_key` (a transcript replay asks only at its transcript's key), **`RepPK`** (the `Ks`-entries of `x`'s
  log replay a prefix of `ops` from `t`; all of them when `ok`), `repPK_of_repP` (a transcript replay under a key of
  `Ks`), **`repPK_bind`** (composition, as `SrcSkip.repP_bind`), **`repPK_skip`** (a step asking only outside `Ks`
  adds nothing), `repPK_congr`;
* **`posOK_repPK`**: a `RepPK` replay from a transcript at position `m` of a listed chain whose next items are `ops`'
  items meets `PosOK` with NO counted position (`VPos.jOpsOC_posOK` on the filtered log, then `posOK_filterKs`).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): on `ForestJ.fxForest` (keys `(· = none)`), the fixture `fxMix` (the
fresh transcript, a query under the key `some zeroDig`, outside `Ks`, then one draw) meets `PosOK` with no counted
position at every oracle (`fxMix_ok`, through `repPK_skip`, `repPK_of_repP`, `posOK_repPK`, hence `posOK_filterKs`);
failure fixture: at the zero oracle its log is the start query, the outside query and `fxQ none` (`fxMix_log0`), and
without the replay chain it is not PosOK (`fxMix_fail`, the draw is a link).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.TermPos

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.TailKs

open ZK60 ZK60.Sound ZK60.Exec ZK60.B6b.TowerExec ZK60.J ZK60.J.Run
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS
open ZK60.Lib.SegmentRun.JRunSoundClosure.ChgJ (RepAt)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ
open ZK60.Lib.SegmentRun.JRunSoundClosure.VPos
open ZK60.Lib.SegmentRun.JRunSoundClosure.Replay (jcNewOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SrcSkip (RepP take_len_app take_pfx jOpsOC_log_app jOpsOC_run_app
  opItems_take)
open ZK60.Lib.SegmentRun.JRunSoundClosure.KeysQ (AllQ allQ_log)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermPrim (jcDrawFieldsOC)
open ZK60.Lib (oneSteps)

/-! ## 1. The filtered log and `PosOK` -/

section Filt

variable {L : ℕ} {R : List UInt8 → Bool} (Ks : Option Dig → Prop) [DecidablePred Ks] {ι : Type}
  {st : ι → QB L} {hinj : Function.Injective st} {hst : ∀ c, decodeLink (st c).2.1 = none}

/-- **The log's entries under a key of `Ks`.** -/
def fKs (LV : List (QB L × Dig)) : List (QB L × Dig) := LV.filter (fun e => decide (Ks e.1.1))

theorem fKs_append (a b : List (QB L × Dig)) : fKs Ks (a ++ b) = fKs Ks a ++ fKs Ks b := List.filter_append _ _

/-- **`PosOK` from the `Ks`-filtered log**: the other entries are non-links of the forest. -/
theorem posOK_filterKs (S : Steps (ItF R Ks L)) (H : QB L → Dig) (rep : List (ι × List (ItF R Ks L)))
    (P LV : List (QB L × Dig)) (h : PosOK (forestJ R Ks L st hinj hst) S H rep ∅ P (fKs Ks LV)) :
    PosOK (forestJ R Ks L st hinj hst) S H rep ∅ P LV := by
  intro t e he
  by_cases hk : Ks e.1.1
  · obtain ⟨ht, hte⟩ := List.getElem?_eq_some_iff.mp he
    have hsplit : LV = LV.take t ++ e :: LV.drop (t + 1) := by
      conv_lhs => rw [← List.take_append_drop t LV]
      rw [List.drop_eq_getElem_cons ht, hte]
    have hf : fKs Ks LV = fKs Ks (LV.take t) ++ e :: fKs Ks (LV.drop (t + 1)) := by
      conv_lhs => rw [hsplit]
      rw [fKs_append]
      simp only [fKs, List.filter_cons, hk, decide_true, ↓reduceIte]
    have he' : (fKs Ks LV)[(fKs Ks (LV.take t)).length]? = some e := by
      rw [hf, List.getElem?_append_right (le_refl _), Nat.sub_self]
      rfl
    rcases h _ e he' with h0 | hx | hR
    · exact Or.inl h0
    · simp at hx
    · refine Or.inr (Or.inr (repAt_mono _ S H (fun _ hp => hp) ?_ hR))
      intro z hz
      rw [hf, List.take_left' rfl, List.map_append] at hz
      rw [List.map_append]
      rcases List.mem_append.mp hz with h1 | h1
      · exact List.mem_append_left _ h1
      · refine List.mem_append_right _ ?_
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h1
        exact List.mem_map_of_mem (List.mem_of_mem_filter hy)
  · exact Or.inl (forestJ_ldec_none e.1 hk)

end Filt

/-! ## 2. The key-filtered replay -/

section RepK

variable {L : ℕ} (Ks : Option Dig → Prop) [DecidablePred Ks] {α β : Type} (H : QB L → Dig)

/-- **A transcript replay asks only at its transcript's key.** -/
theorem jOpsOC_allQ_key : ∀ (t : Tr) (ops : List Op), AllQ (fun z : QB L => z.1 = t.key) (jOpsOC (L := L) t ops)
  | t, [] => trivial
  | t, .absorb l x :: ops => by
    rw [jOpsOC]
    split_ifs
    · exact ⟨rfl, fun d => jOpsOC_allQ_key { t with state := d } ops⟩
    · exact jOpsOC_allQ_key { t with state := zeroDig } ops
  | t, .squeeze :: ops => by
    rw [jOpsOC]
    split_ifs
    · exact ⟨rfl, fun d => jOpsOC_allQ_key { t with state := d, counter := t.counter + 1 } ops⟩
    · exact jOpsOC_allQ_key { t with state := zeroDig, counter := t.counter + 1 } ops

/-- Under a key of `Ks`, a transcript replay's log is its own filtered log. -/
theorem fKs_jOps (t : Tr) (hK : Ks t.key) (ops : List Op) :
    fKs Ks ((jOpsOC (L := L) t ops).runLog H).2 = ((jOpsOC t ops).runLog H).2 := by
  refine List.filter_eq_self.mpr fun e he => ?_
  have h := allQ_log H (jOpsOC_allQ_key t ops) e he
  simp only [decide_eq_true_eq]
  rw [h]
  exact hK

/-- **The key-filtered replay**: the entries of `x`'s log under a key of `Ks` are the log of `jOpsOC t` of a prefix of
`ops`; when `ok` holds of `x`'s value, of all of `ops`, and `out` of its value is the transcript after them. -/
structure RepPK (x : OC (QB L) Dig α) (t : Tr) (ops : List Op) (ok : α → Prop) (out : α → Tr) : Prop where
  pfx : ∃ n, fKs Ks (x.runLog H).2 = ((jOpsOC t (ops.take n)).runLog H).2
  full : ok (x.run H) → fKs Ks (x.runLog H).2 = ((jOpsOC t ops).runLog H).2 ∧ out (x.run H) = (jOpsOC t ops).run H

/-- **A transcript replay under a key of `Ks`.** -/
theorem repPK_of_repP {x : OC (QB L) Dig α} {t : Tr} {ops : List Op} {ok : α → Prop} {out : α → Tr}
    (hK : Ks t.key) (hx : RepP H x t ops ok out) : RepPK Ks H x t ops ok out := by
  refine ⟨?_, fun h => ?_⟩
  · obtain ⟨n, hn⟩ := hx.pfx
    exact ⟨n, by rw [hn, fKs_jOps Ks H t hK]⟩
  · obtain ⟨h1, h2⟩ := hx.full h
    exact ⟨by rw [h1, fKs_jOps Ks H t hK], h2⟩

/-- **Sequential composition** (as `SrcSkip.repP_bind`). -/
theorem repPK_bind {x : OC (QB L) Dig α} {f : α → OC (QB L) Dig β} {t : Tr} {ops1 ops2 : List Op}
    {ok1 : α → Prop} {out1 : α → Tr} {ok2 : β → Prop} {out2 : β → Tr} (hx : RepPK Ks H x t ops1 ok1 out1)
    (hf : ok1 (x.run H) → RepPK Ks H (f (x.run H)) (out1 (x.run H)) ops2 ok2 out2)
    (hn : ¬ ok1 (x.run H) → fKs Ks ((f (x.run H)).runLog H).2 = [] ∧ ¬ ok2 ((f (x.run H)).run H)) :
    RepPK Ks H (x.bind f) t (ops1 ++ ops2) ok2 out2 := by
  have hlog : fKs Ks ((x.bind f).runLog H).2 = fKs Ks (x.runLog H).2 ++ fKs Ks ((f (x.run H)).runLog H).2 := by
    rw [OC.runLog_bind, fKs_append]
  have hrun : (x.bind f).run H = (f (x.run H)).run H := OC.run_bind H x f
  by_cases h1 : ok1 (x.run H)
  · obtain ⟨hl1, ho1⟩ := hx.full h1
    obtain ⟨⟨n, hn2⟩, hf2⟩ := hf h1
    refine ⟨⟨ops1.length + n, ?_⟩, fun h2 => ?_⟩
    · rw [hlog, hl1, hn2, ho1, take_len_app, jOpsOC_log_app]
    · rw [hrun] at h2 ⊢
      obtain ⟨hl2, ho2⟩ := hf2 h2
      rw [ho1] at hl2 ho2
      exact ⟨by rw [hlog, hl1, hl2, jOpsOC_log_app], by rw [ho2, jOpsOC_run_app]⟩
  · obtain ⟨n, hn1⟩ := hx.pfx
    obtain ⟨hz, hno⟩ := hn h1
    obtain ⟨m, hm⟩ := take_pfx ops1 ops2 n
    refine ⟨⟨m, ?_⟩, fun h2 => absurd (by rw [hrun] at h2; exact h2) hno⟩
    rw [hlog, hz, List.append_nil, hn1, hm]

/-- **A step asking only outside `Ks` adds nothing** to the filtered log. -/
theorem repPK_skip {x : OC (QB L) Dig α} {f : α → OC (QB L) Dig β} {t : Tr} {ops : List Op} {ok : β → Prop}
    {out : β → Tr} (hx : AllQ (fun z : QB L => ¬ Ks z.1) x) (hf : RepPK Ks H (f (x.run H)) t ops ok out) :
    RepPK Ks H (x.bind f) t ops ok out := by
  have hx0 : fKs Ks (x.runLog H).2 = [] :=
    List.filter_eq_nil_iff.mpr fun e he => by
      simp only [decide_eq_true_eq]
      exact allQ_log H hx e he
  have hlog : fKs Ks ((x.bind f).runLog H).2 = fKs Ks ((f (x.run H)).runLog H).2 := by
    rw [OC.runLog_bind, fKs_append, hx0, List.nil_append]
  have hrun : (x.bind f).run H = (f (x.run H)).run H := OC.run_bind H x f
  refine ⟨?_, fun h => ?_⟩
  · obtain ⟨n, hn⟩ := hf.pfx
    exact ⟨n, hlog.trans hn⟩
  · rw [hrun] at h ⊢
    obtain ⟨h1, h2⟩ := hf.full h
    exact ⟨hlog.trans h1, h2⟩

theorem repPK_congr {x : OC (QB L) Dig α} {t : Tr} {ops ops' : List Op} {ok : α → Prop} {out : α → Tr}
    (h : ops = ops') (hx : RepPK Ks H x t ops ok out) : RepPK Ks H x t ops' ok out :=
  h ▸ hx

end RepK

/-! ## 3. `PosOK` from a key-filtered replay -/

section Pos

variable {L : ℕ} {α : Type} {R : List UInt8 → Bool} {Ks : Option Dig → Prop} [DecidablePred Ks] {ι : Type}
  {st : ι → QB L} {hinj : Function.Injective st} {hst : ∀ c, decodeLink (st c).2.1 = none}

/-- **THE KEY-FILTERED REPLAY ON THE FOREST**: a `RepPK` replay from a transcript at position `m` of a listed chain whose
next items are `ops`' items asks only non-links and replayed steps (no counted position). -/
theorem posOK_repPK (S : Steps (ItF R Ks L)) (H : QB L → Dig) (rep : List (ι × List (ItF R Ks L))) (c : ι)
    (hds : List (ItF R Ks L)) (hc : (c, hds) ∈ rep) (k : Option Dig) {x : OC (QB L) Dig α} {t : Tr} {ops : List Op}
    {ok : α → Prop} {out : α → Tr} (hx : RepPK Ks H x t ops ok out) (m : ℕ) (P : List (QB L × Dig)) (hk : t.key = k)
    (hs : t.state = ((forestJ R Ks L st hinj hst).toEnc c).lastD H
      (((forestJ R Ks L st hinj hst).toEnc c).chainFrom H [] ((hds.flatMap S.items).take m)))
    (hpfx : (ZK60.Exec.opItems t.counter ops).map (NIt.std k)
      <+: ((hds.flatMap S.items).drop m).map (fun x => x.1.1))
    (hpre : ∀ z ∈ OC.queries H (((forestJ R Ks L st hinj hst).toEnc c).chainOC ((hds.flatMap S.items).take m)),
      z ∈ P.map Prod.fst) :
    PosOK (forestJ R Ks L st hinj hst) S H rep ∅ P (x.runLog H).2 := by
  refine posOK_filterKs Ks S H rep P _ ?_
  obtain ⟨n, hn⟩ := hx.pfx
  rw [hn]
  exact (jOpsOC_posOK S H rep c hds hc k _ t m P hk hs
    (((opItems_take t.counter ops n).map _).trans hpfx) hpre).1

end Pos

/-! ## Non-vacuity -/

section NonVac

/-- The fixture's outside query: `fxQ (some zeroDig)` (key `some zeroDig`, outside `Ks := (· = none)`). -/
def fxOut : OC (QB 64) Dig Unit := .ask (fxQ (some zeroDig)) fun _ => .ret ()

theorem fxOut_allQ : AllQ (fun z : QB 64 => ¬ (· = none) z.1) fxOut :=
  ⟨by simp [fxQ, fxIt, NIt.nkey], fun _ => trivial⟩

/-- The fixture: the fresh transcript of the empty domain (key `none`), the outside query, then one draw. -/
def fxMix : OC (QB 64) Dig (Option (List Fp2 × Tr)) :=
  (jcNewOC (L := 64) [] none).bind fun t => fxOut.bind fun _ => jcDrawFieldsOC t 1 true

/-- **The fixture meets `PosOK` with no counted position at every oracle**: the outside query is a non-link, the draw a
replayed step of the root's one-item chain (`repPK_skip`, `repPK_of_repP`, `posOK_repPK`). -/
theorem fxMix_ok (H : QB 64 → Dig) :
    PosOK fxForest (oneSteps _) H [((), [fxItV])] ∅ [] (fxMix.runLog H).2 := by
  obtain ⟨n1, n2, n3, n4, n5⟩ := jcNewOC_posOK (R := fun _ => false) (Ks := (· = none)) (L := 64)
    (st := fun _ : Unit => (none, ⟨startMsg [], by decide⟩)) (hinj := fun _ _ _ => rfl) (hst := fun _ => rfl)
    (oneSteps _) H [((), [fxItV])] () [fxItV] [] none (by decide) rfl []
  refine TermPos.posOK_bind0 fxForest (oneSteps _) H _ _ n1 ?_
  have hR : RepPK (· = none) H (fxOut.bind fun _ => jcDrawFieldsOC ((jcNewOC (L := 64) [] none).run H) 1 true)
      ((jcNewOC (L := 64) [] none).run H) (List.replicate 1 Op.squeeze) (fun o => o.isSome = true)
      (fun o => (o.map Prod.snd).getD ((jcNewOC (L := 64) [] none).run H)) :=
    repPK_skip (· = none) H fxOut_allQ (repPK_of_repP (· = none) H n2
      (TermPos.repP_drawFields H ((jcNewOC (L := 64) [] none).run H) 1 true))
  have hpfx : (ZK60.Exec.opItems ((jcNewOC (L := 64) [] none).run H).counter (List.replicate 1 Op.squeeze)).map
      (NIt.std none) <+: (([fxItV].flatMap (oneSteps _).items).drop 0).map (fun x => x.1.1) := by
    rw [n3, ZK60.Lib.flatMap_oneSteps]
    exact List.prefix_refl _
  exact posOK_repPK (R := fun _ => false) (Ks := (· = none)) (L := 64)
    (st := fun _ : Unit => (none, ⟨startMsg [], by decide⟩)) (hinj := fun _ _ _ => rfl) (hst := fun _ => rfl)
    (oneSteps _) H [((), [fxItV])] () [fxItV] List.mem_cons_self none hR 0 _ n2 n4 hpfx n5

/-- **At the zero oracle the fixture's log**: the start query, the outside query, the squeeze query `fxQ none`. -/
theorem fxMix_log0 :
    (fxMix.runLog (fun _ => zeroDig)).2
      = [((none, ⟨startMsg [], by decide⟩), zeroDig), (fxQ (some zeroDig), zeroDig), (fxQ none, zeroDig)] := by
  rfl

/-- **Failure fixture**: without the replay chain that log does NOT meet `PosOK` with no counted position (its draw is
a link of the forest). -/
theorem fxMix_fail : ¬ PosOK fxForest (oneSteps _) (fun _ => zeroDig) [] ∅ [] (fxMix.runLog (fun _ => zeroDig)).2 := by
  rw [fxMix_log0]
  intro h
  rcases h 2 (fxQ none, zeroDig) rfl with h0 | hx | hR
  · rw [fxForest_some] at h0
    cases h0
  · simp at hx
  · obtain ⟨_, _, _, _, _, hj, _⟩ := hR
    simp at hj

/-- The component's non-vacuity (gate convention): at every oracle the fixture (an outside query between the fresh
transcript and its draw) meets `PosOK` with no counted position; at the zero oracle, without the replay chain, not. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := QB 64 → Dig
  premises _ := True
  honestAccepts H := PosOK fxForest (oneSteps _) H [((), [fxItV])] ∅ [] (fxMix.runLog H).2
    ∧ ¬ PosOK fxForest (oneSteps _) (fun _ => zeroDig) [] ∅ [] (fxMix.runLog (fun _ => zeroDig)).2

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨fun _ => zeroDig, trivial, fxMix_ok _, fxMix_fail⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.TailKs
