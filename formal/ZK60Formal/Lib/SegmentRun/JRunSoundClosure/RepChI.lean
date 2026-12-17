/-
Profile J v2 (D109), D105's own-query route (3), step (b') (the coordinator's ruling on the reduction lane's FINDING 28):
**a replay whose log is the verifier's hashing of a prefix of the kind's chain is the chain (`ReplayChain`)**, and the
kinds' events at two stage provers that agree on an event transfer.

`FDoomB.ReplayChain` (no off-chain link query after the adversary, `nX = 0`) is what `FDoomK.FirstKind.prob_le_bind_rc`
needs. Here it is reduced to a fact about the replay's LOG alone:

* **`rc_of_chainOC`** (any chain encoding): if, at every oracle, the replay's log is empty or is the log of the verifier's
  hashing `C.chainOC` of a prefix of the realized chain's items (read off the stage prover's output), the replay is the
  chain: its start query is no link (`ldec_start`), and its entry `m + 1` asks item `m`'s link with the chain of the first
  `m` items, whose queries it asked before (`FSPathWide`'s `chainOC_runLog_succ`, `chainOC_runLog_take_fst`);
* **`jOps_log_chainOCFrom`**, **`repOps_log`** (the code's chain on `QB L`, `chainEncB`): the fresh keyed transcript
  followed by `jOpsOC` of operations `os` logs exactly `chainOC` of items whose values are `Exec.opItems 0 os` (each item of
  `ItB L` fits `L`, so every operation is asked);
* `onChain_of_idx` (an entry of the verifier's hashing is on the chain once the entries before it are logged) and
  **`hoff_of_split`**: if the replay's log is a prefix of the verifier's hashing with a block `M` inserted, the
  off-chain positions lie among `M`'s link entries (indexed by `E`), so `hoff` holds at `nX = |E|` (the stage provers at
  S insert the position tag's two squeeze peeks and the decoders' tag-keyed queries);
* `chainFrom_fst`, **`kr_items`**: a kind's chain items are the items of its transcript (`KindRun.htr`);
* **`rc_kind`**: for a kind on the code's chain, `ReplayChain` follows from "the replay's log is empty or is the fresh
  transcript and `jOpsOC` of operations `os` whose items are a prefix of the kind's transcript items";
* **`hoff_kind`**: the same with an inserted block, giving `hoff` at `nX = |E|`;
* `ev_congr`, **`FirstKind.prob_le_twin`**: on an event `P` where the replay `R` and its twin `R'` have the same log and
  value, `Pr[P ∧ K.Ev (A.bind R)] ≤ bndB K qa qR 0` from `ReplayChain` of the twin.

Named premises: the replay-log shape `h` (a fact about the replay computation, proved for each twin), `hC` (the kind's
chain encoding is the code's), the agreement `hag` and budget `hRb`. None carries a conclusion.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): on `FSChain.smallChain` the zero-query adversary of `[true]` followed by
the replay that hashes the realized chain (`fxRV`) meets the log premise and is the chain (`fx_rv_rc`, through
`rc_of_chainOC`); failure control: `FDoomB.fx_rc_fail` (a replay asking an off-chain link is not the chain).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FDoomK
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.Replay
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SrcSkip
import ZK60Formal.FSPathWide
import ZK60Formal.RunChainSched
import ZK60Formal.AssembleClassify
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.RepChI

open ZK60 ZK60.Sound ZK60.Exec ZK60.ProtocolClassify ZK60.J.Run
open ZK60.Lib.SegmentRun.JRunSoundClosure.FDoomB (OnChain OffAt ReplayChain fxRBad fx_rc_fail)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FDoomK (bndB FirstKind.prob_le_bind_rc)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Replay (jcNewOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SrcSkip (jOpsOC_log_app)
open scoped ENNReal

/-! ## 1. A replay whose log is the verifier's hashing of a chain prefix is the chain -/

section Gen

variable {It Q D : Type} (C : ChainEnc It Q D)

/-- **The replay is the chain when its log is the verifier's hashing of a prefix of the realized chain.** -/
theorem rc_of_chainOC (S : Steps It) {α β : Type} (heads : β → List It) (A : OC Q D α) (R : α → OC Q D β)
    (h : ∀ H : Q → D, ((R (A.run H)).runLog H).2 = [] ∨ ∃ n, ((R (A.run H)).runLog H).2
      = ((C.chainOC (((heads ((A.bind R).run H)).flatMap S.items).take n)).runLog H).2) :
    ReplayChain C S heads A R := by
  rintro H t ⟨hle, y, e2, p, hyt, -, -, hdec, hnot⟩
  have hlog : ((A.bind R).runLog H).2 = (A.runLog H).2 ++ ((R (A.run H)).runLog H).2 := OC.runLog_bind H A R
  obtain ⟨j, rfl⟩ : ∃ j, t = (A.runLog H).2.length + j := ⟨t - (A.runLog H).2.length, by omega⟩
  have hyt' : ((R (A.run H)).runLog H).2[j]? = some (y, e2) := by
    rw [hlog, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left] at hyt
    exact hyt
  have htake : ((A.bind R).runLog H).2.take ((A.runLog H).2.length + j)
      = (A.runLog H).2 ++ ((R (A.run H)).runLog H).2.take j := by
    rw [hlog, List.take_append, List.take_of_length_le (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  rcases h H with h0 | ⟨n, hn⟩
  · rw [h0] at hyt'
    simp at hyt'
  rw [hn] at hyt'
  cases j with
  | zero =>
    have h0 := C.chainOC_runLog_zero H (((heads ((A.bind R).run H)).flatMap S.items).take n)
    rw [hyt'] at h0
    have hy : y = C.start := by simpa using h0
    rw [hy, C.ldec_start] at hdec
    cases hdec
  | succ m =>
    have hlen : m < (((heads ((A.bind R).run H)).flatMap S.items).take n).length := by
      have hl := C.chainOC_runLog_length H (((heads ((A.bind R).run H)).flatMap S.items).take n)
      have hlt : m + 1 < ((C.chainOC (((heads ((A.bind R).run H)).flatMap S.items).take n)).runLog H).2.length := by
        by_contra hc
        rw [List.getElem?_eq_none (by omega)] at hyt'
        cases hyt'
      omega
    have hmn : m < n := by
      rw [List.length_take] at hlen
      omega
    have hmi : m < ((heads ((A.bind R).run H)).flatMap S.items).length := by
      rw [List.length_take] at hlen
      omega
    have hy := C.chainOC_runLog_succ H (((heads ((A.bind R).run H)).flatMap S.items).take n) m hlen
    rw [hyt'] at hy
    have hy' : y = C.link (C.lastD H (C.chainFrom H [] (((heads ((A.bind R).run H)).flatMap S.items).take m)))
        ((heads ((A.bind R).run H)).flatMap S.items)[m] := by
      have hy2 : y = C.link (C.lastD H (C.chainFrom H []
          ((((heads ((A.bind R).run H)).flatMap S.items).take n).take m)))
          (((heads ((A.bind R).run H)).flatMap S.items).take n)[m] := by
        simpa using hy
      rw [hy2, List.take_take, min_eq_left hmn.le, List.getElem_take]
    apply hnot
    refine ⟨m, ((heads ((A.bind R).run H)).flatMap S.items)[m], List.getElem?_eq_getElem hmi, hy', fun z hz => ?_⟩
    rw [htake, List.map_append]
    refine List.mem_append_right _ ?_
    have hq := C.chainOC_runLog_take_fst H (((heads ((A.bind R).run H)).flatMap S.items).take n) m hlen
    rw [List.take_take, min_eq_left hmn.le] at hq
    rw [hn, hq]
    simpa using hz

/-- **An entry of the verifier's hashing is on the chain** once the entries before it are logged: entry `k` of
`chainOC (its.take n)`'s log, a link query, is the link of item `k - 1` of `its` with that chain. -/
theorem onChain_of_idx (H : Q → D) (its : List It) (n k : ℕ) (y : Q) (e2 : D) (p : D × It) (P' : List (Q × D))
    (hk : ((C.chainOC (its.take n)).runLog H).2[k]? = some (y, e2)) (hdec : C.ldec y = some p)
    (hpre : ∀ z ∈ ((((C.chainOC (its.take n)).runLog H).2).take k).map Prod.fst, z ∈ P'.map Prod.fst) :
    OnChain C H its P' y := by
  cases k with
  | zero =>
    have h0 := C.chainOC_runLog_zero H (its.take n)
    rw [hk] at h0
    have hy : y = C.start := by simpa using h0
    rw [hy, C.ldec_start] at hdec
    cases hdec
  | succ m =>
    have hlen : m < (its.take n).length := by
      have hl := C.chainOC_runLog_length H (its.take n)
      have hlt : m + 1 < ((C.chainOC (its.take n)).runLog H).2.length := by
        by_contra hc
        rw [List.getElem?_eq_none (by omega)] at hk
        cases hk
      omega
    have hmn : m < n := by
      rw [List.length_take] at hlen
      omega
    have hmi : m < its.length := by
      rw [List.length_take] at hlen
      omega
    have hy := C.chainOC_runLog_succ H (its.take n) m hlen
    rw [hk] at hy
    have hy' : y = C.link (C.lastD H (C.chainFrom H [] (its.take m))) its[m] := by
      have hy2 : y = C.link (C.lastD H (C.chainFrom H [] ((its.take n).take m))) (its.take n)[m] := by
        simpa using hy
      rw [hy2, List.take_take, min_eq_left hmn.le, List.getElem_take]
    refine ⟨m, its[m], List.getElem?_eq_getElem hmi, hy', fun z hz => hpre z ?_⟩
    have hq := C.chainOC_runLog_take_fst H (its.take n) m hlen
    rw [List.take_take, min_eq_left hmn.le] at hq
    rw [hq]
    simpa using hz

/-- **A replay whose log is a prefix of the verifier's hashing with an inserted block `M`**: the off-chain positions
after the adversary lie among the inserted block's link entries, indexed by `E` (`hoff` of `FDoomK.prob_le_bind` at
`nX = |E|`). The empty log is allowed. -/
theorem hoff_of_split (S : Steps It) {α β : Type} (heads : β → List It) (A : OC Q D α) (R : α → OC Q D β)
    (nX : ℕ)
    (h : ∀ H : Q → D, ((R (A.run H)).runLog H).2 = [] ∨ ∃ (n : ℕ) (P M P2 : List (Q × D)) (E : Finset ℕ),
      ((R (A.run H)).runLog H).2 = P ++ M ++ P2
        ∧ P ++ P2 = ((C.chainOC (((heads ((A.bind R).run H)).flatMap S.items).take n)).runLog H).2
        ∧ E.card ≤ nX ∧ ∀ (i : ℕ) (e : Q × D), M[i]? = some e → C.ldec e.1 ≠ none → i ∈ E) :
    ∀ H : Q → D, ∃ F : Finset ℕ, F.card ≤ nX ∧ ∀ t, OffAt C S heads A R H t → t ∈ F := by
  intro H
  have hlog : ((A.bind R).runLog H).2 = (A.runLog H).2 ++ ((R (A.run H)).runLog H).2 := OC.runLog_bind H A R
  rcases h H with h0 | ⟨n, P, M, P2, E, hR, hch, hE, hM⟩
  · refine ⟨∅, Nat.zero_le _, ?_⟩
    rintro t ⟨hle, y, e2, p, hyt, -⟩
    rw [hlog, h0, List.append_nil, List.getElem?_eq_none hle] at hyt
    cases hyt
  refine ⟨E.image (fun i => (A.runLog H).2.length + P.length + i), Finset.card_image_le.trans hE, ?_⟩
  rintro t ⟨hle, y, e2, p, hyt, -, -, hdec, hnot⟩
  obtain ⟨j, rfl⟩ : ∃ j, t = (A.runLog H).2.length + j := ⟨t - (A.runLog H).2.length, by omega⟩
  have hyt' : ((R (A.run H)).runLog H).2[j]? = some (y, e2) := by
    rw [hlog, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left] at hyt
    exact hyt
  have htake : ((A.bind R).runLog H).2.take ((A.runLog H).2.length + j)
      = (A.runLog H).2 ++ ((R (A.run H)).runLog H).2.take j := by
    rw [hlog, List.take_append, List.take_of_length_le (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  set its := (heads ((A.bind R).run H)).flatMap S.items with hits
  rw [hR] at hyt' htake
  by_cases hj1 : j < P.length
  · exfalso
    apply hnot
    refine onChain_of_idx C H its n j y e2 p _ ?_ hdec ?_
    · rw [← hch, List.getElem?_append_left hj1]
      rw [List.append_assoc, List.getElem?_append_left hj1] at hyt'
      exact hyt'
    · intro z hz
      rw [htake, List.map_append]
      refine List.mem_append_right _ ?_
      rw [← hch, List.take_append_of_le_length hj1.le] at hz
      rw [List.append_assoc, List.take_append_of_le_length hj1.le]
      exact hz
  by_cases hj2 : j < P.length + M.length
  · have hi : M[j - P.length]? = some (y, e2) := by
      rw [List.append_assoc, List.getElem?_append_right (by omega), List.getElem?_append_left (by omega)] at hyt'
      exact hyt'
    have hin := hM _ _ hi (by rw [hdec]; exact Option.some_ne_none _)
    exact Finset.mem_image.mpr ⟨j - P.length, hin, by omega⟩
  · exfalso
    apply hnot
    obtain ⟨i, rfl⟩ : ∃ i, j = P.length + M.length + i := ⟨j - (P.length + M.length), by omega⟩
    refine onChain_of_idx C H its n (P.length + i) y e2 p _ ?_ hdec ?_
    · rw [← hch, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
      rw [List.getElem?_append_right (by simp), List.length_append, Nat.add_sub_cancel_left] at hyt'
      exact hyt'
    · intro z hz
      rw [htake, List.map_append]
      refine List.mem_append_right _ ?_
      rw [← hch, List.take_append, List.take_of_length_le (Nat.le_add_right _ _), Nat.add_sub_cancel_left] at hz
      rw [List.take_append, List.take_of_length_le (by simp), List.length_append,
        show P.length + M.length + i - (P.length + M.length) = i by omega, List.map_append, List.map_append]
      rw [List.map_append] at hz
      rcases List.mem_append.mp hz with hz | hz
      · exact List.mem_append_left _ (List.mem_append_left _ hz)
      · exact List.mem_append_right _ hz

/-- The items of a chain hashed from `τ` are `τ`'s followed by the new ones. -/
theorem chainFrom_fst (H : Q → D) : ∀ (τ : List (It × D)) (its : List It),
    (C.chainFrom H τ its).map Prod.fst = τ.map Prod.fst ++ its
  | τ, [] => by simp [ChainEnc.chainFrom]
  | τ, it :: its => by
    rw [ChainEnc.chainFrom, chainFrom_fst H _ its]
    simp

end Gen

/-! ## 2. The fresh transcript and `jOpsOC` log the verifier's hashing of the code's chain -/

section Ops

variable {L : ℕ} (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
  (hL : (startMsg domain).length ≤ L)

theorem runLog_ask_snd {I O α : Type} (f : I → O) (i : I) (k : O → OC I O α) :
    ((OC.ask i k).runLog f).2 = (i, f i) :: ((k (f i)).runLog f).2 := rfl

/-- **`jOpsOC` logs the verifier's hashing**: from a transcript under the chain's key whose state is the chain's last
digest, `jOpsOC` of operations whose items are `its`' values logs `chainOCFrom` of `its`. -/
theorem jOps_log_chainOCFrom (H : QB L → Dig) (d0 : Dig) :
    ∀ (ops : List Op) (t : Tr) (τ : List (ItB L × Dig)) (its : List (ItB L)), t.key = key →
      (τ.getLast?.map Prod.snd).getD d0 = t.state → its.map Subtype.val = Exec.opItems t.counter ops →
      ((jOpsOC t ops).runLog H).2 = (((chainEncB key domain hs L hL).chainOCFrom d0 τ its).runLog H).2
  | [], t, τ, its, _, _, hits => by
    have hn : its = [] := List.map_eq_nil_iff.mp hits
    subst hn
    rw [ZK60.J.Run.jOpsOC.eq_1]
    rfl
  | .absorb l x :: ops, t, τ, its, hk, hd, hits => by
    cases its with
    | nil => simp [Exec.opItems] at hits
    | cons it its =>
      simp only [List.map_cons, Exec.opItems, List.cons.injEq] at hits
      obtain ⟨h1, h2⟩ := hits
      have hlen : (absorbMsg t.state l x).length ≤ L := by
        have hm := (TItem.msg_length t.state it.1).trans_le it.2.2
        rwa [h1] at hm
      have hq : ((t.key, ⟨absorbMsg t.state l x, hlen⟩) : QB L)
          = (chainEncB key domain hs L hL).link ((τ.getLast?.map Prod.snd).getD d0) it := by
        rw [hd, hk]
        refine Prod.ext rfl (Subtype.ext ?_)
        show absorbMsg t.state l x = it.1.msg t.state
        rw [h1]
        rfl
      rw [ZK60.J.Run.jOpsOC.eq_2, dif_pos hlen, ChainEnc.chainOCFrom, runLog_ask_snd, runLog_ask_snd, hq]
      congr 1
      exact jOps_log_chainOCFrom H d0 ops _ _ its hk (by simp) h2
  | .squeeze :: ops, t, τ, its, hk, hd, hits => by
    cases its with
    | nil => simp [Exec.opItems] at hits
    | cons it its =>
      simp only [List.map_cons, Exec.opItems, List.cons.injEq] at hits
      obtain ⟨h1, h2⟩ := hits
      have hlen : (squeezeMsg t.state t.counter).length ≤ L := by
        have hm := (TItem.msg_length t.state it.1).trans_le it.2.2
        rwa [h1] at hm
      have hq : ((t.key, ⟨squeezeMsg t.state t.counter, hlen⟩) : QB L)
          = (chainEncB key domain hs L hL).link ((τ.getLast?.map Prod.snd).getD d0) it := by
        rw [hd, hk]
        refine Prod.ext rfl (Subtype.ext ?_)
        show squeezeMsg t.state t.counter = it.1.msg t.state
        rw [h1]
        rfl
      rw [ZK60.J.Run.jOpsOC.eq_3, dif_pos hlen, ChainEnc.chainOCFrom, runLog_ask_snd, runLog_ask_snd, hq]
      congr 1
      exact jOps_log_chainOCFrom H d0 ops _ _ its hk (by simp) h2

/-- **The fresh keyed transcript and `jOpsOC` of `os` log the verifier's hashing `chainOC` of `os`' items.** -/
theorem repOps_log (H : QB L → Dig) (os : List Op) (its : List (ItB L)) (hits : its.map Subtype.val = Exec.opItems 0 os) :
    (((jcNewOC domain key).bind fun tn => jOpsOC tn os).runLog H).2
      = (((chainEncB key domain hs L hL).chainOC its).runLog H).2 := by
  have hn : jcNewOC (L := L) domain key = .ask (key, ⟨startMsg domain, hL⟩) fun d => .ret ⟨d, 0, key⟩ := by
    unfold jcNewOC
    rw [dif_pos hL]
  rw [hn]
  show ((OC.ask (key, ⟨startMsg domain, hL⟩) fun d => (OC.ret (⟨d, 0, key⟩ : Tr)).bind fun tn => jOpsOC tn os).runLog
    H).2 = _
  rw [ChainEnc.chainOC, runLog_ask_snd, runLog_ask_snd]
  congr 1
  exact jOps_log_chainOCFrom key domain hs hL H _ os ⟨H (key, ⟨startMsg domain, hL⟩), 0, key⟩ [] its rfl rfl hits

end Ops

/-! ## 3. The kinds on the code's chain -/

section Kind

variable {Lq : ℕ} {β : Type} {tr : (QB Lq → Dig) → β → List (TItem × Dig)}

/-- **A kind's chain items are its transcript's items** (`KindRun.htr`). -/
theorem kr_items (K : KindRun tr) (G : QB Lq → Dig) (o : β) :
    ((K.RC.heads o).flatMap K.RC.S.items).map Subtype.val = (tr G o).map Prod.fst := by
  rw [← K.htr G o, RunChain.chain, cChain, List.map_map]
  have h := chainFrom_fst K.RC.C G [] ((K.RC.heads o).flatMap K.RC.S.items)
  rw [List.map_nil, List.nil_append] at h
  calc ((K.RC.heads o).flatMap K.RC.S.items).map Subtype.val
      = ((K.RC.C.chainFrom G [] ((K.RC.heads o).flatMap K.RC.S.items)).map Prod.fst).map Subtype.val := by rw [h]
    _ = _ := by rw [List.map_map]; rfl

/-- **THE REPLAY IS THE CHAIN, FOR A KIND ON THE CODE'S CHAIN**: if at every oracle the replay's log is empty, or is the
fresh keyed transcript followed by `jOpsOC` of operations `os` whose items are a prefix of the kind's transcript items at
the stage prover's output, the replay is the chain (`nX = 0`). -/
theorem rc_kind (K : KindRun tr) (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ Lq) (hC : K.RC.C = chainEncB key domain hs Lq hL) {α : Type}
    (A : OC (QB Lq) Dig α) (R : α → OC (QB Lq) Dig β)
    (h : ∀ H : QB Lq → Dig, ((R (A.run H)).runLog H).2 = [] ∨ ∃ os : List Op,
      ((R (A.run H)).runLog H).2 = (((jcNewOC domain key).bind fun tn => jOpsOC tn os).runLog H).2
        ∧ Exec.opItems 0 os <+: (tr H ((A.bind R).run H)).map Prod.fst) :
    ReplayChain K.toFirstKind.C K.toFirstKind.S K.toFirstKind.heads A R := by
  show ReplayChain K.RC.C K.RC.S K.RC.heads A R
  apply rc_of_chainOC
  intro H
  rcases h H with h0 | ⟨os, hlog, hpre⟩
  · exact Or.inl h0
  refine Or.inr ⟨(Exec.opItems 0 os).length, ?_⟩
  have hv : (((K.RC.heads ((A.bind R).run H)).flatMap K.RC.S.items).take (Exec.opItems 0 os).length).map Subtype.val
      = Exec.opItems 0 os := by
    rw [List.map_take, kr_items K H]
    exact (List.prefix_iff_eq_take.mp hpre).symm
  rw [hlog, hC]
  exact repOps_log key domain hs hL H os _ hv

/-- **The off-chain positions, for a kind on the code's chain**: if at every oracle the replay's log is empty, or is the
fresh keyed transcript and `jOpsOC` of `os1`, then an inserted block `M` whose link entries are indexed by `E`, then
`jOpsOC` of `os2` from the transcript after `os1`, with `os1 ++ os2`'s items a prefix of the kind's transcript items,
then the off-chain positions after the adversary number at most `|E| ≤ nX` (`hoff` of `FDoomK.prob_le_bind`). -/
theorem hoff_kind (K : KindRun tr) (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ Lq) (hC : K.RC.C = chainEncB key domain hs Lq hL) {α : Type}
    (A : OC (QB Lq) Dig α) (R : α → OC (QB Lq) Dig β) (nX : ℕ)
    (h : ∀ H : QB Lq → Dig, ((R (A.run H)).runLog H).2 = [] ∨ ∃ (os1 os2 : List Op) (M : List (QB Lq × Dig))
      (E : Finset ℕ),
      ((R (A.run H)).runLog H).2 = (((jcNewOC domain key).bind fun tn => jOpsOC tn os1).runLog H).2 ++ M
          ++ ((jOpsOC (((jcNewOC domain key).bind fun tn => jOpsOC tn os1).run H) os2).runLog H).2
        ∧ Exec.opItems 0 (os1 ++ os2) <+: (tr H ((A.bind R).run H)).map Prod.fst
        ∧ E.card ≤ nX ∧ ∀ (i : ℕ) (e : QB Lq × Dig), M[i]? = some e →
          (chainEncB key domain hs Lq hL).ldec e.1 ≠ none → i ∈ E) :
    ∀ H : QB Lq → Dig, ∃ F : Finset ℕ, F.card ≤ nX ∧
      ∀ t, OffAt K.toFirstKind.C K.toFirstKind.S K.toFirstKind.heads A R H t → t ∈ F := by
  show ∀ H : QB Lq → Dig, ∃ F : Finset ℕ, F.card ≤ nX ∧ ∀ t, OffAt K.RC.C K.RC.S K.RC.heads A R H t → t ∈ F
  apply hoff_of_split
  intro H
  rcases h H with h0 | ⟨os1, os2, M, E, hlog, hpre, hE, hM⟩
  · exact Or.inl h0
  refine Or.inr ⟨(Exec.opItems 0 (os1 ++ os2)).length, _, M, _, E, hlog, ?_, hE, fun i e hi hd => hM i e hi (by
    rw [← hC]; exact hd)⟩
  have hv : (((K.RC.heads ((A.bind R).run H)).flatMap K.RC.S.items).take (Exec.opItems 0 (os1 ++ os2)).length).map
      Subtype.val = Exec.opItems 0 (os1 ++ os2) := by
    rw [List.map_take, kr_items K H]
    exact (List.prefix_iff_eq_take.mp hpre).symm
  rw [hC, ← repOps_log key domain hs hL H (os1 ++ os2) _ hv, OC.runLog_bind, OC.runLog_bind, OC.run_bind,
    jOpsOC_log_app, List.append_assoc]


end Kind

/-! ## 4. Transfer between a replay and its twin -/

section Twin

variable {Lq : ℕ} {β : Type}

/-- A kind's event reads the prover's log and value only. -/
theorem ev_congr (K : FirstKind Lq β) (P P' : OC (QB Lq) Dig β) (G : QB Lq → Dig) (h : P.runLog G = P'.runLog G) :
    K.Ev P G ↔ K.Ev P' G := by
  have h1 : P.run G = P'.run G := by rw [← OC.runLog_fst, h, OC.runLog_fst]
  unfold FirstKind.Ev
  rw [h, h1]

/-- Two replays with the same log and value at the adversary's output give stage provers with the same log and value. -/
theorem bind_runLog_congr {α : Type} (A : OC (QB Lq) Dig α) (R R' : α → OC (QB Lq) Dig β) (G : QB Lq → Dig)
    (h : (R (A.run G)).runLog G = (R' (A.run G)).runLog G) : (A.bind R).runLog G = (A.bind R').runLog G := by
  refine Prod.ext ?_ ?_
  · rw [OC.runLog_fst, OC.runLog_fst, OC.run_bind, OC.run_bind, ← OC.runLog_fst, h, OC.runLog_fst]
  · rw [OC.runLog_bind, OC.runLog_bind, h]

/-- **THE KIND'S EVENT AT A REPLAY, ON AN EVENT WHERE ITS TWIN AGREES**: within `bndB K qa qR 0` when the twin is the
chain and asks at most `qR` queries. -/
theorem FirstKind.prob_le_twin (K : FirstKind Lq β) {α : Type} (A : OC (QB Lq) Dig α) (R R' : α → OC (QB Lq) Dig β)
    (P : (QB Lq → Dig) → Prop) (hag : ∀ G, P G → (R (A.run G)).runLog G = (R' (A.run G)).runLog G)
    (hrc : ReplayChain K.C K.S K.heads A R') (qa : ℕ) (hA : A.Bounded qa) (qR : ℕ) (hRb : ∀ a, (R' a).Bounded qR) :
    prH (fun G => P G ∧ K.Ev (A.bind R) G) ≤ bndB K qa qR 0 :=
  le_trans (prH_mono fun G hG => (ev_congr K _ _ G (bind_runLog_congr A R R' G (hag G hG.1))).mp hG.2)
    (FirstKind.prob_le_bind_rc K A R' hrc qa hA qR hRb)

end Twin

/-! ## 5. Non-vacuity -/

section Fix

open ZK60.Lib.FSChain

/-- The replay that hashes the realized chain (the verifier's own hashing of the output's head items). -/
def fxRV : List Bool → OC (Option (Fin 8 × Bool)) (Fin 8) (List Bool) := fun o =>
  (smallChain.chainOC ((smallHeads o).flatMap (oneSteps Bool).items)).bind fun _ => .ret o

theorem fx_rv_log (H : Option (Fin 8 × Bool) → Fin 8) :
    ((fxRV (zeroProver.run H)).runLog H).2
      = ((smallChain.chainOC (((smallHeads ((zeroProver.bind fxRV).run H)).flatMap (oneSteps Bool).items).take 1)).runLog
        H).2 := by
  rfl

/-- **The hashing replay meets the log premise and is the chain** (through `rc_of_chainOC`). -/
theorem fx_rv_rc : ReplayChain smallChain (oneSteps Bool) smallHeads zeroProver fxRV :=
  rc_of_chainOC smallChain (oneSteps Bool) smallHeads zeroProver fxRV fun H => Or.inr ⟨1, fx_rv_log H⟩

/-- The component's non-vacuity (gate convention): the log premise of `rc_of_chainOC` holds of the hashing replay on
`smallChain` (it asks the start query and the link of `true`, so its log is not empty), which is therefore the chain,
while a replay asking an off-chain link is not (failure control, `FDoomB.fx_rc_fail`). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Option (Fin 8 × Bool) → Fin 8
  premises H := ((fxRV (zeroProver.run H)).runLog H).2 ≠ []
    ∧ ((fxRV (zeroProver.run H)).runLog H).2
      = ((smallChain.chainOC (((smallHeads ((zeroProver.bind fxRV).run H)).flatMap (oneSteps Bool).items).take 1)).runLog
        H).2
  honestAccepts _ := ReplayChain smallChain (oneSteps Bool) smallHeads zeroProver fxRV
    ∧ ¬ ReplayChain smallChain (oneSteps Bool) smallHeads zeroProver fxRBad

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨zeroOracle, ⟨by simp [fxRV, ChainEnc.chainOC, OC.runLog, OC.bind], fx_rv_log zeroOracle⟩, fx_rv_rc, fx_rc_fail⟩

end Fix

end ZK60.Lib.SegmentRun.JRunSoundClosure.RepChI
