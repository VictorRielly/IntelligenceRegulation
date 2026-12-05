/-
D102 step 7, lane J7 tower soundness, bridge B4 second piece (D63, profile J `w16b6j-dev-v1`): **the first rung's
Fiat–Shamir bound `JFirst.first_fs` (`FirstFS.lean`) on J's nested hash chain `nestEncB` (`B6bFirstChain.lean`), with
its three chain premises (`StepsOK`, `hdat`, `hgy`) discharged**, and the reader mismatch of the lane record settled.

**The reader mismatch.** The run's source table (`evFirstSrc`, the cuts `cutsOf`) reads a root's absorption with
`absDigC (chainEncB key ..)`: a query of the block's own transcript (its key `key`) absorbing the root's 32 bytes under
any label. The nest's code items (`toTN`) forget an item's key, so a statement read off them cannot tell an absorb of
the block's transcript from one of a child transcript (keyed `K_open`, `K_joint`), and the run's reader recognises
only the former. Here the nest's items are read WITH their keys (`toTK`: a `std` absorb's label is prefixed by
`keyBytes` of its key, as `toTN` already does for a hand-off's data); a root named by an absorb under
`keyBytes key ++ lbl` with 32 bytes of data is then a `std` absorb of the block's transcript (`nestK_entry_std`), whose
query the run's reader reads as that root (`absDigC_nest_std`).

**What is defined and proved.**
* `keyBytes_append_inj`; **`toTK`** (the nest's items as code items, with keys; a squeeze's counter shifted by a
  per-key offset `off`, since every `new_tagged` transcript restarts its counter at `0` and the reader widths `W` are
  counter-indexed); **`stepsK`** (the nest's steps with widths read through `toTK`); **`stepsK_ok`** (`StepsOK` for the
  nest's steps `stepsK` (`stepsN` with widths read through `toTK`): the premise `hS` of `first_fs`); **`nestK_entry_std`** (an entry read as an
  absorb of 32 bytes under `keyBytes k ++ lbl` is the `std` absorb of the transcript keyed `k`, for EVERY label).
* `rootRd`, **`hdrRoot`** (the root a header names: the first of its first `s` entries absorbing 32 bytes under
  `keyBytes key ++ lbl`), `hdrRoot_mem`.
* `chain_item_link_mem` (generic: every item of a chain is linked by one of its queries), **`absDigC_nest_std`** (the
  run's reader reads a nest `std` absorb of the block's transcript as its data), `jfam_take_mem` (the first `s`
  entries of a step-family reading are the logged chain's).
* **`hroot_nest`**, **`hdat_nest`**: `first_fs`'s data premise `hdat` for the log-read table `datLog`/`uLog`
  (`FirstData.lean`) with the RUN's reader `absDigC (chainEncB key ..)`, on the nest chain from the block's start, for
  every statement reader `xOf₁` whose roots are named in the header's first `s ≤ a₁` entries (`haR`, `hhR`; `hdrRoot`
  meets them).
* `MsgSq`, `RdSq`, `rdSq_step`, `rdSq_foldl`, **`cRd_msg_sq`** (generic: a completed round's message is an absorb
  FOLLOWED by a squeeze among the entries read; a sharpening of `cRd_msg_mem`, `B6bFirstRoot.lean`);
  `zipItems_mem`, `stepItemN_kind`, **`jfam_msgSq_mem`** (on a step-family reading, an absorb followed by a squeeze
  is in the LOGGED chain: the one unlogged step of the family is all absorbs or all squeezes).
* **`hgy_nest`**: `first_fs`'s W2 premise `hgy` for the log-read W2 message `gYlog (absLbl lbl) …` at the round whose
  label is `keyBytes k ++ lbl` and whose message is the root's bytes.
* **`first_fs_nest`**: `first_fs` at `C := nestEncB R key domain hs L hL`, `toT := toTK R L off`, `S := stepsK …`, with
  the configuration's log-read fields the ones above (`hdatB`, `huB`, `hgYP`: definitional equalities, met by a record
  update): the bound `q·max(εB,εR) + (εB + (kr+3)·εR) + collBound(q+ℓ+1) Dig + collBound(q+ℓ+2) Dig` with only the
  code, window, header and prover premises left (no stability premise).

**Not here.** The inclusion of `evFirstSrc` in this event (J's executable verifier's acceptance read as the nest
chain's acceptance, the heads of the block's transcript, the two Merkle extraction events); a member of the whole chain
event at positive probability (the bound's statement conjunct has one: `src_false_unit`; at J's installed rung the
bound is below `1`: `first_fs_J_le`, `first_fs_J_lt_one`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JTowerSound.FirstData

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JTower

open ZK60.Sound
open ZK60.Exec
open ZK60.B6b.TowerExec (NIt NItB nestEncB stepsN keyBytes contN absLbl nest_chain_absorb_logged Role)
open ZK60.Circuit (GF)
open scoped ENNReal

/-! ## 1. The nest's items read with their keys -/

/-- `keyBytes` is a prefix code: a key and the rest are read back from `keyBytes k ++ l`. -/
theorem keyBytes_append_inj (k k' : Option Dig) (l l' : List UInt8) (h : keyBytes k ++ l = keyBytes k' ++ l') :
    k = k' ∧ l = l' := by
  rcases k with _ | d <;> rcases k' with _ | d'
  · simp only [keyBytes, List.singleton_append, List.cons.injEq, true_and] at h
    exact ⟨rfl, h⟩
  · simp [keyBytes] at h
  · simp [keyBytes] at h
  · simp only [keyBytes, List.cons_append, List.cons.injEq, true_and] at h
    have hl : d.toList.length = d'.toList.length := by simp
    obtain ⟨h1, h2⟩ := List.append_inj h hl
    exact ⟨congrArg some (List.Vector.toList_injective h1), h2⟩

section Keyed

variable (R : List UInt8 → Bool) (L : ℕ)

/-- **A nest item as a code item, with its key**: a `std` absorb's label is prefixed by its transcript's key
(`keyBytes`), a squeeze at counter `c` under key `k` is the squeeze at `c + off k` (the per-key offset), a hand-off is read as `toTN` reads it (its data carries the new transcript's
key and its state before the hand-off). -/
def toTK (off : Option Dig → UInt64) (it : NItB R L) : TItem :=
  match it.1 with
  | .std k (.absorb l x) => .absorb (keyBytes k ++ l) x
  | .std k (.squeeze c) => .squeeze (c + off k)
  | .rekey k prev l => .absorb l (keyBytes k ++ prev.toList)

/-- **The nest's steps for widths `W` read through `toTK`** (as `stepsN`, but a squeeze under key `k` at counter `c`
starts a step of `W (c + off k)` squeezes): each `new_tagged` transcript restarts its counter at `0`, so one
counter-indexed `W` serves several transcripts only through the offsets. -/
def stepsK (off : Option Dig → UInt64) (W : UInt64 → ℕ) (hW : ∀ k, 0 < W k) (hW64 : ∀ k, W k ≤ 2 ^ 64) :
    Steps (NItB R L) where
  wd it := tWd W (toTK R L off it)
  wd_pos it := by
    obtain ⟨t, _⟩ := it
    cases t with
    | rekey k prev l => exact Nat.one_pos
    | std k t =>
      cases t with
      | absorb l x => exact Nat.one_pos
      | squeeze c => exact hW _
  cont := contN R L
  distinct it i j hi hj h := by
    obtain ⟨t, ht⟩ := it
    cases t with
    | rekey k prev l =>
      simp only [toTK, tWd] at hi hj
      omega
    | std k t =>
      cases t with
      | absorb l x =>
        simp only [toTK, tWd] at hi hj
        omega
      | squeeze c =>
        simp only [toTK, tWd] at hi hj
        have hc := hW64 (c + off k)
        cases i with
        | zero =>
          cases j with
          | zero => rfl
          | succ j =>
            exfalso
            simp only [stepItem, contN] at h
            have h := congrArg (fun x : NItB R L => x.1) h
            simp only [NIt.std.injEq, TItem.squeeze.injEq, true_and] at h
            exact ctr_add_ne c j (by omega) h.symm
        | succ i =>
          cases j with
          | zero =>
            exfalso
            simp only [stepItem, contN] at h
            have h := congrArg (fun x : NItB R L => x.1) h
            simp only [NIt.std.injEq, TItem.squeeze.injEq, true_and] at h
            exact ctr_add_ne c i (by omega) h
          | succ j =>
            simp only [stepItem, contN] at h
            have h := congrArg (fun x : NItB R L => x.1) h
            simp only [NIt.std.injEq, TItem.squeeze.injEq, true_and] at h
            rw [ctr_add_inj c i j (by omega) (by omega) h]

/-- **The nest's steps read with keys are whole code steps** (`first_fs`'s `hS`). -/
theorem stepsK_ok (off : Option Dig → UInt64) (W : UInt64 → ℕ) (hW : ∀ k, 0 < W k) (hW64 : ∀ k, W k ≤ 2 ^ 64) :
    StepsOK W (toTK R L off) (stepsK R L off W hW hW64) := by
  intro it
  obtain ⟨t, ht⟩ := it
  cases t with
  | rekey k prev l => exact ⟨[], rfl, rfl⟩
  | std k t =>
    cases t with
    | absorb l x => exact ⟨[], rfl, rfl⟩
    | squeeze c =>
      obtain ⟨m, hm⟩ : ∃ m, W (c + off k) = m + 1 := ⟨W (c + off k) - 1, by have := hW (c + off k); omega⟩
      refine ⟨(List.range m).map (fun j => c + 1 + UInt64.ofNat j + off k), ?_, by simp [toTK, tWd, hm]⟩
      simp [Steps.items, stepsK, toTK, tWd, hm, List.range_succ_eq_map, stepItem, contN, Function.comp_def]

/-- **An entry read as an absorb of 32 bytes under `keyBytes k ++ lbl` is the `std` absorb of the transcript keyed
`k`**, for every label (a hand-off's data has at least 33 bytes). -/
theorem nestK_entry_std (off : Option Dig → UInt64) (it : NItB R L) (lbl : List UInt8) (k : Option Dig) (r : Dig)
    (h : toTK R L off it = TItem.absorb (keyBytes k ++ lbl) r.toList) :
    ∃ hg : NIt.Fits R L (.std k (.absorb lbl r.toList)), it = ⟨.std k (.absorb lbl r.toList), hg⟩ := by
  obtain ⟨t, ht⟩ := it
  cases t with
  | std k' t =>
    cases t with
    | absorb l x =>
      simp only [toTK, TItem.absorb.injEq] at h
      obtain ⟨h1, rfl⟩ := h
      obtain ⟨rfl, rfl⟩ := keyBytes_append_inj k' k l lbl h1
      exact ⟨ht, rfl⟩
    | squeeze c => simp [toTK] at h
  | rekey k' prev l =>
    simp only [toTK, TItem.absorb.injEq] at h
    have hlen := congrArg List.length h.2
    rcases k' with _ | d <;> simp [keyBytes] at hlen

end Keyed

/-! ## 2. The roots a header names -/

/-- The digest an entry absorbs under `keyBytes k ++ lbl` (32 bytes of data). -/
def rootRd (k : Option Dig) (lbl : List UInt8) (e : TItem × Dig) : Option Dig :=
  match e.1 with
  | .absorb l x => if l = keyBytes k ++ lbl then digOf? x else none
  | .squeeze _ => none

/-- **The root a header names**: the first of its first `s` entries absorbing 32 bytes under `keyBytes k ++ lbl`. -/
def hdrRoot (k : Option Dig) (lbl : List UInt8) (s : ℕ) (hdr : List (TItem × Dig)) : Option Dig :=
  (hdr.take s).findSome? (rootRd k lbl)

/-- A root `hdrRoot` reads is the data of an absorb among the header's first `s` entries. -/
theorem hdrRoot_mem (k : Option Dig) (lbl : List UInt8) (s : ℕ) (hdr : List (TItem × Dig)) (r : Dig)
    (h : hdrRoot k lbl s hdr = some r) : ∃ d, (TItem.absorb (keyBytes k ++ lbl) r.toList, d) ∈ hdr.take s := by
  obtain ⟨e, he, hr⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨t, d⟩ := e
  cases t with
  | absorb l x =>
    simp only [rootRd] at hr
    split_ifs at hr with hl
    subst hl
    rw [← Block.digOf?_some hr] at he
    exact ⟨d, he⟩
  | squeeze c => simp [rootRd] at hr

/-! ## 3. The roots are logged, and the run's reader reads them -/

/-- **Every item of a chain is linked by one of its queries.** -/
theorem chain_item_link_mem {It Q D : Type} (C : ChainEnc It Q D) (H : Q → D) {τ : List (It × D)} {qs : List Q}
    (hc : C.Chain H τ qs) : ∀ (it : It) (d : D), (it, d) ∈ τ → ∃ d', C.link d' it ∈ qs := by
  induction hc with
  | nil => intro it d hd; simp at hd
  | snoc it' hc ih =>
    intro it d hd
    rcases List.mem_append.mp hd with hd | hd
    · obtain ⟨d', hd'⟩ := ih it d hd
      exact ⟨d', List.mem_append_left _ hd'⟩
    · simp only [List.mem_singleton, Prod.mk.injEq] at hd
      obtain ⟨rfl, -⟩ := hd
      exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _)⟩

section Reader

variable (R : List UInt8 → Bool) (L : ℕ) (off : Option Dig → UInt64)

/-- **The run's reader reads a nest `std` absorb of the block's transcript as its data**: the nest's query of the
absorb of `r` under any label, keyed `key`, is the code chain's query of that absorb, and `absDigC (chainEncB key ..)`
reads it as `r`. -/
theorem absDigC_nest_std (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (key0 : Option Dig) (domain0 : List UInt8)
    (hs0 : decodeLink (startMsg domain0) = none) (hL0 : (startMsg domain0).length ≤ L) (lbl : List UInt8) (r : Dig)
    (hg : NIt.Fits R L (.std key (.absorb lbl r.toList))) (d : Dig) :
    absDigC (chainEncB key domain hs L hL) ((nestEncB R key0 domain0 hs0 L hL0).link d ⟨_, hg⟩) = some r := by
  have e : (nestEncB R key0 domain0 hs0 L hL0).link d ⟨_, hg⟩
      = (chainEncB key domain hs L hL).link d ⟨.absorb lbl r.toList, hg.1, hg.2.1⟩ := rfl
  rw [e]
  unfold absDigC
  rw [Block.absOfC_link _ d _ lbl r.toList rfl, Option.bind_some]
  exact digOf?_toList r

/-- **The first `s` entries of a step-family reading are the logged chain's** (`s` at most its length). -/
theorem jfam_take_mem {D It' : Type} (toT : It' → TItem) (S : Steps It') (τ : List (It' × D))
    (Lr : List (TItem × D)) (hLr : JFam toT S τ Lr) (s : ℕ) (hs : s ≤ τ.length) :
    ∀ e ∈ Lr.take s, e ∈ τ.map (toTE toT) := by
  intro e he
  rcases hLr with ⟨j, rfl⟩ | ⟨it, ds, j, rfl⟩
  · rw [List.take_take] at he
    exact List.mem_of_mem_take he
  · rw [List.take_take, List.map_append,
      List.take_append_of_le_length (by rw [List.length_map]; omega)] at he
    exact List.mem_of_mem_take he

variable (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
  (hL : (startMsg domain).length ≤ L)

/-- **A root named in the header's first `s` entries is logged**, and the run's reader reads its query as the root. -/
theorem root_logged_nest (S : Steps (NItB R L)) (s a₁ : ℕ) (hsa : s ≤ a₁) (H : QB L → Dig)
    (P : List (QB L × Dig)) (τ : List (NItB R L × Dig)) (qs : List (QB L))
    (hc : (nestEncB R key domain hs L hL).Chain H τ qs) (hl : s ≤ τ.length) (hq : ∀ y ∈ qs, y ∈ P.map Prod.fst)
    (Lr : List (TItem × Dig)) (hLr : JFam (toTK R L off) S τ Lr) (lbl : List UInt8) (a : Dig) (d : Dig)
    (hmem : (TItem.absorb (keyBytes key ++ lbl) a.toList, d) ∈ (Lr.take a₁).take s) :
    ∃ e ∈ P, absDigC (chainEncB key domain hs L hL) e.1 = some a := by
  rw [List.take_take, Nat.min_eq_left hsa] at hmem
  have hτ := jfam_take_mem (toTK R L off) S τ Lr hLr s hl _ hmem
  obtain ⟨⟨it, d'⟩, hit, he⟩ := List.mem_map.mp hτ
  simp only [toTE, Prod.mk.injEq] at he
  obtain ⟨hg, rfl⟩ := nestK_entry_std R L off it lbl key a he.1
  obtain ⟨d'', hl'⟩ := chain_item_link_mem _ H hc _ d' hit
  obtain ⟨e, he', hee⟩ := List.mem_map.mp (hq _ hl')
  refine ⟨e, he', ?_⟩
  rw [hee]
  exact absDigC_nest_std R L key domain hs hL key domain hs hL lbl a hg d''

/-- **`hdat_of_roots`'s premise on the nest chain**: for a statement reader whose two roots are named by absorbs of the
block's transcript (key `key`) among the header's first `s` entries, both are logged and read by the run's reader. -/
theorem hroot_nest (S : Steps (NItB R L)) (s a₁ : ℕ) (hsa : s ≤ a₁) {Sx : Type}
    (xOf₁ : List (TItem × Dig) → Sx) (aR hR : Sx → Option Dig) (labA labH : List UInt8)
    (haR : ∀ hdr a, aR (xOf₁ hdr) = some a → ∃ d, (TItem.absorb (keyBytes key ++ labA) a.toList, d) ∈ hdr.take s)
    (hhR : ∀ hdr r, hR (xOf₁ hdr) = some r → ∃ d, (TItem.absorb (keyBytes key ++ labH) r.toList, d) ∈ hdr.take s) :
    ∀ (H : QB L → Dig) (P P' : List (QB L × Dig)) (τ : List (NItB R L × Dig)) (qs : List (QB L)),
      (nestEncB R key domain hs L hL).Chain H τ qs → s ≤ τ.length → (∀ y ∈ qs, y ∈ P.map Prod.fst) → P <+: P' →
        (∀ e ∈ P', e.2 = H e.1) →
        ∀ Lr, JFam (toTK R L off) S τ Lr → ∀ a r, aR (xOf₁ (Lr.take a₁)) = some a → hR (xOf₁ (Lr.take a₁)) = some r →
          (∃ e ∈ P, absDigC (chainEncB key domain hs L hL) e.1 = some a)
            ∧ (∃ e ∈ P, absDigC (chainEncB key domain hs L hL) e.1 = some r) := by
  intro H P _ τ qs hc hl hq _ _ Lr hLr a r ha hr
  obtain ⟨da, hda⟩ := haR _ a ha
  obtain ⟨dr, hdr⟩ := hhR _ r hr
  exact ⟨root_logged_nest R L off key domain hs hL S s a₁ hsa H P τ qs hc hl hq Lr hLr labA a da hda,
    root_logged_nest R L off key domain hs hL S s a₁ hsa H P τ qs hc hl hq Lr hLr labH r dr hdr⟩

/-- **`first_fs`'s `hdat` on the nest chain**, for the log-read table and U row with the RUN's reader. -/
theorem hdat_nest (tags : Role → MTag) (h64 : 64 ≤ L) {K μ Qc Sx : Type} [Field K] [Algebra GF K] [Fintype μ]
    [Fintype Qc] {kr h : ℕ} {γ : Type} (A : OC (QB L) Dig γ) (U : K) (nA dA dH : ℕ) (pos : Fin (2 ^ h) → ℕ)
    (rows : ℕ) (Cf : Sx → Qc → (Fin kr → Bool) → μ → K) (vf : Sx → Qc → K) (aR hR : Sx → Option Dig)
    (S : Steps (NItB R L)) (s a₁ : ℕ) (hsa : s ≤ a₁) (xOf₁ : List (TItem × Dig) → Sx) (labA labH : List UInt8)
    (haR : ∀ hdr a, aR (xOf₁ hdr) = some a → ∃ d, (TItem.absorb (keyBytes key ++ labA) a.toList, d) ∈ hdr.take s)
    (hhR : ∀ hdr r, hR (xOf₁ hdr) = some r → ∃ d, (TItem.absorb (keyBytes key ++ labH) r.toList, d) ∈ hdr.take s) :
    JFamEq (nestEncB R key domain hs L hL) (toTK R L off) S s (fun P Lr =>
      (datLog tags L h64 A (absDigC (chainEncB key domain hs L hL)) nA dA dH pos rows Cf vf aR hR P (xOf₁ (Lr.take a₁)),
        uLog tags L h64 A (absDigC (chainEncB key domain hs L hL)) U nA dA dH pos rows aR hR P (xOf₁ (Lr.take a₁)))) :=
  hdat_of_roots tags L h64 A _ U nA dA dH pos rows Cf vf aR hR _ (toTK R L off) S s a₁ xOf₁
    (hroot_nest R L off key domain hs hL S s a₁ hsa xOf₁ aR hR labA labH haR hhR)

end Reader

/-! ## 4. A completed round's message is followed by a squeeze -/

section Sq

variable {D : Type}

/-- **An absorb of `x` under `lbl`, followed later by a squeeze**, in `es`. -/
def MsgSq (lbl x : List UInt8) (es : List (TItem × D)) : Prop :=
  ∃ e₁ e₂ d, es = e₁ ++ (TItem.absorb lbl x, d) :: e₂ ∧ ∃ k d', (TItem.squeeze k, d') ∈ e₂

theorem msgSq_append (lbl x : List UInt8) {es : List (TItem × D)} (h : MsgSq lbl x es) (es' : List (TItem × D)) :
    MsgSq lbl x (es ++ es') := by
  obtain ⟨e₁, e₂, d, rfl, k, d', hk⟩ := h
  exact ⟨e₁, e₂ ++ es', d, by simp, k, d', List.mem_append_left _ hk⟩

theorem msgSq_prepend (lbl x : List UInt8) {es : List (TItem × D)} (h : MsgSq lbl x es) (es' : List (TItem × D)) :
    MsgSq lbl x (es' ++ es) := by
  obtain ⟨e₁, e₂, d, rfl, k, d', hk⟩ := h
  exact ⟨es' ++ e₁, e₂, d, by simp, k, d', hk⟩

/-- **The reader's messages so far, with squeezes after the completed ones**: each completed round with a message is
an absorb under its label followed by a squeeze in `es`; a pending message is an absorb in `es`. -/
def RdSq (R : Rounds) (es : List (TItem × D)) : CRS D → Prop
  | none => True
  | some (ptr, pm, _) => (∀ i x ds', ptr[i]? = some (x, ds') → R.hasMsg i = true → MsgSq (R.lab i) x es)
      ∧ (∀ x, pm = some x → ∃ d, (TItem.absorb (R.lab ptr.length) x, d) ∈ es)

theorem rdSq_mono (R : Rounds) (es es' : List (TItem × D)) : ∀ st : CRS D, RdSq R es st → RdSq R (es ++ es') st
  | none, _ => trivial
  | some (_, _, _), ⟨h1, h2⟩ => ⟨fun i x ds' hi hm => msgSq_append _ _ (h1 i x ds' hi hm) es',
      fun x hx => by
        obtain ⟨d, hd⟩ := h2 x hx
        exact ⟨d, List.mem_append_left _ hd⟩⟩

/-- **One reader step keeps the invariant.** -/
theorem rdSq_step (R : Rounds) (W : UInt64 → ℕ) (es : List (TItem × D)) (st : CRS D) (e : TItem × D)
    (h : RdSq R es st) : RdSq R (es ++ [e]) (cRdStep R W st e) := by
  have hl : ∀ st', RdSq R es st' → RdSq R (es ++ [e]) st' := rdSq_mono R es [e]
  obtain ⟨it, dg⟩ := e
  rcases st with _ | ⟨ptr, pm, ds⟩
  · trivial
  obtain ⟨h1, h2⟩ := h
  cases it with
  | absorb l x =>
    by_cases hn : R.n ≤ ptr.length
    · have e : cRdStep R W (some (ptr, pm, ds)) (.absorb l x, dg) = some (ptr, pm, ds) := by
        simp only [cRdStep, if_pos hn]
      rw [e]
      exact hl _ ⟨h1, h2⟩
    · rcases pm with _ | x0
      · rcases ds with _ | ⟨d0, ds0⟩
        · by_cases hc : R.hasMsg ptr.length = true ∧ l = R.lab ptr.length
          · have e : cRdStep R W (some (ptr, none, [])) (.absorb l x, dg) = some (ptr, some x, []) := by
              simp only [cRdStep, if_neg hn, if_pos hc]
            rw [e]
            refine ⟨fun i x' ds' hi hm => msgSq_append _ _ (h1 i x' ds' hi hm) _, fun x' hx' => ?_⟩
            simp only [Option.some.injEq] at hx'
            subst hx'
            refine ⟨dg, List.mem_append_right _ ?_⟩
            rw [← hc.2]
            exact List.mem_singleton_self _
          · have e : cRdStep R W (some (ptr, none, [])) (.absorb l x, dg) = none := by
              simp only [cRdStep, if_neg hn, if_neg hc]
            rw [e]
            trivial
        · have e : cRdStep R W (some (ptr, none, d0 :: ds0)) (.absorb l x, dg) = none := by
            simp only [cRdStep, if_neg hn]
          rw [e]
          trivial
      · have e : cRdStep R W (some (ptr, some x0, ds)) (.absorb l x, dg) = none := by
          simp only [cRdStep, if_neg hn]
        rw [e]
        trivial
  | squeeze k =>
    simp only [cRdStep]
    split_ifs with hn hc hw
    · exact hl _ ⟨h1, h2⟩
    · refine ⟨fun i x' ds' hi hm => ?_, fun x' hx' => by simp at hx'⟩
      rcases lt_or_ge i ptr.length with hlt | hge
      · rw [List.getElem?_append_left hlt] at hi
        exact msgSq_append _ _ (h1 i x' ds' hi hm) _
      · have hlen : i < (ptr ++ [(pm.getD [], ds ++ [dg])]).length := by
          by_contra hc'
          rw [List.getElem?_eq_none (by omega)] at hi
          cases hi
        simp only [List.length_append, List.length_singleton] at hlen
        obtain rfl : i = ptr.length := by omega
        rw [List.getElem?_append_right le_rfl, Nat.sub_self] at hi
        simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hi
        obtain ⟨rfl, -⟩ := hi
        have hpm : pm.isSome = true := by rw [← hc.1]; exact hm
        obtain ⟨x0, rfl⟩ := Option.isSome_iff_exists.mp hpm
        obtain ⟨d, hd⟩ := h2 x0 rfl
        obtain ⟨e₁, e₂, heq⟩ := List.append_of_mem hd
        refine ⟨e₁, e₂ ++ [(.squeeze k, dg)], d, ?_, k, dg, List.mem_append_right _ (List.mem_singleton_self _)⟩
        rw [heq]
        simp
    · exact hl _ ⟨h1, h2⟩
    · trivial

theorem rdSq_foldl (R : Rounds) (W : UInt64 → ℕ) :
    ∀ (es acc : List (TItem × D)) (st : CRS D), RdSq R acc st → RdSq R (acc ++ es) (es.foldl (cRdStep R W) st)
  | [], acc, st, h => by simpa using h
  | e :: es, acc, st, h => by
    rw [List.foldl_cons]
    have := rdSq_foldl R W es (acc ++ [e]) _ (rdSq_step R W acc st e h)
    rwa [List.append_assoc, List.singleton_append] at this

/-- **A completed round's message is an absorb under the round's label FOLLOWED by a squeeze** among the entries the
reader read. -/
theorem cRd_msg_sq (R : Rounds) (W : UInt64 → ℕ) (es : List (TItem × D)) {ptr : List (List UInt8 × List D)}
    {pm : Option (List UInt8)} {ds : List D} (h : cRd R W es = some (ptr, pm, ds)) (i : ℕ) (x : List UInt8)
    (ds' : List D) (hi : ptr[i]? = some (x, ds')) (hm : R.hasMsg i = true) : MsgSq (R.lab i) x es := by
  have h0 : RdSq R ([] : List (TItem × D)) (some ([], none, [])) :=
    ⟨fun i x ds' hi _ => by simp at hi, fun x hx => by simp at hx⟩
  have := rdSq_foldl R W es [] _ h0
  rw [List.nil_append] at this
  unfold cRd at h
  rw [h] at this
  exact this.1 i x ds' hi hm

end Sq

/-! ## 5. The W2 message on the nest chain -/

section W2

variable (R : List UInt8 → Bool) (L : ℕ) (off : Option Dig → UInt64)

/-- The entries of a step pair the step's items with digests. -/
theorem zipItems_mem {It D : Type} (f : ℕ → It) :
    ∀ (j : ℕ) (ds : List D) (p : It × D), p ∈ zipItems f j ds → ∃ m, p.1 = f m
  | _, [], p, hp => by simp [zipItems] at hp
  | j, d :: ds, p, hp => by
    simp only [zipItems, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact ⟨j, rfl⟩
    · exact zipItems_mem f (j + 1) ds p hp

/-- A code item is a squeeze. -/
def sqT : TItem → Prop
  | .squeeze _ => True
  | .absorb _ _ => False

/-- **Every item of a nest step reads as a squeeze exactly when its head does.** -/
theorem stepItemN_kind (it : NItB R L) (m : ℕ) :
    sqT (toTK R L off (stepItem (contN R L) it m)) ↔ sqT (toTK R L off it) := by
  cases m with
  | zero => exact Iff.rfl
  | succ m =>
    obtain ⟨t, ht⟩ := it
    cases t with
    | rekey k prev l => exact Iff.rfl
    | std k t =>
      cases t with
      | absorb l x => exact Iff.rfl
      | squeeze c => exact Iff.rfl

/-- **On a step-family reading, an absorb followed by a squeeze is in the logged chain**: the one unlogged step of
the family is all absorbs or all squeezes. -/
theorem jfam_msgSq_mem (W : UInt64 → ℕ) (hW : ∀ k, 0 < W k) (hW64 : ∀ k, W k ≤ 2 ^ 64)
    (τ : List (NItB R L × Dig)) (Lr : List (TItem × Dig))
    (hLr : JFam (toTK R L off) (stepsK R L off W hW hW64) τ Lr) (lbl x : List UInt8) (h : MsgSq lbl x Lr) :
    ∃ d, (TItem.absorb lbl x, d) ∈ τ.map (toTE (toTK R L off)) := by
  obtain ⟨e₁, e₂, d, hEq, k, d', hk⟩ := h
  rcases hLr with ⟨j, rfl⟩ | ⟨it, ds, j, rfl⟩
  · have hm : (TItem.absorb lbl x, d) ∈ (τ.map (toTE (toTK R L off))).take j := by
      rw [hEq]
      simp
    exact ⟨d, List.mem_of_mem_take hm⟩
  · -- the unlogged step's entries all read as squeezes or all as absorbs
    have hkind : ∀ p ∈ ((stepsK R L off W hW hW64).ents it ds).map (toTE (toTK R L off)),
        (sqT p.1 ↔ sqT (toTK R L off it)) := by
      intro p hp
      obtain ⟨⟨it', d''⟩, hp', rfl⟩ := List.mem_map.mp hp
      obtain ⟨m, hm⟩ := zipItems_mem _ 0 ds _ hp'
      simp only at hm
      subst hm
      exact stepItemN_kind R L off it m
    have hcontra : (TItem.absorb lbl x, d) ∈ ((stepsK R L off W hW hW64).ents it ds).map (toTE (toTK R L off)) →
        (TItem.squeeze k, d') ∈ ((stepsK R L off W hW hW64).ents it ds).map (toTE (toTK R L off)) → False :=
      fun h1 h2 => (hkind _ h1).mpr ((hkind _ h2).mp trivial)
    have hEq' : (τ.map (toTE (toTK R L off)) ++ ((stepsK R L off W hW hW64).ents it ds).map (toTE (toTK R L off))).take j
        = e₁ ++ (TItem.absorb lbl x, d) :: e₂ := by
      rw [← List.map_append]
      exact hEq
    have hM : τ.map (toTE (toTK R L off)) ++ ((stepsK R L off W hW hW64).ents it ds).map (toTE (toTK R L off))
        = e₁ ++ ((TItem.absorb lbl x, d) :: (e₂ ++ (τ.map (toTE (toTK R L off))
          ++ ((stepsK R L off W hW hW64).ents it ds).map (toTE (toTK R L off))).drop j)) := by
      conv_lhs => rw [← List.take_append_drop j (τ.map (toTE (toTK R L off))
        ++ ((stepsK R L off W hW hW64).ents it ds).map (toTE (toTK R L off)))]
      rw [hEq']
      simp
    rcases List.append_eq_append_iff.mp hM with ⟨a', -, h2⟩ | ⟨c', h1, h2⟩
    · exfalso
      refine hcontra ?_ ?_
      · rw [h2]
        simp
      · rw [h2]
        simp [hk]
    · rcases c' with _ | ⟨c0, c''⟩
      · exfalso
        simp only [List.nil_append] at h2
        refine hcontra ?_ ?_
        · rw [← h2]
          exact List.mem_cons_self
        · rw [← h2]
          exact List.mem_cons_of_mem _ (List.mem_append_left _ hk)
      · simp only [List.cons_append, List.cons.injEq] at h2
        refine ⟨d, ?_⟩
        rw [h1, ← h2.1]
        simp

variable (key0 : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
  (hL : (startMsg domain).length ≤ L)

/-- **`first_fs`'s `hgy` on the nest chain**: the W2 message read from the log at the root that round `i`'s message
names (`gYlog` under the W2-root label `lbl`), where round `i`'s label is `keyBytes k ++ lbl` and its message is the
root's bytes, is frozen on the step family. -/
theorem hgy_nest (W : UInt64 → ℕ) (hW : ∀ k, 0 < W k) (hW64 : ∀ k, W k ≤ 2 ^ 64) (Rr : Rounds) (WR : UInt64 → ℕ)
    (a i : ℕ) (k : Option Dig) (lbl : List UInt8) (hlab : Rr.lab i = keyBytes k ++ lbl) (hm : Rr.hasMsg i = true)
    {M E ν γ : Type} [Field E] (A : OC (QB L) Dig γ) (dec : List UInt8 → M) (rootOf : M → Option Dig)
    (hrootOf : ∀ x r, rootOf (dec x) = some r → x = r.toList) (xW2 : List (QB L × Dig) → Dig → ν → E) (s : ℕ) :
    JFamEq (nestEncB R key0 domain hs L hL) (toTK R L off) (stepsK R L off W hW hW64) s
      (fun P Lr => (cRd Rr WR (Lr.drop a)).map
        (fun st => (st.1[i]?).map (fun r => ZK60.B6b.gYlog (absLbl lbl) rootOf xW2 (proverLog A P) (dec r.1)))) := by
  intro H P P' τ qs hc _ hq hpre _ Lr hLr
  beta_reduce
  rcases hcr : cRd Rr WR (Lr.drop a) with _ | ⟨ptr, pm, ds⟩
  · rfl
  · simp only [Option.map_some, Option.some.injEq]
    rcases hpi : ptr[i]? with _ | ⟨x, ds'⟩
    · rfl
    · simp only [Option.map_some, Option.some.injEq]
      refine (ZK60.B6b.gYlog_stable A (absLbl lbl) rootOf xW2 P P' hpre (dec x) (fun r hr => ?_)).symm
      have hx := hrootOf x r hr
      have hsq := cRd_msg_sq Rr WR (Lr.drop a) hcr i x ds' hpi hm
      have hsq' : MsgSq (Rr.lab i) x Lr := by
        rw [← List.take_append_drop a Lr]
        exact msgSq_prepend _ _ hsq _
      obtain ⟨d, hd⟩ := jfam_msgSq_mem R L off W hW hW64 τ Lr hLr _ _ hsq'
      rw [hlab, hx] at hd
      obtain ⟨⟨it, d'⟩, hit, he⟩ := List.mem_map.mp hd
      simp only [toTE, Prod.mk.injEq] at he
      obtain ⟨hg, rfl⟩ := nestK_entry_std R L off it lbl k r he.1
      obtain ⟨y, hy, hy'⟩ := nest_chain_absorb_logged R key0 domain hs L hL H lbl r k hg hc d' hit
      obtain ⟨e, he', rfl⟩ := List.mem_map.mp (hq y hy)
      exact ⟨e, he', hy'⟩

end W2

/-! ## 6. The first rung's bound on the nest chain -/

section Nest

variable (R : List UInt8 → Bool) (L : ℕ) (off : Option Dig → UInt64) (key : Option Dig) (domain : List UInt8)
  (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)

/-- **B5 on J's nest chain**: `first_fs` at the nest chain from the block's start (`nestEncB R key domain ..`), its
items read with keys and counter offsets (`toTK`), its steps `stepsK`, for a configuration whose log-read fields are the log table and U
row with the RUN's reader (`hdatB`, `huB`) and the W2 message under the W2-root label (`hgYP`), with the roots named
in the header's first `s ≤ a₁` entries (`haR`, `hhR`) and round `kr + 1`'s message the W2 root's bytes under
`keyBytes k ++ lbl` (`hlab`, `hmsg`, `hrootOf`). Every chain premise of `first_fs` is discharged. -/
theorem first_fs_nest {F μ ν Qc M₁ M₂ Sx : Type} [Field F] [Algebra GF F] [Fintype F] [DecidableEq F] [Fintype μ]
    [Fintype Qc] [DecidableEq Qc] (J : JFirst F μ ν Qc M₁ M₂ Sx (QB L)) [NeZero J.p]
    (tags : Role → MTag) (h64 : 64 ≤ L) {γ : Type} (A : OC (QB L) Dig γ) (U : F) (nA dA dH : ℕ)
    (pos : Fin (2 ^ J.h) → ℕ) (rows : ℕ) (Cf : Sx → Qc → (Fin J.kr → Bool) → μ → F) (vf : Sx → Qc → F)
    (aR hR : Sx → Option Dig) (labA labH : List UInt8)
    (hdatB : J.datB = datLog tags L h64 A (absDigC (chainEncB key domain hs L hL)) nA dA dH pos rows Cf vf aR hR)
    (huB : J.uB = uLog tags L h64 A (absDigC (chainEncB key domain hs L hL)) U nA dA dH pos rows aR hR)
    (k : Option Dig) (lbl : List UInt8) (rootOf : M₂ → Option Dig) (xW2 : List (QB L × Dig) → Dig → ν → F)
    (hgYP : J.gYP = fun P => ZK60.B6b.gYlog (absLbl lbl) rootOf xW2 (proverLog A P))
    (hlab : J.lab₂ (J.kr + 1) = keyBytes k ++ lbl) (hmsg : J.hasMsg₂ (J.kr + 1) = true)
    (hrootOf : ∀ x r, rootOf (J.dec₂ x) = some r → x = r.toList)
    (hh : J.h ≤ 64) {d : ℕ} (henc : Function.Injective J.enc) (hd : Code.MinDist (LinearMap.range J.enc) d)
    (h2 : 2 * J.e < d) (hmca : Code.MCA (LinearMap.range J.enc) J.e J.B) (ha : J.a₁ ≤ J.a₂)
    (hW : ∀ c, 0 < J.W c) (hW64 : ∀ c, J.W c ≤ 2 ^ 64)
    {α : Type} (heads : α → List (NItB R L)) (ℓ : ℕ)
    (hℓ : ∀ o, ((heads o).flatMap (stepsK R L off J.W hW hW64).items).length ≤ ℓ)
    (s : ℕ) (hs₁ : s < J.a₁) (hhd : ∀ o, (((heads o).take s).flatMap (stepsK R L off J.W hW hW64).items).length ≤ s)
    (haR : ∀ hdr a, aR (J.xOf₁ hdr) = some a → ∃ d, (TItem.absorb (keyBytes key ++ labA) a.toList, d) ∈ hdr.take s)
    (hhR : ∀ hdr r, hR (J.xOf₁ hdr) = some r → ∃ d, (TItem.absorb (keyBytes key ++ labH) r.toList, d) ∈ hdr.take s)
    (q : ℕ) (Aq : OC (QB L) Dig α) (hA : Aq.Bounded q) :
    prH (fun H => J.a₂ ≤ (cChain (nestEncB R key domain hs L hL) (toTK R L off) (stepsK R L off J.W hW hW64) H
          (heads (Aq.run H))).length
        ∧ tRem J.W ((cChain (nestEncB R key domain hs L hL) (toTK R L off) (stepsK R L off J.W hW hW64) H
          (heads (Aq.run H))).take J.a₁) = some 0
        ∧ tRem J.W ((cChain (nestEncB R key domain hs L hL) (toTK R L off) (stepsK R L off J.W hW hW64) H
          (heads (Aq.run H))).take J.a₂) = some 0
        ∧ ¬ ZK60.B6b.FirstSrcGood J.enc J.e
            (J.datB (((nestEncB R key domain hs L hL).stepRun (stepsK R L off J.W hW hW64) heads Aq).runLog H).2
              (J.xOf₁ ((cChain (nestEncB R key domain hs L hL) (toTK R L off) (stepsK R L off J.W hW hW64) H
                (heads (Aq.run H))).take J.a₁))).C
            (J.datB (((nestEncB R key domain hs L hL).stepRun (stepsK R L off J.W hW hW64) heads Aq).runLog H).2
              (J.xOf₁ ((cChain (nestEncB R key domain hs L hL) (toTK R L off) (stepsK R L off J.W hW hW64) H
                (heads (Aq.run H))).take J.a₁))).v
            (J.datB (((nestEncB R key domain hs L hL).stepRun (stepsK R L off J.W hW hW64) heads Aq).runLog H).2
              (J.xOf₁ ((cChain (nestEncB R key domain hs L hL) (toTK R L off) (stepsK R L off J.W hW hW64) H
                (heads (Aq.run H))).take J.a₁))).V
        ∧ rdAlive J.W (J.childSub (((nestEncB R key domain hs L hL).stepRun (stepsK R L off J.W hW hW64) heads Aq).runLog
            H).2) (cChain (nestEncB R key domain hs L hL) (toTK R L off) (stepsK R L off J.W hW hW64) H (heads (Aq.run H))))
      ≤ (q : ℝ≥0∞) * max J.errB J.errR + (J.errB + ((J.kr + 3 : ℕ) : ℝ≥0∞) * J.errR)
        + collBound (q + ℓ + 1) Dig + collBound (q + ℓ + 1 + 1) Dig := by
  have hdat : JFamEq (nestEncB R key domain hs L hL) (toTK R L off) (stepsK R L off J.W hW hW64) s
      (fun P Lr => (J.datB P (J.xOf₁ (Lr.take J.a₁)), J.uB P (J.xOf₁ (Lr.take J.a₁)))) := by
    rw [hdatB, huB]
    exact hdat_nest R L off key domain hs hL tags h64 A U nA dA dH pos rows Cf vf aR hR _ s J.a₁ hs₁.le J.xOf₁ labA labH
      haR hhR
  have hgy : JFamEq (nestEncB R key domain hs L hL) (toTK R L off) (stepsK R L off J.W hW hW64) s
      (fun P Lr => (cRd J.R₂ J.W (Lr.drop J.a₂)).map
        (fun st => (st.1[J.kr + 1]?).map (fun r => J.gYP P (J.dec₂ r.1)))) := by
    rw [hgYP]
    exact hgy_nest R L off key domain hs hL J.W hW hW64 J.R₂ J.W J.a₂ (J.kr + 1) k lbl hlab hmsg A J.dec₂ rootOf hrootOf
      xW2 s
  exact J.first_fs hh henc hd h2 hmca ha hW (nestEncB R key domain hs L hL) (toTK R L off) (stepsK R L off J.W hW hW64)
    (stepsK_ok R L off J.W hW hW64) heads ℓ hℓ s hs₁ hhd hdat hgy q Aq hA

end Nest

end ZK60.Lib.SegmentRun.JTower

namespace ZK60.Lib.SegmentRun.JTowerSound.FirstNest

open ZK60.Exec ZK60.Lib.SegmentRun.JTower

/-- The fixture's digest: 32 zero bytes. -/
def nvDig : Dig := List.Vector.replicate 32 0

/-- The fixture's header: an absorb of the block's transcript (no key) of `nvDig` under the label `[7]`, then a
squeeze. -/
def nvHdr : List (TItem × Dig) := [(TItem.absorb ([0] ++ [7]) nvDig.toList, nvDig), (TItem.squeeze 0, nvDig)]

/-- The fixture's counter offsets: `0` for the unkeyed transcript, `2^40` for a keyed one. -/
def nvOff : Option Dig → UInt64
  | none => 0
  | some _ => 2 ^ 40

/-- A squeeze at counter `0` under key `k`, as a nest item (`L = 64`, no rekey labels). -/
def nvSq (k : Option Dig) : ZK60.B6b.TowerExec.NItB (fun _ => false) 64 :=
  ⟨.std k (.squeeze 0), trivial, by decide, fun h => h⟩

/-- The component's non-vacuity (gate convention): the reading premise `haR` of `hroot_nest`/`hdat_nest` HOLDS for the
statement reader `hdrRoot` (with `xOf₁ = id`), and its antecedent has a member: on a concrete header `hdrRoot` reads a
root; the premise `hgy_nest` needs of a reading (`MsgSq`: the root's absorb followed by a squeeze) has a member; and
the per-key offsets separate two transcripts' squeezes at the same counter `0` (`toTK` reads them as `2^40` and `0`).
-/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := ∀ (hdr : List (TItem × Dig)) (a : Dig), hdrRoot none [7] 1 (id hdr) = some a →
    ∃ d, (TItem.absorb (ZK60.B6b.TowerExec.keyBytes none ++ [7]) a.toList, d) ∈ hdr.take 1
  honestAccepts _ := hdrRoot none [7] 1 nvHdr = some nvDig ∧ MsgSq ([0] ++ [7]) nvDig.toList nvHdr
    ∧ toTK (fun _ => false) 64 nvOff (nvSq (some nvDig)) = TItem.squeeze (2 ^ 40)
    ∧ toTK (fun _ => false) 64 nvOff (nvSq none) = TItem.squeeze 0

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨(), fun hdr a h => hdrRoot_mem none [7] 1 hdr a h,
    ⟨by decide, ⟨[], [(TItem.squeeze 0, nvDig)], nvDig, rfl, 0, nvDig, List.mem_singleton_self _⟩, rfl, rfl⟩⟩

end ZK60.Lib.SegmentRun.JTowerSound.FirstNest
