/-
D102 step 7, lane J7 closure, session 20, item 3, first piece (Neon 2026-12-05T08:01:00Z, option (a) on the window-cores
lane's FINDING 3; the closure lane's answer 07:59:22Z): **J's forest encoding**, one `RunFS.ChainEncF` for every root of
J's run (blocks, stages, towers), whose link IS the installed transcript's hash input under every transcript key.

The tower lane's nest encoding (`B6bFirstChain.nestEncB`: link `(it.nkey, it.nbytes d)`) hashes a `std k` item under its
own transcript's key `k` with the plain `TItem.msg`, and a hand-off under the new key; but its decoder `nestDec` reads a
query under ANY key, so a Merkle node query (key `tag.node`, 64 bytes) can parse as a nest link. The forest restricts
the keys to a set `Ks` (the transcript keys):

* `ItF R Ks L` (nest items whose key is in `Ks`), `ldecF` (`nestDec` under a key in `Ks`, else `none`), `ldecF_link`,
  `ldecF_start`;
* **`forestJ st hinj hst`**: the `ChainEncF` with one start query per root (`st`, injective, none decoding as a link);
* **`forestJ_ldec_none`**: a query whose key is outside `Ks` is not a link, so **`forestJ_chgF_zero`**: its run-level
  charge `RunFS.chgF` is `0` (the decoders' domain separation, under key separation of the Merkle tags from `Ks`);
* `embB` (a code item of `ItB L`, not hand-off shaped, as the nest item `std key0 it`) and **`forestJ_link_embB`**: its
  forest link IS `chainEncB key0`'s link (the same query), `forestJ_start` (a root whose start is `chainEncB`'s);
* `lastD_map`, **`chainFrom_map`** (generic): two chain encodings with the same start whose links agree on the items
  through a map give the same chain, mapped (for re-stating the block windows of `chainEncB` on the forest).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at `L = 64`, `Ks := (· = none)`, the squeeze item `squeeze 0` from the
zero digest: under the key `some d` the nest decoder DOES decode the query (`fxNestDec_some`) while the forest does not
(`fxForest_none`), and under the key `none` the forest decodes it as its link (`fxForest_some`): the key restriction is
load-bearing.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RunFS
import ZK60Formal.B6bFirstChain
import ZK60Formal.ExecSumcheckFS
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ

open ZK60 ZK60.Sound ZK60.Exec ZK60.B6b.TowerExec
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS
open scoped ENNReal

/-! ## 1. Chains through a map of items (generic) -/

section Map

variable {It1 It2 Q D : Type} (E1 : ChainEnc It1 Q D) (E2 : ChainEnc It2 Q D) (f : It1 → It2)

/-- The last digest of a mapped chain, for encodings with the same start. -/
theorem lastD_map (hst : E2.start = E1.start) (H : Q → D) (τ : List (It1 × D)) :
    E2.lastD H (τ.map (fun e => (f e.1, e.2))) = E1.lastD H τ := by
  unfold ChainEnc.lastD
  rw [List.getLast?_map, Option.map_map, hst]
  rfl

/-- **A chain through a map**: two encodings with the same start whose links agree on the hashed items through `f` give
the same chain, mapped. -/
theorem chainFrom_map (hst : E2.start = E1.start) (H : Q → D) (its : List It1)
    (hl : ∀ d, ∀ it ∈ its, E2.link d (f it) = E1.link d it) :
    ∀ τ : List (It1 × D),
      E2.chainFrom H (τ.map (fun e => (f e.1, e.2))) (its.map f)
        = (E1.chainFrom H τ its).map (fun e => (f e.1, e.2)) := by
  induction its with
  | nil => intro τ; rfl
  | cons it its ih =>
    intro τ
    have h := ih (fun d it' hm => hl d it' (List.mem_cons_of_mem _ hm)) (τ ++ [(it, H (E1.link (E1.lastD H τ) it))])
    rw [List.map_append, List.map_cons, List.map_nil] at h
    rw [List.map_cons, ChainEnc.chainFrom, ChainEnc.chainFrom, lastD_map E1 E2 f hst,
      hl _ it List.mem_cons_self]
    exact h

end Map

/-! ## 2. The key-restricted nest encoding -/

section Forest

variable (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] (L : ℕ)

/-- **The forest's items**: nest items under a transcript key in `Ks`. -/
abbrev ItF := {it : NItB R L // Ks it.1.nkey}

/-- **The forest's decoder**: the nest decoder, under a key in `Ks` only. -/
def ldecF (y : QB L) : Option (Dig × ItF R Ks L) :=
  if Ks y.1 then
    (nestDec R L y).bind fun p => if hk : Ks p.2.1.nkey then some (p.1, ⟨p.2, hk⟩) else none
  else none

theorem ldecF_link (d : Dig) (it : ItF R Ks L) :
    ldecF R Ks L (it.1.1.nkey, ⟨it.1.1.nbytes d, NIt.nbytes_length_le R L it.1 d⟩) = some (d, it) := by
  unfold ldecF
  split
  · rw [nestDec_link R L d it.1, Option.bind_some]
    split
    · rfl
    · exact absurd it.2 (by assumption)
  · exact absurd it.2 (by assumption)

theorem ldecF_start (y : QB L) (hy : decodeLink y.2.1 = none) : ldecF R Ks L y = none := by
  have hn : nestDec R L y = none := by
    unfold nestDec
    rw [hy]
    rfl
  unfold ldecF
  split
  · rw [hn]
    rfl
  · rfl

/-- **J's forest encoding**: the key-restricted nest link, one start query per root (`st`, injective, none decoding as
a link). -/
noncomputable def forestJ {ι : Type} (st : ι → QB L) (hinj : Function.Injective st)
    (hst : ∀ c, decodeLink (st c).2.1 = none) : ChainEncF ι (ItF R Ks L) (QB L) Dig where
  start := st
  startOf y := by classical exact if h : ∃ c, st c = y then some h.choose else none
  link d it := (it.1.1.nkey, ⟨it.1.1.nbytes d, NIt.nbytes_length_le R L it.1 d⟩)
  ldec := ldecF R Ks L
  ldec_link d it := ldecF_link R Ks L d it
  ldec_start c := ldecF_start R Ks L (st c) (hst c)
  startOf_start c := by
    split
    · rename_i h
      exact congrArg some (hinj h.choose_spec)
    · rename_i h
      exact absurd ⟨c, rfl⟩ h
  start_of_startOf y c h := by
    split at h
    · rename_i hex
      rw [← Option.some.inj h]
      exact hex.choose_spec
    · exact absurd h (by simp)

variable {R Ks L}
variable {ι : Type} {st : ι → QB L} {hinj : Function.Injective st} {hst : ∀ c, decodeLink (st c).2.1 = none}

/-- **A query under a key outside `Ks` is not a forest link** (the decoders' queries, under key separation). -/
theorem forestJ_ldec_none (y : QB L) (hy : ¬ Ks y.1) : (forestJ R Ks L st hinj hst).ldec y = none := by
  show ldecF R Ks L y = none
  unfold ldecF
  simp only [hy, ↓reduceIte]

/-- **Its run-level charge is zero** (`RunFS.chgF_of_ldec_none`). -/
theorem forestJ_chgF_zero {W α : Type} [Fintype W] (Wd : Wins W ι (ItF R Ks L) (QB L) Dig α) (ℓ : ℕ)
    (P : List (QB L × Dig)) (y : QB L) (hy : ¬ Ks y.1) :
    chgF (forestJ R Ks L st hinj hst) Wd ℓ P y = 0 :=
  chgF_of_ldec_none _ Wd ℓ (forestJ_ldec_none y hy)

/-- **A code item as a forest item** under the transcript key `key0` (a `std` item; not hand-off shaped). -/
def embB (key0 : Option Dig) (hk : Ks key0) (it : ItB L) (hr : ¬ rekeyShaped R it.1) : ItF R Ks L :=
  ⟨⟨.std key0 it.1, it.2.1, it.2.2, hr⟩, hk⟩

/-- **The embedded item's forest link IS `chainEncB key0`'s link** (the same query). -/
theorem forestJ_link_embB (key0 : Option Dig) (hk : Ks key0) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L) (d : Dig) (it : ItB L)
    (hr : ¬ rekeyShaped R it.1) :
    (forestJ R Ks L st hinj hst).link d (embB key0 hk it hr) = (chainEncB key0 domain hs L hL).link d it :=
  rfl

/-- **A root whose start query is `chainEncB key0 domain`'s** has the same start in the forest. -/
theorem forestJ_start (key0 : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (c : ι) (hc : st c = (key0, ⟨startMsg domain, hL⟩)) :
    ((forestJ R Ks L st hinj hst).toEnc c).start = (chainEncB key0 domain hs L hL).start :=
  hc

end Forest

/-! ## Non-vacuity -/

section NonVac

/-- The fixture's item: `squeeze 0` under the key `k` (47 bytes, not hand-off shaped). -/
def fxIt (k : Option Dig) : NItB (fun _ => false) 64 :=
  ⟨.std k (.squeeze 0), trivial, by decide, fun h => h⟩

/-- The fixture's query: `squeeze 0` from the zero digest, under the key `k`. -/
def fxQ (k : Option Dig) : QB 64 :=
  ((fxIt k).1.nkey, ⟨(fxIt k).1.nbytes zeroDig, NIt.nbytes_length_le _ 64 (fxIt k) zeroDig⟩)

/-- The fixture's forest: one root (the start of the empty domain), keys `Ks := (· = none)`. -/
noncomputable def fxForest : ChainEncF Unit (ItF (fun _ => false) (· = none) 64) (QB 64) Dig :=
  forestJ (fun _ => false) (· = none) 64 (fun _ => (none, ⟨startMsg [], by decide⟩)) (fun _ _ _ => rfl)
    (fun _ => rfl)

/-- **The nest decoder decodes the query under any key** (here `some d`). -/
theorem fxNestDec_some (d : Dig) : nestDec (fun _ => false) 64 (fxQ (some d)) = some (zeroDig, fxIt (some d)) :=
  nestDec_link _ 64 zeroDig (fxIt (some d))

/-- **The forest does not** (the key `some d` is outside `Ks`). -/
theorem fxForest_none (d : Dig) : fxForest.ldec (fxQ (some d)) = none :=
  forestJ_ldec_none _ (by simp [fxQ, fxIt, NIt.nkey])

/-- **Under the key `none` the forest decodes the query as its link.** -/
theorem fxForest_some : fxForest.ldec (fxQ none) = some (zeroDig, ⟨fxIt none, rfl⟩) :=
  fxForest.ldec_link zeroDig ⟨fxIt none, rfl⟩

/-- The component's non-vacuity (gate convention): at the zero digest `d`, the nest decoder decodes the squeeze query
under the key `some d`, the forest refuses it, and decodes the same bytes under the key `none`. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Dig
  premises d := nestDec (fun _ => false) 64 (fxQ (some d)) ≠ none
  honestAccepts d := fxForest.ldec (fxQ (some d)) = none ∧ fxForest.ldec (fxQ none) ≠ none

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(zeroDig : Dig),
    show nestDec (fun _ => false) 64 (fxQ (some zeroDig)) ≠ none by
      rw [fxNestDec_some]; exact Option.some_ne_none _,
    fxForest_none zeroDig,
    show fxForest.ldec (fxQ none) ≠ none by rw [fxForest_some]; exact Option.some_ne_none _⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ
