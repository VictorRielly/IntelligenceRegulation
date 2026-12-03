/-
D63 for profile J (`w16b6j-dev-v1`), ruling D98, the first rung MILESTONE 9: **the two joins** the review of milestone 8
named between `hroot_of_cRd` (`B6bFirstRoot.lean`) and `gYlog_stable_chain` (`B6bFirstW2.lean`).

* Join 1: `hroot_of_cRd` concludes membership in the verifier's chain `chainFrom G [] items`; the stability lemma asks
  for membership in the `τ` of a `Chain G τ qs`. `nest_chainFrom_chain`: the verifier's chain IS a `Chain` from the
  start, with the queries the verifier asks. **`gYlog_stable_of_cRd`**: hence, when the reader of a sub-protocol on
  the verifier's nest chain has read round `i` (a message, label `Rr.lab i` not a rekey label) as the root `r` that the
  W2 reading `rootOf m` names, and the chain's queries are logged, a longer log gives the same W2 message.
* Join 2: the side condition `R (Rr.lab i) = false` with `R := rekeyR` and the label the code's round tables use:
  **`rekeyR_w2Root_block`**, **`rekeyR_w2Root_joint`** (from `stdStrs_not_rekey`).

The W2 message decoded from `w2Tab` is sound only under the extraction event (`w2Tab` reads `0` where no column is
extracted): the decoding is used together with `firstW2_auth_eq_extracted`'s event, as for the source.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.B6bFirstRoot

set_option autoImplicit false

namespace ZK60.B6b.TowerExec

open ZK60.Exec
open ZK60.Sound

section Join

variable (R : List UInt8 → Bool) (L : ℕ) (key0 : Option Dig) (domain : List UInt8)
  (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)

/-- **The verifier's nest chain is a `Chain` from the start**, its queries the start and the verifier's. -/
theorem nest_chainFrom_chain (G : QB L → Dig) (its : List (NItB R L)) :
    (nestEncB R key0 domain hs L hL).Chain G ((nestEncB R key0 domain hs L hL).chainFrom G [] its)
      ([(nestEncB R key0 domain hs L hL).start]
        ++ OC.queries G ((nestEncB R key0 domain hs L hL).chainOCFrom
          (G (nestEncB R key0 domain hs L hL).start) [] its)) :=
  (nestEncB R key0 domain hs L hL).chain_chainFrom G its [] _ ChainEnc.Chain.nil

/-- **The W2 message is frozen once the verifier's chain is logged** (joins 1 and 2 of the review, with
`hroot_of_cRd`): a sub-protocol's reader on the verifier's nest chain has read round `i` as the root `r` that the W2
reading names; the chain's queries are in the log; then a longer log gives the same W2 message. -/
theorem gYlog_stable_of_cRd {E ν M γ : Type} [Field E] (A : OC (QB L) Dig γ) (rootOf : M → Option Dig)
    (xW2 : List (QB L × Dig) → Dig → ν → E) (Rr : Rounds) (W : UInt64 → ℕ) (a : ℕ) (G : QB L → Dig)
    (heads : List (NItB R L)) (S : Steps (NItB R L)) {ptr : List (List UInt8 × List Dig)}
    {pm : Option (List UInt8)} {ds : List Dig}
    (h : cRd Rr W ((cChain (nestEncB R key0 domain hs L hL) (toTN R L) S G heads).drop a) = some (ptr, pm, ds))
    (i : ℕ) (hm : Rr.hasMsg i = true) (hR : R (Rr.lab i) = false) (m : M)
    (hroot : ∀ r, rootOf m = some r → ∃ ds', ptr[i]? = some (r.toList, ds'))
    (P P' : List (QB L × Dig)) (hpre : P <+: P')
    (hq : ∀ y ∈ [(nestEncB R key0 domain hs L hL).start]
        ++ OC.queries G ((nestEncB R key0 domain hs L hL).chainOCFrom
          (G (nestEncB R key0 domain hs L hL).start) [] (heads.flatMap S.items)), y ∈ P.map Prod.fst) :
    ZK60.B6b.gYlog (absLbl (Rr.lab i)) rootOf xW2 (proverLog A P') m
      = ZK60.B6b.gYlog (absLbl (Rr.lab i)) rootOf xW2 (proverLog A P) m := by
  refine ZK60.B6b.gYlog_stable A (absLbl (Rr.lab i)) rootOf xW2 P P' hpre m (fun r hr => ?_)
  obtain ⟨ds', hi⟩ := hroot r hr
  obtain ⟨k, hg, d, hd⟩ := hroot_of_cRd R L key0 domain hs hL Rr W a G heads S h i r ds' hi hm hR
  obtain ⟨y, hy, hy'⟩ := nest_chain_absorb_logged R key0 domain hs L hL G (Rr.lab i) r k hg
    (nest_chainFrom_chain R L key0 domain hs hL G (heads.flatMap S.items)) d hd
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp (hq y hy)
  exact ⟨e, he, hy'⟩

end Join

/-! ## Join 2: the W2-root labels are not rekey labels -/

/-- The block's W2-root label (`native.rs:589`) is not a rekey label. -/
theorem rekeyR_w2Root_block : rekeyR (ascii "b6b-bind-w2-before-old-positions") = false :=
  stdStrs_not_rekey _ (by simp [stdStrs])

/-- J's W2-root label (`tower/joint.rs:142`) is not a rekey label. -/
theorem rekeyR_w2Root_joint : rekeyR (ascii "joint-classifier-w2-root-before-source-columns") = false :=
  stdStrs_not_rekey _ (by simp [stdStrs])

end ZK60.B6b.TowerExec
