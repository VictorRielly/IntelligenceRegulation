/-
D102 step 7, lane J7 tower soundness, record item 2 part (i) (session 17): **the scheduled reader on a run of
message rounds of a keyed transcript.**

The first rung's head (`JFirst.R₂h`) and BAT tail (`JFirst.R₃`) read, on the code's chain, runs of rounds of the
same shape: one message absorb under the round's label, then the round's squeeze run (`ε`: the mask-sum absorb and one
squeeze; a fold round: `advance`'s absorb and one squeeze; the positions: the W2 root absorb and `m2` squeezes; the BAT:
the label absorb and `1 + 2t` squeezes). On the nest chain those entries are the executable's trace read through
`keyE` (`exec_seg2_chain`, `WinC`). Generic statement:

* `rdStps rs`: the steps of the rounds `rs` (label, message, width): `[ab l x, sq w]` per round;
* `rdOut rs es`: the reading of those rounds off entries `es` (each round: its message and the digests of the `w`
  entries after its absorb);
* **`cRd_rdStps`**: from between rounds, the reader on the keyed trace of `rdStps rs` reads exactly the rounds
  `rdOut rs ..`, when the rounds' messages, labels (`keyBytes k ++ l`) and widths are the reader's and the squeeze runs
  start where the widths agree (`StpOK`, as the parse);
* `rdOut_length`, `rdOut_map_fst`: the reading has one round per round, its messages the rounds' messages.

No probability bound. Witness `nonVacuity`: `rdOut` of one round (message `[5]`, width `1`) off a concrete entry list
is that message with the squeeze's digest, and `rdStps` of it is the absorb and the one-squeeze run.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JTowerSound.CutWin

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JTower

open ZK60.Sound
open ZK60.Exec
open ZK60.B6b.TowerExec (keyBytes)

section RdRounds

/-- **The steps of a run of message rounds**: per round (label, message, width), its absorb and its squeeze run. -/
def rdStps (rs : List (List UInt8 × List UInt8 × ℕ)) : List Link.Stp :=
  rs.flatMap (fun r => [Link.Stp.ab r.1 r.2.1, Link.Stp.sq r.2.2])

/-- **The reading of a run of message rounds off entries**: per round, its message and the digests of the `w` entries
after its absorb. -/
def rdOut {D : Type} : List (List UInt8 × List UInt8 × ℕ) → List (TItem × D) → List (List UInt8 × List D)
  | [], _ => []
  | r :: rs, es => (r.2.1, ((es.drop 1).take r.2.2).map Prod.snd) :: rdOut rs (es.drop (1 + r.2.2))

theorem rdStps_cons (r : List UInt8 × List UInt8 × ℕ) (rs : List (List UInt8 × List UInt8 × ℕ)) :
    rdStps (r :: rs) = Link.Stp.ab r.1 r.2.1 :: Link.Stp.sq r.2.2 :: rdStps rs := by
  simp [rdStps]

theorem rdOut_length {D : Type} : ∀ (rs : List (List UInt8 × List UInt8 × ℕ)) (es : List (TItem × D)),
    (rdOut rs es).length = rs.length
  | [], _ => rfl
  | _ :: rs, es => by rw [rdOut, List.length_cons, List.length_cons, rdOut_length rs]

theorem rdOut_map_fst {D : Type} : ∀ (rs : List (List UInt8 × List UInt8 × ℕ)) (es : List (TItem × D)),
    (rdOut rs es).map Prod.fst = rs.map (fun r => r.2.1)
  | [], _ => rfl
  | _ :: rs, es => by rw [rdOut, List.map_cons, List.map_cons, rdOut_map_fst rs]

variable (H : HIn → Dig)

/-- An absorb keeps the counter. -/
theorem absorb_counter (t : Tr) (l x : List UInt8) : (t.absorb H l x).counter = t.counter := by
  have h := runOps_counter H [Op.absorb l x] t
  exact h

/-- **The scheduled reader on a run of message rounds of a keyed transcript.** -/
theorem cRd_rdStps (R : Rounds) (W : UInt64 → ℕ) (k : Option Dig) (off : Option Dig → UInt64) :
    ∀ (rs : List (List UInt8 × List UInt8 × ℕ)) (t : Tr) (ptr : List (List UInt8 × List Dig)),
      ptr.length + rs.length ≤ R.n →
      (∀ i (hi : i < rs.length), R.hasMsg (ptr.length + i) = true ∧ R.lab (ptr.length + i) = keyBytes k ++ rs[i].1
        ∧ R.w (ptr.length + i) = rs[i].2.2) →
      Link.StpOK (fun c => W (c + off k)) t.counter (rdStps rs) →
      ((opTrace H t (Link.stpsOps (rdStps rs))).map (keyE k off)).foldl (cRdStep R W) (some (ptr, none, []))
        = some (ptr ++ rdOut rs ((opTrace H t (Link.stpsOps (rdStps rs))).map (keyE k off)), none, [])
  | [], t, ptr, _, _, _ => by
    simp [rdStps, rdOut, Link.stpsOps, opTrace]
  | r :: rs, t, ptr, hn, hr, hok => by
    obtain ⟨l, x, w⟩ := r
    obtain ⟨hm0, hl0, hw0⟩ := hr 0 (by simp)
    simp only [List.getElem_cons_zero, Nat.add_zero] at hm0 hl0 hw0
    rw [rdStps_cons] at hok ⊢
    obtain ⟨hWc, hw, hok'⟩ := hok
    simp only at hWc hw hok' hw0 hl0
    have hlt : ptr.length < R.n := by
      rw [List.length_cons] at hn
      omega
    set t1 := t.absorb H l x with ht1
    set t2 := runOps H t1 (List.replicate w Op.squeeze) with ht2
    have hc1 : t1.counter = t.counter := absorb_counter H t l x
    have hc2 : t2.counter = t.counter + UInt64.ofNat w := by
      rw [ht2, runOps_counter, hc1]
      have := Link.opsCtr_stpsOps t.counter [Link.Stp.sq w]
      simp only [Link.stpsOps, List.flatMap_cons, List.flatMap_nil, List.append_nil, Link.Stp.ops] at this
      rw [this]
      simp [Link.stpsSq, Link.Stp.nsq]
    have htr : opTrace H t (Link.stpsOps (Link.Stp.ab l x :: Link.Stp.sq w :: rdStps rs))
        = (TItem.absorb l x, t1.state) :: (opTrace H t1 (List.replicate w Op.squeeze)
          ++ opTrace H t2 (Link.stpsOps (rdStps rs))) := by
      rw [Link.stpsOps_cons, Link.stpsOps_cons]
      show opTrace H t (Op.absorb l x :: (List.replicate w Op.squeeze ++ Link.stpsOps (rdStps rs))) = _
      rw [opTrace, Block.opTrace_append]
    rw [htr, List.map_cons, List.map_append, List.foldl_cons, List.foldl_append]
    have hab : cRdStep R W (some (ptr, none, [])) (keyE k off (TItem.absorb l x, t1.state))
        = some (ptr, some x, []) := by
      show cRdStep R W (some (ptr, none, [])) (TItem.absorb (keyBytes k ++ l) x, t1.state) = _
      simp [cRdStep, not_le.mpr hlt, hm0, hl0]
    rw [hab]
    obtain ⟨w', rfl⟩ : ∃ w', w = w' + 1 := ⟨w - 1, by omega⟩
    have hsq := cRd_sqRun R W ptr (some x) hlt (by rw [hm0]; rfl)
      ((opTrace H t1 (List.replicate (w' + 1) Op.squeeze)).map (keyE k off)) []
      (by rw [Link.opTrace_rep_succ, List.map_cons]; exact List.cons_ne_nil _ _)
      (by
        intro e he
        obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he
        obtain ⟨c, hc⟩ := Link.opTrace_rep_sq H (w' + 1) t1 e0 he0
        exact ⟨c + off k, by show keyT k off e0.1 = _; rw [hc]; rfl⟩)
      (by rw [List.length_nil, Nat.zero_add, List.length_map, Block.opTrace_length, List.length_replicate, hw0])
      (by
        intro _ c dg rest' hes
        rw [Link.opTrace_rep_succ, List.map_cons] at hes
        have h1 := (List.cons.inj hes).1
        have h2 : c = t1.counter + off k := by
          have := congrArg Prod.fst h1
          exact (TItem.squeeze.inj this).symm
        rw [h2, hc1, hWc, hw0])
    rw [hsq]
    have ih := cRd_rdStps R W k off rs t2 (ptr ++ [((some x).getD [], [] ++ ((opTrace H t1
      (List.replicate (w' + 1) Op.squeeze)).map (keyE k off)).map Prod.snd)])
      (by rw [List.length_append, List.length_singleton]; rw [List.length_cons] at hn; omega)
      (by
        intro i hi
        obtain ⟨a, b, c⟩ := hr (i + 1) (by rw [List.length_cons]; omega)
        rw [List.length_append, List.length_singleton]
        refine ⟨by rw [show ptr.length + 1 + i = ptr.length + (i + 1) by omega]; exact a,
          by rw [show ptr.length + 1 + i = ptr.length + (i + 1) by omega]; exact b,
          by rw [show ptr.length + 1 + i = ptr.length + (i + 1) by omega]; exact c⟩)
      (by rw [hc2]; exact hok')
    rw [ih]
    congr 1
    rw [Prod.mk.injEq]
    refine ⟨?_, rfl⟩
    rw [List.append_assoc]
    congr 1
    rw [rdOut]
    have hlen : ((opTrace H t1 (List.replicate (w' + 1) Op.squeeze)).map (keyE k off)).length = w' + 1 := by
      rw [List.length_map, Block.opTrace_length, List.length_replicate]
    rw [List.drop_one, List.tail_cons, List.take_left' hlen, List.nil_append,
      show 1 + (w' + 1) = (w' + 1) + 1 by omega, List.drop_succ_cons, List.drop_left' hlen]
    rfl

end RdRounds

end ZK60.Lib.SegmentRun.JTower

namespace ZK60.Lib.SegmentRun.JTowerSound.RdRounds

open ZK60.Exec ZK60.Lib.SegmentRun.JTower

/-- The component's non-vacuity (gate convention): one round (label `[1]`, message `[5]`, width `1`): `rdStps` is the
absorb and the one-squeeze run, and `rdOut` off the entries "absorb, squeeze (digest 7), absorb" reads the message
with the digest `7`; a round of width `2` off the same entries reads a different reading (one digest short is still
read as the entries there: `[7, 0]`). -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := rdStps [([1], [5], 1)] = [Link.Stp.ab [1] [5], Link.Stp.sq 1]
  honestAccepts _ := rdOut [([1], [5], 1)] [(TItem.absorb [1] [5], (0 : ℕ)), (TItem.squeeze 0, 7),
      (TItem.absorb [2] [6], 0)] = [([5], [7])]
    ∧ rdOut [([1], [5], 2)] [(TItem.absorb [1] [5], (0 : ℕ)), (TItem.squeeze 0, 7), (TItem.absorb [2] [6], 0)]
      ≠ [([5], [7])]

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨(), rfl, rfl, by decide⟩

end ZK60.Lib.SegmentRun.JTowerSound.RdRounds
