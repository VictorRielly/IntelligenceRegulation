/-
D102 step 7, lane J7 tower soundness, item 6 preparation (session 14): **J's roots read at their fixed positions.**

`xOfJ` reads a root as the FIRST 32-byte absorb under `keyBytes key ++ lab` among the header's first `s` entries
(`hdrRoot`). In `JAccW` the header operations `o.1.1` are the block prover's output (only their count `hdrLen` is
fixed), so a header absorb under the root's label would be read in place of the root. Here a reader that needs no
condition on the header: the A root is the entry at index `hdrLen` (the first of J's sixteen root operations), the H
root the entry at `hdrLen + 10` (`absorb_source(A)`'s six, `M`, `β`, `γ`, `α`, then `absorb_source(H)`).

* `posRoot k lbl i hdr` (the root the entry at `i` absorbs under `keyBytes k ++ lbl`), `posRoot_mem` (it is among the
  first `s` entries when `i < s`), `posRoot_of_get`;
* `opTrace_get_absorb`, `rdJ_get`, **`rdJ_aRoot`**, **`rdJ_hRoot`**, **`posRoot_A`**, **`posRoot_H`**: for every header
  of which an acceptance's reading `rdJ` is a prefix, the position reader returns the output's roots;
* `xOfJP` (roots by position, claims by a reader), **`haR_xOfJP`**/**`hhR_xOfJP`** (`first_fs_adapt3`'s `haR`/`hhR`,
  for every header, when both positions are below `s`), `datLog_xOfJP`, **`not_src_xOfJP`** (the statement conjunct,
  as `not_src_xOfJ`).

No probability bound. Witness `nonVacuity`: a one-entry header absorbing the zero digest under `keyBytes none ++ [7]`
has `posRoot` the zero digest at position `0` (`posRoot_of_get`'s premise is met), and `none` at position `1`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JTowerSound.ClaimsRd
import ZK60Formal.Lib.SegmentRun.JTowerSound.XOf

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JTower

open ZK60.Sound
open ZK60.Exec
open ZK60.Exec.Block
open ZK60.J.Blk
open ZK60.B6b.TowerExec (Role keyBytes)
open ZK60.Circuit (GF)

/-! ## 1. The position reader -/

section Pos

/-- **The root the entry at position `i` absorbs** under `keyBytes k ++ lbl` (32 bytes of data). -/
def posRoot (k : Option Dig) (lbl : List UInt8) (i : ℕ) (hdr : List (TItem × Dig)) : Option Dig :=
  (hdr[i]?).bind (rootRd k lbl)

/-- A root the position reader reads is the data of an absorb among the header's first `s` entries. -/
theorem posRoot_mem (k : Option Dig) (lbl : List UInt8) (i s : ℕ) (hdr : List (TItem × Dig)) (r : Dig) (hi : i < s)
    (h : posRoot k lbl i hdr = some r) : ∃ d, (TItem.absorb (keyBytes k ++ lbl) r.toList, d) ∈ hdr.take s := by
  unfold posRoot at h
  obtain ⟨e, he, hr⟩ := Option.bind_eq_some_iff.mp h
  have hm : e ∈ hdr.take s := by
    apply List.mem_of_getElem?
    rw [List.getElem?_take, ite_eq_left_of_eq_true _ _ (eq_true hi)]
    exact he
  obtain ⟨t, d⟩ := e
  cases t with
  | absorb l x =>
    simp only [rootRd] at hr
    split_ifs at hr with hl
    subst hl
    rw [← Block.digOf?_some hr] at hm
    exact ⟨d, hm⟩
  | squeeze c => simp [rootRd] at hr

/-- The position reader at an entry absorbing a digest under the label. -/
theorem posRoot_of_get (k : Option Dig) (lbl : List UInt8) (i : ℕ) (hdr : List (TItem × Dig)) (r d : Dig)
    (h : hdr[i]? = some (TItem.absorb (keyBytes k ++ lbl) r.toList, d)) : posRoot k lbl i hdr = some r := by
  unfold posRoot
  rw [h, Option.bind_some]
  simp only [rootRd, ite_true]
  exact ZK60.Exec.digOf?_toList r

end Pos

/-! ## 2. On an acceptance's reading -/

section Run

variable {L : ℕ} {SrcC FP : Type} {J : JParams SrcC FP} (pr : JMProf J)

/-- The trace entry of an absorb after a list `a`. -/
theorem opTrace_get_absorb (H : HIn → Dig) (t : Tr) (a : List Op) (l x : List UInt8) (b : List Op) :
    ∃ d, (opTrace H t (a ++ .absorb l x :: b))[a.length]? = some (.absorb l x, d) := by
  rw [opTrace_append, List.getElem?_append_right (by rw [opTrace_length]), opTrace_length, Nat.sub_self, opTrace]
  exact ⟨_, rfl⟩

/-- The reading's entry of an absorb of J's operations. -/
theorem rdJ_get (key : Option Dig) (domain : List UInt8) (off : Option Dig → UInt64) (G : QB L → Dig) (o : JOut)
    (a b : List Op) (l x : List UInt8) (h : Link.stpsOps (vSJ pr o) = a ++ .absorb l x :: b) :
    ∃ d, (rdJ pr key domain off G o)[a.length]? = some (.absorb (keyBytes key ++ l) x, d) := by
  obtain ⟨d, hd⟩ := opTrace_get_absorb (liftH G) (Tr.newKeyed (liftH G) domain key) a l x b
  refine ⟨d, ?_⟩
  rw [rdJ, h, List.getElem?_map, hd]
  rfl

theorem jRootOps_headA (sA sH : SrcShape) (c : Core) (X : List Op) :
    jRootOps sA sH c ++ X = .absorb labA c.aRoot.toList :: ((jRootOps sA sH c).tail ++ X) := rfl

theorem jRootOps_splitH (sA sH : SrcShape) (c : Core) (X : List Op) :
    jRootOps sA sH c ++ X
      = (jRootOps sA sH c).take 10 ++ .absorb labH c.hRoot.toList :: ((jRootOps sA sH c).drop 11 ++ X) := rfl

theorem jRootOps_take10 (sA sH : SrcShape) (c : Core) : ((jRootOps sA sH c).take 10).length = 10 := rfl

/-- **The reading's entry at `|header|` absorbs the A root.** -/
theorem rdJ_aRoot (key : Option Dig) (domain : List UInt8) (off : Option Dig → UInt64) (G : QB L → Dig) (o : JOut) :
    ∃ d, (rdJ pr key domain off G o)[o.1.1.length]? = some (.absorb (keyBytes key ++ labA) o.2.aRoot.toList, d) := by
  refine rdJ_get pr key domain off G o o.1.1 ((jRootOps J.srcA J.srcH o.2).tail ++ (fullOps J.P 0 o.2.slots
    ++ Link.stpsOps (Link.mStps pr.S o.2.maskOpen))) labA o.2.aRoot.toList ?_
  rw [stpsOps_vSJ, jAllOps, List.append_assoc, List.append_assoc, jRootOps_headA]

/-- **The reading's entry at `|header| + 10` absorbs the H root.** -/
theorem rdJ_hRoot (key : Option Dig) (domain : List UInt8) (off : Option Dig → UInt64) (G : QB L → Dig) (o : JOut) :
    ∃ d, (rdJ pr key domain off G o)[o.1.1.length + 10]? = some (.absorb (keyBytes key ++ labH) o.2.hRoot.toList, d) := by
  have h := rdJ_get pr key domain off G o (o.1.1 ++ (jRootOps J.srcA J.srcH o.2).take 10)
    ((jRootOps J.srcA J.srcH o.2).drop 11 ++ (fullOps J.P 0 o.2.slots ++ Link.stpsOps (Link.mStps pr.S o.2.maskOpen)))
    labH o.2.hRoot.toList (by
      rw [stpsOps_vSJ, jAllOps, List.append_assoc, List.append_assoc, List.append_assoc, jRootOps_splitH])
  rwa [List.length_append, jRootOps_take10] at h

/-- An entry of a prefix is the header's entry. -/
theorem get_of_prefix {α : Type} (l h : List α) (i : ℕ) (e : α) (hp : l <+: h) (he : l[i]? = some e) : h[i]? = some e := by
  obtain ⟨r, rfl⟩ := hp
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp he).1, he]

/-- **The position reader returns the A root** on every header of which an acceptance's reading is a prefix. -/
theorem posRoot_A (key : Option Dig) (domain : List UInt8) (off : Option Dig → UInt64) (G : QB L → Dig) (o : JOut)
    (hdr : List (TItem × Dig)) (hp : rdJ pr key domain off G o <+: hdr) :
    posRoot key labA o.1.1.length hdr = some o.2.aRoot := by
  obtain ⟨d, hd⟩ := rdJ_aRoot pr key domain off G o
  exact posRoot_of_get key labA _ hdr o.2.aRoot d (get_of_prefix _ _ _ _ hp hd)

/-- **The position reader returns the H root** on every header of which an acceptance's reading is a prefix. -/
theorem posRoot_H (key : Option Dig) (domain : List UInt8) (off : Option Dig → UInt64) (G : QB L → Dig) (o : JOut)
    (hdr : List (TItem × Dig)) (hp : rdJ pr key domain off G o <+: hdr) :
    posRoot key labH (o.1.1.length + 10) hdr = some o.2.hRoot := by
  obtain ⟨d, hd⟩ := rdJ_hRoot pr key domain off G o
  exact posRoot_of_get key labH _ hdr o.2.hRoot d (get_of_prefix _ _ _ _ hp hd)

end Run

/-! ## 3. The statement reader with positional roots -/

section Reader

/-- **J's statement reader with positional roots**: the A root at `iA`, the H root at `iH`, claims by `cl`. -/
def xOfJP (key : Option Dig) (labA labH : List UInt8) (iA iH : ℕ) (cl : List (TItem × Dig) → Acc)
    (hdr : List (TItem × Dig)) : SxJ :=
  (posRoot key labA iA hdr, posRoot key labH iH hdr, cl hdr)

/-- **`haR` of `first_fs_adapt3` at `xOfJP`**, for every header, when `iA < s`. -/
theorem haR_xOfJP (key : Option Dig) (labA labH : List UInt8) (iA iH s : ℕ) (cl : List (TItem × Dig) → Acc)
    (hiA : iA < s) : ∀ hdr a, aRJ (xOfJP key labA labH iA iH cl hdr) = some a →
      ∃ d, (TItem.absorb (keyBytes key ++ labA) a.toList, d) ∈ hdr.take s :=
  fun hdr a h => posRoot_mem key labA iA s hdr a hiA h

/-- **`hhR` of `first_fs_adapt3` at `xOfJP`**, for every header, when `iH < s`. -/
theorem hhR_xOfJP (key : Option Dig) (labA labH : List UInt8) (iA iH s : ℕ) (cl : List (TItem × Dig) → Acc)
    (hiH : iH < s) : ∀ hdr r, hRJ (xOfJP key labA labH iA iH cl hdr) = some r →
      ∃ d, (TItem.absorb (keyBytes key ++ labH) r.toList, d) ∈ hdr.take s :=
  fun hdr r h => posRoot_mem key labH iH s hdr r hiH h

variable {K : Type} [Field K] [Algebra GF K] {μ : Type} [Fintype μ] {kr : ℕ}
variable (tags : Role → MTag) (L : ℕ) (h64 : 64 ≤ L)

/-- The bind's log-read data at `xOfJP` with both roots named. -/
theorem datLog_xOfJP {h : ℕ} {γ : Type} (A : OC (QB L) Dig γ) (absOf : QB L → Option Dig) (nA dA dH : ℕ)
    (pos : Fin (2 ^ h) → ℕ) (rows : ℕ) (coef : Cm → Block.ZClaim → (Fin kr → Bool) → μ → K) (U : K)
    (P : BlockParams) (wT : ℕ) (key : Option Dig) (labA labH : List UInt8) (iA iH : ℕ)
    (cl : List (TItem × Dig) → Acc) (Plog : List (QB L × Dig)) (hdr : List (TItem × Dig)) (a r : Dig)
    (ha : posRoot key labA iA hdr = some a) (hh : posRoot key labH iH hdr = some r) :
    datLog tags L h64 A absOf nA dA dH pos rows (CfJ coef P wT) (vfJ U P wT) aRJ hRJ Plog
        (xOfJP key labA labH iA iH cl hdr)
      = ⟨padC (towerC coef P (cl hdr)) wT, padV (towerV U P (cl hdr)) wT,
          vxLog tags L h64 A absOf nA dA dH pos kr rows Plog a r⟩ := by
  unfold datLog
  simp only [aRJ, hRJ, xOfJP, ha, hh]
  rfl

/-- **The statement conjunct at `xOfJP`** (as `not_src_xOfJ`). -/
theorem not_src_xOfJP {h : ℕ} {γ : Type} (A : OC (QB L) Dig γ) (absOf : QB L → Option Dig) (nA dA dH : ℕ)
    (pos : Fin (2 ^ h) → ℕ) (rows : ℕ) (coef : Cm → Block.ZClaim → (Fin kr → Bool) → μ → K) (U : K)
    (P : BlockParams) (wT : ℕ) (key : Option Dig) (labA labH : List UInt8) (iA iH : ℕ)
    (cl : List (TItem × Dig) → Acc) (Plog : List (QB L × Dig)) (hdr : List (TItem × Dig)) (a r : Dig)
    (ha : posRoot key labA iA hdr = some a) (hh : posRoot key labH iH hdr = some r)
    (enc : (μ → K) →ₗ[K] (Fin (2 ^ h) → K)) (e : ℕ) (acc : Acc) (V : (Fin kr → Bool) → Fin (2 ^ h) → K)
    (hacc : cl hdr = acc) (hV : vxLog tags L h64 A absOf nA dA dH pos kr rows Plog a r = V)
    (hn : (towerClaims P acc).length ≤ wT)
    (hsrc : ¬ ZK60.B6b.FirstSrcGood enc e (towerC coef P acc) (towerV U P acc) V) :
    ¬ ZK60.B6b.FirstSrcGood enc e
      (datLog tags L h64 A absOf nA dA dH pos rows (CfJ coef P wT) (vfJ U P wT) aRJ hRJ Plog
        (xOfJP key labA labH iA iH cl hdr)).C
      (datLog tags L h64 A absOf nA dA dH pos rows (CfJ coef P wT) (vfJ U P wT) aRJ hRJ Plog
        (xOfJP key labA labH iA iH cl hdr)).v
      (datLog tags L h64 A absOf nA dA dH pos rows (CfJ coef P wT) (vfJ U P wT) aRJ hRJ Plog
        (xOfJP key labA labH iA iH cl hdr)).V := by
  rw [datLog_xOfJP tags L h64 A absOf nA dA dH pos rows coef U P wT key labA labH iA iH cl Plog hdr a r ha hh]
  dsimp only
  rw [hacc, hV]
  exact not_pad_of_not enc e _ _ V wT hn hsrc

end Reader

end ZK60.Lib.SegmentRun.JTower

namespace ZK60.Lib.SegmentRun.JTowerSound.PosRd

open ZK60.Exec ZK60.Lib.SegmentRun.JTower

/-- The fixture's zero digest. -/
def prZero : Dig := ⟨List.replicate 32 0, by simp⟩

/-- The fixture's header: one entry absorbing the zero digest under `keyBytes none ++ [7]`. -/
def prHdr : List (TItem × Dig) := [(TItem.absorb (ZK60.B6b.TowerExec.keyBytes none ++ [7]) prZero.toList, prZero)]

/-- The component's non-vacuity (gate convention): `posRoot_of_get`'s premise is met at position `0` of `prHdr`, the
reader returns the zero digest there and `none` at position `1`. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := prHdr[0]? = some (TItem.absorb (ZK60.B6b.TowerExec.keyBytes none ++ [7]) prZero.toList, prZero)
  honestAccepts _ := posRoot none [7] 0 prHdr = some prZero ∧ posRoot none [7] 1 prHdr = none

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨(), rfl, posRoot_of_get none [7] 0 prHdr prZero prZero rfl, rfl⟩

end ZK60.Lib.SegmentRun.JTowerSound.PosRd
