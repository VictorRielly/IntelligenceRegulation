/-
D102 step 7, lane J7 closure: **KeySep at J by computation** (`hsep` of `PosJ.hposN_J` / `InvR.hposN_JR`).

The keys are `blake3::derive_key(context, profile)` outputs (`zkp-core/src/hashtag.rs`, `HashTag::for_profile`). Here
they are COMPUTED in Lean by the library's executable BLAKE3 (`ZK60Formal.ExecBlake3`, `Blake3.deriveKey`, validated
against the official vectors by `L5Check`), at J's profile strings, and the distinctness is decided by the kernel:

* `ksDerive ctx prof` (`toDig (Blake3.deriveKey (ascii ctx) (ascii prof) 32)`), the four contexts `ksCtxT` / `ksCtxC` /
  `ksCtxL` / `ksCtxN` (`hashtag.rs`), J's block profile `jBlockProfJ` (the Shieldstral W16B6B block paired with the
  run profile `w16b6j`), the opening profile `jOpenProfJ` (`kOpen`) and the joint opening profile `jJointProfJ`
  (`kJoint`);
* `jMaskTagJ` (the block tag's column / leaf / node keys) and `jKsJ` (J's transcript keys: the run key, `kOpen`,
  `kJoint`; no other hand-off key, `results/zk60_claude_keysep_j_20261205/README.md`);
* the pins `litRunJ` … `litNodeJ` (the values of `results/zk60_claude_keysep_j_20261205/keysep_check_output.txt`) and
  `*_lit` (each derived key IS its pin, by kernel evaluation: `decide +kernel`, no axiom beyond the three);
* **`keySep_J`**: `KeySep jMaskTagJ k` for every `k ∈ jKsJ`; **`hsep_J`**: `hposN_J`'s `hsep` at any instance whose mask
  tag is `jMaskTagJ` (`hV`, a value equation of the installed record) and whose transcript keys are among `jKsJ`
  (`hKs`).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the run key is in `jKsJ` and key-separated from the tag; failure fixture
`fxKs_dup`: at the tag's own column key KeySep fails (the inequalities are load-bearing).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.ExecBlake3
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.PosJ
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.KeySepJ

open ZK60 ZK60.Exec
open ZK60.HonestShield (KeySep)
open ZK60.Lib.SegmentRun.JHonest.WireVerify (PublicInstance)

/-! ## 1. The derived keys at J -/

/-- `ByteArray` of a byte list. -/
def ksBa (l : List UInt8) : ByteArray := ⟨l.toArray⟩

/-- `blake3::derive_key(context, profile)` as a digest. -/
def ksDerive (ctx prof : String) : Dig := toDig (Blake3.deriveKey (ksBa (ascii ctx)) (ksBa (ascii prof)) 32)

/-- The transcript key's context (`hashtag.rs`). -/
def ksCtxT : String := "hashline-zk-mr1 2026-09-20 fiat-shamir transcript"
/-- The column key's context. -/
def ksCtxC : String := "hashline-zk-mr1 2026-09-20 pcs column digest"
/-- The leaf key's context. -/
def ksCtxL : String := "hashline-zk-mr1 2026-09-20 pcs salted merkle leaf"
/-- The node key's context. -/
def ksCtxN : String := "hashline-zk-mr1 2026-09-20 pcs merkle inner node"

/-- J's block profile (`shape.rs`, the block paired with the run profile `w16b6j`). -/
def jBlockProfJ : String := "hashline-zk-mr1/private-block-shieldstral-3b-t128-lh24-w16b6b/2"
/-- `OPENING_PROFILE` (`wide/row_fold/native.rs`). -/
def jOpenProfJ : String := "hashline-zk-mr1/b6b-wide-opening-dev-only/1"
/-- `JOINT_OPENING` (`wide/row_fold/native/tower/joint.rs`). -/
def jJointProfJ : String := "hashline-zk-mr1/b6b-joint-classifier-boundary-opening-dev-only/1"

/-- **J's mask tag**: the block profile's column, leaf and node keys. -/
def jMaskTagJ : MTag := ⟨some (ksDerive ksCtxC jBlockProfJ), some (ksDerive ksCtxL jBlockProfJ),
  some (ksDerive ksCtxN jBlockProfJ)⟩

/-- **J's transcript keys**: the run key, `kOpen`, `kJoint`. -/
def jKsJ : List (Option Dig) :=
  [some (ksDerive ksCtxT jBlockProfJ), some (ksDerive ksCtxT jOpenProfJ), some (ksDerive ksCtxT jJointProfJ)]

/-! ## 2. The pins, by kernel evaluation -/

/-- Pinned: the run key (the block profile's transcript key). -/
def litRunJ : Dig := ⟨[0x47, 0xa2, 0x50, 0x92, 0x77, 0x7e, 0xe7, 0xa7, 0x0d, 0x69, 0x3d, 0x0e, 0xd6, 0x99, 0x2f, 0x0a,
  0x99, 0x2c, 0xec, 0x1d, 0x00, 0xa0, 0x01, 0x73, 0x71, 0x3b, 0xd6, 0x3c, 0x71, 0x87, 0xff, 0xf0], rfl⟩

/-- Pinned: `kOpen` (the opening profile's transcript key). -/
def litOpenJ : Dig := ⟨[0x08, 0x9d, 0x07, 0x93, 0xa5, 0x7e, 0xfb, 0xf9, 0x33, 0x7a, 0x7f, 0x57, 0x3c, 0x52, 0x4a, 0x70,
  0x5b, 0x3a, 0x9f, 0x62, 0x2d, 0xa9, 0xad, 0xb5, 0x5e, 0xa1, 0x6b, 0x42, 0xe8, 0xad, 0xb2, 0x36], rfl⟩

/-- Pinned: `kJoint` (the joint opening profile's transcript key). -/
def litJointJ : Dig := ⟨[0xc5, 0x41, 0xb5, 0x6b, 0xbd, 0x99, 0xba, 0xac, 0x81, 0xf3, 0x6e, 0x23, 0xd5, 0x87, 0x3a, 0x2d,
  0xe9, 0x26, 0x36, 0x49, 0xc3, 0x5c, 0x42, 0x73, 0x7f, 0x62, 0x92, 0xbe, 0xf7, 0x6f, 0xc0, 0x83], rfl⟩

/-- Pinned: the block tag's column key. -/
def litColJ : Dig := ⟨[0xbf, 0x5b, 0xf7, 0x9c, 0xce, 0xe1, 0x76, 0x54, 0xeb, 0x55, 0x03, 0x12, 0xee, 0x52, 0xbf, 0x0c,
  0xdd, 0x63, 0xe7, 0x70, 0x85, 0xf7, 0x04, 0x33, 0x68, 0x22, 0x8e, 0x8a, 0x7a, 0x84, 0x63, 0x7f], rfl⟩

/-- Pinned: the block tag's leaf key. -/
def litLeafJ : Dig := ⟨[0xc2, 0x06, 0x4e, 0xfe, 0x9d, 0x83, 0xd2, 0xd1, 0x59, 0x3c, 0xb3, 0xc3, 0x8a, 0x79, 0x51, 0xe9,
  0xcc, 0x05, 0xdc, 0xf8, 0x11, 0x07, 0x3a, 0x8d, 0x60, 0xb0, 0xac, 0x6c, 0x4b, 0x37, 0x42, 0x86], rfl⟩

/-- Pinned: the block tag's node key. -/
def litNodeJ : Dig := ⟨[0x01, 0x83, 0x77, 0xda, 0x1a, 0xe1, 0x28, 0xa1, 0xec, 0x3e, 0xbd, 0x0f, 0xc1, 0x46, 0xfc, 0x9f,
  0x3d, 0x10, 0x76, 0xac, 0x03, 0x04, 0xc9, 0x99, 0x23, 0x16, 0x26, 0xb7, 0x14, 0x99, 0xf9, 0x24], rfl⟩

theorem litRunJ_lit : ksDerive ksCtxT jBlockProfJ = litRunJ := by decide +kernel
theorem litOpenJ_lit : ksDerive ksCtxT jOpenProfJ = litOpenJ := by decide +kernel
theorem litJointJ_lit : ksDerive ksCtxT jJointProfJ = litJointJ := by decide +kernel
theorem litColJ_lit : ksDerive ksCtxC jBlockProfJ = litColJ := by decide +kernel
theorem litLeafJ_lit : ksDerive ksCtxL jBlockProfJ = litLeafJ := by decide +kernel
theorem litNodeJ_lit : ksDerive ksCtxN jBlockProfJ = litNodeJ := by decide +kernel

/-! ## 3. KeySep at J -/

/-- Two keys equal to distinct pins are distinct. -/
theorem some_ne_lits {a b a' b' : Dig} (ha : a = a') (hb : b = b') (h : a' ≠ b') : some a ≠ some b := by
  rw [ha, hb]
  exact fun e => h (Option.some.inj e)

/-- **KeySep at J**: the block tag's three keys are pairwise distinct and distinct from each of J's transcript keys. -/
theorem keySep_J : ∀ k ∈ jKsJ, KeySep jMaskTagJ k := by
  intro k hk
  simp only [jKsJ, List.mem_cons, List.not_mem_nil, or_false] at hk
  have hcl : jMaskTagJ.col ≠ jMaskTagJ.leaf := some_ne_lits litColJ_lit litLeafJ_lit (by decide)
  have hcn : jMaskTagJ.col ≠ jMaskTagJ.node := some_ne_lits litColJ_lit litNodeJ_lit (by decide)
  have hln : jMaskTagJ.leaf ≠ jMaskTagJ.node := some_ne_lits litLeafJ_lit litNodeJ_lit (by decide)
  rcases hk with rfl | rfl | rfl
  · exact ⟨hcl, hcn, hln, some_ne_lits litColJ_lit litRunJ_lit (by decide),
      some_ne_lits litLeafJ_lit litRunJ_lit (by decide), some_ne_lits litNodeJ_lit litRunJ_lit (by decide)⟩
  · exact ⟨hcl, hcn, hln, some_ne_lits litColJ_lit litOpenJ_lit (by decide),
      some_ne_lits litLeafJ_lit litOpenJ_lit (by decide), some_ne_lits litNodeJ_lit litOpenJ_lit (by decide)⟩
  · exact ⟨hcl, hcn, hln, some_ne_lits litColJ_lit litJointJ_lit (by decide),
      some_ne_lits litLeafJ_lit litJointJ_lit (by decide), some_ne_lits litNodeJ_lit litJointJ_lit (by decide)⟩

/-- **`hsep` AT J** (`PosJ.hposN_J`'s / `InvR.hposN_JR`'s premise): at an instance whose mask tag is J's (`hV`) and
whose transcript keys are among J's (`hKs`). -/
theorem hsep_J {PB : Type} (V : PublicInstance PB) (hV : V.maskTag = jMaskTagJ) (Ks : Option Dig → Prop)
    (hKs : ∀ k, Ks k → k ∈ jKsJ) : ∀ k, Ks k → KeySep V.maskTag k := by
  intro k h
  rw [hV]
  exact keySep_J k (hKs k h)

/-! ## Non-vacuity -/

/-- **Failure fixture**: at the tag's own column key KeySep fails. -/
theorem fxKs_dup : ¬ KeySep jMaskTagJ jMaskTagJ.col := fun h => h.col_ne_key rfl

/-- The component's non-vacuity (gate convention): the run key is one of J's transcript keys and is key-separated from
J's tag; KeySep fails at the tag's own column key. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Option Dig
  premises k := k ∈ jKsJ
  honestAccepts k := KeySep jMaskTagJ k ∧ ¬ KeySep jMaskTagJ jMaskTagJ.col

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨some (ksDerive ksCtxT jBlockProfJ), List.mem_cons_self .., keySep_J _ (List.mem_cons_self ..), fxKs_dup⟩

end ZK60.Lib.SegmentRun.JRunSoundClosure.KeySepJ
