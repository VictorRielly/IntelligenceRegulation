/-
D103 vacuity fix, review item (coordinator, 2026-12-03): **a codec at the code's statement and message types.** The
code hashes statements and messages as byte strings (`absorb label data`), of at most `Lq` bytes per hash input with
`2^20 ≤ Lq < 2^64` (`JRunInst.lean`'s frame bounds), and squeezes with a `UInt64` counter. `bytesCodec` hashes
statements of at most `Ls` bytes and messages of at most `Lm` bytes, as absorbs under the labels `"s"` and `"m"`, into
the code's items of at most `L` bytes (`ItB L`), and squeeze counters as the code's squeezes; it is faithful on every
statement, every message and every counter below `2^64`. `jBytesCodec` is the instance at `L = 2^20`; `jBytesChain` is
the code's chain `chainEncB` on `QB (2^20)`. `FSCodec.lean`'s bounds (`fs_codec_sound_of_rbrWideT`,
`fs_codec_sound_of_zpath`) apply at these types; `Lib/IOPComponent.lean`'s `fs_sound_bytes_fixture` applies one.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.FSCodec
import ZK60Formal.ExecSumcheckFS

set_option autoImplicit false

namespace ZK60.Sound

/-- Byte strings of at most `n` bytes. -/
abbrev ByteStr (n : ℕ) := {l : List UInt8 // l.length ≤ n}

/-- A statement, a message or a squeeze counter as the code's item. -/
def bytesItem (Ls Lm : ℕ) : PItem (ByteStr Ls) (ByteStr Lm) → ZK60.Exec.TItem
  | .stmt x => .absorb [115] x.1
  | .msg m => .absorb [109] m.1
  | .sq c => .squeeze (UInt64.ofNat c)

theorem bytesItem_ok (Ls Lm L : ℕ) (hs : 49 + Ls ≤ L) (hm : 49 + Lm ≤ L) (hL : 47 ≤ L) (hLs : Ls < 2 ^ 64)
    (hLm : Lm < 2 ^ 64) : ∀ p, (bytesItem Ls Lm p).Ok ∧ (bytesItem Ls Lm p).len ≤ L
  | .stmt x => ⟨⟨by simp, lt_of_le_of_lt x.2 hLs⟩, by
      show 48 + [115].length + x.1.length ≤ L
      have := x.2
      simp only [List.length_singleton]
      omega⟩
  | .msg m => ⟨⟨by simp, lt_of_le_of_lt m.2 hLm⟩, by
      show 48 + [109].length + m.1.length ≤ L
      have := m.2
      simp only [List.length_singleton]
      omega⟩
  | .sq _ => ⟨trivial, hL⟩

/-- Reading a code item back: an absorb under `"m"` of at most `Lm` bytes is a message, any other absorb of at most `Ls`
bytes a statement, a squeeze its counter; anything else the empty statement. -/
def bytesView (Ls Lm : ℕ) : ZK60.Exec.TItem → PItem (ByteStr Ls) (ByteStr Lm)
  | .squeeze c => .sq c.toNat
  | .absorb l x =>
      if l = [109] then (if h : x.length ≤ Lm then .msg ⟨x, h⟩ else .stmt ⟨[], Nat.zero_le _⟩)
      else (if h : x.length ≤ Ls then .stmt ⟨x, h⟩ else .stmt ⟨[], Nat.zero_le _⟩)

/-- **The codec of bounded byte strings into the code's items of at most `L` bytes**, faithful on every statement,
message and counter below `2^64`. -/
def bytesCodec (Ls Lm L : ℕ) (hs : 49 + Ls ≤ L) (hm : 49 + Lm ≤ L) (hL : 47 ≤ L) (hLs : Ls < 2 ^ 64)
    (hLm : Lm < 2 ^ 64) : PCodec (ByteStr Ls) (ByteStr Lm) (ZK60.Exec.ItB L) (2 ^ 64) where
  enc p := ⟨bytesItem Ls Lm p, bytesItem_ok Ls Lm L hs hm hL hLs hLm p⟩
  view it := bytesView Ls Lm it.1
  view_stmt x := by
    obtain ⟨x, hx⟩ := x
    show bytesView Ls Lm (.absorb [115] x) = .stmt ⟨x, hx⟩
    rw [bytesView, ite_eq_right (by decide), dif_pos hx]
  view_msg m := by
    obtain ⟨m, hm'⟩ := m
    show bytesView Ls Lm (.absorb [109] m) = .msg ⟨m, hm'⟩
    rw [bytesView, ite_eq_left rfl, dif_pos hm']
  view_sq c hc := by
    show PItem.sq (UInt64.ofNat c).toNat = PItem.sq c
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hc]

/-- The production frame size: hash inputs of at most `2^20` bytes. -/
abbrev jL : ℕ := 2 ^ 20

/-- **The codec at the code's sizes**: statements and messages of at most `2^20 - 49` bytes into `ItB (2^20)`. -/
def jBytesCodec : PCodec (ByteStr (jL - 49)) (ByteStr (jL - 49)) (ZK60.Exec.ItB jL) (2 ^ 64) :=
  bytesCodec (jL - 49) (jL - 49) jL (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem jBytesChain_start : ZK60.Exec.decodeLink (ZK60.Exec.startMsg []) = none := rfl

theorem jBytesChain_len : (ZK60.Exec.startMsg []).length ≤ jL := by decide

/-- **The code's chain on `QB (2^20)`** (unkeyed, empty domain string). -/
def jBytesChain : ChainEnc (ZK60.Exec.ItB jL) (ZK60.Exec.QB jL) ZK60.Exec.Dig :=
  ZK60.Exec.chainEncB none [] jBytesChain_start jL jBytesChain_len

/-- The codec reads back a 32-byte statement (a digest-sized string) and a 1024-byte message: it has content at the
code's sizes. -/
theorem jBytesCodec_roundtrip :
    jBytesCodec.view (jBytesCodec.enc (.stmt ⟨List.replicate 32 7, by rw [List.length_replicate]; decide⟩)) = .stmt ⟨List.replicate 32 7, by rw [List.length_replicate]; decide⟩
      ∧ jBytesCodec.view (jBytesCodec.enc (.msg ⟨List.replicate 1024 1, by rw [List.length_replicate]; decide⟩))
        = .msg ⟨List.replicate 1024 1, by rw [List.length_replicate]; decide⟩ :=
  ⟨jBytesCodec.view_stmt _, jBytesCodec.view_msg _⟩

end ZK60.Sound
