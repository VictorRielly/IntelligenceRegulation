/-
D63 lane J4: the agreement check of J's census, its site schedule and J's pair custody against the Rust code.

Run (through the zk60 resource guard):
  lake -d formal env lean --run formal/ZK60Formal/J4CorpusCheck.lean <corpus> [--mutant | --mutant-cd]

The corpus is written by the TEST-ONLY Rust module `hashline/src/private_block/j4_census_export.rs`
(`cargo test ... j4_census_corpus_export`, output `$J4_CORPUS_OUT`). This file recomputes every record with the Lean
definitions the theorems are about (the SAME definitions, not copies):
* `SCHED`: `Stage.site` (`JGeom.lean`);
* `CASE`: `firstRefusal` (`JCensus.lean`; `firstRefusal_eq_none_iff`: `none` exactly when every `record` succeeds and
  `CensusOk` holds), with the field product of `record` the executable `Fp2::mul` of `ExecField.lean` on the raw
  limbs; the verdict AND the place of the refusal must match;
* `PAIR`: `pairFirstRefusal` (`JMask.lean`; `pairFirstRefusal_eq_none_iff`: `none` exactly when the takes are J's
  schedule).

`--mutant` is the Lean-side negative control: it replaces the census by a deliberately wrong one that omits the
`cm ≠ 0` check; `--mutant-cd` omits only the nonzero data coefficient check. Each must disagree on its own control.
It prints `N checks, F failed` and
exits nonzero on any failure. Not imported by the library root (it defines `main`).
-/
import ZK60Formal.JMask
import ZK60Formal.ExecField

namespace ZK60.J.CorpusCheck

open ZK60.J

/-- A raw `u64` limb as the executable field's word. -/
def toFp (n : ℕ) : ZK60.Exec.Fp := ⟨UInt64.ofNat n⟩

/-- `coefficient.mul(cd)` on raw limbs: the executable `Fp2::mul` (`ExecField.lean`, the code's order of
operations). -/
def execMul (a b : Word2) : Word2 :=
  let r := ZK60.Exec.Fp2.mul ⟨toFp a.1, toFp a.2⟩ ⟨toFp b.1, toFp b.2⟩
  (r.c0.v.toNat, r.c1.v.toNat)

/-- A negative control omits one nonzero check and leaves the other intact. -/
def mutantOk (omitData : Bool) (next s : ℕ) (t : TermClaim) : Bool :=
  decide (2 ^ t.logSize ≤ width ∧ s = next ∧ t.offset % 2 ^ t.logSize = 0 ∧ t.offset ≤ width - 2 ^ t.logSize ∧
    t.point.length = t.logSize ∧ canonical t.mask ∧ (omitData = false ∨ t.mask ≠ (0, 0)) ∧
    canonical t.coef ∧ (omitData = true ∨ t.coef ≠ (0, 0)) ∧ canonical t.value ∧
    ∀ x ∈ t.point, canonical x)

def mutantStep (omitData : Bool) (c : Census) (x : TermIn) : Option Census := do
  let (st, ln, t) ← recordIn execMul x
  let s ← st.site ln
  if mutantOk omitData c.length s t then some (c ++ [(s, t)]) else none

def mutantFirstRefusal (omitData : Bool) : Census → List TermIn → ℕ → Option ℕ
  | c, [], i => if c.length = sites then none else some i
  | c, x :: xs, i =>
    match mutantStep omitData c x with
    | none => some i
    | some c' => mutantFirstRefusal omitData c' xs (i + 1)

/-! ## Parsing -/

def parseStage (s k : String) : Option Stage :=
  match s with
  | "I" => some .inC
  | "O" => some .outC
  | "B" => k.toNat?.map Stage.block
  | _ => none

def parseLane : String → Option Lane
  | "i" => some .input
  | "o" => some .output
  | _ => none

/-- `A` or `R i`, from the token list; returns the verdict and the rest. -/
def parseVerdict : List String → Option (Option ℕ × List String)
  | "A" :: rest => some (none, rest)
  | "R" :: i :: rest => i.toNat?.map fun n => (some n, rest)
  | _ => none

def takeNat : List String → Option (ℕ × List String)
  | x :: rest => x.toNat?.map fun n => (n, rest)
  | [] => none

def takeWord : List String → Option (Word2 × List String)
  | a :: b :: rest => do
    let x ← a.toNat?
    let y ← b.toNat?
    pure ((x, y), rest)
  | _ => none

def takeMany {α : Type} (f : List String → Option (α × List String)) : ℕ → List String → Option (List α × List String)
  | 0, ts => some ([], ts)
  | n + 1, ts => do
    let (a, ts) ← f ts
    let (as, ts) ← takeMany f n ts
    pure (a :: as, ts)

def takeSlice (ts : List String) : Option ((ℕ × Word2) × List String) := do
  let (o, ts) ← takeNat ts
  let (w, ts) ← takeWord ts
  pure ((o, w), ts)

/-- A `T` line's tokens after `T`. -/
def parseTerm (ts : List String) : Option TermIn := do
  let (s, k, l, ts) ← match ts with
    | s :: k :: l :: rest => some (s, k, l, rest)
    | _ => none
  let st ← parseStage s k
  let ln ← parseLane l
  let (ns, ts) ← takeNat ts
  let (slices, ts) ← takeMany takeSlice ns ts
  let (log, ts) ← takeNat ts
  let (np, ts) ← takeNat ts
  let (point, ts) ← takeMany takeWord np ts
  let (cd, ts) ← takeWord ts
  let (cm, ts) ← takeWord ts
  let (value, ts) ← takeWord ts
  if ts.isEmpty then
    pure { stage := st, lane := ln, slices := slices, log := log, point := point, cd := cd, cm := cm, value := value }
  else none

def parseTake (ts : List String) : Option ((Stage × Lane) × List String) :=
  match ts with
  | s :: k :: l :: rest => do
    let st ← parseStage s k
    let ln ← parseLane l
    pure ((st, ln), rest)
  | _ => none

/-! ## The check -/

structure St where
  checks : ℕ := 0
  fails : ℕ := 0
  sched : ℕ := 0
  accepted : ℕ := 0
  refused : ℕ := 0
  pairs : ℕ := 0
  msgs : Array String := #[]
  /-- the open case: its id, the Rust's verdict and its terminals so far -/
  open_ : Option (String × Option ℕ × Array TermIn) := none

def St.record (s : St) (ok : Bool) (msg : String) : St :=
  { s with checks := s.checks + 1, fails := if ok then s.fails else s.fails + 1,
           msgs := if ok then s.msgs else s.msgs.push msg }

def showV : Option ℕ → String
  | none => "A"
  | some i => s!"R {i}"

def step (mutant omitData : Bool) (s : St) (line : String) : St :=
  let ts := (line.splitOn " ").filter (· ≠ "")
  match ts with
  | ["J4CORPUS", "1"] => s
  | ["SCHED", st, k, l, site] =>
    match parseStage st k, parseLane l with
    | some st', some l' =>
      let want : Option ℕ := if site = "-1" then none else site.toNat?
      let got := st'.site l'
      { s.record (got == want) s!"SCHED {st} {k} {l}: Rust {site}, Lean {got}" with sched := s.sched + 1 }
    | _, _ => s.record false s!"unparsed: {line}"
  | "CASE" :: id :: rest =>
    match parseVerdict rest with
    | some (v, []) => { s with open_ := some (id, v, #[]) }
    | _ => s.record false s!"unparsed: {line}"
  | "T" :: rest =>
    match s.open_, parseTerm rest with
    | some (id, v, terms), some t => { s with open_ := some (id, v, terms.push t) }
    | _, _ => s.record false s!"unparsed or outside a case: {line}"
  | ["END"] =>
    match s.open_ with
    | some (id, v, terms) =>
      let got := if mutant then mutantFirstRefusal omitData [] terms.toList 0 else firstRefusal execMul [] terms.toList 0
      let s := s.record (got == v) s!"CASE {id}: Rust {showV v}, Lean {showV got}"
      { s with open_ := none, accepted := if v.isNone then s.accepted + 1 else s.accepted,
               refused := if v.isNone then s.refused else s.refused + 1 }
    | none => s.record false "END outside a case"
  | "PAIR" :: id :: rest =>
    match parseVerdict rest with
    | some (v, rest) =>
      match takeNat rest with
      | some (n, rest) =>
        match takeMany parseTake n rest with
        | some (takes, []) =>
          let got := pairFirstRefusal 0 takes 0
          { s.record (got == v) s!"PAIR {id}: Rust {showV v}, Lean {showV got}" with pairs := s.pairs + 1 }
        | _ => s.record false s!"unparsed: {line}"
      | none => s.record false s!"unparsed: {line}"
    | none => s.record false s!"unparsed: {line}"
  | _ => s.record false s!"unparsed: {line}"

end ZK60.J.CorpusCheck

open ZK60.J.CorpusCheck in
def main (args : List String) : IO UInt32 := do
  let path := args.headD "j4_census_corpus.txt"
  let omitData := args.contains "--mutant-cd"
  let mutant := omitData || args.contains "--mutant"
  let lines ← IO.FS.lines path
  let s : St := {}
  let s := lines.foldl (fun s l => if l.all Char.isWhitespace then s else step mutant omitData s l) s
  let s := if s.open_.isSome then s.record false "unterminated case" else s
  for m in s.msgs.toList.take 40 do
    IO.println s!"FAILED {m}"
  IO.println s!"J4CorpusCheck{if mutant then " (MUTANT census, negative control)" else ""}: {s.sched} schedule \
    records, {s.accepted} accepted and {s.refused} refused censuses, {s.pairs} pair runs; {s.checks} checks, \
    {s.fails} failed"
  return (if s.fails = 0 then 0 else 1)
