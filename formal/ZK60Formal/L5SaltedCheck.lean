/-
Agreement corpus checker for the single-query salted-column leaf rule (profile J v2).

Run:
  lake -d formal env lean --run formal/ZK60Formal/L5SaltedCheck.lean <corpus.txt>

Reads records emitted by `zkp-core/tests/lean_l5_export.rs` (v2 salted-leaf extension):
* `MTAG <name> <tk> <ck> <lk> <nk>`: register a profile's hash-tag keys;
* `MSLEAF <name> <salt_hex> <col_csv> <out_hex>`: verify `saltedColLeaf H tag salt col == out`;
* `MSLEAF_NE <name> <salt_hex> <col_csv> <other_hex>`: negative check that `saltedColLeaf H tag salt col ≠ other`;
* `MKS <name> <depth> <rows> <root> <j> <col_csv> <salt> <path_csv> <expected_0_or_1>`:
  verify `verifyColumnSalted H tag depth rows root j col salt path == (expected == 1)` (positive and negative items);
* `PCSS` / `PCSG` / `PCSP` / `PCSC` / `PCSSEND`: replay a whole v2 tagged PCS opening transcript and verify every
  opened column under `verifyColumnSalted`.

Not imported by `ZK60Formal.lean` (it defines `main`). Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.ExecMerkleSalted
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false

namespace ZK60.Exec.L5Salted

/-! ## Parsing helpers -/

def hexDigit (c : Char) : Option ℕ :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

def hexPairs : List Char → Option (List UInt8)
  | [] => some []
  | [_] => none
  | a :: b :: rest => do
    let x ← hexDigit a
    let y ← hexDigit b
    let r ← hexPairs rest
    pure (UInt8.ofNat (16 * x + y) :: r)

def parseHex (s : String) : Option (List UInt8) :=
  if s = "-" ∨ s = "" then some [] else hexPairs s.toList

def parseDig (s : String) : Option Dig := parseHex s >>= digOf?

def parseOptDig (s : String) : Option (Option Dig) :=
  if s = "-" then some none else (parseDig s).map some

def parseCsvNat (s : String) : Option (List ℕ) :=
  if s = "-" then some [] else (s.splitOn ",").mapM String.toNat?

def parseDigCsv (s : String) : Option (List Dig) :=
  if s = "-" then some [] else (s.splitOn ",").mapM parseDig

def fpOf (n : ℕ) : Fp := ⟨UInt64.ofNat n⟩

def f2 (a b : ℕ) : Fp2 := ⟨fpOf a, fpOf b⟩

def pairUp : List ℕ → Option (List Fp2)
  | [] => some []
  | [_] => none
  | a :: b :: r => (pairUp r).map (f2 a b :: ·)

/-! ## Checker state -/

structure PcsSaltedBlock where
  name : String
  domain : List UInt8
  root : Dig
  rows : ℕ
  nn : ℕ
  q : ℕ
  groups : List (List Fp2) := []
  prox : List Fp2 := []
  cols : List (ℕ × List Fp × Dig × List Dig) := []

structure St where
  ok : ℕ := 0
  fail : ℕ := 0
  msgs : Array String := #[]
  kinds : List (String × ℕ) := []
  tags : List (String × (Option Dig × MTag)) := []
  pcs : Option PcsSaltedBlock := none

def bump : List (String × ℕ) → String → List (String × ℕ)
  | [], k => [(k, 1)]
  | (k', n) :: rest, k => if k' = k then (k', n + 1) :: rest else (k', n) :: bump rest k

def St.check (s : St) (kind : String) (b : Bool) (msg : String) : St :=
  let s := { s with kinds := bump s.kinds kind }
  if b then { s with ok := s.ok + 1 }
  else { s with fail := s.fail + 1, msgs := if s.msgs.size < 30 then s.msgs.push s!"[{kind}] {msg}" else s.msgs }

def St.bad (s : St) (line : String) : St := s.check "PARSE" false line

def St.tag (s : St) (name : String) : Option (Option Dig × MTag) :=
  (s.tags.find? (·.1 = name)).map (·.2)

def H : HIn → Dig := blake3H

def pcsSaltedReplay (tkey : Option Dig) (b : PcsSaltedBlock) : Option (List ℕ × Tr) :=
  let t := (Tr.newKeyed H b.domain tkey).absorb H (ascii "root") b.root.toList
  let t := b.groups.foldl (fun t _ => (t.challengeFp2Vec H 1).2) t
  let t := (t.challengeFp2Vec H b.rows).2
  let t := b.groups.foldl (fun t g => t.absorbFp2 H (ascii "pcs-vec") g) t
  let t := t.absorbFp2 H (ascii "pcs-prox") b.prox
  t.challengeIndices H b.q b.nn

/-- Process one corpus record. Unknown records from the v1 L5 corpus are ignored so the checker can run directly on
a combined v1+v2 corpus file without failing on v1 records. -/
def step (s : St) (line : String) : St :=
  let w := (line.splitOn " ").filter (· ≠ "")
  match w with
  | ["MTAG", name, tk, ck, lk, nk] =>
    match parseOptDig tk, parseOptDig ck, parseOptDig lk, parseOptDig nk with
    | some tk, some ck, some lk, some nk =>
      { s with tags := (name, (tk, ⟨ck, lk, nk⟩)) :: s.tags }
    | _, _, _, _ => s.bad line
  | ["MSLEAF", name, saltHex, colCsv, outHex] =>
    match s.tag name, parseDig saltHex, parseCsvNat colCsv, parseDig outHex with
    | some (_, tg), some sl, some col, some o =>
      s.check "SALTED-LEAF" (saltedColLeaf H tg sl (col.map fpOf) == o) line
    | _, _, _, _ => s.bad line
  | ["MSLEAF_NE", name, saltHex, colCsv, otherHex] =>
    match s.tag name, parseDig saltHex, parseCsvNat colCsv, parseDig otherHex with
    | some (_, tg), some sl, some col, some o =>
      s.check "SALTED-LEAF-NE" (saltedColLeaf H tg sl (col.map fpOf) != o) line
    | _, _, _, _ => s.bad line
  | ["MKS", name, depth, rows, root, j, csv, salt, path, e] =>
    match s.tag name, depth.toNat?, rows.toNat?, parseDig root, j.toNat?, parseCsvNat csv, parseDig salt,
        parseDigCsv path, e.toNat? with
    | some (_, tg), some dp, some rw, some r, some j, some c, some sl, some p, some e =>
      s.check "SALTED-OPENING" (verifyColumnSalted H tg dp rw r j (c.map fpOf) sl p == (e == 1)) line
    | _, _, _, _, _, _, _, _, _ => s.bad line
  | ["PCSS", name, dom, root, rows, nn, q, _] =>
    match parseHex dom, parseDig root, rows.toNat?, nn.toNat?, q.toNat? with
    | some d, some r, some rw, some nn, some q =>
      { s with pcs := some { name := name, domain := d, root := r, rows := rw, nn := nn, q := q } }
    | _, _, _, _, _ => s.bad line
  | ["PCSG", csv] =>
    match s.pcs, parseCsvNat csv >>= pairUp with
    | some b, some g => { s with pcs := some { b with groups := b.groups ++ [g] } }
    | none, _ => s
    | _, _ => s.bad line
  | ["PCSP", csv] =>
    match s.pcs, parseCsvNat csv >>= pairUp with
    | some b, some g => { s with pcs := some { b with prox := g } }
    | none, _ => s
    | _, _ => s.bad line
  | ["PCSC", j, csv, salt, path] =>
    match s.pcs, j.toNat?, parseCsvNat csv, parseDig salt, parseDigCsv path with
    | some b, some j, some c, some sl, some p =>
      { s with pcs := some { b with cols := b.cols ++ [(j, c.map fpOf, sl, p)] } }
    | none, _, _, _, _ => s
    | _, _, _, _, _ => s.bad line
  | ["PCSSEND", st] =>
    match s.pcs, parseDig st with
    | some b, some st =>
      match s.tag b.name with
      | none => s.bad line
      | some (tkey, tg) =>
        match pcsSaltedReplay tkey b with
        | none => s.bad line
        | some (idx, t) =>
          let depth := Nat.log2 b.nn
          let s := s.check "PCSS-INDICES" (idx == b.cols.map (·.1)) s!"{b.name}: column indices"
          let s := s.check "PCSS-STATE" (t.state == st) s!"{b.name}: verifier final transcript state"
          let s := b.cols.foldl (fun s c =>
            s.check "PCSS-COLUMN" (verifyColumnSalted H tg depth b.rows b.root c.1 c.2.1 c.2.2.1 c.2.2.2)
              s!"{b.name}: column {c.1}") s
          { s with pcs := none }
    | _, _ => s.bad line
  | _ => s

/-! ## Non-vacuity -/

private def fxHex32 (a b : Char) : List Char :=
  (List.range 32).flatMap fun _ => [a, b]

theorem l5Salted_hexPairs_fixture :
    hexPairs (fxHex32 'a' 'b') = some (List.replicate 32 0xab) ∧
    hexPairs ['a'] = none := by
  decide

theorem l5Salted_check_fixture :
    let s1 := St.check {} "SALTED-LEAF" true "ok"
    let s2 := St.check s1 "SALTED-OPENING" false "bad"
    s1.ok = 1 ∧ s1.fail = 0 ∧ s2.ok = 1 ∧ s2.fail = 1 := by
  decide

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Bool
  premises valid := valid = true
  honestAccepts valid :=
    let res := hexPairs (if valid then fxHex32 'a' 'b' else ['a'])
    let s := St.check {} "SALTED-LEAF" res.isSome "fx"
    s.ok = 1 ∧ s.fail = 0

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := by
  refine ⟨true, rfl, ?_⟩
  dsimp [nonVacuitySpec]
  decide

end ZK60.Exec.L5Salted

open ZK60.Exec.L5Salted in
def main (args : List String) : IO UInt32 := do
  let path := args.headD "results/zk60_agy_salted_leaf_20261207/corpus_salted.txt"
  let lines ← IO.FS.lines path
  let s : St := {}
  let s := lines.foldl (fun s l => if l.startsWith "#" || l.all Char.isWhitespace then s else step s l) s
  for (k, n) in s.kinds do
    IO.println s!"  {k}: {n}"
  for m in s.msgs do
    IO.println s!"FAILED {m}"
  let total := s.ok + s.fail
  IO.println s!"L5SaltedCheck: {total} checks, {s.fail} failed"
  return (if total > 0 && s.fail = 0 then 0 else 1)
