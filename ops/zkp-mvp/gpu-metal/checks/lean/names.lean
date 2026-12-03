import Lean
import Lean.Server.References

open Lean

private def moduleName (s : String) : Name :=
  (s.splitOn ".").foldl Name.str Name.anonymous

/-- A tab/newline-safe encoding, including quoted Unicode Lean identifiers. -/
private def zkNameHex (s : String) : String := Id.run do
  let digits : Array Char := #['0', '1', '2', '3', '4', '5', '6', '7',
    '8', '9', 'a', 'b', 'c', 'd', 'e', 'f']
  let mut out := ""
  for b in s.toUTF8.data do
    let hi := digits[b.toNat / 16]!
    let lo := digits[b.toNat % 16]!
    out := (out.push hi).push lo
  return out

/-- Source binders are independent of promoted, lazily realized kernel constants. -/
private def zkHasSourceBinder (ilean : Lean.Server.Ilean) (modLabel : String) (name : Name) : Bool :=
  let printed := name.toString
  ilean.decls.contains printed ||
    ((ilean.references.get? (.const modLabel printed)).any fun ref => ref.definition?.isSome)

/-- Establish a compiler auxiliary without treating its reserved spelling as
an exemption by itself. The authoring metadata always takes priority. A real
source declaration at a compiler-looking name remains an ordinary export. -/
private def zkCompilerArtifact (ilean : Lean.Server.Ilean) (modLabel : String)
    (compiledMain : Option Expr) (ci : ConstantInfo) : String := Id.run do
  let name := ci.name
  if zkHasSourceBinder ilean modLabel name then return "source"
  let .str owner stem := name | return "other"
  match ci with
  | .thmInfo _ =>
    let hasOwner := (ci.type.find? (fun e => e.isConstOf owner)).isSome
    if hasOwner && Lean.Meta.isEqnLikeSuffix stem then return "equation"
    if hasOwner && (stem == Lean.Meta.congrSimpSuffix || Lean.Meta.isHCongrReservedNameSuffix stem) then
      return "congruence"
  | .defnInfo _ =>
    -- Independent executable corpus modules intentionally declare `main`
    -- separately. Its first compiler matcher lives under that same name.
    if owner == `main && stem.startsWith "match_" && (stem.drop 6).isNat &&
        zkHasSourceBinder ilean modLabel owner &&
        compiledMain.any (fun body => (body.find? (fun e => e.isConstOf name)).isSome) then
      return "main-matcher"
  | _ => pure ()
  return "other"

/-- Read exports from each local object independently. An imported combined
environment can have already coalesced equal names from separate modules. -/
def main (args : List String) : IO Unit := do
  if args.isEmpty then
    throw (IO.userError "no modules for the declaration inventory")
  let mut total := 0
  for arg in args do
    let (label, path) ← match arg.splitOn "\t" with
      | [label] => do pure (label, ← findOLean (moduleName label))
      | [label, path] => pure (label, System.FilePath.mk path)
      | _ => throw (IO.userError "invalid declaration inventory input")
    let (data, _region) ← readModuleData path
    let ilean ← Lean.Server.Ilean.load (path.withExtension "ilean")
    unless ilean.module == moduleName label && ilean.version == 5 do
      throw (IO.userError s!"wrong Lean source-binding metadata for {label}: {ilean.module}, format {ilean.version}")
    -- This executable runs in bounded batches and exits, releasing its
    -- compacted mappings. No manually freed region can invalidate a Name.
    let compiledMain := data.constants.findSome? fun ci =>
      match ci with
      | .defnInfo info => if info.name == `main then some info.value else none
      | _ => none
    IO.println s!"ZKLEAN_MODULE\t{label}"
    for ci in data.constants do
      let name := ci.name
      unless name.isInternal || name.toString.startsWith "_private." do
        match name with
        | .str _ base =>
          IO.println s!"ZKLEAN_NAME\t{label}\t{zkNameHex name.toString}\t{zkNameHex base}\t{zkCompilerArtifact ilean label compiledMain ci}"
          total := total + 1
        | _ => pure ()
  IO.println s!"ZKLEAN NAMES OK: {args.length} modules, {total} exported names"
