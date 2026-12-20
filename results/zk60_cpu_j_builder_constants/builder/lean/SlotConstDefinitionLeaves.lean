import SlotConstDefinitionReader

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.TableBuilder.Native

open Aeneas.Std Result slot_table_eval
open ZK60.Exec.Block ZK60.Exec.Slot

theorem take_word_view (words : Slice U64) :
    ReaderImplements words (take words) word (fun literal value => literal.val = value) := by
  intro start item tail parsed
  cases source : codeSuffix words start with
  | nil => simp [source, word] at parsed
  | cons head rest =>
    have values : some (head, rest) = some (item, tail) := by
      simpa only [source, word] using parsed
    obtain ⟨same, left⟩ := Prod.mk.inj (Option.some.inj values)
    subst head rest
    obtain ⟨finish, literal, ran, progress, value, remaining⟩ := take_code_run words start item tail source
    have inside : start.val < words.length := by
      by_contra outside
      have nil : words.val.drop start.val = [] := List.drop_eq_nil_of_le (Nat.le_of_not_gt outside)
      simp [codeSuffix, nil] at source
    exact ⟨literal, finish, ran, value, by omega, by omega, remaining⟩

def FactorModels : definition.FactorRef → Factor → Prop
  | .Table actual, .tab expected | .Node actual, .node expected => actual.val = expected
  | _, _ => False

theorem read_factor_view (words : Slice U64) (small : ReaderWordsFit words) :
    ReaderImplements words (definition.read_factor words) readFactor FactorModels := by
  intro start item tail parsed
  cases source : codeSuffix words start with
  | nil => simp [readFactor, source, word, Bind.bind] at parsed
  | cons tag body =>
    have head : word (codeSuffix words start) = some (tag, body) := by simp [source, word]
    obtain ⟨opcode, middle, tagRead, value, advanced, safe, rest⟩ := take_word_view words start tag body head
    rw [source] at parsed
    cases tag with
    | zero =>
      have wordValue : opcode = (0#u64) := UScalar.eq_of_val_eq value
      have after : (do
        let (index, remaining) ← word body
        pure (Factor.tab index, remaining)) = some (item, tail) := by
        simpa [readFactor, word, Bind.bind, Pure.pure] using parsed
      cases parts : body with
      | nil => simp [parts, word] at after
      | cons index remaining =>
        have result : (Factor.tab index, remaining) = (item, tail) := by
          simpa [parts, word] using after
        have itemEq : item = .tab index := (congrArg Prod.fst result).symm
        have tailEq : tail = remaining := (congrArg Prod.snd result).symm
        subst item tail
        have wordIn : word (codeSuffix words middle) = some (index, remaining) := by simp [rest, parts, word]
        obtain ⟨value, finish, run, exactIndex, moved, final, view⟩ :=
          take_index_view words small middle index remaining wordIn
        exact ⟨.Table value, finish, by simp [definition.read_factor, tagRead, wordValue, run, UScalar.ofNatCore],
          exactIndex, by omega, final, view⟩
    | succ tag =>
      cases tag with
      | zero =>
        have wordValue : opcode = (1#u64) := UScalar.eq_of_val_eq value
        have after : (do
          let (index, remaining) ← word body
          pure (Factor.node index, remaining)) = some (item, tail) := by
          simpa [readFactor, word, Bind.bind, Pure.pure] using parsed
        cases parts : body with
        | nil => simp [parts, word] at after
        | cons index remaining =>
          have result : (Factor.node index, remaining) = (item, tail) := by
            simpa [parts, word] using after
          have itemEq : item = .node index := (congrArg Prod.fst result).symm
          have tailEq : tail = remaining := (congrArg Prod.snd result).symm
          subst item tail
          have wordIn : word (codeSuffix words middle) = some (index, remaining) := by simp [rest, parts, word]
          obtain ⟨value, finish, run, exactIndex, moved, final, view⟩ :=
            take_index_view words small middle index remaining wordIn
          exact ⟨.Node value, finish, by simp [definition.read_factor, tagRead, wordValue, run, UScalar.ofNatCore],
            exactIndex, by omega, final, view⟩
      | succ tag =>
        simp [readFactor, word, reject, Bind.bind] at parsed

end SlotVerify.TableBuilder.Native

#print axioms SlotVerify.TableBuilder.Native.take_word_view
#print axioms SlotVerify.TableBuilder.Native.read_factor_view
