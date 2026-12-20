import Mathlib.Data.List.Basic

set_option autoImplicit false

namespace ClaimSource

/-- Dropping all but the last two parts reads the real and imaginary legacy mask parts in order. -/
theorem drop_two_parts {T : Type} (parts : List T) (present : 2 ≤ parts.length) :
    parts.drop (parts.length - 2) =
      [parts[parts.length - 2]'(by omega), parts[parts.length - 2 + 1]'(by omega)] := by
  have real : parts.length - 2 < parts.length := by omega
  have imag : parts.length - 2 + 1 < parts.length := by omega
  have exhausted : parts.length - 2 + 1 + 1 = parts.length := by omega
  rw [List.drop_eq_getElem_cons real, List.drop_eq_getElem_cons imag, exhausted, List.drop_length]

/-- A nonempty data prefix retains the first logical cube. -/
theorem head_data_prefix {T : Type} (parts : List T) (present : 2 < parts.length) :
    (parts.take (parts.length - 2)).head? = some (parts[0]'(by omega)) := by
  have positive : 0 < parts.length - 2 := by omega
  have nonempty : 0 < parts.length := by omega
  rw [List.head?_eq_getElem?, List.getElem?_take_of_lt positive, List.getElem?_eq_getElem nonempty]

end ClaimSource

#print axioms ClaimSource.drop_two_parts
#print axioms ClaimSource.head_data_prefix
