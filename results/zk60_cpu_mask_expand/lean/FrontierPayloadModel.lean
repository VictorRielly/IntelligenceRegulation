import FrontierCanonicalModel
import ZK60Formal.Lib.SegmentRun.JPrivacy.LeafRuleProver

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.FrontierPayload

open ZK60.Exec ZK60.Exec.Block
open ZK60.Lib.SegmentRun.JHonest.RetainedFrontier (Columns)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleProver (payloadLeafR)
open private nativeDig from ZK60Formal.Lib.SegmentRun.JHonest.RetainedFrontier

def payloadModel (H : HIn → Dig) (key : Option Dig) (rows : Nat) (payload : List UInt8) :
    Except String Dig := do
  let afterWords ← canonicalRest rows payload
  let (salt, ending) ← nativeDig afterWords
  if ending.isEmpty then .ok (H ⟨key, salt.toList ++ payload.take (8 * rows)⟩)
  else .error "invalid column payload extent"

theorem payloadModel_eq (H : HIn → Dig) (tag : MTag) (D : Columns) (payload : List UInt8) :
    payloadModel H tag.leaf D.rows payload = payloadLeafR lrV2 H tag D payload := by
  unfold payloadModel payloadLeafR
  rw [canonicalRest_rdMany]
  cases wordsRun : rdMany rdFp D.rows payload with
  | error e => rfl
  | ok pair =>
    rcases pair with ⟨words, rest⟩
    simp only [readerTail, Except.bind, bind]
    cases digestRun : nativeDig rest with
    | error e => rfl
    | ok pair =>
      rcases pair with ⟨salt, ending⟩
      rfl

end SlotVerify.FrontierPayload

#print axioms SlotVerify.FrontierPayload.payloadModel_eq
