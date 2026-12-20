import LookupNative
import ZK60Formal.RunShieldBlkInst

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.WeightFold.Native

open Aeneas.Std Result slot_weight_fold
open ZK60.Exec (Fp2)
open ZK60.Exec.Block (Hist)
open ZK60.Exec.Block.Join.W16 (cubeTab)
open ZK60.Exec.Block.Join.W16U1.Tab (pubsU1 pubsU1_rest restU1 restEU1)
open ZK60.RunShape.Shield (ShieldLayer shieldShape)
open ZK60.ProtocolClassify (shdP_bitLay shdP_w16Pub)

theorem lookup_model_table (exp : Int → Int) (act : Nat → Int → Int) (groups table : Nat)
    (hist : Hist) (draws : List Fp2) (tableFits : table < 25) :
    (List.range 16384).map (fun index => lookupEntryModel exp act groups table index hist.beta hist.gamma) =
      restEU1 exp act groups 19 hist draws table := by
  have size : (2 ^ 14 : Nat) = 16384 := by decide +kernel
  by_cases values : table < 16
  · simp only [lookupEntryModel, values, ↓reduceIte, restEU1, show (19 : Nat) ≠ 3 by decide, size]
  · simp only [lookupEntryModel, values, ↓reduceIte, restEU1, show (19 : Nat) ≠ 3 by decide, tableFits, cubeTab, size]

theorem native_slot19_public (layer : ShieldLayer) (publicBlock : ZK60.Block.BlockPublic (shieldShape layer))
    (hist : Hist) (draws : List Fp2) (input : lookup_tables.LookupInputs) (table : Usize)
    (tableFits : table.val < 25) (groupCount : input.groups.val = (shieldShape layer).nG)
    (beta : toWord input.beta = hist.beta) (gamma : toWord input.gamma = hist.gamma)
    (placed : LookupRowsPlaced input publicBlock.exp publicBlock.act) :
    ∃ output, lookup_tables.lookup_table input table = ok (.Ok output) ∧
      output.val.map toWord = pubsU1 publicBlock (shdP_bitLay layer) (shdP_w16Pub layer publicBlock)
        (shieldShape layer).nG 19 hist draws table.val := by
  obtain ⟨output, ran, words⟩ :=
    native_lookup_table input table publicBlock.exp publicBlock.act placed tableFits
  rw [beta, gamma, groupCount, lookup_model_table _ _ _ _ hist draws tableFits] at words
  have installed := pubsU1_rest publicBlock (shdP_bitLay layer) (shdP_w16Pub layer publicBlock)
    (shieldShape layer).nG 19 (Or.inr (Or.inl rfl)) hist draws table.val
  exact ⟨output, ran, words.trans installed.symm⟩

end SlotVerify.WeightFold.Native

#print axioms SlotVerify.WeightFold.Native.native_slot19_public
