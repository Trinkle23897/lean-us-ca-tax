import TaxLaw.GrossReceiptsAndFarmCosts

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)
open CodeConstructionLaw (Plan Judgments readPlan)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive YearAndReceiptChoiceQuery where
  | code444 (x : Accounts.Payment)
  | code446 (x : EntityIncomeLaw.KeepingBooks)
  | code447 (x : AccountingClient)
  | code448 (x : AccountingClient)
  | code464 (x : SuppliesAndBirds)
  | code481 (x : ChangingBooks)
  deriving Repr, FromJson, ToJson

def bookMethodsAndChangesPlan : YearAndReceiptChoiceQuery → Plan Effect
  | .code444 x => ⟨"US:444",yearElectionRules x⟩
  | .code446 x => ⟨"US:446",federalMethodChoice x⟩
  | .code447 x => ⟨"US:447",farmMandate x⟩
  | .code448 x => ⟨"US:448",grossReceiptRestriction x⟩
  | .code464 x => ⟨"US:464",prepaidFarmRules x⟩
  | .code481 x => ⟨"US:481",taxOnChangedBooks x⟩

abbrev bookMethodsAndChangesRule := readPlan bookMethodsAndChangesPlan
theorem bookMethodsAndChanges_cases (k : String) (q : YearAndReceiptChoiceQuery) (v : Judgments Effect) :
    resolve (bookMethodsAndChangesRule k) q = some v ↔ permits (bookMethodsAndChangesRule k) q v :=
  prescribed_effect _ _ _
end TaxLaw.CorporateEarningsLaw
