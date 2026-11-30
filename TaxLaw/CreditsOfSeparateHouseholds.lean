import TaxLaw.StateTaxAfterExemptions

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive AnnualHouseholds where
  | sec17054 (facts : ExemptionEdition)
  | sec17054_1 (facts : HouseholdExemptions)
  | sec17054_5 (facts : ParentLaw.CareHome × Nat)
  | sec17054_7 (facts : PersonalCredit.FormerHead)
  | sec17055 (facts : ExchangeGainLaw.Claimed)
  | sec17061 (facts : Incentives.DisabilityInsurance)
  | sec17072 (facts : ParentLaw.Earnings)
  | sec17073 (facts : Definitions.Deductions × Bool)
  | sec17073_5 (facts : Definitions.DeductionFacts)
  | sec17077 (facts : Definitions.StateLimit)
  deriving Repr, ToJson, FromJson

def yearOfHousehold : AnnualHouseholds → Plan Effect
  | .sec17054 x => ⟨"17054",exemptionRows x⟩
  | .sec17054_1 x => ⟨"17054.1",creditStepsRows x⟩
  | .sec17054_5 x => ⟨"17054.5",oneFamilyCredit x⟩
  | .sec17054_7 x => ⟨"17054.7",seniorHomeRows x⟩
  | .sec17055 x => ⟨"17055",partialCreditRows x⟩
  | .sec17061 x => ⟨"17061",disabilityRefundRows x⟩
  | .sec17072 x => ⟨"17072",stateExpenseRows x⟩
  | .sec17073 x => ⟨"17073",ordinaryBaseRows x⟩
  | .sec17073_5 x => ⟨"17073.5",standardDeductionRows x⟩
  | .sec17077 x => ⟨"17077",stateItemizedLimitRows x⟩

def annualUnitsRule := readPlan yearOfHousehold
theorem annualUnits_cases (k : String) (x : AnnualHouseholds) (v : Judgments Effect) :
    resolve (annualUnitsRule k) x = some v ↔ permits (annualUnitsRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.IncomeDeductionsLaw
