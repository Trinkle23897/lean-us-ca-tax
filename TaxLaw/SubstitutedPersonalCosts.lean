import TaxLaw.SubstitutionsForPersonalExpense

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive StateDeductions where
  | sec17201_3 (facts : ReceiptsLaw.Agreement)
  | sec17203 (facts : SameYearLimit)
  | sec17204 (facts : Disaster.StateAdjustment × Casualty.Facts × Nat)
  | sec17206 (facts : ContributionInJanuary)
  | sec17207_14 (facts : DamageLaw.StateLoss × DamageLaw.Disclosures)
  | sec17208_1 (facts : AnnualTaxLaw.HomeEnergy)
  | sec17209 (facts : LicensedExpense)
  | sec17215 (facts : MatchedMSA)
  | sec17225 (facts : AnnualTaxLaw.Premium × (Interest.Split × Bool × Nat) × Nat)
  | sec17260 (facts : MinimumLaw.LocalCost × MinimumLaw.Well × California.Date)
  | sec17270 (facts : Bool × Bool × Research.Offset)
  | sec17271 (facts : AnnualTaxLaw.Officer × Expense.Contract)
  | sec17275 (facts : Nat × Nat × Nat)
  deriving Repr, ToJson, FromJson

def stateExpensePlan : StateDeductions → Plan Effect
  | .sec17201_3 x => ⟨"17201.3",statePayer x⟩
  | .sec17203 x => ⟨"17203",compensationRows x⟩
  | .sec17204 x => ⟨"17204",expenseLossChanges x⟩
  | .sec17206 x => ⟨"17206",tsunamiDeduction x⟩
  | .sec17207_14 x => ⟨"17207.14",caEmergencyDeduction x⟩
  | .sec17208_1 x => ⟨"17208.1",publicUtilityDebt x⟩
  | .sec17209 x => ⟨"17209",licenseExpenseLines x⟩
  | .sec17215 x => ⟨"17215",stateArcherRows x⟩
  | .sec17225 x => ⟨"17225",mortgageLimits x⟩
  | .sec17260 x => ⟨"17260",mineralOutlays x⟩
  | .sec17270 x => ⟨"17270",districtAndOffsets x⟩
  | .sec17271 x => ⟨"17271",employeeExceptions x⟩
  | .sec17275 x => ⟨"17275",recoupmentFees x⟩

def individualExpenseBasesRule := readPlan stateExpensePlan
theorem individualExpenseBases_cases (k : String) (x : StateDeductions) (v : Judgments Effect) :
    resolve (individualExpenseBasesRule k) x = some v ↔ permits (individualExpenseBasesRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.IncomeDeductionsLaw
