import TaxLaw.IncomeExpenseReturns
import TaxLaw.MovingDeductions
import TaxLaw.HsaAnnualRule

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive StateIssue where
  | floor17076 (federalAGI : Int) (miscWithoutRepayment repayment : Nat)
      (otherwiseAllowableAndClaimOfRight : Bool)
  | adoptDeductions (partNumber : Nat) (separateProvisionOverrides : Bool)
  | olderFederalLaw (sectionNumber : String) (move : MoveRecord)
  | disapplyHSA (holder : AccountHolder)
  deriving Repr, ToJson, FromJson

-- The amount above $3,000 is removed from the miscellaneous category
-- in full. The choice between deduction and credit is made under §17049.
def addRepayment (other paid : Nat) (eligible : Bool) :=
  other + (if eligible && Definitions.miscellaneous true 2025 .caClaim17049 paid then paid else 0)

theorem threshold_not_a_partial_exclusion (other paid : Nat) :
    (3000 < paid → addRepayment other paid true = other) ∧
    (paid ≤ 3000 → addRepayment other paid true = other + paid) := by
  simp [addRepayment, Definitions.miscellaneous]
  omega

def deductionChanges : StateIssue → Plan Effect
  | .floor17076 agi misc paid eligible =>
    ⟨"17076",[
      [clause True False (.dollars (afterFloor agi (addRepayment misc paid eligible)))],
      [clause eligible (paid ≤ 3000) (.instruction "Outside miscellaneous deductions. Apply the §17049 method comparison.")],
      [clause True False (.instruction "Remove the federal suspension from the California calculation.")]]⟩
  | .adoptDeductions part override =>
    ⟨"17201",[
      [clause (part=6) override (.instruction "Apply Part VI deductions.")],
      [clause (part=7) override (.instruction "Apply Part VII additional individual deductions.")],
      [clause (part=9) override (.instruction "Apply Part IX disallowances.")]]⟩
  | .olderFederalLaw n m =>
    let r := Relocate.result true (expenseMove m)
    ⟨"17201.1",[
      [clause (n="174") False (.instruction "Use January 1, 2015 research expense provisions.")],
      [clause (n="217") False (.instruction "Disregard §217(k) suspension."),
       clause (n="217" ∧ documentedMove m) False (.dollars r.deducted),
       clause (n="217" ∧ ¬documentedMove m) False (.review "Verify moving costs and qualification.")],
      [clause (n="274") False (.instruction "Disregard the amendments of TCJA §13304.")],
      [clause (n="280F") False (.instruction "Disregard the amendments of TCJA §13202(a).")]]⟩
  | .disapplyHSA x =>
    let totals := hsaTaxes x
    ⟨"17215.4",[[
      clause True False (.instruction "Do not apply IRC §223 in California."),
      clause totals.isSome False (.dollars ((totals.map HealthBill.deducted).getD 0)),
      clause totals.isNone False (.review "Verify federal contributions, employer amount, state earnings and distributions.")]]⟩

abbrev deductionDifferencesRule := readPlan deductionChanges
theorem deductionDifferences_cases (k : String) (x : StateIssue) (v : Judgments Effect) :
    resolve (deductionDifferencesRule k) x = some v ↔ permits (deductionDifferencesRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.IncomeDeductionsLaw
