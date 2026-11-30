import TaxLaw.CompanyBusinessTests
import TaxLaw.StateSuspensions

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open CarryLaw (PauseYear Freeze within stay holdFor qualified11)

def ordinaryPauseYear (x : PauseYear) :=
  x.origin < x.claimYear || (x.origin == 2013 && x.claimYear == 2011)

def suspensionClauses (f : Freeze) (co : Bool) (x : PauseYear) : List Finding :=
  let r := stay f co x
  let withinYear := within f x.claimYear
  let inc := x.incomes
  let pre := inc.preapportionedAllMembersAfterStateChanges
  let needGroup := f == .recession && x.claimYear ≥ 2010 && !x.protectedDisaster &&
    !CarryLaw.exempt08 co x
  let valid := withinYear && ordinaryPauseYear x && (!needGroup || !pre.isEmpty)
  let ext (i : Nat) := countIf (valid && r.1>0 && r.2 == i) i
  let below := instructionIf (valid && (inc.incomeSubjectToCompanyTax<1000000))
    "Income subject to company tax is below the exemption threshold."
  let waiver (y : Nat) := instructionIf (valid && x.claimYear==y &&
    x.sufficientFundsDeterminedByMay14 && x.annualBudgetRelease)
    s!"Director's forecast by May 14 and legislative release waive the {y} suspension."
  [amountIf valid r.1 ++ instructionIf (withinYear && x.protectedDisaster)
     "Loss established as protected disaster loss survives the suspension." ++
    reviewIf (withinYear && !valid)
      "Verify the originating loss can reach this year and supply required preapportionment figures.",
   countIf (valid && r.1>0) r.2, ext 1, ext 2] ++
  match f with
  | .first => []
  | .recession =>
    [ext 3,ext 4,amountIf (valid && x.origin == 2013 && x.claimYear == 2011) x.availableWithoutSuspension,
     instructionIf (valid && x.claimYear < 2010 && inc.incomeSubjectToCompanyTax < 500000)
       "Annual income subject to company tax is below $500,000.",
     instructionIf (valid && x.claimYear ≥ 2010 && !pre.isEmpty && pre.sum < 300000)
       "Preapportioned income is below $300,000.",
     balanceIf (valid && x.claimYear ≥ 2010 && !pre.isEmpty) pre.sum,
     balanceIf (valid && x.claimYear ≥ 2010 && pre.length>1) pre.sum,
     amountIf (valid && x.relief11.any qualified11) x.availableWithoutSuspension ++
       instructionIf (valid && x.relief11.any (fun t => qualified11 t && t.amendedClaim))
       "Treat the amended return as a timely original return.",
     instructionIf (x.relief11.any qualified11) "Legislature declares a statewide public purpose for this relief."]
  | .pandemic => [ext 3, below, instructionIf (x.claimYear≥2022) "Apply the amended end date."]
  | .recent => [ext 3, below, waiver 2025, waiver 2026]

theorem both_budget_conditions_required :
    let p := CarryLaw.nearOne 2025
    stay .recent true p = (60000,3) ∧
    stay .recent true {p with annualBudgetRelease := true} = (0,0) ∧
    stay .recent true {p with annualBudgetRelease := true, sufficientFundsDeterminedByMay14 := false} =
      (60000,3) :=
  by decide +kernel
end TaxLaw.CorporateEarningsLaw
