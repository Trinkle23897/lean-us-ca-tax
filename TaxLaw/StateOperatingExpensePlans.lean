import TaxLaw.EmployerAndBankCharges
import TaxLaw.StateCommutingCosts
import TaxLaw.StateBadBankLoans

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)
open CodeConstructionLaw (Plan Judgments readPlan)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive EmployerChargeQuestion where
  | tax24343 (x : Expense.Contract)
  | tax24343z1 (x : AnnualTaxLaw.Assessment)
  | tax17201z2 (x : AnnualTaxLaw.Assessment)
  | tax24343z2 (x : Expense.Club)
  | tax17269 (x : Expense.Club)
  | tax24343z5 (x : SharedCommuting)
  | tax24344z5 (x : DiscountIssuer)
  | tax17224 (x : DiscountIssuer)
  | tax24345 (x : CompanyLevy)
  | tax24346 (x : SoldParcelTax)
  | tax24347 (x : LenderYear)
  | tax24348 (x : LenderYear)
  deriving Repr, FromJson, ToJson

def stateExpenseClaimsPlan : EmployerChargeQuestion → Plan Effect
  | .tax24343 x => ⟨"24343",remunerationRows x⟩
  | .tax24343z1 x => ⟨"24343.1",fdicRows x⟩
  | .tax17201z2 x => ⟨"17201.2",fdicRows x⟩
  | .tax24343z2 x => ⟨"24343.2",clubRows true x⟩
  | .tax17269 x => ⟨"17269",clubRows false x⟩
  | .tax24343z5 x => ⟨"24343.5",commuteRows x⟩
  | .tax24344z5 x => ⟨"24344.5",issuerDiscountRows x⟩
  | .tax17224 x => ⟨"17224",issuerDiscountRows x⟩
  | .tax24345 x => ⟨"24345",companyLevyRows x⟩
  | .tax24346 x => ⟨"24346",splitParcelRows x⟩
  | .tax24347 x => ⟨"24347",otherLossRows x⟩
  | .tax24348 x => ⟨"24348",bankLossRows x⟩

abbrev stateExpenseClaimsRule := readPlan stateExpenseClaimsPlan
theorem stateExpenseClaims_cases (k : String) (q : EmployerChargeQuestion) (v : Judgments Effect) :
    resolve (stateExpenseClaimsRule k) q = some v ↔ permits (stateExpenseClaimsRule k) q v :=
  prescribed_effect _ _ _
end TaxLaw.CorporateEarningsLaw
