import TaxLaw.ReciprocityOfForeignTaxes
import TaxLaw.ForeignGovernmentReceipts
import TaxLaw.ForeignCompanyClosingMonth
import TaxLaw.BranchDutyReadings

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)
open CodeConstructionLaw (Plan Judgments readPlan)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive ForeignCompanyDuties where
  | br884 (x : BranchAccounts)
  | proclamation891 (x : DiscriminatoryTax)
  | state892 (x : ForeignPublicReceipt)
  | state24327 (x : ForeignPublicReceipt)
  | relief894 (x : TreatyItem)
  | bank895 (x : International.ReserveBank)
  | rate896 (x : UnequalBurden)
  | close898 (x : ClosingMonths)
  deriving Repr, FromJson, ToJson

def foreignDutiesPlan : ForeignCompanyDuties → Plan Effect
  | .br884 x => ⟨"US:884",branchIncomeRows x⟩
  | .proclamation891 x => ⟨"US:891",discriminatoryTaxRows x⟩
  | .state892 x => ⟨"US:892",publicInvestmentRows x⟩
  | .state24327 x => ⟨"24327",publicCaliforniaRows x⟩
  | .relief894 x => ⟨"US:894",treatyReliefRows x⟩
  | .bank895 x => ⟨"US:895",bankExemptionRows x⟩
  | .rate896 x => ⟨"US:896",parityRows x⟩
  | .close898 x => ⟨"US:898",corporateCalendarRows x⟩

abbrev foreignDutiesRule := readPlan foreignDutiesPlan
theorem foreignDuties_cases (k : String) (q : ForeignCompanyDuties) (v : Judgments Effect) :
    resolve (foreignDutiesRule k) q = some v ↔ permits (foreignDutiesRule k) q v :=
  prescribed_effect _ _ _
end TaxLaw.CorporateEarningsLaw
