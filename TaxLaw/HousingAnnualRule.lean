import TaxLaw.LowIncomeComplianceReading
import TaxLaw.AffordableCorporateClaims

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive HousingIssue where
  | projectClaims (q : DwellingClaim)
  deriving Repr, ToJson, FromJson

def housingCreditPlan : HousingIssue → Plan CreditEffect
  | .projectClaims q =>
    let x := q.property
    ⟨"US:42", housingPercentageRows q ++ acquiredBasisRows x ++ rehabilitationAndTimingRows q ++
      rentAndOccupancyRows q ++ housingAllocationRows x ++ covenantRows x ++ housingDefinitionRows x ++
      recaptureHousingRows q ++ housingDebtRows q ++ allocationAdministrationRows x⟩

abbrev housingLimitsRule := readPlan housingCreditPlan

theorem housingLimits_cases (k : String) (x : HousingIssue) (v : Judgments CreditEffect) :
    resolve (housingLimitsRule k) x = some v ↔ permits (housingLimitsRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
