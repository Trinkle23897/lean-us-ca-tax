import TaxLaw.BothExemptReturns

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive AnnualAuthority where
  | exemptAnnual (facts : ExemptReports)
  | exemptState (facts : ExemptReports)
  | authority23771 (facts : StateExemptRemedies)
  | authority23774 (facts : StateExemptRemedies)
  | authority23775 (facts : StateExemptRemedies)
  | authority23776 (facts : StateExemptRemedies)
  | authority23777 (facts : StateExemptRemedies)
  | authority23778 (facts : StateExemptRemedies)
  deriving Repr, ToJson, FromJson

def exemptReportingPlan : AnnualAuthority → Plan Effect
  | .exemptAnnual x => ⟨"US:6033",organizationRows x⟩
  | .exemptState x => ⟨"23772",annualCaliforniaLines x⟩
  | .authority23771 x => ⟨"23771",relatedAnnual x⟩
  | .authority23774 x => ⟨"23774",exemptStatement x⟩
  | .authority23775 x => ⟨"23775",suspensionRuleLines x⟩
  | .authority23776 x => ⟨"23776",reliefRuleLines x⟩
  | .authority23777 x => ⟨"23777",revokeRuleLines x⟩
  | .authority23778 x => ⟨"23778",reinstateRuleLines x⟩

def exemptReportRule := readPlan exemptReportingPlan
theorem exemptReport_cases (k : String) (x : AnnualAuthority) (v : Judgments Effect) :
    resolve (exemptReportRule k) x = some v ↔ permits (exemptReportRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.IncomeDeductionsLaw
