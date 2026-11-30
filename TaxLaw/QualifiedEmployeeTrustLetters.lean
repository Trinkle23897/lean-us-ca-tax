import TaxLaw.EmployeeTrustTerms2025

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)
open CodeConstructionLaw (Plan Judgments readPlan)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive QualifiedEmployeeTrustQuery where
  | code401 (x : ArrangementOfTrust)
  deriving Repr, FromJson, ToJson

def employeeTrustQualificationPlan : QualifiedEmployeeTrustQuery → Plan Effect
  | .code401 x => ⟨"US:401",allEmployeeTrustRules x⟩

abbrev employeeTrustQualificationRule := readPlan employeeTrustQualificationPlan
theorem employeeTrustQualification_cases (k : String) (q : QualifiedEmployeeTrustQuery) (v : Judgments Effect) :
    resolve (employeeTrustQualificationRule k) q = some v ↔ permits (employeeTrustQualificationRule k) q v :=
  prescribed_effect _ _ _
end TaxLaw.CorporateEarningsLaw
