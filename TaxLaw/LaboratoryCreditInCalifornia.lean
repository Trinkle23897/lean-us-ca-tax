import TaxLaw.CorporationResearchCertificates

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)
open CodeConstructionLaw (Plan Judgments readPlan)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive LabCreditYear where
  | tax23609 (x : StateLabExpenses)
  deriving Repr, FromJson, ToJson

def stateLabElectionPlan : LabCreditYear → Plan Effect
  | .tax23609 x => ⟨"23609",stateCorporationResearchRows x⟩

abbrev stateLabElectionRule := readPlan stateLabElectionPlan
theorem stateLabElection_cases (k : String) (q : LabCreditYear) (v : Judgments Effect) :
    resolve (stateLabElectionRule k) q = some v ↔ permits (stateLabElectionRule k) q v :=
  prescribed_effect _ _ _
end TaxLaw.CorporateEarningsLaw
