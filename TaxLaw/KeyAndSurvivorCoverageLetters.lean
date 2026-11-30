import TaxLaw.QualifiedSurvivorAlternatives

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)
open CodeConstructionLaw (Plan Judgments readPlan)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive KeyAndSurvivorCoverageQuery where
  | code416 (x : KeyEmployeeGroup)
  | code417 (x : BeneficiaryOfWorker)
  deriving Repr, FromJson, ToJson

def survivingParticipantPlan : KeyAndSurvivorCoverageQuery → Plan Effect
  | .code416 x => ⟨"US:416",protectionsInKeyPlan x⟩
  | .code417 x => ⟨"US:417",electionForSurvivorRows x⟩

abbrev survivingParticipantRule := readPlan survivingParticipantPlan
theorem survivingParticipant_cases (k : String) (q : KeyAndSurvivorCoverageQuery) (v : Judgments Effect) :
    resolve (survivingParticipantRule k) q = some v ↔ permits (survivingParticipantRule k) q v :=
  prescribed_effect _ _ _
end TaxLaw.CorporateEarningsLaw
