import TaxLaw.LargeCorporatePenalty
import TaxLaw.CorporateNolDeferral
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive CorporateAssessmentExtrasQuestion where
  | ca19138 (facts : CorporationPenalty)
  | ca19131x5 (facts : LossExtensionRequest)
  deriving Repr, ToJson, FromJson

def corporateAssessmentExtrasPlan : CorporateAssessmentExtrasQuestion → Plan Effect
  | .ca19138 x => largeCorporateRows "19138" x
  | .ca19131x5 x => lossExtensionRows "19131.5" x

abbrev corporateAssessmentExtrasRule := readPlan corporateAssessmentExtrasPlan
theorem corporateAssessmentExtras_cases (key : String) (x : CorporateAssessmentExtrasQuestion) (v : Judgments Effect) :
    resolve (corporateAssessmentExtrasRule key) x = some v ↔ permits (corporateAssessmentExtrasRule key) x v :=
  prescribed_effect _ _ _

end TaxLaw.StateProcedureLaw
