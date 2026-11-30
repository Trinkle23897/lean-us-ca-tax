import TaxLaw.AssessmentOfSuccessors
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive SecondaryIncomeLiabilityQuestion where
  | ca19071 (facts : SecondaryObligation)
  | ca19072 (facts : SecondaryObligation)
  | ca19073 (facts : SecondaryObligation)
  | ca19074 (facts : SecondaryObligation)
  deriving Repr, ToJson, FromJson

def secondaryIncomeLiabilityPlan : SecondaryIncomeLiabilityQuestion → Plan Effect
  | .ca19071 x => secondaryAssessmentRows "19071" x
  | .ca19072 x => secondaryAssessmentRows "19072" x
  | .ca19073 x => secondaryAssessmentRows "19073" x
  | .ca19074 x => secondaryAssessmentRows "19074" x

abbrev secondaryIncomeLiabilityRule := readPlan secondaryIncomeLiabilityPlan
theorem secondaryIncomeLiability_cases (key : String) (x : SecondaryIncomeLiabilityQuestion) (v : Judgments Effect) :
    resolve (secondaryIncomeLiabilityRule key) x = some v ↔ permits (secondaryIncomeLiabilityRule key) x v :=
  prescribed_effect _ _ _

end TaxLaw.StateProcedureLaw
