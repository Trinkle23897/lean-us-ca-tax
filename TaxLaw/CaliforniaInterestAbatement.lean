import TaxLaw.RequestInterestAbatement
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive InterestErrorAndDelayQuestion where
  | ca19104 (facts : RequestedAbatement)
  deriving Repr, ToJson, FromJson

def interestErrorAndDelayPlan : InterestErrorAndDelayQuestion → Plan Effect
  | .ca19104 x => abatementRows "19104" x

abbrev interestErrorAndDelayRule := readPlan interestErrorAndDelayPlan
theorem interestErrorAndDelay_cases (key : String) (x : InterestErrorAndDelayQuestion) (v : Judgments Effect) :
    resolve (interestErrorAndDelayRule key) x = some v ↔ permits (interestErrorAndDelayRule key) x v :=
  prescribed_effect _ _ _

end TaxLaw.StateProcedureLaw
