import TaxLaw.LiabilityForStateWithholding

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive StateWithholding where
  | sec18662 (facts : LandPayment × PeriodicCollection)
  | sec18666 (facts : Withheld.Participation)
  | sec18668 (facts : WithholdingFailure)
  deriving Repr, ToJson, FromJson

def stateRemittancePlan : StateWithholding → Plan Effect
  | .sec18662 x => ⟨"18662",stateWithholding x⟩
  | .sec18666 x => ⟨"18666",foreignPartner18666 x⟩
  | .sec18668 x => ⟨"18668",nonpayment18668 x⟩

def localWithholdingRule := readPlan stateRemittancePlan
theorem localWithholding_cases (k : String) (x : StateWithholding) (v : Judgments Effect) :
    resolve (localWithholdingRule k) x = some v ↔ permits (localWithholdingRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.IncomeDeductionsLaw
