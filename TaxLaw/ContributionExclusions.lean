import TaxLaw.SchoolsFundsAndPreservation

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive GiftLimitsInState where
  | sec17250_1 (facts : Bool × Charity.Gift)
  | sec17275_4 (facts : AnnualTaxLaw.SchoolPayment)
  | sec17275_5 (facts : ContributionProof)
  | sec17275_6 (facts : Charity.Preservation × Charity.Deed)
  deriving Repr, ToJson, FromJson

def stateGiftPlan : GiftLimitsInState → Plan Effect
  | .sec17250_1 x => ⟨"17250.1",californiaGiftLimit x⟩
  | .sec17275_4 x => ⟨"17275.4",admissionsExpense x⟩
  | .sec17275_5 x => ⟨"17275.5",stateContributionProof x⟩
  | .sec17275_6 x => ⟨"17275.6",stateConservationLaw x⟩

def publicGiftsRule := readPlan stateGiftPlan
theorem publicGifts_cases (k : String) (x : GiftLimitsInState) (v : Judgments Effect) :
    resolve (publicGiftsRule k) x = some v ↔ permits (publicGiftsRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.IncomeDeductionsLaw
