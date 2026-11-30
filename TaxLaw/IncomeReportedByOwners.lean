import TaxLaw.RequestingFederalInformation

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive OwnersReport where
  | secUS_66 (facts : ReceiptsLaw.CommunityIncome × OmittedShare)
  | sec18410_2 (facts : StateCreditLaw.Committee)
  | sec18510 (facts : UseTaxLine)
  | sec18534 (facts : OmittedShare)
  | sec18631 (facts : FederalInformation)
  | sec18642 (facts : Bool × AnnualTaxLaw.RequestedRecord)
  deriving Repr, ToJson, FromJson

def ownersReturnPlan : OwnersReport → Plan Effect
  | .secUS_66 x => ⟨"US:66",federalCommunity x⟩
  | .sec18410_2 x => ⟨"18410.2",competesPanel x⟩
  | .sec18510 x => ⟨"18510",reportingUse x⟩
  | .sec18534 x => ⟨"18534",stateCommunity x⟩
  | .sec18631 x => ⟨"18631",informationCopy x⟩
  | .sec18642 x => ⟨"18642",ownerFiledOnRequest x⟩

def ownershipReturnRule := readPlan ownersReturnPlan
theorem ownershipReturn_cases (k : String) (x : OwnersReport) (v : Judgments Effect) :
    resolve (ownershipReturnRule k) x = some v ↔ permits (ownershipReturnRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.IncomeDeductionsLaw
