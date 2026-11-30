import TaxLaw.PreviousTrustReturns

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive PastDistributionsAndRemaindersFacts where
  | secUS_646 (facts : NativeAccount)
  | secUS_664 (facts : CharitablePayment)
  | secUS_665 (facts : PriorAccumulation)
  | secUS_666 (facts : PriorAccumulation)
  | secUS_667 (facts : PriorAccumulation)
  | secUS_668 (facts : PriorAccumulation)
  | secUS_691 (facts : DecedentItem)
  deriving Repr, ToJson, FromJson

def trustDistributionsPlan : PastDistributionsAndRemaindersFacts → Plan Effect
  | .secUS_646 x => ⟨"US:646",NativeAccount.lines x⟩
  | .secUS_664 x => ⟨"US:664",CharitablePayment.lines x⟩
  | .secUS_665 x => ⟨"US:665",PriorAccumulation.tests665 x⟩
  | .secUS_666 x => ⟨"US:666",PriorAccumulation.tests666 x⟩
  | .secUS_667 x => ⟨"US:667",PriorAccumulation.tests667 x⟩
  | .secUS_668 x => ⟨"US:668",PriorAccumulation.tests668 x⟩
  | .secUS_691 x => ⟨"US:691",DecedentItem.lines x⟩

def trustDistributionsRule := readPlan trustDistributionsPlan
theorem trustDistributions_cases (k : String) (x : PastDistributionsAndRemaindersFacts) (v : Judgments Effect) :
    resolve (trustDistributionsRule k) x = some v ↔ permits (trustDistributionsRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.IncomeDeductionsLaw
