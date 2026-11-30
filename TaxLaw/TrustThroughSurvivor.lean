import TaxLaw.TrustBeneficiaryTax

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive TrustThroughSurvivorFacts where
  | secUS_2056 (facts : SpousalProperty)
  | secUS_2523 (facts : SpousalProperty)
  | secUS_2056A (facts : DomesticTrustAccount)
  deriving Repr, ToJson, FromJson

def maritalEventsPlan : TrustThroughSurvivorFacts → Plan Effect
  | .secUS_2056 x => ⟨"US:2056",SpousalProperty.survivorRows x⟩
  | .secUS_2523 x => ⟨"US:2523",SpousalProperty.giftRows x⟩
  | .secUS_2056A x => ⟨"US:2056A",DomesticTrustAccount.lines x⟩

def maritalEventsRule := readPlan maritalEventsPlan
theorem maritalEvents_cases (k : String) (x : TrustThroughSurvivorFacts) (v : Judgments Effect) :
    resolve (maritalEventsRule k) x = some v ↔ permits (maritalEventsRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.IncomeDeductionsLaw
