import TaxLaw.FiduciaryTaxExceptions

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive FiduciaryDisposition where
  | sec17731 (facts : FiduciaryLaw.DeathTax)
  | sec17731_5 (facts : Nat × Nat)
  | sec17733 (facts : FiduciaryLaw.ExemptionFacts)
  | sec17736 (facts : FiduciaryGiving)
  | sec17737 (facts : FiduciaryLaw.TrustSupport)
  | sec17742 (facts : TrustResidents)
  | sec17745 (facts : FiduciaryLaw.Accrued)
  | sec17751 (facts : EstateWithTrust)
  | sec17752 (facts : TrustAllocations)
  | sec17760_5 (facts : FuneralIncomeYear)
  | secUS_644 (facts : FiduciaryLaw.CalendarFacts)
  | secUS_645 (facts : EstateWithTrust)
  | secUS_663 (facts : TrustAllocations)
  | secUS_681 (facts : FiduciaryGiving)
  | secUS_683 (facts : FiduciaryLaw.Exchange)
  | secUS_684 (facts : FiduciaryLaw.Outgoing)
  | secUS_685 (facts : FuneralIncomeYear)
  | secUS_692 (facts : FiduciaryLaw.DeathTax)
  deriving Repr, ToJson, FromJson

def fiduciarySection : FiduciaryDisposition → Plan Effect
  | .sec17731 x => ⟨"17731",stateDeathBenefit x⟩
  | .sec17731_5 x => ⟨"17731.5",californiaTrustS x⟩
  | .sec17733 x => ⟨"17733",californiaTrustCredit x⟩
  | .sec17736 x => ⟨"17736",californiaTrustCharity x⟩
  | .sec17737 x => ⟨"17737",dissolutionRows x⟩
  | .sec17742 x => ⟨"17742",stateTrustResidents x⟩
  | .sec17745 x => ⟨"17745",contingentTrustRows x⟩
  | .sec17751 x => ⟨"17751",sameElectionRows x⟩
  | .sec17752 x => ⟨"17752",stateAllocations65 x⟩
  | .sec17760_5 x => ⟨"17760.5",californiaFuneral x⟩
  | .secUS_644 x => ⟨"US:644",trustCalendar x⟩
  | .secUS_645 x => ⟨"US:645",endOfElectionRows x⟩
  | .secUS_663 x => ⟨"US:663",trustAllocations65 x⟩
  | .secUS_681 x => ⟨"US:681",trustDisallowance x⟩
  | .secUS_683 x => ⟨"US:683",trustAssetExchange x⟩
  | .secUS_684 x => ⟨"US:684",migratingAssetRows x⟩
  | .secUS_685 x => ⟨"US:685",federalFuneral x⟩
  | .secUS_692 x => ⟨"US:692",decedentForgiveness x⟩

def trustBranchesRule := readPlan fiduciarySection
theorem trustBranches_cases (k : String) (x : FiduciaryDisposition) (v : Judgments Effect) :
    resolve (trustBranchesRule k) x = some v ↔ permits (trustBranchesRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.IncomeDeductionsLaw
