import TaxLaw.LimitsOnPensionAmendments

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)
open CodeConstructionLaw (Plan Judgments readPlan)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive ProtectedPensionTermsQuery where
  | code411 (x : OwnershipOfPension)
  deriving Repr, FromJson, ToJson

def vestingOfFundedBenefitPlan : ProtectedPensionTermsQuery → Plan Effect
  | .code411 x => ⟨"US:411",allMinimumVesting x⟩

abbrev vestingOfFundedBenefitRule := readPlan vestingOfFundedBenefitPlan
theorem vestingOfFundedBenefit_cases (k : String) (q : ProtectedPensionTermsQuery) (v : Judgments Effect) :
    resolve (vestingOfFundedBenefitRule k) q = some v ↔ permits (vestingOfFundedBenefitRule k) q v :=
  prescribed_effect _ _ _
end TaxLaw.CorporateEarningsLaw
