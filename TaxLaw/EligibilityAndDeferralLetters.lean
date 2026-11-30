import TaxLaw.IndifferentEmployers
import TaxLaw.VestedPublicEmployerDeferrals

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)
open CodeConstructionLaw (Plan Judgments readPlan)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive EligibilityAndDeferralQuery where
  | code409A (x : RetirementLaw.BrokenPlan)
  | code457 (x : PublicDeferralRecord)
  | code457A (x : RetirementLaw.PayTerms)
  deriving Repr, FromJson, ToJson

def deferralTaxYearPlan : EligibilityAndDeferralQuery → Plan Effect
  | .code409A x => ⟨"US:409A",deferredPayRules x⟩
  | .code457 x => ⟨"US:457",deferringPublicStaff x⟩
  | .code457A x => ⟨"US:457A",forfeitureAndForeignEntities x⟩

abbrev deferralTaxYearRule := readPlan deferralTaxYearPlan
theorem deferralTaxYear_cases (k : String) (q : EligibilityAndDeferralQuery) (v : Judgments Effect) :
    resolve (deferralTaxYearRule k) q = some v ↔ permits (deferralTaxYearRule k) q v :=
  prescribed_effect _ _ _
end TaxLaw.CorporateEarningsLaw
