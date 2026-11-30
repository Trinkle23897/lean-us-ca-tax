import TaxLaw.SuppClaimAndRefund

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)
open CodeConstructionLaw (Plan Judgments readPlan)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive SupplementTaxReliefQuery where
  | suppClaim (x : RealEstateLaw.ClaimRecord × Bool)
  | beforeSchoolClaim (x : RealEstateLaw.ClaimRecord × Bool)
  | extendedUseTest (x : RealEstateLaw.ClaimRecord)
  | explainSupplement (x : California.Date × Bool × Supp.Notices)
  | negativeClaim (x : Supp.Overpaid)
  deriving Repr, FromJson, ToJson

def supplementExemptionAndAppealPlan : SupplementTaxReliefQuery → Plan Effect
  | .suppClaim x => ⟨"75.21",supplementalLateRelief x⟩
  | .beforeSchoolClaim x => ⟨"75.21@RTC75.21.20066771",beforeSchoolWaiver x⟩
  | .extendedUseTest x => ⟨"75.24",nonprofitSuppClaim x⟩
  | .explainSupplement x => ⟨"75.31",tellAssessee x⟩
  | .negativeClaim x => ⟨"75.43",supplementalRefund x⟩

abbrev supplementExemptionAndAppealRule := readPlan supplementExemptionAndAppealPlan
theorem supplementExemptionAndAppeal_cases (k : String) (q : SupplementTaxReliefQuery) (v : Judgments Effect) :
    resolve (supplementExemptionAndAppealRule k) q = some v ↔ permits (supplementExemptionAndAppealRule k) q v :=
  prescribed_effect _ _ _
end TaxLaw.CorporateEarningsLaw
