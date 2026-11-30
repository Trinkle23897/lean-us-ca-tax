import TaxLaw.NewCreditAndEarlyDismissal

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)
open CodeConstructionLaw (Plan Judgments readPlan)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive NewEmploymentRequest where
  | tax23626 (x : NewEmploymentClaim)
  | tax17053z73 (x : NewEmploymentClaim)
  deriving Repr, FromJson, ToJson

def areaEmploymentLimitPlan : NewEmploymentRequest → Plan Effect
  | .tax23626 x => ⟨"23626",growthReservationRows true x⟩
  | .tax17053z73 x => ⟨"17053.73",growthReservationRows false x⟩

abbrev areaEmploymentLimitRule := readPlan areaEmploymentLimitPlan
theorem areaEmploymentLimit_cases (k : String) (q : NewEmploymentRequest) (v : Judgments Effect) :
    resolve (areaEmploymentLimitRule k) q = some v ↔ permits (areaEmploymentLimitRule k) q v :=
  prescribed_effect _ _ _
end TaxLaw.CorporateEarningsLaw
