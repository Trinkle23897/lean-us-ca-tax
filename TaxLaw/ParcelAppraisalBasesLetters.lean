import TaxLaw.LocalParcelAndDebt

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)
open CodeConstructionLaw (Plan Judgments readPlan)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive ParcelAppraisalBasesQuery where
  | tax51 (x : ParcelMeasurements)
  | tax51z5 (x : RealEstateLaw.Correction)
  | tax52 (x : BaseYear.Restricted)
  | tax53 (x : BaseYear.Crop)
  | tax80 (x : Parcel.Filed)
  | tax93 (x : LocalDebtRoll)
  deriving Repr, FromJson, ToJson

def californiaLienValuationPlan : ParcelAppraisalBasesQuery → Plan Effect
  | .tax51 x => ⟨"51",appraisalBothComponents x⟩
  | .tax51z5 x => ⟨"51.5",appraisalDefectRows x⟩
  | .tax52 x => ⟨"52",methodByRestriction x⟩
  | .tax53 x => ⟨"53",replantedBase x⟩
  | .tax80 x => ⟨"80",equalizationBaseYears x⟩
  | .tax93 x => ⟨"93",parcelLevyAndDebt x⟩

abbrev californiaLienValuationRule := readPlan californiaLienValuationPlan
theorem californiaLienValuation_cases (k : String) (q : ParcelAppraisalBasesQuery) (v : Judgments Effect) :
    resolve (californiaLienValuationRule k) q = some v ↔ permits (californiaLienValuationRule k) q v :=
  prescribed_effect _ _ _
end TaxLaw.CorporateEarningsLaw
