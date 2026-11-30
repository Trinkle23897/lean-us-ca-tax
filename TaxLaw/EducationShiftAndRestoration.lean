import TaxLaw.FirstEducationDeductions
import TaxLaw.EducationRevenueRecipients

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)
open CodeConstructionLaw (Plan Judgments readPlan)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive EducationShiftAndRestorationQuery where
  | tax97 (x : Nat × Nat × Nat)
  | tax97z1 (x : Nat × Nat × Nat)
  | tax97z2 (x : FirstSchoolShift)
  | tax97z21 (x : FundingLoss92)
  | tax97z23 (x : Bool × Bool × Nat × Nat)
  deriving Repr, FromJson, ToJson

def schoolInitialEraShiftPlan : EducationShiftAndRestorationQuery → Plan Effect
  | .tax97 x => ⟨"97",headTaxTransfer92 x⟩
  | .tax97z1 x => ⟨"97.1",headTaxTransfer93 x⟩
  | .tax97z2 x => ⟨"97.2",afterDisasterShift x⟩
  | .tax97z21 x => ⟨"97.21",dedicatedFireCharges x⟩
  | .tax97z23 x => ⟨"97.23",chinoBonds x⟩

abbrev schoolInitialEraShiftRule := readPlan schoolInitialEraShiftPlan
theorem schoolInitialEraShift_cases (k : String) (q : EducationShiftAndRestorationQuery) (v : Judgments Effect) :
    resolve (schoolInitialEraShiftRule k) q = some v ↔ permits (schoolInitialEraShiftRule k) q v :=
  prescribed_effect _ _ _
end TaxLaw.CorporateEarningsLaw
