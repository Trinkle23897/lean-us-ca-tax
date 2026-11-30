import TaxLaw.CountyServiceOffsets
import TaxLaw.SecondSchoolRevenueShift
import TaxLaw.EducationSpecialAccounts

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)
open CodeConstructionLaw (Plan Judgments readPlan)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive LocalEducationExceptionsQuery where
  | tax97z3 (x : SecondEducationShift)
  | tax97z31 (x : CountyFireBudget)
  | tax97z313 (x : CountyFireBudget)
  | tax97z33 (x : HillsFireOffset)
  | tax97z34 (x : WaterCompliance)
  | tax97z36 (x : Nat × Nat × Nat × Nat)
  | tax97z37 (x : LibraryBase)
  | tax97z39 (x : Nat × String × Nat × Nat)
  | tax97z4 (x : ProjectEducationTransfer)
  | tax97z41 (x : PoliceAugmentation)
  | tax97z44 (x : Bool × Nat × Nat × Nat)
  | tax97z45 (x : SchoolDepositTransfer)
  | tax97z46 (x : SchoolDepositTransfer)
  deriving Repr, FromJson, ToJson

def agencyAndEducationOffsetsPlan : LocalEducationExceptionsQuery → Plan Effect
  | .tax97z3 x => ⟨"97.3",addedEducationTransfer x⟩
  | .tax97z31 x => ⟨"97.31",fireProgramOffsets x⟩
  | .tax97z313 x => ⟨"97.313",specialSafetyGrant x⟩
  | .tax97z33 x => ⟨"97.33",october1991Reassessment x⟩
  | .tax97z34 x => ⟨"97.34",waterQualityCosts x⟩
  | .tax97z36 x => ⟨"97.36",firstAlternativeMethod x⟩
  | .tax97z37 x => ⟨"97.37",libraryProtection x⟩
  | .tax97z39 x => ⟨"97.39",protectClaraFire x⟩
  | .tax97z4 x => ⟨"97.4",projectEducationAllocation x⟩
  | .tax97z41 x => ⟨"97.41",serviceRelief x⟩
  | .tax97z44 x => ⟨"97.44",assessedAndUtilityExchange x⟩
  | .tax97z45 x => ⟨"97.45",schoolDepositShares true x⟩
  | .tax97z46 x => ⟨"97.46",schoolDepositShares false x⟩

abbrev agencyAndEducationOffsetsRule := readPlan agencyAndEducationOffsetsPlan
theorem agencyAndEducationOffsets_cases (k : String) (q : LocalEducationExceptionsQuery) (v : Judgments Effect) :
    resolve (agencyAndEducationOffsetsRule k) q = some v ↔ permits (agencyAndEducationOffsetsRule k) q v :=
  prescribed_effect _ _ _
end TaxLaw.CorporateEarningsLaw
