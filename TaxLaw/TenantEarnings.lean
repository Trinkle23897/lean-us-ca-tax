import TaxLaw.AnnexedUtility
namespace TaxLaw.FinancingLaw
open Lean
structure AreaGross where
 currentAmountAdjustedForFamilySize : Nat
 previousDetermination : Nat
 year : Nat
 increasedByHudHarmlessIn2007or08 : Bool
 in2008UnderPolicy : Nat
 in2008WithoutPolicy : Nat
 deriving Repr,ToJson,FromJson
def hudAdjustment (x : AreaGross) := x.in2008UnderPolicy+(x.currentAmountAdjustedForFamilySize-x.in2008WithoutPolicy)
def medianGross (x : AreaGross) :=
 if x.year≤2008 then x.currentAmountAdjustedForFamilySize else
 max x.currentAmountAdjustedForFamilySize (max x.previousDetermination
    (if x.increasedByHudHarmlessIn2007or08 then hudAdjustment x else 0))
theorem floor_after_2008 (x : AreaGross) (v : Nat) :
 some (medianGross x)=some v ↔
 v≥x.currentAmountAdjustedForFamilySize ∧
 (x.year>2008 → v≥x.previousDetermination ∧ (x.increasedByHudHarmlessIn2007or08 → v≥hudAdjustment x)) ∧
 (v=x.currentAmountAdjustedForFamilySize ∨ (x.year>2008 ∧ (v=x.previousDetermination ∨
  (v=hudAdjustment x ∧ x.increasedByHudHarmlessIn2007or08)))) := by
 simp [medianGross];grind
structure BasePay where
 inOrAdjacentCounty : Bool
 assignedToInstallationJune12008 : Nat
 assignedToBasedUnitsDec312005 : Nat
 assignedToBasedUnitsJune12008 : Nat
 otherSection8IncomeWithFamilyAdjustmentIgnoring7872gh : Nat
 basicHousing37_403 : Nat
 deriving Repr,ToJson,FromJson
def tenantResources (x : BasePay) :=
 x.otherSection8IncomeWithFamilyAdjustmentIgnoring7872gh+
 if x.inOrAdjacentCounty && x.assignedToInstallationJune12008≥1000 &&
   5*x.assignedToBasedUnitsJune12008≥6*x.assignedToBasedUnitsDec312005
 then 0 else x.basicHousing37_403
theorem military_exclusion (x : BasePay) (v : Nat) :
 some (tenantResources x)=some v ↔
 if ¬x.inOrAdjacentCounty ∨ x.assignedToInstallationJune12008<1000 ∨
     100*x.assignedToBasedUnitsJune12008<120*x.assignedToBasedUnitsDec312005
 then v=x.otherSection8IncomeWithFamilyAdjustmentIgnoring7872gh+x.basicHousing37_403
 else v=x.otherSection8IncomeWithFamilyAdjustmentIgnoring7872gh := by
 simp [tenantResources];grind
structure StudentTenancy where
 titleIVassistanceOrQualifyingFosterStudent : Bool
 assistedJobTrainingEnrollee : Bool
 fullTimeStudentOnly : Bool
 singleParentsAndChildrenMeetModifiedDependencyTest : Bool
 marriedFilingJointly : Bool
 deriving Repr,ToJson,FromJson
-- False means the listed exception is unavailable, never that
-- the resident fails other criteria or is ineligible per se.
def protectedStudent (x : StudentTenancy) :=
 x.titleIVassistanceOrQualifyingFosterStudent || x.assistedJobTrainingEnrollee ||
 (x.fullTimeStudentOnly && (x.singleParentsAndChildrenMeetModifiedDependencyTest || x.marriedFilingJointly))
theorem status_alone_not_dispositive (x : StudentTenancy) (v : Bool) :
 some (protectedStudent x)=some v ↔ (v ↔ x.titleIVassistanceOrQualifyingFosterStudent ∨
 x.assistedJobTrainingEnrollee ∨ (x.fullTimeStudentOnly ∧
 (x.singleParentsAndChildrenMeetModifiedDependencyTest ∨ x.marriedFilingJointly))) := by
 simp [protectedStudent,ExclusionLaw.sameAnswer v];grind
-- Use annualized comparable amounts or another common time unit.
structure GrossRent where
 rentOtherwise : Nat
 housingAssistance8 : Nat
 utilityAllowance : Nat
 incomeLimit : Nat
 otherComparableRents : List Nat
 deriving Repr,ToJson,FromJson
def imputedRent (x : GrossRent) := x.rentOtherwise+x.housingAssistance8+x.utilityAllowance
def modest (x : GrossRent) : Option Bool :=
 if x.otherComparableRents.isEmpty then none else
 some (10*imputedRent x≤3*x.incomeLimit && 2*imputedRent x*x.otherComparableRents.length≤x.otherComparableRents.sum)
theorem two_rent_tests (x : GrossRent) (v : Bool) :
 modest x=some v ↔ x.otherComparableRents≠[] ∧
 (v ↔ 100*imputedRent x≤30*x.incomeLimit ∧
   x.otherComparableRents.length*(2*imputedRent x)≤x.otherComparableRents.sum) := by
 simp [modest,ExclusionLaw.sameAnswer v,Nat.mul_comm (2*imputedRent x)];grind
structure Skewed where
 ownerElected : Bool
 allOtherPeriodsMet : Bool
 lowIncomeRequired : Nat
 actuallyAt40Pct : Nat
 grossRentConformsEverySuchUnit : Bool
 deriving Repr,ToJson,FromJson
def deepQualification (x : Skewed) :=
 x.ownerElected && x.allOtherPeriodsMet && x.grossRentConformsEverySuchUnit &&
 Issue.percentAtLeast 15 x.actuallyAt40Pct x.lowIncomeRequired
theorem qualification_for_skewing (x : Skewed) (v : Bool) :
 some (deepQualification x)=some v ↔ (v ↔ x.ownerElected ∧ x.allOtherPeriodsMet ∧
 x.grossRentConformsEverySuchUnit ∧ 0<x.lowIncomeRequired ∧ x.actuallyAt40Pct≤x.lowIncomeRequired ∧
 20*x.actuallyAt40Pct≥3*x.lowIncomeRequired) := by
 simp [deepQualification,Issue.percentAtLeast,ExclusionLaw.sameAnswer v];grind
end TaxLaw.FinancingLaw
