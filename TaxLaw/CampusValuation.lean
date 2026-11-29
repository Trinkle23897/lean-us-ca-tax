import TaxLaw.EmployerMeals
namespace TaxLaw.ExclusionLaw
open Lean
structure CampusHousing where
  alreadyWithin119a : Bool
  school170iiOrStateEntityOfPublicSchools : Bool
  hospital170iii : Bool
  gmePayments1886InStartCalendarYear : Bool
  principalOwnFacultyMedicalTeachingAndResearch : Bool
  residenceByInstitutionForEmployeeOrFamily : Bool
  campusOrNearby : Bool
  valuedAtCloseOfStartingCalendarYear : Bool
  termAtMostYearAndValuedInRentalStartYear : Bool
  valueOfLodgingBenefit : Nat
  appraisedValue : Nat
  comparableRentsFromNonstudentsNonemployees : List Nat
  employeeRent : Nat
  deriving Repr, ToJson, FromJson
abbrev Furnished (p : CampusHousing) : Prop :=
 p.residenceByInstitutionForEmployeeOrFamily ∧ p.campusOrNearby ∧
 (p.school170iiOrStateEntityOfPublicSchools ∨
   (p.hospital170iii ∧ p.gmePayments1886InStartCalendarYear ∧
    p.principalOwnFacultyMedicalTeachingAndResearch))

-- The additional §119(d) exclusion. §119(a) retains priority.
-- Keep the average and the five percent exact. Unknown appraisal
-- or missing comparable rentals go to review.
def campusExclusion (p : CampusHousing) : Option (Nat × Nat) :=
 let rs:=p.comparableRentsFromNonstudentsNonemployees
 if p.alreadyWithin119a || !decide (Furnished p) then some (0,1)
 else if rs.isEmpty ||
      !(p.valuedAtCloseOfStartingCalendarYear || p.termAtMostYearAndValuedInRentalStartYear) then none
 else
  let scale:=20*rs.length
  let rent:=min (p.appraisedValue*rs.length) (20*rs.sum)
  some (p.valueOfLodgingBenefit*scale-(rent-p.employeeRent*scale),scale)
def CampusRule (p : CampusHousing) (v : Nat × Nat) : Prop :=
 let rs:=p.comparableRentsFromNonstudentsNonemployees
 if Furnished p ∧ ¬p.alreadyWithin119a then
 (p.valuedAtCloseOfStartingCalendarYear ∨ p.termAtMostYearAndValuedInRentalStartYear) ∧
 rs≠[] ∧ v.2=20*rs.length ∧
 v.1+min (p.valueOfLodgingBenefit*v.2)
   (min (20*rs.sum) (p.appraisedValue*rs.length) - p.employeeRent*v.2) = p.valueOfLodgingBenefit*v.2
 else v=(0,1)
theorem campus_fraction (x : CampusHousing) (v : Nat × Nat) :
 campusExclusion x=some v ↔ CampusRule x v := by
 cases v
 by_cases a : Furnished x <;> cases b : x.alreadyWithin119a <;>
   simp [campusExclusion,CampusRule,a,b,Nat.min_comm] <;> grind
def campusRent : CampusHousing :=
 ⟨false,false,true,true,true,true,true,true,false,12000,290000,[14213,12310,13545],8500⟩
end TaxLaw.ExclusionLaw
