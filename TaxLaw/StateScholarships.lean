import TaxLaw.TrusteesAndOversight
namespace TaxLaw.ProtectedLaw
open Lean
-- State participation is a calendar-year determination.
structure Election25F where
 year : Nat
 stateOrDC : Bool
 electedByGovernorOrStateDesignee : Bool
 listOfQualifiedLocatedOrganizationsToSecretary : Bool
 certifiedAuthority : Bool
 transmittedStamp : Nat
 asEarlyAsPracticable : Bool
 deriving Repr,ToJson,FromJson
def elect25F (p : Election25F) :=
 p.year≥2027 && p.stateOrDC && p.electedByGovernorOrStateDesignee &&
 p.listOfQualifiedLocatedOrganizationsToSecretary && p.certifiedAuthority &&
 (if p.year==2027 then p.asEarlyAsPracticable else p.transmittedStamp≤p.year*10000+101)
theorem listed_by_state (p : Election25F) (v : Bool) :
 some (elect25F p)=some v ↔ (v ↔ p.stateOrDC ∧ p.electedByGovernorOrStateDesignee ∧
 p.listOfQualifiedLocatedOrganizationsToSecretary ∧ p.certifiedAuthority ∧
 ((p.year=2027 ∧ p.asEarlyAsPracticable) ∨ (p.year>2027 ∧ p.transmittedStamp≤p.year*10000+101))) := by
 simp [elect25F,ExclusionLaw.sameAnswer v];grind

structure Organization where
 onApplicableListForYear : Bool
 exempt501c3NonPrivate : Bool
 separateExclusiveAccounts : Bool
 students : Nat
 notAllAtSameSchool : Bool
 income : Nat
 eligibleScholarshipSpending : Nat
 onlyQualifiedExpenses : Bool
 prioritizesPriorYearThenSiblings : Bool
 noEarmarks : Bool
 verifiesIncomeAndFamilyAndEnforcesLimit : Bool
 noDisqualified4946AnalogAwards : Bool
 deriving Repr,ToJson,FromJson
def grantor25F (p : Organization) :=
 p.onApplicableListForYear && p.exempt501c3NonPrivate && p.separateExclusiveAccounts &&
 p.students≥10 && p.notAllAtSameSchool && 10*p.eligibleScholarshipSpending≥9*p.income &&
 p.onlyQualifiedExpenses && p.prioritizesPriorYearThenSiblings && p.noEarmarks &&
 p.verifiesIncomeAndFamilyAndEnforcesLimit && p.noDisqualified4946AnalogAwards
theorem ten_and_ninety (p : Organization) (v : Bool) :
 some (grantor25F p)=some v ↔ (v ↔ p.onApplicableListForYear ∧ p.exempt501c3NonPrivate ∧
 p.separateExclusiveAccounts ∧ p.students>9 ∧ p.notAllAtSameSchool ∧
 100*p.eligibleScholarshipSpending≥90*p.income ∧ p.onlyQualifiedExpenses ∧ p.noEarmarks ∧
 p.prioritizesPriorYearThenSiblings ∧ p.verifiesIncomeAndFamilyAndEnforcesLimit ∧ p.noDisqualified4946AnalogAwards) := by
 simp [grantor25F,ExclusionLaw.sameAnswer v];grind

structure Pupil where
 applicationPriorCalendarYearHouseholdIncome : Int
 section42AreaMedianGross : Nat
 publicElementaryOrSecondaryEnrollmentEligible : Bool
 forQualifiedExpense530b3A : Bool
 deriving Repr,ToJson,FromJson
def eligibleStudent (x : Pupil) :=
 x.publicElementaryOrSecondaryEnrollmentEligible && x.applicationPriorCalendarYearHouseholdIncome≤3*x.section42AreaMedianGross
def school139K (x : Redress.Scholarship × Organization × Pupil) :=
 if Redress.school x.1 && eligibleStudent x.2.2 && x.2.2.forQualifiedExpense530b3A && grantor25F x.2.1
 then some x.1.value else none
deriving instance Repr,ToJson,FromJson for Redress.Scholarship
theorem recipient_limit (x : Redress.Scholarship × Organization × Pupil) (v : Nat) :
 school139K x=some v ↔ let p:=x.2.2;let z:=x.1
 z.received.valid ∧ z.taxYearEnd.valid ∧ z.received.stamp≤z.taxYearEnd.stamp ∧
 z.received.year≥2027 ∧ z.taxYearEnd.year≥2027 ∧ z.individualOrDependent ∧
 z.eligibleStudentGrantorAndExpense25F ∧ p.forQualifiedExpense530b3A ∧
 p.publicElementaryOrSecondaryEnrollmentEligible ∧
 p.applicationPriorCalendarYearHouseholdIncome≤3*p.section42AreaMedianGross ∧ grantor25F x.2.1 ∧ v=z.value := by
 simp [school139K,Redress.school,eligibleStudent];grind
def sgo : Organization :=
 ⟨true,true,true,10,true,100000,90000,true,true,true,true,true⟩
def award25F (added : Int) : Redress.Scholarship × Organization × Pupil :=
 (⟨⟨2027,1,2⟩,⟨2027,12,31⟩,true,true,20000⟩,sgo,⟨150000+added,50000,true,true⟩)

-- Obligations of the Secretary under §25F(h).
structure Guidance where
 enforcesOrganizations : Bool
 enforcesStateLists : Bool
 addressesRecordsOrReporting : Bool
 deriving Repr,ToJson,FromJson
def coveredSubjects (x : Guidance) := x.enforcesOrganizations && x.enforcesStateLists && x.addressesRecordsOrReporting
theorem subjects_of_guidance (x : Guidance) (v : Bool) :
 some (coveredSubjects x)=some v ↔
 (v ↔ x.enforcesOrganizations ∧ x.enforcesStateLists ∧ x.addressesRecordsOrReporting) := by
 simp [coveredSubjects,ExclusionLaw.sameAnswer v];grind
end TaxLaw.ProtectedLaw
