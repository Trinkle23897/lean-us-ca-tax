import TaxLaw.SpousalAnnuityChoice
namespace TaxLaw.RetirementLaw
open Lean
open EmployeePlan (Conflict)
open California (Date)

/-- Facts for one prohibited transaction and one participating person.
    The relationship facts include the §4975(e)(2) categories and
    attribution rules. Values under (d)(2),(10) are excess-only.
    §4961 abatement is separate from computing an uncorrected tax. -/
def ParticipatingPerson (x : Conflict) :=
  (x.fiduciary ∨ x.employeeOrganizationEmployerOrProvider ∨ x.relatedFamilyOrOfficer ∨
    x.employerOrRelatedControlBP ≥ 5000 ∨ x.relatedShareWageOrVentureBP ≥ 1000) ∧
  ¬x.transactionExempt ∧ x.conduct ≠ .none ∧
  ((x.conduct=.selfDeal ∨ x.conduct=.personalConsideration) → x.fiduciary) ∧
  ¬x.onlyActingAsFiduciary ∧ ¬x.participantOwnerOrBeneficiaryOfDisqualifiedIRA

theorem ownership_alone_not_liability (q : Conflict) :
    EmployeePlan.liable q ↔ ParticipatingPerson q := by
  cases c:q.conduct <;>
    simp [ParticipatingPerson,EmployeePlan.liable,EmployeePlan.proscribed,
          EmployeePlan.disqualified,c,or_assoc,and_assoc]

def amountFor4975 (x : Conflict) :=
  x.serviceExcessInstead.getD (x.maximumGivenOrReceivedAtStart,x.maximumGivenOrReceivedAtPeak)

def usableTransaction (x : Conflict) :=
  x.day.valid && x.day.year ≤ 2025 &&
  (amountFor4975 x).1 ≤ (amountFor4975 x).2 &&
  [x.deficiencyMailed,x.taxAssessed,x.reversedAndMadeWhole].all
     (fun d => d.all (fun a => a.valid && x.day.stamp ≤ a.stamp))

def insiderCharge (x : Conflict) : Option (Option Date × Nat × Nat) :=
  if usableTransaction x then some (EmployeePlan.periodEnd x,EmployeePlan.due4975 x)
  else none

def SubjectThisYear (x : Conflict) (e : Option Date) :=
   ParticipatingPerson x ∧ ∀ d ∈ e, d.year=2025

def BothTiers (x : Conflict) (v : Option Date × Nat × Nat) :=
   usableTransaction x ∧ v.1=EmployeePlan.periodEnd x ∧
   (¬SubjectThisYear x v.1 → v.2=(0,0)) ∧
   (SubjectThisYear x v.1 → v.2.1=15*(amountFor4975 x).1 ∧
    ((∀ e ∈ v.1, ∃ d ∈ x.reversedAndMadeWhole,d.stamp≤e.stamp) → v.2.2=0) ∧
    ((∃ e ∈ v.1, ∀ d ∈ x.reversedAndMadeWhole,d.stamp>e.stamp) →
      v.2.2=100*(amountFor4975 x).2))

theorem initial_and_peak (x : Conflict) (v : Option Date × Nat × Nat) :
    insiderCharge x=some v ↔ BothTiers x v := by
  by_cases ok : usableTransaction x
  · have d : x.day.year ≤ 2025 := by simp [usableTransaction] at ok; grind
    obtain ⟨e,t,p⟩ := v
    by_cases h:e=EmployeePlan.periodEnd x
    · subst e
      cases a:EmployeePlan.periodEnd x <;> cases b:x.reversedAndMadeWhole <;>
        simp [BothTiers,SubjectThisYear,insiderCharge,EmployeePlan.due4975,
              amountFor4975,ok,d,a,b,←ownership_alone_not_liability] <;> grind
    · simp [insiderCharge,BothTiers,ok,h,Ne.symm h]
  · simp [BothTiers,insiderCharge,ok]

def personalUse (corrected : Bool) : Conflict :=
   ⟨.planAssetUse,false,false,false,5000,0,false,false,false,8000,12000,none,
      ⟨2024,11,16⟩,some ⟨2025,10,1⟩,none,
      if corrected then some ⟨2025,9,30⟩ else none⟩
end TaxLaw.RetirementLaw
