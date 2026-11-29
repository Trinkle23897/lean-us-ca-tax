import TaxLaw.StudyPlans
namespace TaxLaw.ExclusionLaw
open Lean
-- §119(a),(b). Provided to the employee, spouse or dependent.
-- Determine convenience independently of a compensation label.
structure EmployerMeal where
 employerOrOnBehalf : Bool
 toEmployeePersonally : Bool
 toSpouseOrDependent : Bool
 onPremises : Bool
 independentlyConvenient : Bool
 qualifyingRecipients : Nat
 allEmployeeRecipients : Nat
 contractOrStateLawCallsCompensation : Bool
 mayDecline : Bool
 requiredPeriodicEvenIfDeclined : Bool
 fromStatedCompensation : Bool
 valueAsBenefit : Nat
 fixedCharge : Nat
 deriving Repr, ToJson, FromJson

-- Two statutory measurements, not necessarily additive.
def provided (x : EmployerMeal) : Option (Nat × Nat) :=
 let employee:=x.toEmployeePersonally
 let count:=x.allEmployeeRecipients
 let n:=x.qualifyingRecipients
 if n>count || (employee && x.onPremises && (count=0 ||
     (x.independentlyConvenient && n=0) || (!x.independentlyConvenient && n=count))) then none else
 let convenience:=x.independentlyConvenient || (employee && x.onPremises && 2*n>count)
 let can:=x.employerOrOnBehalf && convenience
 some (if can && x.onPremises && (employee || x.toSpouseOrDependent) then x.valueAsBenefit else 0,
       if can && employee && x.requiredPeriodicEvenIfDeclined then x.fixedCharge else 0)
def HeadCount (x : EmployerMeal) : Prop :=
 x.qualifyingRecipients≤x.allEmployeeRecipients ∧
 (x.toEmployeePersonally ∧ x.onPremises →
   if x.independentlyConvenient then 0<x.qualifyingRecipients
    else x.qualifyingRecipients<x.allEmployeeRecipients)
abbrev Convenient (x : EmployerMeal) : Prop :=
 x.employerOrOnBehalf ∧ (x.independentlyConvenient ∨
  (x.toEmployeePersonally ∧ x.onPremises ∧ x.allEmployeeRecipients-x.qualifyingRecipients < x.qualifyingRecipients))
theorem employee_food (x : EmployerMeal) (v : Nat × Nat) :
 provided x=some v ↔ HeadCount x ∧
 v.1=(if x.onPremises ∧ (x.toSpouseOrDependent ∨ x.toEmployeePersonally) ∧ Convenient x
         then x.valueAsBenefit else 0) ∧
 v.2=(if x.toEmployeePersonally ∧ x.requiredPeriodicEvenIfDeclined ∧ Convenient x
         then x.fixedCharge else 0) := by
 rcases v with ⟨a,b⟩
 have m : x.allEmployeeRecipients-x.qualifyingRecipients < x.qualifyingRecipients ↔
      2*x.qualifyingRecipients>x.allEmployeeRecipients := by omega
 by_cases e : x.toEmployeePersonally=true <;> by_cases h : x.independentlyConvenient=true <;>
   by_cases a' : x.onPremises=true <;>
   simp [provided,HeadCount,Convenient,e,h,a',m,and_comm] <;> grind
theorem labels_irrelevant (x : EmployerMeal) (a b c : Bool) :
 provided {x with contractOrStateLawCallsCompensation:=a,mayDecline:=b,fromStatedCompensation:=c}=
   provided x := by rfl
def onsite (n : Nat) : EmployerMeal :=
 ⟨true,true,false,true,false,n,100,true,true,true,true,1200,350⟩

structure RequiredHome where
 coveredFamilyAndEmployer : Bool
 mandatoryEmploymentCondition : Bool
 convenient : Bool
 ordinaryPremises : Bool
 foreignCamp : Bool
 remoteNoSatisfactoryOpenMarketHousing : Bool
 asNearAsPracticable : Bool
 privateEnclave : Bool
 normalEmployees : Nat
 value : Nat
 deriving Repr,ToJson,FromJson
def occupied (x : RequiredHome) :=
 let camp := x.foreignCamp && x.remoteNoSatisfactoryOpenMarketHousing && x.asNearAsPracticable &&
               x.privateEnclave && x.normalEmployees≥10
 if x.coveredFamilyAndEmployer then
   Fringe.lodging x.value (.house (x.ordinaryPremises || camp) x.convenient x.mandatoryEmploymentCondition)
 else 0
abbrev CampEligible (x : RequiredHome) : Prop :=
 x.coveredFamilyAndEmployer ∧ x.mandatoryEmploymentCondition ∧ x.convenient ∧
 (x.ordinaryPremises ∨ x.foreignCamp ∧ x.remoteNoSatisfactoryOpenMarketHousing ∧
                         x.asNearAsPracticable ∧ x.privateEnclave ∧ 10≤x.normalEmployees)
theorem on_site (x : RequiredHome) (v : Nat) :
 some (occupied x)=some v ↔ v=(if CampEligible x then x.value else 0) := by
 simp [occupied,Fringe.lodging,CampEligible];grind
def campSite (n : Nat) : RequiredHome := ⟨true,true,true,false,true,true,true,true,n,24500⟩
end TaxLaw.ExclusionLaw
