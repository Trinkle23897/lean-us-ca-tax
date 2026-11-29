import TaxLaw.QualifiedTuition
namespace TaxLaw.ExclusionLaw
open Lean
-- Cash distributions. K–12 subjects relate to enrollment or
-- attendance at public, private or religious elementary/secondary
-- school. Teaching qualifications are alternatives.
inductive SchoolExpense where
 | tuition | curriculum | instructionalMaterials | onlineMaterials
 | outsideClasses (related licensedTaughtOrExpert : Bool)
 | standardizedAPAdmissionExam | dualEnrollment
 | disabilityTherapy (licensedOrAccredited : Bool)
 | other
 deriving Repr,DecidableEq,ToJson,FromJson

def newType : SchoolExpense → Bool
 | .other | .tuition => false
 | .outsideClasses relative good => !relative && good
 | .disabilityTherapy good => good
 | _ => true
abbrev NewExpense (x : SchoolExpense) : Prop :=
 x∈[.curriculum,.instructionalMaterials,.onlineMaterials,.outsideClasses false true,
     .standardizedAPAdmissionExam,.dualEnrollment,.disabilityTherapy true]
theorem expansion_list (x : SchoolExpense) : newType x ↔ NewExpense x := by
 cases x <;> simp [newType,NewExpense]

structure SchoolDraw where
 date : California.Date
 connectedWithElementaryOrSecondaryEnrollment : Bool
 reason : SchoolExpense
 thisNetCost : Nat
 cashUsedInOtherPlansThisYear : Nat
 deriving Repr, ToJson,FromJson
def annualK (y : Nat) := if y≤2025 then 10000 else 20000
def classroom (ca : Bool) (x : SchoolDraw) : Option Nat :=
 if !x.date.valid || x.date.year<2025 || x.cashUsedInOtherPlansThisYear>annualK x.date.year then none
 else if !ca && x.connectedWithElementaryOrSecondaryEnrollment &&
    (x.reason == .tuition || (newType x.reason && 20250704<x.date.stamp)) then
     some (min x.thisNetCost (annualK x.date.year-x.cashUsedInOtherPlansThisYear))
 else some 0

def AppliesToClass (ca : Bool) (x : SchoolDraw) (v : Nat) : Prop :=
 let cap:=if x.date.year≥2026 then 20000 else 10000
 x.date.valid ∧ 2025≤x.date.year ∧ x.cashUsedInOtherPlansThisYear≤cap ∧
 (if ca=false ∧ x.connectedWithElementaryOrSecondaryEnrollment ∧
   (x.reason=.tuition ∨ (20250705≤x.date.stamp ∧ NewExpense x.reason))
  then v+x.cashUsedInOtherPlansThisYear=min cap (x.cashUsedInOtherPlansThisYear+x.thisNetCost)
  else v=0)
theorem two_changes (ca : Bool) (x : SchoolDraw) (v : Nat) :
 classroom ca x=some v ↔ AppliesToClass ca x v := by
 simp [classroom,AppliesToClass,expansion_list,annualK];grind

def beforeExpansion (x : SchoolDraw) :=
 if x.date.year=2025 ∧ x.date.stamp≤20250704 then classroom false x else none
theorem before_enactment (x : SchoolDraw) (v : Nat) :
 beforeExpansion x=some v ↔ x.date.year=2025 ∧ x.date.stamp≤20250704 ∧ AppliesToClass false x v := by
 simp [beforeExpansion,two_changes];grind

def classAllowance (x : SchoolDraw) : Savings.Expenses :=
 { k12Tuition:=if x.connectedWithElementaryOrSecondaryEnrollment && x.reason == .tuition then x.thisNetCost else 0
   k12OtherNew:=if x.connectedWithElementaryOrSecondaryEnrollment && newType x.reason then x.thisNetCost else 0
   k12UsedOtherPlans:=x.cashUsedInOtherPlansThisYear }
theorem connects_2025 (ca : Bool) (x : SchoolDraw) (d : x.date.valid)
     (y : x.date.year=2025) (k : x.cashUsedInOtherPlansThisYear≤10000) :
 classroom ca x=some (Savings.allowed ca x.date (classAllowance x)) := by
 have h : x.reason=.tuition → newType x.reason=false := by intro e;rw [e];rfl
 cases ca <;> simp [classroom,d,y,annualK,Savings.allowed,classAllowance] <;> grind
def tutor (day : Nat) (family : Bool) : SchoolDraw :=
 ⟨⟨2025,7,day⟩,true,.outsideClasses family true,12000,200⟩
end TaxLaw.ExclusionLaw
