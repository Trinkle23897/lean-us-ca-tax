import TaxLaw.PlacementYear
namespace TaxLaw.ExclusionLaw
open Lean
open PersonalCredit
deriving instance Repr, ToJson, FromJson for Benefits
def agencyPayment (x : Adoption × Cost) :=
 if x.1.spousesChild || !x.1.jointOrEligibleSeparateAndIdentification ||
    x.2.reimbursedOrFunded>x.2.amount then none else some (eligibleSpend x.1 x.2)
theorem eligible_portion (x : Adoption × Cost) (v : Nat) :
 agencyPayment x=some v ↔ x.1.spousesChild=false ∧ x.1.jointOrEligibleSeparateAndIdentification ∧
 x.2.reimbursedOrFunded≤x.2.amount ∧
 (if x.2.eligibleAgeOrDisabledAtExpense ∧ x.2.reasonableNecessaryLawfulAdoptionNotSurrogate ∧
    ¬x.2.otherFederalCreditOrDeduction ∧
    deductibleAdoption ⟨x.1.domestic,x.2.year,x.1.finalYear⟩=some 2025 then
    v+x.2.reimbursedOrFunded=x.2.amount else v=0) := by
 simp [agencyPayment,deductibleAdoption,eligibleSpend,atOwnCost];grind

def creditPerChild (x : Nat × Adoption) := adoption23 x.1 x.2
def ExpenseCeiling (x : Adoption) (v : Nat) : Prop :=
 if x.spousesChild ∨ ¬x.jointOrEligibleSeparateAndIdentification then v=0
 else if specialNeeds x then v=17280-x.usedExpensesPreviousYears
 else v=min (x.costs.map (eligibleSpend x)).sum (17280-x.usedExpensesPreviousYears)
theorem considered_cost (x : Adoption) (v : Nat) :
 qualifiedExpense x=v ↔ ExpenseCeiling x v := by
 simp [qualifiedExpense,ExpenseCeiling,Nat.min_comm];grind

def AllowedAdoption (n magi : Nat) :=
 n-(n*min (magi-259190) 40000+20000)/40000
theorem refundable_limit (x : Nat × Adoption) (v : FederalChild) :
 some (creditPerChild x)=some v ↔ ExpenseCeiling x.2 v.considered ∧
 v.allowed=AllowedAdoption v.considered x.1 ∧
 v.refundable=min 5000 v.allowed ∧ v.refundable+v.nonrefundable=v.allowed := by
 cases v
 simp [creditPerChild,adoption23,←considered_cost,adoptionAllowed,AllowedAdoption,Nat.min_comm];grind

def eligibleWages (x : Benefits) :=
 let allowed:=exclusion137 x
 (allowed,(x.reportedOnW2T:Int)-allowed)
theorem reported_benefits (x : Benefits) (v : Nat × Int) :
 some (eligibleWages x)=some v ↔
 v.2+v.1=x.reportedOnW2T ∧
 (if x.child.jointOrEligibleSeparateAndIdentification ∧ x.exclusiveWrittenPlanMeets127OrArmedProgram ∧
   ¬x.child.spousesChild ∧ (x.child.domestic ∨ x.child.finalYear.any (·≤2025)) then
  v.1=AllowedAdoption (if specialNeeds x.child then 17280-x.previouslyCounted137
           else min x.qualifiedForYear (17280-x.previouslyCounted137)) x.magi137
 else v.1=0) := by
 cases v
 simp [eligibleWages,exclusion137,AllowedAdoption,adoptionAllowed,Nat.min_comm];grind

def qualifiesPlacement (x : Norms.Placement) := Norms.eligible137 x
def AdoptionPlan : Norms.Plan137 → Prop
 | .none => False
 | .military1052 | .maritimeSuccessorTo541 => True
 | .civilian s helps => helps ∧ s.separateWrittenEmployeePlan ∧
   s.eligibleClassNondiscriminatory ∧ 20*s.ownerAndFamilyExpense≤s.employerExpense ∧ s.notified
theorem allowed_employer (x : Norms.Placement) (v : Bool) :
 some (qualifiesPlacement x)=some v ↔ (v=true ↔ AdoptionPlan x.employerProgram ∧
                                     (x.sEmployer → x.voteBP≤200 ∧ x.stockBP≤200)) := by
 cases h:x.employerProgram <;>
  simp [qualifiesPlacement,Norms.eligible137,Norms.employeeEligible137,Norms.supportsAdoption,
    AdoptionPlan,h,sameAnswer v,Fringe.openPlan] <;> grind

def placedChild (special : Bool) := Norms.singleAttempt (if special then Norms.deemedExample true else Norms.employerExample 95000)
def placedWages (plan : Bool) := Norms.worksheet137 (Norms.deemedExample plan)
def splitFunding : Adoption × Cost :=
 (Norms.singleAttempt (Norms.employerExample 96000),⟨2025,13400,4900,true,true,false,.directTravel⟩)
end TaxLaw.ExclusionLaw
