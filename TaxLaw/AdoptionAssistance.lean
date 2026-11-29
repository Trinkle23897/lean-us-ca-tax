import TaxLaw.AdoptionUse
import TaxLaw.EmployeeBenefits
namespace TaxLaw.Norms
open Lean
open PersonalCredit
inductive Plan137 where
  | civilian (program : Fringe.Program) (providesAdoptionHelp : Bool)
  | military1052 | maritimeSuccessorTo541 | none
  deriving Repr,ToJson,FromJson
def supportsAdoption : Plan137 → Bool
  | .civilian p help => help && Fringe.openPlan {p with cashChoice := false}
  | .none => false
  | _ => true
def employeeEligible137 (w : Plan137) (sCorp : Bool) (ownVoteBP ownStockBP : Nat) :=
  supportsAdoption w && !(sCorp && (ownVoteBP > 200 || ownStockBP > 200))
theorem excess_owners (x : Fringe.Program) (helps : Bool) (plan : Plan137) (v s : Nat) :
    (20*x.ownerAndFamilyExpense>x.employerExpense → !supportsAdoption (.civilian x helps)) ∧
    supportsAdoption (.civilian {x with cashChoice := true} helps) =
      supportsAdoption (.civilian {x with cashChoice := false} helps) ∧
    (200 < v ∨ 200 < s → !employeeEligible137 plan true v s) ∧
    employeeEligible137 plan true 200 200 = supportsAdoption plan := by
  simp [employeeEligible137,supportsAdoption,Fringe.openPlan]; grind

theorem program_distinct (x : Benefits)
    (eligible : x.child.jointOrEligibleSeparateAndIdentification)
    (notSpouse : x.child.spousesChild = false) :
    Quoted.interpret (.directive helped) (some true)
      (conveyed (some (specialNeeds x.child)) none) = yesEntry .affirm (specialNeeds x.child) ∧
    (specialNeeds x.child → exclusion137 x =
       if x.exclusiveWrittenPlanMeets127OrArmedProgram then
         adoptionAllowed (17280-x.previouslyCounted137) x.magi137 else 0) := by
  refine ⟨sufficient_effect helped .inCase _ _ (by check_words) rfl (by decide) rfl rfl rfl,?_⟩
  intro h
  have localChild : x.child.domestic := by simp [specialNeeds] at h;grind
  cases p : x.exclusiveWrittenPlanMeets127OrArmedProgram <;>
    simp [exclusion137,h,p,localChild,eligible,notSpouse]

theorem no_foreign_acceleration (x : Benefits)
    (notHere : x.child.domestic = false) (notFinal : x.child.finalYear = none) :
    exclusion137 x = 0 ∧ ∀ c, eligibleSpend x.child c = 0 := by
  simp [exclusion137,eligibleSpend,claimYear,notHere,notFinal]

-- Form 8839, foreign prior-benefits worksheet. Prior receipts
-- already included in income are never taxed again in line 1f.
def priorBenefits (now earlier excluded : Nat) : Int :=
  ((now+earlier-excluded-earlier:Nat):Int) - (excluded-now:Nat)
theorem foreign_prior_period (now prior excluded : Nat) :
    priorBenefits now prior excluded + excluded = now ∧
    (excluded > now → priorBenefits now prior excluded < 0) := by
  unfold priorBenefits; omega
end TaxLaw.Norms
