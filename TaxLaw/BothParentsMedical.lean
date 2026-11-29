import TaxLaw.TwoSchoolCredits
namespace TaxLaw.ParentLaw
open Lean
open OrdinaryBase
-- Rev. Proc. 2008-48 §§3-4. Additional *sufficient* treatment
-- whether or not Form 8332 was signed. Underlying qualification
-- as a child or relative of one parent is a separate condition.
-- Outside this route calculate ordinary dependency independently.
structure EitherParent where
  parents : TwoParents
  qualifiesForAtLeastOneUnder152cOrD : Bool
  deriving Repr,ToJson,FromJson
def bothByProcedure (x : EitherParent) : Option Bool :=
  if x.parents.multipleSupportInstead || x.parents.daysEitherHadLegalCustody > 365 then none
  else some (bothMedical213 x.parents && x.qualifiesForAtLeastOneUnder152cOrD)
theorem additional_family_treatment (x : EitherParent) (b : Bool) :
  bothByProcedure x = some b ↔ ¬x.parents.multipleSupportInstead ∧
    x.parents.daysEitherHadLegalCustody ≤ 365 ∧
     (b = true ↔ CustodyAndSupport x.parents ∧ x.qualifiesForAtLeastOneUnder152cOrD) := by
   have f : bothMedical213 x.parents ↔ CustodyAndSupport x.parents := common_requirements _
   simp [bothByProcedure];grind
def forBoth (c : Calendar) : EitherParent :=
  ⟨(transferInput c).parents,((dependency152 (principal c (livesWithFirst c))).map Prod.fst).getD false⟩
theorem health_after_decree (c : Calendar) (verified : proven c) :
   bothByProcedure (forBoth c) =
     some (decide (c.first.childSupport+c.second.childSupport > c.unrelatedSupport)) := by
  simp only [forBoth,child_before_release c _ verified,(nights_resolve c _).mpr rfl,
    Option.map_some,Option.getD_some]
  apply (additional_family_treatment _ _).mpr
  simp [transferInput,CustodyAndSupport,forChild,attributedSupport]
  cases g : livesWithFirst c <;> simp [adult] <;> omega

-- §105(b) exclusion only. Restrict to reimbursements for verified
-- §213(d) medical care out of §105(a) benefits after other limits.
structure MedicalRefund where
  selfOrSpouseOrModified152Dependent : Bool
  child152f1Age : Option Nat
  qualifyingReimbursements : Nat
  attributableToAllowedPrior213 : Nat
  deriving Repr,ToJson,FromJson
def reimbursement (x : MedicalRefund) :=
  if x.attributableToAllowedPrior213 > x.qualifyingReimbursements then none
  else some (if x.selfOrSpouseOrModified152Dependent || x.child152f1Age.any (· < 27)
             then x.qualifyingReimbursements-x.attributableToAllowedPrior213 else 0)
theorem prior_deduction (x : MedicalRefund) (n : Nat) :
   reimbursement x = some n ↔ x.attributableToAllowedPrior213 ≤ x.qualifyingReimbursements ∧
     (if x.selfOrSpouseOrModified152Dependent || x.child152f1Age.any (· ≤ 26)
         then n+x.attributableToAllowedPrior213 = x.qualifyingReimbursements else n = 0) := by
   cases u : x.child152f1Age <;> simp [reimbursement,u] <;> grind

structure MedicalFloor where
  nonnegativeAGI : Nat
  qualifiedPaidInYear : Nat
  compensated : Nat
  deriving Repr,ToJson,FromJson
-- Hundredths of cents avoided by reporting 1/40 dollars first.
def scheduleA (x : MedicalFloor) :=
   if x.compensated > x.qualifiedPaidInYear then none else
     let net := x.qualifiedPaidInYear-x.compensated
     some (40*net-3*x.nonnegativeAGI,net-(3*x.nonnegativeAGI+20)/40)
theorem excess_only (x : MedicalFloor) (z : Nat × Nat) :
  scheduleA x = some z ↔ x.compensated ≤ x.qualifiedPaidInYear ∧
    z.1+min (3*x.nonnegativeAGI) (40*(x.qualifiedPaidInYear-x.compensated)) =
       40*(x.qualifiedPaidInYear-x.compensated) ∧
    z.2 = (z.1+19)/40 := by
  cases z; simp [scheduleA];omega
structure FringeUse where
  spouse : Bool
  child152f1 : Bool
  dependent : Bool
  bothParentsDeceased : Bool
  age : Nat
  deriving Repr,ToJson,FromJson
def employeeUse (x : FringeUse) :=
  x.spouse || (x.child152f1 && (x.dependent || (x.bothParentsDeceased && x.age < 25)))
theorem service_or_discount (x : FringeUse) (b : Bool) :
  some (employeeUse x) = some b ↔ (b = true ↔ x.spouse ∨
     (x.child152f1 ∧ x.dependent) ∨ (x.child152f1 ∧ x.bothParentsDeceased ∧ x.age ≤ 24)) := by
  simp [employeeUse];grind
end TaxLaw.ParentLaw
