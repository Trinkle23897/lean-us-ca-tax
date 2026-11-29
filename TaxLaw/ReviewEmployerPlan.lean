import TaxLaw.BothParentsMedical
import TaxLaw.CareProof
namespace TaxLaw.ParentLaw
open Lean
open JointCondition
structure EmployerCase where
  plan : Program
  employeeIndex : Nat
  deriving Repr,ToJson,FromJson
def employerDecision (x : EmployerCase) : Option Bool :=
 x.plan.employees[x.employeeIndex]?.bind fun e =>
     if reviewProgram x.plan e then none else some (qualifies x.plan e)
def averageTest (p : Program) :=
 p.noticeAndTermsToEligible ∧ p.writtenAnnualAmountsFurnishedByJanuary31OrAdjustedDeadline ∧
 p.contributionsNotDiscriminatoryApartFromUse ∧ p.secretaryApprovedClassificationIgnoringExcludedEmployeesAndUse ∧
 100*(concentration p).1 ≤ 25*(concentration p).2 ∧ 55*(comparison p).2 ≤ 100*(comparison p).1
theorem who_loses_assistance (x : EmployerCase) (v : Bool) :
 employerDecision x = some v ↔
    ∃ e, x.plan.employees[x.employeeIndex]? = some e ∧ ¬reviewProgram x.plan e ∧
     (v = true ↔ x.plan.separateWrittenEmployerExclusiveServicePlan ∧
        (highly x.plan e → averageTest x.plan)) := by
  cases v <;> cases h : x.plan.employees[x.employeeIndex]? <;>
    simp [employerDecision,qualifies,averageTest,h] <;> grind
structure ServiceAt where
   person : Recipient
   invoice : Service
   deriving Repr,ToJson,FromJson
def during25 (x : ServiceAt) :=
   x.person.born.valid && x.invoice.onDate.valid && x.invoice.onDate.year == 2025 &&
   x.invoice.regularHoursClientInHomeEachDay ≤ 24 &&
   x.person.caSpecialChild152f1.all (fun p => p.supportFromBoth ≤ p.totalSupport)
def allowableInvoice (ca : Bool) (x : ServiceAt) :=
  if during25 x then some (paidOnReturn ca x.person x.invoice) else none
theorem accept_invoice (ca : Bool) (x : ServiceAt) (n : Nat) :
  allowableInvoice ca x = some n ↔ during25 x ∧
    ((x.person.properTINOnCareReturn ∧ careTest ca (bill ca x.person x.invoice) ∧ n = x.invoice.paid) ∨
     ((¬x.person.properTINOnCareReturn ∨ ¬careTest ca (bill ca x.person x.invoice)) ∧ n = 0)) := by
   have h := (qualified_at_service ca (bill ca x.person x.invoice) _).mp rfl
   simp [allowableInvoice,paidOnReturn]
   grind
def additionalSupport (x : Parents) :=
    if x.supportFromBoth > x.totalSupport then none else some (assignedSupport x)
theorem attribution_ca (x : Parents) (b : Bool) :
    additionalSupport x = some b ↔ x.supportFromBoth ≤ x.totalSupport ∧
     (b = true ↔ x.neverMarriedEachOther ∧ x.apartFinalSixMonths ∧
     x.totalSupport < 2*x.supportFromBoth ∧ x.jointOrEitherCustodyOverHalfYear ∧ x.taxpayerHasLongerCustody) := by
  have t := (state_custody x).1
  simp [additionalSupport];grind
def dayOfService (birthday : Bool) : ServiceAt :=
  ⟨sampleChild,supplier (if birthday then ⟨2025,6,1⟩ else ⟨2025,5,31⟩)⟩
def lowPaid (amount index : Nat) : EmployerCase :=
  ⟨⟨true,true,true,true,true,false,false,false,false,
    [planEarnings true 5000,planEarnings false amount],true⟩,index⟩
end TaxLaw.ParentLaw
