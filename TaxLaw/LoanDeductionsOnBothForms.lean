import TaxLaw.ScopedExpenseCertificates
import TaxLaw.DeferredWagesOnBothForms
namespace TaxLaw.AnnualTaxLaw
open Lean
open RetirementLaw (unlessError fromStep)
def interestInputs (x : Adjustment.Adjustments) (y : Adjustment.Effect) : LoansThisYear :=
  let h := x.base.base.household
  ⟨h.filing,h.canBeClaimedAsDependent,y.magi221,x.loans⟩

def returnWithLoans (x : Adjustment.Adjustments) (y : Adjustment.Effect) : Personal.Input :=
  let b := x.base
  let h := b.base.household
  let spousePaid := (x.spouse.map Adjustment.paid).getD 0
  let updated := {h with
    iraContributions := y.iraDeducted, studentLoanInterest := Adjustment.annualInterest x.loans,
    retirementContributions := h.retirementContributions + Adjustment.paid x.head + spousePaid}
  {b with base := {b.base with household := updated},
          credits := {b.credits with spouseSavings := b.credits.spouseSavings+spousePaid}}

def PostedInterest (x : Adjustment.Adjustments) (y : Adjustment.Effect) :=
   Gives .student (.total x.loans) (.total (Adjustment.annualInterest x.loans)) ∧
   Gives .studentCA (.total x.loans) (.total (Adjustment.annualInterest x.loans)) ∧
   Gives .student (.phased (interestInputs x y)) (.phased y.loanDeducted) ∧
   y.magi221=y.magi219-y.iraDeducted ∧ y.owner.federal.line.agi=y.magi221-y.loanDeducted ∧
   Personal.calculate (returnWithLoans x y)=.ok y.owner

theorem student_interest_on_return (x : Adjustment.Adjustments) (y : Adjustment.Effect)
    (ok : Adjustment.calculate x=.ok y) : PostedInterest x y := by
  unfold Adjustment.calculate at ok
  obtain ⟨_,step⟩ := unlessError _ _ _ ok
  obtain ⟨start,_,next⟩ := fromStep _ _ step
  obtain ⟨_,post⟩ := unlessError _ _ _ next
  split at post
  · split at post <;> try contradiction
    obtain ⟨_,post⟩ := unlessError _ _ _ post
    obtain ⟨out,both,review⟩ := fromStep _ _ post
    obtain ⟨h,r⟩ := unlessError _ _ _ review
    have eq := Except.ok.inj r
    subst y
    exact ⟨rfl,rfl,rfl,rfl,by simpa using h,both⟩
  · obtain ⟨out,both,review⟩ := fromStep _ _ post
    obtain ⟨h,r⟩ := unlessError _ _ _ review
    have eq := Except.ok.inj r
    subst y
    exact ⟨rfl,rfl,rfl,rfl,by simpa using h,both⟩
end TaxLaw.AnnualTaxLaw
