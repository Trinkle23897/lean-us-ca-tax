import TaxLaw.StateCreditRules
import TaxLaw.DeferredWagesOnBothForms
namespace TaxLaw.StateCreditLaw
open Lean
open RetirementLaw (fromStep unlessError)
open ExpenseLaw

def PostedRent (x : RentingPair) (v : RentedReturns) :=
   ∃ old, Personal.separatePair x.first x.second=.ok old ∧
   Gives .renter (.divide (twoAGIs x old)) (.divide v.creditBeforeLimits) ∧
   v.creditBeforeLimits.1+v.creditBeforeLimits.2≤120 ∧
   Personal.separatePair (rentalInput x.first v.creditBeforeLimits.1)
        (rentalInput x.second v.creditBeforeLimits.2)=.ok (v.first,v.second) ∧
   v.combinedNet=v.first.netTax+v.second.netTax

theorem shares_on_separate_returns (x : RentingPair) (v : RentedReturns)
    (h : rentalPair x=.ok v) : PostedRent x v := by
   unfold rentalPair at h
   obtain ⟨_,step⟩ := unlessError _ _ _ h
   obtain ⟨old,before,after⟩ := fromStep _ _ step
   cases splitUp : twoShares (twoAGIs x old) with
   | none => simp [splitUp] at after
   | some amounts =>
      simp only [splitUp] at after
      obtain ⟨both,filed,done⟩ := fromStep _ _ after
      cases done
      refine ⟨old,before,?_,((exactly_one_credit ..).mp splitUp).2.2.1,filed,rfl⟩
      rw [entered]
      change (twoShares (twoAGIs x old)).map Reply.divide=some (Reply.divide amounts)
      rw [splitUp];rfl

def SalaryEntries (p : CertifiedHire) (s : AnnualBusiness) :=
   ∃ a b, Gives .workOpportunity (.wotc (usHire p)) (.wotc a) ∧
      Gives .homeless (.staff (caHire p)) (.staff b) ∧
      Gives .employment (.staff (caHire p)) (.staff b) ∧
      s.usCredit=(a+50)/100 ∧ s.caCredit=b.1.awarded.earned ∧
      s.usCredit+s.usExpense=grossPayroll p ∧ s.caCredit+s.caExpense=grossPayroll p ∧
      s.kind=.supportedHire

theorem verified_wage_entries (p : CertifiedHire) (s : AnnualBusiness)
    (h : certifiedAmounts p=some s) : SalaryEntries p s := by
   obtain ⟨a,b,_,f,g,rest⟩ := salaries_reconciled p s h
   refine ⟨a,b,?_,?_,?_,rest⟩
   · rw [entered]
     change (jobCredit (usHire p)).map Reply.wotc=some (Reply.wotc a)
     rw [f];rfl
   all_goals
      rw [entered]
      change (paidOnHire (caHire p)).map Reply.staff=some (Reply.staff b)
      rw [g];rfl

def PostedSalary (p : CertifiedHire) (r : BusinessReport) :=
   ∃ s f g pre, SalaryEntries p s ∧ jointOwner p.owner s=.ok r ∧
   BookOnForms (formedBook f r.owner g (soleBook p.owner s)) r.owner ∧ AccountedFor p.owner s pre r

theorem hire_after_income_tax_limits (p : CertifiedHire) (v : BusinessReport)
    (ok : hiringTrade p=.ok v) : PostedSalary p v := by
  cases h : certifiedAmounts p with
  | none => simp [h,hiringTrade] at ok
  | some s =>
    simp only [h,hiringTrade] at ok
    obtain ⟨f,g,pre,_,_,posted,counts⟩ := owner_credit_on_both_forms _ _ _ ok
    exact ⟨s,f,g,pre,verified_wage_entries p s h,ok,posted,counts⟩

def PostedFirm (p : CertifiedHire) (v : Incentives.Applied) :=
   ∃ s, SalaryEntries p s ∧
    Incentives.oneCompany "23629" ((p.owner.profitBeforeExpenses:Int)-s.usExpense)
      ((p.owner.profitBeforeExpenses:Int)-s.caExpense) s.usCredit s.caCredit=.ok v

theorem same_deductions_on_corporate_returns (p : CertifiedHire) (v : Incentives.Applied)
    (ok : hiredCompany p=.ok v) : PostedFirm p v := by
   cases h : certifiedAmounts p with
   | none => simp [h,hiredCompany] at ok
   | some s =>
      simp only [h,hiredCompany] at ok
      split at ok
      · exact ⟨s,verified_wage_entries p s h,ok⟩
      · contradiction
end TaxLaw.StateCreditLaw
