import TaxLaw.ValueAndInsured
namespace TaxLaw.ProtectedLaw
open Lean
open Proceeds
-- Date of issue after applying §863(d) of PL 109-280.
-- Affiliation and pre-issue writings per §101(j)(3),(4).
def EmployerRestricts (h : Holder) (p : Employer) : Prop :=
 p.ownerBusinessOrRelatedIsBeneficiary ∧ p.coveredUSEmployeeAtIssue ∧
   ((h=.federal ∧ 20060818≤p.effectiveIssue.stamp) ∨
    (h≠.federal ∧ 20100102≤p.effectiveIssue.stamp))
def NoticeEffective (p : Employer) : Prop :=
 p.priorWrittenBeneficiaryNotice ∧ p.priorConsentIncludingContinuedCoverage ∧ p.writtenFaceNoticeBeforeIssue
theorem notice_dates (h : Holder) (p : Employer) :
 (applies h p ↔ EmployerRestricts h p) ∧ (signed p ↔ NoticeEffective p) := by
 cases h <;> simp [EmployerRestricts,applies,NoticeEffective,signed] <;> grind
def Ceiling (h : Holder) (p : Employer) (gross a : Nat) : Prop :=
 (¬EmployerRestricts h p ∧ a=gross) ∨
 (EmployerRestricts h p ∧
   ((¬NoticeEffective p ∧ a=min gross p.premiumsPlusOtherPaidByHolder) ∨
    (NoticeEffective p ∧
     if p.employeeWithinPrior12Months ∨ p.directorOrQualifyingHCEWhenIssued ∨ p.highUnder105hUsing35Percent then a=gross
     else a=min gross (p.qualifyingPaymentsOrBuyout+p.premiumsPlusOtherPaidByHolder))))
theorem death_ceiling (h : Holder) (p : Employer) (gross a : Nat) :
 maximum h p gross=a ↔ Ceiling h p gross a := by
 obtain ⟨l,r⟩:=notice_dates h p
 simp [maximum,individualException,Ceiling,← l,← r,or_assoc];grind

def paidOnDeath (h : Holder) (x : Death) := if complete x then some (proceeds h x) else none
theorem all_three_limits (h : Holder) (x : Death) (v : Amount) :
 paidOnDeath h x=some v ↔ complete x ∧
 (v.employerApplies=true ↔ EmployerRestricts h x.owner) ∧
 (v.transferRestriction=true ↔ Restriction h x.transfer) ∧
 Ceiling h x.owner x.lifeProceeds v.employerCeiling ∧
 (if test x then v.excluded=min (if v.transferRestriction then x.transfer.pricePlusPayments else x.lifeProceeds)
     v.employerCeiling else v.excluded=0) ∧
 v.notExcluded+v.excluded=x.lifeProceeds ∧ v.interestIncome=x.interest := by
 have q:=(notice_dates h x.owner).1
 have l:=acquisition_limit h x.transfer v.transferRestriction
 have r:=proceeds_bound x h
 cases v
 simp [paidOnDeath,proceeds,purchaseLimit,← death_ceiling,←q,Nat.min_comm] at *
 grind
-- §101(c) interest takes precedence over installment
-- proration. Agreement value at death uses the option
-- including later exercise and issuer discount basis.
inductive OngoingInsurance
 | interestOnly (interestPaid : Nat)
 | heldByInsurer (contractAgreementValueAndProrationUnderRegsVerified : Bool)
     (principalProratedForPeriod received : Nat)
 deriving Repr,ToJson,FromJson
def installment : OngoingInsurance → Option (Nat × Nat)
 | .interestOnly n => some (0,n)
 | .heldByInsurer false .. => none
 | .heldByInsurer true n p => some (min n p,p-n)
theorem interest_priority (x : OngoingInsurance) (v : Nat × Nat) :
 installment x=some v ↔ match x with
 | .interestOnly n => v.1=0 ∧ v.2=n
 | .heldByInsurer ok n p => ok=true ∧ v.1+v.2=p ∧ v.1≤n ∧ (v.1=n ∨ v.2=0) := by
 cases v
 cases x with
 | interestOnly n => simp [installment];grind
 | heldByInsurer ok n p => cases ok <;> simp [installment]; omega
end TaxLaw.ProtectedLaw
