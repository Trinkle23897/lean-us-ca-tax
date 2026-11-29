import TaxLaw.ReversionsAndFuturePowers
namespace TaxLaw.FiduciaryLaw
open Lean
open TrustIncome (Power Exception674 Administration)

/-- Classification of each power must be established; imputation
    including §674(c)'s spouse rule is already reflected in the
    list of trustees. After-born or after-adopted children alone
    do not count as an open power to add beneficiaries. -/
def RestrictedException (q : Power) :=
  q.listedException = .corpusByStandardOrCurrentIncomeShare ∨
  q.listedException = .distributeOrAccumulateForCurrentPerson ∨
  q.listedException = .qualifyingMinorOrDisabled

def ExceptUnderB (q : Power) :=
  q.listedException ≠ .none ∧ (RestrictedException q → ¬q.canAddBeneficiariesBeyondAfterbornException)

def ProtectedTrustees (q : Power) :=
  q.trusteesOnlyPermittedPowers ∧ q.numberOfTrustees>0 ∧ ¬q.grantorOrImputedExercises ∧
  ¬q.canAddBeneficiariesBeyondAfterbornException ∧
  (q.relatedAndSubservient≤q.numberOfTrustees/2 ∨
      (q.onlyIncomeWithAscertainableExternalStandard ∧ ¬q.spouseLivingWithGrantor))

def dispositionPower (q : Power) : Option Bool :=
  if q.relatedAndSubservient ≤ q.numberOfTrustees then some (TrustIncome.enjoyment q) else none

theorem independent_half_or_external_standard (q : Power) (v : Bool) :
    dispositionPower q=some v ↔ q.relatedAndSubservient ≤ q.numberOfTrustees ∧
      (v ↔ q.beneficialEnjoymentControlledWithoutAdverseParty ∧ ¬ExceptUnderB q ∧ ¬ProtectedTrustees q) := by
  have limited : TrustIncome.limited q ↔ ExceptUnderB q := by
    cases e : q.listedException <;> simp [TrustIncome.limited,ExceptUnderB,RestrictedException,e]
  have half : 2*q.relatedAndSubservient ≤ q.numberOfTrustees ↔
      q.relatedAndSubservient ≤ q.numberOfTrustees/2 := by omega
  have panel : TrustIncome.allowedTrustees q ↔ ProtectedTrustees q := by
    simp [TrustIncome.allowedTrustees,ProtectedTrustees,half,and_assoc];grind
  cases v <;> simp [dispositionPower,TrustIncome.enjoyment,←panel,←limited] <;> grind

def AdminGround (q : Administration) :=
   q.underpricedWithoutAdverseConsent ∨
   (q.canBorrowOnInadequateInterestOrSecurity ∧ ¬q.lendingAnyPersonByAnotherTrustee) ∨
   (q.grantorOrSpouseLoanOutstandingAtYearStart ∧ ¬q.adequateInterestAndSecurityIndependentLender) ∨
   (q.nonfiduciaryNoFiduciaryApproval ∧ q.significantVotingOrInvestmentControlOrSubstitution)

theorem actual_loan_and_power_distinct (q : Administration) (v : Bool) :
    some (TrustIncome.managerial q)=some v ↔ (v ↔ AdminGround q) := by
  cases v <;> simp [TrustIncome.managerial,AdminGround] <;> grind

def panelExample (n : Nat) := (TrustIncome.interested 0 n).dispose
def loanExample (borrowed : Bool) : Administration :=
  ⟨false,true,true,borrowed,false,false,false⟩

theorem general_lending_but_unrepaid :
    TrustIncome.managerial (loanExample false)=false ∧
    TrustIncome.managerial (loanExample true)=true := by decide +kernel
end TaxLaw.FiduciaryLaw
