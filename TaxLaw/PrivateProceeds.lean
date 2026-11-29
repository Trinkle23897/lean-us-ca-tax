import TaxLaw.LenderReports
namespace TaxLaw.FinancingLaw
open Lean
open Alt
structure Character where
 government : Bool
 naturalPerson : Bool
 asMemberOfGeneralPublic : Bool
 indirectOrDirectTradeBusiness : Bool
 co2SaleByGovernmentOwnedQualifiedCaptureFacility : Bool
 electedAsSeparateQualified501c3Portion : Bool
 privateUsePropertyOrPaymentSecuresDebt : Bool
 debtServicedFromPrivatePropertyOrLoan : Bool
 privateLoan : Bool
 generalTaxOrAssessmentForSpecificEssentialGovernmentFunction : Bool
 nonpurposeInvestment : Bool
 qualifiedGasContract : Bool
 deriving Repr,ToJson,FromJson
structure PurposeShares where
 governmentUse : Bool
 privateSecurityOrPayment : Bool
 privateLoan : Bool
 deriving DecidableEq,Repr,ToJson
def characterize (x : Character) : Option PurposeShares :=
 if x.electedAsSeparateQualified501c3Portion then none else
 some ⟨x.government || x.asMemberOfGeneralPublic ||
       (x.naturalPerson && !x.indirectOrDirectTradeBusiness) || x.co2SaleByGovernmentOwnedQualifiedCaptureFacility,
       x.privateUsePropertyOrPaymentSecuresDebt || x.debtServicedFromPrivatePropertyOrLoan,
       x.privateLoan && !x.government && !x.generalTaxOrAssessmentForSpecificEssentialGovernmentFunction &&
         !x.nonpurposeInvestment && !x.qualifiedGasContract⟩
theorem private_categories (x : Character) (v : PurposeShares) :
 characterize x=some v ↔ ¬x.electedAsSeparateQualified501c3Portion ∧
 (¬v.governmentUse ↔ ¬x.government ∧ ¬x.asMemberOfGeneralPublic ∧
     (¬x.naturalPerson ∨ x.indirectOrDirectTradeBusiness) ∧ ¬x.co2SaleByGovernmentOwnedQualifiedCaptureFacility) ∧
 (v.privateSecurityOrPayment ↔ x.privateUsePropertyOrPaymentSecuresDebt ∨ x.debtServicedFromPrivatePropertyOrLoan) ∧
 (v.privateLoan ↔ x.privateLoan ∧ ¬(x.government ∨ x.generalTaxOrAssessmentForSpecificEssentialGovernmentFunction ∨
    x.nonpurposeInvestment ∨ x.qualifiedGasContract)) := by
 rcases v with ⟨a,b,c⟩
 simp [characterize,ExclusionLaw.sameAnswer a,ExclusionLaw.sameAnswer b,ExclusionLaw.sameAnswer c];grind
-- Separate-issue election is a legal exclusion, not a missing fact.
def allCategories (x : Character) : Option PurposeShares := characterize x
theorem separate_portion (x : Character) (v : Option PurposeShares) :
 some (allCategories x)=some v ↔
 (v=none ↔ x.electedAsSeparateQualified501c3Portion) ∧
 (∀ s, v=some s → characterize x=some s) := by
 cases v <;> simp [allCategories,characterize] <;> grind

structure PriorIssue where
 sameOutputOrProjectTaxExempt : Bool
 outstanding : Bool
 redeemedWithLaterIssueNetProceeds : Bool
 advance : Bool
 portion : PrivateUse
 deriving Repr,ToJson,FromJson
def earlierExposure (x : PriorIssue) :=
 if x.sameOutputOrProjectTaxExempt && x.outstanding && (x.advance || !x.redeemedWithLaterIssueNetProceeds) &&
   20*x.portion.outputExcludingWater≥x.portion.proceeds then nonqualified x.portion else 0
theorem carry_private_exposure (x : PriorIssue) (v : Nat) :
 some (earlierExposure x)=some v ↔
 if !x.sameOutputOrProjectTaxExempt || !x.outstanding || (!x.advance && x.redeemedWithLaterIssueNetProceeds) ||
   20*x.portion.outputExcludingWater<x.portion.proceeds then v=0 else v=min x.portion.privateUse x.portion.paymentOrSecurity := by
 simp [earlierExposure,nonqualified];grind

def Business (x : PrivateUse) : Prop :=
 (10*x.privateUse>x.proceeds ∧ 10*x.paymentOrSecurity>x.proceeds) ∨
 (20*disparate x>x.proceeds ∧ 20*x.disproportionateSecurity>x.proceeds) ∨
 (20*x.outputExcludingWater≥x.proceeds ∧ nonqualified x>0 ∧
   nonqualified x+x.priorIssueNonqualifiedSameProject>15000000) ∨
 nonqualified x-15000000>x.allocatedExcessVolumeCap
def ExcessLoan (proceeds owed : Nat) : Prop := owed>min (proceeds/20) 5000000
theorem alternative_tests (x : PrivateUse) :
 businessOrLoan x ↔ Business x ∨ ExcessLoan x.proceeds x.privateLoansNotExcepted := by
 simp [businessOrLoan,Business,loanOrOutput,ExcessLoan,nonqualified];omega
def kind141 (x : Bond) :=
 (isPrivate x.uses,privateQualified x,specialOutput x.uses)
theorem both_business_or_loan (x : Bond) (v : Bool × Bool × Bool) :
 some (kind141 x)=some v ↔
 (v.1 ↔ Business x.uses ∨ ExcessLoan x.uses.proceeds x.uses.privateLoansNotExcepted ∨
    ExcessLoan x.uses.proceeds x.uses.purchasesOfNonGovernmentOutputNotExcepted) ∧
 (v.2.1 ↔ v.1 ∧ x.purpose≠.unqualified ∧ x.meets146and147WhichApply) ∧
 (v.2.2 ↔ v.1 ∧ ¬Business x.uses ∧ ¬ExcessLoan x.uses.proceeds x.uses.privateLoansNotExcepted) := by
 have t:=alternative_tests x.uses
 have u:outputAcquisition x.uses ↔ ExcessLoan x.uses.proceeds x.uses.purchasesOfNonGovernmentOutputNotExcepted:=by
   simp [outputAcquisition,loanOrOutput,ExcessLoan];omega
 rcases v with ⟨a,b,c⟩;simp [kind141,isPrivate,privateQualified,specialOutput,ExclusionLaw.sameAnswer a,
   ExclusionLaw.sameAnswer b,ExclusionLaw.sameAnswer c];grind
def businessBond (above : Bool) := {airport 2025 true with uses:=selectExample above}
end TaxLaw.FinancingLaw
