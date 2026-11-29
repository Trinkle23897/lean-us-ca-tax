import TaxLaw.StockholderHousing
namespace TaxLaw.FinancingLaw
open Lean
open PersonalCredit
-- Full year on replacement, no part-year calculation in this adapter.
structure Reissued where
 sameHolderPropertyAndCompleteReplacement : Bool
 oldOutstanding : Nat
 newCertified : Nat
 counterfactualScheduledOld : Certificate
 actualDuringYear : Certificate
 deriving Repr,ToJson,FromJson
def issueAgain (x : Reissued) : Option Nat :=
 if x.sameHolderPropertyAndCompleteReplacement && x.newCertified≤x.oldOutstanding &&
   permitted x.counterfactualScheduledOld && permitted x.actualDuringYear &&
   x.actualDuringYear.rateBps≤x.counterfactualScheduledOld.rateBps then
 some (min (certifiedInterest x.counterfactualScheduledOld) (certifiedInterest x.actualDuringYear)) else none
theorem original_schedule_ceiling (x : Reissued) (v : Nat) :
 issueAgain x=some v ↔ x.sameHolderPropertyAndCompleteReplacement ∧ x.newCertified≤x.oldOutstanding ∧
 permitted x.counterfactualScheduledOld ∧ permitted x.actualDuringYear ∧
 x.actualDuringYear.rateBps≤x.counterfactualScheduledOld.rateBps ∧
 v≤certifiedInterest x.counterfactualScheduledOld ∧ v≤certifiedInterest x.actualDuringYear ∧
 (v=certifiedInterest x.counterfactualScheduledOld ∨ v=certifiedInterest x.actualDuringYear) := by
 simp [issueAgain];grind
def refinanced (rate : Nat) : Reissued :=
 ⟨true,190000,190000,⟨true,2000,10000,6000⟩,⟨true,rate,10000,9000⟩⟩

structure Duties where
 makesCertifiedLoan : Bool
 completeLenderReportFiledAsPrescribed : Bool
 issuesCertificate : Bool
 completeIssuerReportFiledAsPrescribed : Bool
 authorityRevoked : Bool
 secretaryNotifiedAsPrescribed : Bool
 deriving Repr,ToJson,FromJson
def nonperformance (x : Duties) :=
 (x.makesCertifiedLoan && !x.completeLenderReportFiledAsPrescribed,
  x.issuesCertificate && !x.completeIssuerReportFiledAsPrescribed,
  x.authorityRevoked && !x.secretaryNotifiedAsPrescribed)
theorem distinct_reports (x : Duties) (v : Bool × Bool × Bool) :
 some (nonperformance x)=some v ↔
 (v.1 ↔ x.makesCertifiedLoan ∧ ¬x.completeLenderReportFiledAsPrescribed) ∧
 (v.2.1 ↔ x.issuesCertificate ∧ ¬x.completeIssuerReportFiledAsPrescribed) ∧
 (v.2.2 ↔ x.authorityRevoked ∧ ¬x.secretaryNotifiedAsPrescribed) := by
 rcases v with ⟨a,b,c⟩
 simp [nonperformance,ExclusionLaw.sameAnswer a,ExclusionLaw.sameAnswer b,ExclusionLaw.sameAnswer c]

structure Defaults25 where
 materialVerifiedWrittenMisstatementsUnderPerjuryNegligentMccCount : Nat
 suchFraudulentMccCount : Nat
 lenderFailures : Nat
 lenderFailuresExcusedReasonableAndNotWilful : Nat
 issuerFailuresOneReport : Nat
 issuerFailuresExcusedReasonableAndNotWilful : Nat
 deriving Repr,ToJson,FromJson
structure Fines where
 negligent : Nat
 fraudAdditionalToCriminalSanctions : Nat
 lender : Nat
 issuer : Nat
 deriving Repr,DecidableEq,ToJson
def punish6709 (x : Defaults25) : Option Fines :=
 if x.lenderFailuresExcusedReasonableAndNotWilful>x.lenderFailures ||
    x.issuerFailuresExcusedReasonableAndNotWilful>x.issuerFailuresOneReport then none
 else some ⟨1000*x.materialVerifiedWrittenMisstatementsUnderPerjuryNegligentMccCount,
  10000*x.suchFraudulentMccCount,200*(x.lenderFailures-x.lenderFailuresExcusedReasonableAndNotWilful),
  min 2000 (200*(x.issuerFailuresOneReport-x.issuerFailuresExcusedReasonableAndNotWilful))⟩
theorem capped_issuer_uncapped_lender (x : Defaults25) (v : Fines) :
 punish6709 x=some v ↔
 x.issuerFailuresExcusedReasonableAndNotWilful≤x.issuerFailuresOneReport ∧
 v.negligent=1000*x.materialVerifiedWrittenMisstatementsUnderPerjuryNegligentMccCount ∧
 v.fraudAdditionalToCriminalSanctions=10000*x.suchFraudulentMccCount ∧
 v.lender+200*x.lenderFailuresExcusedReasonableAndNotWilful=200*x.lenderFailures ∧
 v.issuer=200*min (x.issuerFailuresOneReport-x.issuerFailuresExcusedReasonableAndNotWilful) 10 := by
 cases v;simp [punish6709];grind
structure Administrative where
 regulationsNecessaryToImplement25 : Bool
 reasonableProcessingFeeToDefrayAdministration : Bool
 servicesToAdministerProgram : Bool
 proposedAccountingAssuresPurpose143g3ToSecretary : Bool
 grossProceedsAcquiredInvestmentForNonGovernmentalPurpose : Bool
 ownerFinancing : Bool
 deriving Repr,ToJson,FromJson
def powers25 (x : Administrative) :=
 (x.regulationsNecessaryToImplement25,
  x.reasonableProcessingFeeToDefrayAdministration,x.servicesToAdministerProgram)
def interpretation143 (x : Administrative) :=
 (x.proposedAccountingAssuresPurpose143g3ToSecretary,
  x.grossProceedsAcquiredInvestmentForNonGovernmentalPurpose,x.ownerFinancing)
theorem prescribed_and_permissive (x : Administrative) (v : Bool × Bool × Bool) :
 some (powers25 x)=some v ↔
 v.1=x.regulationsNecessaryToImplement25 ∧
 v.2.1=x.reasonableProcessingFeeToDefrayAdministration ∧ v.2.2=x.servicesToAdministerProgram := by
 rcases v with ⟨_,_,_⟩;simp [powers25,eq_comm]
theorem simplified_accounts_and_terms (x : Administrative) (v : Bool × Bool × Bool) :
 some (interpretation143 x)=some v ↔
 v.1=x.proposedAccountingAssuresPurpose143g3ToSecretary ∧
 v.2.1=x.grossProceedsAcquiredInvestmentForNonGovernmentalPurpose ∧ v.2.2=x.ownerFinancing := by
 rcases v with ⟨_,_,_⟩;simp [interpretation143,eq_comm]
end TaxLaw.FinancingLaw
