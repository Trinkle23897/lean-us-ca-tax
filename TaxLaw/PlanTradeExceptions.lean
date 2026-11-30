import TaxLaw.MarketEntries
import TaxLaw.PlanConflict

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

open EmployeePlan (Conduct Conflict)

inductive AdviserLicense where
  | ria | bank | insurer | dealer | affiliate | representative | developer
  deriving Repr, ToJson, FromJson

def adviserProvision : AdviserLicense → Nat
  | .ria => 219 | .bank => 220 | .insurer => 221 | .dealer => 222
  | .affiliate => 223 | .representative => 224 | .developer => 225

inductive AdviceTransaction where
  | advisoryService | decision | compensation
  deriving Repr, BEq, ToJson, FromJson

structure AdviceProtection where
  kind : AdviceTransaction
  qualifiedFiduciary : AdviserLicense
  neutralFees : Bool
  computerOnlyAcceptedTheoriesAllOptionsNoBias : Bool
  independentExpertCertifiedIncludingChanges : Bool
  independentAuthorization : Bool
  auditAndReportUnderApplicableSchedule : Bool
  individualAccountAudit : Bool
  clearInitialDisclosures : Bool
  annualRequestedAndChangedInformationFree : Bool
  participantDirectedReasonableCompensationFairTerms : Bool
  recordYears : Nat
  uncontrollableLoss : Bool
  deriving Repr, ToJson, FromJson

def permittedAdvice (a : AdviceProtection) :=
  (a.neutralFees || (a.computerOnlyAcceptedTheoriesAllOptionsNoBias &&
    a.independentExpertCertifiedIncludingChanges)) && a.independentAuthorization &&
    a.auditAndReportUnderApplicableSchedule && a.clearInitialDisclosures &&
    a.annualRequestedAndChangedInformationFree && a.participantDirectedReasonableCompensationFairTerms &&
    (a.recordYears ≥ 6 || a.uncontrollableLoss)

structure PortabilityProtection where
  providerNotIndividual : Bool
  mandatoryDistributionIRAToActiveEligiblePlan : Bool
  optedOut : Bool
  acknowledgedFiduciary : Bool
  reasonableFeesDisclosedAndPreapproved : Bool
  paidForOwnPlan : Bool
  marketingRestrictedAndEqualOffers : Bool
  completeUnderstandableNotices : Bool
  daysBefore : Nat
  businessDaysAfter : Nat
  monthlyQueryPromptTransferNoDiscretion : Bool
  recordYears : Nat
  daysToProduceRecords : Nat
  annualAuditAndWebsite : Bool
  deriving Repr, ToJson, FromJson

def permittedTransfer (a : PortabilityProtection) :=
  a.providerNotIndividual && a.mandatoryDistributionIRAToActiveEligiblePlan && !a.optedOut &&
    a.acknowledgedFiduciary && a.reasonableFeesDisclosedAndPreapproved && !a.paidForOwnPlan &&
    a.marketingRestrictedAndEqualOffers && a.completeUnderstandableNotices && a.daysBefore ≥ 60 &&
    a.businessDaysAfter ≤ 3 && a.monthlyQueryPromptTransferNoDiscretion && a.recordYears ≥ 6 &&
    a.daysToProduceRecords ≤ 30 && a.annualAuditAndWebsite

structure TradeCorrection where
  securityRatherThanCommodity : Bool
  sponsorAndEmployerAsset : Bool
  knowledgeAtEntry : Bool
  undoneAsPossibleAndLossesMadeGood : Bool
  profitsRestored : Bool
  daysAfterActualOrConstructiveDiscovery : Nat
  deriving Repr, ToJson, FromJson

def promptTradeRemedy (t : TradeCorrection) :=
  !t.sponsorAndEmployerAsset && !t.knowledgeAtEntry && t.undoneAsPossibleAndLossesMadeGood &&
    t.profitsRestored && t.daysAfterActualOrConstructiveDiscovery < 14

inductive ServicePricing where
  | listed | unlistedMarket | goodFaithAppraisal
  deriving Repr, ToJson, FromJson

inductive TradeRelief where
  | participantLoan (equallyAvailable noHighlyPaidPreference specificTerms reasonableInterest secured : Bool)
  | necessaryPlanServices (reasonable : Bool)
  | esopLoan (participantBenefit reasonableInterest qualifyingCollateral : Bool)
  | supervisedDeposit (onlyOwnEmployees authorized reasonableRate : Bool)
  | adequateInsurance (byEmployer whollyOwned : Bool) (premiumBP : Nat)
  | regulatedBankAncillary (safeguards internalLimits : Bool)
  | fairConversion | pooledFund (authorized reasonable : Bool) | nondiscriminatoryBenefit
  | reasonablePay (alreadyFullTime expensesOnly : Bool) | dualService | trustDistribution
  | erisa408e | erisaWithdrawal | pbgcCombination
  | bankIRA (heldAtEnactment fairSingleCashSaleAfterElectionNoCosts : Bool) (daysAfterElection : Nat)
  | adviser (a : AdviceProtection)
  | block (shares value unrelatedAccounts allSponsorInterestBP : Nat) (fairTerms reasonable : Bool)
  | market (domesticSupervisor matchingRules neutralExecution independentIfOwned priceCompensationFair : Bool)
      (daysNotice : Nat)
  | provider (pricing : ServicePricing) (soleLinkNoInvestmentControlOrAdvice fairConsideration : Bool)
  | exchange (foreignSecurityRelated fair noDiscretionOrAdvice : Bool) (deviationBP : Nat)
  | cross (minimumAssets : Nat) (marketCashIndependentPrice feesAuthorizationPoliciesReports : Bool)
  | corrected (t : TradeCorrection) | enrollmentIncentive | portability (p : PortabilityProtection)
  deriving Repr, ToJson, FromJson

def rowInterval (a b : Nat) := List.range' a (b+1-a)
def nonSelfDealing (c : Conduct) := c != .selfDeal && c != .personalConsideration

/-- A proposed exception selects its own statutory findings. A failed
    conjunction defeats this exception only, leaving other grounds available. -/
def relief4975 (event : Conflict) (ownerBar : Bool) (relief : TradeRelief) : List Nat × Bool :=
  let conduct := event.conduct
  let property := conduct == .property
  let service := conduct == .service
  let loan := conduct == .loan
  let ordinary := nonSelfDealing conduct
  let test (ps : List Nat) (qualified : Bool) := (ps, !ownerBar && qualified)
  match relief with
  | .participantLoan a b c d e => test (rowInterval 20 25) (loan && a && b && c && d && e)
  | .necessaryPlanServices reasonable => test [26] (service && reasonable)
  | .esopLoan a b c => test [27,28,29] (loan && a && b && c)
  | .supervisedDeposit onlyOwn authorized rate =>
    test ([30] ++ (if onlyOwn then [31] else []) ++ (if authorized then [32] else []))
      (rate && (onlyOwn || authorized))
  | .adequateInsurance employer subsidiary premium =>
    test [33,if employer then 34 else 35] (employer || (subsidiary && premium ≤ 500))
  | .regulatedBankAncillary safe limits => test (rowInterval 36 40) (safe && limits)
  | .fairConversion => test [41] property
  | .pooledFund authorized reasonable => test (rowInterval 42 45) (property && authorized && reasonable)
  | .nondiscriminatoryBenefit => ([46],true)
  | .reasonablePay employed expenses => test [47] (service && (!employed || expenses))
  | .dualService => test [48] true
  | .trustDistribution => ([49],true)
  | .erisa408e => test [50] true
  | .erisaWithdrawal => test [51] ordinary
  | .pbgcCombination => test [52] ordinary
  | .bankIRA historical sale days => test (rowInterval 53 59) (property && historical && sale && days ≤ 120)
  | .adviser a =>
    let action := match a.kind with | .advisoryService => 62 | .decision => 63 | .compensation => 64
    let mode := if a.neutralFees then [171] else [172] ++ rowInterval 174 187
    let audit := if a.individualAccountAudit then [192] else [189,190,191,193]
    let adviser := adviserProvision a.qualifiedFiduciary
    let relationship := if adviser == 223 then [226] else if adviser == 224 then [227] else []
    test ([60,61,action,65,168,169,170,173,188,adviser] ++ mode ++ audit ++
      rowInterval 194 218 ++ relationship) (permittedAdvice a)
  | .block shares v accounts portion fair reasonable =>
    test (rowInterval 66 70 ++ [228]) (property && !event.fiduciary && (shares ≥ 10000 || v ≥ 200000) &&
      accounts ≥ 2 && portion ≤ 1000 && fair && reasonable)
  | .market us matching neutral approved fair days =>
    test [71,72,if us then 73 else 74,75,if matching then 76 else 77,78,79,80]
      (property && (matching || neutral) && approved && fair && days ≥ 30)
  | .provider pricing conflictFree fair =>
    let basis := match pricing with
      | .listed => [230,231] | .unlistedMarket => [230,232] | .goodFaithAppraisal => [233]
    test ([81,229] ++ basis) ((property || loan || conduct == .planAssetUse) && conflictFree && fair)
  | .exchange related fair independent dev =>
    test (rowInterval 82 86) (related && fair && independent && dev ≤ 300)
  | .cross assets independent checks =>
    test (rowInterval 87 97) (property && independent && checks && assets ≥ 100000000)
  | .corrected t =>
    test ([98,234,235,236,237,238,if t.securityRatherThanCommodity then 239 else 240,241,242,243])
      (ordinary && promptTradeRemedy t)
  | .enrollmentIncentive => test [99] true
  | .portability p => test ([100] ++ rowInterval 244 277) (permittedTransfer p)

theorem discovery_counts_first_day :
    promptTradeRemedy ⟨true,false,false,true,true,13⟩ = true ∧
    promptTradeRemedy ⟨true,false,false,true,true,14⟩ = false ∧
    promptTradeRemedy ⟨true,true,false,true,true,0⟩ = false := by decide +kernel
end TaxLaw.BusinessCreditsLaw
