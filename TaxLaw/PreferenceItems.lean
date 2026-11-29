import TaxLaw.CorporateRestrictions
import TaxLaw.ResearchCosts

namespace TaxLaw.Overhead
open SourceReading

structure Policy where
  acquired : Nat
  beneficiaryDirectOrIndirect : Bool
  annuity72s5Or72u : Bool
  premium : Nat
  annuity : Bool
  substantiallyPaidInFirst4OrLargePostMarch1954Deposit : Bool
  systematicCashValueBorrowing : Bool
  unfinancedYearsAmongFirst7 : Nat
  allSuchAnnualAmounts : Nat
  unexpectedFinancialSetbackOrTradeDebt : Bool
  purchaseOrCarryInterest : Nat
  policyItselfCoversIndividualAndInterestWithRespectToIt : Bool
  isEligibleOfficerOr20PctOwner : Bool
  keyCount : Nat
  officersAndEmployees : Nat
  /-- This amount takes the published interest limit into account. -/
  cappedInterestOnFirst50000PerPerson : Nat

def premiumLoss (x : Policy) :=
  if x.beneficiaryDirectOrIndirect && !x.annuity72s5Or72u then x.premium else 0
def singlePremium (x : Policy) :=
  x.substantiallyPaidInFirst4OrLargePostMarch1954Deposit && (!x.annuity || x.acquired > 19540301)
def fourOfSeven (x : Policy) := x.unfinancedYearsAmongFirst7 ≥ 4 ||
  x.allSuchAnnualAmounts ≤ 100 || x.unexpectedFinancialSetbackOrTradeDebt

def keyLimit (n : Nat) := max 5 (min 20 (n/20))
def exceptionAmount (p : Policy) :=
  if p.isEligibleOfficerOr20PctOwner && p.keyCount ≤ keyLimit p.officersAndEmployees then
    p.cappedInterestOnFirst50000PerPerson else 0
def policyLoss (x : Policy) :=
  if singlePremium x || (x.acquired > 19630806 && x.systematicCashValueBorrowing && !fourOfSeven x)
  then x.purchaseOrCarryInterest
  else if x.acquired > 19860620 && x.policyItselfCoversIndividualAndInterestWithRespectToIt
  then x.purchaseOrCarryInterest-exceptionAmount x else 0

theorem single_blocks (x : Policy) (p : singlePremium x = true) :
    policyLoss x = x.purchaseOrCarryInterest := by simp [policyLoss,p]

inductive LifeCosts where
  | purchase (p : Policy)
  | otherDebt (allocableExpense eligibleUnborrowedCashValues totalAverageAssets : Nat)
def inside : Article "US:264" := ⟨direct (fun y : LifeCosts => match y with
  | .otherDebt _ v a => v ≤ a && a > 0 | _ => true)
  (fun y => match y with
    | .purchase p => (premiumLoss p,policyLoss p)
    | .otherDebt expense values all => (0,DRD.ratio values all expense))⟩

structure Railroad where
  domesticNotAffiliateOrCommonParent : Bool
  allOwnersCoveredCarriersAlignedTaxYears : Bool
  primaryTerminalAndSwitchingAndSubstantialShareholderService : Bool
  unanimousAgreementBeforeYear : Bool
  relatedTerminalIncomeUsedToOffsetOrAvoidCharge : Nat
  incomeUntilItCreatesOrIncreasesNOL : Nat

def creditForServices (x : Railroad) :=
  min x.relatedTerminalIncomeUsedToOffsetOrAvoidCharge x.incomeUntilItCreatesOrIncreasesNOL

def terminal : Article "US:281" :=
  ⟨direct (fun x : Railroad => x.domesticNotAffiliateOrCommonParent &&
    x.allOwnersCoveredCarriersAlignedTaxYears && x.primaryTerminalAndSwitchingAndSubstantialShareholderService &&
    x.unanimousAgreementBeforeYear)
    (fun x => (creditForServices x,"keepRailroadDeductionsShareholdersNoReceiptOrPaymentForThisAmount"))⟩

theorem no_new_rail_loss (x : Railroad) :
    creditForServices x ≤ x.incomeUntilItCreatesOrIncreasesNOL := Nat.min_le_right _ _

inductive Preference where
  | section1250 (as1245 ordinary1250 eligibleReitReduction : Nat)
  | ironOrCoal (percentageDepletion basisBeforeDepletion : Nat)
  | financialOrPollution (affectedDeductionOrBasis : Nat)
  | miningOrIntegratedOil (eligibleAmount elapsedFromMonthPaid : Nat)

inductive PreferenceResult where
  | recognizeMoreOrdinary (n : Nat)
  | reduceDeductionOrAmortizableAmount (n : Nat)
  | deferAndAllowCumulative (defer recognized : Nat)

def corporatePreference : Preference → PreferenceResult
  | .section1250 alt actual reit => .recognizeMoreOrdinary (DRD.ratio 1 5 (alt-actual-reit))
  | .ironOrCoal a b => .reduceDeductionOrAmortizableAmount (DRD.ratio 1 5 (a-b))
  | .financialOrPollution a => .reduceDeductionOrAmortizableAmount (DRD.ratio 1 5 a)
  | .miningOrIntegratedOil basis n =>
    let defer := DRD.ratio 3 10 basis
    .deferAndAllowCumulative defer (Research.recognized defer 60 n)

def preference : Article "US:291" := ⟨direct (fun _ => true) corporatePreference⟩
def preferenceCA : Article "CA:24449" := ⟨preference.rule⟩ -- substitute §24423 before applying the rate

end TaxLaw.Overhead
