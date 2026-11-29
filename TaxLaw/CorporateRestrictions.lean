import TaxLaw.InventoryReturn

namespace TaxLaw.Overhead
open SourceReading Lean

structure Organization where
  memberServicesPrimaryAndTaxable : Bool
  subjectToSubchapterHOrL : Bool
  special456BeforeOctober91969OrAffiliate : Bool
  fullYearExchangeOrMarket : Bool
  primaryNewsGatheringAndDistributionToMembers : Bool
  memberIncome : Nat
  memberCosts : Nat
  previouslyDeferred : Nat

def capped (x : Organization) := x.memberServicesPrimaryAndTaxable &&
  !(x.subjectToSubchapterHOrL || x.special456BeforeOctober91969OrAffiliate ||
    x.fullYearExchangeOrMarket || x.primaryNewsGatheringAndDistributionToMembers)
def organization (x : Organization) :=
  let total := x.memberCosts+x.previouslyDeferred
  (min x.memberIncome total,total-x.memberIncome,"denySections243And245")
def members : Article "US:277" := ⟨direct capped organization⟩

structure PoliticalExpense where
  conventionProgramAdOrIdentifiedInaugural : Bool
  otherPublicationOrDinnerOrProgram : Bool
  proceedsInureOrIntendedForParty : Bool
  mayFurtherCandidacyAndOutsideOrdinaryTrade : Bool
  paid : Nat

def electionExpense : Article "US:276" := ⟨direct (fun y =>
  y.conventionProgramAdOrIdentifiedInaugural || (y.otherPublicationOrDinnerOrProgram &&
    (y.proceedsInureOrIntendedForParty || y.mayFurtherCandidacyAndOutsideOrdinaryTrade)))
  PoliticalExpense.paid⟩

structure LinkedPair where
  domesticAndForeignCorporation : Bool
  mustTransferTogetherByTerms : Bool
  stapledValueBPFirst : Nat
  stapledValueBPSecond : Nat
  maximumOfUSVoteAndValueBPAcrossTwo : Nat
  foreignOwnershipEstablishedToSecretary : Bool

def joined (x : LinkedPair) := x.mustTransferTogetherByTerms &&
  x.stapledValueBPFirst > 5000 && x.stapledValueBPSecond > 5000
def deemUS (x : LinkedPair) := joined x && x.domesticAndForeignCorporation &&
  !(x.foreignOwnershipEstablishedToSecretary && x.maximumOfUSVoteAndValueBPAcrossTwo < 5000)

theorem exactly_half (x : LinkedPair) (a : x.stapledValueBPFirst = 5000) :
    deemUS x = false := by simp [deemUS,joined,a]

def stapled : Article "US:269B" := ⟨direct joined (fun x =>
  (deemUS x,"aggregateForSubchapterMAndApply1563StapledAttribution"))⟩

structure Related where
  interestOrRoyaltiesToRelatedParty : Bool
  hybridTransactionOrByOrToHybridEntity : Bool
  foreignDeductionOrNoninclusion : Nat
  partIncludedByUSShareholder951a : Nat

def denyHybrid (x : Related) := if x.interestOrRoyaltiesToRelatedParty &&
    x.hybridTransactionOrByOrToHybridEntity then x.foreignDeductionOrNoninclusion-x.partIncludedByUSShareholder951a
  else 0
def hybrid : Article "US:267A" := ⟨direct (fun _ => true) denyHybrid⟩
def mismatch : Article "CA:24428" := ⟨hybrid.rule⟩

structure AcquisitionDebt where
  stockOrTwoThirdsBusinessAssets : Bool
  subordinated : Bool
  convertibleOrHasOption : Bool
  nonrecognitionControlExceptionOrForeignException : Bool
  deemedOrContinuingAfterRetest : Bool
  debt : Nat
  equity : Int
  projectedEarnings : Int
  annualInterest : Nat
  corporateAcquisitionInterest : Nat
  otherSpecifiedAcquisitionInterest : Nat

def remains (x : AcquisitionDebt) := x.deemedOrContinuingAfterRetest ||
  (x.stockOrTwoThirdsBusinessAssets && x.subordinated && x.convertibleOrHasOption &&
    !x.nonrecognitionControlExceptionOrForeignException &&
    ((x.debt:Int) > 2*x.equity || x.projectedEarnings ≤ 3*(x.annualInterest:Int)))

def excessInterest (x : AcquisitionDebt) :=
  if remains x then x.corporateAcquisitionInterest-(5000000-x.otherSpecifiedAcquisitionInterest) else 0

theorem combined_ceiling (x : AcquisitionDebt) (i : remains x = true)
    (all : x.otherSpecifiedAcquisitionInterest ≥ 5000000) :
    excessInterest x = x.corporateAcquisitionInterest := by simp only [excessInterest,i,↓reduceIte]; omega

def acquire : Article "US:279" := ⟨direct remains excessInterest⟩
def acquireCA : Article "CA:24438" := ⟨acquire.rule⟩

structure PersonalService where
  effective444ElectionForPSC : Bool
  paidDuringDeferral : Nat
  currentDeferralATI : Nat
  allYearIncludingCarry : Nat
  monthsDeferral : Nat
  monthsYear : Nat
  precedingDeferralMonths : Nat
  precedingMonths : Nat
  precedingPaid : Nat
  aggregatePrior3ATI : Nat
  aggregatePrior3Payments : Nat

def meetsMinimum (p : PersonalService) :=
  p.paidDuringDeferral * p.precedingMonths ≥ p.precedingPaid * p.precedingDeferralMonths ||
  p.paidDuringDeferral * 100 ≥ 95*p.currentDeferralATI ||
  p.paidDuringDeferral * p.aggregatePrior3ATI ≥ p.aggregatePrior3Payments*p.currentDeferralATI

def annualCeiling (p : PersonalService) := if meetsMinimum p then p.allYearIncludingCarry
  else min p.allYearIncludingCarry (DRD.ratio p.monthsYear p.monthsDeferral p.paidDuringDeferral)

theorem met (p : PersonalService) (ok : p.paidDuringDeferral*100 ≥ 95*p.currentDeferralATI) :
    annualCeiling p = p.allYearIncludingCarry := by simp [annualCeiling,meetsMinimum,ok]

def wages : Article "US:280H" :=
  ⟨direct (fun p => p.effective444ElectionForPSC && p.monthsDeferral > 0 &&
    p.monthsDeferral ≤ p.monthsYear && p.precedingMonths > 0 && p.aggregatePrior3ATI > 0)
    (fun p => (annualCeiling p,p.allYearIncludingCarry-annualCeiling p,"noNOLCarrybackToOrFrom"))⟩
def wagesCA : Article "CA:24442.5" := ⟨wages.rule⟩

end TaxLaw.Overhead
