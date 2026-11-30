import TaxLaw.LimitsOnFundingAccounts

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
structure InvestmentLossRelief where
  covidElection : Bool
  specialAssistanceGranted : Bool
  timelyEligibleLoss : Bool
  certifiedSolvent : Bool
  splitLoss : Bool
  changeAssetMethod : Bool
  lossYear : Nat
  firstRecognized : Nat
  deriving Repr, ToJson, FromJson

def recognizedSpecialLoss (p : InvestmentLossRelief) :=
  p.timelyEligibleLoss && p.certifiedSolvent && (p.splitLoss || p.changeAssetMethod) &&
    !(p.covidElection && p.specialAssistanceGranted) && p.lossYear ≤ p.firstRecognized &&
    p.firstRecognized < p.lossYear+30

def separateExperienceBase (p : InvestmentLossRelief) :=
  recognizedSpecialLoss p && (p.covidElection || (p.changeAssetMethod && p.splitLoss))

structure BargainedFundingCosts where
  ledger : StandardLedger
  receivedWithdrawal : Nat
  payments4222and4223 : Nat
  nonlifeIncreaseYears : Option Nat
  special : Option InvestmentLossRelief
  yearsSoughtWithNoticeAndCertificate : Option Nat
  discretionaryApproved : Nat
  fourYearWeightedTreasuryBP : Nat
  treasurySpecialMinimum : Option Nat
  adoptedBP : Nat
  deriving Repr, ToJson, FromJson

def multipleCash (x : BargainedFundingCosts) :=
  x.ledger.cashContributed+x.receivedWithdrawal-x.payments4222and4223

def acceptableInvestmentRate (x : BargainedFundingCosts) :=
  let b := x.fourYearWeightedTreasuryBP
  let lower := x.treasurySpecialMinimum.getD ((90*b+99)/100)
  80*b ≤ 100*lower && lower ≤ (90*b+99)/100 && lower ≤ x.adoptedBP && 100*x.adoptedBP ≤ 105*b

def amortizationExtension (x : BargainedFundingCosts) : Option Nat := do
  let n := x.yearsSoughtWithNoticeAndCertificate.getD 0
  guard (n ≤ 5 && n+x.discretionaryApproved ≤ 10)
  return n+x.discretionaryApproved

def bargainedPlanGap (x : BargainedFundingCosts) : Option Nat := do
  let l := x.ledger
  guard (l.calculationApproved && x.payments4222and4223 ≤ l.cashContributed+x.receivedWithdrawal &&
    x.special.all recognizedSpecialLoss && acceptableInvestmentRate x && (amortizationExtension x).isSome)
  return limitedDeficit l (standardBook l (multipleCash x))

def specialAmortizationRows (x : BargainedFundingCosts) : List Finding :=
  let ordinary := instructionIf true
  let special := x.special.filter recognizedSpecialLoss
  let s := instructionIf special.isSome
  let split := special.filter (·.splitLoss)
  let val := instructionIf (special.any (·.changeAssetMethod))
  let covid := instructionIf (special.any (·.covidElection))
  let n := x.nonlifeIncreaseYears.getD 15
  [ordinary "Apply special account entries.",
   amountIf true x.receivedWithdrawal ++ ordinary "Treat withdrawal receipts as contributions subject to regulatory neutralization.",
   ordinary "On leaving reorganization adjust preceding closing balance.",
   ordinary "Eliminate by offset.",
   countIf true 30 ++ ordinary "Amortize offset balance subsequently.",
   ordinary "Except ERISA §4243(a) deficit.",
   amountIf true x.payments4222and4223 ++ amountIf true (multipleCash x),
   ordinary "Charge refunded provisional withdrawal payments.",
   ordinary "Charge deferred historic losses when assigned without separate experience amortization.",
   ordinary "Account for PBGC assistance and repayment as prescribed.",
   countIf (0<n && n ≤ 14) n ++ ordinary "Amortize short nonlife increases separately over actual payment years.",
   s "Special investment loss option.",
   countIf split.isSome ((split.map (fun p => p.lossYear+30-p.firstRecognized)).getD 0),
   countIf split.isSome ((split.map (·.firstRecognized)).getD 0),
   countIf split.isSome ((split.map (fun p => p.lossYear+29)).getD 0),
   s "Limit extension of split base.",
   instructionIf split.isSome "No additional §431(d) extension of split base.",
   instructionIf split.isSome "Preexisting extension capped at 30 years.",
   s "Identify net investment losses.",
   s "Actual versus expected including fraud.",
   s "Use §165-like investment fraud principles.",
   val "Asset valuation relief.",
   val "Spread losses for first two years ending after anchor over at most ten years.",
   val "For first two years beginning after anchor use 80% to 130% of market.",
   val "May elect both changes.",
   val "Apply method protection.",
   val "Change alone is reasonable.",
   val "Change deemed approved under Code and ERISA.",
   countIf (special.any separateExperienceBase) 30 ++ s "Separately amortize qualifying method reduction.",
   s "Certify payment of benefits and expenses throughout after changes.",
   s "No increased benefits for two following years absent exception.",
   s "Require actuarial certificate for elective increase.",
   s "Use additional unallocated contributions.",
   s "Preserve projected funded status and credit balances.",
   s "Permit required qualification amendments.",
   s "Notify affected parties.",
   s "Give notice to participants and beneficiaries.",
   s "Inform PBGC as prescribed.",
   covid "Fresh election with solvency on February 29, 2020.",
   covid "Replace August 31, 2008 anchor with February 29, 2020.",
   covid "Include pandemic losses.",
   covid "Either method triggers separate-base rule.",
   instructionIf (x.special.any (fun p => p.covidElection && p.specialAssistanceGranted)) "Special ERISA §4262 assistance bars election." ++ covid "Accept sponsor calculations unless clearly erroneous."]

def currentMultiLiabilityRows (x : BargainedFundingCosts) : List Finding :=
  let rule := instructionIf true
  let b := x.fourYearWeightedTreasuryBP
  let special := x.treasurySpecialMinimum
  let requested := x.yearsSoughtWithNoticeAndCertificate
  let has := requested.isSome
  let cert := instructionIf has
  let grant := instructionIf (x.discretionaryApproved>0)
  List.flatten [[rule "Unless plan varies, exclude benefits forfeitable after termination.",
   rule "Determine current liability.",
   rule "All employee and beneficiary liabilities.",
   rule "Consider contingent event limits.",
   rule "Include age, service, pay, disability and death.",
   rule "Include reliably predictable events.",
   rule "Otherwise count only after occurrence.",
   ratioIf true x.adoptedBP 10000,
   rule "Before replacement use prescribed 1993 group annuity table.",
   rule "Treasury may replace after 1999 using experience, trends and studies.",
   rule "Disability table option.",
   rule "Separate pre-1995 and later disability tables.",
   rule "Later table requires Social Security Title II disability.",
   rule "Review at least every five years.",
   rule "Check current liability interest rate.",
   instructionIf (!acceptableInvestmentRate x) "Select new approved rate.",
   ratioIf true b 10000,
   ratioIf true (90*b) 1000000 ++ ratioIf true (105*b) 1000000,
   ratioIf special.isSome (special.getD 0) 10000 ++ rule "Treasury override cannot fall below 80% of weighted average.",
   rule "Interest assumption exception.",
   rule "Disregard plan experience and expectations.",
   rule "Reflect insurers' purchase rates."], valuationTimingRows x.ledger, [rule "Credit payments as of close within two and a half months plus up to six months regulatory extension.",
   cert "Certified extension.",
   cert "Apply for annual unfunded or legacy base.",
   cert "Attach actuary certificate.",
   countIf has (min 5 (requested.getD 0)),
   cert "Certify all conditions.",
   cert "Absent extension deficiency now or within nine years.",
   cert "Improvement plan adopted.",
   cert "Resources sufficient through extended term.",
   cert "Required notice given.",
   countIf (amortizationExtension x).isSome ((amortizationExtension x).getD 0) ++ rule "Discretionary plus automatic years capped at ten.",
   grant "Discretionary findings required.",
   grant "Advance 2006 Act and protect participants and beneficiaries.",
   grant "Assess denial.",
   grant "Substantial risk of discontinuance or curtailed benefits or compensation.",
   grant "Adverse in aggregate to participants.",
   rule "Act in 180 days. Explain rejection against criteria.",
   rule "Show affected party notice with guaranteed benefits and liability funding.",
   rule "Consider relevant affected party information."]]

def multiFundingAccountRows (x : BargainedFundingCosts) :=
  let cash := multipleCash x
  List.flatten [ledgerHeader false x.ledger cash (bargainedPlanGap x),specialAmortizationRows x,
    valuationPrinciples false, fullFundingRows x.ledger (standardBook x.ledger cash), currentMultiLiabilityRows x]

def unionFundingExample : BargainedFundingCosts :=
  ⟨basicFundingExample,55000,5000,some 12,none,some 4,6,400,none,405⟩

theorem withdrawal_receipt_reduces_funding_gap :
    bargainedPlanGap unionFundingExample = some 70000 ∧
    amortizationExtension {unionFundingExample with discretionaryApproved := 7} = none ∧
    !recognizedSpecialLoss ⟨true,true,true,true,true,false,2021,2024⟩ := by decide +kernel
end TaxLaw.CorporateEarningsLaw
