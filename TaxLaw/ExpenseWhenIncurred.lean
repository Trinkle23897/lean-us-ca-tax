import TaxLaw.CompanyBusinessTests
import TaxLaw.QualificationThroughCoverage
import TaxLaw.BeforeThePassiveRules

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open CarryLaw

structure AnnualBookings where
  method : Booking
  realty : RealtyMethod
  deposits : Deposits
  dispute : Dispute
  points : Points
  accrual : Accrual
  deriving Repr, ToJson, FromJson

structure BusinessLoss461 where
  trade : Loss.Trade
  joint : Bool
  corporation : Bool
  lossLines : List Int
  deriving Repr, ToJson, FromJson

def bookExpenseDetails (q : AnnualBookings) : List Finding :=
  let allowed := allowedIn q.method
  let real := (overPeriod q.realty).getD none
  let allotted := real.getD (0,1)
  let d := q.dispute
  let a := q.accrual
  let test := incurred a
  let day := fun (enabled : Bool) => countIf (enabled && (performed a).isSome) ((performed a).getD 0)
  let rule := instructionIf true
  [countIf allowed.isSome (allowed.getD 0),
   instructionIf allowed.isNone "Defer the accrual arising only on death.",
   shareIf real.isSome allotted.1 allotted.2 ++ reviewIf (overPeriod q.realty).isNone "Verify period days.",
   instructionIf q.realty.electedFirstYearByExtendedDeadline "Elect without consent in first eligible year on time including extensions.",
   instructionIf q.realty.electionWithSecretaryConsent "Later election on consent.",
   countIf q.method.derivesFromTaxTimingActionAfter1960 (recordYear q.method),
   instructionIf q.method.allIncludingSuccessorsWouldLose "Except a tax otherwise lost to taxpayer and successors.",
   amountIf q.deposits.dividendOrInterestPaidOrCredited (laterBySecretary q.deposits) ++ instructionIf (laterBySecretary q.deposits > 0) "Treasury determines later year for excess beyond twelve months.",
   instructionIf d.assertedAndContested "Apply transfer-year conditions together.",
   instructionIf d.assertedAndContested "Liability contested.",
   instructionIf d.transferredForSatisfaction "Property or money transferred to meet claim.",
   instructionIf d.stillContestedAfter "Dispute continues after transfer.",
   countIf d.otherwiseAllowedAfterEconomicPerformance.isSome (d.otherwiseAllowedAfterEconomicPerformance.getD 0),
   countIf (inTransferYear d) d.yearTransferred ++ instructionIf d.foreignOrPossessionIncomeWarOrExcessProfitsTax "Foreign and possession income and profits taxes excluded.",
   instructionIf q.points.cash "Cash method prepaid interest.",
   instructionIf q.points.cash "Allocate over use or forbearance.",
   amountIf q.points.cash q.points.allocableUseOrForbearanceAfterYear,
   optionalAmount (deferredInterest q.points) ++ instructionIf q.points.cash "Capitalize the future portion and treat as paid in allocable periods.",
   amountIf (q.points.cash && (deferredInterest q.points).isSome) (q.points.allocableUseOrForbearanceAfterYear - (deferredInterest q.points).getD 0),
   instructionIf (test == some .ordinary) "All events and performance by year end." ++ instructionIf (test == some .notYet) "Not incurred this year.",
   countIf a.specialRegulatoryDate.isSome (a.specialRegulatoryDate.getD 0),
   rule "Received or used performance.",
   day (a.kind == .service),
   day (a.kind == .property),
   day (a.kind == .use),
   day (a.kind == .providing),
   instructionIf (a.kind == .compensationOrTort) "Payment liabilities.",
   instructionIf (a.kind == .compensationOrTort) "Workers compensation.",
   instructionIf (a.kind == .compensationOrTort) "Torts.",
   day (a.kind == .compensationOrTort),
   day (a.kind == .regulated) ++ reviewIf test.isNone "Establish regulatory date.",
   instructionIf (test == some .recurring) "Recurring-item deduction this year.",
   instructionIf a.allEventsByYearEnd "Fixed by year close apart from performance.",
   countIf a.recurringAndConsistent (normalDeadline a),
   countIf a.recurringAndConsistent a.reasonablePeriodEnd,
   countIf a.recurringAndConsistent ((a.year + 1) * 10000 + 915),
   instructionIf a.recurringAndConsistent "Consistent current-method treatment of recurring items.",
   instructionIf a.immaterialOrBetterMatch "Either exception test.",
   instructionIf a.immaterialOrBetterMatch "Immaterial amount or",
   instructionIf a.immaterialOrBetterMatch "better matching with related income.",
   instructionIf a.considersFinancialStatements "Account for financial statement treatment.",
   instructionIf (a.kind == .compensationOrTort) "Recurring exception unavailable.",
   instructionIf (a.allEventsByYearEnd && a.reasonableAccuracy) "Fact of liability fixed and reasonably determinable.",
   instructionIf a.statutoryReserve "Apply separately authorized reserve or estimated expense provision.",
   instructionIf a.shelter "Exclude recurring rule for shelters."]

def shelterDrillingDetails (x : Drilling) : List Finding :=
  let s := x.shelterActivity
  let covered := (shelter s).2
  let farm := farmer464 s.trade464
  let cap := cashCap x
  [optionalAmount (deemedCost x),
   amountIf (covered && x.partnership) (cap.getD 0),
   amountIf (covered && !x.partnership && cap.isSome) (cap.getD 0) ++ reviewIf (covered && cap.isNone) "Establish equivalent regulatory restriction.",
   amountIf x.partnership x.adjustedBasis,
   amountIf x.partnership x.partnershipLiabilities,
   amountIf x.partnership x.distinctDisallowedBorrowingArrangedRelatedOrSecured,
   instructionIf x.partnership "Exclude debt arranged by partnership, organizers, sellers, managers or persons related under §465.",
   instructionIf x.partnership "Exclude partner borrowings secured by partnership assets.",
   instructionIf covered "Tax shelter.",
   instructionIf (!farm && s.notC && s.registrableAtAnyTime) "Registrable interests outside C corporations.",
   instructionIf (!farm && s.syndicate1256e3B) "§1256 syndicate.",
   instructionIf s.taxShelter6662 "§6662 shelter.",
   instructionIf farm "Substitute farming syndicate for offering and ordinary syndicate tests.",
   instructionIf covered "Apply §461(h) performance definition."]

def subsidizedFarmDetails (x : FarmYears) : List Finding :=
  let carry := nextFarm false x
  let active := farmOnly false x && carry.isSome
  let fixed := if x.separate then 150000 else 300000
  let floor := max fixed x.netPriorAfterDeferralsEarliestFirst.sum.toNat
  [optionalAmount carry ++ reviewIf carry.isNone "Resolve prior five-year farm amounts and status.",
   instructionIf active "Treat disallowed amount as next-year farming deduction.",
   instructionIf active "Applicable subsidy required.",
   instructionIf x.directCountercyclicalOrSubstitutePayment "Farm title I or successor direct or countercyclical subsidy.",
   instructionIf x.commodityCreditCorporationLoan "CCC loan.",
   instructionIf active "Determine farm-only loss.",
   amountIf active (carry.getD 0),
   amountIf active (x.deductionsIncludingEarlierDeferredLoss - x.casualtyDiseaseAndDroughtDeductions),
   instructionIf active "Offset income and threshold.",
   balanceIf active ((x.incomeBeforeProcessing : Int) + x.processingAndCooperativeShare),
   amountIf active floor,
   instructionIf active "Use larger threshold.",
   amountIf active fixed,
   amountIf active x.netPriorAfterDeferralsEarliestFirst.sum.toNat,
   instructionIf active "Compute five preceding years.",
   instructionIf active "Include deferrals from earlier years in applying prior-year test.",
   instructionIf active "Secretary prescribes filing-status adjustment rules.",
   instructionIf x.farmer263A "§263A farming definition.",
   instructionIf active "For existing farming businesses.",
   instructionIf active "Include processing.",
   instructionIf active "Include allocated cooperative processing.",
   amountIf active x.casualtyDiseaseAndDroughtDeductions,
   instructionIf active "Pass-through entities.",
   instructionIf active "Test partner or shareholder.",
   instructionIf active "Use proportionate income and deductions in owner year containing entity year-end.",
   instructionIf active "Treasury may extend to other flow-through entities.",
   instructionIf active "Treasury may require reporting.",
   instructionIf active "Apply before passive limitations."]

def syndicateDetails (s : CarryLaw.Activity) : List Finding :=
  let eligible := farmer464 s.trade464 && s.notC
  [instructionIf (farmSyndicate s) "Farming syndicate.",
   instructionIf (eligible && s.registrableAtAnyTime) "Registered or registrable offering.",
   instructionIf (eligible && s.periods.any fun p => decide (highPeriod p)) "Over 35 percent loss share after protected interests, any period.",
   instructionIf eligible "Remove active interests specified by statute.",
   instructionIf eligible "Attributable to at least five years managing a farm.",
   instructionIf eligible "Principal residence on operated farm.",
   instructionIf eligible "Qualified processing of livestock raised in that business.",
   instructionIf eligible "Other farm interests of principal farm manager.",
   instructionIf eligible "Qualifying family of grandparent or their spouses through active participation.",
   instructionIf eligible "Combine successive interests on substitution of farm.",
   instructionIf eligible "Use §464(e) farming definition.",
   instructionIf eligible "Count limited entrepreneurs.",
   instructionIf eligible "Interest other than limited partnership interest.",
   instructionIf eligible "Inactive in management."]

def excess461Details (x : BusinessLoss461) : List Finding :=
  let b := x.trade
  let applies := inBusinessYear false (2025,x.corporation)
  let net := Loss.result b
  let gains := Loss.admittedGains b
  let denied := Loss.excess net x.joint
  [instructionIf (!x.corporation) "Apply at noncorporate owner level.",
   instructionIf (!x.corporation) "§461(j) suspended for 2025.",
   amountIf applies denied,
   amountIf applies denied ++ instructionIf (applies && denied > 0) "Federal NOL carryforward under §172.",
   instructionIf applies "Aggregate all trades.",
   amountIf applies denied,
   amountIf applies b.eligibleDeductions,
   instructionIf applies "Offset gross amount plus indexed threshold.",
   amountIf applies (b.noncapitalIncome + gains),
   amountIf applies (if x.joint then 500000 else 250000),
   instructionIf applies "Exclude employee services and compute without §§172,199A.",
   instructionIf applies "Exclude capital losses as deductions.",
   amountIf applies gains,
   amountIf applies b.businessGainsNet.toNat,
   amountIf applies b.allGainsNet.toNat,
   amountIf applies (Loss.threshold x.joint),
   instructionIf applies "Index the single amount then double for joint returns.",
   instructionIf applies "Use applicable base year. Federal reset to 2024 starts for years beginning after 2025.",
   instructionIf applies "Round to nearest thousand.",
   instructionIf applies "For partnerships and S corporations.",
   instructionIf applies "Test individual owner.",
   instructionIf applies "Use shares for entity years ending within owner year.",
   instructionIf applies "Distributive for partnerships and pro rata for S corporations.",
   instructionIf (applies && mustReport false (x.joint,net,x.lossLines)) "File Form 461.",
   instructionIf applies "Apply after §469."]

def accruedOnAmendment : AnnualBookings :=
  ⟨⟨2025,none,true,false,true,2026,false⟩, ⟨true,true,true,false,3600,365,73⟩,
   ⟨false,false,false,true,0,0⟩, ⟨true,true,true,some 2025,false,2025⟩,
   ⟨false,0,0,false,false,0⟩, afterFiling true⟩

def portfolioLoss461 : BusinessLoss461 :=
  ⟨⟨15000,510000,80000,20000⟩,false,false,[-495000]⟩

/-- Independent transactions. The annual aggregate is after §465 and §469. -/
structure ExpensePeriod where
  books : Option AnnualBookings := none
  well : Option Drilling := none
  subsidizedFarm : Option FarmYears := none
  farm : Option CarryLaw.Activity := none
  business : Option BusinessLoss461 := none
  deriving Repr, ToJson, FromJson

def expenseTimingRules (x : ExpensePeriod) : List Finding :=
  List.flatten
    [whenPlanApplies x.books.isSome (bookExpenseDetails (x.books.getD accruedOnAmendment)),
     whenPlanApplies x.well.isSome (shelterDrillingDetails (x.well.getD (drilling 90))),
     whenPlanApplies x.subsidizedFarm.isSome (subsidizedFarmDetails (x.subsidizedFarm.getD (pastFarm 2025))),
     whenPlanApplies x.farm.isSome (syndicateDetails (x.farm.getD (syndicate 36))),
     whenPlanApplies x.business.isSome (excess461Details (x.business.getD portfolioLoss461))]

def drillingAtDeadline (n : Nat) : ExpensePeriod :=
  { well := some (drilling n), farm := some (syndicate 35), subsidizedFarm := some (pastFarm 2025) }

def returnAfterAmendedExpense : ExpensePeriod :=
  { books := some accruedOnAmendment, business := some portfolioLoss461 }

theorem shelter_day_ninety_still_capped_at_adjusted_cash_basis :
    deemedCost (drilling 90) = some 3100 ∧ deemedCost (drilling 91) = some 0 := by decide +kernel

theorem portfolio_losses_limit_gains_in_trade_computation :
    Loss.result portfolioLoss461.trade = -475000 ∧
    Loss.excess (Loss.result portfolioLoss461.trade) false = 162000 := by decide +kernel
end TaxLaw.CorporateEarningsLaw
