import TaxLaw.MortgageInterestAndHolders

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open Funds California

structure MortgageLiquidation where
  conduit : ConduitReturn
  propertyForInterest : Bool := false
  aggregateTransferredBasis : Nat := 0
  receivedFMV : Nat := 0
  allInterestsFMV : Nat := 0
  residual : Bool := false
  expectedPeriods : Nat := 0
  issuePrice : Nat := 0
  contributedFMV : Nat := 0
  propertyDistributed : Bool := false
  distributedFMV : Nat := 0
  distributedCost : Nat := 0
  lossSale : Option Date := none
  acquisition : Option Date := none
  matchedLoss : Nat := 0
  comparableAndOther1091Tests : Bool := false
  deriving Repr, ToJson, FromJson

def mortgageWashPeriod (x : MortgageLiquidation) : Bool :=
  x.comparableAndOther1091Tests && x.lossSale.any (fun s =>
    x.acquisition.any (fun a => s.valid && a.valid &&
      (if a.stamp <= s.stamp then s.stamp <= (ISO.afterMonths a 6).stamp
       else a.stamp <= (ISO.afterMonths s 6).stamp)))

def transferToMortgageTrust (x : MortgageLiquidation) : List Finding :=
  let rule := instructionIf true
  let q := x.conduit
  let active := recognized q.tests && q.allSpecialAmountsAndStatusConfirmed
  let r := conduitTax q
  let wind := inLiquidation q.windup
  let opened := active && x.propertyForInterest && x.receivedFMV <= x.allInterestsFMV && x.allInterestsFMV > 0
  let basis := DRD.ratio x.receivedFMV x.allInterestsFMV x.aggregateTransferredBasis
  let wash := mortgageWashPeriod x
  [amountIf active r.federalProhibited,
   rule "Prohibited transactions.",
   rule "Disposals of qualified mortgages except specified cases.",
   rule "Qualified replacement or repurchase of defective obligation.",
   rule "Foreclosure, default or imminent default.",
   rule "REMIC bankruptcy or insolvency.",
   instructionIf wind "Sale pursuant to qualified liquidation.",
   rule "Income from assets other than qualified mortgages or permitted investments.",
   rule "Services.",
   rule "Gain on cash flow investments outside qualified liquidation.",
   amountIf active (subjectTo100 wind q.proceeds) ++ instructionIf active "Net direct costs per transaction, omit loss transactions.",
   rule "Definitions.",
   instructionIf wind "Qualified liquidation.",
   instructionIf q.windup.completePlan "Complete plan.",
   countIf active q.windup.lastSaleAfterPlan,
   countIf active q.windup.lastDistributedOrCreditedAfterPlan,
   rule "Liquidation period.",
   rule "Starts at plan adoption.",
   rule "Through ninetieth day after adoption.",
   rule "Exception for loan or cash flow investment disposition.",
   rule "Necessary to prevent regular default from mortgage default.",
   rule "Clean-up call.",
   amountIf opened 0,
   shareIf opened (x.aggregateTransferredBasis*x.receivedFMV) x.allInterestsFMV,
   amountIf opened (x.issuePrice-basis),
   amountIf (opened && !x.residual) (x.issuePrice-basis) ++ instructionIf (opened && !x.residual) "Apply §1276(b) principles.",
   shareIf (opened && x.residual) (x.issuePrice-basis) x.expectedPeriods,
   amountIf opened (basis-x.issuePrice),
   amountIf (opened && !x.residual) (basis-x.issuePrice) ++ instructionIf (opened && !x.residual) "§171 premium principles.",
   shareIf (opened && x.residual) (basis-x.issuePrice) x.expectedPeriods,
   amountIf opened x.contributedFMV,
   instructionIf x.propertyDistributed "Noncash distribution.",
   balanceIf x.propertyDistributed ((x.distributedFMV:Int)-x.distributedCost),
   amountIf x.propertyDistributed x.distributedFMV,
   rule "Wash sale.",
   rule "Residual treated as stock or securities.",
   rule "Apply on loss disposition.",
   rule "Comparable §7701(i) pool or any REMIC residual substantially identical unless excepted.",
   amountIf wash x.matchedLoss ++ instructionIf wash "Six-month substitution in §1091(a),(e).",
   rule "Treat as partnership solely under subtitle F. File return with required daily accruals for residual holders and separate signature rule."]

structure MortgageLot where
  startup : Date
  day : Date
  realty : Bool := false
  cooperativeStock : Bool := false
  governmentOrigination : Bool := false
  realtyShareOfGovernmentPoolBP : Nat := 0
  startupExchange : Bool := false
  otherRemicRegular : Bool := false
  purchased : Bool := false
  fixedAtStartup : Bool := false
  fixedPriceException : Bool := false
  advanceOriginalCoveredObligation : Bool := false
  bonaFideReplacement : Bool := false
  wouldQualifyIfTransferredAtStartup : Bool := false
  defective : Bool := false
  deriving Repr, ToJson, FromJson

def realtyLoan (q : MortgageLot) :=
  q.realty || q.cooperativeStock || (q.governmentOrigination && q.realtyShareOfGovernmentPoolBP > 5000)

def mortgagePeriod (q : MortgageLot) (months : Nat) :=
  q.day.valid && q.startup.valid && q.startup.stamp <= q.day.stamp &&
    q.day.stamp < (ISO.afterMonths q.startup months).stamp

def replacementLoan (q : MortgageLot) :=
  q.bonaFideReplacement && q.wouldQualifyIfTransferredAtStartup &&
    mortgagePeriod q (if q.defective then 24 else 3)

def eligibleLoan (q : MortgageLot) :=
  let start := q.startupExchange && q.startup.stamp == q.day.stamp
  let bought := q.purchased && mortgagePeriod q 3 && (q.fixedAtStartup || q.fixedPriceException)
  let advance := q.advanceOriginalCoveredObligation && q.purchased && q.fixedAtStartup && q.day.stamp > q.startup.stamp
  q.startup.valid && q.day.valid &&
    ((realtyLoan q && (start || bought || advance)) || (q.otherRemicRegular && start) || replacementLoan q)

structure MortgageDefinitions where
  loan : MortgageLot
  conduit : ConduitReturn
  issuedStartup : Bool := true
  fixedDesignatedRegular : Bool := false
  designatedResidual : Bool := true
  unconditional : Bool := false
  permittedRate : Bool := false
  invariantPortion : Bool := false
  noInterest : Bool := false
  protectedReverseContingency : Bool := false
  intangibleReserveInvestment : Bool := false
  reservePurposeAndNeed : Bool := false
  startupValue : Nat := 0
  reserveValue : Nat := 0
  reducedAsNeeded : Bool := false
  earlierTurnoverBreach : Bool := false
  /-- Gross and short-held income both exclude permitted default-prevention gains. -/
  reserveGross : Nat := 0
  underThreeMonths : Nat := 0
  foreignHolder : Bool := false
  deriving Repr, ToJson, FromJson

def reserveTurnoverBreach (x : MortgageDefinitions) :=
  x.earlierTurnoverBreach || 10*x.underThreeMonths > 3*x.reserveGross

def mortgageReserve (x : MortgageDefinitions) :=
  x.intangibleReserveInvestment && x.reservePurposeAndNeed && x.reducedAsNeeded &&
    2*x.reserveValue <= x.startupValue && !reserveTurnoverBreach x

def conduitInstruments (x : MortgageDefinitions) : List Finding :=
  let rule := instructionIf true
  let s := x.loan
  let q := x.conduit
  let r := conduitTax q
  let ok := r.treatedREMIC && q.allSpecialAmountsAndStatusConfirmed
  let regular := x.issuedStartup && x.fixedDesignatedRegular && (x.unconditional || x.protectedReverseContingency) &&
    (x.noInterest || x.permittedRate || x.invariantPortion)
  let secured := realtyLoan s
  let early := mortgagePeriod s 3
  let replacement := replacementLoan s
  let reserve := mortgageReserve x
  [rule "Apply definitions.",
   instructionIf regular "Fixed-term designated regular interest issued at startup.",
   instructionIf x.unconditional "Entitled to specified principal or similar amount.",
   rule "Interest amount requirements.",
   instructionIf x.permittedRate "Fixed or authorized variable rate.",
   instructionIf x.invariantPortion "Unvarying portion of qualified mortgage interest.",
   instructionIf x.protectedReverseContingency "Permit qualifying timing contingencies and reasonable reverse-mortgage payment expectations.",
   instructionIf (x.issuedStartup && !regular && x.designatedResidual) "Designated residual.",
   instructionIf (eligibleLoan s) "Qualified mortgage.",
   instructionIf secured "Principally realty secured.",
   instructionIf s.startupExchange "Startup exchange.",
   instructionIf (s.purchased && early && (s.fixedAtStartup || s.fixedPriceException)) "Timely purchase on required fixed-price terms.",
   instructionIf s.advanceOriginalCoveredObligation "Increased principal under original terms of qualifying loan.",
   rule "Reverse mortgage or other original-terms advance.",
   instructionIf (s.day.stamp > s.startup.stamp) "Later than startup.",
   instructionIf s.fixedAtStartup "Fixed-price purchase contract at startup.",
   instructionIf replacement "Qualified replacement.",
   instructionIf (s.otherRemicRegular && s.startupExchange) "Regular interest of another REMIC.",
   instructionIf (s.cooperativeStock || (s.governmentOrigination && s.realtyShareOfGovernmentPoolBP > 5000)) "Real property security by statute.",
   rule "Replacement test.",
   rule "Would qualify on startup transfer.",
   rule "Received as bona fide replacement.",
   instructionIf (replacement && early) "Replace within three-month window.",
   instructionIf (replacement && s.defective) "Defective replacement within two years.",
   rule "Permitted investments.",
   rule "Cash flow.",
   rule "Qualified reserve.",
   rule "Foreclosure.",
   rule "Temporary investment of mortgage receipts pending distribution.",
   instructionIf reserve "Intangible held for investment in qualified reserve.",
   rule "Required reserve purposes.",
   rule "Expenses and regular interest payments during shortfalls.",
   rule "Purchase qualifying obligations or principal increases.",
   amountIf true (x.startupValue / 2) ++ instructionIf x.reducedAsNeeded "Promptly release unnecessary reserves.",
   instructionIf (reserveTurnoverBreach x) "Short-held dispositions exceed thirty percent. Permanent bar excluding specified default-prevention gains.",
   rule "Foreclosure property.",
   rule "Apply §856(e) without paragraph (5).",
   rule "Acquire in connection with qualified mortgage default or imminent default.",
   rule "Ignore §856(e)(4) solely for asset-status test.",
   dateIf true s.startup ++ instructionIf true "Regulatory aggregation window at most ten days.",
   rule "Apply debt issue price rules under §1273(b), paragraph (3) for property.",
   instructionIf x.foreignHolder "Nonresident or foreign corporate residual holder.",
   instructionIf x.foreignHolder "§§871(a),881,1441,1442 recognition upon payment, distribution or disposition.",
   instructionIf x.foreignHolder "No exemption or reduced rate on excess inclusions.",
   rule "Possible earlier antiavoidance inclusion by regulation.",
   amountIf ok r.federalForeclosure,
   amountIf ok q.netForeclosureIncome,
   amountIf ok r.federalPostStartup,
   rule "Cash-only exceptions.",
   rule "Clean-up or qualified liquidation.",
   rule "Guarantee.",
   rule "Within three months from startup.",
   rule "Residual holder fund for qualified reserve.",
   rule "Regulatory exception.",
   rule "Treasury regulations.",
   rule "Prevent unreasonable accumulation.",
   rule "Permit earlier fair market valuation of property transferred to a REMIC and earlier determination of the issue price of its interests.",
   rule "Require reporting as often as needed for residual holders to compute their taxable income accurately.",
   rule "Prescribe rules for transfers of qualified replacement mortgages to a REMIC in which the transferor holds any interest.",
   rule "Require bona fide replacement rather than mortgage swap."]

def mortgageSalePlan (day : Nat) : MortgageLiquidation :=
  {conduit := ninetyDays day, propertyForInterest := true, residual := true, expectedPeriods := 8,
   receivedFMV := 200000, allInterestsFMV := 1000000, aggregateTransferredBasis := 800000, issuePrice := 200000}

def residualReserve (short : Nat) : MortgageDefinitions :=
  { loan := { startup := ⟨2025,1,2⟩, day := ⟨2025,4,1⟩, realty := true, fixedAtStartup := true, purchased := true },
    conduit := ninetyDays 90 false, intangibleReserveInvestment := true, reservePurposeAndNeed := true,
    startupValue := 600000, reserveValue := 300000, reducedAsNeeded := true, reserveGross := 50000,
    underThreeMonths := short }

theorem reserve_turnover_enters_permanent_bar_only_above_thirty_percent :
    mortgageReserve (residualReserve 15000) = true ∧
    mortgageReserve (residualReserve 15001) = false ∧
    mortgageReserve {residualReserve 0 with earlierTurnoverBreach := true} = false := by decide +kernel

theorem fixed_price_purchase_window_includes_startup_excludes_anniversary :
    eligibleLoan (residualReserve 0).loan = true ∧
    eligibleLoan {(residualReserve 0).loan with day := ⟨2025,4,2⟩} = false := by decide +kernel
end TaxLaw.CorporateEarningsLaw
