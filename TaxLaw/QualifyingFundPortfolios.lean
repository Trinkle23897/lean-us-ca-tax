import TaxLaw.CaliforniaFundBase
import TaxLaw.PaymentsByInvestmentFunds

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open Funds

structure DevelopmentHolding where
  /-- Basis, including prior acquisitions, at the relevant acquisition.
      Entry represents eligible whole issuer position after SEC review. -/
  acquiredBasis : Nat
  assetsThen : Nat
  yearsContinuouslyHeldIncludingPredecessor : Nat
  deriving Repr, ToJson, FromJson

structure DevelopmentQuarter where
  matchingIssuers : List DevelopmentHolding
  agedExposureCuredInThirtyDays : Bool
  deriving Repr, ToJson, FromJson

def matureExposure (x : Position × DevelopmentHolding) :=
  if x.1.outstandingVoteBP > 1000 && x.2.yearsContinuouslyHeldIncludingPredecessor >= 10 then x.1.value else 0

def capitalFinancing (x : Position × DevelopmentHolding) :=
  x.2.assetsThen > 0 && 20*x.2.acquiredBasis <= x.2.assetsThen &&
    x.2.yearsContinuouslyHeldIncludingPredecessor < 10

/-- Reclassify eligible securities only within the 50 percent calculation.
    Keep the independent issuer, controlled-group and QPTP totals. -/
def capitalFinancingQuarter (p : Portfolio) (d : DevelopmentQuarter) : Option Portfolio := do
  let q := p.closing
  guard (q.securitiesByIssuer.length == d.matchingIssuers.length)
  let pairs := q.securitiesByIssuer.zip d.matchingIssuers
  if 4*(pairs.map matureExposure).sum > assets q && !d.agedExposureCuredInThirtyDays then return p
  let included := ((pairs.filter capitalFinancing).map (fun t => t.1.value)).sum
  let rest := (pairs.filter (fun t => !capitalFinancing t)).map (·.1)
  return {p with closing := {q with cashGovAndOtherRIC := q.cashGovAndOtherRIC+included, securitiesByIssuer := rest}}

structure PortfolioTests where
  fund : Funds.Fund
  quarterNumber : Nat := 2
  authorizedSECcertificationWithinSixtyDays : Bool := false
  developmentQuarters : List DevelopmentQuarter := []
  registeredPeriodicPlan : Bool := false
  substantiallySingleCompany : Bool := false
  noOtherInvestmentPower : Bool := false
  segregatedInsuranceAccount : Bool := false
  holderFractionBP : Nat := 0
  interestCost : Nat := 0
  holderPeriodDays : Nat := 0
  segregatedSeries : Nat := 1
  deriving Repr, ToJson, FromJson

def transparentUnitTrust (x : PortfolioTests) :=
  x.registeredPeriodicPlan && x.substantiallySingleCompany && x.noOtherInvestmentPower &&
    !x.segregatedInsuranceAccount

def qualifyPortfolioOfSeries (x : PortfolioTests) : Option Funds.Fund := do
  guard (!transparentUnitTrust x)
  if !x.authorizedSECcertificationWithinSixtyDays then
    guard (Funds.valid x.fund)
    return x.fund
  guard (x.developmentQuarters.length == x.fund.year.length &&
    x.fund.year.all (fun p => Funds.coherent p.closing))
  let qs ← (x.fund.year.zip x.developmentQuarters).mapM (fun pair => capitalFinancingQuarter pair.1 pair.2)
  let adjusted := {x.fund with year := qs}
  guard (Funds.valid adjusted)
  return adjusted

def investmentStatusRules (x : PortfolioTests) : List Finding :=
  let rule := instructionIf true
  let transparent := transparentUnitTrust x
  let adjusted := qualifyPortfolioOfSeries x
  let valid := adjusted.isSome
  let fund := adjusted.getD x.fund
  let i := x.quarterNumber-1
  let one := fund.year[i]?
  let ok := valid && x.quarterNumber > 0 && one.isSome
  let p := one.getD (EntityIncomeLaw.changedPortfolio 30)
  let q := p.closing
  let source := ((x.fund.year[i]?).getD p).closing
  let all := assets q
  let good := q.cashGovAndOtherRIC + (q.securitiesByIssuer.map (smallIssuer all)).sum
  let status := assess p
  let relief := ok && status == .reliefTax
  let income := fund.income
  let incomeRelief := valid && !income90 income && income.scheduleReasonableCause
  [instructionIf fund.domesticallyRegisteredEligibleAndElection "Domestic qualifying corporation.",
   rule "All year absent specific fund rule.",
   rule "1940 Act registered management company or unit investment trust.",
   rule "Business development company election.",
   rule "Qualifying common or similar trust outside §584(a).",
   instructionIf (valid && Funds.qualifies fund) "RIC status." ++ reviewIf (!valid && !transparent) "Check registration, holdings, issuer attribution and all four closings.",
   rule "Current or earlier election on return.",
   ratioIf valid income.qualified (income.qualified+income.other) ++ instructionIf (income90 income) "At least ninety percent.",
   rule "Dividends, interest, securities-loan payments, investment dispositions and related investment-business income.",
   rule "Net qualifying public-partnership income.",
   countIf valid x.quarterNumber,
   ratioIf ok good all,
   amountIf ok source.cashGovAndOtherRIC,
   amountIf ok (good-source.cashGovAndOtherRIC) ++ instructionIf ok "Five percent asset and ten percent voting limits by issuer subject to certified development rule.",
   amountIf ok (all / 4),
   amountIf ok q.maxAdjustedSingleIssuer,
   amountIf ok q.maxControlledSimilarGroup,
   amountIf ok q.qualifiedPublicPartnerships,
   rule "Include §103 tax-exempt interest. Apply dividend rule for current §951 or §1293 distributed earnings, currency restrictions and qualified look-through items.",
   rule "Valuation and ownership.",
   rule "Proportionately attribute controlled-group members' holdings.",
   rule "At least twenty percent voting power.",
   rule "Controlled chains.",
   rule "Twenty percent at each link.",
   rule "Direct twenty percent at one or more first-tier links.",
   rule "Use readily quoted market or good-faith board value. Majority investment subsidiary capped at higher market or asset value.",
   rule "Count qualified PTP equity in voting test.",
   rule "1940 Act meanings.",
   instructionIf (ok && (status == .within30 || status == .fluctuations)) "Preserve after market fluctuation or acquisition discrepancy eliminated in thirty days.",
   instructionIf (ok && status != .passed) "Alternative cure rules.",
   instructionIf relief "Reasonable-cause cure.",
   instructionIf relief "File schedule of failing assets after identification.",
   instructionIf relief "Reasonable cause without willful neglect.",
   instructionIf relief "Dispose within six months after identification quarter or prescribed period.",
   instructionIf relief "Or otherwise satisfy within same period.",
   instructionIf (ok && status == .minor) "De minimis cure.",
   amountIf ok (min (all / 100) 10000000),
   amountIf ok (all / 100),
   amountIf ok 10000000,
   instructionIf (ok && status == .minor) "Dispose within six months after identification quarter or prescribed period.",
   instructionIf (ok && status == .minor) "Or satisfy within same period.",
   amountIf relief (assetLevy false status p.cure.netIncomeDuringFailure),
   amountIf relief 50000,
   amountIf relief (regular false p.cure.netIncomeDuringFailure),
   instructionIf relief "From first failure until earlier disposal or end of first compliant quarter.",
   instructionIf relief "Treat tax as excise tax for subtitle F deficiency procedures. ",
   amountIf (ok && !x.developmentQuarters.isEmpty) (q.cashGovAndOtherRIC-source.cashGovAndOtherRIC),
   instructionIf (ok && !x.developmentQuarters.isEmpty) "Disable development exception above twenty-five percent aged controlling positions unless cured in thirty days.",
   rule "Absent SEC contrary finding, qualifying development presumed for at least ten years from first acquisition.",
   rule "1940 Act terms.",
   rule "Trust exception.",
   rule "Unit investment trust.",
   instructionIf x.registeredPeriodicPlan "Registered plan certificates.",
   instructionIf x.substantiallySingleCompany "Predominantly securities of single qualifying issuer.",
   instructionIf x.noOtherInvestmentPower "Limited reinvestment power.",
   instructionIf transparent "Disregard as separate person.",
   instructionIf transparent "Investor allocation.",
   ratioIf transparent x.holderFractionBP 10000,
   amountIf transparent x.interestCost,
   countIf transparent x.holderPeriodDays,
   instructionIf x.segregatedInsuranceAccount "Unit trust exception unavailable.",
   countIf (x.segregatedSeries > 1) x.segregatedSeries ++ instructionIf (x.segregatedSeries > 1) "Separate corporation for each fund other than paragraph (a) requirement.",
   rule "Segregated portfolio with preferred class or series.",
   rule "§7704(b) public partnership failing §7704(c)(2) with qualifying income restricted to subsection (b)(2)(A).",
   instructionIf incomeRelief "Preserve ninety-percent status on cure.",
   instructionIf incomeRelief "File income schedule.",
   instructionIf incomeRelief "Reasonable cause and no willful neglect.",
   amountIf incomeRelief (incomeLevy false income),
   amountIf incomeRelief income.other,
   shareIf incomeRelief income.qualified 9]

def secondQuarterFailure (days : Nat) : PortfolioTests := {fund := portfolio days 2500}
def developmentStageCompany (years : Nat) : PortfolioTests :=
  let holdings : Quarter := ⟨40000,[⟨25000,1800⟩,⟨20000,500⟩],15000,25000,0,0⟩
  let quarter : Portfolio := ⟨holdings,⟨false,false,none,false,25000,false,0⟩⟩
  let info : DevelopmentQuarter := ⟨[⟨5000,100000,years⟩,⟨20000,100000,1⟩],false⟩
  { fund := ⟨true,⟨90000,10000,false⟩,List.replicate 4 quarter,true⟩,
    authorizedSECcertificationWithinSixtyDays := true, developmentQuarters := List.replicate 4 info }

theorem development_financing_special_treatment_ends_at_ten_years :
    (qualifyPortfolioOfSeries (developmentStageCompany 9)).map Funds.qualifies = some true ∧
    (qualifyPortfolioOfSeries (developmentStageCompany 10)).map Funds.qualifies = some false := by decide +kernel
end TaxLaw.CorporateEarningsLaw
