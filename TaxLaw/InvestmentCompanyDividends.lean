import TaxLaw.FundDistributionsAcrossYears
import TaxLaw.ExemptDividends

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open Funds California

/-- Written capital gain designations. "postDecember" is absent when the
    fund's year begins and ends in the same calendar year. -/
structure CapitalReport where
  total : Nat
  postDecember : Option Nat
  paidAfterDecember : Bool
  holder : Nat
  deriving Repr, ToJson, FromJson

def useDecemberReport (d : CapitalReport) (gain : Nat) :=
  d.postDecember.any (fun n => n >= d.total-gain)

def netReportedCapital (d : CapitalReport) (gain : Nat) : Option Nat := do
  let amount := d.holder
  guard (amount <= d.total && d.postDecember.all (fun n =>
    n <= d.total && amount <= (if d.paidAfterDecember then n else d.total-n)))
  let post := useDecemberReport d gain
  let excess := d.total-gain
  if excess == 0 || (post && !d.paidAfterDecember) then return amount
  let base := if post then d.postDecember.getD 0 else d.total
  return DRD.ratio (base-excess) base amount

structure FundSharePeriod where
  report : CapitalReport
  heldAtClose : Bool := false
  designatedWithin60 : Nat := 0
  retainedShareLimit : Nat := 0
  foreign897Exception : Bool := false
  atMostSixMonthsAfterAdjustments : Bool := false
  qualifyingLiquidationPlan : Bool := false
  saleLoss : Nat := 0
  dailyNinetyMonthly : Bool := false
  shorterAuthorizedDays : Option Nat := none
  regularIntervalDays : Nat := 30
  adjustedDays : Nat := 0
  deriving Repr, ToJson, FromJson

structure ShortFundSale where
  denied : Nat
  longTerm : Nat
  ordinaryHoldingPeriod : Nat
  deriving Repr, ToJson, DecidableEq

def splitShortFundSale (h : FundSharePeriod) (exempt longGain : Nat) : ShortFundSale :=
  let short := h.atMostSixMonthsAfterAdjustments && !h.qualifyingLiquidationPlan
  let subject := short && !h.dailyNinetyMonthly && h.shorterAuthorizedDays.all
    (fun n => h.adjustedDays <= max n (max 31 h.regularIntervalDays))
  let denied := if subject then min h.saleLoss exempt else 0
  let long := if short && !h.foreign897Exception then min (h.saleLoss-denied) longGain else 0
  ⟨denied,long,h.saleLoss-denied-long⟩

structure LateFundNet where
  fiscal4982Election : Bool := false
  closingMonth : Nat := 12
  longAfterOctober : Int := 0
  shortAfterOctober : Int := 0
  loss4982AfterOctober : Nat := 0
  gain4982AfterOctober : Nat := 0
  otherLossAfterDecember : Nat := 0
  otherIncomeAfterDecember : Nat := 0
  portionToDefer : Nat := 0
  holderOfRecord : Bool := false
  exDividend : Date := ⟨2025,10,3⟩
  stockAcquired : Date := ⟨2025,10,1⟩
  deriving Repr, ToJson, FromJson

structure RestorationOfStatus where
  determination : Bool := false
  earningsOnlyFailure : Bool := false
  earningsInQuestion : Nat := 0
  interest : Nat := 0
  designatedDistributionsByDeadline : Nat := 0
  fraud : Bool := false
  deriving Repr, ToJson, FromJson

def earningsCure (x : RestorationOfStatus) :=
  x.determination && !x.fraud && x.designatedDistributionsByDeadline >= x.earningsInQuestion - x.interest

structure ReinvestmentCost where
  acquired : Date
  sold : Date
  boughtAgain : Date
  charge : Nat
  reducedBecauseOfReinvestmentRight : Nat
  deriving Repr, ToJson, FromJson

def transferredLoad (q : ReinvestmentCost) : Nat :=
  if q.acquired.valid && q.sold.valid && q.boughtAgain.valid && q.acquired.stamp <= q.sold.stamp &&
    civilDay q.sold < civilDay q.acquired + 91 && q.sold.stamp <= q.boughtAgain.stamp &&
    q.boughtAgain.stamp <= (q.sold.year+1)*10000+131 then min q.charge q.reducedBecauseOfReinvestmentRight
  else 0

/-- RIC taxable ordinary income before dividends excludes net exempt
    interest. The exempt payment counts for the distribution test only.
    Late-loss and reinvestment questions are independent period inquiries. -/
structure InvestmentDividends where
  company : Funds.Return
  interestReport : Mutual.Filing
  exemptDividend : Nat
  exciseWaiver : Bool := false
  januaryPaidDecemberRecord : Bool := false
  ownership : FundSharePeriod
  late : LateFundNet := {}
  restoration : RestorationOfStatus := {}
  reinvest : ReinvestmentCost
  deriving Repr, ToJson, FromJson

def taxableFund852 (x : InvestmentDividends) : Option Bill := do
  let q := x.company
  let e := x.interestReport
  let restored := x.restoration.earningsOnlyFailure && earningsCure x.restoration
  guard (ricReady q && Funds.qualifies q.tests && (q.noDisqualifyingEarnings || restored))
  let interest := e.fundIncomeExempt-e.disallowedCostsAndPremium
  guard (Mutual.coherent e && x.exemptDividend <= interest && (x.exemptDividend == 0 || Mutual.eligible e))
  guard (x.exciseWaiver || 10*(paid q+x.exemptDividend) >= 9*(earned false q+interest))
  return entityTax false q

def fundOwnershipRules (x : InvestmentDividends) : List Finding :=
  let rule := instructionIf true
  let q := x.company
  let h := x.ownership
  let e := x.interestReport
  let interest := e.fundIncomeExempt-e.disallowedCostsAndPremium
  let bill := entityTax false q
  let valid := (taxableFund852 x).isSome
  let c := netReportedCapital h.report q.netGain
  let applies := valid && c.isSome
  let capital := c.getD 0
  let exempt := Mutual.corrected e
  let retained := if h.heldAtClose then min h.designatedWithin60 (min h.retainedShareLimit bill.separateGainBase) else 0
  let tax := regular false retained
  let loss := splitShortFundSale h exempt (capital+retained)
  [instructionIf valid "Eligible under §852(a)." ++ reviewIf (!valid) "Review fund qualification, distributions and earnings history.",
   amountIf true (paid q + x.exemptDividend),
   shareIf true (9*earned false q) 10,
   shareIf true (9*interest) 10,
   rule "Alternative earnings conditions.",
   rule "Part applied for all taxable years ending since November 8, 1983.",
   rule "No accumulated disqualifying earnings at close.",
   instructionIf x.exciseWaiver "Distribution requirement waived due to prior §4982 distributions.",
   amountIf valid (regular false bill.incomeAfterDividends),
   amountIf valid bill.incomeAfterDividends,
   amountIf valid q.netGain,
   rule "Deny NOL deduction.",
   rule "Deny part VIII except §248.",
   amountIf valid (paid q),
   rule "Disregard §443(b).",
   rule "May elect to disregard §454(b).",
   amountIf valid (cureCharges false q.tests),
   amountIf valid (regular false bill.separateGainBase),
   amountIf applies capital ++ instructionIf (applies && !h.foreign897Exception) "Treat as long-term capital gain.",
   rule "Capital gain dividend.",
   amountIf applies h.report.holder,
   amountIf applies capital,
   amountIf applies h.report.holder,
   amountIf applies (h.report.holder-capital),
   rule "Allocate aggregate excess pro rata.",
   instructionIf (useDecemberReport h.report q.netGain) "Charge post-December dividends alone.",
   rule "Reporting definitions.",
   amountIf applies h.report.holder,
   amountIf applies (h.report.total-q.netGain),
   amountIf applies h.report.total,
   optionalAmount h.report.postDecember,
   rule "Permit amended reports after determination increasing retained gain under §860(e).",
   instructionIf false "No operative text on this source line.",
   rule "See §852(b)(8) for post-October losses.",
   amountIf applies retained ++ instructionIf applies "Include in holder year containing fund close. Designate by notice within sixty days.",
   amountIf applies tax,
   balanceIf applies ((retained:Int)-tax),
   instructionIf (applies && retained > 0) "Company pays designated tax within thirty days of year close.",
   rule "Adjust fund and corporate shareholder E&P by regulations.",
   instructionIf h.foreign897Exception "Apply distribution exception in second sentence of §897(h)(1).",
   amountIf (applies && h.foreign897Exception) 0,
   amountIf (applies && h.foreign897Exception) (capital+retained),
   rule "Test short holding loss.",
   amountIf applies (if h.foreign897Exception then 0 else capital+retained),
   instructionIf h.atMostSixMonthsAfterAdjustments "Held six months or less.",
   amountIf applies loss.longTerm,
   rule "Apply exempt interest rule first.",
   amountIf applies exempt,
   instructionIf h.atMostSixMonthsAfterAdjustments "Restricted holding interval.",
   amountIf applies loss.denied,
   rule "Determine holding period separately.",
   rule "Apply §246(c)(3),(4).",
   rule "Omit days later than six months after ex-dividend.",
   instructionIf h.qualifyingLiquidationPlan "Periodic liquidation exception.",
   instructionIf h.dailyNinetyMonthly "Except daily declaration of at least ninety percent net exempt interest paid monthly or more often.",
   countIf h.shorterAuthorizedDays.isSome (max 31 h.regularIntervalDays) ++ instructionIf h.shorterAuthorizedDays.isSome "Regular ninety-percent funds may apply authorized shorter period subject to minimum.",
   instructionIf (applies && Mutual.eligible e) "Quarterly fifty percent exempt bond or qualifying fund-of-funds rule.",
   amountIf applies exempt,
   amountIf applies (Mutual.excess e),
   amountIf applies e.individualReported,
   amountIf applies (e.individualReported-exempt),
   amountIf applies (Mutual.denominator e),
   instructionIf (Mutual.usePost e) "Allocate excess only after December.",
   rule "Written reports.",
   amountIf applies e.individualReported,
   amountIf applies (Mutual.excess e),
   amountIf applies e.reportedAggregate,
   optionalAmount e.reportedPostDecember,
   amountIf applies interest,
   amountIf applies exempt ++ instructionIf applies "Treat as §103 interest for all purposes.",
   rule "Gross and taxable income.",
   rule "Subchapter J distributable net income.",
   rule "Credit and deduction limits.",
   rule "Share basis.",
   rule "Exclude redemption on shareholder demand from §311(b).",
   instructionIf x.januaryPaidDecemberRecord "October through December declaration and record date.",
   dateIf x.januaryPaidDecemberRecord ⟨2025,12,31⟩,
   dateIf x.januaryPaidDecemberRecord ⟨2025,12,31⟩,
   rule "Require January payment."]

def lateCapitalLoss (x : LateFundNet) :=
  let sum := x.longAfterOctober+x.shortAfterOctober
  if sum < 0 then (-sum).toNat else max (-x.longAfterOctober).toNat (-x.shortAfterOctober).toNat

def lateFundRules (x : LateFundNet) : List Finding :=
  let rule := instructionIf true
  let both := (-(x.longAfterOctober+x.shortAfterOctober)).toNat
  let disabled := x.fiscal4982Election && (x.closingMonth == 11 || x.closingMonth == 12)
  let capital := if disabled then 0 else lateCapitalLoss x
  let specified := if disabled then 0 else x.loss4982AfterOctober - x.gain4982AfterOctober
  let december := if x.closingMonth == 12 then 0 else x.otherLossAfterDecember-x.otherIncomeAfterDecember
  let qualified := capital+specified+december
  [amountIf true (min x.portionToDefer qualified) ++ instructionIf (qualified > 0) "May defer to first day of next year.",
   amountIf true qualified,
   amountIf true capital,
   amountIf true (specified+december),
   rule "Post-October netting.",
   amountIf true both,
   instructionIf (both == 0) "Alternative character losses.",
   amountIf (both == 0) (-x.longAfterOctober).toNat,
   amountIf (both == 0) (-x.shortAfterOctober).toNat,
   amountIf true (specified+december),
   amountIf true specified,
   amountIf true x.loss4982AfterOctober,
   amountIf true x.gain4982AfterOctober,
   amountIf true december,
   amountIf true x.otherLossAfterDecember,
   amountIf true x.otherIncomeAfterDecember,
   instructionIf x.fiscal4982Election "Adjust for fiscal §4982(e)(4) election.",
   instructionIf (x.fiscal4982Election && x.closingMonth == 11) "Ignore capital and specified components.",
   instructionIf (x.fiscal4982Election && x.closingMonth == 12) "No late-year election.",
   dateIf x.holderOfRecord (if x.exDividend.stamp >= x.stockAcquired.stamp then x.exDividend else x.stockAcquired),
   dateIf x.holderOfRecord x.exDividend,
   dateIf x.holderOfRecord x.stockAcquired,
   rule "Net capital loss.",
   rule "Exclude from current E&P.",
   rule "Take carry arising under §1212(a)(3)(A) into E&P in following taxable year.",
   rule "Do not reduce current E&P for disallowed deductions except §§265 and 171(a)(2).",
   rule "Net loss exception.",
   rule "For distributions determine E&P without specified losses, late-year ordinary losses and opening capital carry.",
   rule "Up to §4982 required distribution with full percentages.",
   rule "Absent §4982(e)(4) election unless regulations allow.",
   rule "Distributions to eliminate non-RIC earnings.",
   rule "First-in-first-out from tainting years.",
   rule "Accumulated portion outside ordinary dividends deduction and §855.",
   rule "Include §851 companies without regard to distribution requirements.",
   rule "Unit trust.",
   rule "1940 Act periodic payment certificate issuer.",
   rule "Predominantly management-company securities.",
   rule "Disregard preferential rule for redemption-related gain."]

def capitalStatusCorrection (x : RestorationOfStatus) : List Finding :=
  let rule := instructionIf true
  let ok := earningsCure x
  [instructionIf ok "Earnings cure.",
   instructionIf x.determination "Non-RIC year determined.",
   instructionIf ok "Designated distributions within ninety days beginning with determination or approved longer period.",
   instructionIf ok "Restore for subsequent earnings tests." ++ instructionIf (ok && x.earningsOnlyFailure) "Also restore failed year's earnings test.",
   amountIf x.determination (x.earningsInQuestion - x.interest),
   amountIf x.determination x.earningsInQuestion,
   amountIf x.determination x.interest,
   rule "Qualified designated payment.",
   rule "Subject to §301.",
   rule "Designate for specific non-RIC year under regulations.",
   rule "Omit from dividends paid deduction in all years.",
   amountIf ok x.interest,
   shareIf ok x.earningsInQuestion 2,
   rule "Apply §6621 underpayment rates.",
   rule "From unextended tax payment due date.",
   rule "Through determination.",
   rule "Assessment and collection period of determination year.",
   instructionIf x.fraud "Fraud finding bars relief.",
   rule "Use §860(e) or company determination filed with Secretary."]

def regulatoryDividendRules (x : InvestmentDividends) : List Finding :=
  let rule := instructionIf true
  let l := x.reinvest
  let shift := transferredLoad l
  let fundOfFunds := Mutual.coherent x.interestReport &&
    x.interestReport.quarters.all (fun q => 2*q.otherRIC >= q.assets)
  fundOwnershipRules x ++ lateFundRules x.late ++ capitalStatusCorrection x.restoration ++
  [instructionIf (shift > 0) "Load transfer rule.",
   amountIf true l.charge,
   dateIf true (Statute.plusDays 90 l.acquired),
   dateIf true ⟨l.sold.year+1,1,31⟩,
   amountIf true shift ++ instructionIf (shift > 0) "Shift qualifying cost to replacement acquisition and reapply on successive purchases.",
   rule "Definitions.",
   rule "Include sales charge and similar fee.",
   rule "Reduction attributable to acquisition under reinvestment right.",
   rule "Nonrecognition successor carries prior treatment.",
   instructionIf fundOfFunds "Qualified fund of funds.",
   instructionIf fundOfFunds "Eligible to report exempt-interest dividends.",
   instructionIf fundOfFunds "May elect §853 irrespective of foreign asset split.",
   instructionIf fundOfFunds "At least fifty percent other RIC interests at every quarter end."]

def JanuaryReinvestment (day : Nat) : ReinvestmentCost :=
  ⟨⟨2025,8,2⟩,⟨2025,10,day⟩,⟨2026,1,31⟩,185,120⟩

def paidNetInterest (n : Nat) : InvestmentDividends :=
  let e : Mutual.Filing := ⟨List.replicate 4 ⟨10000000,5000000,0⟩,100000,0,n,none,false,9000⟩
  { company := EntityIncomeLaw.gainsRetained 10000,
    interestReport := e, exemptDividend := n,
    ownership := {
      report := ⟨10000,none,false,1000⟩, heldAtClose := true, designatedWithin60 := 1000,
      retainedShareLimit := 1000, atMostSixMonthsAfterAdjustments := true, saleLoss := 12000 },
    reinvest := JanuaryReinvestment 31 }

theorem exemption_payment_meets_distribution_minimum_without_reducing_taxable_income :
    (taxableFund852 (paidNetInterest 89999)).isSome = false ∧
    (taxableFund852 (paidNetInterest 90000)).map (·.incomeAfterDividends) = some 50000 := by decide +kernel

theorem denied_interest_precedes_capital_loss_conversion (x : FundSharePeriod) (e g : Nat) :
    let r := splitShortFundSale x e g
    r.denied+r.longTerm+r.ordinaryHoldingPeriod = x.saleLoss := by
  unfold splitShortFundSale
  dsimp
  split <;> split <;> omega

theorem no_later_than_january_reinvestment_reallocates_load :
    transferredLoad (JanuaryReinvestment 31) = 120 ∧
    transferredLoad {JanuaryReinvestment 31 with boughtAgain := ⟨2026,2,1⟩} = 0 := by decide +kernel
end TaxLaw.CorporateEarningsLaw
