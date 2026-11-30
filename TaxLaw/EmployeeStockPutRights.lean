import TaxLaw.ScopeOfPlanAllocations
import TaxLaw.SPlanConcentration
import TaxLaw.QualificationThroughCoverage

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open RetirementLaw EmployeePlan California

structure StockDelivery where
  stockDemand : Bool
  paidInCashOrProperResale : Bool
  charterLimitsOwnership : Bool
  sCorp : Bool
  reinvested : Bool
  liquidSecurity : Bool
  bankUnableToRedeem : Bool
  rightToCash : Bool
  distributedStock : Bool
  putWindowsAtFairValue : Bool
  exercised : Option Date
  firstRepurchasePayment : Option Date
  totalDistribution : Bool
  equalSecuredWithInterestAnnualWithinFiveYears : Bool
  fullyPaid : Bool
  deriving Repr, ToJson, FromJson

def conformsToPut (x : StockDelivery) :=
  let canUseCash := (x.charterLimitsOwnership || x.sCorp) && x.rightToCash && x.paidInCashOrProperResale
  let distribution := x.stockDemand || canUseCash || x.reinvested
  let permitted := !x.distributedStock || x.liquidSecurity || (x.bankUnableToRedeem && x.rightToCash)
  let repurchased := x.exercised.all (fun d => d.valid &&
    x.firstRepurchasePayment.any (fun f => f.valid && d.stamp ≤ f.stamp &&
     f.stamp ≤ (Statute.plusDays 30 d).stamp) &&
    (x.fullyPaid || (x.totalDistribution && x.equalSecuredWithInterestAnnualWithinFiveYears)))
  distribution && (permitted || (x.putWindowsAtFairValue && repurchased))

structure EmployerStockElection where
  legacyCreditPlan : Bool
  qualifiedInvestedVotingAndAllocation : Bool
  allocatedOn : Date
  distributedOn : Date
  permittedException : Bool
  securitiesValue : Nat
  compensation : Nat
  othersPay : List Nat
  settingUpCosts : Nat
  requiredLegacyTransfer : Nat
  administrationCosts : Nat
  planDividends : Nat
  delivery : StockDelivery
  sale1042 : Option Award
  firstAllocation : Option Date
  noticeOfFailure : Option Date
  leaving : DepartingWorker
  ownership : Option ShareReview
  firstNonallocationYear : Bool
  deemedS : Nat
  syntheticValue : Nat
  sAllocation : Nat
  deriving Repr, ToJson, FromJson

def stockExpenseLimit (amount : Nat) :=
  10*min 100000 amount + 5*(amount-100000)

def endStockLock (q : EmployerStockElection) :=
  ISO.afterMonths {q.allocatedOn with day := 1} 85

def initialStockPlanRows (q : EmployerStockElection) : List Finding :=
  let x := q.delivery
  let legacy := q.legacyCreditPlan
  let old := instructionIf legacy
  let rule := instructionIf true
  let capped := min q.compensation 100000
  let allPay := capped+(q.othersPay.map (min 100000)).sum
  let blocked := legacy && !q.permittedException && q.distributedOn.stamp < (endStockLock q).stamp
  let good := q.qualifiedInvestedVotingAndAllocation && conformsToPut x && !blocked &&
    q.allocatedOn.valid && q.distributedOn.valid && q.allocatedOn.stamp ≤ q.distributedOn.stamp &&
    (workerPayout q.leaving).isSome
  let cost := q.requiredLegacyTransfer
  let divs := q.planDividends
  let limit := x.exercised.map (Statute.plusDays 30)
  [instructionIf (legacy && good) "Historic tax-credit ESOP conditions met." ++ instructionIf (legacy && !good) "Required term failed.",
   old "Qualified under §401(a).",
   old "Primarily employer securities.",
   old "Satisfy subsections (b) through (h) and (o).",
   old "Annual employer securities allocation.",
   amountIf legacy q.securitiesValue,
   shareIf (legacy && allPay>0) (capped*q.securitiesValue) allPay,
   amountIf legacy capped,
   old "Use §415(c)(3) pay.",
   old "Extend credit allocation as §415 requires.",
   old "Immediate nonforfeitability.",
   dateIf legacy (endStockLock q) ++ instructionIf blocked "Distribution inside 84-month freeze prohibited.",
   old "Allow termination, death, disability or separation under plan.",
   old "Allow transfer on sale of substantially all business assets.",
   old "Allow retained employee on subsidiary sale for parent securities.",
   old "Override for required distributions or diversification.",
   rule "Require voting protection.",
   rule "Registered class participants direct allocated voting.",
   rule "Otherwise direct major transactions including mergers and substantially all business assets.",
   rule "Identify registration-type securities.",
   rule "Exchange Act §12 registration required.",
   rule "Include §12(g)(2)(H) exempt securities.",
   rule "Alternative proportional method for nonregistered.",
   rule "One vote per participant.",
   rule "Trustee votes shares proportionally.",
   old "Create by extended first credit return deadline.",
   old "Year-end formation otherwise unnecessary.",
   old "Retain historical securities and allocations on recapture or redetermination.",
   instructionIf (conformsToPut x) "Stock or cash and repurchase protection met." ++ instructionIf (!conformsToPut x) "Distribution or put failed.",
   rule "Require right to demand employer securities.",
   rule "Nonmarketable distribution requires fair-value employer repurchase.",
   rule "Cash or shares permitted without jeopardizing §401(a).",
   instructionIf ((x.charterLimitsOwnership || x.sCorp) && x.rightToCash) "May require cash or proper immediate resale.",
   rule "Eligible cash alternatives.",
   instructionIf x.charterLimitsOwnership "Substantially all ownership limited to employees or qualified trust by charter or bylaws.",
   instructionIf x.sCorp "S corporation.",
   instructionIf (x.bankUnableToRedeem && x.rightToCash) "Bank legally barred from share purchase with cash option.",
   rule "Two put periods of at least 60 days, initial and next plan year if unused.",
   rule "Total distribution deferred payment safe harbor.",
   optionalDate (limit.filter (fun _ => x.totalDistribution)) ++ rule "Start substantially equal payments at least annually within 30 days and finish within five years.",
   rule "Secure unpaid balance and pay reasonable interest.",
   rule "Total distribution of account in one tax year.",
   optionalDate (limit.filter (fun _ => !x.totalDistribution)) ++ rule "Repay each installment put fully within 30 days.",
   instructionIf x.reinvested "Specified diversification has no stock-demand right.",
   old "Permit limited reimbursement.",
   centsIf legacy (min (q.settingUpCosts*100) (stockExpenseLimit cost)),
   centsIf legacy (10*min 100000 cost),
   centsIf legacy (5*(cost-100000)),
   centsIf legacy (min (100*q.administrationCosts) (min 10000000 (stockExpenseLimit divs))),
   centsIf legacy (stockExpenseLimit divs),
   centsIf legacy (10*min 100000 divs),
   centsIf legacy (5*(divs-100000)),
   amountIf legacy 100000,
   old "Contribution refund may preserve qualification.",
   old "Condition contribution on determination.",
   old "Apply within 90 days of credit claim.",
   old "Return within one year of adverse decision.",
   old "Special old matching-credit rule.",
   old "Withdrawal alone does not forfeit benefits.",
   old "Preserve exclusive benefit.",
   old "Unmatched or excess §415 historical transfers protected under ERISA.",
   rule "Define employer securities.",
   rule "Employer or group common stock readily traded.",
   rule "If none require common stock combining strongest rights.",
   rule "Greatest voting power.",
   rule "Greatest dividend rights.",
   rule "Convertible noncallable preferred at reasonable price. Include prescribed post-call opportunity.",
   rule "§1563(a) group without subsection (a)(4) and (e)(3)(C).",
   rule "Include first tier at least 50% voting and each nonvoting class plus qualifying downstream chain.",
   rule "Wholly held first tier permits same 50% test at second tier and qualified chain.",
   rule "Specified nonvoting shares outstanding 24 months.",
   old "Required historic transfers without recognition."]
end TaxLaw.CorporateEarningsLaw
