import TaxLaw.MarketEntries
import TaxLaw.ESOPTransfers
import TaxLaw.Redetermination

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

structure AssessmentExtension where
  event : California.Date
  notified : Option California.Date
  deriving Repr, ToJson, FromJson

def stockMinDeadline (e : AssessmentExtension) : Option California.Date := do
  let n ← e.notified
  guard (e.event.valid && n.valid)
  return Procedure.months (if n.stamp > e.event.stamp then n else e.event) 36

structure StockLevyEvent where
  review : EmployeePlan.StockReview
  cooperative : Bool := false
  regulatoryValueException : Bool := false
  -- Separate allocations, exclusive of the 1042 award in review.
  prohibited664g : Nat := 0
  giftNotice : Option AssessmentExtension := none
  sCorpOwnsStock : Bool := false
  disqualifiedShares : Nat := 0
  totalShares : Nat := 0
  firstNonallocationYear : Bool := false
  prohibited409p : Nat := 0
  valueAllDeemedDisqualified : Nat := 0
  syntheticUnderlyingSharesValue : Nat := 0
  sCorpNotice : Option AssessmentExtension := none
  deriving Repr, ToJson, FromJson

def adjustment4978 (x : StockLevyEvent) : EmployeePlan.ESOPSale :=
  let p := x.review.sale
  if x.regulatoryValueException then {p with valueHeldAfterBP := 10000} else p

def nonallocationYear (x : StockLevyEvent) :=
  EmployeePlan.nonallocationS x.sCorpOwnsStock x.disqualifiedShares x.totalShares

structure SharesTax where
  saleTaxCents : Nat
  allocationTaxCents : Nat
  sCorpTaxCents : Nat
  giftAssessThrough : Option California.Date
  sCorpAssessThrough : Option California.Date
  deriving Repr, DecidableEq, ToJson

def shareTaxes (x : StockLevyEvent) : SharesTax :=
  let blocked := nonallocationYear x
  let sTax := EmployeePlan.equityTaxCents blocked x.firstNonallocationYear
    x.prohibited409p x.valueAllDeemedDisqualified x.syntheticUnderlyingSharesValue
  ⟨10*EmployeePlan.involvedSale (adjustment4978 x),
   50*(EmployeePlan.deemedPaid x.review.independent1042Award+x.prohibited664g),sTax,
   if x.prohibited664g > 0 then x.giftNotice.bind stockMinDeadline else none,
   if sTax > 0 then x.sCorpNotice.bind stockMinDeadline else none⟩

def checkedStockTaxes (x : StockLevyEvent) : Option SharesTax := do
  guard ((EmployeePlan.planStock x.review).isOk && x.disqualifiedShares ≤ x.totalShares)
  return shareTaxes x

def stockSalesRows (x : StockLevyEvent) : TradeRows :=
  let p := adjustment4978 x
  let ready := (checkedStockTaxes x).isSome
  let amount := EmployeePlan.involvedSale p
  let sale := ratioIf ready (10*amount : Nat) 100
  let loss := p.postDispositionCount < p.postSaleTestCount
  let threshold := if p.gratuitous664g then 6000 else 3000
  let exempt := EmployeePlan.reversal p.reason
  let special (n : Nat) := traceIf (ready && exempt && n ==
    match p.reason with
    | .death => 15 | .retire _ => 16 | .disability => 17 | .yearBreak => 18
    | .exchange368 => 19 | .cooperativeLiquidation332 => 20 | .requiredDiversification => 21
    | _ => 0) "Exception from sale tax"

  [[dateIf ready (ISO.afterMonths p.obtained 36)],
   [countIf (ready && loss) (p.postSaleTestCount-p.postDispositionCount)],
   [ratioIf (ready && p.valueHeldAfterBP < threshold) threshold 10000],
   [sale],
   [sale],
   [valueIf ready amount],
   [countIf ready (EmployeePlan.coveredOut p)],
   [countIf (ready && !EmployeePlan.continuingSecurity p.reason) (p.sharesDisposed-EmployeePlan.coveredOut p)],
   [traceIf (ready && exempt) "Other stock first under disposition exception"],
   [valueIf (ready && p.employeeDistributionFairValueEach.isSome) (max p.dollarsEach (p.employeeDistributionFairValueEach.getD 0) : Nat)],
   [sale],
   [traceIf (ready && !x.cooperative) "Employer pays"],
   [traceIf (ready && x.cooperative) "Cooperative pays"],
   [sale],
   [valueIf (ready && exempt) 0],
   [special 15],
   [special 16],
   [special 17],
   [special 18],
   [special 19],
   [special 20],
   [special 21],
   [countIf ready p.coveredWithinPeriod],
   [traceIf (ready && !x.cooperative) "ESOP"],
   [countIf ready p.coveredWithinPeriod],
   [traceIf (ready && x.cooperative) "Eligible worker-owned cooperative"],
   [countIf ready p.sharesDisposed],
   [countIf ready p.postDispositionCount]]

def stockAllocationsRows (x : StockLevyEvent) : TradeRows :=
  let a := x.review.independent1042Award
  let awarded := valueIf (EmployeePlan.violation a) a.benefitValue
  let blocked := nonallocationYear x
  let first := blocked && x.firstNonallocationYear
  let deemed := if first then x.valueAllDeemedDisqualified else x.prohibited409p
  let amounts := shareTaxes x
  let tax := ratioIf true (amounts.sCorpTaxCents + amounts.allocationTaxCents : Nat) 100
  let day (d : Option California.Date) := dateIf d.isSome (d.getD a.allocated)

  [[tax],
   [awarded],
   [valueIf true x.prohibited664g],
   [valueIf blocked deemed],
   [valueIf blocked x.syntheticUnderlyingSharesValue],
   [tax]] ++
  List.replicate 3 [awarded] ++
  [[tax],
   [ratioIf true amounts.allocationTaxCents 100],
   [ratioIf (!x.cooperative) amounts.allocationTaxCents 100],
   [ratioIf x.cooperative amounts.allocationTaxCents 100],
   [ratioIf true amounts.allocationTaxCents 100],
   [ratioIf blocked amounts.sCorpTaxCents 100],
   [day amounts.giftAssessThrough, checkIf (x.prohibited664g > 0 && amounts.giftAssessThrough.isNone) "Await notice of allocation"],
   [day (x.giftNotice.map AssessmentExtension.event)],
   [day (x.giftNotice.bind AssessmentExtension.notified)],
   [checkIf true "Apply sections 409 and 4978 definitions"],
   [checkIf true "Apply sections 409 and 4978 definitions"],
   [valueIf blocked deemed],
   [valueIf blocked x.syntheticUnderlyingSharesValue],
   [valueIf first x.valueAllDeemedDisqualified],
   [day amounts.sCorpAssessThrough, checkIf (amounts.sCorpTaxCents > 0 && amounts.sCorpAssessThrough.isNone) "Await notice of allocation or ownership"],
   [day (x.sCorpNotice.map AssessmentExtension.event)],
   [day (x.sCorpNotice.bind AssessmentExtension.notified)]]


def saleAndAward (months : Nat) : StockLevyEvent :=
  {review := EmployeePlan.employerShares months 501}
def syntheticAward (first : Bool) : StockLevyEvent :=
  {saleAndAward 714 with
    sCorpOwnsStock := true, disqualifiedShares := 50, totalShares := 100,
    firstNonallocationYear := first, prohibited409p := 300,
    valueAllDeemedDisqualified := 1400, syntheticUnderlyingSharesValue := 200}

theorem sale_and_award_charge_different_events :
    (shareTaxes (saleAndAward 713)).saleTaxCents = 100000 ∧
    (shareTaxes (saleAndAward 714)).saleTaxCents = 0 ∧
    (shareTaxes (saleAndAward 714)).allocationTaxCents = 850000 := by decide +kernel
theorem first_blocked_all_shares :
    (shareTaxes (syntheticAward true)).sCorpTaxCents = 80000 ∧
    (shareTaxes (syntheticAward false)).sCorpTaxCents = 25000 := by decide +kernel

def allocatedSecuritiesCalcRule (k : String) (x : StockLevyEvent) : Option (Resolution SharesTax) := do
  guard (["US:4978","US:4979A"].contains k)
  let r ← checkedStockTaxes x
  return .onlyWhen true r r

theorem allocatedSecuritiesCalc_exact (k : String) (x : StockLevyEvent) (r : SharesTax) :
    resolve (allocatedSecuritiesCalcRule k) x = some r ↔ permits (allocatedSecuritiesCalcRule k) x r :=
  prescribed_effect _ _ _

inductive PlanSecuritiesIssue where
  | stockSales (facts : StockLevyEvent)
  | stockAllocations (facts : StockLevyEvent)
  deriving Repr, ToJson, FromJson

def allocatedSecuritiesPlan : PlanSecuritiesIssue → Plan TradeEffect
  | .stockSales x => ⟨"US:4978",stockSalesRows x⟩
  | .stockAllocations x => ⟨"US:4979A",stockAllocationsRows x⟩

abbrev allocatedSecuritiesRule := readPlan allocatedSecuritiesPlan
theorem allocatedSecurities_cases (k : String) (x : PlanSecuritiesIssue) (v : Judgments TradeEffect) :
    resolve (allocatedSecuritiesRule k) x = some v ↔ permits (allocatedSecuritiesRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
