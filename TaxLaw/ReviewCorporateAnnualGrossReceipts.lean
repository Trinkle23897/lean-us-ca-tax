import TaxLaw.ReviewEvidence
import TaxLaw.IndustryFees
import TaxLaw.ReportingYearPenalties

namespace TaxLaw.ReviewCorporate
open CodeConstructionLaw ReviewEvidence
open Lean (FromJson ToJson)

open California (Date)
open BusinessCreditsLaw (InformationYear reportingExample assessReporting)

/-- Lines are disjoint receipts on the tested taxpayer's period and accounting basis.
    Control percentages include any required constructive ownership. -/
inductive ReceiptsRelation where
  | taxpayer | predecessor
  | corporateParent (voteBps valueBps : Nat) (componentMember : Bool)
  | commonControl5061 | further52 | serviceOrOther414 | unrelated
  deriving Repr, ToJson, FromJson

def includeReceipts (occupation : Bool) : ReceiptsRelation → Bool
  | .taxpayer => true
  | .predecessor | .further52 | .serviceOrOther414 => !occupation
  | .commonControl5061 => occupation
  | .corporateParent vote value component =>
      (component || !occupation) && (vote > 5000 || value > 5000)
  | .unrelated => false

structure ReceiptsLine where
  relation : ReceiptsRelation
  receiptsCents : Nat
  returnsAndAllowancesCents : Nat
  deriving Repr, ToJson, FromJson

structure ReceiptsYear where
  closed : Date
  months : Nat
  lines : List ReceiptsLine
  deriving Repr, ToJson, FromJson

/-- 27720 is divisible by each possible short-year length. Keep fractions
    of a cent through annualization and averaging, before testing either boundary. -/
def annualGross (occupation : Bool) (y : ReceiptsYear) : Option Int := do
  guard (y.closed.valid && y.months > 0 && y.months ≤ 12 &&
    y.lines.all (fun line => match line.relation with
    | .corporateParent vote value _ => vote ≤ 10000 && value ≤ 10000
    | _ => true))
  let group := y.lines.filter (fun x => includeReceipts occupation x.relation)
  guard (!group.isEmpty)
  let net := (group.map fun r => (r.receiptsCents : Int) - r.returnsAndAllowancesCents).sum
  return net * (12 * (27720 / y.months) : Nat)

def priorInOrder (limit : Date) : List ReceiptsYear → Bool
  | [] => true
  | year :: tail => year.closed.stamp < limit.stamp && priorInOrder year.closed tail

structure ReceiptsHistory where
  /-- Number of closed income-tax periods, including the applicable related persons. -/
  periodsOfExistence : Nat
  mostRecentFirst : List ReceiptsYear
  deriving Repr, ToJson, FromJson

def measuredReceipts (history : ReceiptsHistory) (before : Date) (occupation : Bool) :
    Option (Int × Nat) := do
  let n := min history.periodsOfExistence (if occupation then 1 else 3)
  let years := history.mostRecentFirst.take n
  guard (before.valid && years.length == n && n > 0 && priorInOrder before years)
  let amounts ← years.mapM (annualGross occupation)
  return (amounts.sum,27720*n)

structure OccupationAccount where
  premises : TobaccoLaw.Premises
  group : ReceiptsHistory
  newActivityIndependentOfAnyGroup : Bool
  form5630SignedAndComplete : Bool
  filedWithPayment : Option Date
  paidCents : Nat
  deriving Repr, ToJson, FromJson

def priorOccupationReceipts (x : OccupationAccount) : Option (Int × Nat) :=
  if x.group.periodsOfExistence == 0 && x.group.mostRecentFirst.isEmpty &&
      x.newActivityIndependentOfAnyGroup then some (0,1)
  else measuredReceipts x.group {x.premises.assessment with day := 1} true

def occupationAmount (x : OccupationAccount) : Option TobaccoLaw.LicenseTax := do
  if TobaccoLaw.businesses x.premises.pursuits == 0 then return ⟨0,0,0⟩
  let (num,den) ← priorOccupationReceipts x
  -- Floor to cents preserves the strict comparison with an integral threshold.
  TobaccoLaw.occupation {x.premises with adjustedPriorGroupReceiptsCents := num.toNat / den}

def occupationTerms (x : OccupationAccount) : List (Norm Effect) :=
  let count := TobaccoLaw.businesses x.premises.pursuits
  let taxable := decide (count > 0)
  let valuation := occupationAmount x
  let amount := (valuation.map (·.dollarsTimes12)).getD 0
  let gross := priorOccupationReceipts x
  let start := x.premises.assessment
  let June30 : Date := ⟨if start.month ≥ 7 then start.year+1 else start.year,6,30⟩
  let paid := x.form5630SignedAndComplete && x.filedWithPayment.any Date.valid &&
    12*x.paidCents ≥ 100*amount
  let withinCent := !paid && x.form5630SignedAndComplete && x.filedWithPayment.any Date.valid &&
    (100*amount) % (12*count) != 0 && 12*(x.paidCents+count) > 100*amount
  [clause taxable False (.duty "File TTB Form 5630.5t with remittance before beginning business and by each July 1."),
   clause taxable False (.duty "Report every class at each location, attach a multiple-location schedule where needed, and file separately for each period."),
   clause (taxable && gross.isSome) False (.ratio (gross.getD (0,1)).1 (100*(gross.getD (0,1)).2)),
   clause (taxable && valuation.isNone) False (.missing "2025 assessment and last income-tax period of the controlled group."),
   clause (taxable && valuation.isSome) False (.date June30),
   clause (taxable && valuation.isSome) False (.ratio amount 12),
   clause (taxable && valuation.isSome && withinCent) False (.missing "TTB remittance rounding for fractional cents by activity."),
   clause (taxable && valuation.isSome && !withinCent) False
     (.finding "Return and payment by assessment day" (paid && x.filedWithPayment.any (fun d => d.stamp ≤ start.stamp))),
   clause (taxable && valuation.isSome && paid)
     (x.filedWithPayment.any (fun d => d.stamp > June30.stamp))
     (.duty "Issue special tax stamp upon receipt of the properly executed return and remittance.")]

def onePeriod (months receipts allowances : Nat) : ReceiptsHistory :=
  ⟨1,[⟨⟨2024,12,31⟩,months,[⟨.taxpayer,receipts,allowances⟩]⟩]⟩

def occupationalExample : OccupationAccount :=
  ⟨TobaccoLaw.partnerFees 49999999,onePeriod 12 50000000 1,false,true,some ⟨2025,10,30⟩,75000⟩

def tobaccoOccupations : Rule := rule occupationTerms occupationalExample

theorem excise_limit_and_short_year :
    let x := occupationalExample
    occupationAmount x = some ⟨2,9,9000⟩ ∧
    occupationAmount {x with group := onePeriod 6 25000000 0} = some ⟨2,9,18000⟩ ∧
    occupationAmount {x with group := onePeriod 6 25000000 1} = some ⟨2,9,9000⟩ ∧
    occupationAmount {x with group := ⟨1,[]⟩} = none ∧
    includeReceipts true (.corporateParent 5000 5000 true) = false ∧
    includeReceipts true (.corporateParent 5001 0 true) = true := by decide +kernel

theorem occupation_stamp_excludes_prior_period :
    ((occupationTerms {occupationalExample with filedWithPayment := some ⟨2026,7,1⟩}).map judge)[8]? =
      some .excepted ∧
    ((occupationTerms {occupationalExample with form5630SignedAndComplete := false}).map judge)[8]? =
      some .unmet := by decide +kernel

structure ReturnsAccount where
  reports : InformationYear
  history : ReceiptsHistory
  deriving Repr, ToJson, FromJson

def reportingAverage (x : ReturnsAccount) :=
  measuredReceipts x.history ⟨x.reports.dueYear,1,1⟩ false

-- Ceiling to cents preserves the inclusive comparison under section 6721(d).
def evaluatedReports (x : ReturnsAccount) : Option InformationYear := do
  let (num,den) ← reportingAverage x
  return {x.reports with averagePriorGroupReceiptsCents := (num.toNat+den-1)/den}

def smallReports (x : ReturnsAccount) := (evaluatedReports x).map BusinessCreditsLaw.informationSmall

def receiptsLimitTerms (x : ReturnsAccount) : List (Norm Effect) :=
  let average := reportingAverage x
  let assessed := (evaluatedReports x).bind assessReporting
  [clause average.isNone False (.missing "Most recent closed taxable years, including predecessors and combined employers."),
   clause average.isSome False (.ratio (average.getD (0,1)).1 (100*(average.getD (0,1)).2)),
   clause average.isSome False (.finding "Average receipts no more than 5 million dollars" (smallReports x == some true)),
   clause (average.isSome && assessed.isNone) False (.missing "Reconciled statements and a supported 2025 or 2026 filing year."),
   clause assessed.isSome False (.units "section 6721 penalty cents" ((assessed.map (·.agency.totalCents)).getD 0)),
   clause assessed.isSome False (.units "section 6722 penalty cents" ((assessed.map (·.recipient.totalCents)).getD 0))]

def groupExample (extra : Nat) : ReturnsAccount :=
  ⟨reportingExample,⟨3,[
     ⟨⟨2025,12,31⟩,12,[⟨.taxpayer,490000000,0⟩,⟨.serviceOrOther414,10000000+extra,0⟩]⟩,
     ⟨⟨2024,12,31⟩,12,[⟨.taxpayer,520000000,20000000⟩]⟩,
     ⟨⟨2023,12,31⟩,6,[⟨.predecessor,250000000,0⟩]⟩]⟩⟩
def informationReceipts : Rule := rule receiptsLimitTerms (groupExample 0)

theorem fractional_cent_over_limit :
    smallReports (groupExample 0) = some true ∧ smallReports (groupExample 1) = some false ∧
    ((evaluatedReports (groupExample 0)).bind assessReporting).map (·.agency.disregardCents) = some 13650000 ∧
    smallReports {groupExample 0 with history := onePeriod 6 250000000 0} = some true ∧
    smallReports {groupExample 0 with history := ⟨3,[]⟩} = none := by decide +kernel
end TaxLaw.ReviewCorporate
