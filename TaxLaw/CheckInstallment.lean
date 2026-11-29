import TaxLaw.ElectronicAdvance
namespace TaxLaw.Merchants
open Procedure Lean

structure AdvanceCase where
  sales : Installment
  payer : Profile
  fullQuarterTimelyFiledAndPaid : Bool
  sameRateDeadlinesAndNinetyPercentBaseConfirmedNoPartialOrOtherRelief : Bool
  sent : Option BankDay
  acceptedCents : Nat
  method : Channel
  foundNegligence : Bool
  grantedPrepaymentPenaltyRelief : Bool
  adjustedBPForEachInterestMonthOrFraction : List Nat
  deriving ToJson, FromJson, Repr
structure Bill where
  mandatoryEFT : Bool
  requiredWays : Option Ways
  nominalDeadline : Date
  quarterDeadline : Date
  treatedPaidOn : Option Date
  outcome : Status
  ordinaryAndMethodPenaltyCents : Nat
  negligenceInsteadCents : Nat
  replacementInterestCents : Nat
  deriving ToJson, Repr, DecidableEq
def least (w : Ways) :=
  min w.actual90Cents (min (w.may135Cents.getD w.actual90Cents) (w.correspondingQuarterCents.getD w.actual90Cents))
def checkAdvance (q : AdvanceCase) : Except String Bill := do
  let x := q.sales
  let t := x.entity
  if !x.monthOfSales.valid2025 || !eligiblePeriod x || q.payer.year != 2025 ||
      t.namedRetailFuelCents > t.totalCents ||
      t.priorYearEligibleRetailMotorCentsExcludingSpecifiedRV > t.priorYearTotalCents ||
      (t.departmentGrantedDealerRelief && !mayExcuse t) ||
      !q.fullQuarterTimelyFiledAndPaid ||
      !q.sameRateDeadlinesAndNinetyPercentBaseConfirmedNoPartialOrOtherRelief then
    throw "Confirm timely quarterly payment, method eligibility, no overlapping penalties and unadjusted deadlines."
  if (actualNum x)%10 != 0 || (mayPeriod x && (27*x.taxForMonthCents)%20 != 0) ||
      (x.sameBusinessOrPredecessorThroughoutCorrespondingPriorQuarter &&
        (x.priorReportedMeasureCents*x.combinedSingleRatePartsPer100000)%(pastDivisor x) != 0) then
    throw "Review prepayment rounding."
  let owed := owing t
  let w := ways x
  let due := advanceNominal x
  let last := monthEndAfter (quarterEnd due) 1
  let paper := q.method == .paper
  if q.sent.isNone != (q.acceptedCents == 0) || (q.sent.isSome &&
      (!owed || (!paper && !validChannel q.method) || q.acceptedCents < least w)) then
    throw "Use one accepted installment or none. Review partial payments and rejected transfers."
  if q.sent.any (fun b => !b.settled.valid || !b.initiated.valid || !b.nextBankingDay.valid ||
      b.initiated.stamp > b.settled.stamp || b.initiated.stamp ≥ b.nextBankingDay.stamp) then
    throw "Check transfer, settlement and banking calendar."
  let paid := q.sent.map fun b => if paper then b.settled else deemed b
  if paid.any (fun t => t.stamp ≥ last.stamp) then
    throw "Enter no installment for taxes paid with the final timely return."
  let status := if !owed || least w == 0 || paid.any (fun t => t.stamp ≤ due.stamp) then Status.satisfied
      else if paid.isSome then .lateBeforeLastDay q.acceptedCents else .missedTimelyQuarter w.actual90Cents
  let facts : ErrorFacts := ⟨owed,false,status,q.foundNegligence,false⟩
  let wrong := if mandatory q.payer && paper then q.acceptedCents else 0
  let relief := q.grantedPrepaymentPenaltyRelief
  if relief && (smallFine facts == 0 || wrong != 0) ||
      relief == q.adjustedBPForEachInterestMonthOrFraction.isEmpty then
    throw "Supply the interest periods for a granted §6476 or §6477 waiver only."
  let base := if paid.isSome then q.acceptedCents else w.actual90Cents
  return ⟨mandatory q.payer,if owed then some w else none,due,last,paid,status,
    if relief then 0 else onAdvance base (smallFine facts) wrong,bigFine facts,
    dueInterest relief base q.adjustedBPForEachInterestMonthOrFraction⟩

def summerBank (settledDay : Nat) : AdvanceCase :=
  ⟨⟨⟨true,30000000,true,false,0,30000000,false,0,0,false⟩,
     ⟨2025,5,31⟩,2500000,1000000,true,60000000,9750⟩,
    ⟨2025,2500000,false,false,false,false⟩,true,true,
    some ⟨⟨2025,6,24⟩,⟨2025,6,25⟩,⟨2025,6,settledDay⟩⟩,
    3150000,.achStateDebit,false,false,[]⟩
def missedMay (careless : Bool) : AdvanceCase :=
  {summerBank 25 with foundNegligence := careless, sent := none, acceptedCents := 0}
def relieved : AdvanceCase :=
  {summerBank 26 with
    grantedPrepaymentPenaltyRelief := true
    adjustedBPForEachInterestMonthOrFraction := [Insurers.underpaymentBP 800]}
def paidTwiceWrong : AdvanceCase := {summerBank 26 with method := .paper}
def matchedPrior : AdvanceCase := {summerBank 25 with acceptedCents := 2925000}
end TaxLaw.Merchants
