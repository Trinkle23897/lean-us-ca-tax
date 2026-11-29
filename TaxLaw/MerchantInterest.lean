import TaxLaw.ShopReturns
namespace TaxLaw.Merchants
open SourceReading Procedure Lean
inductive Basis where
  | goodCause | publicCalamity
  | stateCreditorUnpaidBecauseLateBudget (laterAdopted : Date) (owedAtDue : Nat)
structure Request where
  due : Date
  filed : Date
  payment : Nat
  basis : Basis
def maxExtension (q : Request) : Date × Nat :=
  match q.basis with
  | .goodCause => (months q.due 1,q.payment)
  | .publicCalamity => (months q.due 3,q.payment)
  | .stateCreditorUnpaidBecauseLateBudget d n =>
    (later (months q.due 1) (some (monthEndAfter d 1)),q.payment-n)
def extension : Article "CA:6459" :=
  ⟨direct (fun q => q.filed.stamp ≤ (maxExtension q).1.stamp)
    (fun q => (maxExtension q,"Discretionary. Interest from original due date through payment on indicated base."))⟩
def disaster : Article "CA:6593" :=
  ⟨direct (fun q : ReliefFacts × Bool =>
    ["6459","6480.4","6480.8","6513","6591","6592.5"].contains q.1.penaltyNumber &&
      q.1.failureTimelyReturnOrPay)
    (fun q => (q.2 && q.1.cause.ordinaryCare && !q.1.cause.willfulNeglect,
       q.1.event.governorStateOfEmergencyInArea && window q.1.event,
       "Discretionary disaster interest waiver. Sworn facts unless emergency exception."))⟩
structure BadDelay where
  periodBegan : Date
  officialEmployeeUnreasonableErrorOrDelayCausedEvenInPart : Bool
  collectingStateAgencyErrorOrDelayDirectCause : Bool
  significantTaxpayerContribution : Bool
  swornFactsAndRequiredInfo : Bool
def delay : Article "CA:6593.5" :=
  ⟨direct (fun q : BadDelay => q.periodBegan.stamp ≥ 19990701 && !q.significantTaxpayerContribution &&
    (q.officialEmployeeUnreasonableErrorOrDelayCausedEvenInPart || q.collectingStateAgencyErrorOrDelayDirectCause))
    (fun q => ("May relieve interest partly or wholly", !q.swornFactsAndRequiredInfo))⟩
def enjoined : Article "CA:6594" :=
  ⟨direct (fun leaseUSMissedDuringCV79_end_paid : Bool × Nat × Nat =>
    leaseUSMissedDuringCV79_end_paid.1 &&
    withinDays leaseUSMissedDuringCV79_end_paid.2.1 60 leaseUSMissedDuringCV79_end_paid.2.2)
    (fun _ => "No interest or penalty for that failure")⟩

structure Daily where
  electronic : Bool
  allPenaltiesRelieved : Bool
  requested : Bool
  agencyFindsInequitable : Bool
  deficiencyNonfilingOrJeopardy : Bool
  due : Date
  paid : Date
  stateHolidays : List Date
  deriving ToJson, FromJson, Repr
def next (q : Daily) := Returns.following (California.Statute.plusDays 1 q.due) q.stateHolidays
def allowed (q : Daily) := q.electronic && q.allPenaltiesRelieved &&
  q.requested && q.agencyFindsInequitable && !q.deficiencyNonfilingOrJeopardy && next q == some q.paid
def oneDay : Article "CA:6591.6" :=
  ⟨direct allowed (fun q => (civilDay q.paid - civilDay q.due,365))⟩
structure Change where
  whenPaid : Daily
  singleInterestMonthAndCorrectHolidayCalendarAndConstantRate : Bool
  principalCents : Nat
  adjustedBP : Nat
  deriving ToJson, FromJson, Repr
structure InterestResult where
  firstBusinessDay : Date
  calendarDays : Nat
  mustUseDaily : Bool
  dueCents : Nat
  deriving ToJson, Repr, DecidableEq
def assess (q : Change) : Except String InterestResult := do
  let d := q.whenPaid
  let days := civilDay d.paid - civilDay d.due
  if !q.singleInterestMonthAndCorrectHolidayCalendarAndConstantRate ||
    !d.due.valid2025 || !d.paid.valid || days == 0 || days > 31 ||
    !d.stateHolidays.all (·.valid) then throw "Confirm one started month of interest and the verified calendar."
  let some b := next d | throw "Verify the calendar"
  let daily := allowed d
  return ⟨b,days,daily,Insurers.simpleCents q.principalCents daily
    (List.replicate (if daily then days else 1) q.adjustedBP)⟩
-- Nominal quarterly return due Friday Jan 31, no extension.
def friday (requested : Bool) (day : Nat) : Change :=
  ⟨⟨true,true,requested,true,false,⟨2025,1,31⟩,⟨2025,2,day⟩,[]⟩,true,3150000,1100⟩
theorem adjustment_test (q : Daily) : allowed q = true ↔ q.electronic ∧ q.allPenaltiesRelieved ∧
    q.requested ∧ q.agencyFindsInequitable ∧ q.deficiencyNonfilingOrJeopardy = false ∧ next q = some q.paid := by
  simp [allowed,and_assoc]
end TaxLaw.Merchants
